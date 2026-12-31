import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneCharacters.KummerCoverFormDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.KummerTheory.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.CuspElements

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.Un AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] {ι0 : Qb p →+* Ω}

theorem tw_alg (h : ∀ c : ℚ_[p], ι0 (algebraMap ℚ_[p] (Qb p) c) = algebraMap ℚ_[p] Ω c) (a : Ω) :
    IsAlgebraic ℚ_[p] a ↔ ∃ s : Qb p, ι0 s = a := by
  let i : Qb p →ₐ[ℚ_[p]] Ω := ⟨ι0, h⟩
  refine ⟨fun ha => ha.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) i, ?_⟩
  rintro ⟨s, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) s).algHom i

variable [Algebra (RatFunc ℚ_[p]) Ω] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω] [IsAlgClosure (RatFunc ℚ_[p]) Ω]
  {KK : Type} [Field KK] [Algebra (Qb p) KK] {j : KK →+* Ω} {t : KK}

theorem tw_tr (h : ∀ c : ℚ_[p], ι0 (algebraMap ℚ_[p] (Qb p) c) = algebraMap ℚ_[p] Ω c)
    (hj : ∀ s : Qb p, j (algebraMap (Qb p) KK s) = ι0 s) (ht : j t = algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X) :
    Transcendental (Qb p) t := fun ha => by
  obtain ⟨s, rfl⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) t
    (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible ha.isIntegral))
  exact LineInertia.transcendental_lineCoordinate ℚ_[p] Ω ((tw_alg h _).2 ⟨s, (hj s).symm.trans ht⟩)

omit [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω] [IsAlgClosure (RatFunc ℚ_[p]) Ω] in
theorem tw_reg (h : ∀ c : ℚ_[p], ι0 (algebraMap ℚ_[p] (Qb p) c) = algebraMap ℚ_[p] Ω c)
    (hj : ∀ s : Qb p, j (algebraMap (Qb p) KK s) = ι0 s) (ht : j t = algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X) {g0 : KK}
    (r1 : ∀ (O : ValuationSubring KK) (a : Qb p), ContainsConstants p O → t - algebraMap (Qb p) KK a ∈ O.nonunits →
      g0 * (t - algebraMap (Qb p) KK a) ∈ O.nonunits)
    (r2 : ∀ O : ValuationSubring KK, ContainsConstants p O → t ∉ O → g0 * t ∈ O.nonunits) : Reg ℚ_[p] (j g0) := by
  have cn : ∀ O : ValuationSubring Ω, (∀ c : ℚ_[p], algebraMap ℚ_[p] Ω c ∈ O) → ContainsConstants p (O.comap j) := fun O hO s => by
    show j _ ∈ O
    rw [hj]
    exact Lc.lc_alg_mem hO ((tw_alg h _).2 ⟨s, rfl⟩)
  refine ⟨fun O a hO => ?_, fun O hO => ?_⟩
  · obtain ⟨s, rfl⟩ := (tw_alg h a).1 hO.1
    have := (nu_comap j O _).1 (r1 _ s (cn O hO.2.1) ((nu_comap j O _).2 (by rw [map_sub, ht, hj]; exact hO.2.2)))
    rwa [map_mul, map_sub, ht, hj] at this
  · have := (nu_comap j O _).1 (r2 _ (cn O hO.1) fun e => hO.2 (ht ▸ e))
    rwa [map_mul, ht] at this

theorem tw_big {E : Type} [Group E] [TopologicalSpace E] {π0 : E →* (⊤ : Subgroup (padicAbsGaloisGroup p))} {m : ℕ}
    {x : Fin (m + 1) → π0.ker} {y : Fin m → ℚ_[p]} {ζ : ℕ+ → Ω} {φ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E}
    (hy : Function.Injective y) (hL : IsMarkedLineQuotient p π0 x y ι0 ζ φ) {M : ℕ+} {l : π0.ker → ZMod M} (hl : IsLocallyConstant l)
    (ha : ∀ u v : π0.ker, l (u * v) = l u + l v) {g : Ω} (g0 : g ≠ 0) (hg : Reg ℚ_[p] g)
    (he : ∀ (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (h : φ γ ∈ π0.ker), ζ M ^ (l ⟨φ γ, h⟩).val * γ g = g) :
    (M : ℕ) < ∑ c : Fin m, (l (x c.castSucc)).val := by
  classical
  obtain ⟨a1, a2, -, a4, a5, a6, a7, -⟩ := hL
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc ℚ_[p])
  have hk : ∀ γ ∈ Geo ℚ_[p] Ω, φ γ ∈ π0.ker := fun γ hγ => Subtype.ext (AlgEquiv.ext fun s => ι0.injective
    ((a4 γ s).trans (hγ _ ((tw_alg a1 _).2 ⟨s, rfl⟩))))
  let χ : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) → ZMod M := fun γ => if h : φ γ ∈ π0.ker then l ⟨φ γ, h⟩ else 0
  have hχ : ∀ (γ : Ω ≃ₐ[RatFunc ℚ_[p]] Ω) (f : π0.ker), φ γ = f → χ γ = l f := fun γ f e => by
    have h : φ γ ∈ π0.ker := e ▸ f.2
    exact (dif_pos h).trans (congrArg l (Subtype.ext e))
  have l1 : l 1 = 0 := by simpa using ha 1 1
  have lc : ∀ f u : π0.ker, l (f * u * f⁻¹) = l u := fun f u => by
    have e := ha f f⁻¹
    rw [mul_inv_cancel, l1] at e
    rw [ha, ha]
    linear_combination -e
  choose ν f hν hf using a7
  choose O o1 o2 o3 using hν
  choose r hr using fun c : Fin m => IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X - algebraMap ℚ_[p] Ω (y c)) M.pos
  have hK := MarkedKummerTheory.character_eq_kummer_of_unramified ℚ_[p] Ω m y M (ζ M) χ r ν O hy (a6.1 M)
    ⟨by
      have e : (fun u : Geo ℚ_[p] Ω => χ u) = l ∘ fun u : Geo ℚ_[p] Ω => (⟨φ u, hk u u.2⟩ : π0.ker) :=
        funext fun u => hχ _ _ rfl
      rw [e]
      exact hl.comp_continuous ((a2.comp continuous_subtype_val).subtype_mk _), fun u hu v hv => by
      rw [hχ u ⟨_, hk u hu⟩ rfl, hχ v ⟨_, hk v hv⟩ rfl, ← ha]
      exact hχ _ _ (map_mul φ u v)⟩
    (fun O' a h1 h2 γ h3 => (hχ γ 1 (a5 γ ⟨O', a, h1, h2, h3⟩)).trans l1)
    fun c => ⟨o1 c, o2 c, hr c, o3 c M _ (hr c)⟩
  obtain ⟨OI, hI⟩ := exists_place_at_infinity ℚ_[p] Ω
  have hb := lt_sum_exponents_of_geometric_fixed y M (fun c : Fin m => (χ (ν c)).val) g0 hg (R := ∏ c : Fin m, r c ^ (χ (ν c)).val) (by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun d _ => by rw [← pow_mul, mul_comm, pow_mul, hr d]) (fun γ hγ => by
    rw [map_mul, hK γ hγ, ← mul_assoc, mul_comm (γ g), hχ γ ⟨_, hk γ hγ⟩ rfl, he]) hI
  simpa only [fun c : Fin m => (hχ _ _ (hf c)).trans (lc _ _)] using hb

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters

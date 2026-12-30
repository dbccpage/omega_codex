import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part24

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open Subgroup (centralizer)
variable {p : ℕ} [Fact p.Prime] {P E Q E' : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group Q] [TopologicalSpace Q] [Group E'] [TopologicalSpace E'] [Pf E']
  {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p} {j' : Q →* E'} {κ' : E' →* MulAut Q} {r' : E' →* padicAbsGaloisGroup p} {f : E →* E'} {V : Subgroup P} {ρ : V →* Q}
theorem weight_descends_along_quotient {hV : ∀ e q, κ e q ∈ V ↔ q ∈ V} (sρ : Surjective ρ) (eq : ∀ e v, ρ (o1_k hV e v) = κ' (f e) (ρ v)) (rf : ∀ e, r' (f e) = r e) (fo : ∀ U ∈ 𝓝 (1 : E), f '' U ∈ 𝓝 (1 : E'))
    {ψ : V → ℂ_[p]} {ψ' : Q → ℂ_[p]} {m : ℕ} (hψ' : IsZeroExtendedHom ⊤ ψ') (e : ∀ v, ψ v = ψ' (ρ v)) (w : SubgroupFunctionCondition (o1_k hV) r ⊤ m ψ) : SubgroupFunctionCondition κ' r' ⊤ m ψ' :=
  ⟨hψ', mem_of_superset (fo _ w.2) (by
    rintro _ ⟨x, hx, rfl⟩ y
    obtain ⟨v, rfl⟩ := sρ y
    rw [← eq, ← e, ← e, rf]
    exact hx v)⟩
theorem image_mem_nhds_one (cf : Continuous f) (rf : ∀ e, r' (f e) = r e) (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p))) (cr' : Continuous r') (ot : ∀ e', r' e' = 1 → ∃ e, f e = e') : ∀ U ∈ 𝓝 (1 : E), f '' U ∈ 𝓝 (1 : E') := by
  have oR : IsOpen (f.range : Set E') := by
    rw [show (f.range : Set E') = r' ⁻¹' (r.range : Set (padicAbsGaloisGroup p)) from Set.ext fun x => ⟨by rintro ⟨e, rfl⟩; exact ⟨e, (rf e).symm⟩, fun ⟨e, he⟩ => by
      obtain ⟨d, hd⟩ := ot (x * (f e)⁻¹) (by rw [map_mul, map_inv, rf, he, mul_inv_cancel])
      exact ⟨d * e, by rw [map_mul, hd, inv_mul_cancel_right]⟩⟩]
    exact ro.preimage cr'
  intro U hU
  have c0 : Continuous f.rangeRestrict := cf.subtype_mk _
  have q := MonoidHom.isOpenQuotientMap_of_isQuotientMap (c0.isClosedMap.isQuotientMap c0 f.rangeRestrict_surjective)
  have h := oR.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (q.isOpenMap.image_mem_nhds hU)
  rw [Set.image_image, map_one] at h
  exact h
theorem o1_nz (cV : IsClosed (V : Set P)) (y : V) : AssociatedSubgroup (j.comp V.subtype) y = AssociatedSubgroup j (y : P) := by
  have : (Cyc y).map V.subtype = Cyc (y : P) := SetLike.coe_injective (by
    show Subtype.val '' closure ((Subgroup.zpowers y : Subgroup V) : Set V) = closure ((Subgroup.zpowers (y : P) : Subgroup P) : Set P)
    exact (cV.isClosedEmbedding_subtypeVal.closure_image_eq ((Subgroup.zpowers y : Subgroup V) : Set V)).symm.trans (congrArg closure (congrArg SetLike.coe (MonoidHom.map_zpowers V.subtype y))))
  rw [AssociatedSubgroup, AssociatedSubgroup, ← this, Subgroup.map_map]
theorem section_difference_relation_of_quotient (cV : IsClosed (V : Set P)) (cf : Continuous f) (cρ : Continuous ρ) (cj : Continuous j) (hρ : ∀ v : V, j' (ρ v) = f (j v)) (rf : ∀ e, r' (f e) = r e) {ψ : V → ℂ_[p]} {ψ' : Q → ℂ_[p]} (e : ∀ v, ψ v = ψ' (ρ v))
    {y₀ y₁ : V} {t₀ t₁ : E'} (a₀ : ∀ᶠ e in 𝓝 1, e ∈ AssociatedSubgroup j (y₀ : P) → f e ∈ centralizer {t₀}) (a₁ : ∀ᶠ e in 𝓝 1, e ∈ AssociatedSubgroup j (y₁ : P) → f e ∈ centralizer {t₁}) (nl : DifferenceIsCoboundary j' r' ψ' (centralizer {t₀}) (centralizer {t₁})) :
    DifferenceIsCoboundary (j.comp V.subtype) r ψ (AssociatedSubgroup (j.comp V.subtype) y₀) (AssociatedSubgroup (j.comp V.subtype) y₁) := by
  obtain ⟨β, hβ⟩ := nl
  refine ⟨β, ?_⟩
  have c1 : Tendsto (fun z : E × V => (f z.1, ρ z.2)) (𝓝 1) (𝓝 1) := ((cf.comp continuous_fst).prodMk (cρ.comp continuous_snd)).tendsto' _ _ (by simp)
  have c2 : Tendsto (fun z : E × V => z.1) (𝓝 1) (𝓝 1) := continuous_fst.tendsto' _ _ rfl
  have c3 : Tendsto (fun z : E × V => j z.2 * z.1) (𝓝 1) (𝓝 1) := ((cj.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst).tendsto' _ _ (by simp)
  filter_upwards [c1.eventually hβ, c2.eventually a₀, c3.eventually a₁] with z h h0 h1 m0 m1
  rw [o1_nz cV] at m0 m1
  rw [e, h (h0 m0) (by rw [hρ, ← map_mul]; exact h1 m1), rf]
theorem exists_cusp_power_orderOf_eq_prime {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n P) (F : P →* E') (cF : Continuous F) {i : Fin n} {a : ℤ_[p]} (a0 : a ≠ 0) (ha : F (S.c i (ofAdd a)) = 1) (h1 : F (S.c i (ofAdd 1)) ≠ 1) (w : P) :
    ∃ s' : Multiplicative ℤ_[p], orderOf (F (w * S.c i s' * w⁻¹)) = p := by
  classical
  have z : ∀ t : ℤ_[p], F (S.c i (ofAdd (a * t))) = 1 := fun t => PadicInt.denseRange_natCast.induction_on (p := fun t => F (S.c i (ofAdd (a * t))) = 1) t
    (isClosed_singleton.preimage (cF.comp ((S.c i).continuous.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id))))) fun m => by
      rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow, ha, one_pow]
  have ex : ∃ m : ℕ, F (S.c i (ofAdd ((p : ℤ_[p]) ^ m))) = 1 := by
    obtain ⟨u, v, sp⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), a = u * (p : ℤ_[p]) ^ v := ⟨_, _, PadicInt.unitCoeff_spec a0⟩
    have := z (u⁻¹ : ℤ_[p]ˣ)
    rw [sp, mul_right_comm, Units.mul_inv, one_mul] at this
    exact ⟨v, this⟩
  obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 from fun o => h1 (by simpa [o] using Nat.find_spec ex))
  have := Fact.mk (Fact.out : p.Prime)
  refine ⟨ofAdd ((p : ℤ_[p]) ^ m), orderOf_eq_prime ?_ fun o => Nat.find_min ex (e ▸ Nat.lt_succ_self m) ?_⟩
  · have hm := Nat.find_spec ex
    rw [e, pow_succ'] at hm
    rw [← map_pow, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, map_mul, map_mul, hm, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at o
end ProPGrothendieck.MotivicMarkedExtensions.W

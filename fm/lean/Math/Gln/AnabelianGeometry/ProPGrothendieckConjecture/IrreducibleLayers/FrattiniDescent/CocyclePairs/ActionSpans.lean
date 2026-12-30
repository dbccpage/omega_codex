import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.ProportionalSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.SecondFoxVector

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (o : Fin h)
theorem map_symplecticRow {A B : Type} [CommRing A] [CommRing B] (f : A →+ B) (ξ : Fin h ⊕ Fin h → A) (l) : f (symplecticRow ξ l) = symplecticRow (f ∘ ξ) l := by cases l <;> simp [symplecticRow]
theorem y1_two {F : Type} [Field F] {ι : SurfacePowerSeriesRing p h →+* F} {ψ : SurfacePowerSeriesRing p h →+* PowerSeries F} (hψ : ∀ f, PowerSeries.coeff 0 (ψ f) = ι f) {α J : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h} {γ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (SurfacePowerSeriesRing p h)}
    (H : (∃ ρ : SurfacePowerSeriesRing p h, α - J = ρ • symplecticRow X) ∧ ∀ i, ∃ ρ : SurfacePowerSeriesRing p h, (fun l => γ i l - (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (α l)) = ρ • symplecticRow X) {β : Matrix _ _ (PowerSeries F)} (hβ : ∀ i l, PowerSeries.coeff 0 (β i l) = ι (γ i l))
    {w u : _ → F} (q : mu (ι ∘ X) u = 0) {s : _ → PowerSeries F} {d r : PowerSeries F} (e : mu (ψ ∘ X) s + d * PowerSeries.C (mu ((1 + ι ∘ X) * w) u) = d * PowerSeries.X * r) :
    ∃ r', ∑ i, ψ (α i) * s i + ∑ i, ∑ l, β i l * (d * PowerSeries.C (w i)) * PowerSeries.C (u l) = ψ ∘ J ⬝ᵥ s + d * PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J l)).snd) ⬝ᵥ u) - d * PowerSeries.X * r' := by
  obtain ⟨⟨ρ, a⟩, b⟩ := H
  choose ρ' b using b
  replace a : ∀ l, α l = ρ * symplecticRow X l + J l := fun l => sub_eq_iff_eq_add.1 (congrFun a l)
  replace b : ∀ i l, γ i l = ρ' i * symplecticRow X l + (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv _ i (α l) := fun i l => sub_eq_iff_eq_add.1 (congrFun (b i) l)
  have k : ∀ l, ι (symplecticRow X l) = symplecticRow (ι ∘ X) l := map_symplecticRow ι.toAddMonoidHom X
  rw [mu_eq_symplecticRow_dotProduct, dotProduct] at q
  obtain ⟨t, c⟩ : PowerSeries.X ∣ ∑ i, ∑ l, β i l * PowerSeries.C (w i) * PowerSeries.C (u l) - ψ ρ * PowerSeries.C (mu ((1 + ι ∘ X) * w) u) - PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J l)).snd) ⬝ᵥ u) := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_sub, map_sum, y1_m0, hβ, hψ, PowerSeries.coeff_zero_C]
    have c1 : ∑ i, ∑ l, ι (γ i l) * w i * u l = ∑ i, ι (ρ' i) * w i * ∑ l, symplecticRow (ι ∘ X) l * u l + ∑ l, (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (α l)).snd * u l := by
      simp only [firstOrderFlowHom_snd, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun l i => _ * ι (CompatibilityTheory.MvPowerSeries.pderiv _ i (α l)) * u l), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun l _ => ?_).trans Finset.sum_add_distrib
      simp only [b i l, map_add, map_mul, map_one, k, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Function.comp]
      ring
    have c2 : ∀ l, (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (symplecticRow X l)).snd = symplecticRow ((1 + ι ∘ X) * w) l := fun l => by cases l <;> simp [symplecticRow, firstOrderFlowHom_X_snd]
    rw [c1]
    simp only [q, mul_zero, Finset.sum_const_zero, zero_add, a, map_add, map_mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul, c2, firstOrderFlowHom_fst, k, add_mul _ _ (u _), Finset.sum_add_distrib, mul_assoc _ _ (u _), ← Finset.mul_sum, mu_eq_symplecticRow_dotProduct, dotProduct]
    ring
  have c1 : ∑ i, ψ (α i) * s i = ψ ρ * mu (ψ ∘ X) s + ψ ∘ J ⬝ᵥ s := by
    simp only [a, map_add, map_mul, show ∀ l, ψ (symplecticRow X l) = _ from map_symplecticRow ψ.toAddMonoidHom X, mu_eq_symplecticRow_dotProduct, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rfl
  have c2 : ∑ i, ∑ l, β i l * (d * PowerSeries.C (w i)) * PowerSeries.C (u l) = d * ∑ i, ∑ l, β i l * PowerSeries.C (w i) * PowerSeries.C (u l) := by
    simp only [Finset.mul_sum, mul_assoc, mul_left_comm d]
  exact ⟨-t - ψ ρ * r, by linear_combination c1 + c2 + d * c + ψ ρ * e⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem y1_L {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev)
    (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) : ∃ L : (Fin h ⊕ Fin h → R) →ₗ[R] ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (∀ w, (L w).1 ∘ x = y1P o (ev ∘ X) w) ∧
      L (Pi.single (.inr o) 1) = 0 ∧ ∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), L (c.1 ∘ x) = ev (X (.inl o)) • c := by
  choose c m e using fun i => (f2 _).1 (mu_orthogonalizer_eq_zero o (ev ∘ X) (Pi.single i 1))
  let L := (Pi.basisFun R _).constr R fun i => (⟨c i, m i⟩ : ContinuousTwistedCocycles _)
  have a : ∀ w, (L w).1 ∘ x = y1P o (ev ∘ X) w := LinearMap.congr_fun (f := LinearMap.funLeft R R x ∘ₗ (ContinuousTwistedCocycles _).subtype ∘ₗ L) ((Pi.basisFun R _).ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis, Pi.basisFun_apply]; exact e i)
  have j : ∀ c c' : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c.1 ∘ x = c'.1 ∘ x → c = c' := fun c c' e => Subtype.ext (funext fun y => by
    obtain ⟨α, k⟩ := f1 y
    simp only [k _ _ ce _ c.2, k _ _ ce _ c'.2, show ∀ i, c.1 (x i) = c'.1 (x i) from congrFun e])
  exact ⟨L, a, j _ _ (by rw [a, orthogonalizer_apply, mu_single_inr₂, mul_one, sub_self]; rfl), fun c => j _ _ (by rw [a, orthogonalizer_apply, (f2 _).2 ⟨_, c.2, rfl⟩, zero_smul, sub_zero]; rfl)⟩
theorem span_induced_action_eq_top {K : Type} [Field K] {ev : SurfacePowerSeriesRing p h →+* K} (inj : Function.Injective ev) {G : Set (Q → Q)} (gr : SurfaceGramDetNeZero G x χ) (jm : ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ) (h2 : 2 ≤ h)
    (kb : ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ k' ∈ HomologyTrivialStabilizer₂ p G O, k ∘ k' ∈ HomologyTrivialStabilizer₂ p G O ∧ ∀ J t δ J' t' δ' J'' t'' δ'', IsSurfaceCohomologyMatrix x χ k J t δ → IsSurfaceCohomologyMatrix x χ k' J' t' δ' → IsSurfaceCohomologyMatrix x χ (k ∘ k') J'' t'' δ'' → J *ᵥ X = X ∧
      ∀ (R : Type) [CommRing R] (ev : SurfacePowerSeriesRing p h →+* R) w, mu (ev ∘ X) w = 0 → J''.map ev *ᵥ w = J'.map ev *ᵥ (J.map ev *ᵥ w)) :
    Submodule.span K {A | ∃ k : {z : (O → O) × Matrix _ _ (SurfacePowerSeriesRing p h) // z.1 ∈ HomologyTrivialStabilizer₂ p G O ∧ ∃ t δ, IsSurfaceCohomologyMatrix x χ z.1 z.2 t δ}, isInducedOnOrthogonalQuotient (ev ∘ X) (k.1.2.map ev) A} = ⊤ := by
  obtain ⟨k, t, kT, kJ, t0⟩ := gr
  obtain ⟨⟨β⟩, ka⟩ := koszulMiddleHomologyFree_holds K h (ev ∘ X) ⟨.inl ⟨0, by omega⟩, ((map_ne_zero_iff _ inj).2 (surfacePowerSeriesRing_X_ne_zero _)).isUnit⟩
  have := Module.Finite.of_basis β
  have ac {k} (m : k ∈ HomologyTrivialStabilizer₂ p G O) {J t δ} (j : IsSurfaceCohomologyMatrix x χ k J t δ) : ∃ A, isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) A ∧ LinearMap.trace _ _ A = ev t := by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    have e := ((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1
    obtain ⟨-, -, μ, -, c, rfl, -⟩ := j
    obtain ⟨A, d, f, -⟩ := ka (J.map ev) (ev μ) (funext fun i => (RingHom.map_mulVec ev J _ i).symm.trans (congrArg ev (congrFun e i))) (mu_map_mulVec ev _ J μ c)
    exact ⟨A, d, by rw [f, map_sub, map_sub, map_one, AddMonoidHom.map_trace]⟩
  choose J s δ j using fun i => jm _ (kT i)
  choose A a _ using fun i => ac (kT i) (j i)
  refine (span_top_iff_trace_gram_det_ne_zero (by rw [Module.finrank_eq_card_basis β, Fintype.card_fin])).2 ⟨A, fun i => ⟨⟨(k i, J i), kT i, _, _, j i⟩, a i⟩, fun z => t0 (inj ?_)⟩
  rw [map_zero, ← z, RingHom.map_det]
  congr 1
  ext i l
  obtain ⟨J', δ', j'⟩ := kJ i l
  obtain ⟨B, e, e'⟩ := ac (kb _ (kT i) _ (kT l)).1 j'
  refine e'.symm.trans (congrArg _ (isInducedOnOrthogonalQuotient_unique e fun w => ?_))
  rw [((kb _ (kT i) _ (kT l)).2 _ _ _ _ _ _ _ _ _ (j i) (j l) j').2 K ev w ((mem_symplecticOrthogonal_iff _ _).1 w.2), mulVec_mulVec]
  exact isInducedOnOrthogonalQuotient_mul (a l) (a i) w
end ProPGrothendieck.IR

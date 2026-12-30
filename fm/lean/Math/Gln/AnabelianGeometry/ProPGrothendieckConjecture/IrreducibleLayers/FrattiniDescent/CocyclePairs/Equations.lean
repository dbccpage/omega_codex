import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.ActionSpans
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {V R F : Type} [Group V] [CommRing R] [Field F] {h : ℕ} {o : Fin h} {x : Fin h ⊕ Fin h → V} {χ ψ : V →* R} {φ : R →+* PowerSeries F} {Y : Fin h ⊕ Fin h → PowerSeries F} {ξ w u z : Fin h ⊕ Fin h → F}
  (hY : ∀ i, φ (ψ (x i) * χ (x i) - 1) = Y i)
include hY
theorem cocycle_values_eq_smul_of_vanish_on_commutator (n : ξ (.inl o) ≠ 0) (y0 : y1c 0 Y = ξ) {b : V → R} (hb : ∀ s t, b (s * t) = b s + ψ s * χ s * b t) (k : ∀ y ∈ commutator V, b y = 0) : ∃ a : PowerSeries F, φ ∘ b ∘ x = a • Y :=
  y1_min n y0 fun i j => by
    have := congrArg φ ((y1_par (ψ := ψ * χ) hb (x i) (x j)).symm.trans (k _ (Subgroup.commutator_mem_commutator trivial trivial)))
    rwa [map_sub, map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, hY, hY, map_zero, sub_eq_zero] at this
theorem exists_mu_add_eq_mul_X_sq (r : rel (x ∘ .inl) (x ∘ .inr) = 1) {v c b : V → R} {d : R} (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (hb : ∀ s t, b (s * t) = b s + ψ s * χ s * b t + d * v s * χ s * c t)
    (a1 : ∀ i, φ (χ (x i)) = PowerSeries.C (1 + ξ i)) (a2 : ∀ i, φ (ψ (x i) - 1) = PowerSeries.X * PowerSeries.C (z i)) (a3 : φ ∘ v ∘ x = (PowerSeries.X : PowerSeries F) • y1C w) (a4 : φ ∘ c ∘ x = y1C u) :
    ∃ r, mu Y (φ ∘ b ∘ x) + φ d * PowerSeries.X * PowerSeries.C (mu ((1 + ξ) * w) u) = φ d * PowerSeries.X * PowerSeries.X * r := by
  let π := Ideal.Quotient.mk (Ideal.span {φ d * PowerSeries.X * PowerSeries.X})
  replace a3 : ∀ i, φ (v (x i)) = PowerSeries.X * PowerSeries.C (w i) := congrFun a3
  replace a4 : ∀ i, φ (c (x i)) = PowerSeries.C (u i) := congrFun a4
  have := y1_rel (χ := (π.comp φ).toMonoidHom.comp χ) (ψ := (π.comp φ).toMonoidHom.comp ψ) (v := fun s => π (φ (d * v s))) (c := fun s => π (φ (c s))) (b := fun s => π (φ (b s))) r (by simp [twistedCocycle_one hv])
    (fun s t => by simp [hb]) fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨PowerSeries.C (z (.inl i) * w (.inr i) - z (.inr i) * w (.inl i)), by
      rw [y1_par hv, map_mul, map_sub φ, map_mul, map_mul, a2, a2, a3, a3, map_sub, map_mul, map_mul]; ring⟩)
  refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ this))
  simp only [mu, ← hY, map_add, map_sum, map_sub, map_mul, map_one, Function.comp, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.comp_apply, a1, a3, a4, Finset.mul_sum, Pi.mul_apply, Pi.add_apply,
    Pi.one_apply, π, add_right_inj]
  exact Finset.sum_congr rfl fun _ _ => by ring
omit hY in
theorem constVector_eq_C_comp (w : Fin h ⊕ Fin h → F) : y1C w = (PowerSeries.C : F →+* PowerSeries F) ∘ w := funext (constVector_apply w)
omit hY in
theorem orthogonalizer_smul_constVector_single (i) (a : PowerSeries F) : y1P o (a • y1C z) (Pi.single i 1) = a • y1C (y1P o z (Pi.single i 1)) := by
  rw [constVector_eq_C_comp (y1P _ _ _), comp_orthogonalizer_single, ← constVector_eq_C_comp, orthogonalizer_apply, orthogonalizer_apply, y1_as, ← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, y1_as _ (y1C z), smul_sub, Pi.smul_apply, smul_assoc, smul_neg, neg_neg, smul_assoc]
end
theorem cocycle_pair_equations₂ {p : ℕ} [Fact p.Prime] {h : ℕ} {o : Fin h} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) (c0 : ∀ y, constantCoeff (χ y) = 1)
    (fz : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev → ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w)
    (f2 : ∀ y, ∃ (α : _ → SurfacePowerSeriesRing p h) (β : Matrix _ _ (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p])), ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
      (e : _ →+* R) (e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
      c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j))
    {e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]} {σ : _ →+* SurfacePowerSeriesRing p h} (c1 : Continuous e₁) (c2 : Continuous e₂) (c3 : Continuous e₃) (cs : Continuous σ) (v1 : ∀ i, e₁ (X i) = X (i, true))
    (v2 : ∀ i, e₂ (X i) = X (i, false)) (v3 : ∀ i, e₃ (X i) = (1 + X (i, false)) * (1 + X (i, true)) - 1) (vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0)
    (q3 : ∀ y, e₃ (χ y) = e₂.toMonoidHom.comp χ y * e₁.toMonoidHom.comp χ y) {F : Type} [Field F] {φ : _ →+* PowerSeries F} {ι : SurfacePowerSeriesRing p h →+* F} {z : _ → F} (p1 : ∀ f, φ (e₁ f) = PowerSeries.C (ι f))
    (p2 : ∀ i, φ (X (i, false)) = PowerSeries.X * PowerSeries.C (z i)) (p3 : ∀ f, PowerSeries.coeff 0 (φ f) = ι (σ f)) (p4 : ∀ f, σ (e₃ f) = f) (n : (ι ∘ X) (.inl o) ≠ 0) {N : Set (O → O)} {d}
    {S : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → O → _} (hS : ∀ v c, Continuous (S v c) ∧ (∀ x y, S v c (x * y) = S v c x + e₂.toMonoidHom.comp χ x * e₁.toMonoidHom.comp χ x * S v c y + d * v.1 x * e₁.toMonoidHom.comp χ x * c.1 y) ∧
      ∀ y ∈ commutator O, (c.1 = ⇑(e₁.toMonoidHom.comp χ) - 1 → S v c y = d * v.1 y) ∧ ∀ k ∈ N, ∀ v' c', v'.1 = v.1 ∘ k → c'.1 = c.1 ∘ k → S v' c' y = S v c (k y))
    {T : (_ → PowerSeries F) → (_ → PowerSeries F) → _ → PowerSeries F} {κ : PowerSeries F} (tv : ∀ v c W U, φ ∘ v.1 ∘ x = (PowerSeries.X : PowerSeries F) • W → φ ∘ c.1 ∘ x = U → T W U = κ • φ ∘ S v c ∘ x)
    {v : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ)} {c : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ)} {w t} (av : φ ∘ v.1 ∘ x = (PowerSeries.X : PowerSeries F) • y1C w) (ac : φ ∘ c.1 ∘ x = y1C t) (q : mu (ι ∘ X) t = 0) :
    (∃ a : PowerSeries F, T (y1C w) (y1C (ι ∘ X)) - (κ * (φ d * PowerSeries.X)) • y1C ((1 + ι ∘ X) * w) = a • (φ.comp e₃) ∘ X) ∧
    (∃ r, mu ((φ.comp e₃) ∘ X) (T (y1C w) (y1C t)) + κ * (φ d * PowerSeries.X) * PowerSeries.C (mu ((1 + ι ∘ X) * w) t) = κ * (φ d * PowerSeries.X) * PowerSeries.X * r) ∧
    ∀ k ∈ N, Continuous k → (∀ y z, k (y * z) = k y * k z) → (∀ y, χ (k y) = χ y) → ∀ J : Matrix _ _ (SurfacePowerSeriesRing p h), (∀ i, IsSurfaceFoxVector x χ (k (x i)) (J i)) → ∃ (a : PowerSeries F) (r : _ → PowerSeries F),
      J.map (φ.comp e₃) *ᵥ T (y1C w) (y1C t) + (κ * (φ d * PowerSeries.X)) • y1C ((J.map fun f => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) f).snd) *ᵥ t) - T (J.map (φ.comp e₂) *ᵥ y1C w) (y1C (J.map ι *ᵥ t)) -
        (κ * (φ d * PowerSeries.X) * PowerSeries.X) • r = a • (φ.comp e₃) ∘ X := by
  have k1 : Continuous (e₁.toMonoidHom.comp χ) := c1.comp u.2.2.1
  have y0 : y1c 0 ((φ.comp e₃) ∘ X) = ι ∘ X := funext fun i => (p3 _).trans (congrArg ι (p4 _))
  have hY : ∀ i, φ (e₂.toMonoidHom.comp χ (x i) * e₁.toMonoidHom.comp χ (x i) - 1) = ((φ.comp e₃) ∘ X) i := fun i => by rw [← q3]; simp [u.2.2.2]
  have a1 : ∀ i, φ (e₁.toMonoidHom.comp χ (x i)) = PowerSeries.C (1 + (ι ∘ X) i) := fun i => (p1 _).trans (by simp [u.2.2.2])
  have hv := (mem_Zc_iff_continuous_cocycle.1 v.2).2
  have av' : ∀ i, φ (v.1 (x i)) = PowerSeries.X * PowerSeries.C (w i) := congrFun av
  have ac' : ∀ i, φ (c.1 (x i)) = PowerSeries.C (t i) := congrFun ac
  obtain ⟨r, ob⟩ := exists_mu_add_eq_mul_X_sq hY u.2.1.2.1 hv (hS v c).2.1 a1 (fun i => by simpa [u.2.2.2, v2] using p2 i) av ac
  refine ⟨?_, ⟨r, ?_⟩, ?_⟩
  · let c₀ : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) := ⟨_, character_sub_one_mem_Zc k1⟩
    obtain ⟨s, e⟩ := cocycle_values_eq_smul_of_vanish_on_commutator hY n y0 (b := fun y => S v c₀ y - d * (e₁.toMonoidHom.comp χ y * v.1 y)) (fun s t => by simp only [(hS v c₀).2.1, hv, map_mul, c₀]; ring) fun y m => by
      rw [((hS v c₀).2.2 y m).1 rfl, show e₁.toMonoidHom.comp χ y = 1 from map_eq_one_of_mem_closure_commutator _ k1 (subset_closure m), one_mul, sub_self]
    rw [tv v c₀ _ _ av (funext fun i => by simpa [c₀, u.2.2.2, constVector_apply] using p1 (X i)), mul_smul, ← smul_sub]
    refine ⟨_ * s, (congrArg _ (Eq.trans (funext fun i => ?_) e)).trans (mul_smul ..).symm⟩
    simp only [Function.comp, map_sub, map_mul, a1, av', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, constVector_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply]
    ring
  · rw [tv v c _ _ av ac, ← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, smul_eq_mul]
    linear_combination κ * ob
  intro k m kc km kχ J j
  let v' : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) := ⟨_, comp_mem_continuousTwistedCocycles₂ kc km (fun y => congrArg e₂ (kχ y)) v.2⟩
  let c' : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) := ⟨_, comp_mem_continuousTwistedCocycles₂ kc km (fun y => congrArg e₁ (kχ y)) c.2⟩
  obtain ⟨s, e⟩ := cocycle_values_eq_smul_of_vanish_on_commutator hY n y0 (b := fun y => S v c (k y) - S v' c' y) (fun s t => by
    simp only [km, (hS v c).2.1, (hS v' c').2.1, MonoidHom.comp_apply, kχ, show ∀ y, v'.1 y = v.1 (k y) from fun _ => rfl, show ∀ y, c'.1 y = c.1 (k y) from fun _ => rfl]; ring) fun y o => by
      rw [((hS v c).2.2 y o).2 k m v' c' rfl rfl, sub_self]
  have : ∀ i, ∃ r', φ (S v c (k (x i))) = (φ.comp e₃) ∘ J i ⬝ᵥ φ ∘ S v c ∘ x + φ d * PowerSeries.X * PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J i l)).snd) ⬝ᵥ t) - φ d * PowerSeries.X * PowerSeries.X * r' := fun i => by
    obtain ⟨α, β, H⟩ := f2 (k (x i))
    refine (y1_two (fun f => (p3 _).trans (congrArg ι (p4 f))) (y1_beta o u c0 fz cs vs H (j i)) (β := β.map φ) (fun _ _ => p3 _) q ob).imp fun _ => Eq.trans ?_
    rw [H _ (.id _) e₁ e₂ e₃ (d • v.1) c.1 (S v c) continuous_id c1 c2 c3 (fun i => by simp [v1, v2, v3, mul_comm]) c.2 (Submodule.smul_mem _ _ v.2) (hS v c).1 fun s t => by rw [(hS v c).2.1, q3]; rfl]
    simp only [map_add, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, av', ac', mul_assoc (φ d)]
    rfl
  choose r' hr using this
  refine ⟨κ * s, r', ?_⟩
  rw [tv v c _ _ av ac, tv v' c' _ _ (funext fun i => ?_) (funext fun i => ?_), mul_smul _ s, ← e, mulVec_smul]
  · funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sub, hr, constVector_apply]
    change _ * ((φ.comp e₃) ∘ J i ⬝ᵥ _) + _ * PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J i l)).snd) ⬝ᵥ t) - _ - _ = _
    ring
  · rw [← mulVec_smul, ← av]
    exact (congrArg φ (j i _ _ c2 _ v.2)).trans (by simp [mulVec, dotProduct, -Fintype.sum_sum_type])
  · exact (congrArg φ (j i _ _ c1 _ c.2)).trans (by simp [mulVec, dotProduct, constVector_apply, p1, ac', -Fintype.sum_sum_type])
end ProPGrothendieck.IR

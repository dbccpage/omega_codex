import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.ProportionalSeries
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses.Z
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (o : FreeGeneratorIndex h)
theorem freePowerSeriesRing_X_ne_zero (i : FreeGeneratorIndex h) : (X i : FreePowerSeriesRing p h) ≠ 0 := fun e => one_ne_zero ((coeff_index_single_self_X _).symm.trans (congrArg _ e))
include o in
theorem y1_ring {e₁ e₃ : FreePowerSeriesRing p h →+* MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]} {σ : _ →+* FreePowerSeriesRing p h} (c1 : Continuous e₁) (c3 : Continuous e₃) (cs : Continuous σ) (v1 : ∀ i, e₁ (X i) = X (i, true))
    (v3 : ∀ i, e₃ (X i) = (1 + X (i, false)) * (1 + X (i, true)) - 1) (vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0) : ∃ (F : Type) (_ : Field F) (φ : _ →+* PowerSeries F) (ι : FreePowerSeriesRing p h →+* F) (z : _ → F),
    Function.Injective φ ∧ (∀ f, φ (e₁ f) = PowerSeries.C (ι f)) ∧ (∀ i, φ (X (i, false)) = PowerSeries.X * PowerSeries.C (z i)) ∧ (∀ f, PowerSeries.coeff 0 (φ f) = ι (σ f)) ∧
      (∀ f, σ (e₃ f) = f ∧ PowerSeries.coeff 1 (φ (e₃ f)) = (firstOrderFlowHom ι ((1 + ι ∘ X) * z) f).snd) ∧ ∀ a, ι ∘ a ⬝ᵥ z = 0 → a = 0 := by
  classical
  let R := MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let F := FractionRing R
  let Φ : R →+* PowerSeries R := weightGradingHom₂ fun s => if s.2 then 0 else 1
  have cΦ : Continuous Φ := y1_Gt _
  have x1 : ∀ i, Φ (X (i, true)) = PowerSeries.C (X (i, true)) := fun i => by simp [Φ, R, weightGradingHom_X]
  have x2 : ∀ i, Φ (X (i, false)) = PowerSeries.X * PowerSeries.C (X (i, false)) := fun i => by simp [Φ, R, weightGradingHom_X]
  have a1 : ∀ f, Φ (e₁ f) = PowerSeries.C (e₁ f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := Φ.comp e₁) (e' := PowerSeries.C.comp e₁) (cΦ.comp c1) (continuous_C.comp c1) fun i => by simp [v1, x1])
  have a2 : ∀ f, PowerSeries.constantCoeff (Φ f) = e₁ (σ f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := PowerSeries.constantCoeff.comp Φ) (e' := e₁.comp σ) ((continuous_constantCoeff _).comp cΦ) (c1.comp cs) (by
    rintro ⟨i, _ | _⟩ <;> simp [v1, vs, x1, x2]))
  have a3 : ∀ f, σ (e₃ f) = f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := σ.comp e₃) (e' := .id _) (cs.comp c3) continuous_id fun i => by simp [v3, vs])
  have a4 : ∀ f, PowerSeries.coeff 1 (Φ (e₃ f)) = (firstOrderFlowHom e₁ (fun i => (1 + X (i, true)) * X (i, false)) f).snd := tt_ind (isClosed_eq ((continuous_coeff _ _).comp (cΦ.comp c3))
    (TrivSqZeroExt.continuous_snd.comp (continuous_firstOrderFlowHom _ _ c1))) (fun a => by rw [tt_C c3, ← tt_C c1, a1]; simp [firstOrderFlowHom_snd, pderiv_C]) (fun f g a b => by simp [a, b]) fun f i a => by
      rw [map_mul, map_mul, map_mul (firstOrderFlowHom _ _), PowerSeries.coeff_one_mul, DualNumber.snd_mul, a, a2, a2, a3, a3, firstOrderFlowHom_X_snd, firstOrderFlowHom_fst, firstOrderFlowHom_fst, v3]
      simp [x1, x2, PowerSeries.coeff_one_mul, PowerSeries.coeff_one, mul_comm, add_comm]
  have j := IsFractionRing.injective R F
  refine ⟨F, _, (PowerSeries.map (algebraMap R F)).comp Φ, (algebraMap R F).comp e₁, fun i => algebraMap R F (X (i, false)), (PowerSeries.map_injective _ j).comp (y1_Gi _), fun f => by simp [a1], fun i => by simp [x2],
    fun f => by simp [← a2], fun f => ⟨a3 f, by simp [a4, firstOrderFlowHom_snd, v1]⟩, fun a e => funext fun k => ?_⟩
  obtain ⟨τ, ct, vt⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun s : FreeGeneratorIndex h × Bool => if s.2 then X s.1 else if s.1 = k then X o else 0) fun s => by split_ifs <;> simp
  have b : ∀ f, τ (e₁ f) = f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := τ.comp e₁) (e' := .id _) (ct.comp c1) continuous_id fun i => by simp [v1, vt])
  have : ∑ i, e₁ (a i) * X (i, false) = 0 := j (by simpa [dotProduct] using e)
  simpa [b, vt, freePowerSeriesRing_X_ne_zero] using congrArg τ this
include o in
open TrivSqZeroExt in
theorem y1_beta {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h} (u : IsUniversalFreeCharacter x χ) (c0 : ∀ y, constantCoeff (χ y) = 1)
    (f2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R), Continuous ev → ∀ w, ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w)
    {σ : _ →+* FreePowerSeriesRing p h} (cs : Continuous σ) (vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0) {y : O} {α J : _ → FreePowerSeriesRing p h} {β : Matrix _ _ (MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p])}
    (H : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
      (e : _ →+* R) (e₁ e₂ e₃ : FreePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
      c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j))
    (j : IsFreeFoxVector x χ y J) : (∃ ρ : FreePowerSeriesRing p h, α - J = ρ • zeroRowVector X) ∧ ∀ i, ∃ ρ : FreePowerSeriesRing p h, (fun l => σ (β i l) - (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (α l)) = ρ • zeroRowVector X := by
  classical
  let τ : FreePowerSeriesRing p h →+* FreePowerSeriesRing p h := C.comp constantCoeff
  have ct : Continuous τ := continuous_C.comp (continuous_constantCoeff _)
  have fa : IsFreeFoxVector x χ y α := fun R _ _ _ _ ev k c m => by
    simpa using H R (ev.comp σ) ev (ev.comp τ) ev 0 0 c (k.comp cs) k (k.comp ct) k (fun i => by simp [vs, τ]) (zero_mem _) (zero_mem _) (mem_Zc_iff_continuous_cocycle.1 m).1 fun s t => by simpa using (mem_Zc_iff_continuous_cocycle.1 m).2 s t
  refine ⟨exists_eq_smul_zeroRowVector _ _ fun w => ?_, fun i => exists_eq_smul_zeroRowVector _ _ fun w => mul_left_cancel₀ (freePowerSeriesRing_X_ne_zero o) ?_⟩
  · obtain ⟨c, m, rfl⟩ := f2 _ (.id _) continuous_id w
    have F : ∀ {α}, IsFreeFoxVector x χ y α → c y = α ⬝ᵥ (c ∘ x) := fun H => H _ (.id _) continuous_id c m
    rw [sub_dotProduct, ← F fa, ← F j, sub_self]
  let g : _ → FreePowerSeriesRing p h := Pi.single i (1 + X i)
  have k := continuous_firstOrderFlowHom (.id _) g continuous_id
  obtain ⟨c, m, e⟩ := f2 _ _ k fun l => inl (X o * w l)
  obtain ⟨m1, m2⟩ := mem_Zc_iff_continuous_cocycle.1 m
  have iv : ∀ s, χ s⁻¹ * χ s = 1 := fun s => by rw [← map_mul, inv_mul_cancel, map_one]
  have b1 := H _ σ (.id _) τ (.id _) (fun s => (firstOrderFlowHom (.id _) g (χ s)).snd * χ s⁻¹) (fun s => (c s).fst) (fun s => (c s).snd) cs continuous_id ct continuous_id (fun i => by simp [vs, τ])
    (mem_Zc_iff_continuous_cocycle.2 ⟨TrivSqZeroExt.continuous_fst.comp m1, fun s t => congrArg fst (m2 s t)⟩) (mem_Zc_iff_continuous_cocycle.2 ⟨(TrivSqZeroExt.continuous_snd.comp (k.comp u.2.2.1)).mul (u.2.2.1.comp continuous_inv), fun s t => by
      simp only [map_mul, DualNumber.snd_mul, firstOrderFlowHom_fst, _root_.mul_inv_rev, RingHom.id_apply, show τ.toMonoidHom.comp χ s = 1 from (congrArg C (c0 s)).trans (map_one _)]
      linear_combination (firstOrderFlowHom (.id _) g (χ t)).snd * χ t⁻¹ * iv s + (firstOrderFlowHom (.id _) g (χ s)).snd * χ s⁻¹ * iv t⟩) (TrivSqZeroExt.continuous_snd.comp m1) fun s t => by
      rw [m2, snd_add, DualNumber.snd_mul, mul_assoc _ (χ s⁻¹), RingHom.id_apply, iv, mul_one, add_assoc]
      rfl
  have b2 := congrArg snd (fa _ _ k c m)
  have b3 : ∀ l, (firstOrderFlowHom (.id _) g (χ (x l))).snd * χ (x l)⁻¹ = if l = i then 1 else 0 := fun l => by
    rw [u.2.2.2, map_add, map_one, snd_add, firstOrderFlowHom_X_snd, snd_one, zero_add]
    split_ifs with q
    · rw [q, ← iv (x i), u.2.2.2, mul_comm]; simp [g]
    · simp [g, q]
  have b4 : ∀ l, (c (x l)).fst = X o * w l := fun l => by simpa using congrArg fst (congrFun e l)
  have b5 : ∀ f, (firstOrderFlowHom (.id _) g f).snd = (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv _ i f := fun f => by simp [firstOrderFlowHom_snd, g, Pi.single_apply]
  simp only [b3, b4, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at b1
  simp only [snd_sum, DualNumber.snd_mul, b4, b5, firstOrderFlowHom_fst, Finset.sum_add_distrib] at b2
  rw [mul_zero, dotProduct, Finset.mul_sum, ← sub_eq_zero.2 (add_left_cancel (b1.symm.trans b2)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem map_zeroRowVector {A B : Type} [CommRing A] [CommRing B] (f : A →+ B) (ξ : FreeGeneratorIndex h → A) (l) : f (zeroRowVector ξ l) = zeroRowVector (f ∘ ξ) l := by simp [zeroRowVector]
theorem y1_two {F : Type} [Field F] {ι : FreePowerSeriesRing p h →+* F} {ψ : FreePowerSeriesRing p h →+* PowerSeries F} (hψ : ∀ f, PowerSeries.coeff 0 (ψ f) = ι f) {α J : FreeGeneratorIndex h → FreePowerSeriesRing p h} {γ : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) (FreePowerSeriesRing p h)}
    (H : (∃ ρ : FreePowerSeriesRing p h, α - J = ρ • zeroRowVector X) ∧ ∀ i, ∃ ρ : FreePowerSeriesRing p h, (fun l => γ i l - (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (α l)) = ρ • zeroRowVector X) {β : Matrix _ _ (PowerSeries F)} (hβ : ∀ i l, PowerSeries.coeff 0 (β i l) = ι (γ i l))
    {w u : _ → F} (q : mu (ι ∘ X) u = 0) {s : _ → PowerSeries F} {d r : PowerSeries F} (e : mu (ψ ∘ X) s + d * PowerSeries.C (mu ((1 + ι ∘ X) * w) u) = d * PowerSeries.X * r) :
    ∃ r', ∑ i, ψ (α i) * s i + ∑ i, ∑ l, β i l * (d * PowerSeries.C (w i)) * PowerSeries.C (u l) = ψ ∘ J ⬝ᵥ s + d * PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J l)).snd) ⬝ᵥ u) - d * PowerSeries.X * r' := by
  obtain ⟨⟨ρ, a⟩, b⟩ := H
  choose ρ' b using b
  replace a : ∀ l, α l = ρ * zeroRowVector X l + J l := fun l => sub_eq_iff_eq_add.1 (congrFun a l)
  replace b : ∀ i l, γ i l = ρ' i * zeroRowVector X l + (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv _ i (α l) := fun i l => sub_eq_iff_eq_add.1 (congrFun (b i) l)
  have k : ∀ l, ι (zeroRowVector X l) = zeroRowVector (ι ∘ X) l := map_zeroRowVector ι.toAddMonoidHom X
  rw [free_form_eq_zeroRowVector_dotProduct, dotProduct] at q
  obtain ⟨t, c⟩ : PowerSeries.X ∣ ∑ i, ∑ l, β i l * PowerSeries.C (w i) * PowerSeries.C (u l) - ψ ρ * PowerSeries.C (mu ((1 + ι ∘ X) * w) u) - PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J l)).snd) ⬝ᵥ u) := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_sub, map_sum, y1_m0, hβ, hψ, PowerSeries.coeff_zero_C]
    have c1 : ∑ i, ∑ l, ι (γ i l) * w i * u l = ∑ i, ι (ρ' i) * w i * ∑ l, zeroRowVector (ι ∘ X) l * u l + ∑ l, (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (α l)).snd * u l := by
      simp only [firstOrderFlowHom_snd, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun l i => _ * ι (CompatibilityTheory.MvPowerSeries.pderiv _ i (α l)) * u l), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun l _ => ?_).trans Finset.sum_add_distrib
      simp only [b i l, map_add, map_mul, map_one, k, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Function.comp]
      ring
    have c2 : ∀ l, (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (zeroRowVector X l)).snd = zeroRowVector ((1 + ι ∘ X) * w) l := fun l => by simp [zeroRowVector]
    rw [c1]
    simp only [q, mul_zero, Finset.sum_const_zero, zero_add, a, map_add, map_mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul, c2, firstOrderFlowHom_fst, k, add_mul _ _ (u _), Finset.sum_add_distrib, mul_assoc _ _ (u _), ← Finset.mul_sum, free_form_eq_zeroRowVector_dotProduct, dotProduct]
    ring
  have c1 : ∑ i, ψ (α i) * s i = ψ ρ * mu (ψ ∘ X) s + ψ ∘ J ⬝ᵥ s := by
    simp only [a, map_add, map_mul, show ∀ l, ψ (zeroRowVector X l) = _ from map_zeroRowVector ψ.toAddMonoidHom X, free_form_eq_zeroRowVector_dotProduct, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rfl
  have c2 : ∑ i, ∑ l, β i l * (d * PowerSeries.C (w i)) * PowerSeries.C (u l) = d * ∑ i, ∑ l, β i l * PowerSeries.C (w i) * PowerSeries.C (u l) := by
    simp only [Finset.mul_sum, mul_assoc, mul_left_comm d]
  exact ⟨-t - ψ ρ * r, by linear_combination c1 + c2 + d * c + ψ ρ * e⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
theorem y1_L {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) {ev : FreePowerSeriesRing p h →+* R} (ce : Continuous ev)
    (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) : ∃ L : (FreeGeneratorIndex h → R) →ₗ[R] ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (∀ w, (L w).1 ∘ x = y1P o (ev ∘ X) w) ∧
      L 0 = 0 ∧ ∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), L (c.1 ∘ x) = ev (X o) • c := by
  choose c m e using fun i => f2 (y1P o (ev ∘ X) (Pi.single i 1))
  let L := (Pi.basisFun R _).constr R fun i => (⟨c i, m i⟩ : ContinuousTwistedCocycles _)
  have a : ∀ w, (L w).1 ∘ x = y1P o (ev ∘ X) w := LinearMap.congr_fun (f := LinearMap.funLeft R R x ∘ₗ (ContinuousTwistedCocycles _).subtype ∘ₗ L) ((Pi.basisFun R _).ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis, Pi.basisFun_apply]; exact e i)
  have j : ∀ c c' : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c.1 ∘ x = c'.1 ∘ x → c = c' := fun c c' e => Subtype.ext (funext fun y => by
    obtain ⟨α, k⟩ := f1 y
    simp only [k _ _ ce _ c.2, k _ _ ce _ c'.2, show ∀ i, c.1 (x i) = c'.1 (x i) from congrFun e])
  exact ⟨L, a, L.map_zero, fun c => j _ _ (by rw [a, projection_eq_smul_sub, smul_zero, sub_zero]; rfl)⟩
theorem span_isInducedOnSpanQuotient_eq_top {K : Type} [Field K] {ev : FreePowerSeriesRing p h →+* K} (inj : Function.Injective ev) {G : Set (Q → Q)} (gr : FreeGramDetNeZero G x χ) (jm : ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∃ J t δ, IsFreeFoxMatrix x χ k J t δ)
    (kb : ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ k' ∈ HomologyTrivialStabilizer₂ p G O, k ∘ k' ∈ HomologyTrivialStabilizer₂ p G O ∧ ∀ J t δ J' t' δ' J'' t'' δ'', IsFreeFoxMatrix x χ k J t δ → IsFreeFoxMatrix x χ k' J' t' δ' → IsFreeFoxMatrix x χ (k ∘ k') J'' t'' δ'' → J *ᵥ X = X ∧ J'' = J' * J) :
    Submodule.span K {A | ∃ k : {z : (O → O) × Matrix _ _ (FreePowerSeriesRing p h) // z.1 ∈ HomologyTrivialStabilizer₂ p G O ∧ ∃ t δ, IsFreeFoxMatrix x χ z.1 z.2 t δ}, isInducedOnSpanQuotient (ev ∘ X) (k.1.2.map ev) A} = ⊤ := by
  obtain ⟨k, t, kT, kJ, t0⟩ := gr
  obtain ⟨⟨β⟩, ka⟩ := exists_quotient_map_trace_det K h (ev ∘ X) ⟨0, ((map_ne_zero_iff _ inj).2 (freePowerSeriesRing_X_ne_zero _)).isUnit⟩
  have := Module.Finite.of_basis β
  have ac {k} (m : k ∈ HomologyTrivialStabilizer₂ p G O) {J t δ} (j : IsFreeFoxMatrix x χ k J t δ) : ∃ A, isInducedOnSpanQuotient (ev ∘ X) (J.map ev) A ∧ LinearMap.trace _ _ A = ev t := by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    have e := ((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1
    obtain ⟨-, -, rfl, -⟩ := j
    obtain ⟨A, d, f, -⟩ := ka (J.map ev) (funext fun i => (RingHom.map_mulVec ev J _ i).symm.trans (congrArg ev (congrFun e i)))
    exact ⟨A, d, by rw [f, map_sub, map_one, AddMonoidHom.map_trace]⟩
  choose J s δ j using fun i => jm _ (kT i)
  choose A a _ using fun i => ac (kT i) (j i)
  refine (span_top_iff_trace_gram_det_ne_zero (by rw [Module.finrank_eq_card_basis β, Fintype.card_fin])).2 ⟨A, fun i => ⟨⟨(k i, J i), kT i, _, _, j i⟩, a i⟩, fun z => t0 (inj ?_)⟩
  rw [map_zero, ← z, RingHom.map_det]
  congr 1
  ext i l
  obtain ⟨J', δ', j'⟩ := kJ i l
  obtain ⟨B, e, e'⟩ := ac (kb _ (kT i) _ (kT l)).1 j'
  refine e'.symm.trans (congrArg _ (LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun w => ?_)))
  rw [e, ((kb _ (kT i) _ (kT l)).2 _ _ _ _ _ _ _ _ _ (j i) (j l) j').2, Matrix.map_mul, ← mulVec_mulVec, ← a, ← a]
  rfl
end ProPGrothendieck.IR.LogKillsPowerClasses.Z
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses.Z
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
section
variable {V R F : Type} [Group V] [CommRing R] [Field F] {h : ℕ} {o : FreeGeneratorIndex h} {x : FreeGeneratorIndex h → V} {χ ψ : V →* R} {φ : R →+* PowerSeries F} {Y : FreeGeneratorIndex h → PowerSeries F} {ξ z : FreeGeneratorIndex h → F}
  (hY : ∀ i, φ (ψ (x i) * χ (x i) - 1) = Y i)
include hY
theorem cocycle_eq_smul_of_vanish_on_commutator (n : ξ o ≠ 0) (y0 : y1c 0 Y = ξ) {b : V → R} (hb : ∀ s t, b (s * t) = b s + ψ s * χ s * b t) (k : ∀ y ∈ commutator V, b y = 0) : ∃ a : PowerSeries F, φ ∘ b ∘ x = a • Y :=
  y1_min n y0 fun i j => by
    have := congrArg φ ((y1_par (ψ := ψ * χ) hb (x i) (x j)).symm.trans (k _ (Subgroup.commutator_mem_commutator trivial trivial)))
    rwa [map_sub, map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, hY, hY, map_zero, sub_eq_zero] at this
omit hY in
theorem constantVector_eq_C_comp (w : FreeGeneratorIndex h → F) : y1C w = (PowerSeries.C : F →+* PowerSeries F) ∘ w := funext (constantVector_apply w)
omit hY in
theorem projection_smul_constantVector (i) (a : PowerSeries F) : y1P o (a • y1C z) (Pi.single i 1) = a • y1C (y1P o z (Pi.single i 1)) := by
  rw [constantVector_eq_C_comp (y1P _ _ _), map_projection_single, ← constantVector_eq_C_comp, projection_eq_smul_sub, projection_eq_smul_sub, smul_zero, smul_zero, sub_zero, sub_zero, Pi.smul_apply, smul_assoc]
end
theorem cocycle_pair_equations {p : ℕ} [Fact p.Prime] {h : ℕ} {o : FreeGeneratorIndex h} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h} (u : IsUniversalFreeCharacter x χ) (c0 : ∀ y, constantCoeff (χ y) = 1)
    (fz : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R), Continuous ev → ∀ w, ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w)
    (f2 : ∀ y, ∃ (α : _ → FreePowerSeriesRing p h) (β : Matrix _ _ (MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p])), ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
      (e : _ →+* R) (e₁ e₂ e₃ : FreePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
      c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j))
    {e₁ e₂ e₃ : FreePowerSeriesRing p h →+* MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]} {σ : _ →+* FreePowerSeriesRing p h} (c1 : Continuous e₁) (c2 : Continuous e₂) (c3 : Continuous e₃) (cs : Continuous σ) (v1 : ∀ i, e₁ (X i) = X (i, true))
    (v2 : ∀ i, e₂ (X i) = X (i, false)) (v3 : ∀ i, e₃ (X i) = (1 + X (i, false)) * (1 + X (i, true)) - 1) (vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0)
    (q3 : ∀ y, e₃ (χ y) = e₂.toMonoidHom.comp χ y * e₁.toMonoidHom.comp χ y) {F : Type} [Field F] {φ : _ →+* PowerSeries F} {ι : FreePowerSeriesRing p h →+* F} (p1 : ∀ f, φ (e₁ f) = PowerSeries.C (ι f))
    (p3 : ∀ f, PowerSeries.coeff 0 (φ f) = ι (σ f)) (p4 : ∀ f, σ (e₃ f) = f) (n : (ι ∘ X) o ≠ 0) {N : Set (O → O)} {d}
    {S : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → O → _} (hS : ∀ v c, Continuous (S v c) ∧ (∀ x y, S v c (x * y) = S v c x + e₂.toMonoidHom.comp χ x * e₁.toMonoidHom.comp χ x * S v c y + d * v.1 x * e₁.toMonoidHom.comp χ x * c.1 y) ∧
      ∀ y ∈ commutator O, (c.1 = ⇑(e₁.toMonoidHom.comp χ) - 1 → S v c y = d * v.1 y) ∧ ∀ k ∈ N, ∀ v' c', v'.1 = v.1 ∘ k → c'.1 = c.1 ∘ k → S v' c' y = S v c (k y))
    {T : (_ → PowerSeries F) → (_ → PowerSeries F) → _ → PowerSeries F} {κ : PowerSeries F} (tv : ∀ v c W U, φ ∘ v.1 ∘ x = (PowerSeries.X : PowerSeries F) • W → φ ∘ c.1 ∘ x = U → T W U = κ • φ ∘ S v c ∘ x)
    {v : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ)} {c : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ)} {w t} (av : φ ∘ v.1 ∘ x = (PowerSeries.X : PowerSeries F) • y1C w) (ac : φ ∘ c.1 ∘ x = y1C t) (q : mu (ι ∘ X) t = 0) :
    (∃ a : PowerSeries F, T (y1C w) (y1C (ι ∘ X)) - (κ * (φ d * PowerSeries.X)) • y1C ((1 + ι ∘ X) * w) = a • (φ.comp e₃) ∘ X) ∧
    (∃ r, mu ((φ.comp e₃) ∘ X) (T (y1C w) (y1C t)) + κ * (φ d * PowerSeries.X) * PowerSeries.C (mu ((1 + ι ∘ X) * w) t) = κ * (φ d * PowerSeries.X) * PowerSeries.X * r) ∧
    ∀ k ∈ N, Continuous k → (∀ y z, k (y * z) = k y * k z) → (∀ y, χ (k y) = χ y) → ∀ J : Matrix _ _ (FreePowerSeriesRing p h), (∀ i, IsFreeFoxVector x χ (k (x i)) (J i)) → ∃ (a : PowerSeries F) (r : _ → PowerSeries F),
      J.map (φ.comp e₃) *ᵥ T (y1C w) (y1C t) + (κ * (φ d * PowerSeries.X)) • y1C ((J.map fun f => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) f).snd) *ᵥ t) - T (J.map (φ.comp e₂) *ᵥ y1C w) (y1C (J.map ι *ᵥ t)) -
        (κ * (φ d * PowerSeries.X) * PowerSeries.X) • r = a • (φ.comp e₃) ∘ X := by
  have k1 : Continuous (e₁.toMonoidHom.comp χ) := c1.comp u.2.2.1
  have y0 : y1c 0 ((φ.comp e₃) ∘ X) = ι ∘ X := funext fun i => (p3 _).trans (congrArg ι (p4 _))
  have hY : ∀ i, φ (e₂.toMonoidHom.comp χ (x i) * e₁.toMonoidHom.comp χ (x i) - 1) = ((φ.comp e₃) ∘ X) i := fun i => by rw [← q3]; simp [u.2.2.2]
  have a1 : ∀ i, φ (e₁.toMonoidHom.comp χ (x i)) = PowerSeries.C (1 + (ι ∘ X) i) := fun i => (p1 _).trans (by simp [u.2.2.2])
  have hv := (mem_Zc_iff_continuous_cocycle.1 v.2).2
  have av' : ∀ i, φ (v.1 (x i)) = PowerSeries.X * PowerSeries.C (w i) := congrFun av
  have ac' : ∀ i, φ (c.1 (x i)) = PowerSeries.C (t i) := congrFun ac
  obtain ⟨r, ob⟩ : ∃ r, mu ((φ.comp e₃) ∘ X) (φ ∘ S v c ∘ x) + φ d * PowerSeries.X * PowerSeries.C (mu ((1 + ι ∘ X) * w) t) = φ d * PowerSeries.X * PowerSeries.X * r := ⟨0, by simp [mu]⟩
  refine ⟨?_, ⟨r, ?_⟩, ?_⟩
  · let c₀ : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) := ⟨_, character_sub_one_mem_Zc k1⟩
    obtain ⟨s, e⟩ := cocycle_eq_smul_of_vanish_on_commutator hY n y0 (b := fun y => S v c₀ y - d * (e₁.toMonoidHom.comp χ y * v.1 y)) (fun s t => by simp only [(hS v c₀).2.1, hv, map_mul, c₀]; ring) fun y m => by
      rw [((hS v c₀).2.2 y m).1 rfl, show e₁.toMonoidHom.comp χ y = 1 from map_eq_one_of_mem_closure_commutator _ k1 (subset_closure m), one_mul, sub_self]
    rw [tv v c₀ _ _ av (funext fun i => by simpa [c₀, u.2.2.2, constantVector_apply] using p1 (X i)), mul_smul, ← smul_sub]
    refine ⟨_ * s, (congrArg _ (Eq.trans (funext fun i => ?_) e)).trans (mul_smul ..).symm⟩
    simp only [Function.comp, map_sub, map_mul, a1, av', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, constantVector_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply]
    ring
  · rw [tv v c _ _ av ac, ← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, smul_eq_mul]
    linear_combination κ * ob
  intro k m kc km kχ J j
  let v' : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) := ⟨_, comp_mem_continuousTwistedCocycles₂ kc km (fun y => congrArg e₂ (kχ y)) v.2⟩
  let c' : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) := ⟨_, comp_mem_continuousTwistedCocycles₂ kc km (fun y => congrArg e₁ (kχ y)) c.2⟩
  obtain ⟨s, e⟩ := cocycle_eq_smul_of_vanish_on_commutator hY n y0 (b := fun y => S v c (k y) - S v' c' y) (fun s t => by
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
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sub, hr, constantVector_apply]
    change _ * ((φ.comp e₃) ∘ J i ⬝ᵥ _) + _ * PowerSeries.C ((fun l => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) (J i l)).snd) ⬝ᵥ t) - _ - _ = _
    ring
  · rw [← mulVec_smul, ← av]
    exact (congrArg φ (j i _ _ c2 _ v.2)).trans (by simp [mulVec, dotProduct])
  · exact (congrArg φ (j i _ _ c1 _ c.2)).trans (by simp [mulVec, dotProduct, constantVector_apply, p1, ac'])
end ProPGrothendieck.IR.LogKillsPowerClasses.Z
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
set_option maxHeartbeats 600000 in
theorem y1_of (f2 : F2) (rk : FreeRankInPowerSeriesRing) : Y1 := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf hi hG O h x χ cr u χ₁ χ₂ k1 k2 hχ ir r2 ⟨d, S, d0, hS⟩
  obtain ⟨f1, fz, -⟩ := foxVectorStatement_holds p Q g a G hp pp sf hi hG O h x χ cr u
  obtain ⟨h2, k0, kb⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g a G hp pp sf hi hG O h x χ cr u
  have jm := fun k m => (foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a G hp pp sf hi hG O h x χ cr u k m).1
  have gr := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a G hp pp sf hi hG O h x χ cr u).1 ir
  obtain ⟨κ, γ, ii, hκ, dt⟩ := (rk p Q g a G hp pp sf hi hG O h x χ cr u _ le_rfl).1 r2
  replace f2 := f2 p Q g a G hp pp sf hi hG O h x χ cr u
  let o : FreeGeneratorIndex h := 0
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  have eq : ∀ (ev : FreePowerSeriesRing p h →+* MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p]) (ψ : O →* _), Continuous ev → Continuous ψ → (∀ i, ev (X i) = ψ (x i) - 1) → ev.toMonoidHom.comp χ = ψ :=
    fun ev ψ c d e => MonoidHom.ext (mk_dense (proP_of_isOpen_subgroup₅ pp u.1) u.2.1 ((ev.toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq (c.comp u.2.2.1) d) fun i => show ev (χ (x _)) = ψ (x _) by simp [u.2.2.2, e])
  obtain ⟨e₁, c1, v1⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, true)) (by simp)
  obtain ⟨e₂, c2, v2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => X (i, false)) (by simp)
  obtain ⟨e₃, c3, v3⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : FreeGeneratorIndex h => (1 + X (i, false)) * (1 + X (i, true)) - 1) (by simp)
  obtain ⟨σ, cs, vs⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun s : FreeGeneratorIndex h × Bool => if s.2 then X s.1 else 0) fun s => by split_ifs <;> simp
  replace vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0 := fun i => ⟨vs _, vs _⟩
  have q3 : ∀ y, e₃ (χ y) = χ₂ y * χ₁ y := DFunLike.congr_fun (eq e₃ (χ₂ * χ₁) c3 (k2.mul k1) fun i => by simp [v3, hχ])
  obtain rfl := eq e₁ χ₁ c1 k1 fun i => by simp [v1, hχ]
  obtain rfl := eq e₂ χ₂ c2 k2 fun i => by simp [v2, hχ]
  obtain ⟨F, _, φ, ι, z, p0, p1, p2, p3, p4, p5⟩ := Z.y1_ring o c1 c3 cs v1 v3 vs
  have s2 : ∀ f, σ (e₂ f) = C (constantCoeff f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := σ.comp e₂) (e' := C.comp constantCoeff) (cs.comp c2) (continuous_C.comp (continuous_constantCoeff _)) fun i => by simp [v2, vs])
  have gz : ∀ f i, ι f * z i = 0 → f = 0 := fun f i e => by simpa using congrFun (p5 (Pi.single i f) (by rwa [show ι ∘ Pi.single i f = Pi.single i (ι f) from funext fun j => by simp [Pi.single_apply, apply_ite ι], single_dotProduct])) i
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun f e => gz f o (by rw [e, zero_mul])
  have n : (ι ∘ X) o ≠ 0 := (map_ne_zero_iff _ inj).2 (Z.freePowerSeriesRing_X_ne_zero _)
  have n' : z o ≠ 0 := fun e => one_ne_zero (gz 1 _ (by rw [e, mul_zero]))
  have c0 : ∀ y, constantCoeff (χ y) = 1 := fun y => by
    obtain ⟨α, -, e⟩ := f1 y
    simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff e
  obtain ⟨L₁, l1, -, l1''⟩ := Z.y1_L o (fun y => (f1 y).imp fun _ => And.left) c1 (fz _ _ c1)
  obtain ⟨L₂, l2, -, l2''⟩ := Z.y1_L o (fun y => (f1 y).imp fun _ => And.left) c2 (fz _ _ c2)
  obtain ⟨T, hT⟩ := exists_bilinear_baseChange φ ((S.compl₁₂ L₂ L₁).compr₂ (LinearMap.funLeft _ _ x))
  replace hT : ∀ w u, T (φ ∘ w) (φ ∘ u) = φ ∘ S (L₂ w) (L₁ u) ∘ x := hT
  have tv : ∀ (v : ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ)) (c : ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ)) W U, φ ∘ v.1 ∘ x = (PowerSeries.X : PowerSeries F) • W → φ ∘ c.1 ∘ x = U →
      T W U = (PowerSeries.C (z o * ι (X o)) : PowerSeries F) • φ ∘ S v c ∘ x := fun v c W U a b => Z.y1_can _ _ (by
    rw [← LinearMap.smul_apply, ← map_smul, ← a, ← b, hT, l1'', l2'']
    funext i
    simp only [map_smul, LinearMap.smul_apply, Function.comp, Pi.smul_apply, smul_eq_mul, map_mul, p1, v2, p2]
    ring)
  have x1 : φ ∘ e₁ ∘ X = (1 : PowerSeries F) • Z.y1C (ι ∘ X) := funext fun i => (p1 _).trans (one_mul _).symm
  have x2 : φ ∘ e₂ ∘ X = (PowerSeries.X : PowerSeries F) • Z.y1C z := funext fun i => (congrArg φ (v2 i)).trans (p2 i)
  have y0 : Z.y1c 0 ((φ.comp e₃) ∘ X) = ι ∘ X := funext fun i => (p3 _).trans (congrArg ι (p4 _).1)
  let N := {z : (O → O) × Matrix _ _ (FreePowerSeriesRing p h) // z.1 ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O ∧ ∃ t δ, IsFreeFoxMatrix x χ z.1 z.2 t δ}
  have jx : ∀ k : N, k.1.2 *ᵥ X = X := fun ⟨⟨k, J⟩, m, _, _, j⟩ => by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    exact ((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1
  obtain ⟨D, hD⟩ : ∃ D : N → (FreeGeneratorIndex h → F) →ₗ[F] Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F, ∀ k w, D k w = k.1.2.map fun f => (firstOrderFlowHom ι ((1 + ι ∘ X) * w) f).snd :=
    ⟨fun k => ∑ i, (LinearMap.proj i ∘ₗ LinearMap.mulLeft F (1 + ι ∘ X)).smulRight (k.1.2.map fun f => ι (CompatibilityTheory.MvPowerSeries.pderiv _ i f)), fun k w => Matrix.ext fun i j => by simp [firstOrderFlowHom_snd, Matrix.sum_apply]⟩
  refine (Z.y1_cor (E := LinearMap.mulLeft F (1 + ι ∘ X)) (J := fun k : N => k.1.2.map ι) (D := D) (J₂ := fun k => k.1.2.map (φ.comp e₂)) (J₃ := fun k => k.1.2.map (φ.comp e₃)) (T := T)
    (d := PowerSeries.C (z o * ι (X o)) * (φ d * PowerSeries.X)) n n' y0 (funext fun i => (p4 _).2.trans (firstOrderFlowHom_X_snd ..)) (fun k => Matrix.ext fun i j => (p3 _).trans (congrArg ι (p4 _).1))
    (fun k => hD k z ▸ Matrix.ext fun i j => (p4 _).2) (fun k => funext fun i => (RingHom.map_mulVec _ _ _ i).symm.trans (congrArg _ (congrFun (jx k) i)))
    (fun ⟨⟨k, J⟩, _, _, _, j⟩ => Matrix.ext fun i l => (p3 _).trans (by rw [s2, show constantCoeff (J i l) = _ from congrFun₂ j.2.1 i l]; simp [one_apply, apply_ite ι, apply_ite C]))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (Z.span_isInducedOnSpanQuotient_eq_top inj gr jm kb)
    (mul_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).2 (mul_ne_zero n' n)) (mul_ne_zero ((map_ne_zero_iff _ p0).2 d0) PowerSeries.X_ne_zero)) (Z.y1_bas n n' ?_)).elim fun e ⟨l, hl, H⟩ => ?_
  swap
  · have x0 : ∀ i, (1 + X i : FreePowerSeriesRing p h) ≠ 0 := fun i e => by simpa using congrArg constantCoeff e
    have k : ∀ j w, Z.mu z w = 0 → ι ∘ (fun i => (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (γ j)) ⬝ᵥ (l w • z + e • w) = 0 := fun j w q => by
      obtain ⟨m, J, t, δ, jj, r⟩ := hκ j
      have H := H w q
      generalize l w • z + e • w = v at H
      simp only [hD] at H
      rw [show LinearMap.mulLeft F (1 + ι ∘ X) v = _ from funext fun i => (firstOrderFlowHom_X_snd ι ((1 + ι ∘ X) * v) i).symm] at H
      obtain ⟨-, j0, rfl, j2⟩ := id jj
      have := Z.y1_def (o := o) (firstOrderFlowHom ι ((1 + ι ∘ X) * v)) n H h2 ⟨(κ j, J), m, _, _, jj⟩ (jx _) j2 r (isUnit_iff_constantCoeff.2 (by rw [RingHom.map_det, RingHom.mapMatrix_apply, j0, det_one]; exact isUnit_one))
      exact (Finset.sum_congr rfl fun i _ => by simp [mul_right_comm]).trans this
    refine Z.y1_end ι z p5 _ _ (i := ii 0) (j := ii 1) (fun r => dt (mul_left_cancel₀ (mul_ne_zero (x0 (ii 0)) (x0 (ii 1))) ?_)) e l hl fun w q => ⟨k 0 w q, k 1 w q⟩
    simp only [det_fin_two, of_apply]
    linear_combination r
  rintro i j w t rfl rfl
  have av : φ ∘ (L₂ (Pi.single i 1)).1 ∘ x = (PowerSeries.X : PowerSeries F) • Z.y1C (Z.y1P o z (Pi.single i 1)) := by rw [l2, Z.map_projection_single, x2, Z.projection_smul_constantVector]
  have ac : φ ∘ (L₁ (Pi.single j 1)).1 ∘ x = Z.y1C (Z.y1P o (ι ∘ X) (Pi.single j 1)) := by rw [l1, Z.map_projection_single, x1, Z.projection_smul_constantVector, one_smul]
  obtain ⟨b1, b2, b3⟩ := Z.cocycle_pair_equations u c0 fz f2 c1 c2 c3 cs v1 v2 v3 vs q3 p1 p3 (fun f => (p4 f).1) n (S := fun v c => S v c) hS (T := fun v c => T v c) tv av ac (Z.free_form_projection_eq_zero o (ι ∘ X) (Pi.single j 1))
  refine ⟨b1, b2, fun ⟨⟨k, J⟩, m, _, _, j⟩ => ?_⟩
  obtain ⟨⟨_, ⟨θ, hθ, rfl⟩, hk⟩, hl⟩ := id m
  replace hk : ∀ y, (k y : Q) = θ y := hk
  rw [hD]
  exact b3 k m (continuous_induced_rng.2 (((hG θ hθ).comp continuous_subtype_val).congr fun y => (hk y).symm)) (fun y z => Subtype.ext (by simp [hk]))
    (fun y => by rw [← inv_mul_cancel_right (k y) y, map_mul, (k0 _).2.1.2 fun l c => by simp [hl l c], one_mul]) J j.1
end ProPGrothendieck.IR.LogKillsPowerClasses

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.MatrixBrackets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.WordRelation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Filter Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf mkL mk_cl s3O s3_X triangular_mul_entries)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
theorem exists_linear_isBoundedBiderivation (an : LogarithmConvergenceBounds₂) {T : Y.F → Y.F} (h : IsBoundedBiderivation T) : ∃ L : Y.F →ₗ[ℂ_[p]] Y.F, (∀ f, HasGeometricDecay f → T f = L f) ∧ IsBoundedBiderivation L := by
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := evS Y) ⟨⟨fun f => T f, fun f g => (h.2.1 _ _ f.2 g.2).1⟩, fun c f => (h.2.2.1 _ f.2).1 c⟩
  replace e : ∀ f, HasGeometricDecay f → L f = T f := fun f m => LinearMap.congr_fun e ⟨f, m⟩
  refine ⟨L, fun f m => (e f m).symm, fun δ a => let ⟨ε, c, C, d⟩ := h.1 δ a
    ⟨ε, c, C, fun M f b => e f ⟨M, δ, a, b⟩ ▸ d M f b⟩, fun f g a b => ⟨map_add _ _ _, by rw [e _ (k0_ac_mul a b), e _ a, e _ b, (h.2.1 f g a b).2]⟩,
    fun f a => ⟨fun _ => map_smul _ _ _, e f a ▸ (h.2.2.1 f a).2⟩, fun O c f o a => e f (mem_evS_of_unipotent an o a) ▸ h.2.2.2.1 O c f o a, fun κ s u v f a b c x y => ?_⟩
  rw [e f a, h.2.2.2.2 κ s u v f a b c]
  exact Finset.sum_congr rfl fun k m => by rw [e _ (b k m).1, e _ (b k m).2]
theorem exists_powerSeries_character_and_cocycle (rp : FamiliesFromGenerators₂) (o : Y.I) : ∃ (ch : Y.Q →* ℂ_[p]⟦X⟧) (c : Y.Q → ℂ_[p]⟦X⟧), (∀ k, ch (Y.z k) = if k = o then 1 + X else 1) ∧ ⇑ch ∈ powerSeriesFunctionSubmodule Y ∧ c ∈ powerSeriesFunctionSubmodule Y ∧
    (∀ T, IsBoundedBiderivation T → ∀ q, B.ConvergesOnOpenPolydisc₄ (σ := Unit) (cf T c q)) ∧ (∀ x y, c (x * y) = c x + ch x * c y) ∧ ∀ k, c (Y.z k) = if k = o then 0 else 1 := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have x1 : X ∈ s3O p Unit := s3_X ()
  let α : Y.I → Matrix (Fin 2) (Fin 2) ℂ_[p]⟦X⟧ := fun k => if k = o then !![1 + X, 0; 0, 1] else !![1, p; 0, 1]
  obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := rp.1 p Y Unit (Fin 2) α fun i k l I => ⟨(show α i k l ∈ s3O p Unit by
    simp only [α]; split_ifs <;> fin_cases k <;> fin_cases l <;> simp [add_mem, x1]) I, show ‖constantCoeff ((α i - 1) k l)‖ < 1 by
    simp only [α]; split_ifs <;> fin_cases k <;> fin_cases l <;> simp [p1]⟩
  replace r2 : ∀ i, ρ (Y.z i) = α i := congrFun r2
  have t : ∀ v, ρ v 1 0 = 0 ∧ ρ v 1 1 = 1 := mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{v | ρ v 1 0 = 0 ∧ ρ v 1 1 = 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (triangular_mul_entries _ _ t).2.2 s⟩, by simp⟩
    ((mk_cl (fun I => (r1 1 0 I).1) fun _ => continuous_const).inter (mk_cl (fun I => (r1 1 1 I).1) fun _ => continuous_const)) fun i => show _ ∧ _ by
      simp only [r2, α]; split_ifs <;> simp
  obtain ⟨ch, h⟩ : ∃ ch : Y.Q →* ℂ_[p]⟦X⟧, ch = (ρ · 0 0) := ⟨⟨⟨(ρ · 0 0), by simp⟩, fun x y => by simp only [map_mul]; exact (triangular_mul_entries _ _ (t y)).1⟩, rfl⟩
  refine ⟨ch, fun q => (p : ℂ_[p])⁻¹ • ρ q 0 1, fun k => ?_, h ▸ (integralFamily_mem_evM rp r1).1 0 0, fun I => (evS Y).smul_mem _ ((integralFamily_mem_evM rp r1).1 0 1 I), fun T g q r a b => ?_, fun x y => ?_, fun k => ?_⟩
  · simp only [h, r2, α]; split_ifs <;> simp
  · obtain ⟨δ, c, d⟩ := (rp.2 p Y Unit _ ρ r1).1 r a b
    obtain ⟨_, -, C, e⟩ := g.1 δ c
    exact ⟨C * ‖(p : ℂ_[p])⁻¹‖, fun I => ((e _ _ (hasAugmentationDecay_smul (p : ℂ_[p])⁻¹ (d 0 1 I))).2 [] q).trans_eq (by simp [mul_assoc])⟩
  · simp only [h, map_mul, (triangular_mul_entries _ _ (t y)).2.1, smul_add, mul_smul_comm]
  · simp only [r2, α]
    split_ifs
    · exact smul_zero _
    · show _ • (p : ℂ_[p]⟦X⟧) = 1
      rw [← map_natCast (C (R := ℂ_[p])), smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ p0, map_one]
theorem cocycle_eq_zero_of_generators_eq_zero₃ {R : Type} [Ring R] {f χ : Y.Q → R} (c : IsClosed {x | f x = 0}) (h : ∀ x y, f (x * y) = f x + χ x * f y) (h1 : χ 1 = 1) (z : ∀ i, f (Y.z i) = 0) : f = 0 :=
  funext (mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | f x = 0}, fun {x y} a b => show f _ = 0 by rw [h, a, b]; simp⟩, by simpa [h1] using h 1 1⟩ c z)
theorem coeff_coefficientwise_apply (T : Y.F →ₗ[ℂ_[p]] Y.F) (c : Y.Q → ℂ_[p]⟦X⟧) (q k) : coeff k (mkL T c q) = T (fun y => coeff k (c y)) q := rfl
variable (an : LogarithmConvergenceBounds₂) {T : Y.F →ₗ[ℂ_[p]] Y.F} (g : IsBoundedBiderivation T) {ch : Y.Q →* ℂ_[p]⟦X⟧} {o : Y.I} (h : ∀ k, ch (Y.z k) = if k = o then 1 + X else 1) (m : ⇑ch ∈ powerSeriesFunctionSubmodule Y)
include an g in
theorem biderivation_const_eq_zero (s) : T (fun _ => s) = 0 := (g.2.2.1 _ (hasGeometricDecay_const an s)).2.2.1 (.const s)
include an g in
theorem biderivation_apply_mul_of_expansion {κ : Type} (s : Finset κ) {u v : κ → Y.F} {f} (a : HasGeometricDecay f) (b : ∀ k, HasGeometricDecay (u k) ∧ HasGeometricDecay (v k)) (c : ∀ x y, f (x * y) = f x + ∑ k ∈ s, u k x * v k y) (x y) :
    T f (x * y) = T f x + ∑ k ∈ s, (T (u k) x * v k y + u k x * T (v k) y) := by
  simpa [biderivation_const_eq_zero an g] using g.2.2.2.2 _ s.insertNone (·.elim f u) (·.elim (fun _ => 1) v) f a (by rintro (_ | k) -; exacts [⟨a, hasGeometricDecay_const an 1⟩, b k]) (by simpa using c) x y
include an g m in
theorem coefficientwise_cocycle_mul {c} (n : c ∈ powerSeriesFunctionSubmodule Y) (z : ∀ x y, c (x * y) = c x + ch x * c y) (x y) : mkL T c (x * y) = mkL T c x + (mkL T ch x * c y + ch x * mkL T c y) := ext fun k => by
  simp only [map_add, coeff_mul, coeff_coefficientwise_apply, ← Finset.sum_add_distrib]
  exact biderivation_apply_mul_of_expansion an g _ (mem_powerSeriesFunctionSubmodule_iff.1 n k) (fun j : ℕ × ℕ => ⟨mem_powerSeriesFunctionSubmodule_iff.1 m j.1, mem_powerSeriesFunctionSubmodule_iff.1 n j.2⟩) (fun x y => by rw [z, map_add, coeff_mul]) x y
theorem coefficientwise_derivative (c : Y.Q → ℂ_[p]⟦X⟧) : (∀ q, mkL T (fun y => derivative (R := ℂ_[p]) (c y)) q = derivative (R := ℂ_[p]) (mkL T c q)) ∧ (c ∈ powerSeriesFunctionSubmodule Y → (fun y => derivative (R := ℂ_[p]) (c y)) ∈ powerSeriesFunctionSubmodule Y) := by
  refine ⟨fun q => ext fun k => ?_, fun a => mem_powerSeriesFunctionSubmodule_iff.2 fun k => ?_⟩ <;> simp only [coeff_derivative, coeff_coefficientwise_apply, mul_comm _ ((k : ℂ_[p]) + 1)]
  exacts [congrFun (T.map_smul _ _) q, (evS Y).smul_mem _ (mem_powerSeriesFunctionSubmodule_iff.1 a (k + 1))]
include h m
theorem constantCoeff_character_eq_one₃ (q) : constantCoeff (ch q) = 1 := mem_closed_submonoid_of_generators₂ Y.pro Y.fr ((constantCoeff.toMonoidHom.comp ch).eqLocusM 1) (isClosed_eq (continuous_of_Ac (m 0)) continuous_const) (fun k => by
  show constantCoeff (ch (Y.z k)) = 1
  rw [h]; split_ifs <;> simp) q
variable {l : Y.F} (l1 : HasGeometricDecay l) (l2 : ∀ x y, l (x * y) = l x + l y) (l3 : ∀ k, l (Y.z k) = if k = o then 1 else 0)
include l1 l2 l3
theorem one_add_X_mul_derivative_character₂ (q) : (1 + X) * derivative (R := ℂ_[p]) (ch q) = l q • ch q := mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{q | (1 + X) * derivative (R := ℂ_[p]) (ch q) = l q • ch q}, fun {x y} a b => by
  simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz, smul_eq_mul, l2, smul_eq_C_mul, map_add] at *
  linear_combination ch x * b + ch y * a⟩, by simp [show l 1 = 0 by simpa using l2 1 1]⟩
  (mk_cl (fun I => continuous_of_Ac ((powerSeriesFunctionSubmodule Y).smul_mem (1 + X) ((coefficientwise_derivative (T := 0) _).2 m) I)) fun I => (continuous_of_Ac l1).mul (continuous_of_Ac (m I))) (fun k => by
    show _ * derivative (R := _) (ch (Y.z k)) = l (Y.z k) • ch (Y.z k)
    rw [h, l3]; split_ifs <;> simp) q
include an g
theorem exists_coefficientwise_character_eq_mul (q) : ∃ μ, mkL T ch q = μ * ch q ∧ constantCoeff μ = 0 ∧ (1 + X) * derivative (R := ℂ_[p]) μ = C (T l q) := by
  have i : ch q⁻¹ * ch q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have a := one_add_X_mul_derivative_character₂ h m l1 l2 l3 q⁻¹
  have b : (1 + X) * derivative (R := ℂ_[p]) (mkL T ch q) = T l q • ch q + l q • mkL T ch q := by
    rw [← (coefficientwise_derivative _).1, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, show _ • _ = fun q => l q • ch q from funext (one_add_X_mul_derivative_character₂ h m l1 l2 l3)]
    exact ext fun k => congrFun (g.2.1 l _ l1 (mem_powerSeriesFunctionSubmodule_iff.1 m k)).2 q
  have c : l q⁻¹ = -l q := by have := l2 q⁻¹ q; have := l2 1 1; rw [inv_mul_cancel, mul_one] at *; grind
  refine ⟨mkL T ch q * ch q⁻¹, by rw [mul_assoc, i, mul_one], ?_, ?_⟩
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_coefficientwise_apply, coeff_zero_eq_constantCoeff, show (fun y => constantCoeff (ch y)) = fun _ => 1 from funext (constantCoeff_character_eq_one₃ h m), biderivation_const_eq_zero an g, Pi.zero_apply, zero_mul]
  · simp only [Derivation.leibniz, smul_eq_mul, smul_eq_C_mul, c, map_neg] at *
    linear_combination mkL T ch q * a + ch q⁻¹ * b + C (T l q) * i
theorem grading_commutator_at_first_generator (e : T l = l) {b : Y.I} (ob : b ≠ o ∧ ∀ i ≠ o, i = b) {c} (n : c ∈ powerSeriesFunctionSubmodule Y) (z : ∀ x y, c (x * y) = c x + ch x * c y) (v : ∀ k, c (Y.z k) = if k = o then 0 else 1) {x : Y.Q}
    (r : ∀ d : Y.Q → ℂ_[p]⟦X⟧, (∀ x y, d (x * y) = d x + ch x * d y) → d x = X * d (Y.z b)) {s} (e1 : mkL T c x = X * C s) (e2 : constantCoeff (mkL T c (Y.z b)) = 1) :
    ∃ u : ℂ_[p]⟦X⟧, constantCoeff u = 1 ∧ (1 + X) * derivative (R := ℂ_[p]) (X * u) = 1 ∧ ∀ U : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation U → U l = 0 → mkL U c x = 0 →
      (1 + X) * u * (X * derivative (R := ℂ_[p]) (u ^ 2 * mkL U c (Y.z o))) = u ^ 2 * (mkL U (mkL T c) (Y.z o) - mkL T (mkL U c) (Y.z o)) := by
  obtain ⟨Λ, -, a1, a2⟩ := exists_coefficientwise_character_eq_mul an g h m l1 l2 l3 (Y.z o)
  rw [e, l3, if_pos rfl, map_one] at a2
  have a3 : ∀ q, mkL T ch q = (1 + X) * Λ * derivative (R := ℂ_[p]) (ch q) := fun q => by
    obtain ⟨μ, b1, b2, b3⟩ := exists_coefficientwise_character_eq_mul an g h m l1 l2 l3 q
    rw [b1, A.eq_of_one_add_X_mul_derivative (a := μ) (b := l q • Λ) (by rw [b3, e, Derivation.map_smul, mul_smul_comm, a2, smul_eq_C_mul, mul_one]) (by simp [b2, a1]), mul_right_comm,
      one_add_X_mul_derivative_character₂ h m l1 l2 l3, smul_mul_assoc, smul_mul_assoc, mul_comm]
  obtain ⟨u, rfl⟩ := X_dvd_iff.2 a1
  have u1 : constantCoeff u = 1 := by simpa using congrArg constantCoeff a2
  have o1 : (fun _ => 1) ∈ powerSeriesFunctionSubmodule Y := mem_powerSeriesFunctionSubmodule_iff.2 fun k => hasGeometricDecay_const an (coeff k 1)
  have k : ∀ U : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation U → ∀ d ∈ powerSeriesFunctionSubmodule Y, (∀ x y, d (x * y) = d x + ch x * d y) → X * mkL U d (Y.z o) = d x * mkL U c (Y.z o) + d (Y.z o) * mkL U ch (Y.z o) := fun U g d n' z' => by
    have := cocycle_eq_zero_of_generators_eq_zero₃ (χ := ch) (f := (X : ℂ_[p]⟦X⟧) • d - (d x • c + d (Y.z o) • (⇑ch - fun _ => 1))) (mk_cl (fun I => continuous_of_Ac (sub_mem ((powerSeriesFunctionSubmodule Y).smul_mem _ n') (add_mem ((powerSeriesFunctionSubmodule Y).smul_mem _ n)
      ((powerSeriesFunctionSubmodule Y).smul_mem _ (sub_mem m o1))) I)) fun _ => continuous_const) (fun x y => by simp [z, z']; ring) (map_one _) fun i => by
        obtain rfl | y := eq_or_ne i o
        · simp [h, v, mul_comm]
        · simp [h, v, ob.2 i y, ob.1, r d z']
    simpa [show mkL U (fun _ => (1 : ℂ_[p]⟦X⟧)) (Y.z o) = 0 from ext fun k => congrFun (biderivation_const_eq_zero an g _) _] using congrArg (mkL U · (Y.z o)) (sub_eq_zero.1 this)
  have z1 : ∀ a b, (mkL T c - ((1 + X) * (X * u)) • fun q => derivative (R := ℂ_[p]) (c q)) (a * b) = _ + ch a * _ := fun a b => show _ = (mkL T c a - ((1 + X) * (X * u)) * derivative (R := ℂ_[p]) (c a)) +
      _ * (mkL T c b - ((1 + X) * (X * u)) * derivative (R := ℂ_[p]) (c b)) by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coefficientwise_cocycle_mul an g m n z, a3, z, map_add, Derivation.leibniz]; ring
  have cx : c x = X := by simp [r c z, v, ob.1]
  have s2 := r _ z1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cx, e1, v, if_neg ob.1, derivative_X, Derivation.map_one_eq_zero] at s2
  replace s2 : s = 2 := by
    have := congrArg constantCoeff (mul_left_cancel₀ X_ne_zero (show X * (C s - (1 + X) * u) = X * mkL T c (Y.z b) by linear_combination s2))
    simp [u1, e2] at this; linear_combination this
  refine ⟨u, u1, a2, fun U g' t t' => mul_left_cancel₀ X_ne_zero ?_⟩
  have t1 : ∀ q, mkL U ch q = 0 := fun q => by
    obtain ⟨μ, b1, b2, b3⟩ := exists_coefficientwise_character_eq_mul an g' h m l1 l2 l3 q
    rw [b1, A.eq_of_one_add_X_mul_derivative (a := μ) (b := 0) (by simp [b3, t]) (by simp [b2]), zero_mul]
  have k1 := k T g (mkL U c) (fun I => hasGeometricDecay_of_isBoundedBiderivation g' (n I)) fun a b => by rw [coefficientwise_cocycle_mul an g' m n z, t1, zero_mul, zero_add]
  have k2 := k U g' _ (sub_mem (show mkL T c ∈ powerSeriesFunctionSubmodule Y from fun I => hasGeometricDecay_of_isBoundedBiderivation g (n I)) (Submodule.smul_mem _ _ ((coefficientwise_derivative (T := 0) _).2 n))) z1
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (coefficientwise_derivative _).1, t1, t', a3, h, if_true, cx, e1, s2, map_add, derivative_X, Derivation.map_one_eq_zero, map_ofNat,
    Derivation.leibniz, sq] at k1 k2 a2 ⊢
  linear_combination u ^ 2 * k1 - u ^ 2 * k2 + 2 * X * u ^ 2 * mkL U c (Y.z o) * a2
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

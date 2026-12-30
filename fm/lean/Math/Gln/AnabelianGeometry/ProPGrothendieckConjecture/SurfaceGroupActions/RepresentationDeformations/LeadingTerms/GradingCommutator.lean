import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.SummableOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.LinearUniqueness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.M
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
abbrev nbS (Y : Fr p) : Submodule ℂ_[p]⟦X⟧ (Y.Q → ℂ_[p]⟦X⟧) := evR Y Unit (evS Y)
def nbG (c : Y.Q → ℂ_[p]⟦X⟧) : Prop := ∀ r < (1 : ℝ), 0 < r → ∃ M, ∃ δ < 1, ∀ k, HasGeometricDifferenceBound (M * r⁻¹ ^ k) δ fun q => coeff k (c q)
theorem mem_iff_coeff_isAnalyticFunction {c : Y.Q → ℂ_[p]⟦X⟧} : c ∈ nbS Y ↔ ∀ k, IsAnalyticFunction₂ fun q => coeff k (c q) := ⟨fun h _ => h _, fun h I => Finsupp.unique_single I ▸ h _⟩
theorem nbG.mem {c : Y.Q → ℂ_[p]⟦X⟧} (h : nbG c) : c ∈ nbS Y := let ⟨_, δ, a, b⟩ := h 2⁻¹ (by norm_num) (by norm_num); mem_iff_coeff_isAnalyticFunction.2 fun k => ⟨_, δ, a, b k⟩
theorem continuous_of_ac {f : Y.F} (h : IsAnalyticFunction₂ f) : Continuous f := let ⟨_, _, _, a⟩ := h; a.1
theorem isClosed_zero_set_of_analytic_coeff : ∀ c ∈ nbS Y, IsClosed {v | c v = 0} := fun _ h => mk_cl (fun I => continuous_of_ac (h I)) fun _ => continuous_const
theorem coeff_mkL (T : Y.F →ₗ[ℂ_[p]] Y.F) (c : Y.Q → ℂ_[p]⟦X⟧) (q k) : coeff k (mkL T c q) = T (fun y => coeff k (c y)) q := rfl
theorem exists_character_cocycle_family (rp : FamiliesDerivationsFromGenerators) (o : Fin Y.g) (v : Y.I) (n : v ≠ .inr o) : ∃ (ch : Y.Q →* ℂ_[p]⟦X⟧) (c : Y.Q → ℂ_[p]⟦X⟧), ((∀ k, ch (Y.z k) = if k = .inl o then 1 + X else 1) ∧ nbG ch) ∧
    nbG c ∧ (∀ x y, c (x * y) = c x + ch x * c y) ∧ ∀ k, c (Y.z k) = if k = v then 1 else 0 := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have x1 : X ∈ s3O p Unit := s3_X ()
  obtain ⟨α, β, e, m⟩ := triangular_generators_entries (R := ℂ_[p]⟦X⟧) (fun k => if k = .inl o then X else 0) (fun k => if k = v then p else 0) (fun i => by split_ifs <;> simp [isUnit_iff_constantCoeff])
    (Finset.sum_eq_zero fun x _ => by by_cases e : x = o <;> simp [e, n.symm]) (P := fun x y => x ∈ s3O p Unit ∧ ‖constantCoeff y‖ < 1) fun i => by split_ifs <;> simp [add_mem, x1, p1]
  obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := rp.1 p Y Unit (Fin 2) α β e fun i k l I => ⟨((m i).1 k l).1 I, ((m i).1 k l).2⟩
  replace r2 := fun i => (m i).2 _ (r2 i)
  have t : ∀ v, ρ v 1 0 = 0 ∧ ρ v 1 1 = 1 := mk_ind Y.pro Y.sf ⟨⟨{v | ρ v 1 0 = 0 ∧ ρ v 1 1 = 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (triangular_mul_entries _ _ t).2.2 s⟩, by simp⟩
    ((mk_cl (fun I => (r1 1 0 I).1) fun _ => continuous_const).inter (mk_cl (fun I => (r1 1 1 I).1) fun _ => continuous_const)) fun i => (r2 i).2.2
  have g : ∀ (s : ℂ_[p]) k l, nbG fun q => s • ρ q k l := fun s k l r a b => let ⟨δ, c, d⟩ := (rp.2 p Y Unit _ ρ r1).1 r a b
    ⟨‖s‖, δ, c, fun j => by have := hasGeometricDifferenceBound_smul s (d k l (.single () j)); rwa [Finsupp.degree_single] at this⟩
  obtain ⟨ch, h⟩ : ∃ ch : Y.Q →* ℂ_[p]⟦X⟧, ch = (ρ · 0 0) := ⟨⟨⟨(ρ · 0 0), by simp⟩, fun x y => by simp only [map_mul]; exact (triangular_mul_entries _ _ (t y)).1⟩, rfl⟩
  refine ⟨ch, _, ?_, g (p : ℂ_[p])⁻¹ 0 1, fun x y => ?_, fun k => ?_⟩
  · exact h ▸ ⟨fun k => (r2 k).1.trans (by split_ifs <;> simp), by simpa using g 1 0 0⟩
  · simp only [h, map_mul, (triangular_mul_entries _ _ (t y)).2.1, smul_add, mul_smul_comm]
  · simp only [(r2 k).2.1]
    split_ifs
    · rw [← map_natCast (C (R := ℂ_[p])), smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ p0, map_one]
    · exact smul_zero _
variable {T : Y.F →ₗ[ℂ_[p]] Y.F} (g : IsBoundedBiderivation₂ T) {ch : Y.Q →* ℂ_[p]⟦X⟧} {o : Fin Y.g} (h : ∀ k, ch (Y.z k) = if k = .inl o then 1 + X else 1) (m : ⇑ch ∈ nbS Y)
include g in
theorem operator_apply_one_eq_zero : T 1 = 0 := by simpa using (g.2.1 1 1 isAnalyticFunction_one isAnalyticFunction_one).2
include g in
theorem ac_operator_apply {f} : IsAnalyticFunction₂ f → IsAnalyticFunction₂ (T f) := fun ⟨_, δ, a, b⟩ => let ⟨ε, c, _, d⟩ := g.1 δ a; ⟨_, ε, c, d _ _ b⟩
include g in
theorem biderivation_apply_mul_eq_add_sum {κ : Type} (s : Finset κ) {u v : κ → Y.F} {f} (a : IsAnalyticFunction₂ f) (b : ∀ k, IsAnalyticFunction₂ (u k) ∧ IsAnalyticFunction₂ (v k)) (c : ∀ x y, f (x * y) = f x + ∑ k ∈ s, u k x * v k y) (x y) :
    T f (x * y) = T f x + ∑ k ∈ s, (T (u k) x * v k y + u k x * T (v k) y) := by
  simpa [operator_apply_one_eq_zero g] using g.2.2.2.2 _ s.insertNone (·.elim f u) (·.elim 1 v) f a (by rintro (_ | k) -; exacts [⟨a, isAnalyticFunction_one⟩, b k]) (by simpa using c) x y
include g m in
theorem mkL_cocycle_mem_and_mul {c} (z : isCocycleIn ch (nbS Y) c) : mkL T c ∈ nbS Y ∧ ∀ x y, mkL T c (x * y) = mkL T c x + (mkL T ch x * c y + ch x * mkL T c y) := ⟨fun I => ac_operator_apply g (z.1 I), fun x y => ext fun k => by
  simp only [map_add, coeff_mul, coeff_mkL, ← Finset.sum_add_distrib]
  exact biderivation_apply_mul_eq_add_sum g _ (mem_iff_coeff_isAnalyticFunction.1 z.1 k) (fun j : ℕ × ℕ => ⟨mem_iff_coeff_isAnalyticFunction.1 m j.1, mem_iff_coeff_isAnalyticFunction.1 z.1 j.2⟩) (fun x y => by rw [z.2, map_add, coeff_mul]) x y⟩
theorem mkL_derivative (c : Y.Q → ℂ_[p]⟦X⟧) : (∀ q, mkL T (fun y => derivative (R := ℂ_[p]) (c y)) q = derivative (R := ℂ_[p]) (mkL T c q)) ∧ (c ∈ nbS Y → (fun y => derivative (R := ℂ_[p]) (c y)) ∈ nbS Y) := by
  refine ⟨fun q => ext fun k => ?_, fun a => mem_iff_coeff_isAnalyticFunction.2 fun k => ?_⟩ <;> simp only [coeff_derivative, coeff_mkL, mul_comm _ ((k : ℂ_[p]) + 1)]
  exacts [congrFun (T.map_smul _ _) q, (evS Y).smul_mem _ (mem_iff_coeff_isAnalyticFunction.1 a (k + 1))]
include h m in
theorem constantCoeff_character_eq_one (q) : constantCoeff (ch q) = 1 := mk_ind Y.pro Y.sf ((constantCoeff.toMonoidHom.comp ch).eqLocusM 1) (isClosed_eq (continuous_of_ac (m 0)) continuous_const) (fun k => by
  show constantCoeff (ch (Y.z k)) = 1
  rw [h]; split_ifs <;> simp) q
variable {l : Y.F} (l1 : IsAnalyticFunction₂ l) (l2 : ∀ x y, l (x * y) = l x + l y) (l3 : ∀ k, l (Y.z k) = if k = .inl o then 1 else 0)
include h m l1 l2 l3 in
theorem one_add_X_mul_derivative_character (q) : (1 + X) * derivative (R := ℂ_[p]) (ch q) = l q • ch q := mk_ind Y.pro Y.sf ⟨⟨{q | (1 + X) * derivative (R := ℂ_[p]) (ch q) = l q • ch q}, fun {x y} a b => by
  simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz, smul_eq_mul, l2, smul_eq_C_mul, map_add] at *
  linear_combination ch x * b + ch y * a⟩, by simp [show l 1 = 0 by simpa using l2 1 1]⟩
  (mk_cl (fun I => continuous_of_ac ((nbS Y).smul_mem (1 + X) ((mkL_derivative (T := 0) _).2 m) I)) fun I => (continuous_of_ac l1).mul (continuous_of_ac (m I))) (fun k => by
    show _ * derivative (R := _) (ch (Y.z k)) = l (Y.z k) • ch (Y.z k)
    rw [h, l3]; split_ifs <;> simp) q
include g h m l1 l2 l3 in
theorem exists_mkL_character_eq_mul (q) : ∃ μ, mkL T ch q = μ * ch q ∧ constantCoeff μ = 0 ∧ (1 + X) * derivative (R := ℂ_[p]) μ = C (T l q) := by
  have i : ch q⁻¹ * ch q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have a := one_add_X_mul_derivative_character h m l1 l2 l3 q⁻¹
  have b : (1 + X) * derivative (R := ℂ_[p]) (mkL T ch q) = T l q • ch q + l q • mkL T ch q := by
    rw [← (mkL_derivative _).1, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, show _ • _ = fun q => l q • ch q from funext (one_add_X_mul_derivative_character h m l1 l2 l3)]
    exact ext fun k => congrFun (g.2.1 l _ l1 (mem_iff_coeff_isAnalyticFunction.1 m k)).2 q
  have c : l q⁻¹ = -l q := by have := l2 q⁻¹ q; have := l2 1 1; rw [inv_mul_cancel, mul_one] at *; grind
  refine ⟨mkL T ch q * ch q⁻¹, by rw [mul_assoc, i, mul_one], ?_, ?_⟩
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mkL, coeff_zero_eq_constantCoeff, show (fun y => _) = 1 from funext (constantCoeff_character_eq_one h m), operator_apply_one_eq_zero g, Pi.zero_apply, zero_mul]
  · simp only [Derivation.leibniz, smul_eq_mul, smul_eq_C_mul, c, map_neg] at *
    linear_combination mkL T ch q * a + ch q⁻¹ * b + C (T l q) * i
theorem eq_of_one_add_X_mul_derivative {a b : ℂ_[p]⟦X⟧} (e : (1 + X) * derivative (R := ℂ_[p]) a = (1 + X) * derivative (R := ℂ_[p]) b) (c : constantCoeff a = constantCoeff b) : a = b :=
  derivative.ext (mul_left_cancel₀ (fun z => by simpa using congrArg constantCoeff z) e) c
include h m in
theorem pl_coeff_of_cocycle {c} (z : isCocycleIn ch (nbS Y) c) (k) : IsKilledByAugmentationPower ⊤ (k + 2) fun q => coeff k (c q) := ⟨continuous_of_ac (mem_iff_coeff_isAnalyticFunction.1 z.1 k), fun w e _ => funext fun y => by
  obtain ⟨a, A, b, -, d⟩ := dl_cocycle_eq_coeff_add_prod_mul ch (constantCoeff_character_eq_one h m) (c := fun q => X * c q) (k := fun q => X * c q) (fun x y => by rw [z.2]; ring) (fun v => mk_c0 (show constantCoeff (X * c v) = 0 by simp)) w
  have u : ((Finsupp.single () (k + 1)).degree : ℕ∞) < w.length := by rw [Finsupp.degree_single, e]; exact_mod_cast Nat.lt_succ_self _
  simp only [← coeff_succ_X_mul k]
  exact (d _ y).trans (by rw [map_add, MvPowerSeries.coeff_of_lt_order (u.trans_le b), MvPowerSeries.coeff_of_lt_order (u.trans_le (a.trans (le_self_add.trans
    MvPowerSeries.le_order_mul))), add_zero]; rfl)⟩
theorem apply_eq_pow_smul_of_mem_span_pow {K R A I : Type} [CommRing K] [CommRing R] [Ring A] [Algebra K A] [Algebra R A] [SMulCommClass K R A] (F G : FreeAlgebra K I →ₐ[K] A) (t : R)
    (e : ∀ k, F (.ι K k) = t • G (.ι K k)) (j x) (u : x ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ j) : F x = t ^ j • G x := by
  induction u using Submodule.pow_induction_on_left' with
  | algebraMap r => simp only [AlgHom.commutes, pow_zero, one_smul]
  | add x y j _ _ u v => simp only [map_add, u, v, smul_add]
  | mem_mul x v j y _ u =>
    rw [map_mul, map_mul, u, pow_succ', ← smul_mul_smul_comm]
    congr 1
    induction v using Submodule.span_induction with
    | mem _ v => exact let ⟨k, w⟩ := v; w ▸ e k
    | zero => simp only [map_zero, smul_zero]
    | add _ _ _ _ u v => simp only [map_add, u, v, smul_add]
    | smul r _ _ u => simp only [map_smul, u, smul_comm r]
theorem exists_triangular_representation_of_cocycle {G K R S : Type} [Group G] [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (ch : G →* R) {c : G → R} (z : ∀ x y, c (x * y) = c x + ch x * c y) (t : R) :
    ∃ ρ : G →* Matrix (Fin 2) (Fin 2) R, (∀ v, ρ v 0 1 = t * c v) ∧ ∀ (φ : S →ₐ[K] R) v a b, ch v = 1 + t * φ a → c v = φ b → ρ v - 1 = t • φ.mapMatrix !![a, b; 0, 0] :=
  ⟨⟨⟨fun v => !![ch v, t * c v; 0, 1], by rw [map_one, show c 1 = 0 by simpa using z 1 1, mul_zero, one_fin_two]⟩, fun x y => by simp [z, add_comm, mul_add, mul_left_comm]⟩,
    fun _ => rfl, fun φ v a b x y => by ext k l; fin_cases k <;> fin_cases l <;> simp [x, y]⟩
include h m in
theorem ev_coeff_cocycle_eq_lift {c} (z : isCocycleIn ch (nbS Y) c) {ξ : Y.I → ℂ_[p]} (e : ∀ k, c (Y.z k) = C (ξ k)) {w n δ} (s : HasLeadingTerm₃ w n δ) (a : ∀ i, δ i ∈ HomogeneousFreeAlgebraPart Y (n + 1)) (i) :
    ev w (fun q => coeff n (c q)) (Y.z i) = FreeAlgebra.lift ℚ_[p] (fun k => !![Pi.single (M := fun _ => ℂ_[p]) (.inl o) 1 k, ξ k; 0, 0]) (δ i) 0 1 := by
  obtain ⟨ρ, r, r'⟩ := exists_triangular_representation_of_cocycle (K := ℚ_[p]) (S := ℂ_[p]) ch z.2 X
  obtain ⟨φ, f⟩ : ∃ φ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p]⟦X⟧, ∀ a, φ a = C a := ⟨IsScalarTower.toAlgHom _ _ _, fun _ => rfl⟩
  have b : ∀ x : MonoidAlgebra ℚ_[p] Y.Q, (x.coeff.sum fun q r => r • coeff n (c q)) = coeff (n + 1) (MonoidAlgebra.lift ℚ_[p] _ _ ρ x 0 1) := fun x => by
    simp only [MonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, map_sum, Matrix.smul_apply, r, LinearMap.map_smul_of_tower, coeff_succ_X_mul]
  rw [s _ (pl_coeff_of_cocycle h m z n), b, ← AlgHom.comp_apply, apply_eq_pow_smul_of_mem_span_pow _ (φ.mapMatrix.comp (FreeAlgebra.lift ℚ_[p] fun k => !![Pi.single (M := fun _ => ℂ_[p]) (.inl o) 1 k, ξ k; 0, 0]))
    (X : ℂ_[p]⟦X⟧) (fun k => by
      simp only [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, map_sub, map_one, MonoidAlgebra.lift_of]
      exact r' φ _ _ _ (by rw [h, Pi.single_apply]; split_ifs <;> simp) ((e k).trans (f _).symm)) _ _ (a i),
    Matrix.smul_apply, AlgHom.comp_apply, AlgHom.mapMatrix_apply, map_apply, f, smul_eq_mul, coeff_mul_C, coeff_X_pow_self, one_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.A
end
noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.M
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
def nbE (t : ℂ_[p]) (a : ℂ_[p]⟦X⟧) (A : ℂ_[p]) : Prop := (Summable fun k => ‖coeff k a * t ^ k‖) ∧ HasSum (fun k => coeff k a * t ^ k) A
theorem hasSum_coeff_mul_mul_pow {t A B : ℂ_[p]} {a b} (h : nbE t a A) (h' : nbE t b B) : HasSum (fun k => coeff k (a * b) * t ^ k) (A * B) := by
  rw [← h.2.tsum_eq, ← h'.2.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1]
  refine (congrArg (HasSum · _) (funext fun k => ?_)).mpr (summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1).of_norm.hasSum
  rw [coeff_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x m => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; ring
theorem hasSum_coeff_X_pow_mul_pow (t : ℂ_[p]) (n : ℕ) : HasSum (fun k => coeff k (X ^ n : ℂ_[p]⟦X⟧) * t ^ k) (t ^ n) := by
  simpa [coeff_X_pow] using hasSum_single (f := fun k => if k = n then t ^ k else 0) n (fun k e => if_neg e) (.unconditional ℕ)
theorem exists_analytic_specialization {t : ℂ_[p]} (t1 : ‖t‖ < 1) {c : Y.Q → ℂ_[p]⟦X⟧} (h : nbG c) : ∃ f, IsAnalyticFunction₂ f ∧ (∀ q, nbE t (c q) (f q)) ∧ ∀ T : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation₂ T → ∀ q, nbE t (mkL T c q) (T f q) := by
  obtain ⟨r, r0, r1⟩ := exists_between t1
  have r2 := (norm_nonneg t).trans_lt r0
  obtain ⟨M, δ, d, a⟩ := h r r1 r2
  have b := fun k => hasGeometricDifferenceBound_smul (t ^ k) (a k)
  have s : Summable fun k => ‖t ^ k‖ * (M * r⁻¹ ^ k) := ((summable_geometric_of_lt_one (by positivity) ((div_lt_one r2).2 r0)).mul_left M).congr fun k => by
    rw [norm_pow, div_eq_mul_inv, mul_pow]; ring
  refine ⟨_, ⟨_, δ, d, an_tsum_of_summable b s⟩, fun q => ?_, fun T g q => ?_⟩
  · simpa [nbE, mul_comm] using hasSum_operator_tsum (L := .id) (fun δ d => ⟨δ, d, 1, by simp⟩) d b s q
  · simpa only [nbE, coeff_mkL, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using hasSum_operator_tsum g.1 d b s q
variable {ch : Y.Q →* ℂ_[p]⟦X⟧} {o : Fin Y.g} (h : ∀ k, ch (Y.z k) = if k = .inl o then 1 + X else 1) (m : nbG ch) {c : Y.I → Y.Q → ℂ_[p]⟦X⟧}
  (z : ∀ v ≠ .inr o, nbG (c v) ∧ (∀ x y, c v (x * y) = c v x + ch x * c v y) ∧ ∀ k, c v (Y.z k) = if k = v then 1 else 0)
theorem indexAwayFrom_ne_inr_and_ne_inl (v : indexAwayFrom o) : v.1 ≠ .inr o ∧ v.1 ≠ .inl o := ⟨fun e => v.2 (e ▸ rfl), fun e => v.2 (e ▸ rfl)⟩
include h m z
theorem exists_fibre_at_rootOfUnity (u : ∀ f h : Y.F, IsAnalyticFunction₂ f → IsAnalyticFunction₂ h → IsAnalyticFunction₂ (f * h)) : ∃ (t : ℂ_[p]) (f : Y.I → Y.F), ∀ v : indexAwayFrom o, IsAnalyticFunction₂ (f v) ∧ ∀ T : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation₂ T →
    (∀ q, nbE t (mkL T (c v) q) (T (f v) q)) ∧ ∀ U : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation₂ U → ∀ q, U (T (f v)) q = ∑ w : indexAwayFrom o, U (f w) q * T (f v) (Y.z w) := by
  have pp : p.Prime := Fact.out
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 pp.ne_zero⟩
  obtain ⟨ζ, e⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  obtain ⟨t, rfl⟩ : ∃ t, ζ = 1 + t := ⟨ζ - 1, by ring⟩
  have t1 : ‖t‖ < 1 := by
    have n : ‖1 + t‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 (by rw [← norm_pow, e.pow_eq_one, norm_one])
    let O : ValuationSubring ℂ_[p] := NormedField.valuation.valuationSubring
    obtain ⟨r, w⟩ := exists_add_pow_prime_eq pp (⟨_, n.le⟩ : O) (-1)
    have w1 : t ^ p = -((p : ℂ_[p]) * ((1 + t) * r.1)) := by simpa [e.pow_eq_one, (pp.odd_of_ne_two Y.odd).neg_one_pow, mul_assoc] using congrArg Subtype.val w
    refine lt_of_pow_lt_pow_left₀ p zero_le_one ?_
    rw [← norm_pow, w1, one_pow, norm_neg, norm_mul, norm_mul, n, one_mul, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) Padic.norm_p_lt_one r.2
  obtain ⟨ψ, a1, a2, -⟩ := exists_analytic_specialization t1 m
  have e0 := hasSum_coeff_X_pow_mul_pow t 0
  rw [pow_zero, pow_zero] at e0
  obtain ⟨ψ, rfl⟩ : ∃ φ : Y.Q →* ℂ_[p], φ = ψ := ⟨⟨⟨ψ, (a2 1).2.unique (map_one ch ▸ e0)⟩, fun x y => (a2 _).2.unique (map_mul ch x y ▸ hasSum_coeff_mul_mul_pow (a2 x) (a2 y))⟩, rfl⟩
  have a3 : ∀ k, ψ (Y.z k) = if k = .inl o then 1 + t else 1 := fun k => (a2 _).2.unique (by
    rw [h]; split_ifs; exacts [by simpa only [map_add, add_mul, pow_one] using e0.add (hasSum_coeff_X_pow_mul_pow t 1), e0])
  choose! f b1 b2 b3 using fun v n => exists_analytic_specialization t1 (z v n).1
  have b4 : ∀ v ≠ .inr o, isCocycleIn ψ (evS Y) (f v) ∧ ∀ k, f v (Y.z k) = if k = v then 1 else 0 := fun v n => ⟨⟨b1 v n, fun x y => (b2 v n _).2.unique (by
    simpa only [(z v n).2.1, map_add, add_mul] using (b2 v n x).2.add (hasSum_coeff_mul_mul_pow (a2 x) (b2 v n y)))⟩, fun k => (b2 v n _).2.unique (by
      rw [(z v n).2.2]; split_ifs; exacts [e0, by simp])⟩
  have a4 : ∀ T : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation₂ T → T ψ = 0 := fun T g => by
    have k : ∀ n : ℕ, IsAnalyticFunction₂ ((ψ : Y.F) ^ n) ∧ ψ * T (ψ ^ n) = n * ψ ^ n * T ψ := fun n => by
      induction n with
      | zero => exact ⟨isAnalyticFunction_one, by simp [operator_apply_one_eq_zero g]⟩
      | succ n i => exact ⟨u _ _ i.1 a1, by rw [pow_succ, (g.2.1 _ _ i.1 a1).2, Nat.cast_succ]; linear_combination ψ * i.2⟩
    have := (k p).2
    rw [show (ψ : Y.F) ^ p = 1 from funext (mk_ind Y.pro Y.sf ((ψ ^ p).eqLocusM 1) (isClosed_eq ((continuous_of_ac a1).pow p) continuous_const) fun k => by
      show ψ (Y.z k) ^ p = 1
      rw [a3]; split_ifs; exacts [e.pow_eq_one, one_pow p]), operator_apply_one_eq_zero g] at this
    exact funext fun q => by simpa [pp.ne_zero] using congrFun this q
  refine ⟨t, f, fun v => ⟨b1 _ (indexAwayFrom_ne_inr_and_ne_inl v).1, fun T g => ⟨b3 _ (indexAwayFrom_ne_inr_and_ne_inl v).1 T g, fun U g' q => operator_cocycle_eq_sum_indexAwayFrom (fun y => e.ne_one pp.one_lt (by simp [y])) a3 (evS Y)
    (fun _ a => isClosed_eq (continuous_of_ac a) continuous_const) b4 ⟨a1, isAnalyticFunction_one⟩ U ⟨congrFun (a4 U g') q, congrFun (operator_apply_one_eq_zero g') q⟩ ⟨ac_operator_apply g (b1 _ (indexAwayFrom_ne_inr_and_ne_inl v).1), fun x y => ?_⟩⟩⟩⟩
  simpa [a4 T g] using biderivation_apply_mul_eq_add_sum g (κ := Unit) .univ (b1 _ (indexAwayFrom_ne_inr_and_ne_inl v).1) (fun _ => ⟨a1, b1 _ (indexAwayFrom_ne_inr_and_ne_inl v).1⟩) (by simpa using (b4 _ (indexAwayFrom_ne_inr_and_ne_inl v).1).1.2) x y
theorem grading_commutator_matrix_derivative {l : Y.F} (l1 : IsAnalyticFunction₂ l) (l2 : ∀ x y, l (x * y) = l x + l y) (l3 : ∀ k, l (Y.z k) = if k = .inl o then 1 else 0) {E : Y.F →ₗ[ℂ_[p]] Y.F} (g : IsBoundedBiderivation₂ E) (e : E l = l) :
    ∃ L : ℂ_[p]⟦X⟧, coeff 0 L = 0 ∧ coeff 1 L = 1 ∧ ∀ T : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation₂ T → T l = 0 → ∀ A B : Matrix (indexAwayFrom o) (indexAwayFrom o) ℂ_[p]⟦X⟧, (∀ u v, A u v = mkL T (c v) (Y.z u)) →
      (∀ u v, B u v = mkL E (c v) (Y.z u)) → ∀ u v, L * derivative (R := ℂ_[p]) (A u v) + (A * B) u v - (B * A) u v = mkL T (mkL E (c v)) (Y.z u) - mkL E (mkL T (c v)) (Y.z u) := by
  obtain ⟨Λ, -, a1, a2⟩ := exists_mkL_character_eq_mul g h m.mem l1 l2 l3 (Y.z (.inl o))
  rw [e, l3, if_pos rfl, map_one] at a2
  have a3 : ∀ q, mkL E ch q = (1 + X) * Λ * derivative (R := ℂ_[p]) (ch q) := fun q => by
    obtain ⟨μ, b1, b2, b3⟩ := exists_mkL_character_eq_mul g h m.mem l1 l2 l3 q
    rw [b1, eq_of_one_add_X_mul_derivative (a := μ) (b := l q • Λ) (by rw [b3, e, Derivation.map_smul, mul_smul_comm, a2, smul_eq_C_mul, mul_one]) (by simp [b2, a1]), mul_right_comm,
      one_add_X_mul_derivative_character h m.mem l1 l2 l3, smul_mul_assoc, smul_mul_assoc, mul_comm]
  have z' := fun v n => And.intro (show isCocycleIn ch (nbS Y) (c v) from ⟨(z v n).1.mem, (z v n).2.1⟩) (z v n).2.2
  have o0 : ∀ k, (fun q => coeff k ((1 : Y.Q → ℂ_[p]⟦X⟧) q)) = coeff k (1 : ℂ_[p]⟦X⟧) • (1 : Y.F) := fun k => funext fun _ => (mul_one _).symm
  have o1 : (1 : Y.Q → ℂ_[p]⟦X⟧) ∈ nbS Y := mem_iff_coeff_isAnalyticFunction.2 fun k => o0 k ▸ (evS Y).smul_mem _ isAnalyticFunction_one
  have o2 : ∀ T : Y.F →ₗ[ℂ_[p]] Y.F, IsBoundedBiderivation₂ T → ∀ q, mkL T (1 : Y.Q → ℂ_[p]⟦X⟧) q = 0 := fun T g q => ext fun k => by
    rw [coeff_mkL, o0, map_smul, operator_apply_one_eq_zero g, smul_zero, map_zero, Pi.zero_apply]
  refine ⟨(1 + X) * Λ, by simp [a1], ?_, fun T g' t A B hA hB u v => ?_⟩
  · have := congrArg (coeff 0) a2
    rw [add_mul, map_add, coeff_zero_X_mul, one_mul, coeff_derivative] at this
    simpa [add_mul, coeff_succ_X_mul, a1] using this
  have t1 : ∀ q, mkL T ch q = 0 := fun q => by
    obtain ⟨μ, b1, b2, b3⟩ := exists_mkL_character_eq_mul g' h m.mem l1 l2 l3 q
    rw [b1, eq_of_one_add_X_mul_derivative (a := μ) (b := 0) (by simp [b3, t]) (by simp [b2]), zero_mul]
  obtain ⟨y, y1⟩ := z' _ (indexAwayFrom_ne_inr_and_ne_inl v).1
  have k1 := operator_cocycle_eq_sum_indexAwayFrom X_ne_zero h _ isClosed_zero_set_of_analytic_coeff z' ⟨m.mem, o1⟩ (mkL E) (q := Y.z u) ⟨by simp [a3, h, (indexAwayFrom_ne_inr_and_ne_inl u).2], o2 E g _⟩ (d := mkL T (c v))
    ⟨(mkL_cocycle_mem_and_mul g' m.mem y).1, fun a b => by rw [(mkL_cocycle_mem_and_mul g' m.mem y).2, t1, zero_mul, zero_add]⟩
  have k2 := operator_cocycle_eq_sum_indexAwayFrom X_ne_zero h _ isClosed_zero_set_of_analytic_coeff z' ⟨m.mem, o1⟩ (mkL T) (q := Y.z u) ⟨t1 _, o2 T g' _⟩ (d := mkL E (c v) - ((1 + X) * Λ) • fun q => derivative (R := ℂ_[p]) (c v q))
    ⟨sub_mem (mkL_cocycle_mem_and_mul g m.mem y).1 (Submodule.smul_mem _ _ ((mkL_derivative (T := 0) _).2 y.1)), fun a b => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (mkL_cocycle_mem_and_mul g m.mem y).2, a3, y.2, map_add, Derivation.leibniz]; ring⟩
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (mkL_derivative _).1, y1, apply_ite (derivative (R := ℂ_[p])), Derivation.map_one_eq_zero, map_zero, ite_self, mul_zero,
    sub_zero] at k2
  simp only [mul_apply, hA, hB, ← k1, ← k2]
  ring
end ProPGrothendieck.SurfaceGroupOuterActions.A

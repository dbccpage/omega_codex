import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.SplittingCommutes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.LinearSystemDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.TracelessNormalisers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.OrderZeroLeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.DualBasis

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries Sum
open scoped Classical
attribute [-simp] Function.comp_apply
theorem single_add_single_mem_sp {F : Type} [Field F] {g : ℕ} (i o : Fin g) : (single (inl o) (inr o) 1 ∈ LieAlgebra.Symplectic.sp (Fin g) F ∧ single (inr o) (inl o) 1 ∈ LieAlgebra.Symplectic.sp (Fin g) F) ∧
    single (inl i) (inr o) 1 + single (inl o) (inr i) 1 ∈ LieAlgebra.Symplectic.sp (Fin g) F := by
  simp only [SurfaceGroupOuterActions.A.mem_sp_iff_transpose_mul_J]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ext (x | x) (y | y) <;> simp [Matrix.J, mul_apply, single_apply, one_apply, ite_and, add_mul, mul_add, Finset.sum_add_distrib] <;> grind
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureFrame X} {o : Fin M.C.g} (an : LogarithmConvergenceBounds₂) (k0 : K0) (sk : LeadingTermCalculusVariant) (sw : WrongSignWeight) (L : CharacterLine M o)
  (hA : ∀ ζ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ ∀ k, HasGeometricDecay fun y => L.c ζ k y I) {ε : rootsOfUnity p ℂ_[p]} (e1 : ε ≠ 1)
include an sk hA in
theorem exists_splitting_sub_and_bracket : ∃ σ : WordCombination X → Matrix M.C.I M.C.I ℂ_[p], (∀ w (j k : M.J o), σ w j.1 k.1 = constantCoeff (L.A 1 w j k)) ∧ (∀ w, (∀ i ≠ inl o, σ w i (inl o) = 0) → ev w (tsL L) = σ w (inl o) (inl o) • tsL L) ∧
    (∀ A ∈ LieAlgebra.Symplectic.sp (Fin M.C.g) ℚ_[p], ∃ w, σ w = bc A) ∧ ∀ v w w', ((∀ f, ev v f = ev w f - ev w' f) → σ v = σ w - σ w') ∧
      ((∀ f, HasGeometricDecay f → ev v f = ev w (ev w' f) - ev w' (ev w f)) → σ v = σ w * σ w' - σ w' * σ w) := by
  obtain ⟨h, h1, h2⟩ : ∃ h : M.C.I → X.F, h (inl o) = tsL L ∧ ∀ k : M.J o, h k.1 = fun y => constantCoeff (L.c 1 k y) :=
    ⟨fun i => if u : i = inl o then tsL L else fun y => constantCoeff (L.c 1 ⟨i, u⟩ y), dif_pos rfl, fun k => dif_neg k.2⟩
  have h3 : ∀ k, h k ∈ evS X ∧ (∀ x y, h k (x * y) = h k x + h k y) ∧ ∀ i, h k (M.z i) = if i = k then 1 else 0 := fun k => by
    obtain rfl | u := eq_or_ne k (inl o)
    · exact h1 ▸ dual_hom_additive_and_generators L hA
    · rw [h2 ⟨k, u⟩]
      exact ⟨(hA 1 0).2 _, fun x y => by simp [L.cocycleIdentity₂, constantCoeff_line_character_one_apply L hA], fun i => by dsimp only; rw [(L.val 1 i).2]; split_ifs <;> simp⟩
  have c : ∀ f ∈ evS X, Continuous f := fun f m => m.choose_spec.choose_spec.2.1
  have c1 : ∀ x, L.ch 1 x 0 = 1 := constantCoeff_line_character_one_apply L hA
  have ex : ∀ w k, ev w (h k) = ∑ j, ev w (h k) (M.z j) • h j := fun w k => sub_eq_zero.1 (isContinuousAdditiveFunction_eq_zero M ⟨c _ (sub_mem ((ev_ev an w).mem (h3 k).1) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h3 j).1)), fun x y => by
    simp [ev_twisted_cocycle_constantCoeff an w L hA 1 (h3 k).1 (by simpa [c1] using (h3 k).2.1), c1, (h3 _).2.1, mul_add, Finset.sum_add_distrib]; ring⟩ fun i => by simp [(h3 _).2.2, -Fintype.sum_sum_type])
  have mm : ∀ w w' k i, ev w (ev w' (h k)) (M.z i) = ∑ j, ev w (h j) (M.z i) * ev w' (h k) (M.z j) := fun w w' k i => by
    obtain ⟨T, t⟩ := (ev_ev an w).lin
    rw [t _ ((ev_ev an w').mem (h3 k).1), congrArg T (ex w' k)]
    simp [t _ (h3 _).1, mul_comm]
  refine ⟨fun w => .of fun i k => ev w (h k) (M.z i), fun w j k => show ev w (h k.1) _ = _ by rw [h2]; rfl, fun w a => ?_, fun A a => ?_, fun v w w' => ⟨fun a => by ext; simp [a], fun a => by ext; simp [a _ (h3 _).1, mm, mul_apply]⟩⟩
  · rw [← h1]
    exact (ex w _).trans (Finset.sum_eq_single _ (fun j _ u => by rw [show ev w (h _) (M.z j) = 0 from a j u, zero_smul]) (by simp))
  · obtain ⟨w, s⟩ := ((sk p X M).2.1 A a (fun i => ∑ k, A (M.e.symm i) k • M.ι k) (by simp)).1
    exact ⟨w, by ext i k; simp [ev_additive_order_zero_eq_sum A s ⟨c _ (h3 k).1, (h3 k).2.1⟩, (h3 _).2.2, Algebra.algebraMap_eq_smul_one, -Fintype.sum_sum_type]⟩
variable (M o) in
abbrev indexExceptDualGenerator : Type := {k : M.J o // k.1 ≠ inr o}
include an k0 sk sw hA e1 in
theorem constantCoeff_system_solution_eq_zero (R : M.J o → Matrix (M.J o) (M.J o) ℂ_[p]) (r : ℕ) (r0 : 0 < r) (H : ∀ w κ, ev w (tsL L) = κ • tsL L → ∀ l : M.J o, l.1 ≠ inr o → ∀ m k : M.J o, k.1 ≠ inr o →
    ∑ j, constantCoeff (L.A ε w j l) * R j m k + ∑ j, constantCoeff (L.A ε⁻¹ w j k) * R l m j = ∑ j, constantCoeff (L.A 1 w m j) * R l j k + r * κ * R l m k)
    (l : M.J o) (l0 : l.1 ≠ inr o) (m k : M.J o) (k1 : k.1 ≠ inr o) : R l m k = 0 := by
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_splitting_sub_and_bracket an sk L hA
  have hx := (sk p X M).2.2.2.2.2
  let b : M.J o := ⟨inr o, by simp⟩
  have sm : ∀ f : M.J o → ℂ_[p], f b = 0 → ∑ j, f j = ∑ v : indexExceptDualGenerator M o, f v.1 := sum_eq_sum_comp_of_apply_eq_zero Subtype.val_injective fun j => ⟨fun u => ⟨⟨j, fun e => u (Subtype.ext e)⟩, rfl⟩, fun ⟨v, e⟩ u => v.2 (by rw [e, u])⟩
  have rb : ∀ ζ ≠ 1, ∀ w k, constantCoeff (L.A ζ w b k) = 0 := fun ζ u w k => C_injective ((wordOperator_const_cocycle_eq_C_constantCoeff an w L hA ζ b k).symm.trans ((wordOperator_const_cocycle_inr_eq_zero an hx L hA u w k).trans (map_zero _).symm))
  obtain ⟨a, ha⟩ : ∃ a : _ → _ → Matrix (indexExceptDualGenerator M o) (indexExceptDualGenerator M o) ℂ_[p], ∀ ζ w j k, a ζ w j k = constantCoeff (L.A ζ w j.1 k.1) := ⟨fun ζ w => .of _, fun _ _ _ _ => rfl⟩
  have a1 : ∀ ζ ≠ 1, ∀ v w w', (∀ f, HasGeometricDecay f → ev v f = ev w (ev w' f) - ev w' (ev w f)) → a ζ v = a ζ w * a ζ w' - a ζ w' * a ζ w := fun ζ u v w w' e => Matrix.ext fun j k => by
    have D := dualCocycleData_constantRootCharacter L hA ζ
    have st := fun w w' => D.star an w (wordOperator_mem_univariateSeriesFunctionSpace an w' (D.n k.1)) (tsT_tsW_twisted_cocycle an w' L hA ζ k.1) (isUnit_character_generator_sub_one L u).2.ne_zero (tsT_constantRootCharacter an w L hA ζ (M.z j.1.1))
    have := congrArg constantCoeff (congrFun (wordSubDerivationOperator_tsT_comm an w' 0 e (D.n k.1)) (M.z j.1.1))
    simp only [wordSubDerivationOperator_zero, Pi.sub_apply, st, wordOperator_const_cocycle_eq_C_constantCoeff an _ L hA, map_sub, map_sum, map_mul, constantCoeff_C] at this
    rw [sm _ (by simp [rb ζ u]), sm _ (by simp [rb ζ u])] at this
    simp only [Matrix.sub_apply, mul_apply, ha]
    linear_combination this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : WordCombination X → Module.End ℂ_[p] (Matrix (indexExceptDualGenerator M o) (indexExceptDualGenerator M o) ℂ_[p]), ∀ w Y, ρ w Y = a ε w * Y + Y * (a ε⁻¹ w)ᵀ := ⟨fun w => LinearMap.mulLeft ℂ_[p] (a ε w) + LinearMap.mulRight ℂ_[p] (a ε⁻¹ w)ᵀ, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : M.J o → Matrix (indexExceptDualGenerator M o) (indexExceptDualGenerator M o) ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p], ∀ m Y, P m Y = ∑ l, ∑ k, Y l k * R l.1 m k.1 := ⟨fun m => ∑ l, ∑ k, R l.1 m k.1 • entryLinearMap _ _ l k, by simp [mul_comm]⟩
  have id : ∀ w, (∀ i ≠ inl o, σ w i (inl o) = 0) → ∀ m : M.J o, P m ∘ₗ ρ w = ∑ j : M.J o, σ w m.1 j.1 • P j + (r * σ w (inl o) (inl o)) • P m := fun w u m => (stdBasis _ (indexExceptDualGenerator M o) (indexExceptDualGenerator M o)).ext fun ⟨l, k⟩ => by
    have := H w _ (s2 w u) l.1 l.2 m k.1 k.2
    rw [sm _ (by simp [rb ε e1]), sm _ (by simp [rb _ (inv_ne_one.2 e1)])] at this
    simpa [Function.comp_apply, stdBasis_eq_single, hρ, hP, mul_apply, single_apply, ite_and, ha, s1, add_mul, Finset.sum_add_distrib] using this
  have br : ∀ w w', ∃ v, σ v = σ w * σ w' - σ w' * σ w ∧ ρ v = ρ w * ρ w' - ρ w' * ρ w := fun w w' => by
    obtain ⟨v, e⟩ := (k0 p X).2.2.2.2.1 w w'
    refine ⟨v, (s4 v w w').2 e, LinearMap.ext fun Y => ?_⟩
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hρ, a1 ε e1 v w w' e, a1 _ (inv_ne_one.2 e1) v w w' e, transpose_sub, transpose_mul, mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
    abel
  obtain ⟨i, hi⟩ := @exists_ne _ (Fin.nontrivial_iff_two_le.2 M.C.sf.1) o
  obtain ⟨⟨m1, m2⟩, m3⟩ := single_add_single_mem_sp (F := ℚ_[p]) i o
  obtain ⟨e, he⟩ := s3 _ m1
  obtain ⟨f, hf⟩ := s3 _ m2
  obtain ⟨t, ht⟩ := s3 _ m3
  obtain ⟨h, hh, -⟩ := br e f
  replace he : σ e = single (inl o) (inr o) 1 := he.trans (by ext; simp [single_apply, apply_ite])
  replace hf : σ f = single (inr o) (inl o) 1 := hf.trans (by ext; simp [single_apply, apply_ite])
  have h' : σ h = single (inl o) (inl o) 1 - single (inr o) (inr o) 1 := by simp [hh, he, hf]
  have z : ∀ m : M.J o, m.1 ≠ inr o → P m = 0 := fun m u => form_eq_zero_of_weight_ne sw σ ρ br (fun w w' => by
      have e : ∀ f, ev (w + (-1 : ℚ_[p]) • w') f = ev w f - ev w' f := fun f => by rw [(k0 p X).2.2.2.2.2.2.2.2, neg_one_smul, sub_eq_add_neg]
      have : ∀ ζ, a ζ (w + (-1 : ℚ_[p]) • w') = a ζ w - a ζ w' := fun ζ => Matrix.ext fun j k => by rw [Matrix.sub_apply, ha, ha, ha]; exact congrFun (e _) _
      exact ⟨_, (s4 _ w w').1 e, LinearMap.ext fun Y => by simp only [LinearMap.sub_apply, hρ, this, transpose_sub, mul_sub, sub_mul]; abel⟩) _ r r0
    (fun w e => by simpa [e] using id w (by simp [e]) m) e f h (by simp [he, h', mul_sub, sub_mul]) (by simp [hf, h', mul_sub, sub_mul]) hh.symm
    (by simpa [he, single_apply, m.2.symm] using id e (by simp [he]) m) (by simpa [h', single_apply, m.2.symm, u.symm] using id h (fun j v => by simp [h', single_apply, v.symm]) m)
  have zb : P b = 0 := by
    have := id t (by simp [ht]) ⟨inl i, by simpa using hi⟩
    rw [z _ (by simp), Finset.sum_eq_single b (fun j _ u => by rw [z j fun e => u (Subtype.ext e), smul_zero]) (by simp)] at this
    simpa [ht, b, single_apply, hi] using this.symm
  have : P m = 0 := by
    by_cases u : m.1 = inr o
    exacts [Subtype.ext (a2 := b) u ▸ zb, z m u]
  simpa [this, single_apply, ite_and] using (hP m (single ⟨l, l0⟩ ⟨k, k1⟩ 1)).symm
set_option maxHeartbeats 800000 in
theorem splitting_of_AN_K0_RP_SK1_TL_SW : LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → LeadingTermCalculusVariant → CentreChange → WrongSignWeight → NonsplitExtensionExists := fun an k0 rp sk tl sw p _ X M o L ir ni ε e1 => by
  by_contra! h
  obtain ⟨hA, d, hd, r, S, hS⟩ := corner_word_eq_splitting_commutator rp tl L ε h
  have hx := (sk p X M).2.2.2.2.2
  have B := dualCocycleData_line_character L hA ε⁻¹
  have D := dualCocycleData_constantRootCharacter L hA ε
  replace hd : ∀ l k, d l k ∈ univariateSeriesFunctionSpace X ∧ (∀ i, d l k (M.z i) = 0) ∧ ∀ x y, d l k (x * y) = d l k x + L.ch 1 x * d l k y + (tsW L ε l * L.ch ε⁻¹) x * L.c ε⁻¹ k y :=
    fun l k => ⟨(hd l k).1, (hd l k).2.1, fun x y => by rw [(hd l k).2.2, smul_eq_C_mul, ← mul_assoc]; rfl⟩
  replace hS : ∀ l : M.J o, l.1 ≠ .inr o → ∀ u ∈ L.W, ∀ m k : M.J o, k.1 ≠ .inr o → PowerSeries.X ^ r * ((L.ch ε⁻¹ (M.z (.inl o)) - 1) * tsT an u (d l k) (M.z m.1) -
      tsW L ε l (M.z m.1) * tsT an u (L.c ε⁻¹ k) (M.z (.inl o))) = (S l * L.A ε⁻¹ u - L.A 1 u * S l) m k := fun l a u b m k c => by
    rw [← hS l a u b m k c, wordOperator_eq_coeffwise_eval an u (hd l k).1, wordOperator_eq_coeffwise_eval an u (B.n k), smul_eq_C_mul]; rfl
  obtain ⟨u', hu⟩ := (isUnit_character_generator_sub_one L (inv_ne_one.2 e1)).1.exists_right_inv
  induction r generalizing S with
  | zero =>
    obtain ⟨i, hi⟩ := @exists_ne _ (Fin.nontrivial_iff_two_le.2 M.C.sf.1) o
    let b : M.J o := ⟨inr o, by simp⟩
    let l : M.J o := ⟨inl i, by simpa using hi⟩
    let l' : M.J o := ⟨inr i, by simp⟩
    have nb : ∀ j : M.J o, j ≠ b ↔ j.1 ≠ inr o := fun j => Subtype.ext_iff.not
    have := (submatrix_intertwines_and_adjoin (b := b) (ι := fun v : {k // k ≠ b} => v.1) Subtype.val_injective (by simp) L.W (L.A ε⁻¹) 0 (fun w m k => ⟨(ir _).1 w m b k rfl, rfl⟩)
      (fun Y y => (ir _).2 Y fun j k e => Subtype.ext (a2 := b) e ▸ y k) (.of fun _ j => PowerSeries.X * u' * S l b j + if j = l' then 1 else 0) fun w m j k c => by
        have wl := ev_tsL_and_tsT_tsW_eq_zero an w L hA m
        have q := hS l (by simp [l]) w m b k ((nb k).1 c)
        have y := corner_cocycle_apply_loop M o (L.ch 1) (L.ch ε⁻¹) (tsW L ε l * L.ch ε⁻¹) (tsT an w (L.c ε⁻¹ k)) (tsT an w (d l k)) (fun i u => ⟨(dualCocycleData_line_character L hA 1).v i u, B.v i u⟩) (by simp [D.d, l])
          (fun x y => by simp [D.co, seriesCharacter_one_eq_mul L hA ε x]; ring) fun x y => by
            have := wordSubDerivationOperator_corner_cocycle an L hA wl.1 1 (hd l k).1 (mul_mem_univariateSeriesFunctionSpace (D.n l) B.m) (B.n k) (hd l k).2.2 x y
            rw [wordSubDerivationOperator_mul_character an L hA wl.1] at this
            simpa [wordSubDerivationOperator_zero, wl.2] using this
        rw [tsT_loop_eq_zero an hx w (hd l k).1, line_character_one_sub_one_eq_X, mu, Finset.sum_eq_single i (fun j _ u => by simp [Function.comp_apply (g := M.z), D.d, l, u]) (by simp)] at y
        simp [Function.comp_apply (g := M.z), D.d, l, B.v _ l.2] at y
        simp [D.d, l, b, mul_apply, (ir 1).1 w m] at q
        simp [mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, word_matrix_eq_wordOperator_cocycle an w L hA _ l']
        linear_combination -y - PowerSeries.X * u' * q + PowerSeries.X * tsT an w (d l k) (M.z (inr o)) * hu).1 l' ((nb _).2 (by simpa [l'] using hi))
    simpa using congrArg constantCoeff this
  | succ r ih =>
    obtain ⟨q, hq⟩ := X_dvd_iff.2 (constantCoeff_log (A := ℂ_[p]))
    have q1 : constantCoeff q = 1 := by simpa [hq] using coeff_one_log (A := ℂ_[p])
    have z := constantCoeff_system_solution_eq_zero an k0 sk sw L hA e1 (fun l => (S l).map constantCoeff) (r + 1) r.succ_pos fun w κ hl l l0 m k k1 => by
      have := splitting_commutes_constantCoeff an hx L hA e1 hl hd k0 ni (PowerSeries.X ^ (r + 1)) (((r : ℂ_[p]⟦X⟧) + 1) * C κ * q * (1 + PowerSeries.X) + logTwistedSeriesDerivation κ (L.ch ε⁻¹ (M.z (.inl o)) - 1) * u') S (by
        rw [Derivation.leibniz, logTwistedSeriesDerivation_apply κ (_ ^ _), derivative_pow, derivative_X, hq]
        simp only [smul_eq_mul, Nat.add_sub_cancel]
        push_cast
        linear_combination -PowerSeries.X ^ (r + 1) * logTwistedSeriesDerivation κ (L.ch ε⁻¹ (M.z (.inl o)) - 1) * hu) (by simp) hS l l0 m k k1
      refine this.trans (congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) ?_ rfl))
      rw [map_add, logTwistedSeriesDerivation_apply]
      simp only [map_mul, map_add, map_natCast, map_one, constantCoeff_C, constantCoeff_X, q1, constantCoeff_log, Nat.cast_succ]
      ring
    choose! S' e using fun l l0 m k k1 => X_dvd_iff.2 (z l l0 m k k1)
    refine ih (fun l => .of (S' l)) fun l a u b m k c => mul_left_cancel₀ X_ne_zero ?_
    rw [← mul_assoc, ← pow_succ', hS l a u b m k c]
    simp only [Matrix.sub_apply, mul_apply, mul_sub, Finset.mul_sum, of_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · by_cases v : j.1 = inr o
      · simp [(ir _).1 u b j k v]
      · rw [e l a m j v, mul_assoc]
    · rw [e l a j k c, mul_left_comm]
end ProPGrothendieck.SurfaceGroupOuterActions.K

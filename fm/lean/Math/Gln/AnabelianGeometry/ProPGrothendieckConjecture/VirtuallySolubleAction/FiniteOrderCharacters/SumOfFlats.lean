import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Multiplicative
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {I : Type}
def flR (f : (Multiplicative (I → ℤ_[p]) →* ℂ_[p]) → ℤ) : Prop :=
  ∃ c, (∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _ ∧ IsCutOutByPadicHoms p (Multiplicative.ofAdd '' (w.1 : Set (I → ℤ_[p])))) ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p _, f ψ = va c ψ
def flF (B : Submodule ℤ_[p] (I → ℤ_[p])) (ζ ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]) : Prop := ∀ b ∈ B, ψ (ofAdd b) = ζ (ofAdd b)
variable {f g h : (Multiplicative (I → ℤ_[p]) →* ℂ_[p]) → ℤ} {B : Submodule ℤ_[p] (I → ℤ_[p])} {ζ ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]}
theorem sumOfFlats_congr (a : flR f) (e : ∀ ψ ∈ FiniteOrderCharacters₂ p _, g ψ = f ψ) : flR g := a.imp fun _ c => ⟨c.1, fun ψ m => (e ψ m).trans (c.2 ψ m)⟩
theorem sumOfFlats_of_eq_zero (e : ∀ ψ ∈ FiniteOrderCharacters₂ p _, g ψ = 0) : flR g := ⟨0, by simp, fun ψ m => (e ψ m).trans (by simp [va])⟩
theorem sumOfFlats_add (a : flR f) (b : flR g) (e : ∀ ψ ∈ FiniteOrderCharacters₂ p _, h ψ = f ψ + g ψ) : flR h := by
  obtain ⟨c, c1, c2⟩ := a
  obtain ⟨d, d1, d2⟩ := b
  refine ⟨c + d, fun w m => (Finset.mem_union.1 (Finsupp.support_add m)).elim (c1 w) (d1 w), fun ψ m => ?_⟩
  rw [e ψ m, c2 ψ m, d2 ψ m, va, va, va, Finsupp.sum_add_index']
  · exact fun _ => ite_self _
  · intro _ _ _
    split_ifs <;> simp
theorem sumOfFlats_indicator (z : ζ ∈ FiniteOrderCharacters₂ p _) (s : IsCutOutByPadicHoms p (Multiplicative.ofAdd '' (B : Set (I → ℤ_[p])))) (n : ℤ) : flR fun ψ => if flF B ζ ψ then n else 0 :=
  ⟨.single (B, ζ) n, fun w m => by obtain rfl := (Finsupp.mem_support_single ..).1 m |>.1; exact ⟨z, s⟩, fun ψ _ => by
    rw [va, Finsupp.sum_single_index]
    · exact if_congr Iff.rfl rfl rfl
    · exact ite_self _⟩
theorem sumOfFlats_sum {α : Type} (S : Finset α) {f : α → (Multiplicative (I → ℤ_[p]) →* ℂ_[p]) → ℤ} (a : ∀ v, flR (f v)) : flR fun ψ => ∑ v ∈ S, f v ψ := by
  induction S using Finset.induction_on with
  | empty => exact sumOfFlats_of_eq_zero fun _ _ => rfl
  | insert v S n ih => exact sumOfFlats_add (a v) ih fun _ _ => Finset.sum_insert n
theorem mem_flat_sup_span_iff (z : ζ ∈ FiniteOrderCharacters₂ p _) (m : ψ ∈ FiniteOrderCharacters₂ p _) (t : I → ℤ_[p]) : flF (B ⊔ Submodule.span ℤ_[p] {t}) ζ ψ ↔ flF B ζ ψ ∧ ψ (ofAdd t) = ζ (ofAdd t) := by
  refine ⟨fun o => ⟨fun b n => o b (Submodule.mem_sup_left n), o t (Submodule.mem_sup_right (Submodule.mem_span_singleton_self t))⟩, fun o b n => ?_⟩
  obtain ⟨b, nb, _, n', rfl⟩ := Submodule.mem_sup.1 n
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 n'
  have c : Continuous fun a : ℤ_[p] => ofAdd (a • t) := continuous_ofAdd.comp (continuous_id.smul continuous_const)
  rw [ofAdd_add, map_mul, map_mul, o.1 b nb]
  refine congrArg _ (congrFun (PadicInt.denseRange_natCast.equalizer ((IsLocallyConstant.continuous m).comp c) ((IsLocallyConstant.continuous z).comp c) (funext fun k => ?_)) a)
  simp only [Function.comp, Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow, o.2]
theorem isGenericallyConstantOnFlats_ite_eq_one (a : IsGenericallyConstantOnFlats f) (y) : IsGenericallyConstantOnFlats fun ψ => if ψ y = 1 then 0 else f ψ := fun B s ζ z => by
  obtain ⟨c, S, s1, s2⟩ := a B s ζ z
  by_cases m : y ∈ B
  · exact ⟨if ζ y = 1 then 0 else c, S, s1, fun ψ n o q => by simp only [o y m, s2 ψ n o q]⟩
  · exact ⟨c, insert y S, fun x n => (Finset.mem_insert.1 n).elim (fun e => e ▸ m) (s1 x), fun ψ n o q =>
      (if_neg (q y (Finset.mem_insert_self ..))).trans (s2 ψ n o fun x r => q x (Finset.mem_insert_of_mem r))⟩
variable [Fintype I]
theorem isCutOutByPadicHoms_of_saturated (h : ∀ t (n : ℕ), n ≠ 0 → n • t ∈ B → t ∈ B) : IsCutOutByPadicHoms p (Multiplicative.ofAdd '' (B : Set (I → ℤ_[p]))) := fun y n => by
  have : Module.IsTorsionFree ℤ_[p] ((I → ℤ_[p]) ⧸ B) := .of_smul_eq_zero fun a t o => or_iff_not_imp_left.2 fun a0 => by
    obtain ⟨t, rfl⟩ := B.mkQ_surjective t
    rw [PadicInt.unitCoeff_spec a0, mul_smul, ← Units.smul_def, smul_eq_zero_iff_eq, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul] at o
    exact (Submodule.Quotient.mk_eq_zero B).2 (h t _ (pow_ne_zero _ hp.out.ne_zero) ((Submodule.Quotient.mk_eq_zero B).1 o))
  obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℤ_[p] (B.mkQ y.toAdd)).1 fun o => n ⟨_, (Submodule.Quotient.mk_eq_zero B).1 o, rfl⟩)
  refine ⟨AddMonoidHom.toMultiplicative (l ∘ₗ B.mkQ).toAddMonoidHom, continuous_ofAdd.comp ((l ∘ₗ B.mkQ).continuous_on_pi.comp continuous_toAdd), hl, ?_⟩
  rintro _ ⟨b, m, rfl⟩
  exact (congrArg l ((Submodule.Quotient.mk_eq_zero B).2 m)).trans l.map_zero
theorem sumOfFlats_restrict_flat (B : Submodule ℤ_[p] (I → ℤ_[p])) : ∀ f, IsGenericallyConstantOnFlats f → ∀ ζ ∈ FiniteOrderCharacters₂ p _, flR fun ψ => if flF B ζ ψ then f ψ else 0 := by
  induction B using IsNoetherian.induction with
  | hgt B ih =>
  intro f a ζ z
  have W : ∀ t ∉ B, ∀ f, IsGenericallyConstantOnFlats f → ∀ v, flR fun ψ => if flF B ζ ψ ∧ ψ (ofAdd t) = v then f ψ else 0 := fun t n f a v => by
    by_cases e : ∃ η ∈ FiniteOrderCharacters₂ p _, flF B ζ η ∧ η (ofAdd t) = v
    · obtain ⟨η, e, e1, rfl⟩ := e
      refine sumOfFlats_congr (ih _ (Submodule.lt_sup_iff_notMem.2 n) f a η e) fun ψ m => if_congr ?_ rfl rfl
      rw [mem_flat_sup_span_iff e m]
      exact and_congr_left' (forall₂_congr fun b o => by rw [e1 b o])
    · exact sumOfFlats_of_eq_zero fun ψ m => if_neg fun o => e ⟨ψ, m, o⟩
  by_cases s : ∀ t (n : ℕ), n ≠ 0 → n • t ∈ B → t ∈ B
  swap
  · push Not at s
    obtain ⟨t, n, n0, m, o⟩ := s
    refine sumOfFlats_congr (sumOfFlats_sum (Polynomial.nthRoots n (ζ (ofAdd (n • t)))).toFinset (W t o f a)) fun ψ _ => ?_
    by_cases q : flF B ζ ψ
    · simp only [q, true_and, if_true, Finset.sum_ite_eq]
      rw [if_pos (Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero n0)).2 (by rw [← q _ m, ofAdd_nsmul, map_pow])))]
    · simp [q]
  have J : ∀ S : Finset (Multiplicative (I → ℤ_[p])), (∀ y ∈ S, y.toAdd ∉ B) → ∀ f, IsGenericallyConstantOnFlats f → (∀ ψ ∈ FiniteOrderCharacters₂ p _, flF B ζ ψ → (∀ y ∈ S, ψ y ≠ 1) → f ψ = 0) → flR fun ψ => if flF B ζ ψ then f ψ else 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ f _ o => sumOfFlats_of_eq_zero fun ψ m => ite_eq_right_iff.2 fun q => o ψ m q (by simp)
    | insert y S _ ih =>
      intro n f a o
      refine sumOfFlats_add (W _ (n y (Finset.mem_insert_self ..)) f a 1) (ih (fun x r => n x (Finset.mem_insert_of_mem r)) _ (isGenericallyConstantOnFlats_ite_eq_one a y) fun ψ m q r =>
        ite_eq_left_iff.2 fun u => o ψ m q fun x k => (Finset.mem_insert.1 k).elim (fun e => e ▸ u) (r x)) fun ψ _ => ?_
      by_cases q : flF B ζ ψ <;> by_cases r : ψ y = 1 <;> simp [q, r]
  obtain ⟨c, S, s1, s2⟩ := a _ (isCutOutByPadicHoms_of_saturated s) ζ z
  refine sumOfFlats_add (sumOfFlats_indicator z (isCutOutByPadicHoms_of_saturated s) c) (J S (fun y m o => s1 y m ⟨_, o, rfl⟩) (f · - c) (fun B s ζ z => ?_) fun ψ m q r => sub_eq_zero.2 (s2 ψ m ?_ r)) fun ψ _ => ?_
  · obtain ⟨d, S, s1, s2⟩ := a B s ζ z
    exact ⟨d - c, S, s1, fun ψ m o q => congrArg (· - c) (s2 ψ m o q)⟩
  · rintro _ ⟨b, n, rfl⟩
    exact q b n
  · by_cases q : flF B ζ ψ <;> simp [q]
theorem flatDecomposition_holds : ProPGrothendieck.VirtuallySolubleAction.FlatDecomposition := fun _ _ _ _ i a => sumOfFlats_congr (sumOfFlats_restrict_flat ⊥ i a 1 (IsLocallyConstant.const 1)) fun ψ _ => (if_pos fun b m => by
  rw [(Submodule.mem_bot _).1 m, ofAdd_zero, map_one, map_one]).symm
end ProPGrothendieck.VirtuallySolubleAction

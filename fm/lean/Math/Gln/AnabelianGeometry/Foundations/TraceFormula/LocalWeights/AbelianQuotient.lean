import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.NormInvariance
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ} {I J C : NonUnitalMatrixSubalgebra ka K k}
  {Om : Type} [Field Om]

theorem mem_matrix_submodule_of_eq {W : Submodule X.kb (Matrix (Fin k) (Fin k) X.L)} {a b} (h : b ∈ W) (e : a = b) : a ∈ W := e ▸ h

theorem commute_of_mem_onePlusExtendedSubalgebra (hc : ∀ a ∈ C, ∀ b ∈ C, Commute a b) {a b : G X k} (ha : a ∈ OnePlusExtendedSubalgebra X C) (hb : b ∈ OnePlusExtendedSubalgebra X C) : Commute a b := by
  induction ha using Subgroup.closure_induction with
  | one => exact Commute.one_left _
  | mul _ _ _ _ h h' => exact h.mul_left h'
  | inv _ _ h => exact h.inv_left
  | mem a ha =>
  induction hb using Subgroup.closure_induction with
  | one => exact Commute.one_right _
  | mul _ _ _ _ h h' => exact h.mul_right h'
  | inv _ _ h => exact h.inv_right
  | mem b hb =>
  have := lie_commutator_mem_of_mem_constantExtensionSpan (W := ⊥) (fun a ha b hb => by rw [(hc a ha b hb).eq, sub_self, map_zero]; exact zero_mem _) ha hb
  rw [Submodule.mem_bot] at this
  refine Units.ext (sub_eq_zero.1 ?_)
  rw [← this, Units.val_mul, Units.val_mul]; noncomm_ring

theorem exists_mul_eq_of_mem_onePlusExtendedSubalgebra (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) (hs : J.toSubmodule = C.toSubmodule ⊔ I.toSubmodule)
    (hid : ∀ a ∈ J, ∀ b ∈ I, a * b ∈ I ∧ b * a ∈ I) {g : G X k} (hg : g ∈ OnePlusExtendedSubalgebra X J) : ∃ a ∈ OnePlusExtendedSubalgebra X C, ∃ b ∈ OnePlusExtendedSubalgebra X I, g = a * b := by
  have h1 : ConstantExtensionSpan (k := k) X (J : Set (Matrix (Fin k) (Fin k) K)) ≤ ConstantExtensionSpan (k := k) X (C : Set (Matrix (Fin k) (Fin k) K)) ⊔ ConstantExtensionSpan (k := k) X (I : Set (Matrix (Fin k) (Fin k) K)) := constantExtensionSpan_le fun y hy => by
    have : y ∈ C.toSubmodule ⊔ I.toSubmodule := hs.le hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 this
    rw [map_add]
    exact Submodule.add_mem_sup (matrixBaseChangeHom_mem_constantExtensionSpan ha) (matrixBaseChangeHom_mem_constantExtensionSpan hb)
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (h1 (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ hg))
  have ha' : a ∈ ConstantExtensionSpan (k := k) X J := constantExtensionSpan_mono (X := X) (S := SetLike.coe C) (T := SetLike.coe J) (show ∀ y ∈ C, y ∈ J from fun y hy => (hs.ge (Submodule.mem_sup_left hy) :)) ha
  obtain ⟨c, hc⟩ := exists_unit_sub_one_eq_of_mem_constantExtensionSpan H hJ.2.1 ha'
  rw [← hc] at ha ha' e
  refine ⟨c, mem_onePlusExtendedSubalgebra_of_sub_one_mem_span ha, c⁻¹ * g, mem_onePlusExtendedSubalgebra_of_sub_one_mem_span ?_, by group⟩
  have := add_mem hb (mul_mem_constantExtensionSpan_of_mul_mem (X := X) (S := SetLike.coe J) (T := SetLike.coe I) (U := SetLike.coe I) (fun a ha b hb => (hid a ha b hb).1) (inv_sub_one_mem_constantExtensionSpan H hJ ha') hb)
  refine mem_matrix_submodule_of_eq this ?_
  rw [eq_sub_of_add_eq' e, Units.val_mul, sub_sub_sub_cancel_right, sub_mul, one_mul, mul_sub, Units.inv_mul]; abel

theorem abelianQuotientNorm_near (H : LocalExtensionProperties X x t) (hI : IsNilpotentLevelSubalgebra x N I) {S : Set (Matrix (Fin k) (Fin k) K)} (h1 : ∀ y ∈ S, y ∈ I)
    (h2 : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ S) {u v : G X k} (hu : u.val - 1 ∈ ConstantExtensionSpan (k := k) X I) (hv : v.val - u.val ∈ ConstantExtensionSpan (k := k) X S) :
    (u⁻¹ * v).val - 1 ∈ ConstantExtensionSpan (k := k) X S := by
  have := add_mem hv (mul_mem_constantExtensionSpan_of_mul_mem h2 (inv_sub_one_mem_constantExtensionSpan H hI hu) (constantExtensionSpan_mono h1 hv))
  refine mem_matrix_submodule_of_eq this ?_
  rw [Units.val_mul, sub_mul, one_mul, mul_sub, Units.inv_mul]; abel

theorem nm_sub_one_sub_sum_mem_constantExtensionSpan (H : LocalExtensionProperties X x t) (hI : IsNilpotentLevelSubalgebra x N I) {S : Set (Matrix (Fin k) (Fin k) K)}
    (h2 : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ S) {u : G X k} (hu : u ∈ OnePlusExtendedSubalgebra X I) (n : ℕ) :
    (nm (tg X) n u).val - 1 - ∑ a ∈ Finset.range n, (((tg X)^[a] u).val - 1) ∈ ConstantExtensionSpan (k := k) X S := by
  have hτ : ∀ g ∈ OnePlusExtendedSubalgebra X I, tg X g ∈ OnePlusExtendedSubalgebra X I := fun _ => tg_mem_JJ H.ok
  induction n with
  | zero => simp [nm]
  | succ n ih =>
    have := add_mem ih (mul_mem_constantExtensionSpan_of_mul_mem h2 (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI (nm_mem_of_stable hτ hu n)) (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI (iterate_mem_of_stable hτ hu n)))
    rw [nm_succ_eq_mul_iterate, mul_sub_one_eq_add_add_mul, Finset.sum_range_succ]
    refine mem_matrix_submodule_of_eq this ?_
    abel

theorem exists_io_sub_one_eq_sum_iterate_tg (H : LocalExtensionProperties X x t) (hI : IsNilpotentLevelSubalgebra x N I) {u : G X k} (hu : u ∈ OnePlusExtendedSubalgebra X I) :
    ∃ γ, (io X γ).val - 1 = ∑ a ∈ Finset.range X.n, (((tg X)^[a] u).val - 1) := by
  obtain ⟨s, hs, e⟩ := exists_matrixGaloisTrace_smul_eq H.ok (k := k) (S := I.toSubmodule) (sub_one_mem_constantExtensionSpan_of_mem_JJ H hI hu) 1
  obtain ⟨γ, hγ⟩ := exists_unit_eq_one_add_of_nil hI.2.1 hs
  refine ⟨γ, ?_⟩
  rw [io_val_sub_one, hγ, add_sub_cancel_left, ← e, one_smul]
  refine Finset.sum_congr rfl fun a h => ?_
  clear h
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tg_val_sub_one]

theorem exists_norm_eq_io_of_commute (H : LocalExtensionProperties X x t) (hc : ∀ a ∈ C, ∀ b ∈ C, Commute a b) {c : G X k} (h : c ∈ OnePlusExtendedSubalgebra X C) : ∃ γ, TwistedNorm₃ X c = io X γ := by
  have h1 := (mul_map_nm_eq_and_nm_map_comm (τ := tg X) X.n c).1
  rw [iterate_tg_degree_eq_self H, ← (commute_of_mem_onePlusExtendedSubalgebra hc h (nm_mem_of_stable (fun _ => tg_mem_JJ H.ok) h X.n)).eq] at h1
  obtain ⟨γ, e⟩ := exists_io_eq_of_tg_fixed H (mul_left_cancel h1)
  exact ⟨γ, e.symm⟩

theorem exists_abelian_quotient_characters_factor_norm (Om : Type) [Field Om] (H : LocalExtensionProperties X x t) (hI : IsNilpotentLevelSubalgebra x N I) (hJ : IsNilpotentLevelSubalgebra x N J) (hs : J.toSubmodule = C.toSubmodule ⊔ I.toSubmodule)
    (hc : ∀ a ∈ C, ∀ b ∈ C, Commute a b) (hid : ∀ a ∈ J, ∀ b ∈ I, a * b ∈ I ∧ b * a ∈ I) :
    ∃ (Q : Type) (_ : CommGroup Q) (f : G X k → Q), (∀ a ∈ OnePlusExtendedSubalgebra X J, ∀ b ∈ OnePlusExtendedSubalgebra X J, f (a * b) = f a * f b) ∧
      (∀ h ∈ Kb X x N, h ∈ OnePlusExtendedSubalgebra X J ∧ f h = 1 ∧ f (TwistedNorm₃ X h) = 1) ∧
      (∀ κ ∈ OnePlusExtendedSubalgebra X I, ∀ γ : G X k, γ.val - 1 = ∑ a ∈ Finset.range X.n, (((tg X)^[a] κ).val - 1) → γ ∈ OnePlusExtendedSubalgebra X J ∧ f (TwistedNorm₃ X κ) = f γ) ∧
      ∀ Θ : GL (Fin k) K → Om, Chr x N I J Θ → ∀ γ γ', io X γ ∈ OnePlusExtendedSubalgebra X J → io X γ' ∈ OnePlusExtendedSubalgebra X J → f (io X γ) = f (io X γ') → Θ γ = Θ γ' := by
  have hle : ∀ y ∈ I, y ∈ J := fun y hy => (hs.ge (Submodule.mem_sup_right hy) :)
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := exists_subspace_forall_character_eq_one Om H.un hI hJ.2.1 hle hid
  have hm : ConstantExtensionSpan (k := k) X (S : Set (Matrix (Fin k) (Fin k) K)) ≤ ConstantExtensionSpan (k := k) X (I : Set (Matrix (Fin k) (Fin k) K)) := constantExtensionSpan_mono s1
  let Z : Subgroup (G X k) :=
    { carrier := {g : G X k | g.val - 1 ∈ ConstantExtensionSpan (k := k) X S}
      mul_mem' := fun {a b} ha hb => by
        show (a * b).val - 1 ∈ ConstantExtensionSpan (k := k) X S
        rw [mul_sub_one_eq_add_add_mul]; exact add_mem (add_mem ha hb) (mul_mem_constantExtensionSpan_of_mul_mem (X := X) (S := SetLike.coe I) (T := SetLike.coe I) (U := SetLike.coe S) s2 (a := a.val - 1) (b := b.val - 1) (hm ha) (hm hb))
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simpa using abelianQuotientNorm_near (k := k) (S := SetLike.coe S) H hI s1 s2 (v := 1) (hm ha) (by simpa using neg_mem (show a.val - 1 ∈ ConstantExtensionSpan (k := k) X S from ha)) }
  have hZ : Z ≤ OnePlusExtendedSubalgebra X I := fun g hg => mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (hm hg)
  have hB : OnePlusExtendedSubalgebra X I ≤ OnePlusExtendedSubalgebra X J := onePlusExtendedSubalgebra_mono hle
  obtain ⟨Q, iQ, f, f1, f2⟩ := exists_commGroup_map_mul_eq_one_iff_mem (OnePlusExtendedSubalgebra X J) (OnePlusExtendedSubalgebra X C) (OnePlusExtendedSubalgebra X I) Z hZ hB
    (onePlusExtendedSubalgebra_mono fun y hy => (hs.ge (Submodule.mem_sup_left hy) :)) (fun a ha b hb => commute_of_mem_onePlusExtendedSubalgebra hc ha hb)
    (fun g hg b hb => by
      have b1 := sub_one_mem_constantExtensionSpan_of_mem_JJ H hI hb
      refine abelianQuotientNorm_near (k := k) (S := SetLike.coe S) H hI s1 s2 b1 ?_
      have b2 := add_mem b1 (mul_mem_constantExtensionSpan_of_mul_mem (X := X) (S := SetLike.coe I) (T := SetLike.coe J) (U := SetLike.coe I) (fun b hb a ha => (hid a ha b hb).2) b1 (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ (inv_mem hg)))
      have := lie_commutator_mem_of_mem_constantExtensionSpan (X := X) (S := SetLike.coe J) (T := SetLike.coe I) (fun a ha b hb => matrixBaseChangeHom_mem_constantExtensionSpan (X := X) (S := SetLike.coe S) (s3 a ha b hb)) (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ hg) b2
      refine mem_matrix_submodule_of_eq this ?_
      simp only [Units.val_mul, mul_sub, sub_mul, add_sub_cancel, mul_one, one_mul, mul_assoc, Units.inv_mul, Units.mul_inv]
      abel) (fun g hg => exists_mul_eq_of_mem_onePlusExtendedSubalgebra H hJ hs hid hg)
  have hK : Kb X x N ≤ Z := (Subgroup.closure_le _).2 fun g hg =>
    mem_constantExtensionSpan_of_valuation_le_pow (k := k) (S := SetLike.coe S) H hI.1 s4 fun V hV => (hg V hV).2 _ (H.up V hV)
  have f3 : ∀ a ∈ OnePlusExtendedSubalgebra X J, ∀ b ∈ OnePlusExtendedSubalgebra X J, f a = f b ↔ a⁻¹ * b ∈ Z := fun a ha b hb => by
    have m := mul_mem (inv_mem ha) hb
    have := f1 a ha _ m
    rw [mul_inv_cancel_left] at this
    rw [← f2 _ m, this, left_eq_mul]
  refine ⟨Q, iQ, f, f1, fun h hh => ⟨hB (hZ (hK hh)), (f2 _ (hB (hZ (hK hh)))).2 (hK hh), ?_⟩, fun κ hκ γ e => ?_, fun Θ hΘ γ γ' h h' e => ?_⟩
  · have : TwistedNorm₃ X h ∈ Z := nm_mem_of_stable (fun g hg => by
      show (tg X g).val - 1 ∈ ConstantExtensionSpan (k := k) X S
      rw [tg_val_sub_one]; exact twist_mem_constantExtensionSpan H.ok hg) (hK hh) _
    exact (f2 _ (hB (hZ this))).2 this
  · have hτ : ∀ g ∈ OnePlusExtendedSubalgebra X I, tg X g ∈ OnePlusExtendedSubalgebra X I := fun _ => tg_mem_JJ H.ok
    have g1 : γ.val - 1 ∈ ConstantExtensionSpan (k := k) X I := by rw [e]; exact sum_mem fun a _ => sub_one_mem_constantExtensionSpan_of_mem_JJ H hI (iterate_mem_of_stable hτ hκ a)
    have g2 := nm_sub_one_sub_sum_mem_constantExtensionSpan (k := k) (S := SetLike.coe S) H hI s2 hκ X.n
    rw [← e, sub_sub_sub_cancel_right] at g2
    exact ⟨hB (mem_onePlusExtendedSubalgebra_of_sub_one_mem_span g1), ((f3 _ (hB (mem_onePlusExtendedSubalgebra_of_sub_one_mem_span g1)) _ (hB (nm_mem_of_stable hτ hκ _))).2 (abelianQuotientNorm_near (k := k) (S := SetLike.coe S) H hI s1 s2 g1 g2)).symm⟩
  · have h1 : ((io X γ)⁻¹ * io X γ').val - 1 ∈ ConstantExtensionSpan (k := k) X S := (f3 _ h _ h').1 e
    rw [← map_inv, ← map_mul, io_val_sub_one] at h1
    have m := mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ h
    have := hΘ.2.1 γ m _ (mul_mem (inv_mem m) (mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ h'))
    rw [mul_inv_cancel_left, s5 Θ hΘ _ (mem_of_matrixBaseChangeHom_mem_constantExtensionSpan H.ok h1), mul_one] at this
    exact this.symm
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

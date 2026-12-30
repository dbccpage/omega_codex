import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.DeterminantBounds

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence

variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

def HasIntegralEntries₆ (A : Matrix (Fin n) (Fin n) F) : Prop := ∀ a b, ‖A a b‖ ≤ 1
def IntegralMatrixGroup (x : GL (Fin n) F) : Prop := HasIntegralEntries₆ x.val ∧ HasIntegralEntries₆ x.inv
def IsLastRowNearIdentity (δ : ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : Prop := ∀ b, ‖(A - 1) (Fin.last n) b‖ ≤ δ
def CongruenceMatrixGroup (δ : ℝ) (x : GL (Fin (n + 1)) F) : Prop := IntegralMatrixGroup x ∧ IsLastRowNearIdentity δ x.val
def Omg (δ c : ℝ) (x : GL (Fin (n + 1)) F) : Prop := HasIntegralEntries₆ x.val ∧ IsLastRowNearIdentity δ x.val ∧ ‖x.val.det‖ = c

theorem sum_le {δ : ℝ} (h0 : 0 ≤ δ) (f g : Fin n → F) (hf : ∀ l, ‖f l‖ ≤ δ) (hg : ∀ l, ‖g l‖ ≤ 1) :
    ‖∑ l, f l * g l‖ ≤ δ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => by
    rw [norm_mul]
    calc ‖f l‖ * ‖g l‖ ≤ δ * 1 := mul_le_mul (hf l) (hg l) (norm_nonneg _) h0
      _ = δ := mul_one δ

theorem HasIntegralEntries₆.mul {A B : Matrix (Fin n) (Fin n) F} (hA : HasIntegralEntries₆ A) (hB : HasIntegralEntries₆ B) : HasIntegralEntries₆ (A * B) := fun a b => by
  rw [Matrix.mul_apply]; exact sum_le zero_le_one _ _ (fun l => hA a l) (fun l => hB l b)

theorem HasIntegralEntries₆.one : HasIntegralEntries₆ (1 : Matrix (Fin n) (Fin n) F) := fun a b => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem IntegralMatrixGroup.inv {x : GL (Fin n) F} (h : IntegralMatrixGroup x) : IntegralMatrixGroup x⁻¹ := ⟨h.2, h.1⟩
theorem IntegralMatrixGroup.mul {x y : GL (Fin n) F} (h : IntegralMatrixGroup x) (h' : IntegralMatrixGroup y) : IntegralMatrixGroup (x * y) := ⟨h.1.mul h'.1, h'.2.mul h.2⟩

theorem IntegralMatrixGroup.det {x : GL (Fin n) F} (h : IntegralMatrixGroup x) : ‖x.val.det‖ = 1 := by
  have e : ‖x.val.det‖ * ‖x.inv.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, x.val_inv, Matrix.det_one, norm_one]
  refine le_antisymm (det_le h.1) ?_
  calc (1 : ℝ) = ‖x.val.det‖ * ‖x.inv.det‖ := e.symm
    _ ≤ ‖x.val.det‖ * 1 := mul_le_mul_of_nonneg_left (det_le h.2) (norm_nonneg _)
    _ = _ := mul_one _

theorem integralMatrixGroup_of_norm_det_eq_one {x : GL (Fin n) F} (h : HasIntegralEntries₆ x.val) (hd : ‖x.val.det‖ = 1) : IntegralMatrixGroup x :=
  ⟨h, fun a b => by simpa [hd] using inv_le x h a b⟩

theorem CongruenceMatrixGroup.mul {δ : ℝ} {x y : GL (Fin (n + 1)) F} (h : CongruenceMatrixGroup δ x) (h' : CongruenceMatrixGroup δ y) : CongruenceMatrixGroup δ (x * y) := by
  refine ⟨h.1.mul h'.1, fun b => ?_⟩
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (h.2 b)
  have e : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by rw [Units.val_mul]; noncomm_ring
  rw [e, Matrix.add_apply, Matrix.mul_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (sum_le h0 _ _ (fun l => h.2 l) (fun l => h'.1.1 l b)) (h'.2 b))

theorem CongruenceMatrixGroup.inv {δ : ℝ} {x : GL (Fin (n + 1)) F} (h : CongruenceMatrixGroup δ x) : CongruenceMatrixGroup δ x⁻¹ := by
  refine ⟨h.1.inv, fun b => ?_⟩
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (h.2 b)
  have e : (x⁻¹).val - 1 = -((x.val - 1) * (x⁻¹).val) := by rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
  rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  exact sum_le h0 _ _ (fun l => h.2 l) (fun l => h.1.2 l b)

theorem close {δ c : ℝ} (hc : 0 < c) (hδ : δ ≤ 1) {x x' : GL (Fin (n + 1)) F} (h : Omg δ c x) (h' : Omg δ c x')
    (hx : ∀ a b, ‖(x'.val - x.val) a b‖ ≤ c * δ) : CongruenceMatrixGroup δ (x⁻¹ * x') := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (h.2.1 0)
  have e : (x⁻¹ * x').val - 1 = (x⁻¹).val * (x'.val - x.val) := by
    rw [Units.val_mul, mul_sub, Units.inv_mul]
  have b1 : ∀ a b, ‖((x⁻¹ * x').val - 1) a b‖ ≤ δ := fun a b => by
    rw [e, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => ?_
    rw [norm_mul]
    have i1 : ‖(x⁻¹).val a l‖ ≤ c⁻¹ := by
      have := inv_le x h.1 a l
      rwa [h.2.2] at this
    calc ‖(x⁻¹).val a l‖ * ‖(x'.val - x.val) l b‖ ≤ c⁻¹ * (c * δ) :=
          mul_le_mul i1 (hx l b) (norm_nonneg _) (inv_nonneg.2 hc.le)
      _ = δ := by field_simp
  have i2 : HasIntegralEntries₆ (x⁻¹ * x').val := fun a b => by
    have : (x⁻¹ * x').val a b = ((x⁻¹ * x').val - 1) a b + (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) a b := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((b1 a b).trans hδ) (HasIntegralEntries₆.one a b))
  refine ⟨integralMatrixGroup_of_norm_det_eq_one i2 ?_, fun b => b1 _ b⟩
  have d1 : (x⁻¹).val.det * x.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have d2 : ‖(x⁻¹).val.det‖ * c = 1 := by rw [← h.2.2, ← norm_mul, d1, norm_one]
  rw [Units.val_mul, Matrix.det_mul, norm_mul, h'.2.2, d2]

theorem pick {α β : Type} [Nonempty α] (Ω : Set α) (r : α → α → Prop) (hs : ∀ x y, r x y → r y x)
    (ht : ∀ x y z, r x y → r y z → r x z) (P : α → Prop) (hP : ∀ x ∈ Ω, ∃ y, P y ∧ r y x) (f : α → β) (s : Finset β)
    (hf : ∀ y, P y → f y ∈ s) (hi : ∀ y y', P y → P y' → f y = f y' → r y y') :
    ∃ R : Finset α, (∀ y ∈ R, P y) ∧ ∀ x ∈ Ω, ∃! y, y ∈ R ∧ r y x := by
  classical
  let rep : α → α := fun x => Classical.epsilon fun y => P y ∧ r y x
  have sp : ∀ x ∈ Ω, P (rep x) ∧ r (rep x) x := fun x hx => Classical.epsilon_spec (hP x hx)
  have cl : ∀ x x', r x x' → rep x = rep x' := fun x x' h => by
    have : (fun y => P y ∧ r y x) = fun y => P y ∧ r y x' := funext fun y => propext
      ⟨fun a => ⟨a.1, ht _ _ _ a.2 h⟩, fun a => ⟨a.1, ht _ _ _ a.2 (hs _ _ h)⟩⟩
    show Classical.epsilon _ = Classical.epsilon _
    rw [this]
  have fin : (rep '' Ω).Finite := by
    refine Set.Finite.of_finite_image (f := f) (s.finite_toSet.subset ?_) ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hf _ (sp x hx).1
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
      have := hi _ _ (sp x hx).1 (sp x' hx').1 e
      exact cl _ _ (ht _ _ _ (hs _ _ (sp x hx).2) (ht _ _ _ this (sp x' hx').2))
  refine ⟨fin.toFinset, fun y hy => ?_, fun x hx => ⟨rep x, ⟨?_, (sp x hx).2⟩, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := fin.mem_toFinset.1 hy
    exact (sp x hx).1
  · exact fin.mem_toFinset.2 ⟨x, hx, rfl⟩
  · rintro y ⟨hy, hyx⟩
    obtain ⟨x', hx', rfl⟩ := fin.mem_toFinset.1 hy
    exact cl _ _ (ht _ _ _ (hs _ _ (sp x' hx').2) hyx)

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence

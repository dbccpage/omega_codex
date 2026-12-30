import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.CutoffVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTypeTestFunction
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.SymmetricFunctions

theorem ev_add {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  refine B.ext _ _ ?_ fun w => ?_
  · rw [map_add, (B.ev v x).1, (B.ev v y).1, (B.ev v _).1, add_zero]
  · by_cases h : w = v
    · subst h; rw [map_add, (B.ev w x).2.1, (B.ev w y).2.1, (B.ev w _).2.1]
    · rw [map_add, (B.ev v x).2.2 w h, (B.ev v y).2.2 w h, (B.ev v _).2.2 w h, add_zero]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → St_w0 := by
  intro hbas hcmp hpsi hmat k _ _ u n c t₀ ht hθ1
  have B := hbas k
  have M := hmat (u.adicCompletion k) n
  haveI : IsUltrametricDist (u.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm u x).2.2 y).2
  have um : ∀ x y : u.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((B.nrm u x).2.2 y).2
  set θ : u.adicCompletion k → ℂ := fun x => psi (algebraMap k _ c * ev u x) with hθ
  have θadd : ∀ x y, θ (x + y) = θ x * θ y := fun x y => by
    simp only [hθ]; rw [ev_add B, mul_add]; exact (hpsi k).1 _ _
  have u1 : Uni (1 : GL (Fin n) (u.adicCompletion k)) := ((M.z0 1).1).2 (M.qs 0).1
  have umul : ∀ g h : GL (Fin n) (u.adicCompletion k), Uni g → Uni h → Uni (g * h) := fun g h hg hh => ((M.z0 _).1).2 ((M.qs 0).2.1 g h (((M.z0 g).1).1 hg) (((M.z0 h).1).1 hh))
  have uinv : ∀ g : GL (Fin n) (u.adicCompletion k), Uni g → Uni g⁻¹ := fun g hg => ((M.z0 _).1).2 ((M.qs 0).2.2 g (((M.z0 g).1).1 hg))
  have mulB : ∀ (X Y : Matrix (Fin n) (Fin n) (u.adicCompletion k)) (a b : ℝ), 0 ≤ a → 0 ≤ b → (∀ i j, ‖X i j‖ ≤ a) → (∀ i j, ‖Y i j‖ ≤ b) → ∀ i j, ‖(X * Y) i j‖ ≤ a * b := by
    intro X Y a b ha hb hX hY i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun l _ => by
      rw [norm_mul]; exact mul_le_mul (hX i l) (hY l j) (norm_nonneg _) ha
  have intK : ∀ κ ∈ KO u n, ∀ a b, ‖κ.val a b‖ ≤ 1 := fun κ hκ a b => (((hcmp k n).ko u κ).1 hκ a b).1
  set Kt : Set (GL (Fin n) (u.adicCompletion k)) := {κ | κ ∈ KO u n ∧ ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖t₀‖} with hKt
  have k1 : (1 : GL (Fin n) (u.adicCompletion k)) ∈ Kt := ⟨(KO u n).one_mem, fun a b => by simp⟩
  have kmul : ∀ κ κ', κ ∈ Kt → κ' ∈ Kt → κ * κ' ∈ Kt := fun κ κ' h h' => ⟨(KO u n).mul_mem h.1 h'.1, fun a b => by
    have e : (κ * κ').val - 1 = κ.val * (κ'.val - 1) + (κ.val - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [e, Matrix.add_apply]
    refine le_trans (um _ _) (max_le ?_ (h.2 a b))
    simpa using mulB κ.val (κ'.val - 1) 1 ‖t₀‖ zero_le_one (norm_nonneg _) (intK κ h.1) h'.2 a b⟩
  have kinv : ∀ κ, κ ∈ Kt → κ⁻¹ ∈ Kt := fun κ h => ⟨(KO u n).inv_mem h.1, fun a b => by
    have e : κ⁻¹.val - 1 = -(κ⁻¹.val * (κ.val - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel]; simp
    rw [e, Matrix.neg_apply, norm_neg]
    simpa using mulB κ⁻¹.val (κ.val - 1) 1 ‖t₀‖ zero_le_one (norm_nonneg _) (intK κ⁻¹ ((KO u n).inv_mem h.1)) h.2 a b⟩
  have supK : ∀ κ ∈ Kt, θ (sup 0 κ) = 1 := fun κ h => by
    refine hθ1 _ ?_
    unfold sup
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun b _ => ?_
    split_ifs with hab
    · have hne : a ≠ b := fun e => by rw [e] at hab; omega
      have := h.2 a b
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
    · rw [norm_zero]; exact norm_nonneg _
  have wd : ∀ y y' κ κ', Uni y → Uni y' → κ ∈ Kt → κ' ∈ Kt → y * κ = y' * κ' → θ (sup 0 y) = θ (sup 0 y') := by
    intro y y' κ κ' hy hy' hκ hκ' he
    have e1 : y'⁻¹ * y = κ' * κ⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he]; group
    have e2 : y = y' * (y'⁻¹ * y) := by group
    have h1 : θ (sup 0 (y'⁻¹ * y)) = 1 := by rw [e1]; exact supK _ (kmul _ _ hκ' (kinv _ hκ))
    rw [e2, M.sup 0 y' _ hy' (umul _ _ (uinv _ hy') hy), θadd, h1, mul_one]
  set w : GL (Fin n) (u.adicCompletion k) → ℂ := fun g => if h : ∃ y κ, Uni y ∧ κ ∈ Kt ∧ g = y * κ then θ (sup 0 h.choose) else 0 with hw
  have val : ∀ y κ, Uni y → κ ∈ Kt → w (y * κ) = θ (sup 0 y) := fun y κ hy hκ => by
    have hex : ∃ y' κ', Uni y' ∧ κ' ∈ Kt ∧ y * κ = y' * κ' := ⟨y, κ, hy, hκ, rfl⟩
    simp only [hw, dif_pos hex]
    obtain ⟨κ', h1, h2, h3⟩ := hex.choose_spec
    exact (wd y _ κ κ' hy h1 hκ h2 h3).symm
  have val0 : ∀ g, (¬ ∃ y κ, Uni y ∧ κ ∈ Kt ∧ g = y * κ) → w g = 0 := fun g h => by simp only [hw, dif_neg h]
  refine ⟨w, fun y g hy => ?_, fun κ hκ hκ' g => ?_, ?_⟩
  · by_cases h : ∃ y' κ, Uni y' ∧ κ ∈ Kt ∧ g = y' * κ
    · obtain ⟨y', κ, h1, h2, rfl⟩ := h
      rw [← mul_assoc, val _ _ (umul _ _ hy h1) h2, val _ _ h1 h2, M.sup 0 y y' hy h1, θadd]
    · rw [val0 g h, mul_zero]
      refine val0 _ fun ⟨y', κ, h1, h2, h3⟩ => h ⟨y⁻¹ * y', κ, umul _ _ (uinv _ hy) h1, h2, ?_⟩
      rw [mul_assoc, ← h3]; group
  · have hk : κ ∈ Kt := ⟨hκ, hκ'⟩
    by_cases h : ∃ y' κ', Uni y' ∧ κ' ∈ Kt ∧ g = y' * κ'
    · obtain ⟨y', κ', h1, h2, rfl⟩ := h
      rw [mul_assoc, val _ _ h1 (kmul _ _ h2 hk), val _ _ h1 h2]
    · rw [val0 g h]
      refine val0 _ fun ⟨y', κ', h1, h2, h3⟩ => h ⟨y', κ' * κ⁻¹, h1, kmul _ _ h2 (kinv _ hk), ?_⟩
      rw [← mul_assoc, ← h3]; group
  · have := val 1 1 u1 k1
    rw [mul_one] at this
    rw [this]
    exact supK 1 k1

end GeneralLinearForms.Proofs₂.WhittakerTypeTestFunction

import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open Matrix
theorem inv_mul_cancel_mat {G Q ι : Type} [Group G] [CommRing Q] [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι Q}
    (g : G) (m : Matrix ι ι Q) : ρ g⁻¹ * (ρ g * m) = m := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem mul_inv_cancel_mat {G Q ι : Type} [Group G] [CommRing Q] [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι Q}
    (g : G) (m : Matrix ι ι Q) : ρ g * (ρ g⁻¹ * m) = m := by
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem scal_mul {Q ι : Type} [CommRing Q] [Fintype ι] [DecidableEq ι] (c : Q) (m : Matrix ι ι Q) :
    c • (1 : Matrix ι ι Q) * m = c • m := by
  rw [Matrix.smul_mul, one_mul]

theorem mul_scal {Q ι : Type} [CommRing Q] [Fintype ι] [DecidableEq ι] (c : Q) (m : Matrix ι ι Q) :
    m * c • (1 : Matrix ι ι Q) = c • m := by
  rw [Matrix.mul_smul, mul_one]

variable {G Q A ι : Type} [Group G] [CommRing Q] [AddCommGroup A] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix ι ι Q} {B : Submodule Q (Matrix ι ι Q)} (hL : ∀ a, ∀ x ∈ B, a * x ∈ B) (hR : ∀ a, ∀ x ∈ B, x * a ∈ B)
  (hE : ∀ x ∈ B, ∀ i j, x i j • (1 : Matrix ι ι Q) ∈ B)
include hL hR hE


theorem exists_on_sub [Nonempty ι] {y : G → B →+ A}
    (hy : ∀ g h (x : B), y (g * h) x = y g x + y h ⟨ρ g⁻¹ * x * ρ g, hR _ _ (hL _ _ x.2)⟩)
    (h0 : ∀ g (c : Q) (hc : c • (1 : Matrix ι ι Q) ∈ B), y g ⟨ρ g * c • (1 : Matrix ι ι Q), hL _ _ hc⟩ = 0)
    {t : Q} (hs : ∀ m, t • m ∈ Submodule.span Q (Set.range ρ)) :
    ∃ Z : B →+ A, ∀ g (x : B), y g (t • t • x) = Z x - Z ⟨ρ g⁻¹ * x * ρ g, hR _ _ (hL _ _ x.2)⟩ := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have der : ∀ g h (x : B), y (g * h) ⟨ρ (g * h) * x, hL _ _ x.2⟩ =
      y g ⟨ρ g * (ρ h * x), hL _ _ (hL _ _ x.2)⟩ + y h ⟨ρ h * (x * ρ g), hL _ _ (hR _ _ x.2)⟩ := by
    intro g h x
    rw [hy g h]
    refine congrArg₂ (· + ·) (congrArg _ (Subtype.ext ?_)) (congrArg _ (Subtype.ext ?_))
    · simp [map_mul, mul_assoc]
    · simp only [map_mul, mul_assoc, inv_mul_cancel_mat]
  have h1 : ∀ b ∈ Submodule.span Q (Set.range ρ), ∃ d : B →+ A, ∀ g (c : Q) (hc : c • (1 : Matrix ι ι Q) ∈ B),
      d ⟨ρ g * c • (1 : Matrix ι ι Q), hL _ _ hc⟩ = y g ⟨ρ g * c • (1 : Matrix ι ι Q) * b, hR _ _ (hL _ _ hc)⟩ := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, rfl⟩ := hb
      refine ⟨-((y h).comp (AddMonoidHom.mk' (fun x : B => (⟨ρ h * x, hL _ _ x.2⟩ : B))
        fun a b => Subtype.ext (mul_add _ _ _))), fun g c hc => ?_⟩
      have := der g h ⟨c • 1, hc⟩
      rw [h0 (g * h) c hc] at this
      have e1 : (⟨ρ g * (ρ h * c • (1 : Matrix ι ι Q)), hL _ _ (hL _ _ hc)⟩ : B) =
          ⟨ρ g * c • (1 : Matrix ι ι Q) * ρ h, hR _ _ (hL _ _ hc)⟩ :=
        Subtype.ext (by simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one])
      have e2 : (⟨ρ h * (c • (1 : Matrix ι ι Q) * ρ g), hL _ _ (hR _ _ hc)⟩ : B) =
          ⟨ρ h * (ρ g * c • (1 : Matrix ι ι Q)), hL _ _ (hL _ _ hc)⟩ :=
        Subtype.ext (by simp only [mul_scal, scal_mul])
      rw [e1, e2] at this
      exact neg_eq_of_add_eq_zero_left this.symm
    | zero => exact ⟨0, fun g c hc => by
        rw [AddMonoidHom.zero_apply, ← (y g).map_zero]; exact congrArg _ (Subtype.ext (by simp))⟩
    | add a b _ _ ha hb =>
      obtain ⟨d, hd⟩ := ha; obtain ⟨d', hd'⟩ := hb
      refine ⟨d + d', fun g c hc => ?_⟩
      rw [AddMonoidHom.add_apply, hd g c hc, hd' g c hc, ← (y g).map_add]
      exact congrArg _ (Subtype.ext (by simp [mul_add]))
    | smul c' b _ hb =>
      obtain ⟨d, hd⟩ := hb
      refine ⟨d.comp (AddMonoidHom.mk' (fun x : B => c' • x) fun a b => smul_add _ _ _), fun g c hc => ?_⟩
      have hc' : (c' * c) • (1 : Matrix ι ι Q) ∈ B := by rw [mul_smul]; exact B.smul_mem _ hc
      have := hd g (c' * c) hc'
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply]
      convert this using 2 <;> apply Subtype.ext <;> simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul]
  have cg : ∀ (F : B →+ A) (x x' : B), (x : Matrix ι ι Q) = x' → F x = F x' := fun F x x' h => congrArg F (Subtype.ext h)
  choose d hd using fun i j => h1 _ (hs (single i j (1 : Q)))
  let Φ : Matrix ι ι Q → ι → ι → B →+ B := fun b i j => AddMonoidHom.mk'
    (fun x : B => ⟨b * (x.1 i j • (1 : Matrix ι ι Q)), hL _ _ (hE _ x.2 i j)⟩)
    fun x x' => Subtype.ext (by simp [add_smul, mul_add])
  let ω : Matrix ι ι Q →+ B →+ A := AddMonoidHom.mk' (fun b => ∑ i, ∑ j, (d i j).comp (Φ b i j)) fun b b' => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← AddMonoidHom.comp_add]; congr 1; ext x; simp [Φ, add_mul]
  have ωa : ∀ b (x : B), ω b x = ∑ i, ∑ j, d i j ⟨b * (x.1 i j • (1 : Matrix ι ι Q)), hL _ _ (hE _ x.2 i j)⟩ :=
    fun b x => by simp [ω, Φ]
  have bal : ∀ (c : Q) b (x : B), ω (c • b) x = ω b (c • x) := fun c b x => by
    rw [ωa, ωa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => cg _ _ _ ?_
    simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul, mul_smul]
    exact smul_comm _ _ _
  have hω : ∀ g (x : B), ω (ρ g) x = y g ⟨ρ g * (t • x.1), hL _ _ (B.smul_mem t x.2)⟩ := fun g x => by
    rw [ωa]
    simp only [fun i j => hd i j g (x.1 i j) (hE _ x.2 i j)]
    have e : (⟨ρ g * (t • x.1), hL _ _ (B.smul_mem t x.2)⟩ : B) = ∑ i, ∑ j,
        (⟨ρ g * (x.1 i j • (1 : Matrix ι ι Q)) * (t • single i j 1), hR _ _ (hL _ _ (hE _ x.2 i j))⟩ : B) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      conv_lhs => rw [matrix_eq_sum_single x.1]
      simp only [Finset.smul_sum, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_sum]
    simp only [map_sum]
  have h2 : ∀ g, ∀ b ∈ Submodule.span Q (Set.range ρ), ∀ x : B,
      ω (ρ g * b) x = ω (ρ g) ⟨b * x, hL _ _ x.2⟩ + ω b ⟨x * ρ g, hR _ _ x.2⟩ := by
    intro g b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, rfl⟩ := hb
      intro x
      rw [← map_mul, hω, hω, hω]
      have := der g h ⟨t • x.1, B.smul_mem t x.2⟩
      refine this.trans (congrArg₂ (· + ·) (cg _ _ _ ?_) (cg _ _ _ ?_))
      · simp [Matrix.mul_smul]
      · simp [Matrix.mul_smul, Matrix.smul_mul]
    | zero =>
      intro x
      rw [mul_zero, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, add_zero]
      rw [show (⟨0 * (x : Matrix ι ι Q), hL _ _ x.2⟩ : B) = 0 from Subtype.ext (zero_mul _), map_zero]
    | add a b _ _ ha hb =>
      intro x
      rw [mul_add, map_add, AddMonoidHom.add_apply, ha, hb, map_add, AddMonoidHom.add_apply]
      rw [show (⟨(a + b) * (x : Matrix ι ι Q), hL _ _ x.2⟩ : B) = ⟨a * x, hL _ _ x.2⟩ + ⟨b * x, hL _ _ x.2⟩ from
        Subtype.ext (add_mul _ _ _), map_add]
      abel
    | smul c b _ hb =>
      intro x
      rw [Matrix.mul_smul, bal, hb, bal]
      refine congrArg₂ (· + ·) (cg _ _ _ ?_) (cg _ _ _ ?_)
      · simp [Matrix.mul_smul, Matrix.smul_mul]
      · simp [Matrix.smul_mul]
  have cas : ∀ (a : Matrix ι ι Q) (x : B), ∑ i, ω (a * single i o 1) ⟨single o i 1 * x.1, hL _ _ x.2⟩ =
      ∑ i, ω (single i o 1) ⟨single o i 1 * a * x.1, hL _ _ x.2⟩ := fun a x => by
    have e1 : ∀ i, a * single i o (1 : Q) = ∑ j, a j i • single j o (1 : Q) := fun i => by
      ext k l; by_cases h : o = l <;> simp [mul_apply, Matrix.sum_apply, single_apply, h]
    have e2 : ∀ i, (⟨single o i 1 * a * x.1, hL _ _ x.2⟩ : B) = ∑ j, a i j • (⟨single o j 1 * x.1, hL _ _ x.2⟩ : B) :=
      fun i => by
        apply Subtype.ext
        have : single o i (1 : Q) * a = ∑ j, a i j • single o j (1 : Q) := by
          ext k l; by_cases h : o = k <;> simp [mul_apply, Matrix.sum_apply, single_apply, h]
        simp only [this, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_mul, Matrix.smul_mul]
    simp only [e1, e2, map_sum, AddMonoidHom.finsetSum_apply, bal]
    exact Finset.sum_comm
  let Ψ : ι → B →+ B := fun i => AddMonoidHom.mk'
    (fun x : B => (⟨single o i 1 * (t • x.1), hL _ _ (B.smul_mem t x.2)⟩ : B))
    fun x x' => Subtype.ext (by simp [smul_add, mul_add])
  refine ⟨∑ i, (ω (single i o 1)).comp (Ψ i), fun g x => ?_⟩
  have hΨ : ∀ i (z : B), Ψ i z = ⟨single o i 1 * (t • z.1), hL _ _ (B.smul_mem t z.2)⟩ := fun _ _ => rfl
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, hΨ]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i (_ : i ∈ Finset.univ) =>
    h2 g _ (hs (single i o 1)) ⟨single o i 1 * (ρ g⁻¹ * x.1), hL _ _ (hL _ _ x.2)⟩
  rw [Finset.sum_add_distrib] at e
  have S1 : ∑ i, ω (ρ g * (t • single i o 1)) ⟨single o i 1 * (ρ g⁻¹ * x.1), hL _ _ (hL _ _ x.2)⟩ =
      ∑ i, ω (single i o 1) ⟨single o i 1 * (t • x.1), hL _ _ (B.smul_mem t x.2)⟩ := by
    calc _ = ∑ i, ω (ρ g * single i o 1) ⟨single o i 1 * (t • (ρ g⁻¹ * x.1)), hL _ _ (B.smul_mem t (hL _ _ x.2))⟩ :=
          Finset.sum_congr rfl fun i _ => by
            rw [Matrix.mul_smul, bal]; exact cg _ _ _ (by simp [Matrix.mul_smul])
      _ = ∑ i, ω (single i o 1) ⟨single o i 1 * ρ g * (t • (ρ g⁻¹ * x.1)), hL _ _ (B.smul_mem t (hL _ _ x.2))⟩ :=
          cas _ ⟨t • (ρ g⁻¹ * x.1), B.smul_mem t (hL _ _ x.2)⟩
      _ = _ := Finset.sum_congr rfl fun i _ => cg _ _ _ (by simp [Matrix.mul_smul, mul_assoc, mul_inv_cancel_mat])
  have S2 : ∑ i, ω (ρ g) ⟨(t • single i o 1) * (single o i 1 * (ρ g⁻¹ * x.1)), hL _ _ (hL _ _ (hL _ _ x.2))⟩ =
      y g (t • t • x) := by
    rw [← map_sum, hω]
    refine cg _ _ _ ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.smul_mul, ← Finset.smul_sum, ← mul_assoc, ← Finset.sum_mul,
      Matrix.mul_smul]
    simp [sum_single_one, ← map_mul]
  have S3 : ∑ i, ω (t • single i o 1) ⟨single o i 1 * (ρ g⁻¹ * x.1) * ρ g, hR _ _ (hL _ _ (hL _ _ x.2))⟩ =
      ∑ i, ω (single i o 1) ⟨single o i 1 * (t • (ρ g⁻¹ * x.1 * ρ g)), hL _ _ (B.smul_mem t (hR _ _ (hL _ _ x.2)))⟩ :=
    Finset.sum_congr rfl fun i _ => by rw [bal]; exact cg _ _ _ (by simp [Matrix.mul_smul, mul_assoc])
  rw [S1, S2, S3] at e
  rw [e]; abel

theorem kill_of_inv {Y : B →+ A} (hY : ∀ g (x : B), Y ⟨ρ g⁻¹ * x * ρ g, hR _ _ (hL _ _ x.2)⟩ = Y x)
    {t : Q} (hs : ∀ m, t • m ∈ Submodule.span Q (Set.range ρ)) (x : B) (hx : (x : Matrix ι ι Q).trace = 0) :
    Y (t • x) = 0 := by
  have comm : ∀ b ∈ Submodule.span Q (Set.range ρ), ∀ w : B,
      Y ⟨w.1 * b - b * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩ = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨γ, rfl⟩ := hb
      intro w
      have h := hY γ ⟨ρ γ * w.1, hL _ _ w.2⟩
      have e : (⟨w.1 * ρ γ - ρ γ * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩ : B) =
          ⟨ρ γ⁻¹ * (ρ γ * w.1) * ρ γ, hR _ _ (hL _ _ (hL _ _ w.2))⟩ - ⟨ρ γ * w.1, hL _ _ w.2⟩ :=
        Subtype.ext (by simp [inv_mul_cancel_mat])
      rw [e, map_sub, h, sub_self]
    | zero =>
      intro w
      rw [show (⟨w.1 * 0 - 0 * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩ : B) = 0 from Subtype.ext (by simp), map_zero]
    | add a b _ _ ha hb =>
      intro w
      rw [show (⟨w.1 * (a + b) - (a + b) * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩ : B) =
        ⟨w.1 * a - a * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩ + ⟨w.1 * b - b * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩
        from Subtype.ext (by simp only [Submodule.coe_add, mul_add, add_mul]; abel), map_add, ha, hb, add_zero]
    | smul c b _ hb =>
      intro w
      have := hb (c • w)
      rwa [show (⟨(c • w).1 * b - b * (c • w).1, sub_mem (hR _ _ (c • w).2) (hL _ _ (c • w).2)⟩ : B) =
        ⟨w.1 * (c • b) - (c • b) * w.1, sub_mem (hR _ _ w.2) (hL _ _ w.2)⟩
        from Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])] at this
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨o⟩⟩
  · rw [show t • x = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero]
  let w : ι → ι → B := fun i j => ⟨x.1 i j • (1 : Matrix ι ι Q) * single i o 1, hR _ _ (hE _ x.2 i j)⟩
  have key : ∀ i j, (w i j).1 * (t • single o j 1) - (t • single o j 1) * (w i j).1 =
      (t * x.1 i j) • single i j 1 - (if j = i then (t * x.1 i j) • single o o (1 : Q) else 0) := fun i j => by
    simp only [w, Matrix.smul_mul, Matrix.mul_smul, one_mul, single_mul_single_same, mul_one, smul_smul]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, single_mul_single_same, mul_one, mul_comm (x.1 j j) t]
    · have e0 : single o j (1 : Q) * single i o 1 = 0 := by
        ext k l
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [Matrix.single_apply]
        split_ifs with h1 h2 <;> simp_all
      rw [if_neg h, e0, smul_zero]
  have sum : t • x = ∑ i, ∑ j, (⟨(w i j).1 * (t • single o j 1) - (t • single o j 1) * (w i j).1,
      sub_mem (hR _ _ (w i j).2) (hL _ _ (w i j).2)⟩ : B) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, key, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have tr : ∑ i, (t * x.1 i i) • single o o (1 : Q) = 0 := by
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      have : ∑ i, x.1 i i = 0 := hx
      rw [this, mul_zero, zero_smul]
    rw [tr, sub_zero, Submodule.coe_smul]
    conv_lhs => rw [matrix_eq_sum_single x.1]
    simp only [Finset.smul_sum, smul_single, smul_smul, smul_eq_mul, mul_one]
  rw [sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ => comm _ (hs _) (w i j)

end ArtinAllFieldsProofs.NewtonLifting

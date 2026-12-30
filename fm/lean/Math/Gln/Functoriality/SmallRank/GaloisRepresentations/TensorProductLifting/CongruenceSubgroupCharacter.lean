import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.CongruenceSubgroupCharacter
section

namespace TensorProductLifting.W
lemma mean {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (hs : ∀ y, ∃ S : Subgroup H, S.FiniteIndex ∧ ∀ h ∈ S, ρ h y = y) {x : V}
    (hx : x ∈ Submodule.span ℂ {v | ∃ h y, v = ρ h y - y}) :
    ∃ S : Subgroup H, S.FiniteIndex ∧ ∀ S' ≤ S, ∀ [S'.Normal] [Fintype (H ⧸ S')],
      ∑ q : H ⧸ S', ρ q.out x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, y, rfl⟩ := hx
    obtain ⟨S, a, b⟩ := hs y
    refine ⟨S, a, fun S' le _ _ => ?_⟩
    simp only [map_sub, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← Equiv.sum_comp (Equiv.mulRight (h : H ⧸ S')) fun q => ρ q.out y]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : (q.out * h)⁻¹ * (q * (h : H ⧸ S')).out ∈ S' := QuotientGroup.eq.1 (by simp)
    have e := b _ (le this)
    rw [Equiv.coe_mulRight, ← mul_inv_cancel_left (q.out * h) (q * (h : H ⧸ S')).out, map_mul,
      Module.End.mul_apply, e, map_mul, Module.End.mul_apply]
  | zero => exact ⟨⊤, inferInstance, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨S, a1, a2⟩ := a; obtain ⟨T, b1, b2⟩ := b
    exact ⟨S ⊓ T, inferInstance, fun S' le _ _ => by
      simp [Finset.sum_add_distrib, a2 S' (le.trans inf_le_left), b2 S' (le.trans inf_le_right)]⟩
  | smul c x _ a =>
    obtain ⟨S, a1, a2⟩ := a
    exact ⟨S, a1, fun S' le _ _ => by simp [← Finset.smul_sum, a2 S' le]⟩

lemma fixed_zero {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (hs : ∀ y, ∃ S : Subgroup H, S.FiniteIndex ∧ ∀ h ∈ S, ρ h y = y) {x : V}
    (hx : x ∈ Submodule.span ℂ {v | ∃ h y, v = ρ h y - y}) (hf : ∀ h, ρ h x = x) : x = 0 := by
  obtain ⟨S, a, b⟩ := mean ρ hs hx
  have := Fintype.ofFinite (H ⧸ S.normalCore)
  have e := b _ S.normalCore_le
  simp only [hf, Finset.sum_const, Finset.card_univ] at e
  rw [← Nat.cast_smul_eq_nsmul ℂ] at e
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] {m : ℕ}

lemma norm_mul_le' {A B : Matrix (Fin m) (Fin m) k} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j) : ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun l _ => by
    rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) ha

lemma fin_index [ProperSpace k] (H : Subgroup (GL (Fin m) k)) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hb : ∀ h ∈ H, ∀ i j, ‖h.val i j‖ ≤ s) (S : Subgroup H) (hS : ∀ h : H, Near δ h.1 → h ∈ S) :
    S.FiniteIndex := by
  obtain ⟨T, fT, hT⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : k) s).totallyBounded
    (δ / s) (div_pos hδ hs)
  have : ∀ (h : H) i j, ∃ c : T, ‖h.1.val i j - c‖ ≤ δ / s := fun h i j => by
    have := hT (mem_closedBall_zero_iff.2 (hb h h.2 i j))
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at this
    obtain ⟨c, a, b⟩ := this
    exact ⟨⟨c, a⟩, b.le⟩
  choose f hf using this
  have := fT.to_subtype
  have : Finite (H ⧸ S) := Finite.of_injective (fun q => f q.out) fun q q' e => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 (hS _ fun i j => ?_)
    have e1 : ((q.out⁻¹ * q'.out : H) : GL (Fin m) k).val - 1 =
        (q.out⁻¹ : H).1.val * (q'.out.1.val - q.out.1.val) := by simp [mul_sub]
    rw [e1]
    refine (norm_mul_le' hs.le (div_pos hδ hs).le (hb _ (q.out⁻¹).2) (fun i j => ?_) i j).trans
      (by rw [mul_div_cancel₀ _ hs.ne'])
    have a := hf q.out i j
    have b := hf q'.out i j
    rw [show f q.out = f q'.out from e, norm_sub_rev] at a
    have := IsUltrametricDist.norm_add_le_max (q'.out.1.val i j - f q'.out i j)
      (f q'.out i j - q.out.1.val i j)
    simp only [sub_add_sub_cancel] at this
    exact this.trans (max_le b a)
  exact Subgroup.finiteIndex_of_finite_quotient

variable {p : k} {ψ : AddChar k ℂ} {β : Fin m → k}
lemma norm_add_le_of_le₆ {x y : k} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
lemma Near.mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {g h : GL (Fin m) k} (a : Near r g) (b : Near r h) :
    Near r (g * h) := fun i j => by
  have : (g * h).val - 1 = (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) := by
    simp only [Units.val_mul]; noncomm_ring
  rw [this]
  exact norm_add_le_of_le₆ (norm_add_le_of_le₆ (a i j) (b i j)) ((norm_mul_le' h0 h0 a b i j).trans (by nlinarith))
lemma Near.inv {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {g : GL (Fin m) k} (a : Near r g) : Near r g⁻¹ := by
  intro i₀ j₀
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin m × Fin m => ‖(g⁻¹.val - 1) x.1 x.2‖) ⟨(i₀, j₀), by simp⟩
  refine (hm (i₀, j₀) (by simp)).trans ?_
  have e : g⁻¹.val - 1 = -(g.val - 1) + -((g⁻¹.val - 1) * (g.val - 1)) := by
    have : g⁻¹.val * g.val = 1 := g.inv_mul
    rw [sub_mul, mul_sub, this]; noncomm_ring
  have b := norm_mul_le' (norm_nonneg _) h0 (fun x y => hm (x, y) (by simp)) a i j
  have c := IsUltrametricDist.norm_add_le_max ((-(g.val - 1)) i j) ((-((g⁻¹.val - 1) * (g.val - 1))) i j)
  rw [← Matrix.add_apply, ← e, Matrix.neg_apply, Matrix.neg_apply, norm_neg, norm_neg] at c
  dsimp only at b ⊢
  rcases le_max_iff.1 c with c | c
  · exact c.trans (a i j)
  · nlinarith [norm_nonneg ((g⁻¹.val - 1) i j)]
lemma Setup.small (S : Setup p ψ β) (y : Fin m → k) (h : ∀ i, ‖y i‖ ≤ ‖p‖ * ‖p‖) :
    ψ (∑ i, β i * y i) = 1 :=
  S.triv _ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
    have := S.bd i
    rw [norm_mul, norm_pow, sq] at this
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)).trans this)
lemma Setup.chi_aux (S : Setup p ψ β) {g h : GL (Fin m) k}
    (e : ∀ i, ‖(g * h).val i i - 1 - (g.val i i - 1) - (h.val i i - 1)‖ ≤ ‖p‖ * ‖p‖) :
    chi ψ β (g * h) = chi ψ β g * chi ψ β h := by
  rw [chi, chi, chi, ← AddChar.map_add_eq_mul, ← mul_one (ψ (_ + _)), ← S.small _ e,
    ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring
lemma Setup.chi_mul (S : Setup p ψ β) {g h : GL (Fin m) k} (a : Near ‖p‖ g) (b : Near ‖p‖ h) :
    chi ψ β (g * h) = chi ψ β g * chi ψ β h := S.chi_aux fun i => by
  have := norm_mul_le' (norm_nonneg _) (norm_nonneg _) a b i i
  convert this using 2
  simp only [mul_sub, sub_mul, Matrix.sub_apply, mul_one, one_mul, Matrix.one_apply_eq, Units.val_mul]
  ring
lemma up_diag {r r' : ℝ} {g h : GL (Fin m) k} (a : Up r g) (b : Up r' h) (i : Fin m) :
    (g * h).val i i = g.val i i * h.val i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i (fun j _ c => ?_) (by simp)]
  rcases lt_or_gt_of_ne c with c | c
  · simp [a.1 i j c]
  · simp [b.1 j i c]
lemma Setup.chi_up (S : Setup p ψ β) {g h : GL (Fin m) k} (a : Up ‖p‖ g) (b : Up ‖p‖ h) :
    chi ψ β (g * h) = chi ψ β g * chi ψ β h := S.chi_aux fun i => by
  rw [up_diag a b, show ∀ x y : k, x * y - 1 - (x - 1) - (y - 1) = (x - 1) * (y - 1) from
    fun x y => by ring, norm_mul]
  exact mul_le_mul (a.2 i) (b.2 i) (norm_nonneg _) (norm_nonneg _)
lemma Up.mul {r : ℝ} (h1 : r ≤ 1) {g h : GL (Fin m) k} (a : Up r g) (b : Up r h) : Up r (g * h) := by
  refine ⟨fun i j c => ?_, fun i => ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases d : l < i
    · simp [a.1 i l d]
    · simp [b.1 l j (c.trans_le (not_lt.1 d))]
  · rw [up_diag a b, show ∀ x y : k, x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) from
      fun x y => by ring]
    refine norm_add_le_of_le₆ (norm_add_le_of_le₆ (a.2 i) (b.2 i)) ?_
    rw [norm_mul]
    nlinarith [a.2 i, b.2 i, norm_nonneg (g.val i i - 1), norm_nonneg (h.val i i - 1)]
lemma chi_ne (g : GL (Fin m) k) : chi ψ β g ≠ 0 := fun e => by
  have := AddChar.map_add_eq_mul ψ (∑ i, β i * (g.val i i - 1)) (-∑ i, β i * (g.val i i - 1))
  rw [chi] at e; simp [e] at this
lemma chi_one : chi ψ β (1 : GL (Fin m) k) = 1 := by simp [chi]
noncomputable def twist {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin m) k) V) (H : Subgroup (GL (Fin m) k))
    (h : ∀ a ∈ H, ∀ b ∈ H, chi ψ β (a * b) = chi ψ β a * chi ψ β b) : Representation ℂ H V where
  toFun g := (chi ψ β g.1)⁻¹ • π g.1
  map_one' := by simp [chi_one]
  map_mul' a b := by simp [h _ a.2 _ b.2, smul_smul, mul_comm]
lemma Setup.twist_fin [ProperSpace k] (S : Setup p ψ β) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin m) k) V} (hπ : Smooth π) (H : Subgroup (GL (Fin m) k)) (h)
    {s : ℝ} (hs : 0 < s) (hb : ∀ h ∈ H, ∀ i j, ‖h.val i j‖ ≤ s) (y : V) :
    ∃ T : Subgroup H, T.FiniteIndex ∧ ∀ g ∈ T, twist (ψ := ψ) (β := β) π H h g y = y := by
  obtain ⟨δ, a, b⟩ := hπ y
  have p0 := norm_pos_iff.2 S.p0
  let T : Subgroup H :=
    { carrier := {g | twist (ψ := ψ) (β := β) π H h g y = y}
      mul_mem' := fun {u v} a b => by
        simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *; rw [b, a]
      one_mem' := by simp
      inv_mem' := fun {u} a => by
        simp only [Set.mem_setOf_eq] at *
        conv_lhs => rw [← a]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  refine ⟨T, fin_index H hs (lt_min a (mul_pos p0 p0)) hb T fun g hg => ?_, fun g hg => hg⟩
  have c : chi ψ β g.1 = 1 := S.small _ fun i => by
    simpa using (hg i i).trans (min_le_right _ _)
  show (chi ψ β g.1)⁻¹ • π g.1 y = y
  rw [c, b _ fun i j => (hg i j).trans (min_le_left _ _)]; simp
end TensorProductLifting.W
end
section

namespace TensorProductLifting.W
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] {m : ℕ}
  {p : k} {ψ : AddChar k ℂ} {β : Fin m → k}

lemma norm_one_of {x : k} {r : ℝ} (h1 : r < 1) (h : ‖x - 1‖ ≤ r) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
    (by rw [norm_one]; exact (h.trans_lt h1).ne)
  rw [sub_add_cancel, norm_one, max_eq_right (h.trans h1.le)] at this; exact this

lemma Setup.inter (S : Setup p ψ β) {b : GL (Fin m) k} (hd : ∀ i, ‖b.val i i - 1‖ ≤ ‖p‖)
    (hb : ¬ Near ‖p‖ b) : ∃ g, Near ‖p‖ g ∧ Near ‖p‖ (b⁻¹ * g * b) ∧
      chi ψ β g ≠ chi ψ β (b⁻¹ * g * b) := by
  obtain ⟨z, z1, z2⟩ := S.cond
  have p0 := norm_pos_iff.2 S.p0
  simp only [Near, not_forall, not_le] at hb
  obtain ⟨i₀, j₀, h₀⟩ := hb
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin m × Fin m => ‖(b.val - 1) x.1 x.2‖) ⟨(i₀, j₀), by simp⟩
  have h1 : ‖p‖ < ‖(b.val - 1) i j‖ := h₀.trans_le (hm (i₀, j₀) (by simp))
  have ij : i ≠ j := fun e => by subst e; simp at h1; exact absurd (hd i) (not_le.2 h1)
  have e0 : (b.val - 1) i j = b.val i j := by simp [ij]
  dsimp only at hm
  rw [e0] at h1 hm
  have s0 : b.val i j ≠ 0 := norm_pos_iff.1 (p0.trans h1)
  have β0 : β i - β j ≠ 0 := fun e => by have := S.sep i j ij; simp [e] at this
  set c := z / ((β i - β j) * b.val i j) with hc
  have nβ : ‖β i - β j‖ * (‖p‖ * ‖p‖) = 1 := by simpa [sq] using S.sep i j ij
  have nc : ‖c‖ * ‖b.val i j‖ = ‖z‖ * (‖p‖ * ‖p‖) := by
    have : ‖c‖ * ‖b.val i j‖ * ‖β i - β j‖ = ‖z‖ := by
      rw [← norm_mul, ← norm_mul, hc]; congr 1; field_simp
    rw [← this, mul_assoc _ ‖β i - β j‖, nβ, mul_one]
  have c1 : ‖c‖ * ‖b.val i j‖ ≤ ‖p‖ := by
    have := z2 p⁻¹ (by rw [norm_inv]; exact one_lt_inv₀ p0 |>.2 S.p1)
    rw [norm_inv, ← one_div, le_div_iff₀ p0] at this
    rw [nc]; nlinarith
  have c2 : ‖c‖ ≤ ‖p‖ := by
    have := z2 (b.val i j / p) (by rw [norm_div]; exact (one_lt_div p0).2 h1)
    rw [norm_div, le_div_iff₀ p0] at this
    refine le_of_mul_le_mul_right ?_ (p0.trans h1)
    rw [nc]; nlinarith
  have c3 : ∀ x y, ‖c * b.val x y‖ ≤ ‖p‖ := fun x y => by
    rw [norm_mul]
    by_cases e : x = y
    · subst e; rw [norm_one_of S.p1 (hd x), mul_one]; exact c2
    · have := hm (x, y) (by simp)
      simp only [Matrix.sub_apply, Matrix.one_apply_ne e, sub_zero] at this
      exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans c1
  let E : Matrix (Fin m) (Fin m) k := Matrix.single j i c
  let X := b.val * E
  have X1 : ∀ x y, X x y = if y = i then c * b.val x j else 0 := fun x y => by
    by_cases e : y = i
    · subst e; simp [X, E, mul_comm]
    · simp [X, E, e, Matrix.mul_single_apply_of_ne (hbj := e)]
  have Y1 : ∀ x y, (E * b.val) x y = if x = j then c * b.val i y else 0 := fun x y => by
    by_cases e : x = j
    · subst e; simp [E]
    · simp [E, e, Matrix.single_mul_apply_of_ne (h := e)]
  have XX : X * X = (c * b.val i j) • X := by
    ext x y; simp only [Matrix.mul_apply, X1, Matrix.smul_apply]
    by_cases e : y = i <;> simp [e, mul_comm]
  have t0 : 1 + c * b.val i j ≠ 0 := fun e => by
    have := c3 i j
    rw [eq_neg_of_add_eq_zero_right e, norm_neg, norm_one] at this
    exact absurd S.p1 (not_lt.2 this)
  have inv : X * ((1 + c * b.val i j)⁻¹ • X) = X - (1 + c * b.val i j)⁻¹ • X := by
    rw [Matrix.mul_smul, XX, smul_smul, eq_sub_iff_add_eq, ← add_smul]
    rw [show (1 + c * b.val i j)⁻¹ * (c * b.val i j) + (1 + c * b.val i j)⁻¹ = 1 by field_simp; ring,
      one_smul]
  let g : GL (Fin m) k := ⟨1 + X, 1 - (1 + c * b.val i j)⁻¹ • X,
    by rw [add_mul, one_mul, mul_sub, mul_one, inv]; abel,
    by rw [mul_add, mul_one, sub_mul, one_mul, Matrix.smul_mul, ← Matrix.mul_smul X _ X, inv]; abel⟩
  have g1 : g.val - 1 = X := by simp [g]
  have g2 : (b⁻¹ * g * b).val - 1 = E * b.val := by
    simp only [Units.val_mul, g, X, mul_add, add_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul]
    abel
  refine ⟨g, fun x y => ?_, fun x y => ?_, fun e => z1 ?_⟩
  · rw [g1, X1]; split_ifs; exacts [c3 _ _, by simp]
  · rw [g2, Y1]; split_ifs; exacts [c3 _ _, by simp]
  · have a1 : ∀ (h : GL (Fin m) k) x, h.val x x - 1 = (h.val - 1) x x := fun h x => by simp
    have n := chi_ne (ψ := ψ) (β := β) (b⁻¹ * g * b)
    simp only [chi, a1, g1, g2, X1, Y1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e n
    have : z = β i * (c * b.val i j) - β j * (c * b.val i j) := by rw [hc]; field_simp
    rw [this, AddChar.map_sub_eq_div, e, div_self n]

lemma Up.inv {r : ℝ} (h1 : r < 1) {b : GL (Fin m) k} (a : Up r b) : Up r b⁻¹ := by
  have t : (b.val)⁻¹.BlockTriangular id := by
    have := b.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular fun i j h => a.1 i j h
  have t' : ∀ i j, j < i → b⁻¹.val i j = 0 := fun i j h => by
    rw [Matrix.coe_units_inv]; exact t h
  refine ⟨t', fun i => ?_⟩
  have e : b.val i i * b⁻¹.val i i = 1 := by
    have := congrFun (congrFun b.mul_inv i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ c => ?_) (by simp)] at this
    · simpa using this
    rcases lt_or_gt_of_ne c with c | c
    · simp [a.1 i j c]
    · rw [t' j i c, mul_zero]
  have : ‖b.val i i‖ * ‖b⁻¹.val i i - 1‖ = ‖b.val i i - 1‖ := by
    rw [← norm_mul, mul_sub, e, mul_one, norm_sub_rev]
  rw [norm_one_of h1 (a.2 i), one_mul] at this
  exact this ▸ a.2 i

def Bd (s : ℝ) (b : GL (Fin m) k) : Prop := ∀ i j, ‖b.val i j‖ ≤ s ^ (j.val - i.val)
lemma Bd.mul {r s : ℝ} (hs : 1 ≤ s) {a b : GL (Fin m) k} (ua : Up r a) (ub : Up r b) (x : Bd s a)
    (y : Bd s b) : Bd s (a * b) := fun i j => by
  rw [Units.val_mul, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  by_cases c : l < i
  · simp [ua.1 i l c]; positivity
  by_cases d : j < l
  · simp [ub.1 l j d]; positivity
  rw [norm_mul, show j.val - i.val = (l.val - i.val) + (j.val - l.val) by
    simp only [Fin.lt_def] at c d; omega, pow_add]
  exact mul_le_mul (x _ _) (y _ _) (norm_nonneg _) (by positivity)
def Hs (m : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (s : ℝ) : Subgroup (GL (Fin m) k) where
  carrier := {b | Up r b ∧ Bd (max 1 s) b ∧ Bd (max 1 s) b⁻¹}
  mul_mem' a b := ⟨a.1.mul h1.le b.1, a.2.1.mul (le_max_left _ _) a.1 b.1 b.2.1, by
    rw [mul_inv_rev]; exact b.2.2.mul (le_max_left _ _) (b.1.inv h1) (a.1.inv h1) a.2.2⟩
  one_mem' := by
    have : Bd (max 1 s) (1 : GL (Fin m) k) := fun i j => by
      by_cases e : i = j
      · simp [e]
      · simp [e]
    exact ⟨⟨fun i j h => by simp [h.ne'], fun i => by simpa using h0⟩, this, by simpa using this⟩
  inv_mem' a := ⟨a.1.inv h1, a.2.2, by simpa using a.2.1⟩
lemma bd_ex {r : ℝ} (h1 : r < 1) {b : GL (Fin m) k} (a : Up r b) :
    ∀ᶠ s in Filter.atTop, Bd (max 1 s) b := by
  simp only [Bd, Filter.eventually_all]
  intro i j
  filter_upwards [Filter.eventually_ge_atTop ‖b.val i j‖] with s hs
  rcases lt_trichotomy i j with c | rfl | c
  · exact (hs.trans (le_max_right 1 s)).trans (le_self_pow₀ (le_max_left _ _)
      (by simp only [Fin.lt_def] at c; omega))
  · simp [norm_one_of h1 (a.2 i)]
  · rw [a.1 i j c, norm_zero]; positivity
def PrincipalCongruenceSubgroup₇ (m : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Subgroup (GL (Fin m) k) where
  carrier := {g | Near r g}
  mul_mem' a b := a.mul h0 h1.le b
  one_mem' i j := by simpa using h0
  inv_mem' a := a.inv h0 h1

variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin m) k) V}
theorem Setup.inj [ProperSpace k] (S : Setup p ψ β) (hπ : Smooth π) (x : V)
    (hx : ∀ g, Near ‖p‖ g → π g x = chi ψ β g • x) (hk : x ∈ ker π p ψ β) : x = 0 := by
  classical
  have h0 := norm_nonneg p
  have cH : ∀ s, ∀ a ∈ Hs (k := k) m h0 S.p1 s, ∀ b ∈ Hs m h0 S.p1 s, _ :=
    fun s a x b y => S.chi_up x.1 y.1
  have cK : ∀ a ∈ PrincipalCongruenceSubgroup₇ (k := k) m h0 S.p1, ∀ b ∈ PrincipalCongruenceSubgroup₇ m h0 S.p1, _ := fun a x b y => S.chi_mul x y
  have ev : ∀ᶠ s in Filter.atTop, x ∈ Submodule.span ℂ
      {v | ∃ h y, v = twist π (Hs m h0 S.p1 s) (cH s) h y - y} := by
    clear hx
    induction hk using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, y, u, rfl⟩ := hx
      filter_upwards [bd_ex S.p1 u, bd_ex S.p1 (u.inv S.p1)] with s a c
      refine Submodule.subset_span ⟨⟨b, u, a, c⟩, chi ψ β b • y, ?_⟩
      show _ = (chi ψ β b)⁻¹ • π b (chi ψ β b • y) - _
      rw [map_smul, smul_smul, inv_mul_cancel₀ (chi_ne b), one_smul]
    | zero => simp
    | add x y _ _ a b => filter_upwards [a, b] with s a b using add_mem a b
    | smul c x _ a => filter_upwards [a] with s a using Submodule.smul_mem _ c a
  obtain ⟨s, hs⟩ := ev.exists
  obtain ⟨T, t1, t2⟩ := mean _ (S.twist_fin hπ _ (cH s) (s := max 1 s ^ m) (by positivity)
    fun h a i j => (a.2.1 i j).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))) hs
  have : ((PrincipalCongruenceSubgroup₇ m h0 S.p1).subgroupOf (Hs (k := k) m h0 S.p1 s)).FiniteIndex :=
    fin_index _ (s := max 1 s ^ m) (by positivity) (norm_pos_iff.2 S.p0) (fun h a i j =>
      (a.2.1 i j).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))) _ fun h a => a
  obtain ⟨T, tn, tf, t3, t4⟩ : ∃ T' : Subgroup (Hs (k := k) m h0 S.p1 s), T'.Normal ∧ T'.FiniteIndex ∧
      T' ≤ T ∧ T' ≤ (PrincipalCongruenceSubgroup₇ m h0 S.p1).subgroupOf _ :=
    ⟨(T ⊓ (PrincipalCongruenceSubgroup₇ m h0 S.p1).subgroupOf _).normalCore, inferInstance, inferInstance,
      (Subgroup.normalCore_le _).trans inf_le_left, (Subgroup.normalCore_le _).trans inf_le_right⟩
  have := Fintype.ofFinite (Hs (k := k) m h0 S.p1 s ⧸ T)
  have e := t2 _ t3
  let U := Submodule.span ℂ {v | ∃ h y, v = twist π (PrincipalCongruenceSubgroup₇ m h0 S.p1) cK h y - y}
  have fx : ∀ g, Near ‖p‖ g → (chi ψ β g)⁻¹ • π g x = x := fun g a => by
    rw [hx g a, smul_smul, inv_mul_cancel₀ (chi_ne g), one_smul]
  have out : ∀ b : GL (Fin m) k, Up ‖p‖ b → ¬ Near ‖p‖ b → π b x ∈ U := fun b u n => by
    obtain ⟨g, g1, g2, g3⟩ := S.inter u.2 n
    have a : twist π (PrincipalCongruenceSubgroup₇ m h0 S.p1) cK ⟨g, g1⟩ (π b x) - π b x ∈ U := Submodule.subset_span ⟨_, _, rfl⟩
    have c : π g (π b x) = chi ψ β (b⁻¹ * g * b) • π b x := by
      rw [← map_smul, ← hx _ g2, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2; group
    change (chi ψ β g)⁻¹ • π g (π b x) - π b x ∈ U at a
    rw [c, smul_smul, ← sub_eq_zero.1 (sub_self (π b x))] at a
    nth_rewrite 2 [← one_smul ℂ (π b x)] at a
    rw [← sub_smul] at a
    refine (U.smul_mem_iff fun d => g3 ?_).1 a
    rw [sub_eq_zero, inv_mul_eq_one₀ (chi_ne g)] at d; exact d
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q => Near ‖p‖ (q.out : Hs m h0 S.p1 s).1,
    Finset.sum_congr rfl fun q hq => (show twist π _ (cH s) q.out x = x from
      fx _ (Finset.mem_filter.1 hq).2), Finset.sum_const, add_eq_zero_iff_eq_neg] at e
  have xU : (Finset.univ.filter fun q : Hs (k := k) m h0 S.p1 s ⧸ T =>
      Near ‖p‖ q.out.1).card • x ∈ U := e ▸ neg_mem (sum_mem fun q hq =>
    U.smul_mem _ (out _ q.out.2.1 (Finset.mem_filter.1 hq).2))
  by_cases z : (Finset.univ.filter fun q : Hs (k := k) m h0 S.p1 s ⧸ T =>
      Near ‖p‖ q.out.1).card = 0
  · exact absurd (t4 ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' 1)))
      (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ 1))
  rw [← Nat.cast_smul_eq_nsmul ℂ, U.smul_mem_iff (Nat.cast_ne_zero.2 z)] at xU
  exact fixed_zero _ (S.twist_fin hπ _ cK one_pos fun h a i j => by
    have := norm_add_le_of_le₆ ((a i j).trans S.p1.le) (show ‖(1 : Matrix _ _ k) i j‖ ≤ 1 by
      rw [Matrix.one_apply]; split_ifs <;> simp)
    simpa using this) xU fun h => fx _ h.2
end TensorProductLifting.W
end
section

namespace TensorProductLifting.W
lemma common {A W : Type} [AddCommGroup W] [Module ℂ W] (o : A → Module.End ℂ W)
    (hc : ∀ a b, Commute (o a) (o b)) (n : ℕ) : ∀ S : Submodule ℂ W, FiniteDimensional ℂ S →
    Module.finrank ℂ S = n → S ≠ ⊥ → (∀ a, ∀ v ∈ S, o a v ∈ S) →
    ∃ v ∈ S, v ≠ 0 ∧ ∀ a, ∃ c : ℂ, o a v = c • v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S fS hn h0 hS
  by_cases h : ∀ a, ∃ c : ℂ, ∀ v ∈ S, o a v = c • v
  · obtain ⟨v, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    exact ⟨v, a, b, fun x => (h x).imp fun _ e => e v a⟩
  push Not at h
  obtain ⟨a, ha⟩ := h
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue ((o a).restrict (hS a))
  obtain ⟨w, w1, w2⟩ := hc'.exists_hasEigenvector
  have lt : S ⊓ (o a).eigenspace c < S := lt_of_le_of_ne inf_le_left fun e => by
    obtain ⟨v, x, y⟩ := ha c
    exact y (Module.End.mem_eigenspace_iff.1 (e.ge x).2)
  obtain ⟨v, x, y⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt)
    (S ⊓ (o a).eigenspace c) inferInstance rfl
    (fun e => w2 (Subtype.ext ((Submodule.eq_bot_iff _).1 e w ⟨w.2, Module.End.mem_eigenspace_iff.2
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 w1))⟩)))
    fun b v hv => ⟨hS b v hv.1, Module.End.mem_eigenspace_iff.2 (by
      rw [← Module.End.mul_apply, (hc a b).eq, Module.End.mul_apply,
        Module.End.mem_eigenspace_iff.1 hv.2, map_smul])⟩
  exact ⟨v, x.1, y⟩

variable {k : Type} [NontriviallyNormedField k] {m : ℕ} {p : k} {ψ : AddChar k ℂ} {β : Fin m → k}
lemma diagonalUnit_val₆ (d : Fin m → kˣ) : (diagonalTorusElement d).val = Matrix.diagonal fun i => (d i : k) := rfl
lemma diagonalUnit_mul₃ (d e : Fin m → kˣ) : diagonalTorusElement (d * e) = diagonalTorusElement d * diagonalTorusElement e := by
  ext1; simp [diagonalUnit_val₆, Matrix.diagonal_mul_diagonal]
lemma diagonalGL_one₂ : diagonalTorusElement (1 : Fin m → kˣ) = 1 := by ext1; simp [diagonalUnit_val₆]
lemma diagonalGL_conj_apply (d : Fin m → kˣ) (b : GL (Fin m) k) (i j) :
    (diagonalTorusElement d * b * (diagonalTorusElement d)⁻¹).val i j = d i * b.val i j * ((d j)⁻¹ : kˣ) := by
  show (Matrix.diagonal _ * b.val * Matrix.diagonal _ : Matrix _ _ k) i j = _
  simp
lemma near_diagonalGL_iff {d : Fin m → kˣ} {r : ℝ} (h0 : 0 ≤ r) : Near r (diagonalTorusElement d) ↔ ∀ i, ‖(d i : k) - 1‖ ≤ r :=
  ⟨fun h i => by simpa [diagonalUnit_val₆] using h i i, fun h i j => by
    by_cases e : i = j
    · subst e; simpa [diagonalUnit_val₆] using h i
    · simpa [diagonalUnit_val₆, e] using h0⟩
end TensorProductLifting.W

namespace TensorProductLifting
open W
theorem w1 : CongruenceCharacterProperties := by
  intro k _ _ _ m p ψ β S
  have h0 := norm_nonneg p
  have p0 := norm_pos_iff.2 S.p0
  refine ⟨fun g h a b => ⟨a.mul h0 S.p1.le b, a.inv h0 S.p1, S.chi_mul a b⟩,
    fun V _ _ π hπ => ⟨S.inj hπ, fun ⟨x, x0, hx⟩ fd => ?_⟩⟩
  classical
  have ne : ker π p ψ β ≠ ⊤ := fun e => x0 (S.inj hπ x hx (e ▸ Submodule.mem_top))
  have st : ∀ d, ∀ v ∈ ker π p ψ β, π (diagonalTorusElement d) v ∈ ker π p ψ β := fun d v hv => by
    refine Submodule.span_induction (fun v ⟨b, y, u, e⟩ => ?_) (by simp)
      (fun a b _ _ x y => by rw [map_add]; exact add_mem x y)
      (fun c a _ x => by rw [map_smul]; exact Submodule.smul_mem _ c x) hv
    have dd : ∀ i, (diagonalTorusElement d * b * (diagonalTorusElement d)⁻¹).val i i = b.val i i := fun i => by
      rw [diagonalGL_conj_apply, mul_right_comm]; simp
    refine Submodule.subset_span ⟨diagonalTorusElement d * b * (diagonalTorusElement d)⁻¹, π (diagonalTorusElement d) y,
      ⟨fun i j h => by rw [diagonalGL_conj_apply, u.1 i j h]; simp, fun i => dd i ▸ u.2 i⟩, ?_⟩
    rw [e, map_sub, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp only [chi, dd]; simp
  have fD : FiniteDimensional ℂ (ker π p ψ β).dualAnnihilator :=
    (Submodule.dualQuotEquivDualAnnihilator _).finiteDimensional
  obtain ⟨f, f1, f0, f2⟩ := common (fun d : Fin m → kˣ => (π (diagonalTorusElement d)).dualMap)
    (fun a b => LinearMap.ext fun f => LinearMap.ext fun y => by
      show f (π (diagonalTorusElement b) (π (diagonalTorusElement a) y)) = f (π (diagonalTorusElement a) (π (diagonalTorusElement b) y))
      rw [← Module.End.mul_apply, ← map_mul, ← diagonalUnit_mul₃, mul_comm, diagonalUnit_mul₃, map_mul,
        Module.End.mul_apply]) _ _ fD rfl
    (fun e => ne (Submodule.dualAnnihilator_eq_bot_iff.1 e))
    fun d f hf => (Submodule.mem_dualAnnihilator _).2 fun v hv =>
      (Submodule.mem_dualAnnihilator _).1 hf _ (st d v hv)
  choose c hc using f2
  have hc' : ∀ d y, f (π (diagonalTorusElement d) y) = c d * f y := fun d y => LinearMap.congr_fun (hc d) y
  obtain ⟨y₀, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra e; push Not at e; exact f0 (LinearMap.ext e)
  have up : ∀ b y, Up ‖p‖ b → f (π b y) = chi ψ β b * f y := fun b y u => by
    have := (Submodule.mem_dualAnnihilator _).1 f1 _ (Submodule.subset_span ⟨b, y, u, rfl⟩)
    simpa [sub_eq_zero] using this
  let c' : (Fin m → kˣ) →* ℂ :=
    { toFun := c
      map_one' := mul_right_cancel₀ hy (by rw [← hc', diagonalGL_one₂]; simp)
      map_mul' := fun a b => mul_right_cancel₀ hy (by
        rw [← hc', diagonalUnit_mul₃, map_mul, Module.End.mul_apply, hc', hc', mul_assoc]) }
  have ext : ∀ d, Near ‖p‖ (diagonalTorusElement d) → c d = chi ψ β (diagonalTorusElement d) := fun d h => mul_right_cancel₀ hy (by
    rw [← hc', up _ _ ⟨fun i j e => by simp [diagonalUnit_val₆, e.ne'], fun i => by simpa using h i i⟩])
  refine ⟨c'.toHomUnits, f, f0, fun n y u => ?_, hc', ext, fun i j ij => ?_⟩
  · rw [up n y ⟨u.1, fun i => (u.2 i).trans h0⟩, chi]
    simp [fun i => norm_le_zero_iff.1 (u.2 i)]
  · obtain ⟨z, z1, z2⟩ := S.cond
    have β0 : β i - β j ≠ 0 := fun e => by have := S.sep i j ij; simp [e] at this
    have nβ : ‖β i - β j‖ * (‖p‖ * ‖p‖) = 1 := by simpa [sq] using S.sep i j ij
    have ny : ‖z / (β i - β j)‖ ≤ ‖p‖ := by
      have := z2 p⁻¹ (by rw [norm_inv]; exact one_lt_inv₀ p0 |>.2 S.p1)
      rw [norm_inv, ← one_div, le_div_iff₀ p0] at this
      have b := norm_pos_iff.2 β0
      rw [norm_div, div_le_iff₀ b]
      refine le_of_mul_le_mul_right ?_ p0
      nlinarith
    have nu : ‖1 + z / (β i - β j)‖ = 1 := norm_one_of S.p1 (by simpa using ny)
    let u : kˣ := Units.mk0 _ (norm_ne_zero_iff.1 (nu ▸ one_ne_zero))
    have val : ∀ i, c (Pi.mulSingle i u) = ψ (β i * ((u : k) - 1)) :=
      fun i => by
      rw [ext _ ((near_diagonalGL_iff h0).2 fun l => by
        by_cases e : l = i
        · subst e; simpa [u] using ny
        · simp [e]), chi, Finset.sum_eq_single i (fun l _ e => by simp [diagonalUnit_val₆, e]) (by simp)]
      simp [diagonalUnit_val₆]
    refine ⟨u, nu, fun e => z1 ?_⟩
    rw [mul_inv_eq_one, Units.ext_iff] at e
    change c _ = c _ at e
    simp only [val, u, Units.val_mk0, add_sub_cancel_left] at e
    have n : ψ (β j * (z / (β i - β j))) ≠ 0 := fun e => by
      have := AddChar.map_add_eq_mul ψ (β j * (z / (β i - β j))) (-(β j * (z / (β i - β j))))
      simp [e] at this
    have : z = β i * (z / (β i - β j)) - β j * (z / (β i - β j)) := by field_simp
    rw [this, AddChar.map_sub_eq_div, e, div_self n]

theorem w1Frob : FrobeniusReciprocityEmbedding := by
  intro k _ m V _ _ π f irr f0 y hy
  let U : Submodule ℂ V :=
    { carrier := {y | ∀ g, f (π g y) = 0}
      add_mem' := fun a b g => by simp [a g, b g]
      zero_mem' := fun g => by simp
      smul_mem' := fun c x a g => by simp [a g] }
  rcases irr U (fun h v hv g => by
    rw [← Module.End.mul_apply, ← map_mul]; exact hv _) with e | e
  · exact (Submodule.eq_bot_iff _).1 e y hy
  · exact (f0 (LinearMap.ext fun v => by simpa using (e.ge Submodule.mem_top : v ∈ U) 1)).elim
end TensorProductLifting
end

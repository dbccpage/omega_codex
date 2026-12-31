import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
def IsSignedPermutationOf (w : Sp n (Fv F v)) (π : Equiv.Perm (Fin n ⊕ Fin n)) (ε : Fin n ⊕ Fin n → Fv F v) : Prop :=
  (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∀ a b, w.val a b = if b = π a then ε a else 0
theorem SPerm.sp {w : Sp n (Fv F v)} (h : IsSignedPermutation v w) : ∃ π ε, IsSignedPermutationOf w π ε := by
  obtain ⟨π, h⟩ := h
  refine ⟨π, fun a => w.val a (π a), fun a => (h a).1, fun a b => ?_⟩
  split_ifs with e
  · rw [e]
  · exact (h a).2 b e
section sp
variable {w : Sp n (Fv F v)} {π : Equiv.Perm (Fin n ⊕ Fin n)} {ε : Fin n ⊕ Fin n → Fv F v}
theorem IsSignedPermutationOf.isSignedPermutation₂ (h : IsSignedPermutationOf w π ε) : IsSignedPermutation v w :=
  ⟨π, fun a => ⟨by simpa [h.2] using h.1 a, fun b e => by simp [h.2, e]⟩⟩
theorem IsSignedPermutationOf.sq (h : IsSignedPermutationOf w π ε) (a) : ε a * ε a = 1 := by rcases h.1 a with e | e <;> simp [e]
theorem IsSignedPermutationOf.norm (h : IsSignedPermutationOf w π ε) (a) : ‖ε a‖ = 1 := by rcases h.1 a with e | e <;> simp [e]
theorem IsSignedPermutationOf.ne (h : IsSignedPermutationOf w π ε) (a) : ε a ≠ 0 := by rcases h.1 a with e | e <;> simp [e]
theorem IsSignedPermutationOf.mul_l (h : IsSignedPermutationOf w π ε) (g : Matrix _ (Fin n ⊕ Fin n) (Fv F v)) (a b) :
    (w.val * g) a b = ε a * g (π a) b := by simp only [mul_apply, h.2]; simp [-Fintype.sum_sum_type]
theorem IsSignedPermutationOf.vec (h : IsSignedPermutationOf w π ε) (x : Fin n ⊕ Fin n → Fv F v) (b) : (x ᵥ* w.val) (π b) = x b * ε b := by
  simp only [vecMul, dotProduct, h.2]; simp [-Fintype.sum_sum_type]
theorem IsSignedPermutationOf.mul_r (h : IsSignedPermutationOf w π ε) (g : Matrix (Fin n ⊕ Fin n) _ (Fv F v)) (a b) :
    (g * w.val) a (π b) = g a b * ε b := h.vec (g a) b
theorem IsSignedPermutationOf.conj (h : IsSignedPermutationOf w π ε) (g : Sp n (Fv F v)) (a b) :
    (w * g * w⁻¹).val a b = ε a * ε b * g.val (π a) (π b) := by
  have e : (w * g * w⁻¹).val * w.val = w.val * g.val :=
    congrArg Subtype.val (inv_mul_cancel_right (w * g) w)
  have := h.mul_r (w * g * w⁻¹).val a b
  rw [e, h.mul_l] at this
  rw [← mul_one ((w * g * w⁻¹).val a b), ← h.sq b, ← mul_assoc, ← this]; ring
theorem J_ne {a b : Fin n ⊕ Fin n} : Matrix.J (Fin n) (Fv F v) a b ≠ 0 ↔ b = a.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.J, one_apply, eq_comm]
theorem IsSignedPermutationOf.swap (h : IsSignedPermutationOf w π ε) (a) : π a.swap = (π a).swap := by
  have h2 := SymplecticGroup.mem_iff.1 w.2
  have h3 := congrFun₂ h2 a a.swap
  rw [mul_assoc, h.mul_l, ← transpose_apply (_ * _), transpose_mul, transpose_transpose, h.mul_l,
    transpose_apply] at h3
  refine (J_ne (v := v)).1 fun z => (J_ne (v := v)).2 rfl (h3.symm.trans ?_)
  rw [z]; simp
theorem IsSignedPermutationOf.conj_rad (h : IsSignedPermutationOf w π ε) {wt} {g : Sp n (Fv F v)} (hg : g ∈ unipotentRadicalSp wt _) :
    w * g * w⁻¹ ∈ unipotentRadicalSp (wt ∘ π) _ := mem_unipotentRadicalSp.2 fun a b hab => by
  rw [h.conj, mem_unipotentRadicalSp.1 hg _ _ hab]
  by_cases e : a = b
  · subst e; simp [h.sq]
  · simp [one_apply_ne e, one_apply_ne (π.injective.ne e)]
end sp
theorem mem_siegelParabolic_of_mem_unipotentRadical {wt : Fin n ⊕ Fin n → ℤ} (h : ∀ i j, wt (.inr i) ≤ wt (.inl j)) {g : Sp n (Fv F v)}
    (hg : g ∈ unipotentRadicalSp wt _) : InP g := by
  ext i j; simp [toBlocks₂₁, mem_unipotentRadicalSp.1 hg _ _ (h i j)]
theorem exists_flip (lam : Fin n → ℤ) : ∃ w : Sp n (Fv F v), ∀ u ∈ localUnipotentRadicalSp v lam, InP (w * u * w⁻¹) := by
  let d : Fin n → Fv F v := fun i => if lam i < 0 then 1 else 0
  let w : Sp n (Fv F v) := ⟨fromBlocks (diagonal fun i => 1 - d i) (diagonal d) (-diagonal d)
      (diagonal fun i => 1 - d i), by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, transpose_neg, diagonal_transpose]
    ext (i | i) (j | j) <;> simp [diagonal_apply, one_apply, d] <;> split_ifs <;> simp⟩
  let f : Fin n ⊕ Fin n → Fin n ⊕ Fin n := fun a => if lam (a.elim id id) < 0 then a.swap else a
  have hf : Function.Involutive f := by
    rintro (a | a) <;> by_cases h : lam a < 0 <;> simp [f, h]
  have h : IsSignedPermutationOf w hf.toPerm fun a => if lam (a.elim id id) < 0 ∧ a.isRight then -1 else 1 := by
    refine ⟨fun a => by dsimp only; split_ifs <;> simp, ?_⟩
    rintro (a | a) (b | b) <;> by_cases h : lam a < 0 <;> rcases eq_or_ne a b with rfl | e' <;>
      first | (simp [w, f, d, h, e', e'.symm]; done) | simp [w, f, d, h]
  refine ⟨w, fun u hu => mem_siegelParabolic_of_mem_unipotentRadical (fun i j => ?_) (h.conj_rad hu)⟩
  by_cases h : lam i < 0 <;> by_cases h' : lam j < 0 <;> simp [f, h, h', wtL] <;> omega
theorem u_nil {wt} {u : Sp n (Fv F v)} (hu : u ∈ unipotentRadicalSp wt _) : IsNilpotent (u.val - 1) :=
  rad_nil (mem_unipotentRadicalSp.1 hu)
theorem can_of_conj {x : M.G} (y) (h : Can M (y * x * y⁻¹)) : Can M x := by
  have := can_conj M y⁻¹ h
  simpa [mul_assoc] using this
theorem can_mul_u {lam} {x y : M.G} (hx : Can M x) (hy : Can M y) (px : M.pr x ∈ localUnipotentRadicalSp v lam)
    (py : M.pr y ∈ localUnipotentRadicalSp v lam) : Can M (x * y) := by
  obtain ⟨w, hw⟩ := exists_flip (v := v) lam
  obtain ⟨w, rfl⟩ := M.surj w
  refine can_of_conj M w ?_
  have e : w * (x * y) * w⁻¹ = (w * x * w⁻¹) * (w * y * w⁻¹) := by group
  have hn := can_nil M (can_conj M w (can_spec M (u_nil (mul_mem px py))).2)
  rw [map_mul, map_mul, (can_spec M (u_nil (mul_mem px py))).1, ← map_mul, ← map_mul, ← map_mul, e] at hn
  rw [e]
  exact can_mul_P M (can_conj M w hx) (can_conj M w hy) (by simpa using hw _ px) (by simpa using hw _ py) hn
theorem can_mul {lam} {u u' : Sp n (Fv F v)} (hu : u ∈ localUnipotentRadicalSp v lam) (hu' : u' ∈ localUnipotentRadicalSp v lam) :
    can M (u * u') = can M u * can M u' := by
  obtain ⟨h1, h2⟩ := can_spec M (u_nil hu)
  obtain ⟨h1', h2'⟩ := can_spec M (u_nil hu')
  rw [← can_eq M (can_mul_u M h2 h2' (h1.symm ▸ hu) (h1'.symm ▸ hu')), map_mul, h1, h1']
theorem can_ev (lam) : ∀ᶠ k : M.K' in 𝓝 1, k.1 ∈ localUnipotentRadicalSp v lam → can M k.1 = M.s k := by
  obtain ⟨w, hw⟩ := exists_flip (v := v) lam
  obtain ⟨w, rfl⟩ := M.surj w
  filter_upwards [ev_ω M (M.ω w⁻¹ (oS n v))] with k hk hu
  rw [← M.projSection k]
  refine can_eq M (can_of_conj M w (can_of_e M (by simpa [M.projSection] using hw _ hu) ?_ (e_fix M ?_)))
  · rw [map_mul, map_mul, map_inv, M.projSection]
    exact nil_conj (u_nil hu) (congrArg Subtype.val (inv_mul_cancel (M.pr w)))
      (congrArg Subtype.val (mul_inv_cancel (M.pr w)))
  · rw [ω_mul, ω_mul, hk, ← ω_mul]; simp
end G1
end SymplecticTransfer

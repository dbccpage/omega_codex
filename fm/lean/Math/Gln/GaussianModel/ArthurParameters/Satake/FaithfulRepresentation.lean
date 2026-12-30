import Gln.GaussianModel.ArthurParameters.Satake.QuasiMinuscule
import Gln.GaussianModel.ArthurParameters.Arithmetic.CompactForm
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Existence
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped ComplexOrder MatrixOrder
variable {ι n : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype n] [DecidableEq n] {β : C.Root}

theorem IsLong.exists_highest (h : IsLong β) : ∃ (θ : C.Root) (w : C.Weyl), θ.IsHighest ∧ β = w • θ := by
  obtain ⟨w, d⟩ := C.exists_dominant β.co
  exact ⟨w • β, w⁻¹, fun α m => h.smul w α (by simpa using d.nonneg m), by simp⟩

theorem exists_long (α : C.Root) : ∃ β : C.Root, IsLong β ∧ 0 < α.wt ⬝ᵥ β.co := by
  obtain ⟨w, d⟩ := C.exists_dominant α.co
  obtain ⟨θ, h, m⟩ := (w • α).exists_highest
  exact ⟨_, (isLong_of_highest h).smul w⁻¹, by simpa [Weyl.wt_dot] using Root.pairing_pos (α := θ) (β := w • α) (by have := d.nonneg m; simp at this ⊢; omega)⟩

theorem Rep.isSmall_iff {V : Rep C n} : V.IsSmall ↔ ∀ a, V.wt a = 0 ∨ ∃ β : C.Root, IsLong β ∧ V.wt a = β.co := forall_congr' fun _ => or_congr_right
  ⟨fun ⟨_, w, h, e⟩ => ⟨_, (isLong_of_highest h).smul w, e⟩, fun ⟨_, h, e⟩ => let ⟨θ, w, p, k⟩ := h.exists_highest; ⟨θ, w, p, k ▸ e⟩⟩

theorem exists_coroot {C' : Cartan ι} (e : C'.A = C.Aᵀ) (α : C.Root) : ∃ γ : C'.Root, γ.wt = C.A *ᵥ α.co ∧ α.wt = γ.co ᵥ* C.A := by
  have a (i) : C'.A i = C.A *ᵥ Pi.single i 1 := by ext; simp [e]
  induction α using Root.induction with
  | simple i => exact ⟨C'.simple i, a i, by ext; simp⟩
  | step i α ih =>
    obtain ⟨γ, p, q⟩ := ih
    refine ⟨C'.s i • γ, ?_, ?_⟩ <;> simp only [Root.smul_wt, Root.smul_co, Root.refl_wt, Root.refl_co, simple_wt, simple_co, mulVec_sub, mulVec_smul, sub_vecMul, smul_vecMul, p, q, a]
    exacts [by rw [dotProduct_single_one]; rfl, by rw [dotProduct_single_one]; ext; simp [-single_vecMul]; simp [vecMul, dotProduct, mul_comm, Pi.single_apply]]

theorem mulVec_injective : Function.Injective (C.A *ᵥ ·) := by simpa [Cartan.dual, vecMul_transpose] using C.dual.vecMul_injective

theorem isSmall_co : C.dual.IsSmall (C.A *ᵥ β.co) ↔ IsLong β := by
  refine ⟨fun h α le => ?_, fun h => ⟨fun z => β.co_ne_zero (mulVec_injective (C := C) (by simpa)), fun γ le => ?_⟩⟩
  · obtain ⟨γ, p, q⟩ := exists_coroot (C' := C.dual) rfl α
    exact Root.co_injective (mulVec_injective ((h.2 γ (by rwa [dotProduct_comm, dotProduct_mulVec, ← q])).trans p).symm)
  · obtain ⟨α, p, q⟩ := exists_coroot (C' := C) (by rfl) γ
    rw [q, h α (by rwa [p, dotProduct_comm, dotProduct_mulVec, show C.dual.A = C.Aᵀ from rfl, vecMul_transpose])]; exact (vecMul_transpose ..).symm

theorem exists_rep (G : Chevalley C.dual n) (p : (ι → ℤ) → Prop) [DecidablePred p] (ν : {a // p (G.wt a)} → ι → ℤ) (wt : ∀ a, G.wt a.1 = C.A *ᵥ ν a)
    (closed : ∀ i a b, G.wt a = G.wt b + C.dual.A i → (p (G.wt a) ↔ p (G.wt b))) : ∃ V : Rep C {a // p (G.wt a)}, V.wt = ν := by
  obtain ⟨B, pos, form⟩ := G.exists_form
  let c := (Int.castRingHom ℂ).mapMatrix (m := n)
  have cpos : (c B).PosDef := Arithmetic.posDef_complex pos
  have comm (i) : Commute B (diagonal (G.wt · i)) := by
    have f : (G.f i)ᵀ * B = B * G.e i := by simpa [show Bᵀ = B from pos.1] using congr($(form i)ᵀ).symm
    have l : G.e i * G.f i - G.f i * G.e i = diagonal (G.wt · i) := by simp [G.lie]
    rw [commute_iff_eq]; nth_rw 2 [← diagonal_transpose]; rw [← l]
    simp only [transpose_sub, transpose_mul, sub_mul, mul_sub, mul_assoc, f, form]; simp only [← mul_assoc, f, form]
  obtain ⟨R, herm, sq, comm⟩ : ∃ R : (Matrix n n ℂ)ˣ, star R = R ∧ R * R = c B ∧ ∀ i, Commute R.1 (c (diagonal (G.wt · i))) := by
    have sq := CFC.sqrt_mul_sqrt_self (c B) cpos.posSemidef.nonneg
    exact ⟨(isUnit_of_mul_isUnit_left (sq ▸ cpos.isUnit)).unit, Units.ext (CFC.sqrt_nonneg _).isSelfAdjoint, sq, fun i => by
      change Commute (CFC.sqrt (c B)) _; rw [CFC.sqrt_eq_cfc]; exact ((comm i).map c).cfc_nnreal _⟩
  have keep {X} (h : ∀ i, Commute X (c (diagonal (G.wt · i)))) {a b} (ne : X a b ≠ 0) : G.wt a = G.wt b := funext fun i => by
    simpa [c, mul_comm (X a b), ne] using congr($((h i).eq) a b).symm
  let e (i) := R.1 * c (G.e i) * R⁻¹.1
  have adj (i) : (e i)ᴴ = R.1 * c (G.f i) * R⁻¹.1 := by
    have := congr(R⁻¹.1 * c ($(form i)) * R⁻¹.1)
    simpa only [e, ← star_eq_conjTranspose, star_mul, ← Units.coe_star, star_inv, herm, map_mul, ← sq, mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left,
      show star (c (G.e i)) = c (G.e i)ᵀ by ext; simp [c]] using this
  have up (i a b) (ne : e i a b ≠ 0) : G.wt a = G.wt b + C.dual.A i := by
    obtain ⟨y, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨x, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul ne)
    rw [keep comm (left_ne_zero_of_mul n), ← keep (fun i => (comm i).units_inv_left) (right_ne_zero_of_mul ne), G.wt_e i x y (Int.cast_ne_zero.1 (right_ne_zero_of_mul n))]
  have lie (i j) : e i * (e j)ᴴ - (e j)ᴴ * e i = if i = j then c (diagonal (G.wt · i)) else 0 := by
    have := congr(R.1 * c ($(G.lie i j)) * R⁻¹.1)
    rw [adj]; split_ifs at this ⊢ <;> simpa only [e, map_sub, map_mul, map_zero, mul_sub, sub_mul, (comm _).eq, mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left, mul_zero, zero_mul] using this
  clear_value e
  have up' (i) (a b : {a // p (G.wt a)}) (ne : e i a b ≠ 0) : ν a = ν b + Pi.single i 1 := mulVec_injective (C := C) (by simp [mulVec_add, ← wt, up i _ _ ne]; rfl)
  have mul (X Y : Matrix n n ℂ) (h : ∀ a b, X a b ≠ 0 → (p (G.wt a) ↔ p (G.wt b))) (a b : {a // p (G.wt a)}) : ∑ x : {a // p (G.wt a)}, X a x * Y x b = (X * Y) a b :=
    Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun x no => by_contra fun ne => no ⟨⟨x, (h _ _ (left_ne_zero_of_mul ne)).1 a.2⟩, rfl⟩) fun _ => rfl
  refine ⟨⟨⟨ν, fun i => (e i).submatrix (↑) (↑), fun i => (e i)ᴴ.submatrix (↑) (↑), up', fun i a b ne => by simp [up' i b a (by simpa using ne)], fun i j => ?_⟩, fun _ => rfl⟩, rfl⟩
  ext a b
  refine congr($(mul _ (e j)ᴴ (fun _ _ ne => closed _ _ _ (up i _ _ ne)) a b) - $(mul (e j)ᴴ (e i) (fun x y ne => (closed _ _ _ (up j y x (by simpa using ne))).symm) a b)).trans
    (congr($(lie i j) a b).trans ?_)
  split_ifs <;> simp [c, diagonal_apply, Subtype.ext_iff, wt, mulVec]

variable (C) in
theorem exists_small : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (V : Rep C m) (σ : Equiv.Perm m),
    V.IsSmall ∧ (∀ i, ∃ a, 0 < C.A i ⬝ᵥ V.wt a) ∧ ∀ a, V.wt (σ a) = -V.wt a := by
  classical
  let G := C.dual.standard
  let p (μ) := ∃ ν, μ = C.A *ᵥ ν ∧ (ν = 0 ∨ ∃ β : C.Root, ν = β.co)
  choose ν wt root using fun a : {a // p (G.wt a)} => a.2
  have small (a) : G.wt a = 0 ∨ C.dual.IsSmall (G.wt a) := a.rec (.inr ·.2) fun _ => .inl rfl
  have neg {μ} : p μ → p (-μ) := fun ⟨ν, e, k⟩ => ⟨-ν, by simp [e, mulVec_neg], k.imp (by simp) fun ⟨β, e⟩ => ⟨-β, by simp [e]⟩⟩
  have a (i) : C.dual.A i = C.A *ᵥ Pi.single i 1 := by ext; simp [Cartan.dual]
  have step {μ} (i) (s : μ = 0 ∨ C.dual.IsSmall μ) (t : μ + C.dual.A i = 0 ∨ C.dual.IsSmall (μ + C.dual.A i)) : p μ → p (μ + C.dual.A i) := by
    rintro ⟨_, rfl, rfl | ⟨β, rfl⟩⟩
    · exact ⟨_, by simp [a], .inr ⟨C.simple i, rfl⟩⟩
    obtain t | t := t
    · exact ⟨0, by simp [t]⟩
    have : C.A i ⬝ᵥ β.co = -1 := ((s.resolve_left fun z => β.co_ne_zero (mulVec_injective (C := C) (by simpa))).add_iff i).1 t
    exact ⟨_, by simp [a, Root.refl_co, this, mulVec_add], .inr ⟨C.s i • β, rfl⟩⟩
  obtain ⟨V, rfl⟩ := exists_rep G p ν wt fun i a b e => ⟨fun h => by
    have s (a) : -G.wt a = 0 ∨ C.dual.IsSmall (-G.wt a) := (small a).imp (by simp) (·.neg)
    simpa [e] using neg (step i (s a) (by simpa [e] using s b) (neg h)), e ▸ step i (small b) (e ▸ small a)⟩
  let σ : Standard.Small C.dual ⊕ Standard.Short C.dual → _ := Sum.map (fun μ => (⟨-μ.1, μ.2.neg⟩ : Standard.Small C.dual)) id
  have e (a) : G.wt (σ a) = -G.wt a := by cases a <;> rfl
  refine ⟨_, _, _, V, Function.Involutive.toPerm (fun a => ⟨σ a, e _ ▸ neg a.2⟩) (by rintro ⟨_ | _, _⟩ <;> simp [σ]), Rep.isSmall_iff.2 fun a => ?_, fun i => ?_,
    fun a => mulVec_injective (C := C) (by simp [mulVec_neg, ← wt, e])⟩
  · obtain z | s := small a
    exacts [.inl (mulVec_injective (C := C) (by simp [← wt, z])), (root a).imp_right fun ⟨β, e⟩ => ⟨β, isSmall_co.1 (e ▸ wt a ▸ s), e⟩]
  · obtain ⟨β, long, pos⟩ := exists_long (C.simple i)
    let a : {a // p (G.wt a)} := ⟨.inl ⟨_, isSmall_co.2 long⟩, _, rfl, .inr ⟨β, rfl⟩⟩
    exact ⟨a, mulVec_injective (wt a) ▸ pos⟩

end ArthurParameters.Satake

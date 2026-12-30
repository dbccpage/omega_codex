import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Zieschang.Polygon
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.FreeBasis

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
open Function Push

variable {g n : ℕ}

theorem OneOrbit.of_start {Λ : Type} [Finite Λ] {π : Equiv.Perm Λ} (z : Λ)
    (h : ∀ f : Λ → Prop, (∀ y, f y → f (π y)) → f z → ∀ y, f y) : OneOrbit π := fun f hf x y hx => by
  have := h (π.SameCycle z) (fun _ => .apply_right) .rfl
  obtain ⟨k, rfl⟩ := ((this x).symm.trans (this y)).exists_nat_pow_eq
  exact Iterate.rec f hx hf k

variable (g n) in
inductive Side
  | a (i : Fin g) | b (i : Fin g) | a' (i : Fin g) | b' (i : Fin g) | c (j : Fin n) | last
deriving DecidableEq, Fintype

namespace Side

@[simp] def partner : Side g n → Side g n
  | a i => a' i | b i => b' i | a' i => a i | b' i => b i | c j => c j | last => last

instance instSides : Sides (Side g n) := ⟨partner, last, fun y => by cases y <;> rfl, rfl⟩

@[simp] theorem bar_eq (y : Side g n) : bar y = y.partner := rfl

@[simp] theorem o_eq : (o : Side g n) = last := rfl

@[simp] def of : Letter g n → Side g n
  | .inl i => a i | .inr (.inl i) => b i | .inr (.inr j) => c j

def start (k : ℕ) : Side g n := if h : k < g then a ⟨k, h⟩ else if h : k - g < n then c ⟨k - g, h⟩ else last

def succ : Side g n → Side g n
  | a i => b i | b i => a' i | a' i => b' i | b' i => start (i + 1) | c j => start (g + j + 1) | last => start 0

@[simp] def letter : Side g n → SurfaceGroup g (n + 1)
  | a i => gen (.inl i) | b i => gen (.inr (.inl i)) | a' i => (gen (.inl i))⁻¹
  | b' i => (gen (.inr (.inl i)))⁻¹ | c j => gen (.inr (.inr j)) | last => τ

@[simp] def corner : Side g n → SurfaceGroup g (n + 1)
  | a i => prefixWord gen i
  | b i => prefixWord gen i * gen (.inl i)
  | a' i => prefixWord gen i * gen (.inl i) * gen (.inr (.inl i))
  | b' i => prefixWord gen i * gen (.inl i) * gen (.inr (.inl i)) * (gen (.inl i))⁻¹
  | c j => prefixWord gen (g + j)
  | last => τ⁻¹

theorem corner_start {k : ℕ} (hk : k ≤ g + n) : (start k : Side g n).corner = prefixWord gen k := by
  unfold start
  split_ifs <;> simp only [corner, ← prefixWord_gen] <;> congr 1 <;> omega

theorem block_induction {f : Side g n → Prop} (h₀ : f (start 0))
    (ha : ∀ i, f (a i) → f (b i) ∧ f (a' i) ∧ f (b' i) ∧ f (start (i + 1)))
    (hc : ∀ j, f (c j) → f (start (g + j + 1))) (y : Side g n) : f y := by
  have h (k) (hk : k ≤ g + n) : f (start k) := by
    induction k with | zero => exact h₀ | succ k ih
    have ih := ih (by omega)
    rw [start] at ih
    split_ifs at ih with h
    exacts [(ha _ ih).2.2.2, by simpa [not_lt.1 h] using hc _ ih, by omega]
  have h' (i : Fin g) : f (a i) := by simpa [start] using h i (by omega)
  cases y with
  | c j => simpa [start] using h (g + j) (by omega)
  | last => simpa [start] using h _ le_rfl
  | _ i => simp [h' i, ha i (h' i)]

theorem succ_induction (f : Side g n → Prop) (hf : ∀ y, f y → f y.succ) (h₀ : f (start 0)) : ∀ y, f y :=
  block_induction h₀ (fun _ h => have h₂ := hf _ (hf _ h); ⟨hf _ h, h₂, hf _ h₂, hf _ (hf _ h₂)⟩) fun _ => hf _

end Side

variable (g n) in
@[simps src tgt] def standard : Polygon (Side g n) (SurfaceGroup g (n + 1)) where
  next := .ofBijective Side.succ <| Finite.surjective_iff_bijective.1 <|
    Side.succ_induction _ (fun y _ => ⟨y, rfl⟩) ⟨.last, rfl⟩
  src y := y.corner
  tgt y := y.corner * y.letter

@[simp] theorem standard_side (y : Side g n) : (standard g n).side y = y.letter := inv_mul_cancel_left ..

@[simp] theorem standard_loop (P) : (standard g n).loop P = P⁻¹ * τ⁻¹ * P := by simp [Polygon.loop]

theorem standard_valid : (standard g n).Valid where
  src_next y := by
    cases y with
    | b' i | c i => exact (Side.corner_start (by omega)).trans (by simp [prefixWord_succ, mul_assoc])
    | last => exact (Side.corner_start (by omega)).trans (by simp)
    | _ => rfl
  side_bar y := by cases y <;> simp
  face := .of_start _ Side.succ_induction
  vertex := .of_start _ fun _ hf h₀ => Side.block_induction h₀
    (fun _ h => have h₂ := hf _ (hf _ h); ⟨hf _ h₂, h₂, hf _ h, hf _ (hf _ h₂)⟩) fun _ => hf _
  independent χ hχ := ⟨ofValues (χ <| .of ·), fun y => by
    cases y with
    | a' i => simpa using hχ (.a' i)
    | b' i => simpa using hχ (.b' i)
    | _ => simp⟩

theorem isPush_iff {x : Letter g n} {f : MulAut (SurfaceGroup g (n + 1))} :
    (standard g n).IsPush (.of x) f ↔ IsCrossing x f := by
  refine ⟨fun h => ⟨fun y hy => ?_, ?_⟩, fun ⟨h, hx⟩ => ⟨?_, fun y hy => ?_⟩⟩
  · have := h.side (.of y)
    rcases x with i | i | i <;> rcases y with j | j | j <;> simp_all
  · have := h.side (.of x)
    rcases x with i | i | i <;> simpa [crossed, mul_assoc] using this
  · have hP : f (prefixWord gen (block x)) = prefixWord gen (block x) :=
      map_prefixWord f.toMonoidHom fun y hy => h y (mt (congrArg block) hy.ne)
    have hτ : f τ = (prefixWord (f <| gen ·) (g + n))⁻¹ := map_τ f.toMonoidHom
    rw [prefixWord_split (.id _) (.id _) (v := gen) (block_lt x)
      (fun y hy => (h y (mt (congrArg block) hy.ne)).symm)
      (fun y hy => (h y (mt (congrArg block) hy.ne')).symm), prefixWord_gen] at hτ
    rcases x with i | i | i <;> simp only [block_a, block_b, block_c] at hP <;>
      simp [hτ, hP, hx, h, crossed, mul_assoc]
  · rcases x with i | i | i <;> cases y <;> split_ifs with h₁ h₂ h₂ <;> simp at hy h₁ h₂ <;>
      first | contradiction | simp [*, crossed, mul_assoc]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang

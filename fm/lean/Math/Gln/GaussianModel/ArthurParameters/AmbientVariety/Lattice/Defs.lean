import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.AdaptedBases

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound
open scoped MatrixGroups

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ}

variable (F k n) in
structure Kind where
  T : Finset (Fin n)
  pos : 0 < T.card
  good : F.WLat k n → F.WLat k n → Prop
  smul (g : GL (Fin n) F.K) {L L'} : good L L' → good (F.extendGL k g • L) (F.extendGL k g • L')
  closed {S : Type} {A : Affine k F.p S} {L L' : S → F.WLat k n} : A.Spanned L → A.Spanned L' → (∀ s ∈ A.pts, ∃ t, Adapted T (L s) (L' s) t) →
    (∀ s ∈ A.pts, ∃ t, Adapted T (L s).frob (L' s) t) → (∀ s ∈ A.pts, (L s).level = 0) → A.Closed {s | good (L s) (L' s)}

structure IsPair (T : Finset (Fin n)) (L L' : F.WLat k n) : Prop where
  le : L ≤ L'
  frob_le : L.frob ≤ L'
  level_lower : L.level = 0
  level_upper : L'.level = T.card
  between : ∃ B : Lat F.O F.K n, (B.scale 1).extend k ≤ L ∧ L' ≤ B.extend k

theorem IsPair.left {T} {L L' : F.WLat k n} : IsPair T L L' → ∃ t, Adapted T L L' t := fun ⟨l, _, e, e', B, a, b⟩ =>
  adapted_iff.2 ⟨l, (Lat.scale_le_scale.2 b).trans (by simpa using a), by omega⟩

theorem IsPair.right {T} {L L' : F.WLat k n} : IsPair T L L' → ∃ t, Adapted T L.frob L' t := fun ⟨_, l, e, e', B, a, b⟩ =>
  adapted_iff.2 ⟨l, (Lat.scale_le_scale.2 b).trans (by simpa using (Lat.frob_extend _).ge.trans ((Lat.map_le_map _).2 a)), by simp [e, e']⟩

variable {𝒯 : Kind F k n}

variable (𝒯) in
@[ext] structure Pair where
  lower : F.WLat k n
  upper : F.WLat k n
  isPair : IsPair 𝒯.T lower upper
  good : 𝒯.good lower upper

variable (𝒯) in
@[ext] structure Marked where
  pair : Pair 𝒯
  (x y : GL (Fin n) (F.UnramifiedCompletion k))
  left : Adapted 𝒯.T pair.lower pair.upper x
  right : Adapted 𝒯.T pair.lower.frob pair.upper y

namespace Pair

variable (z : Pair 𝒯) (γ : SL(n, F.K))

theorem le : z.lower ≤ z.upper := z.isPair.le
theorem frob_le : z.lower.frob ≤ z.upper := z.isPair.frob_le
@[simp] theorem level_lower : z.lower.level = 0 := z.isPair.level_lower
@[simp] theorem level_upper : z.upper.level = 𝒯.T.card := z.isPair.level_upper
theorem one_le_level : 1 ≤ z.upper.level := z.level_upper ▸ Nat.one_le_cast.2 𝒯.pos

instance : SMul SL(n, F.K) (Pair 𝒯) where
  smul γ z := ⟨F.extendGL k γ.toGL • z.lower, F.extendGL k γ.toGL • z.upper, ⟨Lat.smul_le_smul.2 z.le,
    by rw [Lat.frob_smul]; exact Lat.smul_le_smul.2 z.frob_le, by simp [RamanujanBound.Pair.level_extendGL], by simp [RamanujanBound.Pair.level_extendGL],
    let ⟨B, h⟩ := z.isPair.between; ⟨γ.toGL • B, by simpa only [← Lat.smul_scale, Lat.extend_smul, Lat.smul_le_smul]⟩⟩, 𝒯.smul _ z.good⟩

theorem lower_smul : (γ • z).lower = F.extendGL k γ.toGL • z.lower := rfl
theorem upper_smul : (γ • z).upper = F.extendGL k γ.toGL • z.upper := rfl

instance : MulAction SL(n, F.K) (Pair 𝒯) where
  one_smul z := by ext1 <;> simp only [lower_smul, upper_smul, map_one, one_smul]
  mul_smul g h z := by ext1 <;> simp only [lower_smul, upper_smul, map_mul, mul_smul]

def Between (A B : Lat F.O F.K n) : Prop := A.extend k ≤ z.lower ∧ z.upper ≤ B.extend k

@[simps pair] def mark : Marked 𝒯 := ⟨z, _, _, z.isPair.left.choose_spec, z.isPair.right.choose_spec⟩

end Pair

namespace Marked

instance : SMul SL(n, F.K) (Marked 𝒯) :=
  ⟨fun γ m => ⟨γ • m.pair, F.extendGL k γ.toGL * m.x, F.extendGL k γ.toGL * m.y, m.left.smul _, by
    rw [Pair.lower_smul, Lat.frob_smul]; exact m.right.smul _⟩⟩

variable (γ : SL(n, F.K)) (m : Marked 𝒯)

@[simp] theorem pair_smul : (γ • m).pair = γ • m.pair := rfl
theorem x_smul : (γ • m).x = F.extendGL k γ.toGL * m.x := rfl
theorem y_smul : (γ • m).y = F.extendGL k γ.toGL * m.y := rfl

instance : MulAction SL(n, F.K) (Marked 𝒯) where
  one_smul m := by ext1 <;> simp only [pair_smul, x_smul, y_smul, map_one, one_smul, one_mul]
  mul_smul g h m := by ext1 <;> simp only [pair_smul, x_smul, y_smul, map_mul, mul_smul, mul_assoc]

end Marked

structure Family (A : Affine k F.p S) (m : S → Marked 𝒯) : Prop where
  x : IsRegularBasisFamily A fun s => (m s).x
  y : IsRegularBasisFamily A fun s => (m s).y

namespace Pair

def HasWeight (T : Set (Pair 𝒯)) (a b : ℕ) (s : Marked 𝒯 → k) : Prop :=
  ∀ (m m' : Marked 𝒯) (u v), m.pair ∈ T → m'.pair = m.pair → m'.x = m.x * whole u → m'.y = m.y * whole v →
    s m' = corner 𝒯.T u ^ b / corner 𝒯.T v ^ a * s m

structure IsForm (T : Set (Pair 𝒯)) (a b : ℕ) (f : Marked 𝒯 → k) : Prop where
  weight : HasWeight T a b f
  regular {S : Type} {A : Affine k F.p S} {m : S → Marked 𝒯} : Family A m → (∀ s ∈ A.pts, (m s).pair ∈ T) → f ∘ m ∈ A.ring

end Pair

end ArthurParameters.Ambient

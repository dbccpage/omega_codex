import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.DeepLatticeFilter

namespace FormsAsCovers.Summit.Far.Words.Lat
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset

variable {K Φ κ I : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} (W : Lat Λ)

variable (u z : Φ) (w : κ → Φ)

structure Layers (m M : ℕ) (ε δ : NNReal) where
  k : ℕ
  Z : ℕ →o Submodule W.V.R W.N
  mem (i) : W.Between (Z i)
  zero : Z 0 = W.lo
  fills : length W.V W.hi (Z M) ≤ ε
  kills : ∀ i < M, length W.V ((Z (i + 1)).map (W.φ ((u ^ k * z ^ k) ^ m))) (Z i) = 0
  dvd : ∀ i < M, ∀ H, W.Between H → H ≤ Z (i + 1) → length W.V (H.map (W.φ (u ^ k * (z ^ k) ^ m))) (Z i ⊔ ⨆ j, H.map (W.φ (w j ^ k))) = 0
  deep : ∑ i ∈ range M, length W.V (Z (i + 1)) ((Z (i + 1)).map (W.φ (u ^ k)) ⊔ Z i) ≤ ε
  long : ∑ i ∈ range M, length W.V (Z (i + 1)) ((Z (i + 1)).map (W.φ (z ^ k)) ⊔ Z i) ≤ δ

def IsLayered (l : Filter I) (W : I → Lat Λ) (u z : Φ) (w : κ → Φ) : Prop :=
  ∀ ε > 0, ∃ m, ∀ δ > 0, ∃ M, ∀ᶠ i in l, Nonempty (Layers (W i) u z w m M ε δ)

abbrev restrict {Λ₀ : Degrees K Φ} (W : Lat Λ) {t : ℕ} (le : ∀ c, Λ₀.sec c ⊆ Λ.sec ((t + 1) * c)) : Lat Λ₀ := { W with
  row n := W.row ((t + 1) * n)
  finite _ := W.finite _
  keeps m i := (mul_add (t + 1) ..).symm ▸ W.keeps (le _ m) i
  stable m := W.stable (le _ m)
  le := W.le.trans (iSup_mono fun n => W.mono (Nat.le_mul_of_pos_left n t.succ_pos))
  onto _ := W.onto _ }

end FormsAsCovers.Summit.Far.Words.Lat

import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.SubquotientBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Finset
open Boxes (Surface Cross Sheet Reference)
open Ser (C)
open scoped NNReal

set_option backward.isDefEq.respectTransparency false

variable {K F P G ι : Type} [OpField K] [OpField F] [Consts K F] {Θ : Degrees K F} {𝔠 : Subring F} {w q r n a M : ℕ} {S : Surface K F P} {D₀ D₁ : S.Excess}
  {f s : P → ℝ} {ρ : Reference S r D₀} {B : Sheet S r D₁} {X : Cross S f}

variable (B) in
def rescale {t : ℝ≥0} (pos : 0 < t) : Sheet S r D₁ :=
  have eq (x : ℝ) : ENNReal.ofReal (t * B.rows.u * x / 2) = t * .ofReal (B.rows.u * x / 2) := by rw [mul_assoc, mul_div_assoc, ENNReal.ofReal_mul t.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  ⟨unit B.V t, B.N, B.φ, B.rows.row, t * B.rows.u, mul_pos pos B.rows.pos, B.rows.mono, B.rows.keeps, fun m => (eq _).trans_le (mul_le_mul_right (B.rows.large m) _),
    fun m => le_of_le_of_eq (mul_le_mul_right (B.rows.small m) t) (eq _).symm, B.rows.skoda, B.rows.axes⟩

abbrev Word.part (W : Word G) (A : Subring F) (x : G → F) (B : Sheet S r D₁) (U V : B.Sub) : ℝ := W.of (B.φ <| x ·) (word (length _) B.φ A U) (word (length _) B.φ A V)

theorem exists_one [NeZero n] {U V : Fin n → B.Sub} (h : ∀ j, X.Piece B a a 0 (U j) (V j)) (ring : ∀ x ∈ 𝔠, ∃ c, x ∈ X.degrees.sec c) :
    ∃ (B' : Sheet S r D₁) (Y Z : B'.Sub), B'.rows.u = B.rows.u ∧ X.Piece B' a a 0 Y Z ∧
      ∀ ⦃W : Word G⦄ ⦃A x⦄, AreLetters A 𝔠 x → W.Fits x → X.degrees.IsTame A → W.part A x B' Y Z = (n : ℝ)⁻¹ * ∑ j, W.part A x B (U j) (V j) := by
  have pos : 0 < (n : ℝ≥0)⁻¹ := by simpa using NeZero.pos n
  have stable {U : Fin n → B.Sub} (s : ∀ j, Boxes.Stable X.degrees B.φ (U j)) : Boxes.Stable X.degrees (copies n B).φ (Submodule.pi (R := B.V.R) .univ U) := by
    rintro _ _ m _ ⟨v, k, rfl⟩ j i; exact s j m ⟨_, k j i, rfl⟩
  have piece : X.Piece (copies n B) a a 0 (Submodule.pi (R := B.V.R) .univ U) (Submodule.pi (R := B.V.R) .univ V) :=
    ⟨X.flat.zero_mem, by rw [lo_copies]; exact fun _ m j i => (h j).lo (m j i), fun _ m j i => (h j).le (m j i), by rw [hi_copies]; exact fun _ m j i => (h j).hi (m j i),
      stable (h · |>.stable.1), stable (h · |>.stable.2)⟩
  refine ⟨rescale (copies n B) pos, _, _, ?_, ⟨piece.1, piece.2, piece.3, piece.4, piece.5⟩, fun W A x letters fits t => ?_⟩
  · change ((n : ℝ≥0)⁻¹ : ℝ≥0) * ∑ _ : Fin n, B.rows.u = _; simp [NeZero.ne n]
  have on (Y : Lat X.degrees) {Z} (e : Y.hi = Z) : W.of (Y.φ <| x ·) (Y.span A Z) (Y.span A Y.lo) = W.on (Y.ops t x) := e ▸ W.of_eq _ (Y.pair t)
  have valid (Y : Lat X.degrees) : W.L.Valid (Y.ops t x) := Pair.valid _ (fits.map _)
  refine (on (.mean (n : ℝ≥0)⁻¹ (h · |>.on)) ((Lat.hi_mean _).trans (congrArg _ (funext (h · |>.hi_on))))).trans ((W.R.gauge_congr (valid _) (W.valid_pi fun j => valid (h j).on.lat) pos
    (Lat.type_mean _ pos.ne' t fun g => (letters g).imp_right (.imp_left (ring _))) ..).trans ?_)
  rw [W.R.gauge_pi fun j => valid (h j).on.lat]; exact congrArg _ (sum_congr rfl fun j _ => (on _ (h j).hi_on).symm)

theorem exists_piece [Serves K F] [Algebra ℚ F] [Variable B.φ] [Fintype ι] [Nonempty ι] [NeZero q] (h : IsContracted 𝔠 M s ρ) (large : IsLarge w q r D₁ ρ.cross M)
    (large₀ : IsLarge w q r D₀ ρ.cross M) (twists : AreTwists ρ.cross.degrees Θ 𝔠 (w + 1)) {D e : ℝ} {W : ι → Word G} {A : ι → Subring F} {x : ι → G → F} {ξ} (skoda : Generates Θ ρ.cross ξ)
    (D0 : 0 < D) (e0 : 0 < e) (e1 : e ≤ 1) (le : M ^ 6 ≤ q * e ^ 3) (k : ∀ i, (W i).Suits (A i) 𝔠 w q M (x i) ρ B D (e ^ 3)) {Y Z} (y : (big Θ w q B ρ.cross).Between Y)
    (z : (big Θ w q B ρ.cross).Between Z) (sub : Z ≤ Y) : letI a : ℕ := q ^ 6 * (w + 1)
    ∃ (B' : Sheet S r D₁) (U V : B'.Sub), B'.rows.u = q ^ 6 * B.rows.u ∧ ρ.cross.Piece B' a a 0 U V ∧ ∀ i, |(W i).part (A i) (x i) B' U V -
      (W i).piece ((A i).map C.toRingHom) (big Θ w q B ρ.cross) (C.toRingHom <| x i ·) Y Z| ≤ D * (183 * Fintype.card ι * (e * (10 * M * bulk w q B))) := by
  obtain ⟨N, N0, U, V, p, near⟩ := exists_pieces h large large₀ twists skoda D0 e0 e1 le k y z sub
  have := NeZero.of_pos N0
  obtain ⟨B', U', V', rank, piece, eq⟩ := exists_one (G := G) p h.contracts.ring
  refine ⟨B', U', V', rank.trans (show ∑ _ : Fin (q ^ 6), B.rows.u = _ by simp), piece, fun i => ?_⟩
  have key {f : Fin N → ℝ} {c e : ℝ} (l : |∑ j, (f j - c)| ≤ N * e) : |(N : ℝ)⁻¹ * ∑ j, f j - c| ≤ e := by
    rwa [← inv_mul_le_iff₀ (by positivity), ← abs_of_pos (a := (N : ℝ)⁻¹) (by positivity), ← abs_mul, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ (by positivity)] at l
  rw [eq (k i).letters (k i).fits (k i).tame]; exact key (near i)

end FormsAsCovers.Summit.Far.Cone

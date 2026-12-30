import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.LatticeClass

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles
open Boxes (Surface Cross Sheet Reference)
open Ser (C)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local irreducible] length

variable {K F P G ι : Type} [OpField K] [OpField F] [Consts K F] {Θ : Degrees K F} {A 𝔠 : Subring F} {w q r n a M : ℕ} {x : G → F} {S : Surface K F P} {D₀ D₁ : S.Excess}
  {f s : P → ℝ} {ρ : Reference S r D₀} {W : Word G} {X : Cross S f} {η D e : ℝ}

theorem exists_graded (B : Sheet S r D₁) [h : Variable B.φ] (ext : h.Extends) : ∃ B' : Graded S r D₁ (induced B.φ), B'.rows.u = B.rows.u ∧
    ∀ n a, B'.rel n a X = graded B.φ fun i => if i < n then X.bot B a a 0 else X.top B 0 := by
  obtain ⟨L, ext⟩ := ext
  have len (Z) : length B.V (Submodule.map (into B.φ 0) Z) ⊥ = length B.V Z ⊥ := by
    rw [Gauge.map_bot, LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective (g := out B.φ 0) fun v => by simp)]
  have takes {x y Z Z'} (c : y ∘ₗ into B.φ 0 = into B.φ 0 ∘ₗ x) (l : Submodule.map x Z ≤ Z') : (Submodule.map (into B.φ 0) Z).map y ≤ Submodule.map (into B.φ 0) Z' := by
    rw [← Submodule.map_comp, c, Submodule.map_comp]; exact Submodule.map_mono l
  refine ⟨⟨⟨fun D => (B.rows.row D).map (into B.φ 0), B.rows.u, B.rows.pos, fun _ _ l => Submodule.map_mono (B.rows.mono l), fun D m s => takes (LinearMap.ext (C_into _)) (B.rows.keeps D m s),
    fun m => (B.rows.large m).trans (len _).ge, fun m => (len _).trans_le (B.rows.small m), fun a b c => (Submodule.map_mono (B.rows.skoda a b c)).trans (Submodule.map_sup ..).le, fun m => ?_⟩,
    (into B.φ 0 ∘ₗ out B.φ ·), ?_⟩, rfl, fun n a => iSup_congr fun i => ?_⟩
  · obtain ⟨x, comm, central, keeps, onto⟩ := B.rows.axes m
    have eq (i) : L (x i) ∘ₗ into B.φ 0 = into B.φ 0 ∘ₗ x i := (ext _ (central i)).2 0
    exact ⟨(L <| x ·), fun i j => (comm i j).map L, fun i _ => (ext _ (central i)).1 _, fun i D => takes (eq i) (keeps i D), fun E a b D c =>
      (Submodule.map_mono (onto E a b D c)).trans_eq (by simp only [Submodule.map_iSup, ← Submodule.map_comp, eq])⟩
  · rintro m n x D _ ⟨v, -, rfl⟩; by_cases e : m = n <;> simp [var_into, e, -map_pow]
  have top (D) : (⨆ k : ℕ, (B.rows.row (D + k • X.A)).map (into B.φ 0)).map (induced B.φ (var F ^ i)) = (X.top B D).map (into B.φ i) := by
    rw [← Submodule.map_iSup, ← Submodule.map_comp]; exact congrArg (Submodule.map · _) (LinearMap.ext fun v => (var_into v).trans (by rw [zero_add]))
  dsimp only; split_ifs
  exacts [(Submodule.map_sup ..).trans ((congrArg₂ (· ⊔ ·) (top _) (top _)).trans (Submodule.map_sup ..).symm), top 0]

instance (priority := low) {B : Sheet S r D₁} [Variable B.φ] {N : Type} [AddCommGroup N] [h : Module B.V.R N] : Module (coneOf Θ (square w a X B) n).V.R N := h

theorem Inside.exists_embeds {Y : Lat (degrees (coarse X.degrees (w + 1)) Θ)} {B : Graded S r D₁ Y.φ} (h : Inside n a X η Y B) :
    ∃ (_ : Variable B.sheet.φ) (θ : _), ∀ A : Subring F, Embeds (H := coneOf Θ (square w a X B.sheet) n) (N := Y.N) (ψ := Y.φ) (A.map C.toRingHom) η Y.on θ := by
  obtain ⟨v, θ, comm, eq, inj⟩ := B.exists_map
  have map (n) : (graded B.sheet.φ (Chain.const Θ n (square w a X B.sheet)).cut).map θ = B.rel n a X :=
    (Submodule.map_iSup ..).trans (iSup_congr fun i => (Submodule.map_comp ..).symm.trans (congrArg₂ Submodule.map (eq i) (congrArg (ite _ _) (hi_square X B.sheet))))
  have hi := (Chain.const Θ n (square w a X B.sheet)).hi_eq
  refine ⟨v, θ, fun A => ⟨comm, inj.mono_left (times_le.2 ?_), null_mono h.hi ((map 0).ge.trans (Submodule.map_mono hi.ge)), (congrArg (fun Z => length Y.V (Y.hi ⊓ Z) Y.lo) (map n)).trans_le h.lo⟩⟩
  rintro _ ⟨x, -, rfl⟩ _ m
  refine (graded_le (φ := B.sheet.φ) (Z := .comap (induced B.sheet.φ (C x)) (graded B.sheet.φ fun _ => times B.sheet.φ .univ (⨆ D, B.rows.row D)))).2 (fun i v k => ?_) (hi.le m)
  rw [Submodule.mem_comap, C_into]; exact into_mem (mem_times (φ := B.sheet.φ) (Set.mem_univ x) (iSup_le (a := ⨆ D, B.rows.row D) (fun _ => le_iSup B.rows.row _) k))

theorem AreLetters.cone (h : AreLetters A 𝔠 x) : AreLetters (A.map C.toRingHom) (𝔠.map C.toRingHom) (C.toRingHom <| x ·) := fun g =>
  (h g).imp (⟨_, ·, rfl⟩) (.imp (⟨_, ·, rfl⟩) fun c _ ⟨a, m, e⟩ => e ▸ (c a m).map _)

theorem AreTwists.mem {Λ : Degrees K F} (h : AreTwists Λ Θ 𝔠 w) : ∀ a ∈ 𝔠.map C.toRingHom, ∃ c, a ∈ (degrees (coarse Λ w) Θ).sec c := by
  rintro _ ⟨x, m, rfl⟩; exact (h.ring x m).2.imp fun c b => ⟨0, c.zero_le, x, ⟨b, (h.ring x m).1⟩, by rw [pow_zero, one_mul]; rfl⟩

theorem Word.on_eq {Λ : Degrees K F} (W : Word G) (Y : Lat Λ) (t : Λ.IsTame A) : W.on (Y.ops t x) = W.piece A Y x Y.hi Y.lo := (W.of_eq _ (Y.pair t)).symm

theorem Word.Adds.le {Λ : Degrees K F} {Y : Lat Λ} (h : W.Adds A Y e x) (t : Λ.IsTame A) {Z} (z : Y.Between Z) : W.on (z.sub.ops t x) + W.on (z.quot.ops t x) ≤ W.on (Y.ops t x) + e := by
  simp only [W.on_eq]; rw [show z.sub.hi = Z from z.iSup_eq, add_comm]; exact h Y.between_hi z Y.between_lo z.lo z.hi

variable [Serves K F] [Algebra ℚ F] {Y : Lat (degrees (coarse ρ.cross.degrees (w + 1)) Θ)} {B : Graded S r D₁ Y.φ} (h : IsContracted 𝔠 M s ρ) (large : IsLarge w q r D₁ ρ.cross M)
  (large₀ : IsLarge w q r D₀ ρ.cross M) (twists : AreTwists ρ.cross.degrees Θ 𝔠 (w + 1)) (e0 : 0 < e) (e1 : e ≤ 1) (le : M ^ 6 ≤ q * e ^ 3)
  (inside : Inside (q ^ 6) (q ^ 6 * (w + 1)) ρ.cross η Y B) (small : e * (10 * M * bulk w q B.sheet) ≤ η)
include h large large₀ twists e0 e1 le inside small

omit inside in
theorem Word.Suits.loose [Variable B.sheet.φ] (k : W.Suits A 𝔠 w q M x ρ B.sheet D (e ^ 3)) :
    IsTightWithSymbols (A.map C.toRingHom) (big Θ w q B.sheet ρ.cross) η (C.toRingHom <| x ·) ∧ W.Adds (A.map C.toRingHom) (big Θ w q B.sheet ρ.cross) (D * η) (C.toRingHom <| x ·) := by
  have pos : 0 ≤ bulk w q B.sheet := mul_nonneg (by positivity) B.rows.pos.le
  have less {c : ℝ} (l : 1 ≤ c) : e ^ 3 * (10 * M * bulk w q B.sheet) / c ≤ η := by grw [div_le_self (by positivity) l, pow_le_of_le_one e0.le e1 three_ne_zero, small]
  obtain ⟨snug, adds⟩ := k.adds h large large₀ twists le (pow_le_one₀ e0.le e1)
  exact ⟨snug.mono (less (by simp)), fun _ _ _ a b c i j => (adds a b c i j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (less one_le_two) (W.cost_gauge_bound_nonneg.trans k.cost)))⟩

theorem Inside.adds (k : W.Suits A 𝔠 w q M x ρ B.sheet D (e ^ 3)) (tight : Y.Tight (A.map C.toRingHom) η) : W.Adds (A.map C.toRingHom) Y (9 * D * η) (C.toRingHom <| x ·) := by
  obtain ⟨_, θ, embeds⟩ := inside.exists_embeds; replace embeds := embeds A
  obtain ⟨snug, adds⟩ := k.loose h large large₀ twists e0 e1 le small
  have near {U V} (u : Y.Between U) (v : Y.Between V) := embeds.sub_mem u v snug tight k.letters.cone twists.mem (k.fits.map C.toRingHom)
  intro _ _ _ a b c i j
  have key {x y z x' y' z' c : ℝ} (a : x - x' ≤ c * (4 * η)) (b : y - y' ≤ c * (4 * η)) (d : 0 ≤ z - z') (s : x' + y' ≤ z' + D * η) (l : c ≤ D) : x + y ≤ z + 9 * D * η := by
    linarith only [a, b, d, s, mul_le_mul_of_nonneg_right l tight.nonneg]
  exact key (near a b j).2 (near b c i).2 (near a c (i.trans j)).1
    (adds (embeds.between a) (embeds.between b) (embeds.between c) (embeds.mono i) (embeds.mono j)) k.cost

theorem Inside.exists_piece [Fintype ι] [Nonempty ι] [NeZero q] {W : ι → Word G} {A : ι → Subring F} {x : ι → G → F} {ξ} (skoda : Generates Θ ρ.cross ξ) (D0 : 0 < D)
    (k : ∀ i, (W i).Suits (A i) 𝔠 w q M (x i) ρ B.sheet D (e ^ 3)) (tight : ∀ i, Y.Tight ((A i).map C.toRingHom) η) : letI a : ℕ := q ^ 6 * (w + 1)
    ∃ (B' : Sheet S r D₁) (U V : B'.Sub), B'.rows.u = q ^ 6 * B.rows.u ∧ ρ.cross.Piece B' a a 0 U V ∧
      ∀ i, |(W i).part (A i) (x i) B' U V - (W i).piece ((A i).map C.toRingHom) Y (C.toRingHom <| x i ·) Y.hi Y.lo| ≤ D * (183 * Fintype.card ι * η) + D * (4 * η) := by
  obtain ⟨_, θ, embeds⟩ := inside.exists_embeds
  obtain ⟨B', U, V, rank, piece, near⟩ := Cone.exists_piece h large large₀ twists skoda D0 e0 e1 le k ((embeds ⊥).between Y.between_hi) ((embeds ⊥).between Y.between_lo)
    ((embeds ⊥).mono Y.le)
  refine ⟨B', U, V, rank, piece, fun i => (abs_sub_le ..).trans (add_le_add ((near i).trans (by gcongr)) ?_)⟩
  obtain ⟨a, b⟩ := (embeds (A i)).sub_mem Y.between_hi Y.between_lo ((k i).loose h large large₀ twists e0 e1 le small).1 (tight i) (k i).letters.cone twists.mem ((k i).fits.map C.toRingHom) Y.le
  exact ((abs_sub_comm ..).trans (abs_of_nonneg a)).trans_le (b.trans (mul_le_mul_of_nonneg_right (k i).cost (mul_nonneg zero_le_four (tight i).nonneg)))

end FormsAsCovers.Summit.Far.Cone

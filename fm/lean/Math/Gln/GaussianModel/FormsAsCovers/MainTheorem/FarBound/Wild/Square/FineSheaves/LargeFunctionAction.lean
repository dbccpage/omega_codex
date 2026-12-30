import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.OddRowSpanning
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ValueThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.WildCokernelBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Covers.Setting

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal

local notation "𝐀" => Far.Halves.aside

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {𝔠 : Blur.ModuleRanks.Setup Ω n} [Consts (Legs 𝔠) X.self.Fn] {N k : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}
  (A : Setting E H c T k 𝓣 ε)

variable {A} (γ : 𝔖) {𝒪 : ∀ q, Set (A.Y' q).flat.Fn}

theorem Piece.into (π : A.Piece) {B low high a b q ψ} (l : c.T ≤ a) (k : c.T ≤ b) (m : ψ ∈ (A.Y' q).wideSec ↑((b - a) • (A.r q).Z + π.B q - B q)) (t) :
    (E.clock.fst.row E.Q (Piece.lat { π with B, low, high } a) t q).map ((A.S q).ρ (moveHom 𝐀 ψ)) ≤ E.clock.fst.row E.Q (π.lat b) t q := by
  let σ : A.Piece := { π with B, low, high }
  obtain e | ⟨z, h⟩ := σ.lat_cases a t q
  · exact Submodule.map_le_iff_le_comap.2 (e.trans_le bot_le)
  rw [Piece.lat_eq _ z l h, π.lat_eq z k h]
  exact Submodule.map_le_iff_le_comap.2 (π.wide q (σ.cvx z l q) (π.cvx z k q) (move_wide _ (wideSec_mono (le_of_eq (congrArg _ (by simp only [σ]; module))) m)))

theorem Piece.near_wide (π : A.Piece) (narrow : ∀ i, ∀ θ > (0 : ℝ), ∀ᶠ m in late, 𝒪 (i, m) ⊆ (A.Y' (i, m)).wideSec ↑(θ • (A.r (i, m)).Z)) (b t) :
    A.scene.T.len (V := A.V γ) (fun q => ⨆ ψ ∈ 𝒪 q, (site γ (E.clock.fst.row E.Q (π.lat (A.level b)) t q)).map (A.all γ q (moveHom 𝐀 ψ)))
      (fun q => site γ (E.clock.fst.row E.Q (π.lat (A.level b)) t q)) = 0 := by
  rw [Bridge.Limit.len, A.scene.nested.ulim]
  refine bot_unique (ultralimit_le (.of_forall fun i => le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))
  obtain ⟨θ, ⟨-, small⟩, θ0⟩ := (((π.based (W := ∅) t).2 b i ε p).and eventually_mem_nhdsWithin).exists
  refine (ultralimit_mono ((narrow i θ θ0).mono fun m sub => (Rk.mono_left (iSup₂_le fun ψ j => ?_)).trans (Rk_site γ ..).le)).trans small
  exact fun _ x => π.into (low := π.low) (high := π.high) (A.le_level b) ((A.le_level b).trans (le_add_of_nonneg_right θ0.le)) (by simpa using sub j) t x

theorem const_wide (Y : X.Over) (x) : emb Y.flat.C Y.flat.Fn x ∈ Y.wideSec 0 := let ⟨_, m, e⟩ := emb_const_mem_sections (Y := Y.flat) x; e ▸ fn_mem_wideSec m

theorem isStable_pieces {ι J : Type} [Fintype ι] [Fintype J] (π : ι → A.Piece) (t : ι → ℚ) (b) 
    (narrow : ∀ i, ∀ θ > (0 : ℝ), ∀ᶠ m in late, 𝒪 (i, m) ⊆ (A.Y' (i, m)).wideSec ↑(θ • (A.r (i, m)).Z)) :
    Far.Fine.IsStable (V := A.V γ) (fun q => (A.Y' q).flat.C) A.scene.T (A.all γ) 𝒪 fun q => .pi .univ fun _ : J => site γ (⨆ i, E.clock.fst.row E.Q ((π i).lat (A.level b)) (t i) q) := by
  refine ⟨fun q x ξ m o _ => ?_, bot_unique ((ultralimit_mono₂ fun q => ?_).trans ((ultralimit_sum ..).trans (Finset.sum_eq_zero (s := .univ) fun (_ : J) _ => (ultralimit_sum ..).trans
    (Finset.sum_eq_zero (s := .univ) fun i _ => (π i).near_wide γ narrow b (t i)))).le)⟩
  · refine (iSup_le fun i => le_trans ?_ (Submodule.comap_mono (le_iSup _ i)) : ⨆ i, E.clock.fst.row E.Q ((π i).lat (A.level b)) (t i) q ≤
      (⨆ i, E.clock.fst.row E.Q ((π i).lat (A.level b)) (t i) q).comap ((A.S q).ρ (moveHom 𝐀 (emb _ _ x)))) (m o trivial)
    exact Submodule.map_le_iff_le_comap.1 ((π i).into (low := (π i).low) (high := (π i).high) (A.le_level b) (A.le_level b) (by simpa using const_wide _ x) _)
  refine (Gauge.mono_left _ (X' := .pi .univ fun _ : J => ⨆ i, ⨆ ψ ∈ 𝒪 q, (site γ (E.clock.fst.row E.Q ((π i).lat (A.level b)) (t i) q)).map (A.all γ q (moveHom 𝐀 ψ)))
    (iSup₂_le fun ψ i => ?_)).trans ((Gauge.pi ..).trans_le (Finset.sum_le_sum fun _ _ => (Gauge.iSup_le_sum ..).trans
      (Finset.sum_le_sum fun i _ => Gauge.anti_right _ ((site γ).monotone (le_iSup (fun i => E.clock.fst.row E.Q ((π i).lat (A.level b)) (t i) q) i)))))
  rintro _ ⟨ξ, m, rfl⟩ o _
  exact ((Submodule.map_iSup ..).trans_le (iSup_mono fun _ => le_iSup₂_of_le ψ i le_rfl)) ⟨ξ o, ((site γ).map_iSup _).le (m o trivial), rfl⟩

theorem commute_aside (q ψ x) : Commute ((action γ (runs E) third (A.S · |>.ρ)).act q x) (A.all γ q (moveHom 𝐀 ψ)) :=
  (Laurent.Apart.commute ⟨_, lies_move (TestsBoundedBy.even.trans third) (Nominal.lies (Diagonal.PartialClassEmbedding.groundFn _ x)), (lies_move Far.Halves.aside (Nominal.lies ψ)).mono (by
    rintro _ ⟨t, -, rfl⟩ ⟨s, -, e⟩
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
    on_goal 1 => obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
    all_goals simp [third] at e)⟩).map (A.all γ q)

variable (A) in
abbrev fixed (t : ℝ) (b : E.β) (q : E.I × ℕ) : Deg H := (A.r q).row t (A.level b) + A.extra b q

theorem commute_values (q ψ x) : Commute (onValues E.S (fun q => (A.Y' q).flat.Cᵐᵒᵖ) (A.V γ) q x) (A.all γ q (moveHom 𝐀 ψ)) := by
  rw [A.onValues_eq]; exact commute_aside γ q ψ x

theorem thick_image (a b) (ψ : ∀ q, (A.Y' q).flat.Fn) (l : ∀ t q, (site γ (A.rowAt t a q)).map (A.all γ q (moveHom 𝐀 (ψ q))) ≤ site γ (A.rowAt t b q)) :
    letI L := (A.exists_lattices γ b).choose_spec.2.choose; (L.ambient E.free.holds).IsThick A.scene.T.G 𝔠.Y {0} (c.thickness d k 𝔠.M.X.tower.v).toNNReal
      fun t => L.action.sub fun q => (site γ (A.rowAt t a q)).map (A.all γ q (moveHom 𝐀 (ψ q))) := by
  have := 𝔠.M.X.tower.v_pos; have := c.m0; have := c.m'0; have := c.K0
  generalize (A.exists_lattices γ b).choose_spec.2.choose = L
  revert L
  rw [A.onValues_eq]
  exact fun L => IsThick.ambient L E.free.holds (IsThick.sum (α' := action γ (runs E) third (A.S · |>.ρ))
    (fun _ : Unit => A.thick_piece γ (A.wholeAt a) (A.mem a) (Finset.mem_singleton_self 0)) (fun _ q => A.all γ q (moveHom 𝐀 (ψ q)))
    (fun _ q s => DFunLike.congr_fun (commute_aside γ q (ψ q) s).eq.symm) rfl (fun t q => .of_eq (by rw [iSup_const, show t - (A.wholeAt a).s = t from sub_zero t]))
    (by rw [Numbers.thickness]; exact mul_le_mul_of_nonneg_right (by simp) (by positivity))) l

theorem into_row {a b τ q ψ} (m : ψ ∈ (A.Y' q).wideSec ↑(A.fixed τ b q - A.fixed τ a q)) (t) : (A.rowAt t a q).map ((A.S q).ρ (moveHom 𝐀 ψ)) ≤ A.rowAt t b q :=
  (A.wholeAt b).into (low := (A.wholeAt a).low) (high := (A.wholeAt a).high) (A.le_level a) (A.le_level b)
    (wideSec_mono (le_of_eq (congrArg Subtype.val (by simp only [Setting.whole, fixed]; module))) m) t

theorem lat_fixed {τ : ℚ} (τ0 : 0 ≤ τ) (x) {q} (l : A.IsLargeIndexLevel q) : (A.wholeAt x).lat (A.level x) ((τ : ℝ) • E.Q A.j₀) q = (A.S q).Γ (A.fixed τ x q) := by
  rw [A.eqQ q, ← Submodule.coe_smul, (A.wholeAt x).lattice_eq_of_convex ((A.r q).cQ.smul (Rat.cast_nonneg.2 τ0)) (A.le_level x) l]
  exact congrArg (A.S q).Γ (by simp only [Setting.whole, fixed]; module)

theorem fixed_le {τ : ℚ} (τ0 : 0 ≤ τ) (x q) : (A.wholeAt x).lat (A.level x) ((τ : ℝ) • E.Q A.j₀) q ≤ A.rowAt τ x q := by
  by_cases l : A.IsLargeIndexLevel q
  · have cv := (A.r q).cQ.smul (Rat.cast_nonneg.2 τ0)
    rw [A.eqQ q, ← Submodule.coe_smul, (A.wholeAt x).lattice_eq_of_convex cv (A.le_level x) l, rowAt, (A.wholeAt x).lat_eq τ0 (A.le_level x) l]
    exact ((A.S q).free.grows (cv.add (Covers.cvx ((A.wholeAt x).ample (A.le_level x) q))) ((A.wholeAt x).cvx τ0 (A.le_level x) q)
      (add_le_add_left (smul_le_smul_of_nonneg_left (A.le_hodge l) (Rat.cast_nonneg (K := ℝ) |>.2 τ0)) _)).1
  exact iSup_le (l · |>.elim)

variable (A) in
structure IsStout (a b : E.β) (j : Bool) (τ θ : ℝ) (r s : NNReal) (q : E.I × ℕ) : Prop where
  pos : 0 < θ
  step : Cvx (A.fixed τ b q - A.fixed τ a q)
  win : InConvexDegreeRange (c.T / 4) (A.g q).u (c.K + 2) (A.g q).p (A.fixed τ a q - θ • (A.g q).u)
  kernels : Kernels (A.M q j) (A.fixed τ a q - θ • (A.g q).u + (A.g q).h) (A.fixed τ b q - A.fixed τ a q + (2 * θ) • (A.g q).u) r
  jump : dim (A.M q j) (A.fixed τ b q + (A.g q).h) ≤ dim (A.M q j) (A.fixed τ a q - θ • (A.g q).u + (A.g q).h) + r
  size : dim (A.M q j) (A.fixed τ a q - θ • (A.g q).u + (A.g q).h) ≤ s

set_option maxHeartbeats 400000 in
theorem IsStout.coker_le {a j θ r s q ψ} {b : E.window} {τ : ℚ} {δ : NNReal} (h : A.IsStout a b j τ θ r s q) (thin : (A.S q).IsThin) (τ0 : 0 ≤ τ) (inside : Level.Good c τ (A.level b))
    (late : A.IsLargeIndexLevel q) (m : ψ ∈ (A.Y' q).wideSec ↑(A.fixed τ b q - A.fixed τ a q)) (large : 1 - δ ≤ ‖ψ‖) :
    Rk ((A.wholeAt b).lat (A.level b) ((τ : ℝ) • E.Q A.j₀) q) (A.subAt j τ b q ⊔ (A.rowAt τ a q).map ((A.S q).ρ (moveHom 𝐀 ψ))) ≤ ↑(2 * r + 3 * c.η.toNNReal) + δ * s := by
  have key := thin j h.win ((A.g q).ample.smul h.pos) h.step (by convert (A.g q).ample.smul h.pos using 1; module) h.kernels (ψ := moveHom 𝐀 ψ) (move_wide 𝐀 m)
  have zero : A.extra b = 0 := (A.aside b).resolve_right (·.1 b.2)
  have near : Rk ((A.S q).Ker j (A.fixed τ b q)) (A.subAt j τ b q) ≤ 2 * .ofReal c.η := by
    rw [fixed, zero, Pi.zero_apply, add_zero, show A.subAt j τ b q = A.sub j τ (A.level b) q from iSup_congr fun i => by rw [pieceAt, A.shifted_eq _ _ zero]]
    exact A.ker_near inside j late
  rw [norm_hom] at key
  rw [lat_fixed τ0 b late]
  refine ((Rk.triangle ..).trans (add_le_add (key.trans (add_le_add_left (ENNReal.ofReal_le_coe (b := 2 * r + δ * s) |>.2 ?_) _)) ((Rk.sup_sup ..).trans (add_le_add near
    (Rk.eq_zero (Submodule.map_mono ((lat_fixed τ0 a late).ge.trans (fixed_le τ0 a q)))).le)))).trans_eq (by push_cast [ENNReal.ofReal]; ring)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith only [h.jump, mul_le_mul_of_nonneg_left h.size δ.coe_nonneg, mul_le_mul_of_nonneg_left large (dim_nonneg (M := A.M q j) (a := A.fixed τ a q - θ • (A.g q).u + (A.g q).h))]

theorem isStable_piece {J : Type} [Fintype J] (π : A.Piece) (t b) (narrow : ∀ i, ∀ θ > (0 : ℝ), ∀ᶠ m in late, 𝒪 (i, m) ⊆ (A.Y' (i, m)).wideSec ↑(θ • (A.r (i, m)).Z)) :
    Far.Fine.IsStable (V := A.V γ) (fun q => (A.Y' q).flat.C) A.scene.T (A.all γ) 𝒪 fun q => .pi .univ fun _ : J => site γ (E.clock.fst.row E.Q (π.lat (A.level b)) t q) := by
  simpa only [iSup_const] using isStable_pieces (J := J) γ (fun _ : Unit => π) (fun _ => t) b narrow

end FormsAsCovers.Summit.Robustness.Covers.Setting

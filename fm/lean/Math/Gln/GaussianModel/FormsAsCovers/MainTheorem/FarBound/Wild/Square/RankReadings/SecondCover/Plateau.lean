import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.RayCover

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite GaussianFoundations.Galois
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open Middle (Legs)
open Diagonal (flatGroundFieldEmbedding)
open Robustness.Inner (Slight)
open Summit.Products.Rough (HasLengths)
open scoped ENNReal Grand.Volume NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k K : ℕ} {far : Bool} {E : Middle.Scene 𝔠 X N far} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε κ δ a x y : ℝ}

namespace RayWindowData
open Setting
variable {A : Setting E H c T k 𝓣 ε} {V : RayWindowData κ A} {j : Bool} {ξ : A.Twists}

theorem steady (z : 0 < δ) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ q in E.T.𝒰, ∀ D, letI C := V.covers j ξ q; C.InNefDegreeRange 0 (K + 3) D → Rk (C.Γ.row (D + θ • C.q)) (C.Γ.row D) ≤ .ofReal δ := by
  filter_upwards [((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c.m * κ * (2 * (K + 3 + 1 + 1) + 1) ^ d)).eventually_le_const (u := δ) (by simpa), Ioc_mem_nhdsGT one_pos] with θ l m
  filter_upwards [V.vol] with q vol D w
  replace w := (Level.mem_interval_twist sectionSites (win w) le_rfl).cvx
  have le := ((A.S q).grows sectionSites (V.W q) vol w.1 w.2 (by positivity)).2 θ ⟨m.1.le, by linarith [m.2, K.cast_nonneg (α := ℝ)]⟩ ((V.cp q).smul m.1.le) ((V.le q).smul m.1.le).congr
  have fin (D Z) : Rk (((A.S q).lattice sectionSites).row D) Z ≠ ∞ := ((A.S q).finite _).ne_top Z
  have eq {D} (x : Cvx D) := ((A.S q).upper_eq ((V.W q).cvx x)).trans ((A.S q).lattice_eq sectionSites ((V.W q).cvx x)).symm
  dsimp only [id] at le l
  have sub (D) : ((A.S q).lattice sectionSites).row D ≤ ((A.S q).lattice sectionSites).row (D + θ • V.p q) := gen_mono fun x => by simpa using mul_nonneg m.1.le ((V.large q).nonneg x)
  rw [← Rk.add_of_le (sub _) bot_le, ENNReal.toReal_add (fin _ _) (fin _ _)] at le
  exact ((Rk_site freeCoverPerm ..).trans (congrArg₂ _ ((congrArg (A.S q).upper.row (add_right_comm ..)).trans (eq (w.1.add ((V.cp q).smul m.1.le)))) (eq w.1))).trans_le
    ((ENNReal.le_ofReal_iff_toReal_le (fin _ _) z.le).2 (by linarith only [le, l]))

set_option maxHeartbeats 800000 in
variable (X K) in
theorem eventually_fits [NeZero d] (z : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} (V : RayWindowData κ A),
    c.η ≤ η → cost d 1 * c.s ≤ 1 → cost d 1 * (cost d 1 * c.s) ≤ 1 → K + d + 5 ≤ c.K → ∀ j ξ q, (V.covers j ξ q).Fits K δ := by
  filter_upwards [Level.eventually_true K X z, Inner.eventually_fits X K z] with η wide h _ _ _ c _ _ _ H _ E A V small one two far j ξ q
  have d0 := d.cast_nonneg (α := ℝ)
  refine fits_narrow (w := V.W q) (V.ample q) (V.large q).nonneg (V.edge q) (V.le q) (wide (A.S q).toLevel sectionSites freeCoverPerm j (V.W q) (ξ q) small one far) far ?_
  obtain ⟨_, k⟩ := (eventually_complex X).exists
  obtain ⟨F, k⟩ := k (A.S q).toLevel sectionSites j
  obtain ⟨_, u, v, near⟩ := k.span
  have twist : In 1 (A.g q).p (ξ q).1 := .of (ξ q).2.1 (ξ q).2.2.congr
  have pos := (Transport.cost_twist_constant_pos d 1).le
  refine h (narrow (twistCover ((A.S q).cover sectionSites j (V.W q)) _) ..) ((FormsAsCovers.Shear.tw _ _ (ξ q).1).obj F) ((GrMod.twistF _ _ _).map u ≫ (Inner.nonempty_shift ((A.S q).finite _) _ _).some.inv)
    ((GrMod.twistF _ _ _).map v ≫ (Rate.Fast.rows_tw 0 _ F).some.inv) ((Transport.size_le (A := X.self.all.rich H) ((A.g q).ap _).nef (In.of (K := 1) (V.cp q) (V.le q).congr) _).trans
      ((mul_le_mul_of_nonneg_left ((Transport.size_tw (A := X.self.all.rich H) ((A.g q).ap _).nef twist F).trans (mul_le_mul_of_nonneg_left k.size pos)) pos).trans two)) (fun D m => ?_) fun D m => ?_
  · exact ((Summit.Products.Rough.irreg_twist F ..).trans (k.regular ((In.add (dom m (by positivity)) twist).mono (A.g q).cp (by nlinarith only [far, d0, c.K0])))).trans_le (c.η0.le.trans small)
  have iso {M B C : GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces ((A.S q).cover sectionSites j (V.W q)).Fᵐᵒᵖ)} (f : M ⟶ B) (e : C ≅ B) : isoError ((f ≫ e.inv).app D) ≤ isoError (f.app D) :=
    (isoError_comp_le (f.app D) (e.inv.app D)).trans_eq (by rw [isoError_of_isIso (e.inv.app D), add_zero])
  exact (add_le_add (iso ..) (iso ..)).trans ((near _ ((V.W q).cvx (m.cvx.1.add (ξ q).2.1))
    (((win (V := V) (j := j) (ξ := ξ) ⟨m.1, m.2⟩).cvx.2.add (ξ q).2.2).add ((A.g q).cp.smul (sub_nonneg.2 far))).congr).trans small)

set_option maxHeartbeats 800000 in
variable (X K) in
theorem eventually_inner [NeZero d] (z : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, ∀ {N far k c T 𝓣 ε H κ} {E : Middle.Scene 𝔠 X N far} {A : Setting E H c T k 𝓣 ε} (V : RayWindowData κ A) {j a},
    Inner.IsInner (K + 1) (δ / 3) a E.T.𝒰 (A.cover V.window j) → V.IsEven j (δ / 3) → δ ≤ 8⁻¹ → c.η ≤ η → cost d 1 * c.s ≤ 1 → cost d 1 * (cost d 1 * c.s) ≤ 1 → K + d + 6 ≤ c.K →
      ∀ ξ, Inner.IsInner K δ a E.T.𝒰 (V.covers j ξ) ∧ Inner.IsCover E.T.𝒰 (A.covers V.window j ξ) K (δ / 3) := by
  obtain ⟨Λ, _, grows⟩ := exists_grows X K
  have l : δ / 3 / (Λ + 1) ≤ δ := (div_le_self (by positivity) (by linarith)).trans (by linarith)
  have p : 0 < δ / 3 / (Λ + 1) := by positivity
  filter_upwards [Level.eventually_true K X (div_pos z three_pos), eventually_fits (𝔠 := 𝔠) X K z, eventually_fits (𝔠 := 𝔠) X (K + 1) p]
    with η wide fits fine _ _ _ c _ _ _ H _ E A V j a inner even tiny small one two far ξ
  have d0 := d.cast_nonneg (α := ℝ)
  replace inner := isInner_true inner (fun q => wide (A.S q).toLevel sectionSites freeCoverPerm j (V.window q) (ξ q) small one (by linarith only [far])) (by linarith only [far, d0])
  have a0 := inner.nonneg; have a1 := inner.le
  have old : Slight E.T.𝒰 (V.covers j ξ) fun q => -(V.window q).e.1 := slight inner.edge
  have edge : Slight E.T.𝒰 (V.covers j ξ) fun q => -(V.W q).e.1 := old.le fun _ => neg_le_neg (le_add_of_nonneg_right V.rest.2)
  refine ⟨⟨⟨z, .of_forall (fits V small one two (by linarith only [far]) j ξ), edge, steady z⟩, a0, by linarith only [a1, z], tiny, ?_⟩, inner.toIsCover⟩
  filter_upwards [inner.flat, grows (C := V.covers j ξ) ⟨p, .of_forall (fine V small one two (by push_cast; linarith only [far]) j ξ), edge, steady p⟩ 
    (fun q => ⟨(V.window q).e_nef, ((V.edge q).add V.rest.1).congr (b := V.p q - _)⟩) old]
    with q flat grows D m u mu v mv
  have lo {u} (m : u ∈ Set.Icc (a / 2) (3 * a)) : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [m.1, a0], by linarith only [m.2, a1, tiny]⟩
  let C := A.covers V.window j ξ q
  have fin (Z) : Rk (C.Γ.row D) Z ≠ ∞ := C.finite.ne_top Z
  have first : (V.covers j ξ q).image D u ≤ C.image D u := ENNReal.toReal_mono (fin _) (Rk.anti_right (rows_mono C C.Rel
    (add_le_add le_rfl (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right V.rest.2) (lo mu).1))))
  have w : C.InNefDegreeRange 0 K D := ⟨(win m).1, (win m).2⟩
  have range := (Level.mem_interval_twist sectionSites (w.shift (lo mv).1) (k' := c.K - 1) (by linarith only [far, d0, (lo mv).2])).cvx
  have kernel : Rk (C.Γ.row (D + v • C.e) ⊓ C.Rel.row (D + v • (C.e + V.R))) (C.Rel.row (D + v • C.e)) ≤ .ofReal (δ / 3) := le_of_eq_of_le
    ((Rk_site freeCoverPerm ((A.S q).upper.row (D + v • C.e + (ξ q).1) ⊓ ((A.S q).lower j).row (D + v • (C.e + V.R) + (ξ q).1)) (((A.S q).lower j).row (D + v • C.e + (ξ q).1))).trans
      (by rw [smul_add, ← add_assoc, add_right_comm _ (v • V.R)])) (even.le (lo mv) range.1 range.2)
  have last := ENNReal.toReal_mono (by finiteness [fin (C.Rel.row (D + v • (C.e + V.R)))]) ((image_le_add (C.Γ.row D) ..).trans (add_le_add le_rfl (add_le_add (grows D v (lo mv) m) kernel)))
  rw [mul_div_cancel₀ _ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at last
  linarith only [first, flat w u mu v mv, show C.image D v ≤ (V.covers j ξ q).image D v + _ from last]

end RayWindowData

end FormsAsCovers.Summit.Robustness.Covers

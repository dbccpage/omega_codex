import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.GeneratedLattice

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology PartialClassEmbedding PartialClassEmbedding.Test LatticeTranslates Tests.Filtration
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {h : (convex P).Convex} {A : Native X} (L : A.Limit) {Z Γ : Deg h → A.Sub} {T : Test (X.self.all.axes h)} {b c n N : ℕ}
  {δ x : ℝ} {η : ℝ≥0}

local notation "𝐡" => Tests.Space.polar h

namespace Native.Limit

abbrev hull (U : A.Sub) : (P → ℝ) → L.host.Sub := spanned X.self.wide L.w (L.lim U)

variable {U V : A.Sub} {D : P → ℝ}

theorem hull_mono (l : U ≤ V) : L.hull U D ≤ L.hull V D := iSup₂_mono fun _ _ => Submodule.map_mono (L.mono l)

theorem map_hull {π : Module.End A.R A.N} {f : Module.End L.R L.N} (comm : ∀ s, Commute f (L.w s)) (e : ∀ Z, (L.lim Z).map f = L.lim (Z.map π)) : (L.hull U D).map f = L.hull (U.map π) D := by
  simp only [hull, spanned, Submodule.map_iSup, ← e, ← Submodule.map_comp]; exact biSup_congr fun s _ => congrArg (Submodule.map · _) (comm s)

theorem hull_eq (a : Deg h) : L.hull U a = gen (X.self.wide.deg h) (IsAction.of (sec := fun g : Deg h => X.self.wide.sec g) L.w).hom (L.lim U) 0 a :=
  (spanned_le fun s m _ k => IsAction.hom_of (.of (sec := fun g : Deg h => X.self.wide.sec g) L.w) (g := a) m ▸ mem_gen (by rw [sub_zero]; exact of_mem ..) k).antisymm <|
    gen_le fun x m v k => by rw [sub_zero] at m; rw [IsAction.hom_eq _ m]; exact mem_spanned (value_mem m) k

theorem hull_growth {a : Deg h} (pos : 0 < δ) (small : 2 * d * δ ≤ 1) (above : IsConvex (a - 𝐡).1) :
    𝔤 (L.hull U (a + δ • h.1)) ⊥ ≤ .ofReal (1 + 2 * d * δ) * 𝔤 (L.hull U a) ⊥ := by
  rw [L.hull_eq a, show L.hull U (a + δ • h.1) = _ from L.hull_eq (a + δ • 𝐡)]; exact gen_growth (X.self.wide.rich h) pos small (by rwa [sub_zero])

variable (big : X.IsBig h) (k : A.Lattice Z)
include big k

theorem hull_le_plus (g a : Deg h) : L.hull (Z g) a ≤ plus (L.lim <| Z ·) (a + g) := spanned_le fun s m v o =>
  (IsAction.keeps _).1 ((L.isLimit k).keeps_wide big) s (show _ ∈ X.self.wide.sec ↑(a + g - g) by rwa [add_sub_cancel_right]) v ((L.isLimit k).le_plus big g o)

theorem hull_le (g a : Deg h) (pos : 0 < δ) : L.hull (Z g) a ≤ (𝔤).closure (L.lim (Z (a + g + δ • 𝐡))) := (L.hull_le_plus big k g a).trans (plus_le _ _ pos)

omit big in
theorem le_hull (fair : IsNearlyRegularLattice (X.self.all.axes h) (A.action h).hom N Z η) (l : n + d ≤ N) : 𝔤 (L.lim (Z (n • 𝐡 + d • 𝐡))) (L.hull (Z (d • 𝐡)) (n • h.1)) ≤ (d + 2) ^ n * η := by
  refine gauge_spans (M := fun n => L.lim (Z (n • 𝐡 + d • 𝐡))) (N := fun n => L.hull (Z (d • 𝐡)) (n • h.1)) (fun i => L.w (mk₃ fun _ => X.self.fn (X.self.all.value ((X.self.all.axes h).x i))))
    ((Gauge.eq_zero _ fun v m => by simpa using mem_spanned (w := L.w) (X.self.wide.one le_rfl) m).trans_le bot_le)
    (fun n i => Submodule.map_le_iff_le_comap.2 (spanned_keeps ?_)) fun j o => ?_
  · rw [succ_nsmul, add_sub_cancel_left]; exact Model.Over.steady_mem (value_mem ((X.self.all.axes h).mem i))
  have e := (L.gauge ..).trans (fair.spans (n := j + d) k.keeps (by lia) (by lia))
  rw [← Finset.sup_univ_eq_iSup, Finset.apply_sup_eq_sup_comp L.lim L.sup L.bot, Finset.sup_univ_eq_iSup] at e
  simpa only [L.map, ← add_smul, add_right_comm j d, Function.comp_apply, IsAction.hom_eq _ ((X.self.all.axes h).mem _)] using! e

theorem has_plus (keeps : ∀ D, L.Keeps (Z D)) (plain : T.IsPlain) (test : T.Has (A.action h).hom (after d 3 b) Z η x) (pos : 0 < δ) (margin : ∀ n ≤ next d b, 𝔤 (Z (n • 𝐡 + δ • 𝐡)) (Z (n • 𝐡)) ≤ η) :
    T.Has ((IsAction.of L.w).res (termMap X h)).hom b (plus (L.lim <| Z ·)) (next d b * (after d 2 b * (after d 3 b * η) + η)) x :=
  (IsAction.of L.w).transfer big plain ((L.isLimit k).keeps_wide big) (proper_constantSectionMap X h) (proper_term X h) <| (L.tends.has plain k (keeps · _ le_rfl) test).near fun n l =>
    ⟨(Gauge.eq_zero _ ((L.isLimit k).le_plus big _)).trans_le bot_le, by grw [plus_le _ _ pos, Gauge.closure_left, L.gauge]; exact margin n l⟩

end Native.Limit

end FormsAsCovers.Summit.Diagonal

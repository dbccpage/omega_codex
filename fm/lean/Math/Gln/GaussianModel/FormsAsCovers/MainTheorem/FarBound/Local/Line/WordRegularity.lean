import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.FrameRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Cells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.KernelLength

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Tests.Filtration Robustness.Ranks GaussianFoundations.Laurent
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Diagonal (secs)
open Transport.Frame (rowModuleFunctor)

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [Ring R] [BigLength R]
  (𝔸 : Axes 𝒜 r) (M : GrMod 𝒜 (Spaces R))

abbrev kosRank (a b : G) : ℝ := matRank M a b fun U T => (Koszul.coef 𝔸.cen U T).1

open FormsAsCovers.Sheaf in
theorem kos_eq_block (N : GrMod 𝒜 (ModuleCat.{0} R)) (a b) : kos 𝔸 N a b = Summit.Model.block N (fun _ => a) (fun _ => b) fun U T => (Koszul.coef 𝔸.cen U T).1 :=
  LinearMap.ext fun v => funext fun U => by
    rw [kos_apply, Summit.Model.block_apply]
    simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ((Fintype.sum_eq_single (U.erase i) fun T n => by simp [n, n.symm]).trans (by simp [-zsmul_eq_mul])).symm

open Robustness.Hodge FormsAsCovers.Sheaf in
theorem flaw_le_of_kosRank {c η} (l : ∀ p < r + 2, ∀ b, b = c + p • 𝔸.h → 2 ^ (r + 1) * len (M.obj b) ≤ kosRank 𝔸 M b (b + 𝔸.h) + kosRank 𝔸 M (b - 𝔸.h) b + η) :
    Robustness.Ranks.koszulHomologyLength₃ 𝔸 M c ≤ (r + 2) * η := by
  rw [← ENNReal.toReal_ofReal Robustness.Ranks.koszulHomologyLength_nonneg₂, koszulHomologyLength_eq_sum_homology, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (koszulHomologyLength_eq_sum_homology 𝔸 M c ▸ ENNReal.ofReal_ne_top))]
  refine (sum_le_card_nsmul _ _ η fun p m => ?_).trans (by simp)
  replace l := l p (mem_range.1 m) _ rfl
  generalize c + p • 𝔸.h = b at l ⊢
  let N := (rowModuleFunctor R 𝒜).obj M
  have block := kos_eq_block 𝔸 N
  let T := ShortComplex.moduleCatMk (kos 𝔸 N (b - 𝔸.h) b) (kos 𝔸 N b (b + 𝔸.h)) <| LinearMap.ext fun v => funext fun U => by
    have := delta_delta (𝔸 := 𝔸) (sub_add_cancel (#U - 1 : ℤ) 1) (sub_add_cancel ..) (sub_add_cancel b _) rfl (part N _ _ v)
    rw [delta_part (sub_add_cancel ..) (sub_add_cancel ..), delta_part (sub_add_cancel ..) rfl] at this
    exact congrFun this ⟨U, rfl⟩
  have le : homol 𝔸 N p b ≤ elen T.homology := by
    rw [Robustness.Hodge.elength_homology]
    refine (QuaternionForms.Gauge.mono _ (fun v z => ?_) ?_).trans (QuaternionForms.Gauge.map_le _ (f := part (r := r) N p b) ..)
    · let w : KoszulIndex r → N.obj b := fun U => if h : (#U : ℤ) = p then v ⟨U, h⟩ else 0
      have back : part N p b w = v := funext fun U => dite_eq_left U.2
      refine ⟨w, funext fun U => (congrFun (delta_part (𝔸 := 𝔸) (sub_add_cancel (#U : ℤ) 1) rfl w) ⟨U, rfl⟩).symm.trans (congrFun (g := (0 : Idx r #U → N.obj (b + 𝔸.h))) ?_ _), back⟩
      generalize (#U : ℤ) = q
      obtain ⟨o, rfl⟩ : ∃ o, o + 1 = q := ⟨_, sub_add_cancel ..⟩
      rw [add_sub_cancel_right]
      obtain rfl | n := eq_or_ne o p
      · rwa [back]
      rw [show part N o b w = 0 from funext fun U => dite_eq_right (U.2.trans_ne n), map_zero]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, delta_part (sub_add_cancel ..) (sub_add_cancel ..) v⟩
  have e := RamanujanBound.imageLength_add_elen_homology T
  have rank a b : erank (ModuleCat.ofHom (kos 𝔸 N a b)) = .ofReal (kosRank 𝔸 M a b) := block a b ▸ erank_block ..
  rw [show erank T.f = _ from rank .., show erank T.g = _ from rank ..,
    ← objectLength_congr (Y := T.X₂) (((GenericFibreTheory.Rational.isFinite R).ι ⋙ Frame.points R).mapBiproduct (fun _ : KoszulIndex r => M.obj b) ≪≫ ModuleCat.biproductIsoPi _)] at e
  replace e := (add_le_add (add_le_add le_rfl le) le_rfl).trans_eq (e.trans (Frame.length_points_obj _))
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_right le_add_self).trans e)
  replace e := ENNReal.toReal_mono ENNReal.ofReal_ne_top e
  simp [ENNReal.toReal_add, fin, matRank] at e
  simp only [kosRank, matRank] at l; linarith

variable {M} {σ : Type} [Monoid σ]

def Corner.ends (E : Corner M) (e : ∀ a, σ →* End (M.obj a)) (act : ∀ m a b, ∀ x ∈ 𝒜 (b - a), M.act a b x ≫ e b m = e a m ≫ M.act a b x)
    (comm : ∀ m a, E.e a ≫ e a m = e a m ≫ E.e a) : {f : σ →* End E.mod // ∀ m a, GrMod.Hom.app (f m) a ≫ E.incl.app a = E.incl.app a ≫ e a m} := by
  let f m := E.lift (E.incl ≫ GrMod.homMk (e · m) (act m)) fun a => (Category.assoc ..).trans ((_ ≫= (comm m a).symm).trans (E.incl_e_assoc ..))
  have k m a : (f m).app a ≫ E.incl.app a = E.incl.app a ≫ e a m := E.lift_incl ..
  exact ⟨⟨⟨f, GrMod.hom_ext fun a => (cancel_mono (E.incl.app a)).1 (by simp [k])⟩,
    fun _ _ => GrMod.hom_ext fun a => (cancel_mono (E.incl.app a)).1 (by simp [k, reassoc_of% k])⟩, k⟩

end

variable {P V K Φ N : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {g : Deg H}

theorem coef_value {P A B : Type} [Ring A] [Ring B] {S : Tests.Space P} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex} (f : A →+* B) (𝔸 : Axes (F.deg H) d)
    (y : _ → Subring.center B) (h : ∀ i, (y i).1 = f (F.value (𝔸.x i))) (U T) : (Koszul.coef y U T).1 = f (F.value (Koszul.coef 𝔸.cen U T).1) := by
  have key {A : Type} [Ring A] (f : A →+* B) (x : Fin (d + 1) → Subring.center A) (h : ∀ i, (y i).1 = f (x i)) : (Koszul.coef y U T).1 = f (Koszul.coef x U T).1 := by
    simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum]; exact sum_congr rfl fun i _ => by split <;> simp [h]
  exact key (f.comp F.value) 𝔸.cen h

theorem SecMod.ground_act {R : Type} [Ring R] [BigLength R] (M : SecMod R X H) {a b x} (m : x ∈ X.self.all.deg H (b - a)) :
    M.ground.act a b x = M.act a b (X.self.fn (X.self.all.value x)) := GrMod.mk'_act m

theorem exists_central_unit_mem_secs {D s} (m : s ∈ secs X D) (n : s ≠ 0) : ∃ z ∈ secs X D, IsUnit z ∧ ∀ t, Commute z t := by
  obtain z | ⟨U, c, l, -⟩ := Diagonal.mem_sections_iff_termwise.1 m
  · exact (n (norm_eq_zero.1 (by rw [← (Diagonal.termwise X).rank_map, z, norm_zero]))).elim
  obtain ⟨z, k, u, cen⟩ := Summit.Free.exists_scalar X.self c
  exact ⟨_, Diagonal.sections_mono₂ l (Diagonal.PartialClassEmbedding.fn_mem k), u.map _, (UltraPower.mk_surjective _).forall.2 fun t => (cen t).map X.self.fn⟩

variable (X H) in
abbrev sectionsOfDegree (a : Deg H) : AddSubgroup X.self.Fn := secs X a.1

variable (n deg g) in
structure Ray (F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)) extends Late (sectionsOfDegree X H) deg F where
  row : ℤ → V
  nonneg : 0 ≤ g.1
  deg_row {j : ℤ} : |j| ≤ n → deg (row j) = j • g
  high : deg top = (n : ℤ) • g
  lies ⦃v w : V⦄ (s : Subring.center X.self.Fn) : s.1 ∈ sectionsOfDegree X H (deg w - deg v) → Lies F.S (F.act v w s)
  x : Fin (d + 1) → Subring.center X.self.Ring
  mem (i) : (x i).1 ∈ X.self.all.sec g
  exact {j : ℤ} : |j| < n → IsExactAt F (⟨_, Diagonal.PartialClassEmbedding.fn_central <| x ·⟩) (row (j - 1)) (row j) (row (j + 1))

namespace Ray
variable {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n deg g F) {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱} (h : IsWord F φ W) {i j : ℤ} {a b : Deg H}

def mod : SecMod 𝒱.R X H where
  obj a := spaceOf (h.pair ρ.toLate a)
  act _ _ s := onPairs _ _ (translate 𝒱 N _ s)
  one a := onPairs_id (h.sends _ ((sub_self a).symm ▸ ρ.one)) fun v _ => by rw [RingHom.map_one, Module.End.one_apply, sub_self]; exact Submodule.zero_mem _
  add u v := (congrArg _ (RingHom.map_add ..)).trans ((h.sends ρ.toLate u).add_eq (h.sends ρ.toLate v))
  mul u v := (congrArg _ (RingHom.map_mul ..)).trans ((h.sends ρ.toLate u).comp_eq (h.sends ρ.toLate v)).symm

def toRow (j : ℤ) (a : Deg H) : spaceOf W ⟶ (ρ.mod h).obj a := h.toRow ρ.toLate (ρ.row j) a

variable (n g) in
abbrev IsAt (j : ℤ) (a : Deg H) : Prop := |j| ≤ n ∧ j • g = a

theorem deg_eq (x : IsAt n g j a) : deg (ρ.row j) = a := (ρ.deg_row x.1).trans x.2

@[reassoc] theorem toRow_act {s} (x : IsAt n g i a) (y : IsAt n g j b) (m : s ∈ sectionsOfDegree X H (b - a)) :
    ρ.toRow h i a ≫ (ρ.mod h).act a b s = onPairs W W (φ (F.act (ρ.row i) (ρ.row j) s)) ≫ ρ.toRow h j b := h.toRow_act _ (ρ.deg_eq x) (ρ.deg_eq y) m

theorem act_mem {s} (x : IsAt n g i a) (y : IsAt n g j b) (m : s ∈ sectionsOfDegree X H (b - a)) : s ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row i)) := by rwa [ρ.deg_eq x, ρ.deg_eq y]

def Sits (v : V) (a : Deg H) : Prop := deg v = a ∧ a.1 ≤ deg ρ.top

theorem sits (x : IsAt n g j a) : ρ.Sits (ρ.row j) a := ⟨ρ.deg_eq x, by rw [ρ.high, ← x.2]; exact zsmul_le_zsmul_left ρ.nonneg (le_of_abs_le x.1)⟩

namespace Sits
variable {ρ} {v w : V}

theorem mem {s} (x : ρ.Sits v a) (y : ρ.Sits w b) (m : s ∈ sectionsOfDegree X H (b - a)) : s ∈ sectionsOfDegree X H (deg w - deg v) := by rwa [x.1, y.1]

theorem exists_section (y : ρ.Sits w b) : ∃ e : (ρ.mod h).obj b ⟶ _, e ≫ h.toRow ρ.toLate w b = 𝟙 _ ∧ ∀ ⦃v a s⦄, ρ.Sits v a → s ∈ sectionsOfDegree X H (b - a) →
    onPairs W W (φ (F.act v w s)) = h.toRow ρ.toLate v a ≫ (ρ.mod h).act a b s ≫ e := by
  refine (h.exists_section ρ.toLate y.1 (Diagonal.one_mem_secs_of_nonneg (sub_nonneg.2 y.2))).imp fun e k => ⟨k.1, fun v a s x m => .trans ?_ ((reassoc_of% h.toRow_act ρ.toLate x.1 y.1 m) e).symm⟩
  rw [k.2, (h.keeps (F.mem (x.mem y m))).comp_eq (h.keeps (F.mem ((sub_self (deg _)).symm ▸ ρ.one))), ← Module.End.mul_eq_comp, ← φ.map_mul, F.mul _ _ (x.mem y m), one_mul]

theorem rank_act {s} (x : ρ.Sits v a) (y : ρ.Sits w b) (m : s ∈ sectionsOfDegree X H (b - a)) : rank (onPairs W W (φ (F.act v w s))) = rank ((ρ.mod h).act a b s) := by
  obtain ⟨⟨_, u, -⟩, e, v, k⟩ := And.intro (x.exists_section h) (y.exists_section h)
  have := epi_of_epi_fac u; have := mono_of_mono_fac v
  rw [k x m, rank_epi_comp, rank_comp_mono]

theorem len_eq (x : ρ.Sits v a) : len ((ρ.mod h).obj a) = rank (onPairs W W (φ (F.act v v 1))) := by rw [x.rank_act h x ((sub_self a).symm ▸ ρ.one), SecMod.one, rank_id]

theorem ker_le {m η} (x : ρ.Sits v a) (y : ρ.Sits w b) (m0 : 0 ≤ m) (p : IsGeneric φ W m η (F.act v v 1)) (q : IsGeneric φ W m η (F.act v w 1)) (k : 1 ∈ sectionsOfDegree X H (b - a)) :
    len ((ρ.mod h).obj a) - rank ((ρ.mod h).act a b 1) ≤ 2 * η := by
  obtain ⟨r, e⟩ := ρ.left (x.mem y k) isUnit_one
  have le := rank_mul_le_right r (F.act v w 1)
  rw [e] at le
  rw [x.len_eq h, ← x.rank_act h y k]
  linarith only [le_of_abs_le p, neg_le_of_abs_le q, mul_le_mul_of_nonneg_right le m0]

end Sits

theorem exists_section (y : IsAt n g j b) : ∃ e, e ≫ ρ.toRow h j b = 𝟙 _ ∧ ∀ ⦃i a s⦄, IsAt n g i a → s ∈ sectionsOfDegree X H (b - a) →
    onPairs W W (φ (F.act (ρ.row i) (ρ.row j) s)) = ρ.toRow h i a ≫ (ρ.mod h).act a b s ≫ e :=
  ((ρ.sits y).exists_section h).imp fun _ => .imp_right fun k _ _ _ x => k (ρ.sits x)

theorem rank_act {s} (x : IsAt n g i a) (y : IsAt n g j b) (m : s ∈ sectionsOfDegree X H (b - a)) :
    rank (onPairs W W (φ (F.act (ρ.row i) (ρ.row j) s))) = rank ((ρ.mod h).act a b s) := (ρ.sits x).rank_act h (ρ.sits y) m

theorem len_eq (x : IsAt n g j a) : len ((ρ.mod h).obj a) = rank (onPairs W W (φ (F.act (ρ.row j) (ρ.row j) 1))) := (ρ.sits x).len_eq h

abbrev axes (am : IsAmple (X.self.all.rich H) g) : Axes (X.self.all.deg H) d :=
  am.axesOf (X.self.all.of g <| ρ.x ·) (fun _ => of_mem ..) fun i y => (Subring.mem_center_iff.1 (X.self.all.cen g (ρ.x i)).2 y).symm

abbrev coords (i : Fin (d + 1)) : Subring.center X.self.Fn := ⟨_, Diagonal.PartialClassEmbedding.fn_central (ρ.x i)⟩

abbrev list : Set Φ := frameList K (fun i j => F.act (ρ.row i) (ρ.row j)) ρ.coords n

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem exists_exact_at (am) {x₀ x₁ x₂} (u : ρ.Sits x₀ (b - g)) (v : ρ.Sits x₁ b) (w : ρ.Sits x₂ (b + g)) (ex : IsExactAt F ρ.coords x₀ x₁ x₂) : ∃ p q : F.ring,
    p = codeOf K (F.act x₁ x₂) ρ.coords ∧ q = codeOf K (F.act x₀ x₁) ρ.coords ∧ ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱}
    (h : IsWord F φ W) {m η}, 0 ≤ m → IsGeneric φ W m η p → IsGeneric φ W m η q → IsGeneric φ W m η (F.act x₁ x₁ 1) → 2 ^ (d + 1) * len ((ρ.mod h).obj b) ≤
      kosRank (ρ.axes am) (ρ.mod h).ground b (b + g) + kosRank (ρ.axes am) (ρ.mod h).ground (b - g) b + 2 ^ (d + 1) * (3 * η) := by
  obtain ⟨y, e⟩ : ∃ y : _ → Subring.center X.self.Fn, y = ρ.coords := ⟨_, rfl⟩
  have coef U T : (Koszul.coef y U T).1 = X.self.fn (X.self.all.value (Koszul.coef (ρ.axes am).cen U T).1) := by
    exact coef_value X.self.fn _ _ (fun i => e ▸ congrArg X.self.fn (value_of (g := g) (ρ.mem i)).symm) U T
  have sec U T {a b : Deg H} (e : b - a = g) : (Koszul.coef y U T).1 ∈ sectionsOfDegree X H (b - a) := by
    rw [coef, e]; exact Diagonal.PartialClassEmbedding.fn_mem (value_mem (Robustness.Hodge.coef_mem (𝔸 := ρ.axes am) U T))
  obtain ⟨p, q, first, second, norm, ranks⟩ := (e ▸ ex : IsExactAt F y x₀ x₁ x₂).exists_codes (fun U T => ⟨v.mem w (sec U T (add_sub_cancel_left ..)), u.mem v (sec U T (sub_sub_cancel ..))⟩)
    ρ.lies ((sub_self (deg _)).symm ▸ ρ.one)
  refine ⟨p, q, first.trans (congrArg _ e), second.trans (congrArg _ e), fun {𝒱 N} _ _ {φ W} h m η m0 a b c => ?_⟩
  have le {i j a b} (u : ρ.Sits i a) (v : ρ.Sits j b) (e : b - a = g) :
      rank (biproduct.matrix fun T U => onPairs W W (φ (F.act i j (Koszul.coef y U T).1))) ≤ kosRank (ρ.axes am) (ρ.mod h).ground a b := by
    obtain ⟨s, -, k⟩ := v.exists_section h
    refine le_of_eq_of_le (congrArg _ ?_) (rank_comp_comp_le (biproduct.map fun _ => h.toRow ρ.toLate i a) _ (biproduct.map fun _ => s))
    rw [biproduct.matrix_map, biproduct.map_matrix]
    refine congrArg _ (funext₂ fun T U => (k u (sec U T e)).trans (_ ≫= ?_ =≫ s))
    exact (congrArg _ (coef U T)).trans ((ρ.mod h).ground_act (by rw [e]; exact Robustness.Hodge.coef_mem (𝔸 := ρ.axes am) U T)).symm
  rw [v.len_eq h]
  linear_combination ranks h + le v w (add_sub_cancel_left ..) + le u v (sub_sub_cancel ..) + 2 ^ (d + 1) * (neg_le_of_abs_le a + neg_le_of_abs_le b + le_of_abs_le c + m * norm)

theorem exists_exact (am) (l : |j| < n) : ∃ p q : F.ring, p = codeOf K (F.act (ρ.row j) (ρ.row (j + 1))) ρ.coords ∧ q = codeOf K (F.act (ρ.row (j - 1)) (ρ.row j)) ρ.coords ∧
    ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱} (h : IsWord F φ W) {m η},
    0 ≤ m → IsGeneric φ W m η p → IsGeneric φ W m η q → IsGeneric φ W m η (F.act (ρ.row j) (ρ.row j) 1) → 2 ^ (d + 1) * len ((ρ.mod h).obj (j • g)) ≤
      kosRank (ρ.axes am) (ρ.mod h).ground (j • g) (j • g + g) + kosRank (ρ.axes am) (ρ.mod h).ground (j • g - g) (j • g) + 2 ^ (d + 1) * (3 * η) :=
  ρ.exists_exact_at am (ρ.sits ⟨by grind, by module⟩) (ρ.sits ⟨l.le, rfl⟩) (ρ.sits ⟨by grind, by module⟩) (ρ.exact l)

end Ray
end FormsAsCovers.Summit.Far.Line

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.SubquotientFlaws
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Tests.Mods (res)
open FormsAsCovers.Language (Rich)
open Transport.Frame (irreg)
open Robustness (Sub Gauged)
open Robustness.Inner (shift)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

scoped instance (priority := low) instGauged (R : Type) [Ring R] [BigLength R] : Gauged R := ⟨𝔤, fun M => (imageLength_of_epi (𝟙 M)).symm.trans ((erank_eq _).trans (congrArg (𝔤 · ⊥) LinearMap.range_id))⟩

variable {r N K b : ℕ} {l : Stage r} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {M : l.Mod} {Q : l.Cx} {ε m a a' : ℝ} {η : ℝ≥0}

@[simps] def none : Sub l.𝒜 ρ := ⟨⊥, fun _ _ _ _ => bot_le⟩

theorem exists_onto {Γ' Z' : Sub l.𝒜 ρ} (fin : Γ'.IsFinite) (top : Γ ≤ Γ') (bot : Z ≤ Z') : ∃ f : Γ.sp Z ⟶ Γ'.sp Z', ∀ D, rank (f.app D) = (𝔤 (Γ.row D) (Z'.row D)).toReal := by
  simpa only [Submodule.map_id] using! (fin.mono top).exists_hom (u := .id) (C := Z) (C' := Z') fin (fun _ _ => rfl) (fun D => by simpa using top D) fun D => by simpa using bot D

theorem exists_incl {Γ' : Sub l.𝒜 ρ} (fin : Γ'.IsFinite) (le : Γ ≤ Γ') (Z) : ∃ f : Γ.sp Z ⟶ Γ'.sp Z, ∀ D (η : ℝ≥0), 𝔤 (Γ'.row D) (Γ.row D) ≤ η → isoError (f.app D) ≤ η :=
  (exists_onto fin le le_rfl).imp fun f e D η k => by
    have := ENNReal.toReal_le_add ((QuaternionForms.Gauge.triangle 𝔤 _ _ (Z.row D)).trans (add_le_add k le_rfl)) (by simp) ((fin.mono le).ne_top _)
    rw [Far.Line.isoError_eq_sub, e, fin.len_sp_obj_eq_toReal, (fin.mono le).len_sp_obj_eq_toReal]
    change (𝔤 _ _).toReal + (𝔤 _ _).toReal - _ ≤ _; linarith [ENNReal.coe_toReal η]

def Near (N : ℕ) (ε : ℝ) (M : l.Mod) (Q : l.Cx) : Prop := ∃ (M₁ M₂ : l.Mod) (u : M₁ ⟶ M) (v : M₁ ⟶ M₂) (w : coh 0 Q ⟶ M₂), ∀ n ∈ Icc 1 N,
  isoError (u.app (n • l.h)) ≤ ε ∧ isoError (v.app (n • l.h)) ≤ ε ∧ isoError (w.app (n • l.h)) ≤ ε ∧ irreg Q (n • l.h) ≤ ε

theorem Near.abs_le (h : Near N ε M Q) (le : K ≤ N) {σ : l.Mod → ℝ} {x c : ℝ}
    (near : ∀ {M M' : l.Mod} (f : M ⟶ M'), (∀ n ∈ Icc 1 K, isoError (f.app (n • l.h)) ≤ ε) → |σ M - σ M'| ≤ c)
    (rows : (∀ n ∈ Icc 1 K, irreg Q (n • l.h) ≤ ε) → |σ (coh 0 Q) - x| ≤ c) : |σ M - x| ≤ 4 * c := by
  obtain ⟨_, _, u, v, w, h⟩ := h
  replace h (n m) := h n (Icc_subset_Icc_right le m)
  have := near u (h · · |>.1); have := near v (h · · |>.2.1); have := near w (h · · |>.2.2.1); have := rows (h · · |>.2.2.2)
  clear near rows h; grind

theorem sum_ray {f : l.G → ℝ} {n} (h : ∀ n ∈ Icc 1 N, f (n • l.h) ≤ ε) (p : 1 ≤ n) (q : n + r < N) :
    2 ^ (r + 1) * ∑ k ∈ range (r + 2), f (n • l.h + k • l.ample.axes.h) ≤ 2 ^ (r + 1) * ((r + 2) * ε) := by
  gcongr; exact (sum_le_card_nsmul _ _ ε fun k m => by simpa [add_smul] using h (n + k) (by grind)).trans (by simp)

theorem Near.irregularity_le_of_near {n} (h : Near N ε M Q) (p : 1 ≤ n) (q : n + r < N) : Robustness.Ranks.koszulHomologyLength₃ l.ample.axes M (n • l.h) ≤ 4 * (2 ^ (r + 1) * ((r + 2) * ε)) := by
  simpa using le_of_abs_le (h.abs_le le_rfl (σ := (Robustness.Ranks.koszulHomologyLength₃ l.ample.axes · (n • l.h))) (x := 0) (fun f k => (abs_koszulHomologyLength_sub_le_sum_isoError f).trans (sum_ray (f := (isoError <| f.app ·)) k p q))
    fun k => by rw [sub_zero, abs_of_nonneg koszulHomologyLength_nonneg₂]; exact (defect_coh_le_sum_irreg Q).trans (sum_ray k p q))

theorem Rounds.isNear {f} (h : Rounds (ρ := ρ) b Γ.row η Q f) (wide : Z.IsFinite) (sub : Γ ≤ Z) (gap : ∀ n ∈ Icc 1 b, 𝔤 (Z.row (n • l.h)) (Γ.row (n • l.h)) ≤ η)
    (e : l.𝔸.h = l.h) (le : N + K ≤ b) : Near N (2 * (r + 1) * η) ((shift Z (K • l.h)).sp none) ((Shear.tw _ _ (K • l.h)).obj Q) := by
  have fin := wide.mono sub
  obtain ⟨incl, tight⟩ := exists_incl (Γ := shift Γ (K • l.h)) (Γ' := shift Z (K • l.h)) (fun _ => wide _) (fun _ => sub _) none
  obtain ⟨X, u, i, sat, w⟩ := h.1.exists_strict f
  have k := (shows_of sat).gives h.1 i w
  obtain ⟨⟨ψ, image⟩, rows, ⟨j⟩⟩ := And.intro k.exists_map (Rate.Fast.Models.rows (X := Q) ⟨⟨i.symm⟩, sat⟩ 0)
  let U : Sub l.𝒜 ρ := Γ ⊔ ⟨_, fun _ _ _ m v => Keeps.range ψ m v⟩
  have finite : U.IsFinite := fin.sup fun D => ne_top_of_le_ne_top (rows D) (le_self_add.trans ((𝔤).range_add_ker (ψ.app D).hom).le |>.trans (Gauged.eq _).ge)
  obtain ⟨v, rank⟩ : ∃ v : Rate.Fast.toSpaces.obj ⟨_, rows⟩ ⟶ U.sp none, ∀ D, rank (v.app D) = (𝔤 (ψ.app D).hom.range ⊥).toReal := by
    rw [finite.sp_eq]
    refine ⟨Rate.Fast.toSpaces.map ⟨GrMod.homMk (fun D => ModuleCat.ofHom (Sub.cls D ∘ₗ (ψ.app D).hom.codRestrict (U.row D) fun v => Submodule.mem_sup_right ⟨v, rfl⟩))
      fun a c x m => ModuleCat.hom_ext (LinearMap.ext fun v => .trans (congrArg (Sub.cls c) (Subtype.ext ?_)) (Sub.act_cls m _).symm)⟩, fun D => ?_⟩
    · exact congr($((ψ.comm a c x).trans (_ ≫= GrMod.mk'_act m)) v)
    rw [Rate.Fast.rank_toSpaces, erank_eq, QuaternionForms.Gauge.range_left, QuaternionForms.Gauge.range_left]
    congr 2; ext v; exact Sub.cls_eq_zero
  obtain ⟨⟨u, small⟩, ⟨s⟩, ⟨t⟩⟩ := And.intro (exists_incl finite le_sup_left none) (And.intro (Robustness.Inner.nonempty_shift fin none (K • l.h)) (Rate.Fast.rows_tw 0 (K • l.h) Q))
  have one : (η : ℝ) ≤ 2 * (r + 1) * η := le_mul_of_one_le_left η.2 (by linarith [r.cast_nonneg (α := ℝ)])
  refine ⟨_, _, s.inv ≫ incl, (GrMod.twistF _ _ (K • l.h)).map u, t.hom ≫ (GrMod.twistF _ _ (K • l.h)).map (j.hom ≫ v), fun n m => ?_⟩
  have o : n + K ≤ b := by grind
  obtain ⟨x, y, z, side⟩ := And.intro (h.le o) (And.intro (h.ge o) (And.intro (h.inj o) fun J => h.tsum_le (J := J) o))
  rw [e, add_smul] at x y z side
  simp only [k.le, k.ge, k.hrank, image] at x y z
  refine ⟨(isoError_comp_le (s.inv.app _) (incl.app _)).trans (by
    rw [isoError_of_isIso, zero_add]; exact (tight _ η (by simpa only [add_smul] using! gap (n + K) (by grind))).trans one),
    (small _ η (((𝔤).self_sup ..).trans_le x)).trans one, (isoError_comp_le (t.hom.app _) _).trans ?_, ?_⟩
  · rw [isoError_of_isIso, zero_add]
    refine (isoError_comp_le (j.hom.app _) (v.app _)).trans ?_
    rw [isoError_of_isIso, Far.Line.isoError_eq_sub, rank, finite.len_sp_obj_eq_toReal, Rate.Fast.len_toSpaces]
    have top := ne_top_of_le_ne_top (finite (n • l.h + K • l.h)) ((𝔤).mono_left le_sup_right)
    have a := ENNReal.toReal_mono top ((Rate.Fast.Models.elen_homology_eq_len_rows (X := Q) ⟨⟨i.symm⟩, sat⟩ 0 _).trans_le ((Robustness.Ranks.cohomologyLength_eq ..).ge.trans z))
    have c := ENNReal.toReal_le_add (((𝔤).triangle (U.row _) _ ⊥).trans (add_le_add (((𝔤).sup_self ..).trans_le y) le_rfl)) (by simp) top
    change _ + (_ + (𝔤 (U.row _) ⊥).toReal - _) ≤ _; dsimp only at a c ⊢; linarith [ENNReal.coe_toReal η]
  · have k (J z) := ENNReal.toReal_le_coe_of_le_coe (b := (r + 1) * η) ((side J z).trans (by simp))
    refine (irreg_eq ..).trans_le ((add_le_add (le_of_eq_of_le ?_ (k (.Iio 0) (by simp))) (le_of_eq_of_le ?_ (k (.Ioi 0) (by simp)))).trans (by push_cast; linarith)) <;>
      simp [Robustness.Ranks.side]

variable (l) in
structure Test.Suits (T : Test l.𝔸) : Prop where
  h : l.𝔸.h = l.h
  unit : l.κ.unit = ∅
  γ : T.γ = l.h
  mem ⦃δ : ℝ⦄ : 0 < δ → (T.ξ δ).x ∈ l.κ.U
  unique ⦃δ θ : ℝ⦄ : 0 < δ → (T.ξ δ).x ∈ l.𝒜 (θ • l.h) → δ = θ

variable {T : Test l.𝔸}

theorem Test.Suits.size_eq (s : T.Suits l) (Q : l.Cx) : size l.h Q = ‖Q‖ := s.h ▸ size_polar Q

theorem Test.Suits.norm_res (s : T.Suits l) (Q : l.Cx) (δ) : ‖res (T.ξ δ) Q‖ = loss l.h (δ • l.h) (T.ξ δ).x Q := by rw [← s.size_eq, Robustness.Hodge.size_res, T.powers.deg, s.γ]

theorem Test.Suits.thick {U} (s : T.Suits l) (mem : ∀ δ > 0, (T.ξ δ).x ∈ U) (t : Tendsto (fun θ : ℝ => thin U l.h (θ • l.h) Q) (𝓝[>] 0) (𝓝 0)) : Infinity.Thickness.Thick T.ξ Q :=
  squeeze_zero' (.of_forall fun _ => s.size_eq _ ▸ size_nonneg ..) (eventually_mem_nhdsWithin.mono fun δ p =>
    (s.norm_res ..).trans_le (loss_le_thin (mem δ p) (s.γ ▸ T.powers.deg δ ▸ (T.ξ δ).mem))) t

variable (T) in
def Test.back (Q : l.Cx) : ℝ := value T.t ((Shear.tw _ _ (-(r • l.h))).obj Q)

theorem Test.back_add {X Y Z : l.Cx} (t : IsExt X Y Z) : T.back Y = T.back X + T.back Z := by
  simp only [back, value, ← sum_add_distrib, ← mul_add, chi_additive (𝔸 := l.𝔸) (R := l.c.R) _ (t.map (Shear.tw _ _ (-(r • l.h))))]

theorem dom_back : Dom l.A ((r : ℝ) • l.h) (-(r • l.h)) := (Dom.of_abs (x := -r) l.ample.nef (by simp)).congr rfl

structure Test.Pair (T : Test l.𝔸) (N : ℕ) (Γ Z : Sub l.𝒜 ρ) (m a a' : ℝ) (η : ℝ≥0) : Prop where
  finite : Γ.IsFinite
  le : Z ≤ Γ
  injective : ∀ s ∈ l.κ.U, ∀ D, 𝔤 (Γ.row D ⊓ (ρ s).ker) ⊥ = 0
  kill : ∀ y ∈ l.κ.kill, ∀ D, (Γ.row D).map (ρ y.x) ≤ Z.row (D + y.g)
  bounded (c) : N • l.h - c ∈ l.A.nef → (𝔤 (Γ.row c) ⊥).toReal ≤ m
  top : T.Has ρ N Γ.row η a
  bot : ∃ W ≤ Z, (∀ n ∈ Icc 1 N, 𝔤 (Z.row (n • l.h)) (W.row (n • l.h)) ≤ η) ∧ T.Has ρ N W.row η a'

theorem Test.Pair.mono (p : T.Pair N Γ Z m a a' η) (le : K ≤ N) : T.Pair K Γ Z m a a' η := { p with
  bounded c k := p.bounded c (by obtain ⟨j, rfl⟩ := le.dest; simpa only [add_smul, sub_add_eq_add_sub] using add_mem k (nsmul_mem l.ample.nef j))
  top := p.top.mono le le_rfl, bot := p.bot.imp fun _ ⟨x, y, z⟩ => ⟨x, fun n m => y n (Icc_subset_Icc_right le m), z.mono le le_rfl⟩ }

variable (r) [NeZero r]

theorem exists_difference : ∃ (K : ℕ) (C : ℝ≥0), ∀ {l : Stage r} {T : Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {N η m a a'} {ε : ℝ} {Q},
    T.Suits l → T.Pair N Γ Z m a a' η → K + r ≤ N → l.κ.Has l.h Q → 2 * (r + 1) * η ≤ ε → ∀ {J}, K ≤ J → Near J ε ((shift Γ (r • l.h)).sp (shift Z (r • l.h))) Q →
      |T.back Q - (a - a')| ≤ C * ε := by
  obtain ⟨⟨K, -, upper⟩, c⟩ := And.intro (Far.Line.exists_upper r) (cost_twist_constant_pos r r)
  refine ⟨K, (cost r r * (12 * (K * K)) + 1).toNNReal, fun {l T V _ _ ρ Γ Z N η m a a' ε Q} s p le has small J far near => ?_⟩
  obtain ⟨⟨E, f, x, tE, vE⟩, W, sub, gap, F, g, y, tF, vF⟩ := And.intro p.top p.bot
  let κ : Kind l.𝒜 := ⟨(T.ξ · |>.x) '' .Ioi 0, ∅, ∅⟩
  have mem {X : l.Cx} (t : Infinity.Thickness.Thick T.ξ X) : κ.Has l.h X := ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun θ => (s.norm_res X θ).symm ▸
    thin_le_of (loss_nonneg ..) (Set.forall_mem_image.2 fun δ p m => s.unique p m ▸ le_rfl)) t, nofun, nofun⟩
  obtain ⟨u, v, z, exact⟩ := sup_of_le_left (show none ≤ shift Z (r • l.h) from fun _ => bot_le) ▸
    Sub.IsFinite.exists_short (A := shift Γ (r • l.h)) (A₁ := shift Z (r • l.h)) (fun _ => p.finite _) (fun _ => p.le _) none
  have key (o : ℝ) (unit : |o| = 1) : o * (value T.t E - value T.t F - T.back Q) / cost r r ≤ 12 * (K * K) * ε := by
    obtain ⟨σ, -, maps, rows, ext⟩ := upper (l := { l with κ }) (t := (o * T.back · / cost r r)) rfl ⟨nofun, nofun⟩ (fun _ _ _ t _ _ _ => by dsimp only; rw [T.back_add t]; ring)
      fun X k => by
        rw [abs_div, abs_mul, unit, one_mul, abs_of_pos c, div_le_iff₀' c]
        exact (T.bound _ ((s.thick (U := κ.U) (fun δ p => ⟨δ, p, rfl⟩) k.thick).twist l.A.toAmple _)).trans ((s.size_eq _).ge.trans (size_tw l.ample.nef dom_back X))
    have one {M X J e} (n : Near (l := l) J e M X) (far : K ≤ J) (t) (k : e ≤ ε) : |σ M - o * T.back X / cost r r| ≤ 4 * (K * (K * ε)) :=
      (n.abs_le far maps (rows (mem t))).trans (by gcongr)
    have back (X : l.Cx) : T.back ((Shear.tw _ _ (r • l.h)).obj X) = value T.t X := by simp [Test.back, value, Large.chi]
    have i := abs_le.1 (one (x.isNear p.finite le_rfl (by simp) s.h le) le_rfl (tE.twist l.A.toAmple _) small)
    have j := abs_le.1 (one (y.isNear (p.finite.mono p.le) sub gap s.h le) le_rfl (tF.twist l.A.toAmple _) small)
    have k := abs_le.1 (one near far (s.thick s.mem has.thick) le_rfl)
    have := ext (η := 0) u v z fun n _ => by
      have e := (GrMod.shortExact_iff _).1 exact (n • l.h)
      have : Mono (u.app (n • l.h)) := e.mono_f; have : Epi (v.app (n • l.h)) := e.epi_g
      have k := len_add _ e
      rw [Far.Line.inexact, rank_of_mono, rank_of_epi]; dsimp at k ⊢; linarith
    simp only [back, mul_zero, mul_sub, sub_div] at i j this ⊢; linarith
  have i := (div_le_iff₀ c).1 (key 1 abs_one); have j := (div_le_iff₀ c).1 (key (-1) (by simp))
  rw [Real.coe_toNNReal _ (by positivity)]; rw [abs_le] at vE vF ⊢
  constructor <;> nlinarith [mul_nonneg r.cast_nonneg η.coe_nonneg]

set_option maxHeartbeats 800000 in
theorem exists_deep (K : ℕ) : ∃ (N : ℕ) (C : ℝ≥0), 1 ≤ N ∧ ∀ {l : Stage r} {T : Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {η m a a'},
    T.Suits l → l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → T.Pair N Γ Z m a a' η → ∃ Q, l.κ.Has l.h Q ∧ (∀ θ > (0 : ℝ), 2 * r * θ ≤ 1 → l.κ.gauge l.h θ Q ≤ C * m * θ) ∧
      Near K (C * η) ((shift Γ (r • l.h)).sp (shift Z (r • l.h))) Q ∧ |T.back Q - (a - a')| ≤ C * η := by
  obtain ⟨J, C, difference⟩ := exists_difference r
  obtain ⟨N, bare, one⟩ := ((exists_bare r (K + J)).and (eventually_ge_atTop 1)).exists
  obtain ⟨W, eW⟩ : ∃ W, W = K + J + N + r + 2 := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g : ℝ≥0, g = (r + 2) ^ W * (2 ^ (r + 1) * (3 * r + 5)) := ⟨_, rfl⟩
  obtain ⟨e, ee⟩ : ∃ e : ℝ≥0, e = N * (2 ^ (r + 1) * (r + 2) * (16 * (r + 1) + g)) + g + 2 * (r + 1) := ⟨_, rfl⟩
  refine ⟨W + r, N * (2 * r + 2) + e + C * e, by lia, fun {l T V _ _ ρ Γ Z η m a a'} s small p => ?_⟩
  have zm := ENNReal.toReal_nonneg.trans (p.bounded ((W + r) • l.h) (by simp))
  have nef {j k : ℕ} (h : j ≤ k) : k • l.h - j • l.h ∈ l.A.nef := s.h ▸ sub_mem_nef l.A h
  have keeps : Keeps l.𝒜 ρ Γ.row := fun _ _ _ m _ k => Γ.stable m k
  let G : Sub l.𝒜 ρ := ⟨gen l.𝒜 ρ (Γ.row (r • l.h)) 0, fun _ _ _ m v => keeps_gen m v⟩
  have fin : (shift Γ (r • l.h)).IsFinite := fun _ => p.finite _
  have le : G ≤ shift Γ (r • l.h) := fun D => gen_le fun x m => keeps (by simpa using m)
  have finite := fin.mono le
  obtain ⟨⟨i, incl⟩, Q, q⟩ := And.intro (exists_incl fin le (shift Z (r • l.h))) (bare l l.ample.axes rfl (G.sp (shift Z (r • l.h))))
  replace incl (n) (k : n ∈ Icc 1 W) := incl (n • l.h) (g * η) ((s.h ▸ (p.top.isNearlyRegularLattice_of_has keeps).gen (n := n) keeps (by grind)).trans
    (by rw [eg]; push_cast; rw [mul_assoc ((_ + 2) ^ W)]; gcongr; exacts [le_add_left one_le_two, (mem_Icc.1 k).2]))
  have size (c) (k : c ∈ l.window N) : (𝔤 (G.row c) ⊥).toReal ≤ m := (ENNReal.toReal_mono (fin c) ((𝔤).mono_left (le c))).trans
    (p.bounded _ (by convert add_mem k.2 (nef (show N ≤ W by lia)) using 1; module))
  have bound (c k) : len ((G.sp (shift Z (r • l.h))).obj c) ≤ m := finite.len_sp_obj_eq_toReal.trans_le ((ENNReal.toReal_mono (finite c) ((𝔤).anti_right bot_le)).trans (size c k))
  have covers {θ : ℝ} (z : 0 < θ) (k : 2 * r * θ ≤ 1) : l.Covers N (G.sp (shift Z (r • l.h))) θ (2 * r * θ * m) := fun x u deg c w _ => by
    replace deg : x ∈ l.𝒜 (c + θ • l.h - c) := by simpa
    have grow := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (finite c)) (s.h ▸ gen_growth (ρ := ρ) (Z := Γ.row (r • l.𝔸.h)) (a := c) (c := 0) l.A z k (by simpa [s.h] using w.1))
    have add := QuaternionForms.Gauge.real_add_of_le 𝔤 (Submodule.map_le_iff_le_comap.2 (G.stable deg)) bot_le (finite _)
    have same := (𝔤).map_add_ker (ρ x) (G.row c)
    rw [le_zero_iff.1 (((𝔤).mono_left (inf_le_inf_right _ (le c))).trans (p.injective x u _).le), add_zero] at same
    simp only [QuaternionForms.Gauge.real, same] at add
    rw [ENNReal.toReal_ofReal_mul _ _ (by positivity)] at grow
    rw [finite.len_sp_obj_eq_toReal, finite.rank_act deg]
    refine (ENNReal.toReal_le_add (((𝔤).triangle _ ((G.row c).map (ρ x)) _).trans_eq (add_comm ..)) (((𝔤).map_left ..).trans_ne (finite.ne_top _)) (finite.ne_top _)).trans
      (add_le_add le_rfl ?_)
    grw [← size c w]; change (𝔤 (G.row _) ⊥).toReal ≤ _ * (𝔤 (G.row c) ⊥).toReal at grow; linarith
  have has := q.has bound s.unit (Far.Line.small_of_le small one (by lia)) (fun y k n _ => rank_eq_zero_iff.1 <| (finite.rank_act (by simpa using y.mem)).trans <|
    congrArg _ ((𝔤).eq_zero ((Submodule.map_mono (le _)).trans (by simpa only [Robustness.Inner.shift_row, add_right_comm] using p.kill y k (n • l.h + r • l.h))))) fun ε z => by
      have t := tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) ((continuous_const_mul (2 * r : ℝ)).tendsto' 0 0 (mul_zero _))
      filter_upwards [eventually_mem_nhdsWithin, t.eventually_le_const one_pos, (t.mul_const m).eventually_le_const (u := ε) (by simpa)] with θ x y k _ u deg c v w
      exact (covers x y _ u deg c v w).trans (by gcongr)
  have flaws (n) (x : 1 ≤ n) (y : n + r < W) : Robustness.Ranks.koszulHomologyLength₃ l.ample.axes (G.sp (shift Z (r • l.h))) (n • l.h) ≤ 2 ^ (r + 1) * (r + 2) * (16 * (r + 1) + g) * η := by
    obtain ⟨⟨_, _, top, -⟩, _, sub, gap, _, _, bot, -⟩ := And.intro p.top p.bot
    obtain ⟨u, v, z, exact⟩ := sup_of_le_left (show none ≤ shift Z (r • l.h) from fun _ => bot_le) ▸ fin.exists_short (A₁ := shift Z (r • l.h)) (fun _ => p.le _) none
    have k := le_of_abs_le ((abs_koszulHomologyLength_sub_le_sum_isoError i).trans (sum_ray (f := (isoError <| i.app ·)) incl x y))
    push_cast at k
    linarith [(koszulHomologyLength_shortExact_le (𝔸 := l.ample.axes) (c := n • l.h) exact).2.1, (top.isNear p.finite le_rfl (by simp) s.h le_rfl).irregularity_le_of_near x y,
      (bot.isNear (p.finite.mono p.le) sub gap s.h le_rfl).irregularity_le_of_near x y]
  have near {k} (far : k ≤ K + J) {c : ℝ≥0} (big : e ≤ c) : Near k (c * η) ((shift Γ (r • l.h)).sp (shift Z (r • l.h))) Q := by
    obtain ⟨M, u, v, h⟩ := q.near
    refine ⟨M, _, u ≫ i, v, 𝟙 _, fun n o => ?_⟩
    obtain ⟨iso, h⟩ := h (n • l.h) (nsmul_mem l.ample.nef n) (nef (by grind))
    replace h := (h _ fun j x => ⟨flaws _ (by lia) (by lia), add_smul n j l.h ▸ flaws _ (by grind) (by grind)⟩).trans
      (show _ ≤ (c * η : ℝ) by grw [← big, ee, ← le_self_add (b := 2 * (r + 1 : ℝ≥0)), ← le_self_add (b := g)]; push_cast; linarith)
    exact ⟨(isoError_comp_le (u.app _) (i.app _)).trans (by grw [isoError_of_isIso, zero_add, incl n (by grind), ← big, ← show g ≤ e from ee ▸ le_add_right le_add_self]; rfl),
      (le_add_of_nonneg_right (Frame.irreg_nonneg ..)).trans h, (isoError_of_isIso _).trans_le (by positivity), (le_add_of_nonneg_left (isoError_nonneg _)).trans h⟩
  refine ⟨Q, has, fun θ x y => ?_, near (by lia) (le_add_right le_add_self),
    (difference s p (by lia) has (by gcongr; exact NNReal.coe_le_coe.2 (le_add_self.trans ee.ge)) le_rfl (near (by lia) le_rfl)).trans (by rw [← mul_assoc]; gcongr; exact mod_cast le_add_self)⟩
  grw [Kind.gauge, q.thin_le bound ⟨x.le, by nlinarith [Nat.one_le_cast (α := ℝ) |>.2 (NeZero.pos r)]⟩ (by positivity) (covers x y), q.size bound,
    ← le_add_right (le_self_add (a := (N * (2 * r + 2) : ℝ≥0)) (b := e))]
  push_cast; linarith

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

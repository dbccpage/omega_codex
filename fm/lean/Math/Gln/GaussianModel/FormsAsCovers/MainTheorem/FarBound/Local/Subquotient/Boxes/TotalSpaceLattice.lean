import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FreeLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ThinRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal.LatticeTranslates Submodule
open Bound.Flat (Values)
open Words (length)
open Tiles (null_mono)

variable {K F P Q N : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} [Divisors Q] {d : ℕ} {X : Model Q d} {V : Values} [AddCommGroup N] [Module V.R N]
  {a g κ ν A W : Q → ℝ} {Z : Submodule V.R N} {D₀ : S.Offset} {u : ℝ} {f G : P → ℝ}

variable (X V N) in
structure Total where
  w : X.self.flat.Fn →+* Module.End V.R N
  Z : Submodule V.R N
  a : Q → ℝ
  ρ : ℝ
  pos : 0 < ρ
  size {D} : IsConvex D → length V (spanned X.self.wide w Z D) ⊥ = .ofReal (ρ * X.vol (a + D))
  inf {D E H} : IsConvex D → IsConvex E → IsConvex H → D ⊓ E ≤ H → length V (spanned X.self.wide w Z D ⊓ spanned X.self.wide w Z E) (spanned X.self.wide w Z H) = 0

theorem length_eq (Z Y : Submodule V.R N) : length V Z Y = ParametrisedFamilies.gauge V.R Z Y := by
  first | exact (Ram.mlen_range Y.mkQ Z Y.ker_mkQ).symm | exact (mlen_range Y.mkQ Z Y.ker_mkQ).symm | exact (Words.mlen_range Y.mkQ Z Y.ker_mkQ).symm

abbrev IsFree.total [NeZero d] {A : Diagonal.Native X} {Γ ρ} (h : IsFree A Γ ρ) (L : A.Limit) [Faithful L] (cv : IsConvex a) (large : Diagonal.IsLarge a) : Total L.N X { R := L.R } :=
  ⟨L.w, L.lim (Γ a), a, ρ, h.pos, fun u => (length_eq ..).trans (h.size_hull L cv large u), fun u v y l => (length_eq ..).trans (h.inf_hull L cv large u v y l)⟩

variable (a κ A) in
structure Room : Prop where
  convex : IsConvex a ∧ IsConvex A
  apart : A ⊓ κ = 0
  ample : ∃ θ > (0 : ℝ), IsConvex (a - θ • (a + A)) ∧ IsConvex (a - κ - θ • (a + A))

theorem Room.less (h : Room a κ A) : IsConvex (a - κ) := let ⟨θ, _, _, k⟩ := h.ample; isConvex_congr (isConvex_add₂ k (isConvex_smul (isConvex_add₂ h.1.1 h.1.2) θ))

namespace Total
variable (T : Total N X V)

abbrev span (Z : Submodule V.R N) := spanned X.self.wide T.w Z

abbrev row := T.span T.Z

theorem congr (e : a = g := by module) : T.span Z a ≤ T.span Z g := e ▸ le_rfl

theorem map_le {s} (m : s ∈ X.self.wideSec g) : (T.span Z a).map (T.w s) ≤ T.span Z (a + g) := map_le_iff_le_comap.2 (spanned_keeps (by rwa [add_sub_cancel_left]))

theorem skoda (room : IsConvex (a - (d + 1) • W)) (x : IsConvex (W - A)) (y : IsConvex (W - κ)) (apart : A ⊓ κ = 0) : T.span Z a ≤ T.span Z (a - A) ⊔ T.span Z (a - κ) := by
  obtain ⟨a, rfl⟩ : ∃ b, (d + 1) • b = a := ⟨(d + 1 : ℝ)⁻¹ • a, by match_scalars; field_simp⟩
  have more : IsConvex (a - W) := isConvex_congr (isConvex_smul room (d + 1)⁻¹) (by match_scalars <;> field_simp)
  have top : (a - A) ⊔ (a - κ) = a := by rw [← sub_inf, apart, sub_zero]
  refine spanned_le fun s m v k => ?_
  obtain ⟨α, p, β, q, _, -, rfl⟩ := X.self.wide.skoda (U := a - A) (V := a - κ) (s := s) (isConvex_congr (isConvex_add₂ more x)) (isConvex_congr (isConvex_add₂ more y)) (by rwa [top])
  rw [top] at p q
  rw [show X.self.wide.X = 0 from rfl, zero_smul, add_zero, map_add]
  exact add_mem_sup (T.congr (by module) (mem_spanned p k)) (T.congr (by module) (mem_spanned q k))

theorem remove (h : Room a κ A) (n : ℕ) : T.span Z (a + n • A) ≤ T.span Z a ⊔ T.span Z (a - κ + n • A) := by
  have less := h.less
  obtain ⟨⟨x, y⟩, apart, θ, θ0, first, last⟩ := h
  obtain ⟨M, M0, big⟩ := ((Filter.eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (d + 1 : ℝ)).eventually_le_const θ0)).exists
  have A0 := apart.ge.trans inf_le_left; have κ0 := apart.ge.trans inf_le_right
  suffices ∀ j : ℕ, ∀ i ≤ M, T.span Z (a - κ + (j / M : ℝ) • A + (i / M : ℝ) • κ) ≤ T.span Z a ⊔ T.span Z (a - κ + (j / M : ℝ) • A) from
    (T.congr (by match_scalars <;> field_simp; ring)).trans ((this (n * M) M le_rfl).trans (sup_le_sup_left (T.congr (by match_scalars <;> field_simp)) _))
  intro j
  induction j with
  | zero => exact fun i l => le_sup_of_le_left (spanned_mono ((add_le_add le_rfl (smul_le_of_le_one_left κ0 (div_le_one_of_le₀ (mod_cast l) M.cast_nonneg))).trans (by simp)))
  | succ j before =>
  intro i l
  induction i with
  | zero => simp
  | succ i ih =>
  have rest : (0 : ℝ) ≤ 1 - (i + 1) / M := sub_nonneg.2 (div_le_one_of_le₀ (mod_cast l) M.cast_nonneg)
  refine (T.skoda (W := (M : ℝ)⁻¹ • (a + A)) (A := (M : ℝ)⁻¹ • A) (κ := (M : ℝ)⁻¹ • κ) (isConvex_congr (isConvex_add₂ (isConvex_add₂ (isConvex_smul first ((i + 1) / M)) (isConvex_smul last _ rest))
    (isConvex_add₂ (isConvex_smul (isConvex_add₂ x y) _ (sub_nonneg.2 big)) (isConvex_smul y ((j + 1) / M))))) (isConvex_congr (isConvex_smul x (M : ℝ)⁻¹)) (isConvex_congr (isConvex_smul (isConvex_add₂ less y) (M : ℝ)⁻¹))
    (funext fun p => (mul_min_of_nonneg _ _ (by positivity)).symm.trans (mul_eq_zero_of_right _ (congrFun apart p)))).trans
      (sup_le (T.congr.trans ((before _ l).trans (sup_le_sup_left (spanned_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by gcongr; simp) A0))) _)))
        (T.congr.trans (ih (by omega))))

variable (π : Link S X)

def rows (cv : IsConvex g) (h : D₀.Fits (fun D => X.vol (T.a + g + π.pull D)) u) : Rows S d D₀ (space V (T.w.comp π.j)) :=
  have fits := h.mul T.pos fun _ _ => rfl
  have size {D} (m : D ∈ S.cone) := add_assoc T.a g _ ▸ T.size (isConvex_add₂ cv (π.convex m))
  { row D := T.row (g + π.pull D)
    u := T.ρ * u
    pos := fits.1
    mono _ _ l := spanned_mono (add_le_add le_rfl (π.mono l))
    keeps D m s := (T.map_le (π.sec m s)).trans (T.congr (by rw [map_add, add_assoc]))
    large m := (ENNReal.ofReal_le_ofReal (fits.2 _ m).1).trans (size m).ge
    small m := (size m).trans_le (ENNReal.ofReal_le_ofReal (fits.2 _ m).2)
    skoda {D U W} m x y := by
      simp only [map_add, map_nsmul, π.sup]
      exact (T.skoda (W := π.pull U ⊔ π.pull W) (A := π.pull U ⊔ π.pull W - π.pull U) (κ := π.pull U ⊔ π.pull W - π.pull W) (isConvex_congr (isConvex_add₂ cv (π.convex m)))
        (isConvex_congr (π.convex x)) (isConvex_congr (π.convex y)) (by rw [← sub_sup, sub_self])).trans (sup_le_sup T.congr T.congr)
    axes {L} m := by
      obtain ⟨x, mem, sum⟩ := Wild.Base.exists_axes X.self (π.convex m)
      refine ⟨(T.w <| x ·), fun i _ => ((x i).2.comm _).map T.w, fun i _ => ((x i).2.comm _).map T.w, fun i D => (T.map_le (mem i)).trans (T.congr (by rw [map_add, add_assoc])),
        fun E e l D _ v k => ?_⟩
      obtain ⟨b, p, eq⟩ := sum (π.convex e) (X.self.wide.one (by simpa only [map_zero, map_add, map_nsmul] using π.mono l))
      rw [← show ∑ i, T.w (x i) (T.w (b i) v) = v by simpa using congr(T.w $eq v)]
      exact sum_mem fun i _ => mem_iSup_of_mem i (mem_map_of_mem (T.congr (by simp only [map_add, map_nsmul, add_assoc]) (T.map_le (p i) ⟨v, k, rfl⟩))) }

def loc (Z : Submodule V.R N) (A a : Q → ℝ) : Submodule V.R N := ⨆ n : ℕ, T.span Z (a + n • A)

theorem le_loc : T.span Z a ≤ T.loc Z A a := le_iSup_of_le 0 T.congr

theorem map_loc {s} (m : s ∈ X.self.wideSec g) (n : ℕ) (l : a + g ≤ W + n • A) : (T.loc Z A a).map (T.w s) ≤ T.loc Z A W :=
  (Submodule.map_iSup ..).trans_le (iSup_le fun k => le_iSup_of_le (n + k) ((T.map_le m).trans (spanned_mono (by grw [add_right_comm, l, add_smul, add_assoc]))))

theorem loc_le (h : Room a κ A) : T.loc Z A a ≤ T.span Z a ⊔ T.loc Z A (a - κ) := by
  unfold loc; exact iSup_le fun n => (T.remove h n).trans (sup_le_sup_left (le_iSup (fun n : ℕ => T.span Z (a - κ + n • A)) n) _)

variable {π} {cv : IsConvex g} {h : D₀.Fits (fun D => X.vol (T.a + g + π.pull D)) u} (C : Cross S f)

theorem hi_eq (G) : C.hi (T.rows π cv h).bundle G = T.loc T.Z (π.pull C.A) (g + π.pull G) :=
  iSup_congr fun _ => congrArg T.row (by rw [map_add, map_nsmul, add_assoc])

theorem kernel (room : Room a κ (π.pull C.A)) (flat : G ∈ C.flat) (narrow : IsConvex ν) (pos : 0 ≤ ν) {m : ℕ} (le : a ⊓ (g + π.pull (G - m • (C.U ⊓ C.z))) ≤ a - κ + ν) :
    length V (T.row a ⊓ (T.loc T.Z (π.pull C.A) (a - κ) ⊔ C.lo (T.rows π cv h).bundle m m G)) (T.row (a - κ + ν)) = 0 := by
  have A0 := room.apart.ge.trans inf_le_left; have κ0 := room.apart.ge.trans inf_le_right; have top := isConvex_add₂ room.less narrow
  obtain ⟨b, eb⟩ : ∃ b, g + π.pull (G - m • (C.U ⊓ C.z)) = b := ⟨_, rfl⟩
  obtain ⟨t, far⟩ : ∃ t : ℕ, IsConvex (b + t • π.pull C.A) := let ⟨t, dom⟩ := flat
    ⟨t + m, isConvex_congr (isConvex_add₂ cv (π.convex (add_mem dom.1 (nsmul_mem (S.sup_mem C.band.2 C.fibre.2) m)))) (by simp only [← eb, ← sub_inf, map_add, map_sub, map_nsmul]; module)⟩
  have up b : Monotone fun n : ℕ => T.row (b + n • π.pull C.A) := fun _ _ l => spanned_mono (by grw [nsmul_le_nsmul_left A0 l])
  have box {D} (l : C.U ⊓ C.z ≤ D) : C.hi (T.rows π cv h).bundle (G - m • D) ≤ T.loc T.Z (π.pull C.A) b :=
    (T.hi_eq C _).trans_le (iSup_mono fun _ => spanned_mono (by grw [← eb, π.mono (sub_le_sub_left (nsmul_le_nsmul_right l m) G)]))
  refine (length V).zero_trans ((length V).eq_zero (inf_le_inf_left _ (sup_le_sup_left (sup_le (box inf_le_left) (box inf_le_right)) _))) ?_
  rw [loc, loc, ← iSup_sup_eq, Directed.inf_iSup_eq (f := fun n : ℕ => _ ⊔ T.row (b + n • _)) ((up _).sup (up b)).directed_le, Gauge.iSup_eq_zero]
  intro n
  have more := isConvex_nsmul room.1.2 (n + t)
  have first := T.inf (isConvex_add₂ room.1.1 more) (E := b + (n + t) • π.pull C.A) (isConvex_congr (isConvex_add₂ far (isConvex_nsmul room.1.2 n))) (isConvex_add₂ top more) (by grw [← inf_add, ← eb, le])
  refine (length V).zero_trans (bot_unique (((length V).inf_le_add ..).trans ?_)) (T.inf room.1.1 (isConvex_add₂ top more) top fun p => by
    obtain ⟨e, -⟩ | ⟨e, -⟩ := min_eq_iff.1 (congrFun room.apart p)
    exacts [inf_le_of_right_le (by simp [e]), inf_le_of_left_le (by simpa [e] using pos p)])
  rw [(length V).eq_zero inf_le_left, zero_add]
  refine ((length V).mono_left (inf_le_inf (T.congr.trans (up a (n + t).zero_le)) (sup_le_sup (up _ (n.le_add_right t)) (up _ (n.le_add_right t))))).trans ?_
  rw [sup_comm, ← inf_sup_assoc_of_le _ (spanned_mono (add_le_add (sub_le_self a κ0) le_rfl))]
  exact (Tiles.gauge_sup_le (spanned_mono (add_le_add (le_add_of_nonneg_right pos) le_rfl))).trans first.le

end Total

theorem inf_le_narrow {k : ℝ} (one : 1 ≤ k) (pos : 0 ≤ ν) (l : ∀ p, 0 < κ p → g p ≤ a p + k * ν p ∧ k * κ p ≤ W p) : a ⊓ (g - W) ≤ a - κ + ν := fun p =>
  (le_or_gt (κ p) (ν p)).elim (fun _ => inf_le_of_left_le (by dsimp; linarith)) fun h => inf_le_of_right_le (by
    dsimp; linarith [l p ((pos p).trans_lt h), le_mul_of_one_le_left (sub_pos.2 h).le one])

end FormsAsCovers.Summit.Far.Boxes

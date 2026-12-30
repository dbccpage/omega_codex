import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.AveragingHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RegularQuotients

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far
open Diagonal
open Grand.Limit (Divisors IsConvex)

variable {P P₀ J ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {H A : P → ℝ} {ϰ : ℝ}

theorem Line.Lines.isSlowKiller [Fintype ι] [DecidableEq ι] (f : Line.Lines ι X₀ X) {B : Diagonal.Base X} (poles : ∀ e, Line.pole f.υ e ∈ B.cone) (cv : IsConvex A)
    (le : H ∈ Set.Icc 0 A) (pos : 0 ≤ ϰ) (small : IsConvex (H - ϰ • A ∘ f.zero ∘ f.fst)) : Subquotient₃.IsAnnihilatorBelowPolarisation B H (ϰ • H) (ϰ • A ∘ f.zero ∘ f.fst) :=
  ⟨smul_nonneg pos fun p => le.1.trans le.2 (f.zero (f.fst p)), small, ⟨ϰ • ∑ e, |f.slope A e| • Line.pole f.υ e, B.cone.smul_mem pos (sum_mem fun e _ => B.cone.smul_mem (abs_nonneg _) (poles e))⟩,
    smul_nonneg pos (Finset.sum_nonneg fun _ _ => smul_nonneg (abs_nonneg _) le_sup_right), (smul_le_smul_of_nonneg_left (le.2.trans ((f.le_prod cv).trans
      (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => smul_le_smul_of_nonneg_right (le_abs_self _) le_sup_right)))) pos).trans_eq (smul_add ..)⟩

theorem Boxes.IsFree.lattice_sub [NeZero d] {A : Native X} {Γ ρ} (h : Boxes.IsFree A Γ ρ) (L : A.Limit) {a u O D : P → ℝ} {Z} {g : J → P → ℝ} (up : ∀ j, 0 ≤ g j) (cv : IsConvex H)
    (small : IsConvex (H - u)) (room : IsConvex (a - (d + 1) • H)) (kills : Γ (a - u) ≤ Z) (late : IsConvex (D + O - d • (H - u))) :
    L.lattice g O (Γ a) (Γ a) (D - u) ≤ L.lattice g O (Γ a) Z D := by
  have first := h.lattice_le L (g := Empty.elim) nofun cv room le_rfl O (D - u + H)
  rw [L.lattice_self nofun, add_sub_cancel_right] at first
  rw [L.lattice_self up]
  refine first.trans (iSup_le (Option.forall.2 ⟨le_iSup_of_le .none (LatticeTranslates.spanned_le fun s m v k => ?_), nofun⟩))
  obtain ⟨x, chart, mem, -⟩ := X.self.all.params small
  obtain ⟨b, sec, rfl⟩ := Summit.Model.exists_sum_of_koszul (N := fun j => X.self.wideSec (D + O - d • (H - u) + j • (H - u)))
    (Summit.Model.Over.wideSec_mono (le_of_eq (by simp only [Option.elim]; module)) m) fun _ => Summit.Model.Over.koszul_wide chart small late
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun i _ => ?_
  have into : L.w (X.self.steady (x i)) v ∈ L.lim Z := L.mono ((Submodule.map_le_iff_le_comap.2 (h.maps (a := a - H) (mem i))).trans
    ((h.mono (le_of_eq (by module))).trans kills)) ((L.tends.map ..).le ⟨v, k, rfl⟩)
  rw [map_mul]
  exact LatticeTranslates.mem_spanned (F := X.self.wide) (Summit.Model.Over.wideSec_mono (le_of_eq (by simp only [Option.elim]; module)) (sec i)) into

variable [NeZero d] {G : Main.Given} {C : Main.Choices G} {α : Type} [Fintype α] {turn : (α → Cover.Model.Special G.n) → P → P} {R : True.Footed C.𝓖 X turn} {Z W : P → ℝ}
  {D : Set (P → ℝ)} {K : ℝ} {N : ℕ} {b : Scales.Band P} {g : J → P → ℝ} {h : Short.IsApt R H Z W D N b g} {E : Short.Sequence X H Z W D K}

variable (h) in
include h in
theorem Short.IsApt.isSlowKiller {u} (mem : u ∈ D) : Subquotient₃.IsAnnihilatorBelowPolarisation R.map.base H u u :=
  ⟨(h.slow u mem).1, (h.slow u mem).2.2, 0, le_rfl, (add_zero u).ge⟩

theorem Short.IsApt.TestCoverData.kills {k M a δ m η size ω} (S : h.TestCoverData E k M a δ m η size ω) {u} (mem : u ∈ D) {U} (cv : IsConvex U) (i F) (late : IsConvex (F - (2 * d : ℝ) • H)) :
    letI O := U + (2 * d : ℝ) • (4 ^ E.n i : ℝ) • Z; letI p := (convex P).polar (E.h i); letI Γ := Free.rows (E.Y i) (S.pos i) ↑(d • p + (1 : ℝ) • p)
    (S.L i).lattice (h.killer E i · |>.1) O Γ Γ (F - u) ≤ (S.L i).lattice (h.killer E i · |>.1) O Γ (S.rel i (d • p)) F := by
  have sum : IsConvex (H + u) := (h.slow u mem).2.1
  refine (Boxes.isFree (E.Y i) (S.pos i)).lattice_sub (S.L i) (fun j => smul_nonneg (by positivity) (h.thin.1.trans (h.base j).1.1)) h.nef (h.isSlowKiller mem).2.1 ?_
    (S.slow i u mem _) ((((late.add cv).add ((h.convex_base E i).const_mul (c := 2 * d) (by positivity))).add (sum.const_mul d.cast_nonneg)).congr fun _ => by simp; ring)
  refine ((h.convex_base E i).const_mul (c := d + 1) (by positivity)).congr fun p => ?_
  simp [show ((convex P).polar (E.h i)).1 = _ from E.eq i]; ring

end FormsAsCovers.Summit.Far

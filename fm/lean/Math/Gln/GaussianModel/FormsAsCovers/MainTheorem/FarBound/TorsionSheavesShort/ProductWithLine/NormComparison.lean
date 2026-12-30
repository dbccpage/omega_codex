import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.FlatForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {p g : Deg H} {t : Test H}
  {N : ℕ} {b c K K' η : ℝ} {χ : Deg H → ℝ} {M : GrMod (Y.all.deg H) (ModuleCat.{0} R)}

def IsSoft (p : Deg H) (E : (Y.all.axes H).Mod R) : Prop := Tendsto (fun θ : ℝ => loss p (θ • p) (Y.all.of (θ • p) 1) E) (𝓝[>] 0) (𝓝 0)

theorem isSoft_iff (pos : 0 ≤ p.1) {E : (Y.all.axes H).Mod R} : IsSoft p E ↔ Tendsto (fun θ : ℝ => thin (Far.Line.equations Y.all H) p (θ • p) E) (𝓝[>] 0) (𝓝 0) :=
  tendsto_congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => (Far.Line.thin_equations (g := θ • p) (smul_nonneg z.le pos)).symm)

theorem isSoft_of_thin (pos : 0 ≤ p.1) {E : Y.Cx H} (h : Tendsto (thinAt p · E) (𝓝[>] 0) (𝓝 0)) : IsSoft p E := squeeze_zero' (.of_forall fun _ => loss_nonneg ..)
  (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => loss_le_thin (U := injective Y H) ⟨θ • p, 1, Y.all.one (smul_nonneg z.le pos), isUnit_one, rfl⟩ (of_mem ..)) h

theorem tendsto_of_linear {E : Y.Cx H} (h : ∀ x ∈ Set.Icc 0 1, gauge p x E ≤ c * x) : Tendsto (thinAt p · E) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero' (g := (c * ·)) (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Icc_mem_nhdsGT one_pos) fun x m =>
    (le_add_of_nonneg_right (mul_nonneg m.1 (size_nonneg ..))).trans (h x m)) (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)))

variable (X t p b) in
structure IsFull : Prop where
  ample : IsAmple (X.self.all.rich H) p
  nonneg : 0 ≤ p.1
  pos : 0 < b
  le ⦃Y : X.Over⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (Y.all.axes H).Mod R⦄ : IsSoft p E → |t E.obj.chi| ≤ b * size p E

variable (t p N c) in
structure Extends (σ : GrMod (Y.all.deg H) (Spaces R) → ℝ) : Prop where
  sum (M M' : GrMod (Y.all.deg H) (Spaces R)) : σ (M ⊞ M') = σ M + σ M'
  near {M M' : GrMod (Y.all.deg H) (Spaces R)} {η : ℝ} (f : M ⟶ M') : (∀ n ∈ Finset.Icc 1 N, isoError (f.app (n • p)) ≤ η) → |σ M - σ M'| ≤ c * η
  rows {Q : (Y.all.axes H).Mod R} {η : ℝ} : IsSoft p Q → (∀ n ∈ Finset.Icc 1 N, irreg Q (n • p) ≤ η) → |σ (coh 0 Q) - t Q.obj.chi| ≤ c * η

variable (d) in
theorem exists_extends [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {t : Test H} {p b}, IsFull X p t b →
    ∀ (Y : X.Over) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ, Extends (Y := Y) (R := R) p t N (b * N) σ :=
  (Far.Line.exists_isTestExtension d).mono fun N h P _ X H t p b full Y R _ _ _ => by
    obtain ⟨σ, k⟩ := h (l := ⟨⟨Y.all.rich H, ⟨R⟩⟩, Transport.Frame.moves Y H, p, full.ample, ⟨Far.Line.equations Y.all H, ∅, ∅⟩⟩) (t := fun E => t E.obj.chi) rfl ⟨nofun, nofun⟩
      (fun _ _ _ e _ _ _ => (congrArg t (funext fun a => chi_additive (Y.all.axes H) R a e)).trans (map_add t ..)) full.pos.le fun _ k => full.le ((isSoft_iff full.nonneg).2 k.thick)
    exact ⟨σ, k.sum, fun f l => (k.near f l).trans_eq (mul_assoc ..).symm, fun s l => (k.rows ⟨(isSoft_iff full.nonneg).1 s, nofun, nofun⟩ l).trans_eq (mul_assoc ..).symm⟩

variable {σ : GrMod (Y.all.deg H) (Spaces R) → ℝ}

theorem parts_le {Z S : GrMod (Y.all.deg H) (Spaces R)} {Q : (Y.all.axes H).Mod R} {u : Z ⟶ S} {v : Z ⟶ coh 0 Q} (h : isoError (u.app g) + isoError (v.app g) + irreg Q g ≤ η) :
    isoError (u.app g) ≤ η ∧ isoError (v.app g) ≤ η ∧ irreg Q g ≤ η ∧ len ((coh 0 Q).obj g) + irreg Q g ≤ len (S.obj g) + η := by
  have := Transport.Frame.irreg_nonneg Q g; have x := abs_le.1 (abs_len_sub_le (u.app g)); have y := abs_le.1 (abs_len_sub_le (v.app g))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Extends.span (h : Extends p t N c σ) {Z S : GrMod (Y.all.deg H) (Spaces R)} {Q : (Y.all.axes H).Mod R} (u : Z ⟶ S) (v : Z ⟶ coh 0 Q) (soft : IsSoft p Q)
    (l : ∀ n ∈ Finset.Icc 1 N, isoError (u.app (n • p)) + isoError (v.app (n • p)) + irreg Q (n • p) ≤ η) : |σ S - t Q.obj.chi| ≤ 3 * (c * η) := by
  replace l (n m) := parts_le (l n m)
  have x := abs_le.1 (h.near u (l · · |>.1)); have y := abs_le.1 (h.near v (l · · |>.2.1)); have z := abs_le.1 (h.rows soft (l · · |>.2.2.1))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem dom_row (nef : IsConvex p.1) {n : ℕ} (l : n ≤ K) : Dom (Y.all.rich H) (K • p) (n • p) :=
  Nat.cast_smul_eq_nsmul ℝ n p ▸ .of_abs nef (by rwa [Nat.abs_cast])

theorem Extends.value_comparison_of_near (h : Extends p t N c σ) (nef : IsConvex p.1) (l : N ≤ K) (f : FormsAsCovers.Rate.Fast.HasRows M) : IsNearThickComplex₂ p K η M χ → |σ (sp f) - t χ| ≤ 3 * (c * η)
  | ⟨_, _, ⟨_, u, v, k⟩, soft, e⟩ => e ▸ h.span u v soft fun _ m => k _ (dom_row nef (le_trans (Nat.cast_le.2 (Finset.mem_Icc.1 m).2) l))

variable (d) in
theorem exists_flat [NeZero d] (K : ℝ) : ∃ w : ℝ, ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {p χ t b η} (L : Flat fun _ => M),
    IsFull X p t b → 0 ≤ η → IsNearThickComplex₂ p w η M χ → IsFirm p w M → ∃ χ', IsNearThickComplex₂ p K (C * η) (spread L.mod) χ' ∧ |t χ' - t χ| ≤ b * (C * η) := by
  obtain ⟨J, ext, far⟩ := ((exists_extends d).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop K)).exists
  obtain ⟨N, C, larger⟩ := RegularPairs.exists_larger d J
  refine ⟨max (N + d + 1) J, (1 + 3 * J) * (C + 1), one_le_mul_of_one_le_of_one_le (by simp) (by simp), fun {P _ X Y H M p χ t b η} L full η0 k firm => ?_⟩
  have am : IsAmple (Y.all.rich H) p := full.ample
  have pos := full.nonneg
  replace firm : IsFirm p N M := fun ε z => (firm ε z).mono fun _ h c k => h c (k.of_le am.nef (le_max_of_le_left (by linarith only [d.cast_nonneg (α := ℝ)])))
  obtain ⟨χ', wide⟩ := larger (W := L.wide) Transport.Frame.value_central (Far.Line.wideMoves Y H) (Y.isProper_constantSectionMap H) am ((k.old L).mono am.nef (le_max_left ..) le_rfl) (firm.wide L pos)
  obtain ⟨σ, h⟩ := ext full Y Y.flat.Cᵐᵒᵖ
  have x := abs_le.1 (h.value_comparison_of_near am.nef (le_max_right ..) (k.old L).1 (k.old L))
  have y := abs_le.1 (h.value_comparison_of_near (M := L.old) am.nef le_rfl (k.old L).1 (χ := χ') (wide.res (Y.isProper_constantSectionMap H) (fun _ => rfl) rfl pos))
  exact ⟨χ', ((wide.res (Y.isProper_flat H) (fun _ => rfl) rfl pos).spread pos).mono am.nef far (by linarith only [show 0 ≤ (1 + 3 * J * (C + 1)) * η by positivity]),
    have z : 0 ≤ b * ((C + 1) * η) := mul_nonneg full.pos.le (by positivity)
    abs_le.2 ⟨by linarith only [x, y, z], by linarith only [x, y, z]⟩⟩

end FormsAsCovers.Summit.Far.Spare

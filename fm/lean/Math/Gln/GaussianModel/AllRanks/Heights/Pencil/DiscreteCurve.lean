import Gln.GaussianModel.AllRanks.Heights.Pencil.Defs
import Gln.GaussianModel.AllRanks.Line.OrdinaryLines
import Gln.GaussianModel.MaassForms.Curve.Ideals

noncomputable section
namespace Grand.Pencil
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {S P : Type} [AddCommGroup S] [Countable S] [MulAction (Steps S) P] [LocallyFree (Steps S) P] {κ : ℝ}

variable (S) in
def dot (κ : ℝ) : Profile (Steps S) := pointDiv (0 : S) κ

open Classical in
theorem dot_apply (g) : dot S κ g = if g = 1 then max κ 0 else 0 := pointDiv_apply (0 : S) g κ

open Classical in
theorem about_dot (x y : P) : (dot S κ).about x y = if y = x then max κ 0 else 0 := by
  split_ifs with e
  · simpa [e, dot_apply] using Divisor.about_eq_single (ψ := dot S κ) (x := x) (u := 1) fun v p _ => by rw [dot_apply] at p; grind
  · refine (Divisor.nonneg ..).antisymm' (not_lt.1 fun p => ?_)
    obtain ⟨u, q, rfl⟩ := Divisor.about_pos.1 p
    simp [dot_apply, show u ≠ 1 by rintro rfl; simp at e] at q

theorem about_dot_eq (x : S) : (dot S κ).about x = pointDiv x κ := by classical ext; rw [about_dot, pointDiv_apply]

theorem mass_dot : (dot S κ).mass = max κ 0 := mass_pointDiv (0 : S) κ

theorem exists_line_of_curve [Infinite S] {k : Lin} [Tensor k] [Complete k] [IsRich k] (C : Maass.Curve k (Steps S) S) (b : C.bound = 0) :
    ∃ Λ : Line k S, ∀ T ∈ C.frames, 0 ≤ T.width → ∀ κ ≥ 0,
      ∃ Y, Λ.Member T.sites (T.unit * (κ * T.width)) (2 * T.unit) (fun x => T.K (pointDiv x κ)) Y := by
  obtain ⟨Ω, _, _, P, _, _, ⟨F⟩⟩ := C.exists_functionField
  have n {ι : Type} [Finite ι] (X : k.Sub ι) : Neutral (F.ext.emb X) := F.world.neutral_iff.2 (F.const_eq ▸ ⟨X, trivial, rfl⟩)
  let Λ : Line k S := ⟨Ω, F.ext.emb, n, fun x => F.world.div ((dot S 1).about (F.ext.pt x)), fun _ => F.world.div_nonneg _,
    fun x => by simp [F.world.divisorDegree_div ((F.rational x).div _), mass_dot], fun x y n => by
      dsimp only; rw [← F.world.div_inf, ← map_zero F.world.div]; congr 1; ext z
      have := F.ext.injective.ne n
      simp [about_dot]; grind⟩
  refine ⟨Λ, fun T m w κ z => ?_⟩
  have M : F.ext.frame T ∈ F.var.frames := F.frames_eq ▸ ⟨T, m, rfl⟩
  have u := T.unit_pos
  have B := F.world.bdl_iff.2 (F.var.subbundle_kernel M (dot S κ))
  refine ⟨(F.ext.frame T).K ((dot S κ).about F.var.pt), F.ext.sites_eq m ▸ (F.ext.frame T).on_K _, fun _ => T.on_K _, B,
    (F.world.ht_eq _).trans_le ((F.var.ht_K_le M (F.ext.width_eq m ▸ w) _).trans_eq ?_), by positivity, fun x θ p => ?_⟩
  · simp [F.bound_eq, b, mass_dot, z, F.ext.width_eq m, F.ext.unit_eq m]
  have o := Λ.posDiv x p
  change PosDiv (θ • F.world.div _) at o
  change distAt (θ • F.world.div _) _ (F.ext.emb _) ≤ _
  have l := F.world.vanishes_of_isBox (ψ := dot S κ) M ((F.rational x).div (dot S (κ - θ))) ((F.rational x).div (θ • dot S 1)) fun y y' => by
    simp [Divisor.about_smul, about_dot, p.le]; grind
  rw [Divisor.about_smul, F.world.div_smul _ p.le, F.ext.K_about m, about_dot_eq] at l
  generalize θ • F.world.div _ = V at o l ⊢
  have r : rk ((F.ext.frame T).K ((dot S κ).about F.var.pt)) = rk (T.K (pointDiv x κ)) := by simp [Frame.rk_K, mass_dot, F.ext.width_eq m, F.ext.unit_eq m]
  have e := Ideals.divisorDegree_mul_excess_red o.nonneg B (n (T.K (pointDiv x (κ - θ)))).1
  rw [Sheaf.len_of_le (l.trans (sup_le_sup_left (by simp) _)), mul_eq_zero, or_iff_right o.pos.ne', excess_eq_zero₂] at e
  have key (A B : (Red V).Sub Unit) : dist A B = 2 * exc A B + rk B - rk A := by rw [dist_eq_excess_add_excess, exc, exc, sup_comm]; ring
  rw [distAt_eq o, key, Spec.rk_eq, Spec.rk_eq, r, Emb.rk_eq, add_sub_cancel_right, mul_assoc]
  gcongr
  grw [e, Spec.excess_spec_le, Emb.excess_hom_eq, excess_of_ge₂ (T.K_anti fun y => by classical simp only [pointDiv_apply]; grind), T.rk_K, T.rk_K, ← mul_sub]
  gcongr; simp only [mass_pointDiv]; grind

end Grand.Pencil

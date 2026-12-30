import Gln.AnabelianGeometry.PadicSection.Index.Obstruction
import Gln.AnabelianGeometry.PadicSection.Index.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.GaloisModel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv deg)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y)
  {D E : Dv (PadicAlgCl p) Y.F} {x y : J Y} {N : ℕ}

private theorem rep_sub (hx : Rep x D) (hy : Rep y E) : Rep (x - y) (D - E) := by
  simpa only [sub_eq_add_neg] using divisorClass_rep_add hx (divisorClass_rep_neg hy)

private theorem rep_nsmul (hx : Rep x D) (N : ℕ) : Rep (N • x) (N • D) := by
  simpa only [natCast_zsmul] using rep_zsmul hx N

private theorem rep_eq_iff (hx : Rep x D) (hy : Rep y E) : x = y ↔ D - E ∈ PrincipalDivisors₂ Y :=
  (divisorClass_eq_iff_isDiv_sub_of_rep hx hy).trans (mem_Pr_iff_exists_isDiv _).symm

private theorem exists_rep_iff : (∃ x : J Y, Rep x D) ↔ deg D = 0 := ((divisorClassRepresentation_holds _ Y).2.1 D).symm

def kummerCocycles (N : ℕ) : AddSubgroup (M.Γ → J Y) :=
  .ofSub {z | M.IsKummerCocycle N z}
    ⟨0, 0, zero_mem _, 0, by simp, fun γ => by simpa using AbsoluteGrothendieck.GoodReductionLogForms.pic_zero⟩ <| by
      rintro z ⟨D, hD, E, hE, hz⟩ z' ⟨D', hD', E', hE', hz'⟩
      refine ⟨D - D', sub_mem hD hD', E - E', ?_, fun γ => ?_⟩
      · rw [smul_sub, sub_sub_sub_comm]
        exact sub_mem hE hE'
      · rw [map_sub, sub_sub_sub_comm, ← sub_eq_add_neg]
        exact rep_sub (hz γ) (hz' γ)

private theorem isCocycle_of_mem {z : M.Γ → J Y} (h : z ∈ M.kummerCocycles N) :
    M.IsCocycle N z := by
  obtain ⟨D, hD, E, hE, hz⟩ := h
  refine ⟨fun γ => ?_, (IsLocallyConstant.iff_eventually_eq _).2 fun γ => ?_, fun σ τ => ?_⟩
  · rw [rep_eq_iff (rep_nsmul (hz γ) N) AbsoluteGrothendieck.GoodReductionLogForms.pic_zero, sub_zero, smul_sub]
    have := sub_mem (M.act_mem_principal γ hE) hE
    rwa [map_sub, map_nsmul, hD γ, sub_sub_sub_cancel_right] at this
  · filter_upwards [(M.isLocallyConstant_act E).eventually_eq γ] with δ hδ
    exact divisorClass_eq_of_rep_of_rep (hδ ▸ hz δ) (hz γ)
  · refine divisorClass_eq_of_rep_of_rep (hz _) ?_
    have := divisorClass_rep_add (hz σ) (M.rep_act σ (hz τ))
    rwa [map_sub, sub_add_sub_cancel', ← act_mul] at this

private theorem mem_kummerCocycles (h : M.IsUnobstructedMod N) (hx : N • x ∈ M.points) :
    (fun γ => aJ (M.ρ γ) x - x) ∈ M.kummerCocycles N := by
  obtain ⟨y, hy, D, hD, hrep⟩ := h _ hx
  obtain ⟨E, hE⟩ := exists_divisorClass_rep (x - y)
  refine ⟨D, hD, E, (rep_eq_iff (rep_nsmul hE N) hrep).1 (smul_sub _ _ _), fun γ => ?_⟩
  have := rep_sub (M.rep_act γ hE) hE
  rwa [map_sub, hy γ, sub_sub_sub_cancel_right] at this

private theorem exists_division (hN : 1 ≤ N) {d : ℤ} (hd : deg D = N * d) :
    ∃ E, deg E = d ∧ N • E - D ∈ PrincipalDivisors₂ Y := by
  obtain ⟨V⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_place (k := PadicAlgCl p) (F := Y.F)
  obtain ⟨x, hx⟩ := (exists_rep_iff (D := D - N • Finsupp.single V d)).2 (by
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_sub, Finsupp.smul_single, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_single, hd, nsmul_eq_mul, sub_self])
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.PicTorsionPairing.picZeroDivisibleCharZero_holds _ Y N hN x
  obtain ⟨E, hE⟩ := exists_divisorClass_rep y
  refine ⟨E + Finsupp.single V d, ?_, ?_⟩
  · rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_add, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_single, exists_rep_iff.1 ⟨y, hE⟩, zero_add]
  · rw [smul_add, ← sub_sub_eq_add_sub]
    exact (rep_eq_iff (rep_nsmul hE N) hx).1 hy

theorem exists_rationalClass {n r : ℕ} (hn : n.Prime) {e} (he : IsWeilPairing (Y := Y) e)
    (tate : M.TateBound n) (isotropic : M.KummerIsotropic) (mattuck : M.MattuckBound n)
    (hu : M.IsUnipotent n r) (h : M.IsUnobstructedMod (n ^ r)) (hD : D ∈ M.rationalDivisors)
    {d : ℤ} (hd : deg D = (n ^ r : ℕ) * d) : ∃ E, deg E = d ∧ ∀ γ, M.act γ E - E ∈ PrincipalDivisors₂ Y := by
  have hN : 1 ≤ n ^ r := pow_pos hn.pos r
  obtain ⟨hfin, hcard⟩ := tate r e (M.kummerCocycles (n ^ r)) he hu
    (fun _ => M.isCocycle_of_mem) fun z hz z' hz' => isotropic _ e z z' hN he hz hz'
  have hfin : (M.kummerCocycles (n ^ r) : Set (M.Γ → J Y)).Finite := hfin
  have heq : (fun (x : J Y) (γ : M.Γ) => aJ (M.ρ γ) x - x) '' {x | n ^ r • x ∈ M.points} =
      M.kummerCocycles (n ^ r) := by
    refine hfin.eq_of_subset_of_encard_le' (Set.image_subset_iff.2 fun x => M.mem_kummerCocycles h)
      (le_trans ?_ (mattuck r))
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.2 hcard
  obtain ⟨E, hdeg, hE⟩ := exists_division hN hd
  choose z hz using fun γ => (exists_rep_iff (D := M.act γ E - E)).2 (by simp [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_sub])
  obtain ⟨x, -, hx⟩ := heq.ge (show z ∈ M.kummerCocycles (n ^ r) from ⟨D, hD, E, hE, hz⟩)
  obtain ⟨E', hE'⟩ := exists_divisorClass_rep x
  refine ⟨E - E', by rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_sub, exists_rep_iff.1 ⟨x, hE'⟩, sub_zero, hdeg], fun γ => ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact (rep_eq_iff (hz γ) (rep_sub (M.rep_act γ hE') hE')).1 (congrFun hx γ).symm

end MainClauses.AnabelianReciprocity.PadicSection.Index.GaloisModel

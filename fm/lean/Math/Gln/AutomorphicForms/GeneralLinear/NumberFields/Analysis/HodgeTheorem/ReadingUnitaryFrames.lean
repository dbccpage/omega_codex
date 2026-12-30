import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ReadingFubiniStudyForm

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement ComplexConjugate Filter Topology
open Arakelov.Hodge.Ext (ι pair)
open scoped ContDiff ComplexOrder

noncomputable section
namespace GeneralLinearForms.KahlerHodge
open ConeTangentSpaces

theorem unitaryFrameReading_holds : ExistsUnitaryFrameReading := fun P H pat => by
  obtain ⟨X, _, rep, compact, unit, onto, emb⟩ := exists_points P
  choose u iso range using fun x => exists_frame pat (unit x).1 (unit x).2
  have k (x v) := (range x _).1 ⟨v, rfl⟩
  obtain ⟨ev, e⟩ := exists_ev H rep (fun x => (u x).restrictScalars ℝ) (fun x => (unit x).1) fun x v => (k x v).2
  refine ⟨X, _, compact, ⟨⟨rep, u, ev, unit, onto, emb, iso, range, e, ?_, fun x => ?_, ?_⟩⟩⟩
  · rintro _ ⟨α, a : Basic α, rfl⟩ _ ⟨β, b : Basic β, rfl⟩ (s : ev (res α) = ev (res β))
    refine res_eq.2 fun y h l t => ?_
    obtain ⟨z, rfl⟩ := up.surjective y
    have h' : z ∈ cone P := up_locus.1 h
    obtain ⟨x, c, rfl⟩ := onto z h'
    obtain ⟨l', key⟩ := exists_list (unit x).1 (unit x).2 ((u x).restrictScalars ℝ) (fun v a b => (range x v).2 ⟨a, b⟩) (by rintro rfl; exact h'.1 (by simp)) t
    rw [key α a, key β b, ← e, ← e, s]
  · obtain ⟨α, s⟩ := res_surjective (fubini (S := P.blocks) ())
    rw [← s, e]; exact fubini_eq H (unit x).1 (unit x).2 _ (iso x) (k x) s
  · let q := (Fintype.equivFin (P.Var × P.Var)).symm
    let w (x : X) (t : P.Var × P.Var) : Cov P.d := ((√2⁻¹ : ℝ) : ℂ) • (fderiv ℝ (entry (S := P.blocks) () t.1 t.2) (up (rep x))).comp (amb ((u x).restrictScalars ℝ))
    refine ⟨_, fun x i => w x (q i), fun x i j => ?_, fun i => ?_⟩
    · exact (q.sum_comp fun t => conj (w x t (bs i)) * w x t (bs j)).trans (tight (unit x).2 _ (iso x) (fun v => (k x v).1) i j)
    · refine ⟨_, ⟨_, (Basic.df (smooth_entry () (q i).1 (q i).2)).smul (√2⁻¹ : ℝ), rfl⟩, funext fun x => (e _ x).trans ?_⟩
      rw [Pi.smul_apply, map_smul, Ext.map_ι, map_smul]

end GeneralLinearForms.KahlerHodge

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix
theorem onePunctureDerivations_GO_holds : SurfaceGroupOuterActions.UnboundedOrbitRank := have an := an_holds₂; have li := li_of_an an; have rp := rp_of_an an; have gr := wordGrading_of an li
  unboundedOrbitRank_of_triangularFamily an li rp (ar_of_rp_of_co_of_ld rp (repDeformation_co gr (repDeformation_n1 an rp gr (ns_of_an_of_rp_of_gr an rp gr))) (ld_of_an_of_rp an rp)) (repDeformation_id an rp) (familyThickening_of rp) (yf_of_rp rp)
def derivationsAlongRep {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ)) : Submodule (PS p σ) (X.Q → Matrix n n (PS p σ)) where
  carrier := {D | IsFamilyDerivation ρ D}
  zero_mem' := ⟨fun _ _ _ => continuous_const, fun _ _ => by simp⟩
  add_mem' a b := ⟨fun k l I => (a.1 k l I).add (b.1 k l I), fun x y => by simp only [Pi.add_apply, a.2, b.2]; noncomm_ring⟩
  smul_mem' r D a := ⟨fun k l I => by
    classical
    exact (continuous_finsetSum _ fun _ _ => (a.1 k l _).const_mul _).congr fun q => (MvPowerSeries.coeff_mul I r (D q k l)).symm, fun x y => by simp [a.2]⟩
theorem punctureLoopGood_of_inducedFamilyExists : FamiliesFromGenerators₂ → MovedGeneratorFamilyGood → BoundedOrbitDichotomy → LF → InducedFamilyExists → G0 → PunctureLoopGood := by
  intro rp gd gk lf gv g0 p _ X M O y o j
  obtain ⟨y, rfl⟩ := M.f.surjective y
  suffices h : ∃ c, HasOrbitRank₂ y c j from h.imp fun c => (g0 p X M y c j).2
  by_cases h : M.q y = 1
  swap
  · exact (onePunctureDerivations_GO_holds p M.C _ h j).imp fun c => (g0 p X M y c j).1
  refine (gk p X y).elim (· j) fun ⟨i, k⟩ => False.elim ?_
  obtain ⟨d, m, ρ, D, f, sc, de, d0, tr⟩ := gv p X M ⟨O.toOpenSubgroup.comap M.f.toMonoidHom M.con.2.2.2.1, O.isNormal'.comap _⟩ y
    (by rintro z _ ⟨s, rfl⟩ u; exact o (M.f z) _ ⟨s, rfl⟩ (by simpa using u))
  obtain ⟨⟨r, tk⟩, g⟩ := gd p X _ _ ρ f
  obtain ⟨s, D', s0, de', d1, zr⟩ := lf p X _ _ ρ f M r D tk sc de d0
  obtain ⟨s', t, c, s1, cs, e⟩ := ((g M r i (by simp) tk).2 D' de').2 d1
  obtain ⟨-, cw', -, -, un, -⟩ := rp.2 p X _ _ r tk.1
  choose l lc lm lz using A.exists_coordinate_hom_dual_to_generators M.C.pro M.C.sf
  let L a q : ℂ_[p] := algebraMap ℚ_[p] _ (l a (M.q q))
  have a1 : (fun q => t q • r q) ∈ derivationsAlongRep r := by
    convert sub_mem ((derivationsAlongRep r).smul_mem s' de') (sum_mem fun w (_ : w ∈ c.support) => (derivationsAlongRep r).smul_mem (c w) (cw' w)) using 1
    exact funext fun q => by rw [Pi.sub_apply, Pi.smul_apply, e, Finset.sum_apply]; exact (add_sub_cancel_right _ _).symm
  have a2 : (∑ a, t (M.z a) • fun q => L a q • r q) ∈ derivationsAlongRep r := sum_mem fun a _ => (derivationsAlongRep r).smul_mem _
    ⟨fun k l I => (((continuous_algebraMap _ _).comp (continuous_subtype_val.comp ((lc a).comp M.con.2.1))).mul (tk.1 k l I).1).congr fun _ => rfl,
      fun x y => by simp [L, lm, add_smul]⟩
  have a3 := congrFun ((un _).unique ⟨a1, rfl⟩ ⟨a2, funext fun b => by
    obtain ⟨b, rfl⟩ := M.e.surjective b
    have : ∀ a, L a (X.z (M.e b)) = if a = b then 1 else 0 := fun a => by
      rw [show L a (X.z (M.e b)) = algebraMap ℚ_[p] _ (l a (M.C.z b)) from congrArg (fun q => algebraMap ℚ_[p] ℂ_[p] (l a q)) (congrFun M.cap.1 b), show l a (M.C.z b) = _ from lz a b]
      split_ifs <;> simp
    simp [this, -Fintype.sum_sum_type]⟩) y
  have l1 : ∀ a, L a y = 0 := fun a => by simp [L, h, show l a 1 = 0 by simpa using lm a 1 1]
  simp only [Finset.sum_apply, Pi.smul_apply, l1, zero_smul, smul_zero, Finset.sum_const_zero] at a3
  have a4 := congrArg trace (e y)
  rw [a3, zero_add, Finsupp.sum, trace_sum, Finset.sum_eq_zero fun w u => by rw [trace_smul, k _ _ r w tk.1 (cs w u), smul_zero], trace_smul] at a4
  refine mul_ne_zero s0 tr ((trace_smul s (D y)).symm.trans (funext fun I => ?_))
  exact ((map_sum (MvPowerSeries.coeff I) _ _).trans (Finset.sum_congr rfl fun a _ => zr y a a I)).trans
    ((map_sum (MvPowerSeries.coeff _) _ _).symm.trans (congrArg (MvPowerSeries.coeff _) ((mul_eq_zero.1 a4).resolve_left s1)))
end ProPGrothendieck.SurfaceGroupOuterActions.K

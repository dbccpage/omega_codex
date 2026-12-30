import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GluedExtensionDatum

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ IsContinuousIsoOver)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem gluedExtension_datum_of_hypotheses (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hV : VertexStabilisersAreCurveGroups p) (hF : Fix_Cut p) :
    ClosedProPSurfaceNodal.Re_Cut p := by
  intro hp Γ k S B _ _ _ _ _ _ pr y Q E _ _ _ _ _ _ π i t J α β g α' β' δ ε C ψ hε hL hQ hG hi hH hGd hN
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hG.1
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hL v).1.2.1.2.1
  have hJ := hG.2.2.2.2.1
  have hic := hG.2.2.2.1.1
  obtain ⟨h1, h2, -⟩ := hF hp Γ k 0 S B pr y Q E π i t J α β g (fun _ => 1) (fun _ => 1) (nl _) (fun v => (hL v).1.2) hG hi
  have hm : ∀ v γ, J v γ ∈ VertexStabiliser₂ (grd y α β i t).gr v := fun v γ => ⟨h1 ▸ Subgroup.mem_top _, h2 v γ⟩
  have hb : ∀ v, Function.Bijective ((J v).codRestrict _ (hm v)) := fun v => by
    refine ⟨(injective_iff_map_eq_one _).2 fun γ hγ => ?_, fun a => ?_⟩
    · have e1 : J v γ = 1 := congrArg Subtype.val hγ
      have e2 : γ ∈ (pr v).ker := by rw [MonoidHom.mem_ker, ← (hJ v).2.1, e1, map_one]
      have e3 : i v ⟨γ, e2⟩ = i v 1 := Subtype.ext (by rw [← (hJ v).2.2, map_one]; exact e1)
      exact congrArg Subtype.val (hi v e3)
    · obtain ⟨γ, hγ⟩ := (hL v).1.2.1.2.2.1 (π a)
      have e1 : (a : E) * (J v γ)⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, (hJ v).2.1, hγ, mul_inv_cancel]
      obtain ⟨d, hd⟩ := as_kerEv hS hp hH hGd hN (a := ⟨_, e1⟩) (v := v)
        (Subgroup.mul_mem _ a.2 (Subgroup.inv_mem _ (hm v γ)))
      refine ⟨d * γ, Subtype.ext ?_⟩
      change J v (d * γ) = a
      rw [map_mul, (hJ v).2.2, hd, inv_mul_cancel_right]
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ∀ v, B v ≃* VertexStabiliser₂ (grd y α β i t).gr v, ∀ v γ, (Θ v γ : E) = J v γ :=
    ⟨fun v => MulEquiv.ofBijective _ (hb v), fun _ _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ v, (pr v).ker ≃* (grd y α β i t).gr.D v, ∀ v d, (φ v d : π.ker) = i v d :=
    ⟨fun v => MonoidHom.ofInjective (hi v), fun _ _ => rfl⟩
  obtain ⟨C', h', hC'⟩ := (hV hp Γ E π g α' β' k _ ε hH hGd hN hε).2.2.2
  have hy : ∀ v c, φ v (y v c) = yAt (grd y α β i t).gr v c := fun v c =>
    Subtype.ext ((hφ v _).trans (imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v c).symm)
  have hι : ∀ v d, Θ v ((pr v).ker.subtype d) = inc (grd y α β i t).gr v (φ v d) := fun v d =>
    Subtype.ext (by rw [hΘ, as_inc_val, hφ]; exact (hJ v).2.2 d)
  have hcD := compactSpace_vertexGroup hH hGd
  have hcE := compactSpace_vertexStabiliser hS hp hH hGd hN
  have hφc : ∀ v, Continuous (φ v) := fun v => continuous_induced_rng.2 ((hic v).congr fun d => (hφ v d).symm)
  have key := fun v => hIs hI hp _ _ _ (C v) _ _ _ (δ.h v) _ _ _ _ (C' v) _ _ _ (h' v) _ ε 1 (Θ v) (φ v)
    (Equiv.refl _) 1 hε (hL v).1.1 (vertexCurve_hypothesis_of_hyperbolic (hL v).1.2.1) (hC' v) (curveHypotheses_vertexStabiliser hS hp hH hGd hN v)
    (continuous_induced_rng.2 ((hJ v).1.congr fun d => (hΘ v d).symm)) (hι v)
    (fun e => by rw [as_prj, hΘ, (hJ v).2.1, one_mul, inv_one, mul_one]; rfl)
    (fun c => ⟨1, by
      rw [inv_one, one_mul, mul_one, hy]
      obtain ⟨w, hw⟩ := exists_padicPower (curveHypotheses_vertexStabiliser hS hp hH hGd hN v).2.2.2.2.2.1 (yAt (grd y α β i t).gr v c) 1
      exact padicPower_one_self hw⟩)
  obtain rfl : h' = δ.h := funext fun v => by
    have a2 := (key v).1
    unfold chG at a2
    rw [map_one, Units.val_one, mul_one, mul_one] at a2
    exact Units.ext a2.symm
  choose ψ' T k1 k2 k3 k4 k5 using fun v => (key v).2
  refine ⟨C', hC', fun v => (ψ' v).symm.trans (ψ v), fun v => identifiesCurve_symm_trans (Θ v) (hL v).2 (k1 v)
    (fun e => ((congrArg π (hΘ v e)).trans ((hJ v).2.1 e) :)) (fun e => as_equiv (hL v).1.1 (hC' v) (k2 v) (k3 v e)) (k4 v),
    fun e => ?_⟩
  obtain ⟨hE, O1, O2, κ1, κ2, o1, o2, c1, c2, hθ⟩ := hQ e
  obtain ⟨O1', a1, -, a2⟩ := as_tr (ε := ε) (k1 _) ⟨k2 _, k3 _, hι _⟩ (k4 _ (S.ft e)) (as_cyc_iff (φ _) (hφc _) (hy _ _)) o1
  obtain ⟨O2', b1, -, b2⟩ := as_tr (ε := ε) (k1 _) ⟨k2 _, k3 _, hι _⟩ (k4 _ (S.fo e)) (as_cyc_iff (φ _) (hφc _) (hy _ _)) o2
  refine ⟨O1', O2', _, _, a1, b1, a2 _ _ c1, b2 _ _ c2, fun γ γ' hγ hγ' => ?_⟩
  obtain ⟨η, hη, e1⟩ := re_edge hE (hJ _).1 (hJ _).2.1 ((hJ _).2.2 _) (A := St (grd y α β i t).gr (S.ft e).1)
    (by unfold St; rw [h1, top_inf_eq]; rfl) ((hS hp Γ E π g α' β' k _ hH hGd hN).2.2.2.2.2.2.1 _).2.2.2.1 hγ
  have e2 : γ = Θ _ η.1 := Subtype.ext (by rw [hΘ, e1])
  have e3 : γ' = Θ _ η.2 := Subtype.ext (by
    rw [hΘ, hγ', ← e1, ← hG.2.2.2.2.2 e η hη]
    change (t e : E)⁻¹ * _ * t e = _
    group)
  have e4 := hθ η hη
  rw [← (hJ _).2.1, e1] at e4
  beta_reduce
  rw [e4, e3, e2, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal

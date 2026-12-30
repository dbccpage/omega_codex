import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.KummerCocycleTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.VertexCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GluedExtensionCurves

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
open AbsoluteGrothendieck.MarkedGraphOfGroups (as_prj as_inc_val as_cyc_iff)
variable {p : ℕ} [Fact p.Prime]

theorem isAffineHyperbolicExtension_of_hyp {Γ : Subgroup (padicAbsGaloisGroup p)} {B J : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {pr : B →* Γ} {y : J → pr.ker} {g m : ℕ} {α β : Fin g → pr.ker} {ev : Fin m ≃ J}
    (h : IsAffineMarkedExtension p pr α β fun j : Fin m => y (ev j)) : IsAffineHyperbolicExtension pr.ker.subtype (Γ.subtype.comp pr) y g := by
  refine ⟨continuous_subtype_val, Subtype.val_injective, continuous_subtype_val.comp h.2.1, ?_, ?_,
    m, α, β, _, ev, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun j => ⟨1, by rw [one_mul, inv_one, mul_one]⟩⟩
  · convert h.1 using 2
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h.2.2.1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · rw [Subgroup.range_subtype, ← MonoidHom.comap_ker, Subgroup.ker_subtype]
    rfl

theorem re_main (hIs : ExtensionIsoFromTowers p) (hV : Crv_Cut p) (hB : SpecialCaseStatement p) : Re_Cut p := by
  intro hS hp Γ k n S B _ _ _ _ _ _ pr y Q E _ _ _ _ _ _ π i t J α β g α' β' x δ ε C ψ hε hL hQ hG hi h0 hN h2
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hG.1
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hL v).1.2.2.1
  have hH : MarkedSurfaceExtensionHypotheses p π α' β' x := ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2,
    (hB hp Γ E π g n α' β' x k _ h0 hN).1⟩
  have hJ := hG.2.2.2.1
  have hic := hG.2.2.1.1
  have hm : ∀ v γ, J v γ ∈ VertexStabiliser₂ (grd y α β i t).gr v := fun v γ => (h2 v).2 ▸ ⟨γ, rfl⟩
  have h1 : E1 (grd y α β i t).gr = ⊤ := top_le_iff.1 fun a _ => by
    obtain ⟨γ, hγ⟩ := (hL 0).1.2.2.2.1 (π a)
    have e1 : a * (J 0 γ)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, (hJ 0).2.1, hγ, mul_inv_cancel]
    have := Subgroup.mul_mem _ ((hS hp Γ E π g n α' β' x k _ h0 hN).2.2.2.2.2.1 e1) (hm 0 γ).1
    rwa [inv_mul_cancel_right] at this
  have hb : ∀ v, Function.Bijective ((J v).codRestrict _ (hm v)) := fun v =>
    ⟨fun a b h => (h2 v).1 (congrArg Subtype.val h), fun a => by
      obtain ⟨γ, hγ⟩ : (a : E) ∈ (J v).range := (h2 v).2.ge a.2
      exact ⟨γ, Subtype.ext hγ⟩⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ∀ v, B v ≃* VertexStabiliser₂ (grd y α β i t).gr v, ∀ v γ, (Θ v γ : E) = J v γ :=
    ⟨fun v => MulEquiv.ofBijective _ (hb v), fun _ _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ v, (pr v).ker ≃* (grd y α β i t).gr.D v, ∀ v d, (φ v d : π.ker) = i v d :=
    ⟨fun v => MonoidHom.ofInjective (hi v), fun _ _ => rfl⟩
  obtain ⟨C', h', hC'⟩ := hV hS hp Γ E π g n α' β' x k _ ε h0 hN hε
  have hy : ∀ v c, φ v (y v c) = yAt (grd y α β i t).gr v c := fun v c =>
    Subtype.ext ((hφ v _).trans (NodalDataConverse.imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v c).symm)
  have hι : ∀ v d, Θ v ((pr v).ker.subtype d) = inc (grd y α β i t).gr v (φ v d) := fun v d =>
    Subtype.ext (by rw [hΘ, as_inc_val, hφ]; exact (hJ v).2.2 d)
  have hcD := compactSpace_vertexGroup₂ hH hN
  have hcE := compactSpace_vertexStabilizer hS hp hH hN
  have hφc : ∀ v, Continuous (φ v) := fun v => continuous_induced_rng.2 ((hic v).congr fun d => (hφ v d).symm)
  have key := fun v => hIs hp _ _ _ (C v) _ _ _ (δ.h v) _ _ _ _ (C' v) _ _ _ (h' v) _ ε 1 (Θ v) (φ v)
    (Equiv.refl _) 1 hε (hL v).1.1 (isAffineHyperbolicExtension_of_hyp (hL v).1.2) (hC' v) (vertex_isAffineHyperbolicExtension hS hp hH hN v)
    (continuous_induced_rng.2 ((hJ v).1.congr fun d => (hΘ v d).symm)) (hι v)
    (fun e => by rw [as_prj, hΘ, (hJ v).2.1, one_mul, inv_one, mul_one]; rfl)
    (fun c => ⟨1, by
      rw [inv_one, one_mul, mul_one, hy]
      exact profinitePow_one_self _⟩)
  obtain rfl : h' = δ.h := funext fun v => by
    have a2 := (key v).1
    rw [profiniteCyclotomicChar_one, mul_one, mul_one] at a2
    exact Units.ext a2.symm
  choose ψ' T k1 k2 k3 k4 k5 using fun v => (key v).2
  refine ⟨C', hC', fun v => (ψ' v).symm.trans (ψ v), fun v => NodalDataConverse.identifiesCurve_symm_trans (Θ v) (hL v).2 (k1 v)
    (fun e => ((congrArg π (hΘ v e)).trans ((hJ v).2.1 e) :)) (fun e => field_iso_equivariant (hL v).1.1 (hC' v) (k2 v) (k3 v e)) (k4 v),
    fun e => ?_⟩
  obtain ⟨hE, O1, O2, κ1, κ2, o1, o2, c1, c2, hθ⟩ := hQ e
  obtain ⟨O1', a1, -, a2⟩ := kummerCocycle_transport (ε := ε) (k1 _) ⟨k2 _, k3 _, hι _⟩ (k4 _ (S.ft e)) (as_cyc_iff (φ _) (hφc _) (hy _ _)) o1
  obtain ⟨O2', b1, -, b2⟩ := kummerCocycle_transport (ε := ε) (k1 _) ⟨k2 _, k3 _, hι _⟩ (k4 _ (S.fo e)) (as_cyc_iff (φ _) (hφc _) (hy _ _)) o2
  refine ⟨O1', O2', _, _, a1, b1, a2 _ _ c1, b2 _ _ c2, fun γ γ' hγ hγ' => ?_⟩
  obtain ⟨η, hη, e1⟩ := NodalDataConverse.re_edge hE (hJ _).1 (hJ _).2.1 ((hJ _).2.2 _) (A := St (grd y α β i t).gr (S.ft e).1)
    (by unfold St; rw [h1, top_inf_eq]; rfl) ((hS hp Γ E π g n α' β' x k _ h0 hN).2.2.2.2.2.2.2.1 _).2.2.2.1 hγ
  have e2 : γ = Θ _ η.1 := Subtype.ext (by rw [hΘ, e1])
  have e3 : γ' = Θ _ η.2 := Subtype.ext (by
    rw [hΘ, hγ', ← e1, ← hG.2.2.2.2 e η hη]
    change (t e : E)⁻¹ * _ * t e = _
    group)
  have e4 := hθ η hη
  rw [← (hJ _).2.1, e1] at e4
  beta_reduce
  rw [e4, e3, e2, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.BundleForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Descent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Site
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Torus
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.GaussianDefs
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory SliceTheory.Can Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [NormedAlgebra (Ultra ℂ_[p]) C]
  [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {Q : Finset D.Probe} {𝒯 : Fam.Tower D X.Λ}

variable [Fam.IsIso D.B]

theorem GaussAt.pureOver {x : Fam.Pt p X.Λ} {ι : x.C.WW →+* C} {P : Mod.Point V 𝔏 ι} {T N} {s : (G.Can.BundledLayer.K D.toR).Splits Q} (g : GaussAt 𝒯 P T s N)
    (inj : Injective ι) {L : D.Layer} (sf : L.Safe) (sp : L.Splits Q) (l : N ≤ L.U) {S : LagrangianBundles.Lev D} (sub : S.S ⊆ T.S)
    (wide : Multivectors.Wide D.B D.pR (Fam.Ch.res (Fam.br D false) L.le_K) (S.plus Q)) : LagrangianBundles.PureOver S L Q 𝒯 V x ι := fun h => by
  have at_ := g.isAt _ h l; have ok := at_.ok
  refine ⟨𝔏, _, _, P.mv ok false, subset_rfl, fun U _ le => at_.theta _ U (wide.sub.trans le), fun χ₀ e y arcs => ?_⟩
  have eT : (site P T s).T = T.S ∪ ⋃ q : Q, q.1.w.prime D.K := by simp only [Site.T, Site.P, P.K_eq]
  have : Fact (IsLevel L.U.toSubgroup (T.S ∪ ⋃ q : Q, q.1.w.prime D.K)) := ⟨(T.lv.level.union (System.isPrimeSet_iUnion _)).mono L.le_K⟩
  have le : S.plus Q ⊆ T.S ∪ ⋃ q : Q, q.1.w.prime D.K := Set.union_subset_union_left _ sub
  have toT (g : L.U.toSubgroup) : S.toT L Q (toCl _ (S.plus Q) g) = D.toT S.S ⟨g, L.le_K g.2⟩ := D.toTorus_toCl L.le_K _ g
  obtain ⟨f, hol, ne, down⟩ := exists_down P (κ := L.Places Q) ok inj wide le χ₀ (S.toT L Q) fun w m φ fr z => by
    have np : w ∉ pPlaces p := fun k => m.2 (.inl (S.level.pPlaces_subset k))
    refine (goodElt_frob L.le_K (T.good w (m.1.resolve_right (m.2 ∘ .inr)) np) fr).2 ?_
    rw [toT] at z
    exact (congrArg (D.TorusToGamma S.level.pPlaces_subset) z).trans (map_one _)
  refine ⟨f, hol, ne, ?_⟩
  filter_upwards [((S.isHom_toT L Q).tendsto (C := C)).eventually ((Edge.tendsto_mul _ χ₀).eventually (eventually_all.2 fun v => Multivectors.eventually_good (C := C)
    (β := Multivectors.base D.basic (Fam.Ch.res (Fam.br D false) (P.le ok)) (P.η L.U)) (loc := Multivectors.localToClassGroup D.B L.U (S.plus Q)) (Multivectors.isLocal_edge_locs v)))] with χ good n
  refine down χ n good y (fun J w hw g m => (congrArg (y J) (cl_coe g)).symm.trans (arcs.tame J w hw g m g.2)) ?_
  obtain ⟨n, γ, χ₁, max, half, thru, gauss⟩ := g.gauss
  obtain ⟨j, hj⟩ := max.lift (D.toTorus le_rfl sub) fun q _ => by
    rw [D.toTorus_cl _ _ q.isDeep.isFrob.1]
    exact q.toT_eq_one_of_mem_decomposition (fun m => q.not_good (S.good _ m q.notMem_pPlaces).1) q.isDeep.isFrob.mem_D
  have sL : (lay sf).Splits Q := ⟨sp.distinct, sp.split⟩
  have r : (site P T s).Reps L.U.toSubgroup fun z : L.Places Q => L.marked z.1.1 z.2 := reps P s L.le_K (above_K sL)
  have deep (z : L.Places Q) : (L.marked z.1.1 z.2).IsDeep L.U := by
    have := (layerLine (lay sf) Q z).isDeep_mark L.le_K (le_trans inf_le_left (sL.I_le ((lay sf).place_mem_primesUnderProbes z)))
    rwa [PlaceAboveAuxiliaryPrime.mark_of_split (z := layerLine (lay sf) Q z) (L := L.U) (sL.split' ((lay sf).place_mem_primesUnderProbes z))] at this
  have ap (J) {g} (m : g ∈ L.U.toSubgroup) : (y J).comp (Cl.map le_rfl le) (cl _ _ g) = y J (cl _ _ g) := congrArg (y J) (Cl.map_cl _ _ m)
  obtain ⟨ψ, th, ga, is⟩ : ∃ ψ, (site P T s).Thru ψ ∧ ((site P T s).Gauss L.U.toSubgroup ψ fun z : L.Places Q => L.marked z.1.1 z.2) ∧
      ∀ g, ψ g = χ₁ (cl D.K.toSubgroup T.S g) * χ (j (γ (cl D.K.toSubgroup T.S g))) := by
    have th := thru.mul ⟨Fin n, inferInstance, _, χ.comp j, (max.full P s).hom, (max.full P s).triv, rfl⟩
    have ga := gauss L.U.toSubgroup l ok (L.Places Q) _ r (χ.comp j)
    exact ⟨_, th, ga, fun _ => rfl⟩
  replace is : Mod.IsTwistOnBranch D ψ false ((χ₀ * χ.comp (S.toT L Q)).comp (Cl.map le_rfl le)) := by
    refine ⟨fun _ => rfl, fun g => ?_⟩
    rw [is, hj, D.toTorus_cl _ _ (L.le_K g.2), cl_of_mem (K := D.K.toSubgroup) (L.le_K g.2), ContinuousMonoidHom.coe_comp, comp_apply, map_toCl']
    simp [toT, e, half _]
  have fld : (site P T s).Fld L.U.toSubgroup :=
    ⟨ok, P.wide_mono g.fld.wide g.fld.ok ok l subset_rfl, fun w n => le_trans (g.fld.unram w n) l, fun M k => g.fld.onto M fun _ m => k (l m)⟩
  replace good : ∀ v, Multivectors.Good (P.blk ok false ((χ₀ * χ.comp (S.toT L Q)).comp (Cl.map le_rfl le)) v) := by rw [blk_map]; exact good
  have key := P.pureAt (E := site P T s) (y := fun J => (y J).comp (Cl.map le_rfl le)) ok fld rfl th r (fun z => (deep z).isFrob.1) ga eT is good
    (fun J v a g b c => (ap J c).trans (arcs.tame J v a g b c)) (fun J z => (ap J (deep z).isTau.1.2).trans (arcs.τ J z))
    fun J z => (ap J (deep z).isFrob.1).trans (arcs.φ J z)
  exact key

end ArtinSoluble.L.Purity₂.Tr

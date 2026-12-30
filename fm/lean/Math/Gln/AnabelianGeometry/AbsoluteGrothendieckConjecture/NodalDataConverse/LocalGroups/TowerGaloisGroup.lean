import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.LocalGroups.FixedFieldGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.IsomorphismLifting.AlgebraicClosureIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.UnramifiedElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements

namespace AbsoluteGrothendieck.NodalDataConverse.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lc_tower (hI : In p) {Γ : Subgroup (padicAbsGaloisGroup p)} {J : Type} (X : MarkedFunctionFieldAction p Γ J) {g m : ℕ} (ev : Fin m ≃ J)
    {ε : ℕ → Qb p} (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hX : X.IsMarkedCurveOfGenus g) (hε : CurveSurfaceGroup.Eps p ε)
    (S : Finset (Place (Qb p) X.M)) (hS : ∀ V : Place (Qb p) X.M, V ∈ S ↔ ∃ c : Fin m, X.b (ev c) = V) :
    ∃ (B : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : IsTopologicalGroup B) (_ : CompactSpace B)
      (_ : T2Space B) (_ : TotallyDisconnectedSpace B) (pr : B →* Γ) (π : GaM X.M →* pr.ker)
      (Φ : B →* RingAut (Fx π)), Continuous pr ∧ Function.Surjective pr ∧ CurveSurfaceGroup.Grp p S π ∧
      fieldActionProperties (Fx π) (fun γ => pr.ker.subtype (π γ)) (X.a.comp pr) Φ := by
  obtain ⟨-, hb, ha, ho⟩ := hX
  have : CharZero X.M := charZero_of_injective_algebraMap (algebraMap (Qb p) X.M).injective
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen hΓ).isCompact
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π0, hG⟩, hN⟩ := hI.grp (Qb p) X.M (AlgebraicClosure X.M) S
  have hnu : ∀ c : Fin m, ∃ γ : GaM X.M, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (X.b (ev c)) γ := fun c => by
    obtain ⟨O, hO⟩ := (hI.pow (Qb p) X.M (AlgebraicClosure X.M) ε (X.b (ev c)) hε).1
    obtain ⟨γ, hγ⟩ := (hN F π0 hG).2 ε hε _ O hO
    exact ⟨γ, O, hγ⟩
  choose γ0 hγ0 using hnu
  have hC : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π0 (fun c => X.b (ev c)) fun c => π0 (γ0 c) :=
    ⟨hb.comp ev.injective, hS, fun c => ⟨γ0 c, hγ0 c, IsConj.refl _⟩⟩
  obtain ⟨⟨ac, hac⟩, hP⟩ := hI.plc X.M F m _ _ S π0 ε hG hε hC
  obtain ⟨haci, haco, hacf, -⟩ := hP ac hac
  have hacM : ∀ (d : F) (z : X.M), ac d (algebraMap X.M (Fx π0) z) = algebraMap X.M (Fx π0) z :=
    fun d z => (hacf _).2 ⟨z, rfl⟩ d
  have hai : Function.Injective X.a := fun σ τ h => Subtype.ext (AlgEquiv.ext fun s =>
    (algebraMap (Qb p) X.M).injective (((ha σ).1 s).symm.trans (h ▸ (ha τ).1 s)))
  obtain ⟨B, _, _, _, _, _, _, pr, Φ, hs, hi, hΦo, hΦa, hT, hc⟩ := lc_gal (L := Fx π0) X.a hai ho
    (fun z hz => (hacf z).1 fun d => hz _ (hacM d)) fun σ => by
      obtain ⟨Ψ, φ, -, -, hInd⟩ := (hI.fn X.M F m _ _ S π0 ε X.M F m _ _ S π0 ε σ (X.a σ) hG hε hC hG hε hC
        (ha σ).1).1 (fun c => ⟨c, (ha σ).2 _⟩) fun c => ⟨c, (ha σ).2 _⟩
      obtain ⟨T, hT⟩ := exists_tower_ringEquiv_of_induced hInd
      exact ⟨T, fun z => Subtype.ext ((hT _).trans (hInd.1 z))⟩
  choose ι hι using fun d : F => hT (ac d) fun z _ => hacM d z
  let ι' : F →* B := MonoidHom.mk' ι fun d d' => hi (by rw [map_mul, hι, hι, hι, map_mul])
  have hk : ∀ e : B, e ∈ pr.ker ↔ ∀ z : X.M, Φ e (algebraMap X.M (Fx π0) z) = algebraMap X.M (Fx π0) z := fun e => by
    constructor
    · intro he z
      rw [hΦa, MonoidHom.mem_ker.1 he, map_one]; rfl
    · intro he
      refine hai ((RingEquiv.ext fun z => ?_).trans (map_one X.a).symm)
      exact (algebraMap X.M (Fx π0)).injective ((hΦa e z).symm.trans (he z))
  let π : GaM X.M →* pr.ker := (ι'.comp π0).codRestrict pr.ker fun γ => (hk _).2 fun z => by
    show Φ (ι (π0 γ)) _ = _
    rw [hι, hacM]
  have h1 : ∀ γ : GaM X.M, π γ = 1 ↔ π0 γ = 1 := fun γ => by
    rw [Subtype.ext_iff, ← hi.eq_iff, ← haci.eq_iff, ← hι, map_one ac]
    exact Iff.of_eq (congrArg _ (map_one Φ))
  have hfx : Fx π0 = Fx π := by
    unfold Fx
    congr 1
    ext γ
    exact (h1 γ).symm
  have haco' : ∀ z : Fx π0, IsOpen {d : F | ac d z = z} := fun z => by
    obtain ⟨N, hNo, -, hN⟩ := haco z
    exact Subgroup.isOpen_mono (H₁ := N) (H₂ := (MulAction.stabilizer (RingAut (Fx π0)) z).comap ac) hN hNo
  obtain ⟨Φ', hP2⟩ := exists_fieldActionProperties_transport hfx (fun γ => pr.ker.subtype (π γ)) (X.a.comp pr) Φ
    ⟨hi, hΦo, fun γ z => by rw [← hac γ z, ← hι]; rfl, hΦa, fun T h => hT T fun z hz => h z fun e => hz _⟩
  refine ⟨B, _, _, ‹_›, ‹_›, ‹_›, ‹_›, pr, π, Φ', ?_, hs, ⟨?_, fun e => ?_, fun γ => (h1 γ).trans (hG.2.2 γ)⟩, hP2⟩
  · refine continuous_induced_rng.2 (lc_cont (Γ.subtype.comp pr) fun s => ?_)
    convert hΦo (algebraMap X.M (Fx π0) (algebraMap (Qb p) X.M s)) using 3 with e
    rw [hΦa, (algebraMap X.M (Fx π0)).injective.eq_iff, (ha (pr e)).1 s, (algebraMap (Qb p) X.M).injective.eq_iff]
    rfl
  · refine continuous_induced_rng.2 ((hc F ι' fun z => ?_).comp hG.1)
    convert haco' z using 4 with d
    exact congrArg (fun f : RingAut (Fx π0) => f z) (hι d)
  · obtain ⟨d, hd⟩ := CrossedProductExtension.ProfiniteSections.exists_eq_aut_of_fixes_fixedField ac haco' (Φ e) fun z hz => by
      obtain ⟨w, rfl⟩ := (hacf z).1 hz
      exact (hk _).1 e.2 w
    obtain ⟨γ, rfl⟩ := hG.2.1 d
    exact ⟨γ, Subtype.ext (hi ((hι _).trans hd))⟩

end
end AbsoluteGrothendieck.NodalDataConverse.Lc

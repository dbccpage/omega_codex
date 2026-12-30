import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.SolvableTower
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.ComplexParameter
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.TotallyComplexFields
open NumberField Filter ArtinGalois.Aut ArtinGalois.Pair
namespace ArtinSoluble.X.CyclicBaseChange₂
open ConductorStepBounds.Bridge
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex F]

theorem exactBaseChange_of_weak (t : SolubleTowers.IsTower F K) {φ : RamanujanSelberg.Form F} {S : RamanujanSelberg.RealIsobaricSum K} (W : WeakBC φ S) : ArtinGalois.Aut.IsExactBaseChange φ S := by
  obtain ⟨f, k, _, _, _, s, σ, h, inc, sq, -, -, tw, -⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF F K
  replace sq (x) : σ (AutomorphicRepresentationsGL.incl h x) = algebraMap F K (s x) := (congrArg σ (Subtype.ext (inc x).symm)).trans (sq x)
  obtain ⟨n, tw⟩ := tw t
  have tc : CyclicBaseChange.C.TCx f := fun τ r => IsTotallyComplex.complexEmbedding_not_isReal _ (r.comp s.symm.toRingHom)
  have := (CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex f).1 tc
  have := (CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex k).1 (CyclicBaseChange.C.SolubleTransferFields.upC _ _ h inferInstance tc)
  have sum := ArtinGaloisProofs.WeakTransferDataEquality.isSum_of_weakBaseChange₂ W
  have key {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) : ∃ (ρ : _) (A : AutomorphicTensorProduct.Isob f) (A' : _), A = {AutomorphicTensorProduct.cf ρ φ.pos} ∧ OfForm s r φ ρ ∧ AutomorphicTensorProduct.Unit A ∧ OfSum σ r S A' ∧
      TotallyRealFunctoriality.IsWeilRestriction A A' ∧ ∀ τ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A' τ = BaseChangeAndInduction.isobaricInfinitesimalCharacter A (τ.comp (AutomorphicRepresentationsGL.incl h)) := by
    obtain ⟨A, o⟩ := ConductorStepBounds.Bridge.exists_sum s L (S := ⟨1, fun _ => φ, fun _ => 0⟩) ⟨fun _ => rfl, fun _ => W.1⟩
    obtain ⟨A', o'⟩ := ConductorStepBounds.Bridge.exists_sum σ L sum
    obtain ⟨B, u, w, e⟩ := Tower.exists_exact tw h A tc o.unit
    obtain rfl := AutomorphicTensorProduct.isWeakBaseChange_unique ArtinGalois.EJ.jLent_holds.2.1.inn u o'.unit w (ConductorStepBounds.Bridge.wbc sq o o' (by
      rw [show isobaricSumDatum ⟨1, fun _ => φ, fun _ => 0⟩ = cuspFormDatum φ from funext₂ (by simp [isobaricSumDatum])]
      exact ((weakTransferIffDataEq_holds F K).2.1 φ S W.1 sum).1 W))
    obtain ⟨ρ, q, eq⟩ := o.mem
    exact ⟨ρ (0 : Fin 1), A, B, eq, q _, o.unit, o', e⟩
  have nr (v : InfinitePlace F) := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v)
  refine ⟨W, fun a ε r L w j ov U par => ?_, fun _ _ r => (nr _ r).elim, fun _ _ r => (nr _ r).elim, fun w hw hv P par => ?_⟩
  · obtain ⟨ρ, _, A', rfl, o, u, o', e, -⟩ := key L
    obtain ⟨V, res, q⟩ := ConductorStepBounds.Bridge.exists_res sq ov ((o.par _ U).1 par)
    exact ⟨V, (o'.par w V).2 ((congrArg (WeilDeligneDictionary.FinPar σ w V)
      ((Tower.par_fin u o'.unit e (under_placeEquiv sq w)).trans (congrArg _ (Multiset.singleton_bind ..)))).mpr q), res⟩
  obtain ⟨-, -, ⟨a, ε, r, L⟩, -⟩ := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  obtain ⟨ρ, _, A', rfl, o, u, o', -, e⟩ := key L
  obtain ⟨ρ', q, rfl⟩ := o'.mem
  have eq := Tower.par_inf u o'.unit e (w.embedding.comp σ.toRingHom)
  rw [Multiset.bind_map, Multiset.singleton_bind, show (w.embedding.comp σ.toRingHom).comp (AutomorphicRepresentationsGL.incl h) = (w.embedding.comp (algebraMap F K)).comp s.toRingHom from
    RingHom.ext fun x => congrArg w.embedding (sq x)] at eq
  refine ⟨_, fun i => (complexParameter_iff L (q i) w hw _).2 rfl, ?_⟩
  simp only [show ∀ i, S.x i = 0 from sum.1, Complex.ofReal_zero, add_zero, Prod.mk.eta, Multiset.map_id']
  refine .trans ?_ eq.symm
  rw [(complexParameter_iff L o _ hv P).1 par, orient]
  split_ifs with c
  · rw [c]
  rw [← (InfinitePlace.mk_eq_iff.1 (by rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding])).resolve_left (Ne.symm c)]
  exact (Tower.archimedeanParameter_conjugate ρ _).symm

theorem exists_exactBaseChange (t : SolubleTowers.IsTower F K) (φ : RamanujanSelberg.Form F) (sp : Sph φ.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.Aut.IsExactBaseChange φ S := by
  obtain ⟨S, rk, u, sat, -⟩ := ((ArtinGalois.EJ.jLent_holds.1.bcC F K).1 t).2 φ
  exact ⟨S, exactBaseChange_of_weak t ⟨sp, u, rk, .of_forall sat⟩⟩

theorem CycExTC_holds : ArtinGalois.DeepPlaceCyclicExtension.CycExTC := fun F K _ _ _ _ _ _ _ c =>
  have := isSolvable_of_comm c.commGroup.mul_comm
  exists_exactBaseChange (Tower.isTower F K)

end ArtinSoluble.X.CyclicBaseChange₂

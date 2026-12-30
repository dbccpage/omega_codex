import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SolubleExtensionCompletions
import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.TensorFactor
open NumberField Polynomial
namespace ArtinAllFields.EF.Top.Bd
open LocalCorrespondence (lf)
open ArtinGaloisProofs

theorem sol_bot {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] (E : IntermediateField F Ω) (G : Subgroup Gal(Ω/F)) (hG : G = ⊤)
    (n : (E.fixingSubgroup.subgroupOf G).Normal) (s : Group.IsSolvable (G ⧸ E.fixingSubgroup.subgroupOf G)) :
    IsGalois F E ∧ Group.IsSolvable Gal(E/F) := by
  subst hG
  have : IsGalois F E := (InfiniteGalois.normal_iff_isGalois E).1 ⟨fun a h g => n.conj_mem ⟨a, trivial⟩ h ⟨g, trivial⟩⟩
  exact ⟨this, solvable_of_surjective (QuotientGroup.lift_surjective_of_surjective (E.fixingSubgroup.subgroupOf ⊤)
    ((AlgEquiv.restrictNormalHom E).comp (Subgroup.subtype ⊤)) ((AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) Ω).comp
      fun g => ⟨⟨g, trivial⟩, rfl⟩) fun g m => E.restrictNormalHom_ker.ge m)⟩

theorem exists_split (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] (s : Set Ω) (h : s.Finite) :
    ∃ M : IntermediateField F Ω, FiniteDimensional F M ∧ M.fixingSubgroup.Normal ∧ s ⊆ M :=
  have := h.to_subtype
  ⟨FiniteGaloisIntermediateField.adjoin F s, inferInstance, (InfiniteGalois.normal_iff_isGalois _).2 inferInstance,
    FiniteGaloisIntermediateField.subset_adjoin F s⟩

theorem under_rat {k L : Type} [Field k] [NumberField k] [Field L] [CharZero L] [Algebra k L] {P : Ideal (𝓞 L)} {v : RamanujanSelberg.Pl k}
    (h : P.under (𝓞 k) = v.asIdeal) : (v.under (𝓞 ℚ)).asIdeal = P.under (𝓞 ℚ) := by
  rw [← Ideal.under_under (B := 𝓞 k) P, h]; rfl

theorem exists_roots (v : RamanujanSelberg.Pl ℚ) (g : ℚ[X]) (hg : g ≠ 0) : ∃ (C : Type) (_ : Field C) (_ : NumberField C), IsTotallyReal C ∧
    (IsGalois ℚ C ∧ Group.IsSolvable Gal(C/ℚ)) ∧ ∃ u : RamanujanSelberg.Pl C, u.under (𝓞 ℚ) = v ∧
    ∀ (γ : (lf u).Kb ≃ₐ[(lf u).K] (lf u).Kb) f b, g.eval₂ f b = 0 → γ b = b := by
  have : NumberField (⊥ : CharactersWithLocalConditions.Fld) := .of_module_finite ℚ _
  obtain ⟨w, rfl⟩ := AbelianParameterLocalExtension.under_surj (L := (⊥ : CharactersWithLocalConditions.Fld)) v
  have g0 := map_ne_zero (f := Rat.castHom CharactersWithLocalConditions.Qb) hg
  obtain ⟨M, fM, nM, hM⟩ := exists_split ℚ CharactersWithLocalConditions.Qb _ (finite_setOf_isRoot g0)
  obtain ⟨E, ⟨-, fd, n, s⟩, tr, h⟩ := WeilDeligneTheory.a21 (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) ⊥ (.ofRingEquiv (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb).toRingEquiv.symm)
    {w} (fun _ => M) fun _ _ => ⟨fM, bot_le, fun a _ b h => nM.conj_mem b h a⟩
  let x := WeilDeligneTheory.ptV ⊥ w
  obtain ⟨z, rfl, e⟩ : ∃ z : WeilDeligneTheory.Pt, z.k = E ∧ z.P.under (𝓞 (⊥ : CharactersWithLocalConditions.Fld)) = w.asIdeal := ⟨WeilDeligneTheory.ptP E fd x.P x.max, rfl, x.ov⟩
  refine ⟨z.k, inferInstance, inferInstance, tr, sol_bot z.k _ IntermediateField.fixingSubgroup_bot n s, z.v,
    IsDedekindDomain.HeightOneSpectrum.ext ((under_rat z.ov).trans (under_rat e).symm), fun γ f b hb => ?_⟩
  obtain ⟨ι, P⟩ := LocalCorrespondence.dw4.1 (lf z.v) z (.refl _) (LocalCorrespondence.model_aux_statement_holds (lf z.v) (lf z.v) (.refl _) continuous_id)
  obtain ⟨r, k, -⟩ := LocalCorrespondence.Fin0.dw1 _ _ _ _ P
  have rt : ((g.map (Rat.castHom CharactersWithLocalConditions.Qb)).map ι).IsRoot b := by rwa [map_map, IsRoot, eval_map, Subsingleton.elim (RingHom.comp _ _) f]
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot g0 rt
  have : (r γ).1 a = a := ((h w (by simp) z.P z.max e).le (r γ).2).2 ⟨a, hM (rt.of_map ι.injective)⟩
  rw [← k, this]

theorem exists_poly (I : ArtinSoluble.Main.Wide.In) (x : LocalCorrespondence.LF) (H : Subgroup x.W) (o : IsOpen (H : Set x.W)) (f : H.FiniteIndex) : ∃ g : x.F[X], g ≠ 0 ∧
    ∀ y : LocalCorrespondence.LF, (∀ (γ : y.Kb ≃ₐ[y.K] y.Kb) f b, g.eval₂ f b = 0 → γ b = b) → ∀ (e : LocalCorrespondence.Ext x y) w' w, e.Im w' w → w ∈ H := by
  have pos := Nat.pos_of_ne_zero f.1
  obtain ⟨y, e₀, d, hH⟩ := (ArtinGalois.WeilRepBoundedConductorFiniteness.nFinSub_holds I.main.llc I.lent2 x 0).2 H o pos
  obtain ⟨a, ha⟩ := KrasnerLocalFields.gen e₀ (d ▸ pos)
  obtain ⟨g, m, -, b, hb, ab⟩ := KrasnerLocalFields.krasner_exists_root_adjoin_eq x a
  refine ⟨g, m.ne_zero, fun y h e w' w im => ?_⟩
  rw [hH, KrasnerLocalFields.im_iff_fix, ha]
  have := congrArg e.b.toRingHom hb
  rw [aeval_def, eval₂_map, hom_eval₂, map_zero] at this
  exact KrasnerLocalFields.fix_adjoin w.1.1 b (e.b.injective ((im b).trans (h _ _ _ this))) (ab.le (IntermediateField.mem_adjoin_simple_self _ a))

theorem exists_field (I : ArtinSoluble.Main.Wide.In) (v : RamanujanSelberg.Pl ℚ) (H : Subgroup (lf v).W) (o : IsOpen (H : Set (lf v).W)) (f : H.FiniteIndex) :
    ∃ (C : Type) (_ : Field C) (_ : NumberField C), IsTotallyReal C ∧ (IsGalois ℚ C ∧ Group.IsSolvable Gal(C/ℚ)) ∧
      ∃ u : RamanujanSelberg.Pl C, u.under (𝓞 ℚ) = v ∧ ∀ (e : LocalCorrespondence.Ext (lf v) (lf u)) w' w, e.Im w' w → w ∈ H := by
  obtain ⟨g, g0, k⟩ := exists_poly I (lf v) H o f
  obtain ⟨C, i, j, tr, sol, u, hu, h⟩ := exists_roots v g g0
  exact ⟨C, i, j, tr, sol, u, hu, k (lf u) h⟩

theorem comp_sol (K C M : Type) [Field K] [NumberField K] [Field C] [NumberField C] [Field M] [NumberField M] [Algebra K M] [Algebra C M]
    [IsGalois ℚ C] [Group.IsSolvable Gal(C/ℚ)] (u : ∀ (N : Type) [Field N] (s t : M →+* N),
      s.comp (algebraMap C M) = t.comp (algebraMap C M) → s.comp (algebraMap K M) = t.comp (algebraMap K M) → s = t) :
    IsGalois K M ∧ Group.IsSolvable Gal(M/K) := by
  constructor
  · have gen : IntermediateField.adjoin K (Set.range (algebraMap C M)) = ⊤ := AbelianParameterLocalExtension.top_of_uniq _ fun s t h => u _ s t
      (RingHom.ext fun x => h ⟨_, IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩⟩) (RingHom.ext fun x => h ⟨_, IntermediateField.algebraMap_mem _ x⟩)
    have : Normal K M := normal_iff.2 fun x => ⟨.of_finite K x, IntermediateField.splits_of_mem_adjoin K M (S := Set.range (algebraMap C M)) (by
      rintro _ ⟨c, rfl⟩
      refine ⟨.of_finite K _, (IsIntegral.of_finite ℚ _).minpoly_splits_tower_top ?_⟩
      rw [minpoly.algebraMap_eq (algebraMap C M).injective, IsScalarTower.algebraMap_eq ℚ C M, ← map_map]
      exact (Normal.splits inferInstance c).map _) (gen.ge trivial)⟩
    exact {}
  · refine solvable_of_solvable_injective (f := (AlgEquiv.restrictNormalHom C).comp
      (.mk' (fun s : Gal(M/K) => s.restrictScalars ℚ) fun _ _ => rfl)) fun s t h => ?_
    refine AlgEquiv.ext (RingHom.congr_fun (u M s t (RingHom.ext fun x => ?_) (by ext; simp)))
    exact ((s.restrictScalars ℚ).restrictNormal_commutes C x).symm.trans
      ((congrArg (fun g : Gal(C/ℚ) => algebraMap C M (g x)) h).trans ((t.restrictScalars ℚ).restrictNormal_commutes C x))

end ArtinAllFields.EF.Top.Bd

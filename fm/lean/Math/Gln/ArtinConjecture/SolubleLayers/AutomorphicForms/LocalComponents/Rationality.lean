import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ClozelRationality.Clozel
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.ConjugateSystems
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.AssociatedFormParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
namespace ArtinSoluble.X.D9
open NumberField ArtinGalois.Fam ArtinGaloisProofs.l1c

theorem Rat.ra (smo : StrongMultiplicityOneHypothesis) {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsTotallyComplex K] {n : ℕ} (hn : Odd n) {φ : RamanujanSelberg.G K n → ℂ} (hφ : IsAlmostSphericalCuspForm φ)
    {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} (hu : π.Unitary) (hl : RamanujanSelberg.Link φ π)
    (h : ∀ e, ∃ a : Multiset ℤ, a.Nodup ∧ HasEmbeddingParameter e φ (a.map fun x => (2 * x, 0))) : π.IsRegularAlgebraic := by
  refine (Classical.skolem (p := fun e (a : Fin n → ℤ) => Antitone a ∧
    π.inf e = Finset.univ.val.map fun i => -((a i : ℂ) + AutomorphicRepresentationsGL.rhoB n i))).1 fun e => ?_
  obtain ⟨a, nd, ha⟩ := h e
  have hw := IsTotallyComplex.isComplex (InfinitePlace.mk e)
  have par := ArtinGaloisProofs.WeightConventionPairing.complexParameter_of_linked hφ.2 π hn.pos hu hl _ hw
  have uniq {P} (k : ArtinGalois.Aut.HasComplexLocalParameter _ hw φ P) := ((smo K n φ hn.pos hφ).2.1 _ hw).unique par k
  have eq : π.inf e = a.map Int.cast := by
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]
    split_ifs with he
    · simp [uniq ((ha _ hw).1 he), AutomorphicRepresentationsGL.pz]
    · have := (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk e).mk_embedding).resolve_left (Ne.symm he)
      simp [uniq ((ha _ hw).2 this.symm), AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div]
  refine UnitaryTraceFormula.WeakGaloisSubfieldModel.wt_of (π.inf e) ?_ (eq ▸ nd.map Int.cast_injective) ?_
  · obtain ⟨f, rfl : _ = n, -, k⟩ := RamanujanSelberg.up K ⟨⟨n, π⟩, hn.pos, hu⟩
    exact RamanujanSelberg.ParameterCardinality.inf_card (k e)
  · obtain ⟨b, hb⟩ := hn
    rw [eq]
    exact Multiset.forall_mem_map_iff.2 fun z _ => ⟨z - b, by simp [hb]⟩

theorem Rat.of_conj (smo : StrongMultiplicityOneHypothesis) (conj : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] [IsTotallyComplex K] (n : ℕ), Odd n →
    ∀ P : AutomorphicRepresentationsGL.Cusp K (Fin n), P.IsRegularAlgebraic → ∀ τ : ℂ ≃+* ℂ, ∃ Q : AutomorphicRepresentationsGL.Cusp K (Fin n), Q.IsRegularAlgebraic ∧
      ∀ w, (P.loc w).Sph → (Q.loc w).Sph ∧ AutomorphicTensorProduct.sat (Q.loc w) = (AutomorphicTensorProduct.sat (P.loc w)).map τ) : InRat := by
  intro B D
  have : IsTotallyComplex D.K := isTotallyComplex_of_le₁₀ D.hEK
  have hn : Odd D.N := ⟨B.b, B.hp⟩
  generalize D.N = n at hn
  intro φ hφ h τ
  obtain ⟨P, hu, hl⟩ : ∃ P : AutomorphicRepresentationsGL.Cusp D.K (Fin n), P.Unitary ∧ RamanujanSelberg.Link φ P := RamanujanSelberg.down D.K ⟨n, hn.pos, φ, hφ.1⟩
  have hP := Rat.ra smo hn hφ hu hl h
  obtain ⟨Q, hQ, k⟩ := conj D.K n hn P hP τ
  have ae : ∀ᶠ w in .cofinite, (P.loc w).Sph :=
    (BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob {AutomorphicTensorProduct.cf P hn.pos}).mono fun w h => h _ (Multiset.mem_singleton_self _)
  have uQ := unit_conj BaseChangeAndInduction.Main.glob hn.pos P Q hP hQ hu τ (Filter.eventually_cofinite.1 ae).toFinset fun w hw =>
    have s : (P.loc w).Sph := by simpa using hw
    ⟨s, (k w s).1, by rw [(k w s).2, map_multiset_prod]⟩
  obtain ⟨⟨m, _, ψ, hψ⟩, rfl : m = n, -, sat⟩ := cusp_form hn.pos Q uQ hQ
  have sph : ArtinGalois.Aut.Sph ψ := ae.mono fun w s => ⟨_, sat w (k w s).1⟩
  refine ⟨ψ, ⟨hψ, sph⟩, fun w a ha => ?_⟩
  obtain ⟨s, rfl⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_fwd hn.pos hφ (fun ψ a b => (nonzeroMembersCuspidalSameSpace_holds D.K _ φ hn.pos hφ ψ a b).1) P hl w a ha
  exact ⟨_, ⟨ψ, Submodule.subset_span ⟨sph, hψ, .of_forall fun _ _ => id⟩, hψ.ne, sat w (k w s).1⟩,
    fun j => by rw [(k w s).2, esymm_map]; rfl⟩

theorem inRat (smo : StrongMultiplicityOneHypothesis) : InRat :=
  Rat.of_conj smo fun _ _ _ _ hn _ ⟨_, h⟩ τ => (Clozel.exists_conj hn h τ).imp fun _ k => ⟨⟨_, k.1⟩, k.2⟩

theorem N_InRat_holds : N_InRat := fun _ _ _ => inRat

end ArtinSoluble.X.D9

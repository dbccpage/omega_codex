import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.ComplexConjugation
set_option autoImplicit false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)
open LocalCorrespondence (lf WD)

theorem img_gal {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i)
    {w : (lf v).W} {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : g ∈ Gal F := by
  refine (mem_gal g).2 fun a => i.injective ?_
  rw [hg, hi a]
  exact w.1.1.commutes _

theorem img_inv {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb}
    {w : (lf v).W} {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : RegularReciprocity.St.IsWeilGroupImage i w⁻¹ g⁻¹ := by
  intro x
  have := hg (g⁻¹ x)
  have e1 : g (g⁻¹ x) = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [e1] at this
  rw [this]
  show _ = (w.1.1)⁻¹ (w.1.1 _)
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def f0 (z : ℂ) : SymmetricPowerDeduction.RI × ℝ := ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))

theorem restrict_real_sign_parameter_eq_replicate (S : Multiset ℂ) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (S.map f0) = Multiset.replicate S.card ((0 : ℤ), (0 : ℂ)) := by
  induction S using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.card_cons, Multiset.replicate_succ, ← ih]
    simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, f0]

theorem orient_rep {F K : Type} [Field F] [Field K] [Algebra F K] (v : InfinitePlace F) (w : InfinitePlace K) (n : ℕ) :
    ArtinGalois.Aut.orient v w (Multiset.replicate n ((0 : ℤ), (0 : ℂ))) = Multiset.replicate n ((0 : ℤ), (0 : ℂ)) := by
  unfold ArtinGalois.Aut.orient; split_ifs <;> simp [Multiset.map_replicate]

theorem charpoly_roots_card_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.charpoly.roots.map f0).card = n := by rw [Multiset.card_map, roots_card]

theorem clause1 (hS : LocalCorrespondence.LocalDataNonempty) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (n : ℕ)
    (ρ : AbsGaloisRat → GL (Fin n) ℂ) : letI := ArtinGalois.Top.alg h
    ∀ (A : ArtinGalois.Par.Fam F) (A' : ArtinGalois.Par.Fam K), ArtinGalois.Aut.ArtinRep F ρ → ArtinGalois.Par.OfArtin F ρ A →
      ArtinGalois.Par.Res A A' → ArtinGalois.Par.OfArtin K ρ A' := by
  letI := ArtinGalois.Top.alg h
  intro A A' hρ hA hR
  obtain ⟨hn, hfin, hre, hco1, hco2⟩ := hR
  obtain ⟨hAn, hAfin, hAre, hAco⟩ := hA
  refine ⟨hn.symm.trans hAn, ?_, ?_, ?_⟩
  · intro w i hi
    obtain ⟨e, he⟩ := hS.2.2 F K w
    have hres := hfin w e he
    let i' : Qb →+* (lf (w.under (𝓞 F))).Kb := e.b.symm.toRingHom.comp i
    have hi' : RegularReciprocity.St.Over (w.under (𝓞 F)) i' := by
      intro a
      show e.b.symm (i (a : Qb)) = _
      rw [RingEquiv.symm_apply_eq, e.comm, he a]
      exact hi (algebraMap F K a)
    obtain ⟨hN, htr⟩ := hAfin _ i' hi'
    refine ⟨res_N hres ((cast_N hn _).2 hN), fun w' g hg => ?_⟩
    obtain ⟨w'', hw''⟩ := (hS.2.1 _ _ e w').exists
    rw [res_tr hres hw'', cast_tr]
    refine htr w'' g fun x => ?_
    show e.b.symm (i (g x)) = w''.1.1 (e.b.symm (i x))
    rw [RingEquiv.symm_apply_eq, hw'', RingEquiv.apply_symm_apply, hg]
  · intro w hw c j hc hcj hwj
    rw [hre w hw (hw.comap _)]
    refine hAre _ _ c j (gal_mono h hc) hcj ?_
    rw [hwj, InfinitePlace.comap_mk]
    rfl
  · intro w hw
    by_cases hv : (w.comap (algebraMap F K)).IsReal
    · rw [hco1 w hw hv]
      obtain ⟨c, j, hc, hcj, hvj⟩ := exists_cc F _ hv
      rw [hAre _ hv c j hc hcj hvj]
      have := restrict_real_sign_parameter_eq_replicate (ρ c).val.charpoly.roots
      rw [roots_card] at this
      exact this
    · have hv' := InfinitePlace.not_isReal_iff_isComplex.1 hv
      rw [hco2 w hw hv', hAco _ hv', orient_rep]

end ArtinGaloisProofs.ArtinFamilyOperations

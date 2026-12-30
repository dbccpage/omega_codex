import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.WeilGroupMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Polynomial
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.KrasnerLocalFields
open LocalCorrespondence LocalCorrespondence.LF

theorem gen {x y : LF} (e : Ext x y) (hpos : 0 < e.deg) : ∃ a0 : x.Kb, ∀ w : x.W,
    (∀ a : y.K, w.1.1 (e.b.symm (algebraMap y.K y.Kb a)) = e.b.symm (algebraMap y.K y.Kb a)) ↔ w.1.1 a0 = a0 := by
  have := LocalCorrespondence.KrasnerRootRange.charZero x
  letI := e.f.toAlgebra
  have hp : 0 < Module.finrank x.K y.K := hpos
  have : Module.Finite x.K y.K := Module.finite_of_finrank_pos hp
  obtain ⟨a, ha⟩ := Field.exists_primitive_element x.K y.K
  let φ : y.K →ₐ[x.K] x.Kb :=
    { e.b.symm.toRingHom.comp (algebraMap y.K y.Kb) with
      commutes' := fun c => by
        show e.b.symm (algebraMap y.K y.Kb (e.f c)) = algebraMap x.K x.Kb c
        rw [← e.comm, RingEquiv.symm_apply_apply] }
  refine ⟨φ a, fun w => ⟨fun h => h a, fun h b => ?_⟩⟩
  have := hom_eq_of_gen ((w.1.1 : x.Kb →ₐ[x.K] x.Kb).comp φ) φ a ha h
  exact DFunLike.congr_fun this b

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem deg_ge {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} (e : Ext (lf v) (lf u)) (σ : K →+* (lf v).Kb)
    (hD : ArtinGalois.InducedFamilyCharacter.Def σ e) (k0 : K) (hpos : 0 < e.deg) :
    Module.finrank (lf v).K (lf v).K⟮σ k0⟯ ≤ e.deg := by
  letI := e.f.toAlgebra
  have hp : 0 < Module.finrank (lf v).K (lf u).K := hpos
  have : Module.Finite (lf v).K (lf u).K := Module.finite_of_finrank_pos hp
  let τA : (lf u).K →ₐ[(lf v).K] (lf v).Kb := { ArtinGaloisProofs.InducedTraceFormula.tau e with commutes' := ArtinGaloisProofs.InducedTraceFormula.tau_f e }
  have ht : τA (algebraMap K (lf u).K k0) = σ k0 := ArtinGaloisProofs.InducedTraceFormula.tau_y e σ hD k0
  have hint : IsIntegral (lf v).K (σ k0) := Algebra.IsIntegral.isIntegral _
  rw [IntermediateField.adjoin.finrank hint, ← ht, minpoly.algHom_eq τA τA.injective]
  exact minpoly.natDegree_le _

theorem deg_pos' (hL : LocalCorrespondence.LLC) {u : RamanujanSelberg.Pl K} (e : Ext (lf (u.under (𝓞 F))) (lf u)) (he : e.Over) : 0 < e.deg := by
  rw [(ArtinGaloisProofs.e_deg.deg_eq u e he).1]
  have := ArtinGaloisProofs.InducedTraceFormula.deg_pos hL (⟨u, rfl⟩ : (u.under (𝓞 F)).Extension (𝓞 K))
  exact this.trans_eq (ArtinGaloisProofs.InducedTraceFormula.deg_u hL _)

theorem uniq (hL : LocalCorrespondence.LLC) {u : RamanujanSelberg.Pl K} (e : Ext (lf (u.under (𝓞 F))) (lf u)) (he : e.Over)
    (hdeg : Module.finrank F K ≤ e.deg) (u' : RamanujanSelberg.Pl K) (hu' : u'.under (𝓞 F) = u.under (𝓞 F)) : u' = u := by
  classical
  by_contra hne
  let v := u.under (𝓞 F)
  let a : v.Extension (𝓞 K) := ⟨u, rfl⟩
  let b : v.Extension (𝓞 K) := ⟨u', hu'⟩
  have hab : b ≠ a := fun h => hne (congrArg Subtype.val h)
  let T : v.Extension (𝓞 K) → ℕ := fun c => c.1.asIdeal.ramificationIdx (𝓞 F) *
    c.1.asIdeal.inertiaDeg (𝓞 F)
  have h1 : e.deg = T a := (ArtinGaloisProofs.e_deg.deg_eq u e he).1
  have hs : ∑ c, T c = Module.finrank F K := ArtinGaloisProofs.InducedTraceFormula.sum_ramificationIdx_mul_inertiaDeg_extension v
  have hb : 0 < T b := by
    have := ArtinGaloisProofs.InducedTraceFormula.deg_pos hL b
    rw [ArtinGaloisProofs.InducedTraceFormula.deg_u] at this
    exact this
  have hsub : ∑ c ∈ ({b, a} : Finset _), T c ≤ ∑ c, T c := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hab] at hsub
  omega
end

end ArtinGaloisProofs.KrasnerLocalFields

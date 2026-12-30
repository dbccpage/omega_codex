import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.WeightsFixedVectors
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.NonzeroLocalFixedVectors
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem jFin_entry (w : RamanujanSelberg.Pl K) (z : GL (Fin n) (w.adicCompletion K)) (a b : Fin n) :
    ((RamanujanSelberg.finitePlaceEmbedding w z).val a b).1 = (if a = b then 1 else 0) ∧
      ((RamanujanSelberg.finitePlaceEmbedding w z).val a b).2 w = z.val a b ∧
      ∀ v, v ≠ w → ((RamanujanSelberg.finitePlaceEmbedding w z).val a b).2 v = if a = b then 1 else 0 := by
  let i : RamanujanSelberg.Ad K := (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w ((z.val - 1) a b))
  have e : (RamanujanSelberg.finitePlaceEmbedding w z).val a b = (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) a b + i := rfl
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [e]
    rcases eq_or_ne a b with h | h
    · subst h; rw [Matrix.one_apply_eq, if_pos rfl]; exact add_zero _
    · rw [Matrix.one_apply_ne h, if_neg h]; exact add_zero _
  · rw [e]
    show ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) a b).2 w + RestrictedProduct.single _ w ((z.val - 1) a b) w = _
    rw [RestrictedProduct.single_eq_same, Matrix.sub_apply]
    rcases eq_or_ne a b with h | h
    · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; exact add_sub_cancel _ _
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]; exact (zero_add _).trans (sub_zero _)
  · rw [e]
    show ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) a b).2 v + RestrictedProduct.single _ w ((z.val - 1) a b) v = _
    rw [RestrictedProduct.single_eq_of_ne (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ hv]
    rcases eq_or_ne a b with h | h
    · subst h; rw [Matrix.one_apply_eq, if_pos rfl]; exact add_zero _
    · rw [Matrix.one_apply_ne h, if_neg h]; exact add_zero _

theorem main (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (w : RamanujanSelberg.Pl K)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (hl : ArtinGalois.Aut.Loc w φ σ) (V : Subgroup (GL (Fin n) (w.adicCompletion K)))
    (hV : IsOpen (V : Set (GL (Fin n) (w.adicCompletion K)))) {ψ : RamanujanSelberg.G K n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (h0 : ψ ≠ 0)
    (hfix : ∀ z ∈ V, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w z) = ψ g) : ArtinGalois.CohomologicalHeckeSystems.Fix σ V ≠ ⊥ := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨π₁, -, hR⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds K n e hn he).1 φ hc hs
  have hψc : RamanujanSelberg.IsCuspForm ψ := ArtinGaloisProofs.B3span.isCuspForm_of_mem_spanOfForm e he π₁ hR hψ h0
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down K ⟨n, hn, φ, hc⟩
  obtain ⟨π', -, hL'⟩ := RamanujanSelberg.down K ⟨n, hn, ψ, hψc⟩
  let St : Subgroup (GL (Fin n) (w.adicCompletion K)) :=
    { carrier := {k | ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  have hle : V ≤ St := fun k hk => hfix k hk
  obtain ⟨y, hy, hA⟩ := hL'.1 w (Subgroup.isOpen_mono hle hV)
  have hy' : ∀ z ∈ V, (π'.loc w).π z y = y := fun z hz => by
    have key := hA Bool (fun b => if b then 1 else -1) (fun b => if b then z else 1) (fun x => by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, mul_one, one_mul]
      rw [hfix z hz x]; ring)
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, one_smul, Module.End.one_apply, neg_smul] at key
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact key)
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hs, ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm hψ] with u ⟨a, ha⟩ h1
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n ψ π' u hL').1 a (h1 a ha)).2, ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n φ π u hL).1 a ha).2]
  obtain ⟨E', hE'⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds K n π' π hn hsat w).1
  obtain ⟨E, hE⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hn hl hL
  refine (Submodule.ne_bot_iff _).2 ⟨E.symm (E' y), (ArtinGaloisProofs.FlathLocalFixedLines.mem_fix σ V _).2 fun z hz => ?_, fun h => hy ?_⟩
  · apply E.injective
    refine (hE z _).trans ?_
    rw [E.apply_symm_apply]
    exact (hE' z y).symm.trans (congrArg E' (hy' z hz))
  · have := congrArg E h
    rw [E.apply_symm_apply, map_zero] at this
    exact E'.injective (this.trans (map_zero E').symm)

end ArtinGaloisProofs.NonzeroLocalFixedVectors

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs in
theorem ArtinGalois.CuspidalOccurrence.fixLocX_holds : ArtinGalois.CuspidalOccurrence.FixLocX := by
  unfold ArtinGalois.CuspidalOccurrence.FixLocX
  intro B D U Uw S f hn σw hL hs hl ⟨ψ, hψ, h0, hfix⟩ w
  obtain ⟨n, pos, φ, cusp⟩ := f
  dsimp only at hn
  subst hn
  obtain ⟨⟨hP, -⟩, -, -, hO, -⟩ := hL
  refine ArtinGaloisProofs.NonzeroLocalFixedVectors.main pos φ cusp hs w (σw w) (hl w) (Uw w) (hO w).1 hψ h0 fun z hz g => ?_
  let h : RamanujanSelberg.G D.K D.N := RamanujanSelberg.finitePlaceEmbedding w z
  let u : FiniteAdelicGL₁₁ D := GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing D.K) (FiniteAdeleRing (𝓞 D.K) D.K)) h
  refine hfix u ((hP u).2 fun v => ?_) h g (fun a b => ⟨(ArtinGaloisProofs.NonzeroLocalFixedVectors.jFin_entry w z a b).1, rfl⟩)
  by_cases hv : v = w
  · subst hv
    exact ⟨z, hz, funext fun a => funext fun b => ((ArtinGaloisProofs.NonzeroLocalFixedVectors.jFin_entry v z a b).2.1).symm⟩
  · exact ⟨1, one_mem _, funext fun a => funext fun b =>
      (Matrix.one_apply).trans ((ArtinGaloisProofs.NonzeroLocalFixedVectors.jFin_entry w z a b).2.2 v hv).symm⟩

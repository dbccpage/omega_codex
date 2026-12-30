import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.PolynomialRelations
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.LambdaNonzero
set_option autoImplicit false
open Polynomial MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.EllipticWhittakerLocal

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem injective_cpow_neg (q : ℕ) (hq : 1 < q) : Function.Injective (fun t : ℝ => (q : ℂ) ^ (-(t : ℂ))) := by
  have := inj_cpow q hq 1 one_ne_zero
  simpa using this

theorem injective_cpow_neg_two_mul (q : ℕ) (hq : 1 < q) : Function.Injective (fun t : ℝ => (q : ℂ) ^ (-(2 * (t : ℂ)))) := by
  have := inj_cpow q hq 2 two_ne_zero
  simpa using this

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem inert_core {G : Glob F k} {m r' : ℕ} (hA : InertLocalIdentityUnitary G m r') (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction)
    (rr : LocalCorrespondence.Rec) (lam : ℂ) (hL : LocalCorrespondence.IsLocalLanglandsData a εf rr) (hlam : Q.Lam εf lam) (hnx : IsCompactMeasureNormalized Q.Dx) (hny : IsCompactMeasureNormalized Q.Dy)
    (ω ω' : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E E' : Fam Q m Φ)
    (hT : Q.Test ω Φ) (hT' : Q.Test ω' Φ) (hU : IsUniformInertFamily E) (hU' : IsUniformInertFamily E') (hu : IsUnitaryCharacter₂ ω) (hu' : IsUnitaryCharacter₂ ω')
    (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ) (hg : σ'.Generic) (he : HasExponentsBelowHalf σ') (hcc : σ'.IsCentralCharacter ωP)
    (pa pb : Polynomial ℂ) (hgf : GamFlat G Q σ' pa pb)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)) (hV1 : V ∈ nhds 1) (hV2 : IsCompact V)
    (hV3 : ∀ p ∈ V, ∀ q ∈ V, p * q ∈ V)
    (hH : ∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁)
    (hE : ∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧
        (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = Q.ul (m + 1) p'.val) →
        E.W o (g * p) = E.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s)
    (hE' : ∀ o (g p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧
        (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = Q.ul (m + 1) p'.val) →
        E'.W o (g * p) = E'.W o g ∧ ∀ s, Φ (Q.act s p.val) = Φ s)
    (W' : Q.x.G (r' + 1) → ℂ) (hW' : W' ∈ σ'.Wh Q.Dx.ψ⁻¹) (hsp : SpecialD Q.Dx V W') :
    (∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧ ∃ C : ℝ, ∀ s : ℂ, s.re < C →
        (∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
          ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
      ∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) =
        ∫ o, E'.f o * rankinSelbergGamma Q.Dx (E'.τ o) σ' (1 / 2 + s) ∂E'.μ := by
  obtain ⟨c, j, M₀, hM⟩ := hA Q a εf rr lam hL hlam hnx hny
  obtain ⟨ha, hb, hb0, ⟨C, hC⟩, hJ⟩ :=
    hM ω Φ E hT hU hu σ' ωP hg he hcc pa pb hgf V hV1 hV2 hV3 hH hE W' hW' hsp
  obtain ⟨ha', hb', hb0', ⟨C', hC'⟩, hJ'⟩ :=
    hM ω' Φ E' hT' hU' hu' σ' ωP hg he hcc pa pb hgf V hV1 hV2 hV3 hH hE' W' hW' hsp
  refine ⟨⟨ha, hb, hb0, C, hC⟩, ?_⟩
  have polarization_condition : ha * hb' = ha' * hb := by
    refine pol_eq (fun t : ℝ => (Q.x.q : ℂ) ^ (-(t : ℂ))) (fun t : ℝ => (Q.y.q : ℂ) ^ (-(2 * (t : ℂ))))
      (injective_cpow_neg _ (one_lt_q _)) (injective_cpow_neg_two_mul _ (one_lt_q _))
      (fun t n => Q.slice (m + 1) (r' + 1) Φ n W' (t : ℂ)) (fun t => Q.inertProportionalityFactor c j lam ωP (t : ℂ))
      (fun t => inertFactor_ne_zero Q c j lam (lam_ne Q hL hlam) ωP _) pa pb ha hb ha' hb' hgf.1 M₀ M₀ ?_ ?_
    · intro t ht; exact hJ (t : ℂ) (by simpa using ht)
    · intro t ht; exact hJ' (t : ℂ) (by simpa using ht)
  exact agree_of _ (one_lt_q _) _ _ ha hb ha' hb' hb0 hb0' C C' hC hC' polarization_condition

end ArtinGaloisProofs.LocalDataUniqueness

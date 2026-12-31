import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterUnramified
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : Type} [Field k] [NumberField k]

theorem norm_algebraMap_eq_one_of_valuation_eq_one (w : RamanujanSelberg.Pl k) (x : k) (h : w.valuation k x = 1) :
    ‖algebraMap k (LocalCorrespondence.lf w).K x‖ = 1 := by
  have e : Valued.v (algebraMap k (w.adicCompletion k) x) = 1 := by
    rw [← h]; exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 e.le)
    (Valued.toNormedField.one_le_norm_iff.2 e.ge)

theorem fin_bad {x : k} (hx : x ≠ 0) : {w : RamanujanSelberg.Pl k | w.valuation k x ≠ 1}.Finite := by
  refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (R := 𝓞 k) x).union
    (IsDedekindDomain.HeightOneSpectrum.Support.finite (R := 𝓞 k) x⁻¹)).subset fun w hw => ?_
  rcases lt_or_gt_of_ne hw with h | h
  · right
    show 1 < w.valuation k x⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx))).2 h
  · exact Or.inl h

theorem unrS {F : Type} [Field F] [NumberField F] [Algebra F k] {G : Glob F k} (Q : QS G)
    (h0 : ∀ a : Q.x.K, ‖a‖ ≤ 1 → Q.D.ψ a = 1) (h1 : ∃ a : Q.x.K, ‖a‖ ≤ Q.x.q ∧ Q.D.ψ a ≠ 1)
    (hd : ‖algebraMap k Q.x.K (2 * G.δ)‖ = 1) : SplitAdditiveCharactersUnramified G Q := by
  rw [map_mul, map_ofNat] at hd
  refine ⟨⟨h0, h1⟩, fun a ha => ?_, ?_⟩
  · rw [Q.psiF]
    exact h0 _ (by rw [norm_mul, hd, one_mul, ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1]; exact ha)
  · obtain ⟨z, hz, hz'⟩ := h1
    obtain ⟨a, ha⟩ := ArtinGaloisProofs.a5_l5s.surj Q.e Q.deg1 (z / (2 * algebraMap k Q.x.K G.δ))
    have hq : Q.y.q = Q.x.q := ArtinGaloisProofs.a5_l5s.q_eq Q.e Q.deg1
    refine ⟨a, ?_, ?_⟩
    · rw [← ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1 a, ha, norm_div, hd, div_one, hq]
      exact hz
    · rw [Q.psiF, ha, mul_div_cancel₀ z (norm_ne_zero_iff.1 (hd.symm ▸ one_ne_zero))]
      exact hz'

theorem unr {F : Type} [Field F] [NumberField F] [Algebra F k] {G : Glob F k} (Q : QL G)
    (h0 : ∀ a : Q.x.K, ‖a‖ ≤ 1 → Q.Dx.ψ a = 1) (h1 : ∃ a : Q.x.K, ‖a‖ ≤ Q.x.q ∧ Q.Dx.ψ a ≠ 1)
    (hd2 : ‖algebraMap k Q.x.K (2 * G.δ)‖ = 1) (hd : ‖algebraMap k Q.x.K G.δ‖ = 1) : Unr G Q := by
  rw [map_mul, map_ofNat] at hd2
  refine ⟨⟨h0, h1⟩, fun a ha => ?_, ?_⟩
  · rw [Q.psiF]
    exact h0 _ (by rw [norm_mul, hd, one_mul, ArtinGaloisProofs.InertUnramifiedVector.norm_e]; exact pow_le_one₀ (norm_nonneg _) ha)
  · obtain ⟨z, hz, hz'⟩ := h1
    obtain ⟨b, hb⟩ := ArtinGaloisProofs.InertUnramifiedVector.anti Q (z - Q.σ z) (by rw [map_sub, ArtinGaloisProofs.InertUnramifiedVector.σσ, neg_sub])
    obtain ⟨c, hc⟩ := (Q.fix ((z + Q.σ z) / 2)).1 (by
      rw [map_div₀, map_add, ArtinGaloisProofs.InertUnramifiedVector.σσ, map_ofNat, add_comm])
    refine ⟨b, ?_, fun he => hz' ?_⟩
    · have hb2 : ‖b‖ ^ 2 ≤ ((Q.y.q : ℕ) : ℝ) ^ 2 := by
        rw [← ArtinGaloisProofs.InertUnramifiedVector.norm_e Q b, hb, norm_div]
        show ‖z - Q.σ z‖ / ‖2 * algebraMap k Q.x.K G.δ‖ ≤ _
        rw [hd2, div_one]
        have hi : (Q.x.q : ℝ) = (Q.y.q : ℝ) ^ 2 := by exact_mod_cast Q.inert
        refine le_trans ?_ (hz.trans_eq hi)
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (le_of_eq ?_)
        rw [norm_neg, ArtinGaloisProofs.InertUnramifiedVector.norm_σ, max_self]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 hb2
    · have e : z = Q.e.f c + Q.δv * Q.e.f b := by
        rw [hc, hb]
        have := LocalCorrespondence.KrasnerRootRange.charZero Q.x
        have := ArtinGaloisProofs.InertUnramifiedVector.δv_ne Q
        field_simp
        ring
      rw [e, AddChar.map_add_eq_mul, Q.triv, one_mul,
        show Q.δv * Q.e.f b = algebraMap k Q.x.K G.δ * Q.e.f b from rfl, ← Q.psiF]
      exact he

theorem psi_clauses {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (hU : Z.Unr Sg) (w : RamanujanSelberg.Pl k) (hw : w ∉ Sg)
    (χ : AddChar (LocalCorrespondence.lf w).K Circle)
    (hχ : ∀ y, χ y = Z.ψ (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w y)) :
    (∀ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ 1 → χ a = 1) ∧ ∃ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ (LocalCorrespondence.lf w).q ∧ χ a ≠ 1 := by
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [hχ]; exact (hU w hw 0).2 le_rfl a (by rw [zpow_zero]; exact ha)
  · by_contra hn
    push Not at hn
    have h10 : (1 : ℤ) ≤ 0 := (hU w hw 1).1 fun y hy => by
      rw [← hχ]; exact hn y (by rw [zpow_one] at hy; exact hy)
    omega

end ArtinGaloisProofs.AdditiveCharacterUnramified

namespace ArtinGaloisProofs.AdditiveCharacterUnramified
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

theorem main (hψ : ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc) : ArtinGalois.AutomorphicHeckeAnalysis.Sx.PsiUnrP := by
  intro k _ _ _ g
  obtain ⟨-, S₀, hS₀⟩ := hψ k 0 (g.Z 0)
  have h2 : (2 : k) * g.G.δ ≠ 0 := mul_ne_zero two_ne_zero g.G.δne
  have hT := ((S₀.finite_toSet.union (fin_bad h2)).union (fin_bad g.G.δne))
  refine (hT.preimage Subtype.val_injective.injOn).subset fun v hv => ?_
  by_contra hn
  simp only [Set.mem_preimage, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  rcases hv with ⟨h, hv⟩ | ⟨h, hv⟩
  · obtain ⟨hw, -, -, hy⟩ := g.hs v h
    rw [← hw] at hn1 hn2 hn3
    obtain ⟨a, b⟩ := psi_clauses (g.Z 0) S₀ (hS₀ S₀ le_rfl) _ hn1 (g.Qs v h).D.ψ
      (fun y => by rw [g.hψ.1 0]; exact hy y)
    exact hv (unrS _ a b (norm_algebraMap_eq_one_of_valuation_eq_one _ _ hn2))
  · obtain ⟨hw, -, -, hy⟩ := g.hi v h
    rw [← hw] at hn1 hn2 hn3
    obtain ⟨a, b⟩ := psi_clauses (g.Z 0) S₀ (hS₀ S₀ le_rfl) _ hn1 (g.Qi v h).Dx.ψ
      (fun y => by rw [g.hψ.1 0]; exact hy y)
    exact hv (unr _ a b (norm_algebraMap_eq_one_of_valuation_eq_one _ _ hn2) (norm_algebraMap_eq_one_of_valuation_eq_one _ _ hn3))

end ArtinGaloisProofs.AdditiveCharacterUnramified

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sy.yPsiUnrP_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sy.YPsiUnrP := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sy.YPsiUnrP
  exact fun _ hψ _ => ArtinGaloisProofs.AdditiveCharacterUnramified.main hψ

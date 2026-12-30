import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.ResiduesOfMultiset
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.DiagonalUnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.CompletelySplitPlaces
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.HeckePolynomialBlocks
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OldFormDetection
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open LocalCorrespondence (WD)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem diag_satake (hI : StrongMultiplicityOneHypothesis) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hC : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ}
    (ha : HasSatakeParameters₂ w φ a) {V : WD (LocalCorrespondence.lf w) D.N} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) {g : (LocalCorrespondence.lf w).W}
    (hg : LocalCorrespondence.LF.deg g = -1) :
    ∃ z, Diag V z ∧ a.card = D.N ∧ a.map B.iC.symm = rd (B := B) z := by
  have hn : 0 < D.N := by have := hN D; omega
  obtain ⟨hu, hr⟩ := (((hI D.K D.N φ hn ⟨hC, hS⟩).1 ar ε r hL w).2.2 V a hV).1 ha
  obtain ⟨z, hz⟩ := diag_of_unr hu hg
  have e := (hr g hg).symm.trans (diag_roots hz hg)
  refine ⟨z, hz, by rw [e]; simp, ?_⟩
  rw [e]
  simp [rd, Multiset.map_map, Function.comp_def]

theorem off_S0 {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n)) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
  rintro ⟨v, hv, hwv⟩
  rw [Datum.AuxiliaryPlaceSet₂, if_pos rfl, Set.union_empty] at hv
  exact D.qS i n (eq_of_liesOver_of_liesOver h hwv ▸ hv)

theorem ext_phi {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n)) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) :
    ∃ g : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg g = -1 := by
  obtain ⟨e, he⟩ := ext_exists h
  obtain ⟨x, g, -, -, hg⟩ := phi_exists h e he ha
  exact ⟨g, hg⟩

theorem oldform_iff_heckePolynomial_congr (hI : StrongMultiplicityOneHypothesis) (hL : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (hF : IsForm 0 χ φ) (hS : ArtinGalois.Aut.Sph φ) (hE : EvF 0 χ φ f) :
    IsOld χ φ ↔ ∀ᶠ n in NatHyperfilter₂, ∀ w : PlaceOutsideLevel D 0, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w.1 → ∀ k,
      ‖((LevelHeckePolynomial D c 0 w).map f).coeff k -
        (((1 - Polynomial.X) ^ (B.b + 1) * (1 + Polynomial.X) ^ B.b : Polynomial (Ql B.p))).coeff k‖ < 1 := by
  have hn0 : ∀ᶠ n in NatHyperfilter₂, n ≠ 0 := (Set.finite_singleton 0).compl_mem_hyperfilter
  constructor
  · rintro ⟨-, hold⟩
    filter_upwards [hold, hn0] with n hn hne w hw k
    obtain ⟨v, hv, hwv⟩ := hw
    rw [Datum.AuxiliaryPlaceSet₂, if_neg hne] at hv
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨ar, ε, r, hl⟩ := hL
    obtain ⟨g, hg⟩ := ext_phi hwv hl.1
    obtain ⟨V, hV⟩ := ((hI D.K D.N φ (by have := hN D; omega) ⟨hF.1, hS⟩).1 ar ε r hl w.1).1
    obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hF w
    obtain ⟨z, hz, hc, haz⟩ := diag_satake hI hF.1 hS hl ha hV hg
    rw [heckePolynomial_coeff_eq_satake hE w ha hc k, haz]
    refine cong_of_split ?_ k
    have hb := hn.2.2.2.2.2.2 i w.1 hne hwv ar ε r hl V
    by_cases hq : PlaceLiesAbove w.1 (D.qt i n)
    · exact split_of_blk hwv hl.1 hz (hb V hV (fun _ => rfl) fun h => absurd hq h)
    · obtain ⟨V', hV'⟩ := diag_dual_exists hz
      have := split_inv (split_of_blk hwv hl.1 (diag_dual hz hV') (hb V' hV (fun h => absurd h hq) fun _ => hV'))
      simpa [residueMultiset_inv, Multiset.map_map, Function.comp_def] using this
  · intro h
    refine ⟨hF, ?_⟩
    filter_upwards [h, hn0] with n hn hne
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hF
    refine ⟨h1, fun x => ?_, h3, fun w hw => h4 w ?_, h5, h6, ?_⟩
    · have := h2 ((B.p : ℤ_[B.p]) ^ n • x)
      rwa [pow_zero, one_smul] at this
    · rintro ⟨v, hv, hwv⟩
      rw [Datum.AuxiliaryPlaceSet₂, if_pos rfl, Set.union_empty] at hv
      exact hw ⟨v, Or.inl hv, hwv⟩
    intro i w _ hwv ar ε r hl V V' hV hsame hdual
    let w' : PlaceOutsideLevel D 0 := ⟨w, off_S0 hwv⟩
    obtain ⟨g, hg⟩ := ext_phi hwv hl.1
    obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm ⟨h1, h2, h3, h4, h5, h6, fun _ _ h0 => absurd rfl h0⟩ w'
    obtain ⟨z, hz, hc, haz⟩ := diag_satake hI h1 hS hl ha hV hg
    have hs : Split B.b (rd (B := B) z) := by
      refine split_of_cong (by simp [rd, hN D]) ?_ fun k => ?_
      · rw [show (2 : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) ((2 : ℕ) : ℚ_[B.p]) by rw [map_natCast]; norm_num, PadicAlgCl.norm_extends]
        exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2
          (by have := B.h7; omega))
      · rw [← haz, ← heckePolynomial_coeff_eq_satake hE w' ha hc k]
        exact hn w' ⟨_, by rw [Datum.AuxiliaryPlaceSet₂, if_neg hne]; exact ⟨i, rfl⟩, hwv⟩ k
    by_cases hq : PlaceLiesAbove w (D.qt i n)
    · exact blk_of_split h2 hwv hl.1 (by rw [hsame hq]; exact hz) hs
    · exact blk_of_split h2 hwv hl.1 (diag_dual hz (hdual hq)) (by rw [residueMultiset_inv]; exact split_inv hs)

end ArtinGaloisProofs.OldFormDetection

theorem ArtinGalois.Fam.oldformPropertyOfStrongMultOne_holds : ArtinGalois.Fam.OldformPropertyOfStrongMultOne :=
  fun hI hL _ _ _ _ _ _ _ _ _ _ _ hF hS hE => ArtinGaloisProofs.OldFormDetection.oldform_iff_heckePolynomial_congr hI hL hF hS hE

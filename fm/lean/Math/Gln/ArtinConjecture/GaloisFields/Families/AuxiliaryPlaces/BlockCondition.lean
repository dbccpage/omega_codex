import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.ParameterFrames
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SelectedPartAuxiliaryPlace
open ArtinGalois.Fam
open ArtinGaloisProofs.F8_blocks (weilCharacterValue chv_eq_of_artin_eq ext_data valued_lt_one_iff_norm_lt_one v_deg0 res_unit unr_val unr_of deg_eq_of_norm_artin v_one f_uniq localNorm_eq_of_embedding_eq)
open DworkFamily.St (Ql)
open LocalCorrespondence (WD lf)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {i : Fin D.r} {w : RamanujanSelberg.Pl D.K} (hv : PlaceLiesAbove w (D.q i n)) {π : (w.adicCompletion D.K)ˣ}
  (hπ : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ))

theorem residualNebentypusCharacter_unit_eq_log (hC : LocalCorrespondence.LLC) (hE : EvF n χ φ f) {z : (lf w).K} (hz : Valued.v z = 1) {y : 𝓞 D.F}
    {t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ} (ht : (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y)
    (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (he : e.Over)
    (hy : Valued.v (e.nm z - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1) :
    residualNebentypusCharacter f hv hπ z = B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n t))) := by
  rw [← psi_val hE i t]
  refine chiR_eq_psi_of_wit hv hπ hz ⟨y, ht.symm, ?_⟩
  obtain ⟨e0, he0, hsurj, hnm, hnorm⟩ := ext_data hC hv
  rw [localNorm_eq_of_embedding_eq e e0 (f_uniq e e0 he he0)] at hy
  obtain ⟨a, rfl⟩ := hsurj z
  rw [hnm] at hy
  have h1 := valued_lt_one_iff_norm_lt_one.1 hy
  rw [← hnorm, map_sub] at h1
  convert valued_lt_one_iff_norm_lt_one.2 h1 using 3
  exact (he0 _).symm

theorem c3_iff (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hK : GelfandKazhdanDuality) (hE : EvF n χ φ f) (hcu : IsAlmostSphericalCuspForm φ)
    {σ σ' : LocalCorrespondence.Irr (lf w) D.N} (hσ : ArtinGalois.Aut.Loc w φ σ) (h1 : PlaceLiesAbove w (D.qt i n) → σ' = σ)
    (h2 : ¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ σ')
    (hu : ∀ e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w), e.Over → e.f (D.unif i n) = (π : w.adicCompletion D.K)) :
    Blk χ i n w φ ↔ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ Φ : (lf w).W, LocalCorrespondence.LF.deg Φ = -1 →
      ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = (π : w.adicCompletion D.K) →
      C3 (x := lf w) B.iC ar r B.b σ' (residualNebentypusCharacter f hv hπ) Φ := by
  obtain ⟨e, he, hsurj, hnm, hnorm⟩ := ext_data hC hv
  constructor
  · intro hB ar ε r hL Φ hΦ hart
    obtain ⟨U, hU, hb⟩ := hB ar ε r hL (r (lf w) D.N σ) (r (lf w) D.N σ')
      ⟨σ, hσ, ⟨1, by simp, fun w => by simp⟩⟩ (fun ho => by rw [h1 ho])
      (fun ho => hL.2.2.dual _ _ _ _ (hK _ _ _ _ (h2 ho)))
    refine ⟨U, hU, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · obtain ⟨ha, hb'⟩ := (hb e he k).1 hk
      exact ⟨ha, hb' (ar (lf w) Φ) _ (hart.trans (hu e he).symm) fun g hg => chv_eq_of_artin_eq hL _ hg⟩
    · obtain ⟨ha, hb'⟩ := (hb e he k).2 hk
      refine ⟨fun τ hτ => ?_, ArtinGaloisProofs.F8B_tor.nil_one _,
        hb' (ar (lf w) Φ) _ (hart.trans (hu e he).symm) fun g hg => chv_eq_of_artin_eq hL _ hg⟩
      have hvz := v_deg0 hL.1 τ hτ
      obtain ⟨t, y, ht, hy⟩ := res_unit hC hv hvz
      rw [residualNebentypusCharacter_unit_eq_log hv hπ hC hE hvz ht e he (hy e he)]
      exact ha (ar (lf w) τ) y t hvz ht (hy e he) τ rfl
  · intro h ar ε r hL V V' hV hV1 hV2
    obtain ⟨Φ, hΦ, hart⟩ := ArtinGaloisProofs.F8_blocks.ex_unif hC hL.1 hv
    have hart' : ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = (π : w.adicCompletion D.K) := (hart e he).trans (hu e he)
    obtain ⟨U, hU, hb⟩ := h ar ε r hL Φ hΦ hart'
    obtain ⟨W, hW, hWc⟩ := sum_frame hS hK hL hcu hσ h1 h2 hV hV1 hV2 hU
    refine ⟨W, hW, fun e' he' j => ?_⟩
    have hval : ∀ (x : (lf w).Kˣ) (z : ℂ), (x : (lf w).K) = e'.f (D.unif i n) → ChV ar (W j) x z →
        z = weilCharacterValue (U j) Φ := fun x z hx hz => by
      rw [← hWc]
      exact (hz Φ (Units.ext (hart'.trans ((hu e' he').symm.trans hx.symm)))).symm
    refine ⟨fun hj => ⟨unr_of fun τ hτ => by rw [hWc]; exact unr_val ((hb j).1 hj).1 τ hτ,
      fun x z hx hz => by rw [hval x z hx hz]; exact ((hb j).1 hj).2⟩, fun hj => ⟨?_, ?_⟩⟩
    · intro u y t hvu ht hy g hg
      show weilCharacterValue (W j) g = _
      have hdeg : LocalCorrespondence.LF.deg g = 0 := deg_eq_of_norm_artin hL.1 g (by rw [hg, zpow_zero]; exact v_one.1 hvu)
      rw [hWc]
      refine (((hb j).2 hj).1 g hdeg).trans ?_
      rw [hg]
      exact residualNebentypusCharacter_unit_eq_log hv hπ hC hE hvu ht e' he' hy
    · intro x z hx hz
      rw [hval x z hx hz]
      exact ((hb j).2 hj).2.2

end ArtinGaloisProofs.SelectedPartAuxiliaryPlace

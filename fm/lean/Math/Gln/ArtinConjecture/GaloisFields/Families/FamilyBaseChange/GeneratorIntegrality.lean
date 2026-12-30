import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.ToralComponents
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.SymmetricFunctionIntegrality
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.RestrictedCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (lf)
variable {B : Base} {D D' : Datum B} {c : Coef B}

theorem not_in_under_of_not_in (hS : ContainsBadPlacesAbove D D') (hK : D.K ≤ D'.K) (w' : RamanujanSelberg.Pl D'.K) (hw : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0) w') :
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) (AutomorphicTensorProduct.und hK w') :=
  ArtinGaloisProofs.F8T_form.out_of hS hK 0 (fun h => absurd rfl h) w' (by simpa [Datum.AuxiliaryPlaceSet₂] using hw)

theorem in_P (L : DatumLiesOver D D') (hK : D.K ≤ D'.K) (w' : RamanujanSelberg.Pl D'.K) {v : RamanujanSelberg.Pl D.F} (hv : PlaceLiesAbove (AutomorphicTensorProduct.und hK w') v)
    (h : v ∈ D.P) : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w' := by
  rintro ⟨v1, hv1, h1⟩
  obtain ⟨v2, h2, h3⟩ := ArtinGaloisProofs.F8T_form.exists_intermediate_liesOver D.hFK D'.hFK hK hv
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D' h1 h2] at hv1
  exact hv1.2 ((L.hP v2).2 ⟨v, h, h3⟩)

set_option maxHeartbeats 800000 in
theorem integrality_of_baseChange [CanP] (hI : AutomorphicInputs) (hT : BaseChangeTowerProperties) (L : DatumLiesOver D D') {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hbc : IsCuspidalBaseChange₃ φ0 φ')
    (w' : RamanujanSelberg.Pl D'.K) (hw : D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w') : IcO c w' φ' := by
  intro ar ε r hL V' hV' U' hU' i x' z hx hz
  have := ArtinGaloisProofs.F8T_form.tcK D
  have hK := ArtinGaloisProofs.F8R_T.hK L
  set w := AutomorphicTensorProduct.und hK w' with hwdef
  have hov : PlaceLiesAbove w' w := ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow hK w'
  obtain ⟨-, hold, -, -, -, htor⟩ := 𝓕.anc
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter (ArtinGaloisProofs.F8T_form.n_pos B) φ0 hbc.1 hbc.2.2.1 r w
  obtain ⟨U, hU⟩ := htor w ar ε r hL V hV
  obtain ⟨e, he⟩ := ArtinGaloisProofs.F8R_T.ext_exists hK w w' hov
  obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex e V
  have hRV := ((hT B D.K D'.K D.N (ArtinGaloisProofs.F8T_form.n_pos B) L.reach φ0 φ' hbc).2.2.1 hK w' w hov (htor w)).2
    ar ε r hL e V R he hV hR
  have hiso : LocalCorrespondence.WD.Iso R V' :=
    ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique (ArtinGaloisProofs.F8T_form.n_pos B) φ' hbc.2.1 hL w' R V' hRV hV'
  obtain ⟨j, hj⟩ := sum_res hU hU' hR hiso i
  obtain ⟨g', hg'⟩ := (hL.1 (lf w')).1 x'
  have hd' : LocalCorrespondence.LF.deg g' = 0 := (ArtinGaloisProofs.f43.deg_zero hL.1 g').2 (by rw [hg']; exact hx)
  obtain ⟨g, hg, -⟩ := ArtinGaloisProofs.l3b.llc.2.1.2.1 _ _ e g'
  have hd : LocalCorrespondence.LF.deg g = 0 := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 ArtinGaloisProofs.l3b.llc e hg hd'
  have hz' : (U j).ρ g 0 0 = z := (hj g' g hg).symm.trans (hz g' hg')
  by_cases hwS : D.LiesAbovePlaceSet₂ (↑D.S0) w
  · obtain ⟨v, hv, hv'⟩ := hwS
    have hvP : v ∉ D.P := fun h => in_P L hK w' hv' h hw
    exact 𝓕.ico w ⟨v, ⟨hv, hvP⟩, hv'⟩ ar ε r hL V hV U hU j (ar (lf w) g) z
      ((ArtinGaloisProofs.f43.deg_zero hL.1 g).1 hd) fun h hh => (character_eq_of_artin_eq hL (U j) hh).trans hz'
  · obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hold.1 (⟨w, by simpa [Datum.AuxiliaryPlaceSet₂] using hwS⟩ : PlaceOutsideLevel D 0)
    obtain ⟨-, -, hsat⟩ := (hI.smo D.K D.N φ0 (ArtinGaloisProofs.F8T_form.n_pos B) ⟨hbc.1, hbc.2.2.1⟩).1 ar ε r hL w
    rw [← hz', one_unr hU ((hsat V a hV).1 ha).1 j hd, map_one]
    exact one_mem _

theorem generators_mem_integers_baseChange [CanP] (hT : BaseChangeTowerProperties) (L : DatumLiesOver D D') (hS : ContainsBadPlacesAbove D D') {χ0 : Arith D} {χ' : Arith D'}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hold : IsOld χ0 φ0) (hO : ContainsEigenvalues c χ0 φ0) (hbc : IsCuspidalBaseChange₃ φ0 φ')
    {y : bT D c →+* Ql B.p} (hy : LimOf χ0 y fun _ => φ0) {n : ℕ} (f : AbstractLevelHeckeAlgebra D' c n →+* Ql B.p) (hf : EvF n χ' φ' f)
    (w' : PlaceOutsideLevel D' n) : (∀ j : Fin D'.N, f (AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inl (w', j)))) ∈ Oof B c.Ep) ∧
      f (AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inr w'))) ∈ Oof B c.Ep := by
  have := ArtinGaloisProofs.F8T_form.tcK D
  have hK := ArtinGaloisProofs.F8R_T.hK L
  let w : PlaceOutsideLevel D 0 := ⟨AutomorphicTensorProduct.und hK w'.1, not_in_under_of_not_in hS hK w'.1 fun ⟨v, hv, h⟩ => w'.2 ⟨v, Or.inl hv, h⟩⟩
  obtain ⟨f0, hf0, -⟩ := hy
  obtain ⟨m, hwm, -, hfm⟩ := ((ArtinGaloisProofs.AnchorFamilyExistence.off_const w).and hf0).exists
  let wm : PlaceOutsideLevel D m := ⟨w.1, hwm⟩
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hold.1 w
  obtain ⟨d, hd⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below hK w'.1
  have ha' : SatAt w'.1 φ' (a.map (· ^ d)) :=
    (hT B D.K D'.K D.N (ArtinGaloisProofs.F8T_form.n_pos B) L.reach φ0 φ' hbc).1 w'.1 w.1 d a hd ha
  have hca : a.card = D.N := by obtain ⟨ψ, -, -, hsat⟩ := ha; exact hsat.1
  let R : Subring ℂ := (Oof B c.Ep).comap B.iC.symm.toRingHom
  have hR : ∀ z, z ∈ R ↔ B.iC.symm z ∈ Oof B c.Ep := fun z => Iff.rfl
  let q : ℂ := ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.2 fun h => w.1.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hqi : q⁻¹ ∈ R := by
    rw [hR, map_inv₀, map_natCast]
    exact nat_inv (ArtinGaloisProofs.AnchorFamilyExistence.norm_absNorm_goodPlace_eq_one w)
  have hs : ∀ i, (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ (i * (D.N - i)) = q ^ (i * (D.N - i) / 2) := fun i => by
    have hev : 2 ∣ i * (D.N - i) := by
      have hp := B.hp
      have hN : D.N = B.p := rfl
      rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Dvd.dvd.mul_right ⟨k, by omega⟩ _
      · exact Dvd.dvd.mul_left (show 2 ∣ D.N - i from by omega) _
    conv_lhs => rw [← Nat.mul_div_cancel' hev, pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ RamanujanSelberg.q w.1 from Nat.cast_nonneg _)]
    simp [RamanujanSelberg.q, q]
  have hes : ∀ i, 0 < i → i ≤ D.N → a.esymm i ∈ R := fun i h0 h1 => by
    have h := hO.1 m _ hfm (T D c m wm i)
    rw [hfm.2 wm i a h0 h1 ha, hs, ← hR] at h
    have := mul_mem (pow_mem hqi (i * (D.N - i) / 2)) h
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_mul] at this
  have hs' : ∀ i, (Real.sqrt (RamanujanSelberg.q w'.1) : ℂ) ^ (i * (D.N - i)) = (q ^ (i * (D.N - i) / 2)) ^ d := fun i => by
    have hsq : (Real.sqrt (RamanujanSelberg.q w'.1) : ℂ) = (Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ d := by
      rw [← Complex.ofReal_pow]
      congr 1
      have h0 : 0 ≤ RamanujanSelberg.q w.1 := Nat.cast_nonneg _
      rw [show RamanujanSelberg.q w'.1 = RamanujanSelberg.q w.1 ^ d from by simp [RamanujanSelberg.q, w, hd.2],
        Real.sqrt_eq_iff_mul_self_eq (pow_nonneg h0 _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
        Real.mul_self_sqrt h0]
    rw [← hs, hsq, ← pow_mul, ← pow_mul, mul_comm d]
  refine ⟨fun j => ?_, ?_⟩
  · rw [← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, hf.2 w' _ _ (Nat.succ_pos _) j.2 ha']
    refine mul_mem ?_ (esymm_pow_mem R a (fun i h0 h1 => hes i h0 (hca ▸ h1)) d _) |> (hR _).1
    show (Real.sqrt (RamanujanSelberg.q w'.1) : ℂ) ^ ((j.val + 1) * (D.N - (j.val + 1))) ∈ R
    rw [hs']
    exact pow_mem (pow_mem (natCast_mem _ _) _) _
  · have hN : 0 < D.N := ArtinGaloisProofs.F8T_form.n_pos B
    have hlast : ((lastIndex₂ D').val + 1) = D'.N := Nat.sub_add_cancel (ArtinGaloisProofs.F8T_form.n_pos B)
    have e' := congrArg f (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) w')
    rw [map_mul, map_one, ← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, hlast, hf.2 w' _ _ (ArtinGaloisProofs.F8T_form.n_pos B) le_rfl ha'] at e'
    have e := congrArg (f0 m) (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) wm)
    rw [map_mul, map_one, ← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, show (lastIndex₂ D).val + 1 = D.N from Nat.sub_add_cancel hN,
      hfm.2 wm _ _ hN le_rfl ha] at e
    have hm := hO.1 m _ hfm (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr wm)))
    have hes0 : ∀ b : Multiset ℂ, b.card = B.p → b.esymm B.p = b.prod := fun b hb => by
      simp [Multiset.esymm, ← hb, Multiset.powersetCard_self]
    have hN' : D.N = B.p := rfl
    have hN'' : D'.N = B.p := rfl
    rw [eq_inv_of_mul_eq_one_right e', hN'', Nat.sub_self, mul_zero, pow_zero, one_mul,
      hes0 _ ((a.card_map (· ^ d)).trans hca), Multiset.prod_map_pow, Multiset.map_id']
    rw [eq_inv_of_mul_eq_one_right e, hN', Nat.sub_self, mul_zero, pow_zero, one_mul, hes0 a hca] at hm
    rw [map_pow, ← inv_pow]
    exact pow_mem hm _

end ArtinGaloisProofs.BaseChangeFamilyExistence

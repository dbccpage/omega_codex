import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.PolarizationStatements
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.GaloisActionOnPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8_pol
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam ArtinGalois.Fam.F8_pol

theorem polarisedSatake_of_isInv {B : Base} {D : Datum B} (hIns : AutomorphicInputs) (hGal : D.IsGal) {g : AbsGaloisRat} (hgF : g ∈ Gal D.F)
    (hgE : g ∉ Gal B.E) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsForm n χ φ) (hI : IsInv φ) :
    IsAlmostSphericalCuspForm φ ∧ PolSat g φ := by
  have hc : RamanujanSelberg.IsCuspForm φ := hF.1
  obtain ⟨ψ, hψ, hψ0, -⟩ := hF.2.2.2.2.1
  have hs : ArtinGalois.Aut.Sph φ := sph_of_mem hψ hψ0
  have hcu : IsAlmostSphericalCuspForm φ := ⟨hc, hs⟩
  refine ⟨hcu, ?_⟩
  have hgK : ∀ x ∈ D.K, g x ∈ D.K := fun x hx => hGal g hgF x hx
  obtain ⟨ψ0, -, hψ0c, hψ0s⟩ := (hIns.smo D.K D.N φ (show 0 < D.N from B.fp.out.pos) hcu).2.2
  filter_upwards [hI g ⟨hgF, hgK⟩, cof_image hgK hs] with w hw hw2
  intro P u a hP hu ha
  have hmv : MapsPlaceTo₅ D g w u := ⟨P, hP.1, hP.2, hu.2⟩
  have hR : HasSatakeParameters₂ w φ a := ⟨φ, mem_span_self_of_isCuspForm hs hc, hc.ne, ha⟩
  have h1 := hw u a hmv hR
  rw [if_neg hgE] at h1
  obtain ⟨b, hb⟩ := hw2 P u hP hu
  have hb' : SatAt u φ b := ⟨φ, mem_span_self_of_isCuspForm hs hc, hc.ne, hb⟩
  have e := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ0c.1.ne (hψ0s u _ hb') (hψ0s u _ h1)
  rw [← e]
  exact hb

theorem under_lies {K K' : Fld} [NumberField K] [NumberField K'] (hKK : K ≤ K') {P : Ideal Zb} {w' : RamanujanSelberg.Pl K'}
    (h : Lies P w') :
    letI := ArtinGaloisProofs.F8B_loc.alg hKK
    Lies P (w'.under (𝓞 K)) := by
  letI := ArtinGaloisProofs.F8B_loc.alg hKK
  refine ⟨h.1, ?_⟩
  show P.under (𝓞 K) = w'.asIdeal.under (𝓞 K)
  rw [← h.2, Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap, ArtinGaloisProofs.F8B_loc.algebraMap_O_comp hKK]

theorem liesOver_degree_under {K K' : Fld} [NumberField K] [NumberField K'] (hKK : K ≤ K') (w' : RamanujanSelberg.Pl K') :
    letI := ArtinGaloisProofs.F8B_loc.alg hKK
    ∃ f, LiesOverWithResidueDegree w' (w'.under (𝓞 K)) f := by
  letI := ArtinGaloisProofs.F8B_loc.alg hKK
  have hu := ArtinGaloisProofs.F8B_loc.under_of_liesOver hKK (ArtinGaloisProofs.F8B_loc.liesOver_under₄ hKK w')
  haveI : w'.asIdeal.LiesOver (w'.under (𝓞 K)).asIdeal := ⟨hu.symm⟩
  have e := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 K') (w'.under (𝓞 K)).asIdeal w'.asIdeal
  exact ⟨_, ArtinGaloisProofs.F8B_loc.liesOver_under₄ hKK w', e.symm⟩

theorem polSat_of_baseChange {K K' : Fld} [NumberField K] [NumberField K'] (hKK : K ≤ K') {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}
    {φ' : RamanujanSelberg.G K' n → ℂ} {g g' : AbsGaloisRat} (hgK : ∀ x ∈ K, g x ∈ K) (hg'K' : ∀ x ∈ K', g' x ∈ K')
    (hk : g⁻¹ * g' ∈ Gal K) (polarization_condition : PolSat g φ) (hbc : IsCuspidalBaseChange₃ φ φ') : PolSat g' φ' := by
  letI := ArtinGaloisProofs.F8B_loc.alg hKK
  obtain ⟨-, hc', hs, -, hb⟩ := hbc
  have hb2 := cof_image hg'K' hb
  filter_upwards [hb, hb2, ArtinGaloisProofs.F8B_loc.ev_under hKK polarization_condition, ArtinGaloisProofs.F8B_loc.ev_under hKK hs] with w' hw1 hw2 hw3 hw4
  intro P u a hP hu ha
  obtain ⟨f, hf⟩ := liesOver_degree_under hKK w'
  obtain ⟨b, hbs⟩ := hw4
  have e1 : a = b.map (· ^ f) := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hc'.ne ha (hw1 _ f b hf hbs)
  have hPw : Lies P (w'.under (𝓞 K)) := under_lies hKK hP
  have hkP : Lies ((g⁻¹ * g') • P) (w'.under (𝓞 K)) :=
    ⟨smul_max _ hP.1, by rw [under_smul_fix hk]; exact hPw.2⟩
  have hgk : g • ((g⁻¹ * g') • P) = g' • P := by rw [smul_smul, mul_inv_cancel_left]
  have hu2 : Lies (g • ((g⁻¹ * g') • P)) (u.under (𝓞 K)) := by rw [hgk]; exact under_lies hKK hu
  have hsat2 := hw3 _ _ b hkP hu2 hbs
  have hn1 := lies_norm hg'K' hP hu
  have hn2 := lies_norm hgK hkP hu2
  obtain ⟨f', hf'⟩ := liesOver_degree_under hKK u
  have hdeg : LiesOverWithResidueDegree u (u.under (𝓞 K)) f := by
    refine ⟨hf'.1, ?_⟩
    rw [hn1, hf.2, hn2]
  have h3 := hw2 P u hP hu _ f _ hdeg hsat2
  rw [e1, Multiset.map_map]
  rw [Multiset.map_map] at h3
  convert h3 using 2
  simp [inv_pow]

end ArtinGaloisProofs.F8_pol

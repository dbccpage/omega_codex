import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.ConditionalCompatibility

set_option autoImplicit false

open Polynomial Filter Topology ArtinGalois.Fam ArtinGalois.BImp
open scoped NumberField Classical

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem ht_const {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {y : bT D c →+* DworkFamily.St.Ql B.p} (h : LimOf χ y fun _ => φ) {w : RamanujanSelberg.Pl D.K} (hw : Off D fun _ => w)
    {a : Multiset ℂ} (ha : HasSatakeParameters₂ w φ a) : (LimitHeckePolynomial₂ D c fun _ => w).map y = hp B a := by
  obtain ⟨f, hf, hl⟩ := h
  ext k
  rw [coeff_map]
  refine tendsto_nhds_unique (ArtinGaloisProofs.AnchorFamilyExistence.tendsto_coeff_Hn_coeff_HW hw hl k) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hw, hf] with n hn hn'
  rw [dif_pos hn]
  have hs := ha
  obtain ⟨ψ, -, -, hsat⟩ := hs
  exact (ArtinGaloisProofs.AnchorFamilyExistence.map_coeff_heckePolynomial_of_satake coefficientRingProperties_holds ⟨w, hn⟩ (f n) a hsat.1
    (fun i h0 h1 => hn'.2.2 ⟨w, hn⟩ i a h0 h1 ha) k).symm

set_option maxHeartbeats 800000 in
theorem closed_point_identity_of_descent (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (h : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (h' : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K)
    (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c)
    (x1 : T.A →+* DworkFamily.St.Ql U.B.p) (g1 : T.A →+* Germ U.Gr.D U.c)
    (hpt : ∃ φ1 χ, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 ∧ Arith.IsOrigin χ ∧ T.IsPt χ x1 φ1)
    (hg1 : ToGerm (D := U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') x1 g1)
    (hφ : ∀ φ1, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 → ∀ (P : Ideal DworkFamily.St.Zb) (f : ℕ)
      (w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) (a : Multiset ℂ), P.IsMaximal → (U.B.p : DworkFamily.St.Zb) ∉ P →
      w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) →
      DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P = DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) P ^ f →
      ∀ φ, DworkFamily.St.IsFrob (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P φ → SatAt w φ1 a →
      IsRootPowerPolynomial f (reflect U.Gr.D.N (hp U.B a))
        (Finset.univ.val.map fun a => X - C ((U.Δ.d8.ψ ((U.Δ.d8.s a)⁻¹ * φ⁻¹ * U.Δ.d8.s a)).val 0 0 :
          DworkFamily.St.Ql U.B.p)).prod) :
    ClosedPointRootsOn U V K0 h h' T g1 := by
  intro P f hPm hpP hq φ hφF
  obtain ⟨φ1, χ, hd, -, hpt⟩ := hpt
  have := hPm
  have h1 : ∃ w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F), w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) :=
    exists_place_asIdeal_eq_under₂ P
  have eH1 : H1 U K0 h h' T P = reflect U.Gr.D.N (T.H fun _ => h1.choose) := dif_pos h1
  have hx : (algebraMap U.S.E (DworkFamily.St.Ql U.B.p)).comp ((ArtinGalois.JG.GermOf U V).pt0.comp (V.j.comp g1)) = x1 := by
    ext t
    show algebraMap U.S.E (DworkFamily.St.Ql U.B.p) (MvPowerSeries.constantCoeff (V.j (g1 t))) = x1 t
    rw [cc_j, ← hg1.2.2.2]
    rfl
  rw [Polynomial.map_map, hx, eH1, ← reflect_map]
  have hp1 : (U.B.p : 𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) ∉ h1.choose.asIdeal := p_not_mem P _ h1.choose_spec U.B.p hpP
  have hoff : Off (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') fun _ => h1.choose :=
    ArtinGaloisProofs.FamilyInductionBase.off_const (D := U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.Gr.seed.2.1 h1.choose hp1
  have hL : LimOf χ (x1.comp T.π) (fun _ => φ1) := hpt.1.2
  obtain ⟨fs, hfs, hl⟩ := hL
  have hev := hoff.and hfs
  obtain ⟨n, hn, hn'⟩ := hev.exists
  have hF : IsForm n χ φ1 := hn'.1
  have hn2 : ¬ (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h').LiesAbovePlaceSet₂
      (↑(U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h').S0 ∪ (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h').AuxiliaryPlaceSet₂ n)
      h1.choose := hn
  have hU : ArtinGalois.Aut.Unr h1.choose φ1 := hF.2.2.2.1 h1.choose hn2
  obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hU
  have hsat : HasSatakeParameters₂ (D := U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') h1.choose φ1 a := ⟨ψ, hψ, hne, ha⟩
  have eT : (T.H fun _ => h1.choose).map x1 = hp U.B a := by
    rw [Cmp.H, Polynomial.map_map]
    exact ht_const (D := U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') (c := U.c) (χ := χ) ⟨fs, hfs, hl⟩ hoff hsat
  rw [eT]
  exact hφ φ1 hd P f h1.choose a hPm hpP h1.choose_spec hq φ hφF hsat

theorem hecke_compatibility_of_closed_point_identity (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (hS : ArtinGalois.BEnd.Sol K0 U.Δ.d1.L)
    (hH1 : ∀ φ1, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 → ∀ (w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) a i,
      (U.B.p : 𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) ∉ w.asIdeal → SatAt w φ1 a → (hp U.B a).coeff i ∈ Oof U.B U.c.Ep)
    (hH2 : ∀ z : DworkFamily.St.Ql U.B.p, z ^ (DworkFamily.St.Gal U.Gr.D.K).relIndex (DworkFamily.St.Gal (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) = 1 →
      z ∈ Oof U.B U.c.Ep)
    (intg : ∀ s : WeightDiamondIwasawaAlgebra U.Gr.D U.c, ∃ u, V.j (V.g (algebraMap (WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT s)) =
      MvPowerSeries.map (toE U.S.E) u)
    (hφ : ∀ φ1, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 → ∀ (P : Ideal DworkFamily.St.Zb) (f : ℕ)
      (w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) (a : Multiset ℂ), P.IsMaximal → (U.B.p : DworkFamily.St.Zb) ∉ P →
      w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) →
      DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P = DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) P ^ f →
      ∀ φ, DworkFamily.St.IsFrob (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P φ → SatAt w φ1 a →
      IsRootPowerPolynomial f (reflect U.Gr.D.N (hp U.B a))
        (Finset.univ.val.map fun a => X - C ((U.Δ.d8.ψ ((U.Δ.d8.s a)⁻¹ * φ⁻¹ * U.Δ.d8.s a)).val 0 0 :
          DworkFamily.St.Ql U.B.p)).prod) :
    ImpF2 U.Δ.d8 U.Δ.d9 U.S.E (ArtinGalois.JG.GermOf U V) K0 :=
  germ_hecke_compatibility_conditional U V K0 hS hH1 hH2 intg fun T x1 g1 hpt hg1 =>
    closed_point_identity_of_descent U V K0 _ _ T x1 g1 hpt hg1 hφ

end ArtinGaloisProofs.ReflectedHeckePolynomial

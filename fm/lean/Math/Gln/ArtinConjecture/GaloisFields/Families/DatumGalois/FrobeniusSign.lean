import Gln.ArtinConjecture.GaloisFields.Families.DatumGalois.SmallPlace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.PowerSums
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.FromCharacters
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF TotReal)
noncomputable section
namespace ArtinGaloisProofs.F0K_gal

theorem card_le_of_pow {R : Type} [CommRing R] [IsDomain R] (q : ℕ) (hq : 1 < q) (h : ∀ z : R, z ^ q = z) :
    Nat.card R ≤ q := by
  by_cases hfin : Finite R
  · have := Fintype.ofFinite R
    have hdeg : (Polynomial.X ^ q - Polynomial.X : Polynomial R).natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
    have hp : (Polynomial.X ^ q - Polynomial.X : Polynomial R) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hsub : (Finset.univ : Finset R) ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial R).roots.toFinset := by
      intro z _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      simp [h z]
    calc Nat.card R = (Finset.univ : Finset R).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots' _
      _ = q := hdeg
  · have := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

theorem residueNorm_eq_of_dec_le {k K : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ K] (hkK : k ≤ K) {P : Ideal Zb}
    (hP : P.IsMaximal) (hdec : DecompositionGroupAt P ⊓ Gal k ≤ Gal K) : qN K P = qN k P := by
  obtain ⟨hb, ek, rk, ⟨f9, hf9⟩, hmono, -⟩ := (RegularReciprocity.fFrob k inferInstance).1 P hP
  obtain ⟨-, eK, rK, -⟩ := (RegularReciprocity.fFrob K inferInstance).1 P hP
  have hdvd := (hmono K inferInstance hkK).1
  have hge : qN k P ≤ qN K P := by
    rw [ek, eK]; exact Nat.pow_le_pow_right (by omega) (Nat.le_of_dvd rK hdvd)
  have hf9K : f9 ∈ Gal K := hdec (Subgroup.mem_inf.2 ⟨ArtinGaloisProofs.b1_omega.frob_dec hP hf9, hf9.1⟩)
  have hq1 : 1 < qN k P := by
    rw [ek]; exact Nat.one_lt_pow (by omega) hb
  have hle : qN K P ≤ qN k P := by
    unfold qN
    have : (P.under (𝓞 K)).IsPrime := Ideal.comap_isPrime _ _
    apply card_le_of_pow _ hq1
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq]
    change algebraMap (𝓞 K) Zb (y ^ qN k P - y) ∈ P
    have h1 := hf9.2 (algebraMap (𝓞 K) Zb y)
    have h2 : f9 • (algebraMap (𝓞 K) Zb y) = algebraMap (𝓞 K) Zb y :=
      NumberField.RingOfIntegers.ext (RegularReciprocity.PadicHodgeComparison.mem_gal.1 hf9K _ (y : K).2)
    rw [h2] at h1
    have h3 := P.neg_mem h1
    rw [neg_sub] at h3
    rwa [map_sub, map_pow]
  omega

theorem app_inv (g : AbsGaloisRat) (z : Qb) : g (g⁻¹ z) = z := by
  simpa using ArtinGaloisProofs.F0K_psi.inv_app g⁻¹ z

theorem fix_conj {s : Qb} (hs : ∀ g : AbsGaloisRat, g s = s ∨ g s = -s) (σ f : AbsGaloisRat) : (σ⁻¹ * f * σ) s = s ↔ f s = s := by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have e1 : σ⁻¹ (f (σ s)) = s ↔ f (σ s) = σ s := by
    constructor
    · intro e
      have := congrArg σ e
      rwa [app_inv] at this
    · intro e
      rw [e, ArtinGaloisProofs.F0K_psi.inv_app]
  rw [e1]
  rcases hs σ with h | h <;> rw [h]
  rw [map_neg, neg_inj]

theorem sq_ne_neg {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ -ArtinGalois.Data.sq a := by
  intro h
  have h2 : ArtinGalois.Data.sq a = 0 := by
    have : (2 : Qb) * ArtinGalois.Data.sq a = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · norm_num at h3
    · exact h3
  have h4 := ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq a
  rw [h2] at h4
  have h5 : (algebraMap ℚ Qb) a = 0 := by rw [← h4]; ring
  exact ha ((map_eq_zero_iff _ (algebraMap ℚ Qb).injective).1 h5)

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem omega_eq_neg_one_of_apply_sqrt_ne {f : AbsGaloisRat} (h : f (ArtinGalois.Data.sq (d2.l1 : ℚ)) ≠ ArtinGalois.Data.sq (d2.l1 : ℚ)) : d2.ω f = -1 := by
  simp only [I2.ω, ArtinGalois.Data.quad, if_neg h]

theorem omR (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ i P f, ArtinGalois.Fam.Lies P (D.q i n) → IsFrob D.F P f → d2.ω f = -1 := by
  obtain ⟨gg, hgs, hev⟩ := hD.2.2.2.2.2.2.2.2
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have fdF : FiniteDimensional ℚ D.F := inferInstance
  have fd9 : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.b1_omega.F_facts d9).1
  have cl := hyp.2.2.2.1 B.p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  have hn0 : ∀ i, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ h ∈ DecompositionGroupAt (d11.q (gg i) n) ⊓ Gal d9.F, ∀ σ ∈ Gal d9.F, ∀ x ∈ D.F,
      h (σ x) = σ x := fun i => (cl (gg i) (hgs i) 0).2.2.2.2 D.F hD.1 fdF
  choose n0 hn0 using hn0
  have hev2 : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∀ i, n0 i ≤ n := by
    rw [Filter.eventually_all]
    intro i
    refine Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  filter_upwards [hev, hev2] with n hn hn2
  intro i P f hP hf
  obtain ⟨σ, hσ, rfl⟩ := hn.1 i P hP
  set Q := d11.q (gg i) n with hQ
  have hQm : Q.IsMaximal := (d11.frob (gg i) (hgs i) n).1
  have hmax : (σ • Q).IsMaximal := max_smul hQm σ
  have hdec : DecompositionGroupAt (σ • Q) ⊓ Gal d9.F ≤ Gal D.F := by
    intro h hh
    rw [Subgroup.mem_inf] at hh
    have hu : σ⁻¹ * h * σ ∈ DecompositionGroupAt Q ⊓ Gal d9.F := by
      refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hσ) hh.2) hσ⟩
      show (σ⁻¹ * h * σ) • Q = Q
      have e : h • σ • Q = σ • Q := hh.1
      rw [mul_smul, mul_smul, e, inv_smul_smul]
    refine RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => ?_
    have e := hn0 i n (hn2 i) _ hu σ⁻¹ (inv_mem hσ) x hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, app_inv] at e
    have e2 := congrArg σ e
    rwa [app_inv, app_inv] at e2
  have qeq : qN D.F (σ • Q) = qN d9.F (σ • Q) := residueNorm_eq_of_dec_le hFD.1 hmax hdec
  have qeq2 : qN d9.F (σ • Q) = qN d9.F Q := by
    unfold qN; rw [show (σ • Q).under (𝓞 d9.F) = Q.under (𝓞 d9.F) from ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul hσ Q]
  have hf0 : IsFrob d9.F Q (σ⁻¹ * f * σ) := by
    refine ⟨mul_mem (mul_mem (inv_mem hσ) (RegularReciprocity.PadicHodgeComparison.gal_anti hFD.1 hf.1)) hσ, fun x => ?_⟩
    have h1 := hf.2 (σ • x)
    rw [qeq, qeq2] at h1
    have h2 := (Ideal.mem_pointwise_smul_iff_inv_smul_mem).1 h1
    rw [smul_sub, smul_pow', inv_smul_smul] at h2
    rwa [mul_smul, mul_smul]
  set s := ArtinGalois.Data.sq (d2.l1 : ℚ) with hs
  have hl1 : (d2.l1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d2.prime.2.2.1.ne_zero
  have hsF : s ∈ d11.Fn n := d11.big n ((le_sup_of_le_left (le_sup_right (a := d9.K)) : sqrtF (d2.l1 : ℚ) ≤ _)
    (IntermediateField.subset_adjoin ℚ {s} rfl))
  have hfr := (d11.frob (gg i) (hgs i) n).2.2 _ hf0 s hsF
  have hg1 := ((d11.refl (gg i) (hgs i)).1).2.2
  have hgs' : gg i s = -s := by
    rcases ArtinGaloisProofs.InducedHodgeTateWeightStep.apply_sqrt_eq_or_eq_neg₂ (d2.l1 : ℚ) (gg i) with h | h
    · exfalso
      have := ArtinGaloisProofs.F0K_psi.omega_eq_one_iff_apply_sqrt.2 h
      rw [hg1] at this; norm_num at this
    · exact h
  rw [hgs'] at hfr
  have hf0s : (σ⁻¹ * f * σ) s = -s := by
    have e := app_inv (σ⁻¹ * f * σ) s
    rw [hfr, map_neg] at e
    exact neg_eq_iff_eq_neg.1 e
  have hne : (σ⁻¹ * f * σ) s ≠ s := by rw [hf0s]; exact (sq_ne_neg hl1).symm
  exact omega_eq_neg_one_of_apply_sqrt_ne ((fix_conj (ArtinGaloisProofs.InducedHodgeTateWeightStep.apply_sqrt_eq_or_eq_neg₂ (d2.l1 : ℚ)) σ f).not.1 hne)

end ArtinGaloisProofs.F0K_gal

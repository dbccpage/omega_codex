import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.SatakeParameter
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroups.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.Polarization.Involution
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.FamilyPolarisation
open Filter Polynomial NumberField
open scoped Pointwise
open ArtinSoluble (GQ QPlace Qb AlgebraicIntegers₃)
open ArtinSoluble.Main.LayerFamilies (pl)
open DworkFamily.St (Fld Gal)

theorem euler_sat {k : Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π : ArtinSoluble.Z.Form} (h : ArtinGalois.ZW.IsOf π φ) :
    π.G = k.fixingSubgroup ∧ π.N = n ∧ ArtinGalois.Aut.Sph φ ∧ RamanujanSelberg.IsCuspForm φ ∧
      (∀ v v', π.pl v = π.pl v' ↔ pl k v = pl k v') ∧
      ∀ v a, RamanujanSelberg.Sat (pl k v) φ a → π.euler (π.pl v) = ArtinSoluble.Z.ofRoots a := by
  have ev := @ArtinSoluble.Z.Form.IsPar.eval_euler π
  have ex := π.exists_isPar
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  refine ⟨rfl, rfl, sp, cu, fun v v' => Iff.rfl, fun v a ha => Polynomial.funext fun t => ?_⟩
  obtain ⟨V, hV⟩ := ex (pl k v)
  obtain ⟨Φ, hΦ⟩ := ArtinSoluble.Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl k v))
  refine (ev hV hΦ t).trans ?_
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  have hsat : ArtinGalois.Fam.SatAt (pl k v) φ a := ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm sp cu, cu.ne, ha⟩
  obtain ⟨u, e⟩ := ((ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds).2 k n φ pos ⟨cu, sp⟩ ar ε r L _ V a
    ⟨σ, ⟨sp, loc⟩, iso⟩).1 hsat
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ =>
    ArtinSoluble.Z.Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨ArtinSoluble.Z.Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
  have k : (V.ρ Φ ^ 1).charpolyRev = ArtinSoluble.Z.ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) :=
    Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det :=
    (RingHom.map_det (evalRingHom t) _).trans (congrArg _ (by
      ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem prod_satake_eq_avatar_frobenius {J : ArtinGalois.Fam.Base} {k : Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ}
    (hφ : RamanujanSelberg.IsCuspForm φ) {ρ : DworkFamily.St.Rep J.p 1} (hρ : ArtinGalois.Fam.IsCentralCharacterAvatar J φ ρ) :
    ∀ᶠ w in cofinite, ∀ (P : Ideal AlgebraicIntegers₃) (f : GQ) a, ArtinGalois.Fam.Lies P w → DworkFamily.St.IsFrob k P f → RamanujanSelberg.Sat w φ a →
      a.prod = J.iC ((ρ f⁻¹).val 0 0) := by
  obtain ⟨φ1, h1, hz, sph, hrep, hss, hwd⟩ := hρ
  have hp : ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, (J.p : 𝓞 k) ∉ w.asIdeal := by
    rw [Filter.eventually_cofinite]
    have h0 : Ideal.span {(J.p : 𝓞 k)} ≠ 0 := by
      simp [Nat.Prime.ne_zero (Fact.out : J.p.Prime)]
    refine (Ideal.finite_factors h0).subset fun w hw => ?_
    simpa [Ideal.dvd_span_singleton] using hw
  obtain ⟨ar, ε, r, hL⟩ := ArtinSoluble.Z.Form.FC.llc.2.2.1
  have hS := ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds
  filter_upwards [hp, sph] with w hw hb P f a hP hf ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.UnitarySatakeUniqueness.exists_unif w
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 hφ.ne
  obtain ⟨g1, hg1⟩ : ∃ g, φ1 g ≠ 0 := Function.ne_iff.1 h1.ne
  have ea := ArtinGaloisProofs.F8B_cen.apply_dia_uniformizer_mul_of_satake ha ϖ hϖ g0
  have eb := ArtinGaloisProofs.F8B_cen.apply_dia_uniformizer_mul_of_satake hb ϖ hϖ
  rw [hz] at ea
  have e1 := mul_right_cancel₀ hg0 ea
  have e2 : φ1 (RamanujanSelberg.blockScalarDiagonal 1 (ArtinGaloisProofs.F8B_cen.loc w ϖ)) = b.prod * φ1 1 := by simpa using eb 1
  have h11 : φ1 1 = 1 := by
    have := hz 1 g0
    rw [ArtinGaloisProofs.F8B_cen.scalarGL_one₂, one_mul, ArtinGaloisProofs.F8B_cen.scalarGL_one₂] at this
    exact mul_right_cancel₀ hg0 (by rw [one_mul]; exact this.symm)
  rw [h11, mul_one, e1] at e2
  obtain ⟨V, hV⟩ := (hS.1 k 1 φ1 one_pos ⟨h1, sph⟩ ar ε r hL w).1
  obtain ⟨i, w0, hi, himg, hd⟩ := ArtinGaloisProofs.UnramifiedParameterAlgebra.frob_lift hP hf
  obtain ⟨σ, hσ, hiso⟩ := hV
  have hwd' := (hwd ar ε r hL w σ i hσ hi).1 hw
  have hsat : ArtinGalois.Fam.SatAt w φ1 b := ⟨φ1, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm sph h1, h1.ne, hb⟩
  have hr := ((hS.2 k 1 φ1 one_pos ⟨h1, sph⟩ ar ε r hL w _ b ⟨σ, hσ, ArtinSoluble.Z.Form.FC.iso_refl _⟩).1 hsat).2 w0 hd
  rw [e2, ← hr, ArtinGaloisProofs.UnramifiedSatakeFrobenius.roots_one, Multiset.prod_singleton, ArtinGaloisProofs.UnramifiedSatakeFrobenius.read_wd hwd' himg]

theorem central {J : ArtinGalois.Fam.Base} {k : Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π : ArtinSoluble.Z.Form}
    (h : ArtinGalois.ZW.IsOf π φ) {g c : GQ} (hgk : ∀ x ∈ Gal k, g⁻¹ * x * g ∈ Gal k) (hgn : g ∉ Gal k)
    (hg2 : g * g ∈ Gal k) (hc : g⁻¹ * c ∈ Gal k) {ρ : DworkFamily.St.Rep J.p 1} (hρ : ArtinGalois.Fam.IsCentralCharacterAvatar J φ ρ)
    (hinv : ∀ h ∈ Gal k, ρ ((g * h) ^ 2) = 1) :
    ∀ᶠ v in ArtinSoluble.Z.almostAll, π.pl (c • v) = π.pl v →
      ∃ a, π.euler (π.pl v) = ArtinSoluble.Z.ofRoots a ∧ a.card = π.N ∧ a.prod = 1 := by
  obtain ⟨hG, hN, hsph, hcu, hpl, he⟩ := euler_sat h
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal k) (Gal k).one_mem
  filter_upwards [(ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite (k := k)).eventually (prod_satake_eq_avatar_frobenius hcu hρ),
    (ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite (k := k)).eventually hsph,
    ArtinSoluble.Main.LayerFamilies.eventually_unr ((ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal k).mem_nhds (Gal k).one_mem)] with v hpa ⟨a, ha⟩ hI hv
  refine ⟨a, he v a ha, ha.1.trans hN.symm, ?_⟩
  obtain ⟨u, hu, hσ⟩ := fixed_dec ((hpl _ _).1 hv)
  have hσg : g⁻¹ * (u * c) ∈ Gal k := by
    simpa [mul_assoc] using mul_mem (hgk u hu) hc
  obtain ⟨φv, hφ⟩ := v.exists_isFrob
  have hspec := ArtinSoluble.Main.LayerFamilies.frob_mem (k := k) hφ hI
  set d := ArtinSoluble.Z.resDeg k.fixingSubgroup v with hd
  obtain ⟨j, i, hi, e⟩ := hφ.generates (U := W.toSubgroup) W.isOpen hσ
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, QuotientGroup.eq] at e
  have hj : g⁻¹ * φv ^ j ∈ Gal k := by
    have := mul_mem (mul_mem hσg (hW e)) (inv_mem (hI i hi))
    simpa [mul_assoc] using this
  have hnj : ¬ d ∣ j := fun hdj => hgn (by
    simpa using inv_mem (mul_mem hj (inv_mem ((hspec j).2 hdj))))
  have h2j : d ∣ 2 * j := (hspec _).1 (by
    have : φv ^ (2 * j) = g * g * (g⁻¹ * (g⁻¹ * φv ^ j) * g) * (g⁻¹ * φv ^ j) := by
      simp [two_mul, pow_add, mul_assoc]
    rw [this]
    exact mul_mem (mul_mem hg2 (hgk _ hj)) hj)
  obtain ⟨t, ht⟩ := h2j
  obtain ⟨s, hs⟩ : Odd t := by
    by_contra hE
    obtain ⟨s, rfl⟩ := Nat.not_odd_iff_even.1 hE
    exact hnj ⟨s, by rw [Nat.mul_add] at ht; omega⟩
  subst hs
  obtain ⟨e', he'⟩ : Even d := by
    have : Even (d * (2 * s + 1)) := ⟨j, by omega⟩
    simpa [Nat.even_mul, Nat.even_add_one] using this
  have hje : j = e' + d * s := by rw [he'] at ht ⊢; ring_nf at ht ⊢; omega
  have hh : g⁻¹ * φv ^ e' ∈ Gal k := by
    have := mul_mem hj (inv_mem ((hspec _).2 (dvd_mul_right d s)))
    rw [hje, pow_add] at this
    simpa [mul_assoc] using this
  have hdd : φv ^ d = (g * (g⁻¹ * φv ^ e')) ^ 2 := by
    rw [mul_inv_cancel_left, ← pow_mul, he', mul_two]
  have hf : DworkFamily.St.IsFrob k v.ideal (φv ^ d)⁻¹ := by
    refine ⟨inv_mem ((hspec d).2 dvd_rfl), fun x => ?_⟩
    rw [ArtinSoluble.Main.LayerFamilies.qN_eq_absNorm_pl, ArtinSoluble.Main.LayerFamilies.absNorm_place, ← hd, ← inv_pow]
    exact ArtinSoluble.Main.LayerFamilies.frob_pow hφ d x
  rw [hpa v.ideal _ a ⟨v.isMaximal, rfl⟩ hf ha, inv_inv, hdd, hinv _ hh]
  simp

theorem coeff_ofRoots {a : Multiset ℂ} {N : ℕ} (h : a.card = N) (hN : Odd N) (hp : a.prod = 1) :
    (ArtinSoluble.Z.ofRoots a).coeff N = -1 := by
  have key : ∀ b : Multiset ℂ, (ArtinSoluble.Z.ofRoots b).natDegree ≤ b.card ∧
      (ArtinSoluble.Z.ofRoots b).coeff b.card = (-1) ^ b.card * b.prod := by
    intro b
    induction b using Multiset.induction with
    | empty => simp [ArtinSoluble.Z.ofRoots]
    | cons x b ih =>
      have e : ArtinSoluble.Z.ofRoots (x ::ₘ b) = ArtinSoluble.Z.ofRoots b - C x * (X * ArtinSoluble.Z.ofRoots b) := by
        rw [ArtinSoluble.Z.ofRoots_cons]; ring
      refine ⟨?_, ?_⟩
      · rw [ArtinSoluble.Z.ofRoots_cons, Multiset.card_cons, add_comm b.card]
        refine natDegree_mul_le.trans (add_le_add ?_ ih.1)
        exact (natDegree_sub_le _ _).trans (by simp [(natDegree_C_mul_le x X).trans natDegree_X_le])
      · rw [e, Multiset.card_cons, coeff_sub, coeff_C_mul, coeff_X_mul, ih.2,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1), Multiset.prod_cons]
        ring
  rw [← h, (key a).2, h, hN.neg_one_pow, hp, mul_one]

end ArtinGaloisProofs.FamilyPolarisation

import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.DegreeArgument
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.InvariantForms
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFractionField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

section
variable {B : Base} {D : Datum B}

theorem eventually_cofinite_not_in_union_Rn (n : ℕ) : ∀ᶠ w in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  have hZ : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F)).Finite := by
    refine D.S0.finite_toSet.union ?_
    unfold Datum.AuxiliaryPlaceSet₂
    split_ifs
    · exact Set.finite_empty
    · exact Set.finite_range _
  rw [Filter.eventually_cofinite]
  refine (hZ.biUnion fun v _ => ArtinGaloisProofs.NebentypusDeterminant.finite_places_over₂ (D := D) v).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, not_not] at hw
  obtain ⟨v, hv, ho⟩ := hw
  exact Set.mem_iUnion₂.2 ⟨v, hv, ho⟩

theorem esymm0 (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem sqrt_ne (w : RamanujanSelberg.Pl D.K) : ((Real.sqrt (RamanujanSelberg.q w) : ℝ) : ℂ) ≠ 0 := by
  refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_)
  have : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero this

end

end ArtinGaloisProofs.HeckeFractionField

namespace ArtinGaloisProofs.HeckeFractionField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

theorem chi_eq (hS : WeightRingProperties) {B : Base} {D : Datum B} {c : Coef B} {χ χ' : Arith D} {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p}
    (h : EvSr χ f) (h' : EvSr χ' f) : χ = χ' := by
  have e : ∀ g : WeightGroup D × Dg D, ((χ.μ g.1 : Ql B.p) * χ.δ g.2) = (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 :=
    fun g => (h.2.1 g).symm.trans (h'.2.1 g)
  refine (hS B D c).2.2.2.2.1 χ χ' (MonoidHom.ext fun g => Units.ext ?_) (MonoidHom.ext fun g => Units.ext ?_)
  · simpa using e (g, 1)
  · simpa using e (1, g)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem appr_of_cl (hUp : Up) (hAF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) {χ : Arith D} {y : 𝓕.TT →+* Ql B.p}
    (hy : 𝓕.Cl χ y) : ∃ Fs, 𝓕.Appr χ y Fs ∧ ∀ᶠ n in NatHyperfilter₂, IsAlmostSphericalCuspForm (Fs n) := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -⟩ := (hAF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, -, -, -, -, happ, -⟩ := hP
  obtain ⟨⟨Fs, ⟨f, hf, hlim⟩, hsi⟩, -⟩ := happ χ (y.comp (algebraMap 𝓕.A 𝓕.TT)) ⟨hy.1, hy.2.1, hy.2.2⟩
  refine ⟨Fs, ⟨hy, ⟨f, hf, hlim⟩, hsi.mono fun _ h => h.2⟩, ?_⟩
  filter_upwards [hf, hsi] with n h1 h2
  exact ⟨h1.1.1, h2.1⟩

theorem appr_eqv (hUp : Up) (hAF : FamilyThroughAnchorTheorems) (hS : WeightRingProperties) (𝓕 : FamilyThroughAnchor 𝔊 φ0) {χ1 χ2 : Arith D}
    {z : 𝓕.TT →+* Ql B.p} {Fs1 Fs2 : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (h1 : 𝓕.Appr χ1 z Fs1) (h2 : 𝓕.Appr χ2 z Fs2)
    (s1 : ∀ᶠ n in NatHyperfilter₂, IsAlmostSphericalCuspForm (Fs1 n)) (s2 : ∀ᶠ n in NatHyperfilter₂, IsAlmostSphericalCuspForm (Fs2 n)) :
    ∀ᶠ n in NatHyperfilter₂, ArtinGaloisProofs.InvariantCyclicDescent.Eqv (Fs1 n) (Fs2 n) := by
  obtain rfl := chi_eq hS h1.1.2.2 h2.1.2.2
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -⟩ := (hAF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, -, -, -, -, happ, -⟩ := hP
  obtain ⟨f1, hf1, hl1⟩ := h1.2.1
  obtain ⟨f2, hf2, hl2⟩ := h2.2.1
  have hu := (happ χ1 (z.comp (algebraMap 𝓕.A 𝓕.TT)) ⟨h1.1.1, h1.1.2.1, h1.1.2.2⟩).2 Fs1 Fs2
    ⟨⟨f1, hf1, hl1⟩, (h1.2.2.and s1).mono fun _ h => ⟨h.2.2, h.1⟩⟩
    ⟨⟨f2, hf2, hl2⟩, (h2.2.2.and s2).mono fun _ h => ⟨h.2.2, h.1⟩⟩
  filter_upwards [hu, hf1, hf2, s1, s2] with n hn e1 e2 c1 c2
  have hff := hn (f1 n) (f2 n) e1.2 e2.2
  filter_upwards [ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr c1, ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr c2, eventually_cofinite_not_in_union_Rn (D := D) n] with w a1 a2 hw
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_esymm (n := D.N) a1.1 a2.1 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [esymm0, esymm0]
  · have q1 := e1.2.2 ⟨w, hw⟩ i _ hi0 hi (ArtinGaloisProofs.F8T_form.satAt_of_sat c1 a1)
    have q2 := e2.2.2 ⟨w, hw⟩ i _ hi0 hi (ArtinGaloisProofs.F8T_form.satAt_of_sat c2 a2)
    rw [hff] at q1
    have q3 := B.iC.symm.injective (q1.symm.trans q2)
    exact mul_left_cancel₀ (pow_ne_zero _ (sqrt_ne w)) q3

end

section
variable [CanP] {B : Base} {D D' : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}

theorem sep_pts (hUp : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hAF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (𝓕' : FamilyThroughAnchor 𝔊' φ0')
    (t : 𝓕'.TT →+* 𝓕.TT) (hle : D.K ≤ D'.K)
    (hU : ∀ (φ₁ φ₂ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), IsInv (D := D) φ₁ → IsInv (D := D) φ₂ →
      IsCuspidalBaseChange₃ φ₁ φ' → IsCuspidalBaseChange₃ φ₂ φ' → ArtinGalois.Aut.SatakeSpan φ₁ = ArtinGalois.Aut.SatakeSpan φ₂)
    (h : 𝓕.A) (hbc : ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 →
      ∃ χ' Fs', 𝓕'.Appr χ' (x.comp t) Fs' ∧ ∀ᶠ n in NatHyperfilter₂, IsCuspidalBaseChange₃ (Fs n) (Fs' n))
    {χ : Arith D} {y y' : 𝓕.TT →+* Ql B.p} (hy : 𝓕.Cl χ y) (hy' : 𝓕.Cl χ y')
    (hh : y (algebraMap _ _ h) ≠ 0) (hh' : y' (algebraMap _ _ h) ≠ 0) (he : y.comp t = y'.comp t) : y = y' := by
  obtain ⟨Fs, hA, -⟩ := appr_of_cl hUp hAF 𝓕 hy
  obtain ⟨Fs2, hA2, hc2⟩ := appr_of_cl hUp hAF 𝓕 hy'
  obtain ⟨χ1, Fs1, hA1, hb1⟩ := hbc χ y Fs hA hh
  obtain ⟨χ3, Fs3, hA3, hb3⟩ := hbc χ y' Fs2 hA2 hh'
  rw [← he] at hA3
  have hcu : ∀ {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}, IsCuspidalBaseChange₃ φ φ' → IsAlmostSphericalCuspForm φ' :=
    fun b => ⟨b.2.1, b.2.2.2.1⟩
  have hE := appr_eqv hUp hAF hS 𝓕' hA3 hA1 (hb3.mono fun _ b => hcu b) (hb1.mono fun _ b => hcu b)
  have hsp : ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.SatakeSpan (Fs n) = ArtinGalois.Aut.SatakeSpan (Fs2 n) := by
    filter_upwards [hb1, hb3, hE, hA.2.2, hA2.2.2, hc2] with n b1 b3 e i1 i2 c2
    exact hU _ _ (Fs1 n) i1 i2 b1
      (ArtinGaloisProofs.InvariantCyclicDescent.baseChange_of_bb c2 (hcu b1) (ArtinGaloisProofs.InvariantCyclicDescent.hasBaseChangeParameters_of_eqv (ArtinGaloisProofs.InvariantCyclicDescent.bb_of_baseChange hle b3) e))
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hHT, hsep⟩ := (hAF B D c H C 𝓕.can h0).2 φ0 𝓕
  refine hsep χ y y' hy hy' fun w hw => ?_
  obtain ⟨a, ha, hl⟩ := hHT χ y Fs w hA hw
  obtain ⟨a2, ha2, hl2⟩ := hHT χ y' Fs2 w hA2 hw
  have heq : ∀ᶠ n in NatHyperfilter₂, a2 n = a n := by
    filter_upwards [ha, ha2, hsp, hc2] with n x1 x2 s c2
    have x1' : SatAt (w n) (Fs2 n) (a n) := by
      obtain ⟨ψ, hψ, h1, h2⟩ := x1
      exact ⟨ψ, s ▸ hψ, h1, h2⟩
    exact ArtinGaloisProofs.F8T_form.satAt_unique hI (show 0 < D.N from B.fp.out.pos) c2 x2 x1'
  refine Polynomial.ext fun i => tendsto_nhds_unique (hl i) ((hl2 i).congr' (heq.mono fun n e => ?_))
  show (hp B (a2 n)).coeff i = (hp B (a n)).coeff i
  rw [e]

end
end ArtinGaloisProofs.HeckeFractionField

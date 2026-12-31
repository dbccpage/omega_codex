import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.Statements
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH
noncomputable section
namespace ModularityOverCMFields.ResidualHypothesesTransfer
variable {l : ℕ} [Fact l.Prime]
theorem residue_cyclotomicCharacter (E : LocalLiftingRing.Cf l) (g : G) : rs E (PolarisedDeformation.integralCyclotomicChar E g) = eb l g := rfl
theorem residualCyclotomic_eq_one_of_mem_gal {g : G} (hg : g ∈ Gal (cyc l)) : eb l g = 1 := by
  have h := (EllipticTateModule.BigImagePersistence.um_ez_eq_modCyclotomicCharacter g).trans (EllipticTateModule.BigImagePersistence.mem_cyc.1 hg)
  have : PadicInt.toZMod ((EllipticTateModule.ez l g : ℤ_[l]ˣ) : ℤ_[l]) = 1 := congrArg Units.val h
  rw [eb, EllipticTateModule.BigImagePersistence.f_eq, this, map_one]
theorem residualCyclotomic_mul_det_eq_one₂ {R : Rep 2 (Ol l)} {g : G} (h : eps l g * (gen R g).val.det = 1) : eb l g * (red R g).val.det = 1 := by
  have e : EllipticTateModule.zO l (EllipticTateModule.ez l g) * (R g).val.det = 1 := by
    apply Subtype.ext
    have : (gen R g).val.det = (((R g).val.det : Ol l) : Ql l) := by
      have := RingHom.map_det (algebraMap (Ol l) (Ql l)) (R g).val
      exact this.symm
    rw [this] at h
    exact h
  have := congrArg (residue (Ol l)) e
  rw [map_mul, map_one, RingHom.map_det] at this
  exact this
theorem hts {F : Fld} {R : Rep 2 (Ol l)} {P : Ideal Zb} (det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1)
    (box : TameTaylorWilesSystems.Box 2 1 F P R) : PadicHodge.D.dR 2 l F P R fun _ => {0, 1} := by
  obtain ⟨hc, M, hd, hb⟩ := box
  refine ⟨hd.1, fun j hj => ⟨(hd.2 j hj).1, ?_⟩⟩
  have c := hc.2 j hj
  have rp := c.1
  set H := localGaloisComap j F P with hH
  set ρ := localPullbackRep j R with hρ
  let dl : PadicHodge.Γ l → (Qp l)ˣ := fun γ => Matrix.GeneralLinearGroup.det (ρ γ)
  have dv : ∀ γ, (dl γ : Qp l) = (ρ γ).val.det := fun γ => rfl
  have dh : ∀ a ∈ H, ∀ b ∈ H, dl (a * b) = dl a * dl b := fun a ha b hb => by
    simp only [dl, rp.2.1 a ha b hb, map_mul]
  have dc : ContinuousOn (fun γ => (dl γ : Qp l)) H := continuous_id.matrix_det.comp_continuousOn rp.2.2
  let T : LRep l 1 := dgL fun _ => dl
  have Te : ∀ g ∈ H, (T g).val 0 0 = (ρ g).val.det := fun g _ => by simp [T, dgL, dv]
  have Tr : IsRepL H T := isLocalRep_diagonal_iff.2 ⟨rp.1, fun _ => ⟨dh, dc⟩⟩
  have hdr : IsHodgeTateLocal H ρ := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hd.2 j hj).1
  have w := (hd.2 j hj).2
  have w2 := LocalCoefficients.Det.ht_det Tr Te hdr w
  obtain ⟨-, -, -, sh⟩ := (local_admissibility_laws l).twist 1 H T (1 : LRep l 1) 1 fun g hg => Matrix.ext fun a b => by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    have e := det (res j g) hg.2
    rw [(trans l).eps j g] at e
    have e' : ((epsL g : (Qp l)ˣ) : Qp l) * (ρ g).val.det = 1 := e
    simp [T, dgL, dv, e']
  have h1 : HasHT H (1 : LRep l 1) 1 {0} := by
    have := ((local_admissibility_laws l).triv 1 H rp.1).2 1
    simpa using this
  have sum1 : (M j).sum = 1 := by
    have a := w2 (M j).sum
    have e := sh 1 ((M j).sum - 1)
    rw [sub_add_cancel] at e
    have b := h1 ((M j).sum - 1)
    rw [e, ← a, Multiset.count_singleton_self, Multiset.count_singleton] at b
    split_ifs at b with q
    omega
  obtain ⟨M', cM, hM⟩ := hdr.2 1
  have eM : M' = M j := Multiset.ext.2 fun i => (hM i).trans (w i).symm
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (eM ▸ cM)
  have ha := hb j hj a (by rw [hab]; simp)
  have hb' := hb j hj b (by rw [hab]; simp)
  rw [hab] at sum1 w
  simp at sum1 ha hb'
  have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact w
  · rw [Multiset.pair_comm] at w; exact w
theorem big_fields {F : Fld} [NumberField F] [IsCMField F] (h : IsAdmissibleCMField F) : UnitaryTraceFormula.IsLargeCMField F 5 := by
  have fd := h.1
  obtain ⟨un, ov, ex, -, sp, pm, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict F fd
  have cc := UnitaryTraceFormula.ConjugateSelfDualSatake.finrank_eq_two_mul_card_complexPlaces (k := F)
  have fk : 2 * Module.finrank ℚ (PolarisedDeformation.kp F) = Module.finrank ℚ F := by
    rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal F, show Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp F) = Module.finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR F) from
      (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.realSubfieldEquivImage F).toLinearEquiv.finrank_eq.symm, ← Module.finrank_mul_finrank ℚ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR F) F,
      show Module.finrank (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kR F) F = 2 from
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield F) F, mul_comm]
  have f4 := h.2.2
  refine ⟨⟨un, fun w hw => ?_⟩, by omega, by omega⟩
  obtain ⟨P, hP⟩ := ex w
  have ns : ¬ PolarisedDeformation.Spl F P := fun e => (sp w P hP).1 e hw
  obtain ⟨q, ϖ, -, hq, -⟩ := UnitaryTraceFormula.loci F un w hw
  obtain ⟨p, pp, hpw⟩ := UnitarySimilitudeShimura.FromSplitPrimes.exists_prime_mem_asIdeal w
  have p5 : 5 ≤ p := by
    by_contra hn
    have hP6 : (p : Zb) ∈ P := (pm p w P hP).2 hpw
    refine ns (h.2.1 P hP.1 ?_)
    have d : p ∣ 6 := by
      have : p = 2 ∨ p = 3 := by
        have := pp.two_le
        have : p ≠ 4 := fun e => by subst e; norm_num at pp
        omega
      rcases this with rfl | rfl <;> norm_num
    obtain ⟨c, hc⟩ := d
    have : (6 : Zb) = (p : Zb) * (c : Zb) := by exact_mod_cast congrArg (Nat.cast : ℕ → Zb) hc
    rw [this]
    exact Ideal.mul_mem_right _ _ hP6
  have hq' : q ^ 2 = Ideal.absNorm w.asIdeal := by
    rw [UnitaryTraceFormula.ConjugateSelfDualSatake.qv_eq_absNorm] at hq; exact_mod_cast hq
  have hd : p ∣ q := pp.dvd_of_dvd_pow (hq' ▸ UnitaryTraceFormula.ConjugateSelfDualSatake.prime_dvd_absNorm_of_mem₂ pp hpw)
  have q0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with e | e
    · have : Ideal.absNorm w.asIdeal = 0 := by rw [← hq', e]; rfl
      exact absurd (Ideal.absNorm_eq_zero_iff.1 this) w.ne_bot
    · exact e
  have : 5 ≤ q := p5.trans (Nat.le_of_dvd q0 hd)
  rw [← hq]
  have h' : ((5 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
  exact pow_le_pow_left₀ (by positivity) h' 2
end ModularityOverCMFields.ResidualHypothesesTransfer
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
noncomputable section
namespace ModularityOverCMFields
open ResidualHypothesesTransfer in
theorem resOf (hI : ImIrr) : ResOf := by
  refine ⟨5, fun l _ F _ _ E U R bs lrg tg ov => ?_⟩
  have h5 : 5 < l := lrg.1
  have cm := bs.1.1
  have hom : IsHom (Gal F) (red R) := ov.1
  have d1 : ∀ g ∈ Gal F ⊓ Gal (cyc l), (red R g).val.det = 1 := fun g hg => by
    have := residualCyclotomic_mul_det_eq_one₂ (tg.det g hg.1)
    rwa [residualCyclotomic_eq_one_of_mem_gal hg.2, one_mul] at this
  have ir : Irr (Gal F) (red R) := fun V hV => hI l F (red R) h5 hom d1 tg.img V fun g hg => hV g hg.1
  have hle : Gal F ≤ Gal (PolarisedDeformation.kp F) := Gal_anti cm.le
  have cF : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F → ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F := fun s hs hn g hg =>
    cm.two _ (mul_mem hs (hle hg)) _ (inv_mem hs) (fun e => hn (by simpa using mul_mem e (inv_mem hg)))
      fun e => hn (by simpa using inv_mem e)
  have cF' : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F → ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun s hs hn g hg => by
    have := cF s⁻¹ (inv_mem hs) (fun e => hn (by simpa using inv_mem e)) g hg
    simpa using this
  refine ⟨⟨big_fields bs, by obtain ⟨_, u⟩ := PolarisedDeformation.fd_cm F bs.1; exact u, cm⟩, ov, ir, fun g hg => ?_,
    fun P hP hl => ⟨R, ⟨(tg.box P hP hl).1.1.2.2.2, fun g _ => rfl⟩, tg.box P hP hl, hts tg.det (tg.box P hP hl)⟩,
    fun s hs hn => ?_, ?_⟩
  · rw [residue_cyclotomicCharacter]
    exact residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)
  · rcases tg.img with ⟨X, h1, h2⟩ | ⟨M, θ, qd, nm, mon, -, g₀, g₀M, og⟩
    · obtain ⟨h, hh, a, b⟩ := big_A (H := Gal F ⊓ Gal (cyc l)) h5 (fun a ha b hb => hom a ha.1 b hb.1) d1 X h1 h2 (s := s)
        (fun g hg => ⟨cF s hs hn g hg.1, cyc_conj s hg.2⟩)
        (fun g hg => ⟨cF' s hs hn g hg.1, by simpa using cyc_conj s⁻¹ hg.2⟩)
      exact ⟨h, Subgroup.commutator_mono inf_le_left inf_le_left hh, a, b⟩
    · exact big_B h5 hom d1 (Gal_anti qd.le) mon (cF s hs hn) (nm s hs)
        (fun g hg => by simpa using nm s⁻¹ (inv_mem hs) g hg) g₀M og
  · obtain ⟨σ, a, b, c⟩ := tg.gen
    refine ⟨σ, a, by rw [residue_cyclotomicCharacter]; exact b, fun x s α β α' β' hs hn e1 e2 => ?_⟩
    rw [residue_cyclotomicCharacter]
    exact c x s α β α' β' ⟨hs, hn⟩ e1 e2
end ModularityOverCMFields
end
end

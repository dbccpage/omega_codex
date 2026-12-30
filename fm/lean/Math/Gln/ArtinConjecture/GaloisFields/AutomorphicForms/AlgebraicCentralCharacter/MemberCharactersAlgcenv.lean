import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AlgebraicCentralCharacter.RegularAlgebraicSumAlgcenv
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.PadicCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SystemAlgebraicCentralCharacter
open ArtinGalois.Fam

theorem sm_eq_sat_of_sph {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K}
    (h : (π.loc v).Sph) : RankinSelbergTheory.GammaVerticalStrips.sm (⟨n, π⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank K) v = AutomorphicTensorProduct.sat (π.loc v) := by
  obtain ⟨α, hα, e⟩ := ((BaseChangeAndInduction.Main.glob K n π v hn).2.2.2.2.2.2.2.2.2.1 h).1
  rw [e]
  exact RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (Classical.epsilon_spec ⟨_, hα⟩) hα

theorem isobaric_satake_card_eq_rank₂ {K : Type} [Field K] [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) {v : RamanujanSelberg.Pl K} {a : Multiset ℂ}
    (h : S.HasIsobaricSatakeParameters v a) : a.card = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  simp only [RamanujanSelberg.RealIsobaricSum.rank, Multiset.card_sum, Multiset.card_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨α, -, e⟩ := (ArtinGaloisProofs.RealExponentMultiplicityOne.rep_ex (S.f i)).choose_spec.2 v _ (hb i)
  rw [← e]
  simp [AutomorphicRepresentationsGL.ms]

theorem two_dvd {b n : ℕ} (p : ℕ) (hp : p = 2 * b + 1) : ∃ m : ℤ, (2 : ℂ) * (m : ℂ) = (n : ℂ) * ((p : ℂ) - n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(k : ℤ) * ((p : ℤ) - (k + k : ℕ)), by push_cast; ring⟩
  · exact ⟨(2 * k + 1) * ((b : ℤ) - k), by subst hp; push_cast; ring⟩

variable {l : ℕ} [Fact l.Prime] {K : DworkFamily.St.Fld} [NumberField K]

theorem abs_val (v : AutomorphicTensorProduct.Pl K) (e : ℤ) :
    (((AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ)).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-e) := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ (e : ℂ) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, Complex.cpow_intCast, zpow_neg]
  simp

theorem abs_unr (v : AutomorphicTensorProduct.Pl K) (e : ℂ) : (AutomorphicRepresentationsGL.Hecke.abs K e).Unr v := fun x hx => by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
  apply Units.ext
  simp [AutomorphicRepresentationsGL.Hecke.abs, AutomorphicRepresentationsGL.Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem cen (ι : DworkFamily.St.Ql l ≃+* ℂ) {n : ℕ} (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (t : ℂ) (m : ℤ)
    (hm : t * n = m) (hra : (π.twAbs t).IsRegularAlgebraic) :
    ∃ ρ : DworkFamily.St.Rep l 1, DworkFamily.St.IsRep K ρ ∧ ∀ᶠ v in cofinite, (π.loc v).Sph →
      ∀ (P : Ideal DworkFamily.St.Zb) f, P.IsMaximal → P.under (𝓞 K) = v.asIdeal → DworkFamily.St.IsFrob K P f →
        ι ((ρ f⁻¹).val 0 0) = (AutomorphicTensorProduct.sat (π.loc v)).prod := by
  obtain ⟨a, hw⟩ := hra
  obtain ⟨ω, hc⟩ := (π.twAbs t).exists_cc
  have al := LocalCoefficients.Det.alg_mul (LocalCoefficients.Det.alg_cc hw hc) (LocalCoefficients.Gal.alg_norm K (-m))
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ al ι
  let u : DworkFamily.St.AbsGaloisRat → (DworkFamily.St.Ql l)ˣ := fun g => Units.map (algebraMap (AutomorphyLiftingStatement.Ol l) (DworkFamily.St.Ql l)).toMonoidHom (ν g)
  let ρ : DworkFamily.St.Rep l 1 := fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (u g)
  have val : ∀ g, (ρ g).val 0 0 = ((ν g : AutomorphyLiftingStatement.Ol l) : DworkFamily.St.Ql l) := fun g => by
    simp [ρ, u, Matrix.GeneralLinearGroup.scalar]
    try rfl
  obtain ⟨hom, one, cont⟩ := hν.rc.1
  have ovl : ∀ᶠ v : AutomorphicTensorProduct.Pl K in cofinite, (l : 𝓞 K) ∉ v.asIdeal :=
    eventually_cofinite.2 ((Ideal.finite_factors (I := Ideal.span {(l : 𝓞 K)})
      (by simpa using (Fact.out : l.Prime).ne_zero)).subset fun w hw => Ideal.dvd_span_singleton.2 (not_not.1 hw))
  refine ⟨ρ, ⟨fun g hg h hh => Units.ext (Matrix.ext fun i j => ?_), ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, val, val, val]
    exact hom g hg h hh
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact cont.congr fun g _ => val g
  · filter_upwards [ovl, LocalCoefficients.BaseChangeRankOne.unr_ae ω] with v hl uω s P f hP hu hf
    have s' := AutomorphicTensorProduct.Sl.sph_abs t s
    have ue : (ω.mul (AutomorphicRepresentationsGL.Hecke.abs K ((-m : ℤ) : ℂ))).Unr v := fun x hx => by
      rw [LocalCoefficients.Lift.mul_loc, uω x hx, one_mul, abs_unr v _ x hx]
    have hlP : (l : DworkFamily.St.Zb) ∉ P := fun h => hl (by rw [← hu]; simpa using h)
    have F := (UnitaryTraceFormula.CMHeckeCharacter.frob_w ι ν hν.rc hP hlP (w := v) hu.symm ue).2 f hf
    have e : ι ((ρ f⁻¹).val 0 0) = (((ω.mul (AutomorphicRepresentationsGL.Hecke.abs K ((-m : ℤ) : ℂ))).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) := by
      rw [val, ← PolarisedDeformation.quotientKrullDim.c1_val ν f⁻¹]
      have h1 := congrArg Polynomial.nextCoeff F
      rw [show ι.toRingHom = (ι : DworkFamily.St.Ql l →+* ℂ) from rfl, Polynomial.nextCoeff_map ι.injective, Polynomial.nextCoeff_X_sub_C] at h1
      have h2 := Matrix.trace_eq_neg_charpoly_nextCoeff (AutomorphyLiftingStatement.gen (PolarisedDeformation.c1 ν) f⁻¹).val
      rw [Matrix.trace_fin_one] at h2
      rw [h2, map_neg]
      exact neg_eq_iff_eq_neg.2 h1
    rw [e, LocalCoefficients.Lift.mul_loc, Units.val_mul, ← PolarisedDeformation.kj.prod_sat BaseChangeAndInduction.Main.glob (π.twAbs t) hn hc s',
      BaseChangeAndInduction.SupportCharacterSeparation.sat_abs BaseChangeAndInduction.Main.glob π hn t s s', abs_val, neg_neg, Multiset.prod_map_mul, Multiset.map_id',
      Multiset.map_const', Multiset.prod_replicate, BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob π hn s, mul_assoc]
    have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
    rw [← Complex.cpow_nat_mul, show (n : ℂ) * (-t) = ((-m : ℤ) : ℂ) by push_cast; rw [← hm]; ring,
      Complex.cpow_intCast, ← zpow_add₀ q0, neg_add_cancel, zpow_zero, mul_one]

end ArtinGaloisProofs.SystemAlgebraicCentralCharacter

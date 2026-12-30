import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.DecayStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SelfDualTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.WeakTensorSatake
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
set_option autoImplicit false
open scoped NumberField Topology Classical
open NumberField Filter AutomorphicRepresentationsGL
noncomputable section
namespace ArtinAllFieldsLemmas.BalancedIsobaricExponent
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {m : ℕ}

theorem residueCard_ne_zero₇ (v : AutomorphicTensorProduct.Pl K) : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'

theorem norm_residueCard_cpow (v : AutomorphicTensorProduct.Pl K) (z : ℂ) : ‖((SymplecticTransfer.qv v : ℝ) : ℂ) ^ z‖ = (SymplecticTransfer.qv v : ℝ) ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v) z

theorem prod_abs (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin m)) (hm : 0 < m) (z : ℂ) {v : AutomorphicTensorProduct.Pl K} (s : (π.loc v).Sph)
    (s' : ((π.twAbs z).loc v).Sph) :
    (AutomorphicTensorProduct.sat ((π.twAbs z).loc v)).prod = (AutomorphicTensorProduct.sat (π.loc v)).prod * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(z * m)) := by
  rw [BaseChangeAndInduction.SupportCharacterSeparation.sat_abs gl π hm z s s', Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const',
    Multiset.prod_replicate, BaseChangeAndInduction.sat_card gl π hm s, ← Complex.cpow_nat_mul]
  congr 2
  ring

theorem norm_prod (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin m)) (hm : 0 < m) (u : π.Unitary) {v : AutomorphicTensorProduct.Pl K}
    (s : (π.loc v).Sph) : ‖(AutomorphicTensorProduct.sat (π.loc v)).prod‖ = 1 := by
  obtain ⟨ω, c⟩ := π.exists_cc
  rw [PolarisedDeformation.kj.prod_sat gl π hm c s, Hecke.loc_apply]
  refine ω.unitary_iff.1 (u.imp fun t h => ⟨h.1, fun φ hφ r g => ?_⟩) _
  obtain ⟨ψ, hψ, y, h0⟩ := π.exists_ne
  rw [ω.isChar.isCentralCharacter_of_isChar φ hφ, mul_right_cancel₀ h0 ((c ψ hψ _ y).symm.trans (h.2 ψ hψ r y))]

theorem loc_abs (z : ℂ) (v : AutomorphicTensorProduct.Pl K) :
    (((Hecke.abs K z).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) := by
  rw [Hecke.loc_apply]
  show ((abI (localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ z = _
  rw [AutomorphicRepresentationsGL.Loc.ideleNorm_localEmbedding, SymplecticTransfer.norm_unif, ← zpow_neg_one, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ v)]; simp

theorem exists_rankOne_form_prod_satake (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin m)) (hm : 0 < m) (N : ℕ)
    (ra : (π.twAbs (((N : ℂ) - m) / 2)).IsRegularAlgebraic) :
    ∃ ω : Hecke K, ω.cusp.IsRegularAlgebraic ∧ ∀ᶠ v in cofinite, (ω.cusp.loc v).Sph ∧
      AutomorphicTensorProduct.sat (ω.cusp.loc v) = {((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((m : ℂ) * ((N : ℂ) - 1) / 2) * (AutomorphicTensorProduct.sat (π.loc v)).prod} := by
  obtain ⟨a, ha⟩ := ra
  obtain ⟨χ, c⟩ := Cusp.exists_cc (π.twAbs (((N : ℂ) - m) / 2))
  set e : ℤ := (m.choose 2 : ℤ) - (m : ℤ) * ((N : ℤ) - 1) with he
  refine ⟨χ.mul (Hecke.abs K (e : ℂ)),
    ⟨_, LocalCoefficients.Lift.wt_of (LocalCoefficients.Det.alg_mul (LocalCoefficients.Det.alg_cc ha c) (LocalCoefficients.Gal.alg_norm K e))⟩, ?_⟩
  filter_upwards [BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl π hm, BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl (π.twAbs (((N : ℂ) - m) / 2)) hm,
    BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl (χ.mul (Hecke.abs K (e : ℂ))).cusp one_pos] with v s s' s1
  refine ⟨s1, ?_⟩
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (BaseChangeAndInduction.sat_card gl _ one_pos s1)
  have p1 := PolarisedDeformation.kj.prod_sat gl _ one_pos (χ.mul (Hecke.abs K (e : ℂ))).isChar.isCentralCharacter_of_isChar s1
  rw [hx, Multiset.prod_singleton] at p1
  rw [hx, Multiset.singleton_inj, p1, Hecke.loc_apply]
  have p2 := (PolarisedDeformation.kj.prod_sat gl _ hm c s').symm.trans (prod_abs gl π hm _ s s')
  rw [Hecke.loc_apply] at p2
  have p3 := loc_abs (e : ℂ) v
  rw [Hecke.loc_apply] at p3
  show ((χ.χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) * (Hecke.abs K (e : ℂ)).χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂˣ) : ℂ) = _
  rw [Units.val_mul, p2, p3, mul_assoc, ← Complex.cpow_add _ _ (residueCard_ne_zero₇ v), mul_comm]
  congr 2
  rw [he]
  push_cast
  rw [Nat.cast_choose_two]
  ring

theorem exp_eq (gl : BaseChangeAndInduction.Glob) {N : ℕ} {B : AutomorphicTensorProduct.Isob K} {S : Finset (AutomorphicTensorProduct.Pl K)} {c : AutomorphicTensorProduct.Pl K → ℕ → ℂ} {w : ℝ}
    (hN : AutomorphicTensorProduct.rank B = N) (hc : ∀ v ∉ S, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI B v))
    (bal : ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N c) (π : AutomorphicTensorProduct.CF K) (hπ : π ∈ B) (ra : (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) :
    (π.f.twAbs (((w - N + 1) / 2 : ℝ) : ℂ)).Unitary := by
  have hm : 0 < π.rk := π.2
  have : Nonempty (Fin π.rk) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, hr⟩ := π.f.exists_unitary
  obtain ⟨ω, hω, ev⟩ := exists_rankOne_form_prod_satake gl π.f hm N ra
  have offS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have b := bal π.rk (AutomorphicTensorProduct.cf ω.cusp one_pos) hm rfl hω (by
    filter_upwards [ev, offS] with v h hv
    refine ⟨h.1, AutomorphicTensorProduct.satI B v, ?_, (hc v hv).2, AutomorphicTensorProduct.sat (π.f.loc v), ?_, BaseChangeAndInduction.sat_card gl _ hm ((hc v hv).1 π hπ), h.2⟩
    · rw [← hN, AutomorphicTensorProduct.satI, Multiset.card_bind, AutomorphicTensorProduct.rank]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => BaseChangeAndInduction.sat_card gl p.f p.2 ((hc v hv).1 p hp))
    · exact Multiset.le_bind _ hπ)
  obtain ⟨v, ⟨⟨⟨-, h⟩, b⟩, s⟩, s'⟩ :=
    (((ev.and b).and (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl π.f hm)).and (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl (π.f.twAbs r) hm)).exists
  have n0 := norm_prod gl _ hm hr s'
  rw [prod_abs gl π.f hm _ s s', norm_mul, norm_residueCard_cpow] at n0
  have n1 := b _ (h ▸ Multiset.mem_singleton_self _)
  rw [norm_mul, norm_residueCard_cpow] at n1
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  set P := ‖(AutomorphicTensorProduct.sat (π.f.loc v)).prod‖
  have hP : P = (SymplecticTransfer.qv v : ℝ) ^ ((π.rk : ℝ) * r) := by
    rw [eq_one_div_of_mul_eq_one_left n0, one_div, ← Real.rpow_neg q0.le]
    simp [mul_comm]
  rw [hP, ← Real.rpow_add q0] at n1
  have e := congrArg Real.log n1
  rw [Real.log_rpow q0, Real.log_rpow q0] at e
  have e' := mul_right_cancel₀ (Real.log_pos q1).ne' e
  simp at e'
  have hm' : (0 : ℝ) < π.rk := Nat.cast_pos.2 hm
  have : r = (w - N + 1) / 2 := by
    refine mul_left_cancel₀ hm'.ne' ?_
    linarith
  rwa [← this]

end ArtinAllFieldsLemmas.BalancedIsobaricExponent

open ArtinAllFieldsLemmas.BalancedIsobaricExponent in
theorem ArtinAllFieldsProofs.P3_11.balancedIsobaricSumExponent_holds : ArtinAllFieldsProofs.P3_11.BalancedIsobaricSumExponent := by
  unfold ArtinAllFieldsProofs.P3_11.BalancedIsobaricSumExponent
  intro K _ N B S c w hN ra hc bal
  exact ⟨(w - N + 1) / 2, fun π hπ => exp_eq TotallyRealModularity.ConjugateSelfDualTwist.gl hN hc bal π hπ (ra π hπ)⟩

end

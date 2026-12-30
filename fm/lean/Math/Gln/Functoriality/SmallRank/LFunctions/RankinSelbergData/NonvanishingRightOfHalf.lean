import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.CommonSubquotient
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.Main
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.ReducedNormTwist
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SatakeInversion
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.LocalJacquetLanglands
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.BoundedExponents
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.RealPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Main
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.NonvanishingRightOfHalf
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem norm_nu' (z : ℂ) (u : x.Kˣ) : ‖(nu x z u : ℂ)‖ = ‖(u : x.K)‖ ^ z.re := by
  have hq : (0 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.residueCard_pos₃ _
  have e : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-E.F.od u) := SymplecticTransfer.norm_of_val x.v (E.F.valued_eq_exp_neg_ord₂ u)
  have qq : (x.q : ℂ) = (SymplecticTransfer.qv x.v : ℂ) := by exact_mod_cast ClassFieldsTheory.H.residueCard_cast_eq x
  rw [E.coe_normQuasicharacter, qq, e, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  have := Complex.norm_cpow_eq_rpow_re_of_pos hq (-(E.F.od u : ℂ) * z)
  rw [this]; congr 1; simp

theorem re_of_eq {c : Cl x} {t : ℝ} (h : Cu c) (e : Ex c t) {χ : Chr x} (k : Continuous χ) (hχ : ∀ u, ‖(χ u : ℂ)‖ = 1)
    {w : ℂ} (E' : tw (nu x w) c = mirrorClass (ch χ)) : w.re = -t := by
  have h0 := h.pos
  have c1 : (nu x w) ^ dm c * cc c = χ⁻¹ := by
    rw [← cc_tw (nu_cont w) h0, E', centralCharacter_classDual (cuspidal_charClass k).pos, centralChar_charClass k]
  have c2 := congrArg (fun f : Chr x => ‖(f (SymplecticTransfer.unif x.v) : ℂ)‖) c1
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, norm_mul, norm_pow, norm_inv, hχ, inv_one] at c2
  rw [e, norm_nu'] at c2
  have n1 : ‖((SymplecticTransfer.unif x.v : x.Kˣ) : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ := SymplecticTransfer.norm_unif _
  rw [n1] at c2
  have hq := SymplecticTransfer.one_lt_residueCard₇ x.v
  have q0 : (0 : ℝ) < (SymplecticTransfer.qv x.v)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0] at c2
  have c3 := congrArg Real.log c2
  rw [Real.log_rpow q0, Real.log_one, Real.log_inv] at c3
  have l0 : Real.log (SymplecticTransfer.qv x.v) ≠ 0 := (Real.log_pos hq).ne'
  have d0 : (dm c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have c4 : (dm c : ℝ) * (w.re + t) = 0 := by
    rcases mul_eq_zero.1 c3 with c3 | c3
    · linarith
    · exact absurd (neg_eq_zero.1 c3) l0
  rcases mul_eq_zero.1 c4 with c4 | c4
  · exact absurd c4 d0
  · linarith

theorem no_zero (G : GoodPsi x ψ) {a : Cl x} {M : Multiset (Cl x × ℕ)} (h : 0 < dm a) (s : IsUnlinkedSegmentProduct a M)
    (hb : ∀ p ∈ M, ∃ t : ℝ, Ex p.1 t ∧ -(1 / 2) < t) {χ : Chr x} (k : Continuous χ) (hχ : ∀ u, ‖(χ u : ℂ)‖ = 1)
    (z : ℂ) (hz : 1 / 2 ≤ z.re) : evq x.v (InverseLocalLPolynomial ψ a (ch χ)) z ≠ 0 := by
  have c := cuspidal_charClass k (x := x)
  have s1 : IsUnlinkedSegmentProduct (ch χ) {(ch χ, 0)} := by
    have := AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton (p := (ch χ, 0)) c
    rwa [AutomorphicTensorProduct.segmentClass_zero c] at this
  intro e
  have r := (evq_eq_zero_iff_rootMultiplicity_ne_zero (ne0 (lp_one G h c.pos (s.gp G) (c.gp G))) z).1 e
  rw [segmentPairLFactors_holds x ψ _ _ _ _ G h c.pos (s.gp G) (c.gp G) s s1] at r
  refine r (Multiset.sum_eq_zero fun y hy => ?_)
  obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨t, et, ht⟩ := hb y' hy'
  have cp := s.cu y' hy'
  suffices FF {y'.1} {ch χ} (z + (y'.2 : ℂ) / 2) = 0 by simpa using this
  refine twistDualCount_eq_zero_iff.2 fun b hb' b' hb'' E' => ?_
  obtain rfl := Multiset.mem_singleton.1 hb'
  obtain rfl := Multiset.mem_singleton.1 hb''
  have := re_of_eq cp et k hχ E'
  simp at this
  have p0 : (0 : ℝ) ≤ y'.2 := Nat.cast_nonneg _
  linarith

theorem exponent_dualClass {c : Cl x} {t : ℝ} (h : 0 < dm c) (e : Ex c t) : Ex (mirrorClass c) (-t) := fun u => by
  have hu : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  rw [centralCharacter_classDual h, rank_classDual, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, e u, mul_neg, Real.rpow_neg hu.le]

section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ}
theorem exists_segments_localComponent_exponent_lt_half (hS : RankinSelbergTheory.Sha) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (hn : 0 < n) (hu : π.Unitary) :
    ∃ M, IsUnlinkedSegmentProduct (localComponentClass π v) M ∧ ∀ p ∈ M, ∃ t : ℝ, Ex p.1 t ∧ |t| < 1 / 2 := by
  have G := CuspFormLocalComponents₂.psi_good (k := k) v
  have g := CuspFormLocalComponents₂.loc_good π v
  have w := CuspFormLocalComponents₂.loc_gen hS π v hn
  obtain ⟨β, π', Δ, q, un, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_holds (ptV k v) n (π.loc v) (ψv v) hn g G w
  refine ⟨_, ⟨n, π.loc v, β, π', Δ, g, rfl, q, un, i, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨t, ht⟩ := Cv.exists_exponent_of_supercuspidal (Δ j).sc
  exact ⟨t, (ex_cl (Δ j).sc.2.1).2 ht,
    UnitaryLift.abs_segment_exponent_lt_half (ptV k v) hn g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc hu (LocalHarmonicAnalysis.locAll.1 k n π v).1) G w q un i j t ht⟩

theorem twistedFactors_ne_zero_right_of_half (hS : RankinSelbergTheory.Sha) : CuspFormLocalComponents₂.TwistedFactorsNonvanishingRightOfHalf := by
  intro k _ n π v hn hu χ P Pd ε c hχ L s hs
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  have G := CuspFormLocalComponents₂.psi_good (k := k) v
  have g := CuspFormLocalComponents₂.loc_good π v
  have w := CuspFormLocalComponents₂.loc_gen hS π v hn
  have g' := BaseChangeAndInduction.good_chr (x := ptV k v) c
  have w' : Generic (LocalCoefficients.chr (ptV k v) χ) (ψv v) := LocalCoefficients.PrincipalSeriesSegments.gen_seg G (LocalCoefficients.PrincipalSeriesSegments.seg_chr c Lc.RIso.refl)
  obtain ⟨e1, e2⟩ := lp_le G hn one_pos g g' w w' L
  obtain ⟨M, sM, hM⟩ := exists_segments_localComponent_exponent_lt_half hS π v hn hu
  have h0 : 0 < dm (localComponentClass π v) := by rw [CuspFormLocalComponents₂.rank_localComponent]; exact hn
  have hχ' : ∀ u, ‖((χ⁻¹ : Chr (ptV k v)) u : ℂ)‖ = 1 := fun u => by
    simp [MonoidHom.inv_apply, hχ]
  have z1 : evq v (InverseLocalLPolynomial (ψv v) (localComponentClass π v) (ch χ)) s ≠ 0 := no_zero G h0 sM
    (fun p m => let ⟨t, a, b⟩ := hM p m; ⟨t, a, (abs_lt.1 b).1⟩) c hχ s hs
  have z2 : evq v (InverseLocalLPolynomial (ψv v) (mirrorClass (localComponentClass π v)) (ch χ⁻¹)) s ≠ 0 := no_zero G (rank_classDual (localComponentClass π v) ▸ h0) (sM.isUnlinkedSegmentProduct_dual_class h0)
    (fun p m => by
      obtain ⟨p', m', rfl⟩ := Multiset.mem_map.1 m
      obtain ⟨t, a, b⟩ := hM p' m'
      exact ⟨-t, exponent_dualClass (sM.cu p' m').pos a, by have := (abs_lt.1 b).2; linarith⟩) c.inv hχ' s hs
  rw [← classDual_character] at z2
  exact ⟨e1 ▸ z1, e2 ▸ z2⟩
end
end BaseChangeAndInduction.NonvanishingRightOfHalf
end
end
section
namespace BaseChangeAndInduction
theorem twistedFactorsNonvanishingRightOfHalf_of_shalika (hS : RankinSelbergTheory.Sha) : CuspFormLocalComponents₂.TwistedFactorsNonvanishingRightOfHalf := NonvanishingRightOfHalf.twistedFactors_ne_zero_right_of_half hS
end BaseChangeAndInduction
end
section
open DefiniteUnitaryGroup

namespace BaseChangeAndInduction.LocalFieldAuxiliary

variable {k : Type} [NontriviallyNormedField k] {L D : Type} [Field L] [Algebra k L] [NormedDivisionRing D]
  [IsUltrametricDist D] [NormedAlgebra k D] {c : ℕ} {ι : L →ₐ[k] D} {y : D} {ρ : ℝ}

def SubfieldCommutatorUnitSet (ι : L →ₐ[k] D) (δ : ℝ) : Set Dˣ := {g | ∃ la : Dˣ, ∃ l : L, (la : D) = ι l ∧ ∃ h ∈ commutator Dˣ,
  ∃ v : Dˣ, ‖(v : D) - 1‖ ≤ δ ∧ g = la * h * v}

omit [IsUltrametricDist D] in
theorem commutator_mul_mem_SS {δ : ℝ} {t g : Dˣ} (ht : t ∈ commutator Dˣ) (hg : g ∈ SubfieldCommutatorUnitSet ι δ) : t * g ∈ SubfieldCommutatorUnitSet ι δ := by
  obtain ⟨la, l, hl, h, hh, v, hv, rfl⟩ := hg
  refine ⟨la, l, hl, la⁻¹ * t * la⁻¹⁻¹ * h, mul_mem ((show (commutator Dˣ).Normal from inferInstance).conj_mem t ht la⁻¹) hh, v, hv, ?_⟩
  group

omit [IsUltrametricDist D] in
theorem subfield_mul_mem_subfieldCommutatorUnitSet {δ : ℝ} {μ g : Dˣ} {l0 : L} (hμ : (μ : D) = ι l0) (hg : g ∈ SubfieldCommutatorUnitSet ι δ) : μ * g ∈ SubfieldCommutatorUnitSet ι δ := by
  obtain ⟨la, l, hl, h, hh, v, hv, rfl⟩ := hg
  exact ⟨μ * la, l0 * l, by rw [Units.val_mul, hμ, hl, map_mul], h, hh, v, hv, by group⟩

omit [IsUltrametricDist D] in
theorem mem_SS_of_norm_sub_one_le {δ : ℝ} {g : Dˣ} (hg : ‖(g : D) - 1‖ ≤ δ) : g ∈ SubfieldCommutatorUnitSet ι δ :=
  ⟨1, 1, by simp, 1, one_mem _, g, hg, by group⟩

variable (h0 : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy : ‖y‖ = ρ)
  (hdisc : ∀ l : L, l ≠ 0 → ∃ m : ℤ, ‖ι l‖ = ρ ^ (c * m))
  (hsurj : ∀ x : D, ∃ f : Fin c → L, x = ∑ i, ι (f i) * y ^ (i : ℕ))
  (hconj : ∀ i : ℕ, 0 < i → i < c → ∃ (s : Dˣ) (e : L), ‖ι (e - 1)‖ = 1 ∧
    ∀ l, (s : D) * (ι l * y ^ i) * ((s⁻¹ : Dˣ) : D) = ι (e * l) * y ^ i)
include h0 hρ0 hρ1 hy hdisc hsurj

theorem step (j : ℕ) (hj : 1 ≤ j) (g : Dˣ) (hg : ‖(g : D) - 1‖ ≤ ρ ^ j) (monoidHom_eq_of_eq_conj : ∀ i : ℕ, 0 < i → i < c →
    ∃ (s : Dˣ) (e : L), ‖ι (e - 1)‖ = 1 ∧ ∀ l, (s : D) * (ι l * y ^ i) * ((s⁻¹ : Dˣ) : D) = ι (e * l) * y ^ i) :
    ∃ t : Dˣ, (t ∈ commutator Dˣ ∨ ∃ l0 : L, (t : D) = ι l0) ∧ ‖((t⁻¹ * g : Dˣ) : D) - 1‖ ≤ ρ ^ (j + 1) := by
  obtain ⟨f, hf⟩ := hsurj ((g : D) - 1)
  rw [hf] at hg
  obtain ⟨h1, h2⟩ := split h0 hρ0 hρ1 hy hdisc f j hg
  rw [← hf] at h2 hg
  set l := f ⟨j % c, Nat.mod_lt _ h0⟩
  set x := (g : D) - 1 with hx
  have hρj : ρ ^ j < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hρj2 : ρ ^ j * ρ ^ j ≤ ρ ^ (j + 1) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  rcases Nat.eq_zero_or_pos (j % c) with hi | hi
  · rw [hi, pow_zero, mul_one] at h1 h2
    have hn1 : ‖ι (1 + l)‖ = 1 := BaseChangeAndInduction.T.norm_one_of (by rw [map_add, map_one, add_sub_cancel_left]; exact h1.trans_lt hρj)
    let t : Dˣ := Units.mk0 (ι (1 + l)) (by rw [← norm_ne_zero_iff, hn1]; exact one_ne_zero)
    refine ⟨t, Or.inr ⟨1 + l, rfl⟩, ?_⟩
    have e0 : (g : D) - t = x - ι l := by
      simp only [t, Units.val_mk0, map_add, map_one, hx]; abel
    have e1 : ((t⁻¹ * g : Dˣ) : D) - 1 = ((t⁻¹ : Dˣ) : D) * ((g : D) - t) := by
      rw [Units.val_mul, mul_sub, Units.inv_mul]
    rw [e1, e0, norm_mul, BaseChangeAndInduction.T.norm_units_inv, show ‖((t : Dˣ) : D)‖ = 1 from hn1, inv_one, one_mul]
    exact h2
  · obtain ⟨s, e, he, hs⟩ := monoidHom_eq_of_eq_conj (j % c) hi (Nat.mod_lt _ h0)
    have he0 : e - 1 ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at he; exact zero_ne_one he
    set b := l / (e - 1)
    have hbl : (e - 1) * b = l := by simp only [b]; field_simp
    set z := ι b * y ^ (j % c)
    have hzn : ‖z‖ = ‖ι l * y ^ (j % c)‖ := by
      rw [← hbl, map_mul, mul_assoc, norm_mul (ι (e - 1)), he, one_mul]
    have hz1 : ‖(1 + z) - 1‖ < 1 := by rw [add_sub_cancel_left, hzn]; exact h1.trans_lt hρj
    have hw1 := BaseChangeAndInduction.T.norm_one_of hz1
    let w : Dˣ := Units.mk0 (1 + z) (by rw [← norm_ne_zero_iff, hw1]; exact one_ne_zero)
    let t : Dˣ := s * w * s⁻¹ * w⁻¹
    have htH : t ∈ commutator Dˣ := BaseChangeAndInduction.T.mem_comm s w
    refine ⟨t, Or.inl htH, ?_⟩
    have hsw : ((s * w * s⁻¹ : Dˣ) : D) = 1 + ι (e * b) * y ^ (j % c) := by
      rw [Units.val_mul, Units.val_mul, show ((w : Dˣ) : D) = 1 + z from rfl, mul_add, add_mul, mul_one,
        Units.mul_inv, hs]
    have htw : ((t : Dˣ) : D) * (w : D) = 1 + ι (e * b) * y ^ (j % c) := by
      rw [← hsw]; simp [t, mul_assoc]
    have key : ((g : D) - t) * (w : D) = (x - ι l * y ^ (j % c)) + x * z := by
      rw [sub_mul, htw, show (g : D) = 1 + x by rw [hx]; abel, show ((w : Dˣ) : D) = 1 + z from rfl]
      have : ι (e * b) * y ^ (j % c) = z + ι l * y ^ (j % c) := by
        rw [← hbl, show e * b = (e - 1) * b + b by ring, map_add, add_mul, add_comm]
      rw [this]; noncomm_ring
    have hgt : ‖(g : D) - t‖ ≤ ρ ^ (j + 1) := by
      have := congrArg norm key
      rw [norm_mul, show ‖((w : Dˣ) : D)‖ = 1 from hw1, mul_one] at this
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 ?_)
      rw [norm_mul]
      refine le_trans ?_ hρj2
      exact mul_le_mul hg (hzn ▸ h1) (norm_nonneg _) (pow_pos hρ0 _).le
    have e1 : ((t⁻¹ * g : Dˣ) : D) - 1 = ((t⁻¹ : Dˣ) : D) * ((g : D) - t) := by
      rw [Units.val_mul, mul_sub, Units.inv_mul]
    rw [e1, norm_mul, BaseChangeAndInduction.T.norm_comm (inv_mem htH), one_mul]
    exact hgt

theorem le_rho (x : D) (hx : ‖x‖ < 1) : ‖x‖ ≤ ρ := by
  obtain ⟨f, hf⟩ := hsurj x
  have hx1 : ‖∑ i, ι (f i) * y ^ (i : ℕ)‖ ≤ ρ ^ 0 := by rw [← hf, pow_zero]; exact hx.le
  obtain ⟨h1, h2⟩ := split h0 hρ0 hρ1 hy hdisc f 0 hx1
  rw [← hf] at h2
  have hy0 : y ^ (0 % c) = 1 := by rw [Nat.zero_mod, pow_zero]
  rw [hy0, mul_one] at h1 h2
  rw [zero_add, pow_one] at h2
  set l := f ⟨0 % c, Nat.mod_lt _ h0⟩
  have e : x = ι l + (x - ι l) := by abel
  have hl : ‖ι l‖ ≤ ρ := by
    by_cases hl0 : l = 0
    · rw [hl0, map_zero, norm_zero]; exact hρ0.le
    obtain ⟨m, hm⟩ := hdisc _ hl0
    have hlt : ‖ι l‖ < 1 := by
      by_contra hge
      replace hge := not_lt.1 hge
      have h3 : ‖x - ι l‖ < ‖ι l‖ := h2.trans_lt (hρ1.trans_le hge)
      have : ‖x‖ = ‖ι l‖ := by
        rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h3.ne', max_eq_left h3.le]
      linarith
    rw [hm] at hlt ⊢
    rw [← zpow_zero ρ, zpow_lt_zpow_iff_right_of_lt_one₀ hρ0 hρ1] at hlt
    exact ((zpow_le_zpow_iff_right_of_lt_one₀ hρ0 hρ1).2 (by omega : (1 : ℤ) ≤ c * m)).trans_eq (zpow_one ρ)
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl h2)

include hconj in
theorem reduce (δ : ℝ) (hδ : 0 < δ) (g : Dˣ) (hg : ‖(g : D) - 1‖ < 1) : g ∈ SubfieldCommutatorUnitSet ι δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hρ1
  have claim : ∀ m j, N ≤ j + m → 1 ≤ j → ∀ g : Dˣ, ‖(g : D) - 1‖ ≤ ρ ^ j → g ∈ SubfieldCommutatorUnitSet ι δ := by
    intro m
    induction m with
    | zero =>
      intro j hj _ g hg
      exact mem_SS_of_norm_sub_one_le (hg.trans ((pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)).trans hN.le))
    | succ m ih =>
      intro j hj hj1 g hg
      obtain ⟨t, ht, ht'⟩ := step h0 hρ0 hρ1 hy hdisc hsurj j hj1 g hg hconj
      have := ih (j + 1) (by omega) (by omega) _ ht'
      rw [show g = t * (t⁻¹ * g) by group]
      rcases ht with ht | ⟨l0, hl0⟩
      · exact commutator_mul_mem_SS ht this
      · exact subfield_mul_mem_subfieldCommutatorUnitSet hl0 this
  exact claim N 1 (by omega) le_rfl g (by rw [pow_one]; exact le_rho h0 hρ0 hρ1 hy hdisc hsurj _ hg)

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open DefiniteUnitaryGroup

namespace BaseChangeAndInduction.LocalFieldAuxiliary

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  {F : Type} [Field F] [Fintype F] (r : Res k F)
  {L D : Type} [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L] [NormedDivisionRing D]
  [IsUltrametricDist D] [NormedAlgebra k D] {c : ℕ} {ι : L →ₐ[k] D} {y : D} {ρ : ℝ} {σ : L ≃ₐ[k] L}
  (h0 : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy : ‖y‖ = ρ)
  (hdisc : ∀ l : L, l ≠ 0 → ∃ m : ℤ, ‖ι l‖ = ρ ^ (c * m))
  (hsurj : ∀ x : D, ∃ f : Fin c → L, x = ∑ i, ι (f i) * y ^ (i : ℕ))
  (hconj : ∀ i : ℕ, 0 < i → i < c → ∃ (s : Dˣ) (e : L), ‖ι (e - 1)‖ = 1 ∧
    ∀ l, (s : D) * (ι l * y ^ i) * ((s⁻¹ : Dˣ) : D) = ι (e * l) * y ^ i)
  (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (hyl : ∀ l, y * ι l = ι (σ l) * y)
  (N : D →* k) (hN1 : ∀ x, ‖x‖ ^ c = ‖N x‖) (hN2 : ∀ x : D, ‖x - 1‖ < 1 → ‖N x - 1‖ ≤ ‖x - 1‖)
  (hNs : ∀ a, N (algebraMap k D a) = a ^ c) (hNι : ∀ l, N (ι l) = Algebra.norm k l)
  (hq : c ∣ Fintype.card F - 1)
include h0 hρ0 hρ1 hy hdisc hsurj

theorem lead_D (f : Fin c → L) (hf : f ≠ 0) : ∃ i0 : Fin c, f i0 ≠ 0 ∧
    ∀ i, i ≠ i0 → ‖ι (f i)‖ * ρ ^ (i : ℕ) < ‖ι (f i0)‖ * ρ ^ (i0 : ℕ) := by
  classical
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin c => ‖ι (f i)‖ * ρ ^ (i : ℕ))
    ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  obtain ⟨i1, hi1⟩ := Function.ne_iff.1 hf
  have hιinj : Function.Injective ι := (ι : L →+* D).injective
  have hne0 : ∀ l : L, l ≠ 0 → 0 < ‖ι l‖ := fun l hl =>
    norm_pos_iff.2 (fun e => hl (hιinj (by rw [e, map_zero])))
  have hM : 0 < ‖ι (f i0)‖ * ρ ^ (i0 : ℕ) :=
    (mul_pos (hne0 _ hi1) (pow_pos hρ0 _)).trans_le (hmax i1 (Finset.mem_univ _))
  have hfi0 : f i0 ≠ 0 := fun e => by rw [e, map_zero, norm_zero, zero_mul] at hM; exact lt_irrefl _ hM
  refine ⟨i0, hfi0, fun i hne => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, map_zero, norm_zero, zero_mul]; exact hM
  refine (hmax i (Finset.mem_univ _)).lt_of_ne fun e => hne (Fin.ext ?_)
  obtain ⟨m, hm⟩ := hdisc _ hfi
  obtain ⟨m0, hm0⟩ := hdisc _ hfi0
  rw [hm, hm0] at e
  exact lead_unique hρ0 hρ1 i.2 i0.2 e

theorem near_one (g : Dˣ) : ∃ (g0 : Dˣ) (l : L) (i : Fin c), (g0 : D) = ι l * y ^ (i : ℕ) ∧
    ‖((g0⁻¹ * g : Dˣ) : D) - 1‖ < 1 := by
  classical
  obtain ⟨f, hf⟩ := hsurj g
  have hf0 : f ≠ 0 := fun e => g.ne_zero (by rw [hf, e]; simp)
  obtain ⟨i0, hfi0, hlt⟩ := lead_D h0 hρ0 hρ1 hy hdisc hsurj f hf0
  have ht : ∀ i : Fin c, ‖ι (f i) * y ^ (i : ℕ)‖ = ‖ι (f i)‖ * ρ ^ (i : ℕ) := fun i => by
    rw [norm_mul, norm_pow, hy]
  have hpos : 0 < ‖ι (f i0) * y ^ (i0 : ℕ)‖ := by
    rw [ht]; exact mul_pos (norm_pos_iff.2 fun e => hfi0 ((ι : L →+* D).injective (by simpa using e)))
      (pow_pos hρ0 _)
  let g0 : Dˣ := Units.mk0 _ (norm_pos_iff.1 hpos)
  refine ⟨g0, f i0, i0, rfl, ?_⟩
  have e1 : ((g0⁻¹ * g : Dˣ) : D) - 1 = ((g0⁻¹ : Dˣ) : D) * ((g : D) - g0) := by
    rw [Units.val_mul, mul_sub, Units.inv_mul]
  have e2 : (g : D) - g0 = ∑ i ∈ Finset.univ.erase i0, ι (f i) * y ^ (i : ℕ) := by
    rw [hf, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; simp [g0]
  rw [e1, norm_mul, BaseChangeAndInduction.T.norm_units_inv, e2]
  have := norm_sum_lt_of_forall_lt₂ (Finset.univ.erase i0) (fun i => ι (f i) * y ^ (i : ℕ)) _ hpos
    (fun i hi => (ht i).trans_lt ((hlt i (Finset.ne_of_mem_erase hi)).trans_eq (ht i0).symm))
  rw [show ((g0 : Dˣ) : D) = ι (f i0) * y ^ (i0 : ℕ) from rfl]
  rwa [inv_mul_lt_iff₀ hpos, mul_one]

include r hconj hσ hyl hN1 hN2 hNs hNι hq in
theorem exists_char_comp_reducedNorm (hn : Module.finrank k L = c) (χ : Dˣ →* ℂˣ) (δ : ℝ) (hδ : 0 < δ)
    (hχ : ∀ g : Dˣ, ‖(g : D) - 1‖ < δ → χ g = 1) :
    ∃ ψ : kˣ →* ℂˣ, Continuous ψ ∧ ∀ g : Dˣ, ψ (Units.map N g) = χ g := by
  classical
  set δ' := min (δ / 2) (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'δ : δ' < δ := (min_le_left _ _).trans_lt (by linarith)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hcF : (c : F) ≠ 0 := BaseChangeAndInduction.T.cast_ne hq
  have root : ∀ t : k, ‖t - 1‖ ≤ δ' → ∃ z : k, z ^ c = t ∧ ‖z - 1‖ ≤ δ' := fun t ht => by
    obtain ⟨z, hz, hz1⟩ := exists_pow_eq_principalUnit r hq t (ht.trans_lt hδ'1)
    refine ⟨z, hz, ?_⟩
    rw [← BaseChangeAndInduction.T.norm_pow_sub r hcF z hz1, hz]; exact ht
  have hχK : ∀ (z : k) (hz : algebraMap k D z ≠ 0), ‖z - 1‖ ≤ δ' → χ (Units.mk0 _ hz) = 1 :=
    fun z hz h => hχ _ (by
      rw [Units.val_mk0, ← map_one (algebraMap k D), ← map_sub, norm_algebraMap']
      exact h.trans_lt hδ'δ)
  have hy0 : y ≠ 0 := by rw [← norm_ne_zero_iff, hy]; exact hρ0.ne'
  have hker : ∀ g : Dˣ, N g = 1 → χ g = 1 := by
    intro g hg
    obtain ⟨g0, l0, i0, hg0, hs⟩ := near_one h0 hρ0 hρ1 hy hdisc hsurj g
    obtain ⟨la, l, hla, h, hh, v, hv, hsv⟩ := reduce h0 hρ0 hρ1 hy hdisc hsurj hconj δ' hδ'0 _ hs
    have hg' : g = g0 * la * h * v := by
      rw [mul_assoc g0, mul_assoc g0, ← hsv]; group
    have hv1 : ‖(v : D) - 1‖ < 1 := hv.trans_lt hδ'1
    have hχv : χ v = 1 := hχ v (hv.trans_lt hδ'δ)
    have hχh : χ h = 1 := BaseChangeAndInduction.T.comm_hom χ hh
    have hNh : N h = 1 := by
      have := BaseChangeAndInduction.T.comm_hom (Units.map N) hh
      simpa using congrArg Units.val this
    have hn1 : ‖(g : D)‖ = 1 := by
      have := hN1 g; rw [hg, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0.ne').1 this
    have hvn : ‖(v : D)‖ = 1 := BaseChangeAndInduction.T.norm_one_of hv1
    have hhn : ‖(h : D)‖ = 1 := BaseChangeAndInduction.T.norm_comm hh
    have hl0 : l0 ≠ 0 := fun e => g0.ne_zero (by rw [hg0, e, map_zero, zero_mul])
    have hl : l ≠ 0 := fun e => la.ne_zero (by rw [hla, e, map_zero])
    obtain ⟨m0, hm0⟩ := hdisc l0 hl0
    obtain ⟨m1, hm1⟩ := hdisc l hl
    have hi0 : (i0 : ℕ) = 0 := by
      have e := congrArg norm (congrArg Units.val hg')
      simp only [Units.val_mul, norm_mul, hg0, hla, hvn, hhn, hn1, norm_pow, hy, hm0, hm1, mul_one] at e
      rw [← zpow_natCast, ← zpow_add₀ hρ0.ne', ← zpow_add₀ hρ0.ne', ← zpow_zero ρ] at e
      have e2 := zpow_right_injective₀ hρ0 hρ1.ne e
      have := Int.eq_zero_of_abs_lt_dvd (m := c) (x := i0) ⟨-(m0 + m1), by linarith⟩
        (by rw [abs_lt]; constructor <;> omega)
      omega
    rw [hi0, pow_zero, mul_one] at hg0
    let U1 : Dˣ := g0 * la
    have hU1 : (U1 : D) = ι (l0 * l) := by simp [U1, hg0, hla]
    have hgU : g = U1 * h * v := hg'
    have hNg : Algebra.norm k (l0 * l) * N v = 1 := by
      rw [← hNι, ← hU1, ← hg, hgU]; simp [hNh]
    obtain ⟨z, hz, hz1⟩ := root (N v) ((hN2 _ hv1).trans hv)
    have hz0 : z ≠ 0 := fun e => by
      rw [e, zero_pow h0.ne'] at hz; rw [← hz, mul_zero] at hNg; exact zero_ne_one hNg
    set l2 := l0 * l * algebraMap k L z
    have hnorm : Algebra.norm k l2 = 1 := by
      rw [map_mul, Algebra.norm_algebraMap, hn, hz, hNg]
    have : IsCyclic (L ≃ₐ[k] L) := ⟨σ, hσ⟩
    obtain ⟨s, hs2⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
    let S : Dˣ := Units.map (ι : L →* D) s
    let Y : Dˣ := Units.mk0 y hy0
    have hsy : ((S * Y * S⁻¹ * Y⁻¹ : Dˣ) : D) = ι l2 := by
      have e1 : y * ι ((s⁻¹ : Lˣ) : L) * y⁻¹ = ι (σ ((s⁻¹ : Lˣ) : L)) := by
        rw [hyl, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
      have e2 : ((S * Y * S⁻¹ * Y⁻¹ : Dˣ) : D) = ι (s : L) * (y * ι ((s⁻¹ : Lˣ) : L) * y⁻¹) := by
        simp [S, Y, mul_assoc]
      rw [e2, e1, ← map_mul, ← hs2, div_eq_mul_inv, Units.val_inv_eq_inv_val, map_inv₀]
    have hz' : algebraMap k D z ≠ 0 := (map_ne_zero _).2 hz0
    have hU2 : U1 = (S * Y * S⁻¹ * Y⁻¹) * (Units.mk0 _ hz')⁻¹ := by
      apply Units.ext
      show ((U1 : Dˣ) : D) = _
      rw [hU1, Units.val_mul (S * Y * S⁻¹ * Y⁻¹), hsy, Units.val_inv_eq_inv_val, Units.val_mk0, ← ι.commutes z]
      simp only [l2, map_mul]
      rw [mul_inv_cancel_right₀ (by rw [ι.commutes]; exact hz')]
    have hχU1 : χ U1 = 1 := by
      rw [hU2, map_mul, map_inv, BaseChangeAndInduction.T.comm_hom χ (BaseChangeAndInduction.T.mem_comm S Y), hχK z hz' hz1, inv_one, mul_one]
    rw [hgU, map_mul, map_mul, hχU1, hχh, hχv, one_mul, one_mul]
  obtain ⟨ψ, hψ0⟩ := AutomorphicRepresentationsGL.ext_hom (Abelianization.lift (Units.map N)) (Abelianization.lift χ) (fun b hb => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
    change Abelianization.lift (Units.map N) (Abelianization.of x) = 1 at hb
    change Abelianization.lift χ (Abelianization.of x) = 1
    rw [Abelianization.lift_apply_of] at hb ⊢
    exact hker x (by simpa using congrArg Units.val hb))
  have hψ : ∀ g : Dˣ, ψ (Units.map N g) = χ g := fun g => by
    have := hψ0 (Abelianization.of g)
    rwa [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at this
  refine ⟨ψ, continuous_of_continuousAt_one ψ ?_, hψ⟩
  have hev : ∀ᶠ z in nhds (1 : kˣ), ψ z = 1 := by
    have hmem : ∀ᶠ z : kˣ in nhds 1, (z : k) ∈ Metric.ball ((1 : kˣ) : k) δ' :=
      Units.continuous_val.continuousAt.eventually_mem (Metric.ball_mem_nhds _ hδ'0)
    refine hmem.mono fun z hz => ?_
    have hz' : ‖(z : k) - 1‖ ≤ δ' := by
      have : dist (z : k) 1 < δ' := by simpa using hz
      rw [dist_eq_norm] at this; exact this.le
    obtain ⟨w, hw, hw1⟩ := root z hz'
    have hw0 : algebraMap k D w ≠ 0 := (map_ne_zero _).2 fun e => z.ne_zero (by rw [← hw, e, zero_pow h0.ne'])
    have : Units.map N (Units.mk0 _ hw0) = z := Units.ext (by simp [hNs, hw])
    rw [← this, hψ, hχK w hw0 hw1]
  exact Filter.EventuallyEq.continuousAt (f := ψ) (y := 1) hev

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open DefiniteUnitaryGroup Polynomial

namespace BaseChangeAndInduction.LocalFieldAuxiliary

section
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] {F : Type} [Field F] (r : Res k F)

include r in
theorem root_far {c : ℕ} (hcF : (c : F) ≠ 0) (w : k) (hw : w ^ c = 1) (hw1 : w ≠ 1) : ‖w - 1‖ = 1 := by
  have hwn : ‖w‖ = 1 := by
    have := congrArg norm hw
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by rintro rfl; exact hcF (by simp))).1 this
  have hle : ‖w - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hwn])
  refine hle.antisymm (not_lt.1 fun hlt => hcF ?_)
  let w' : closedUnitBallSubring₉ k := ⟨w, hwn.le⟩
  have hr : r.red w' = 1 := by rw [← map_one r.red, r.eq]; exact hlt
  have hs : ∑ i ∈ Finset.range c, w ^ i = 0 := by
    have := geom_sum_mul w c
    rw [hw, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw1)
  have hs' : ∑ i ∈ Finset.range c, w' ^ i = 0 := Subtype.ext (by simpa [w'] using hs)
  have := congrArg r.red hs'
  simpa [map_sum, hr] using this
end

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] {L : Type} [Field L] [Algebra k L]
  (nL : L → ℝ) (nn : ∀ l, 0 ≤ nL l) (nmul : ∀ x y, nL (x * y) = nL x * nL y)
  (nadd : ∀ x y, nL (x + y) ≤ max (nL x) (nL y)) (nK : ∀ t, nL (algebraMap k L t) = ‖t‖)
  {c : ℕ} (h0 : 0 < c) (hc1 : ‖(c : k)‖ = 1) {ζ : k} (hζ : IsPrimitiveRoot ζ c) {α : L} (hα : nL α = 1)
  {σ : L ≃ₐ[k] L} (hσα : σ α = algebraMap k L ζ * α) (nσ : ∀ x, nL (σ x) = nL x)
include nn nmul nadd nK h0 hc1 hζ hα hσα nσ

theorem coord_le (f : ℕ → k) (i : ℕ) (hi : i < c) :
    ‖f i‖ ≤ nL (∑ m ∈ Finset.range c, algebraMap k L (f m) * α ^ m) := by
  set l := ∑ m ∈ Finset.range c, algebraMap k L (f m) * α ^ m
  have hζn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0.ne').1 this
  have hz : nL 0 = 0 := by simpa using nK 0
  have n1 : nL 1 = 1 := by simpa using nK 1
  have hpow : ∀ j : ℕ, (σ ^ j) α = algebraMap k L ζ ^ j * α := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, AlgEquiv.commutes, hσα, pow_succ]; ring
  have nσj : ∀ (j : ℕ) x, nL ((σ ^ j) x) = nL x := fun j => by
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ', AlgEquiv.mul_apply, nσ, ih]
  have hαp : ∀ j : ℕ, nL (α ^ j) = 1 := fun j => by
    induction j with
    | zero => rw [pow_zero, n1]
    | succ j ih => rw [pow_succ, nmul, ih, hα, one_mul]
  let w : ℕ → k := fun m => ζ ^ (c - i + m)
  have key : ∀ m ∈ Finset.range c, ∑ j ∈ Finset.range c, w m ^ j = if m = i then (c : k) else 0 := by
    intro m hm
    have hm' := Finset.mem_range.1 hm
    split_ifs with hmi
    · subst hmi
      simp [w, Nat.sub_add_cancel hi.le, hζ.pow_eq_one]
    · have hw : w m ^ c = 1 := by
        simp only [w]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hw1 : w m ≠ 1 := fun e => by
        obtain ⟨t, ht⟩ := (hζ.pow_eq_one_iff_dvd _).1 e
        rcases t with _ | _ | t
        · omega
        · omega
        · have h1 : c - i + m < 2 * c := by omega
          have h2 : 2 * c ≤ c * (t + 1 + 1) := by nlinarith
          omega
      have := geom_sum_mul (w m) c
      rw [hw, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw1)
  have havg : ∑ j ∈ Finset.range c, algebraMap k L (ζ ^ ((c - i) * j)) * (σ ^ j) l =
      algebraMap k L (f i * c) * α ^ i := by
    have e1 : ∀ j, algebraMap k L (ζ ^ ((c - i) * j)) * (σ ^ j) l =
        ∑ m ∈ Finset.range c, algebraMap k L (f m * w m ^ j) * α ^ m := fun j => by
      simp only [l, map_sum, Finset.mul_sum, map_mul, map_pow, AlgEquiv.commutes, hpow, mul_pow, w]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← pow_mul, ← pow_mul, show (c - i + m) * j = (c - i) * j + j * m by ring, pow_add]; ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ m ∈ Finset.range c, ∑ j ∈ Finset.range c, algebraMap k L (f m * w m ^ j) * α ^ m =
        algebraMap k L (f m * if m = i then (c : k) else 0) * α ^ m := fun m hm => by
      rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, key m hm]
    rw [Finset.sum_congr rfl e2]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_range.2 hi) h), if_pos rfl]
  have hb : nL (algebraMap k L (f i * c) * α ^ i) = ‖f i‖ := by
    rw [nmul, hαp, mul_one, nK, norm_mul, hc1, mul_one]
  rw [← hb, ← havg]
  have hle : ∀ (s : Finset ℕ) (t : ℕ → L), (∀ j ∈ s, nL (t j) ≤ nL l) → nL (∑ j ∈ s, t j) ≤ nL l := by
    intro s t ht
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, hz]; exact nn l
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (nadd _ _).trans (max_le (ht j (Finset.mem_insert_self _ _))
        (ih fun j' hj' => ht j' (Finset.mem_insert_of_mem hj')))
  refine hle _ _ fun j _ => ?_
  rw [nmul, nK, nσj, norm_pow, hζn, one_pow, one_mul]

theorem disc_L (n0 : ∀ l, nL l = 0 → l = 0) (hcoord : ∀ l : L, ∃ f : ℕ → k,
    l = ∑ m ∈ Finset.range c, algebraMap k L (f m) * α ^ m) {π : k}
    (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖π‖ ^ m) (l : L) (hl : l ≠ 0) : ∃ m : ℤ, nL l = ‖π‖ ^ m := by
  obtain ⟨f, rfl⟩ := hcoord l
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range c) (fun m => ‖f m‖)
    ⟨0, Finset.mem_range.2 h0⟩
  have n1 : nL 1 = 1 := by simpa using nK 1
  have hαp : ∀ j : ℕ, nL (α ^ j) = 1 := fun j => by
    induction j with
    | zero => rw [pow_zero, n1]
    | succ j ih => rw [pow_succ, nmul, ih, hα, one_mul]
  have hz : nL 0 = 0 := by simpa using nK 0
  have hup : nL (∑ m ∈ Finset.range c, algebraMap k L (f m) * α ^ m) ≤ ‖f i0‖ := by
    have hle : ∀ (s : Finset ℕ), s ⊆ Finset.range c →
        nL (∑ m ∈ s, algebraMap k L (f m) * α ^ m) ≤ ‖f i0‖ := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, hz]; exact norm_nonneg _
      | insert j s hj ih =>
        intro hs
        rw [Finset.sum_insert hj]
        refine (nadd _ _).trans (max_le ?_ (ih ((Finset.subset_insert _ _).trans hs)))
        rw [nmul, hαp, mul_one, nK]
        exact hmax j (hs (Finset.mem_insert_self _ _))
    exact hle _ le_rfl
  have heq := hup.antisymm (coord_le nL nn nmul nadd nK h0 hc1 hζ hα hσα nσ f i0 (Finset.mem_range.1 hi0))
  have hf0 : f i0 ≠ 0 := fun e => hl (n0 _ (by rw [heq, e, norm_zero]))
  obtain ⟨m, hm⟩ := hπ _ hf0
  exact ⟨m, heq.trans hm⟩

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open scoped NumberField Valued
open Polynomial DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction

namespace BaseChangeAndInduction.LocalFieldAuxiliary

theorem reducedNorm_character_of_open_ker {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
    {F : Type} [Field F] [Fintype F] (r : Res k F) (π : k) (h0π : π ≠ 0) (h1 : ‖π‖ < 1)
    (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖π‖ ^ m) {c : ℕ} (h0 : 0 < c) (hq : c ∣ Fintype.card F - 1)
    {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L] {α : L} {σ : L ≃ₐ[k] L}
    {ζ u : k} (hζ : IsPrimitiveRoot ζ c) (hu1 : ‖u‖ = 1) (hαc : α ^ c = algebraMap k L u)
    (hσα : σ α = algebraMap k L ζ * α) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (hn : Module.finrank k L = c)
    (hcoord : ∀ l : L, ∃ f : ℕ → k, l = ∑ m ∈ Finset.range c, algebraMap k L (f m) * α ^ m)
    {B : Type} [DivisionRing B] [Algebra k B] [FiniteDimensional k B] [Algebra.IsCentral k B]
    (hd : Module.finrank k B = c ^ 2) {ι : L →ₐ[k] B} {y : B} (hP : Pres c σ π ι y) (χ : Bˣ →* ℂˣ)
    (ho : @IsOpen Bˣ (@Units.instTopologicalSpaceUnits B (moduleTopology k B) _) {g | χ g = 1}) :
    ∃ ψ : kˣ →* ℂˣ, Continuous ψ ∧ ∀ (g : Bˣ) (z : kˣ), (z : k) = reducedNorm₂ c k (g : B) → χ g = ψ z := by
  classical
  have hcF : (c : F) ≠ 0 := BaseChangeAndInduction.T.cast_ne hq
  have hu : IsUnit (c : k) := IsUnit.mk0 _ (by exact_mod_cast h0.ne')
  have hc1 : ‖(c : k)‖ = 1 := by
    have := r.ne (x := (c : closedUnitBallSubring₉ k))
    rw [map_natCast] at this
    simpa using this.1 hcF
  have hcoe : ∀ x : L, (ι : L →+* B) x = ι x := fun _ => rfl
  let nL : L → ℝ := spectralNorm k L
  have nn : ∀ l, 0 ≤ nL l := fun l => spectralNorm_nonneg l
  have nmul : ∀ x y, nL (x * y) = nL x * nL y := fun x y => by
    simpa [spectralMulAlgNorm_def] using map_mul (spectralMulAlgNorm k L) x y
  have nadd : ∀ x y, nL (x + y) ≤ max (nL x) (nL y) := fun x y => isNonarchimedean_spectralNorm x y
  have nK : ∀ t, nL (algebraMap k L t) = ‖t‖ := fun t => spectralNorm_extends t
  have nσ : ∀ x, nL (σ x) = nL x := fun x => (spectralNorm_eq_of_equiv σ x).symm
  have nalg : ∀ l : L, IsAlgebraic k l := fun l => Algebra.IsAlgebraic.isAlgebraic l
  have n0 : ∀ l, nL l = 0 ↔ l = 0 := fun l => ⟨fun h => by_contra fun hl =>
    (spectralNorm_zero_lt hl (nalg l)).ne' h, fun h => by rw [h]; exact spectralNorm_zero⟩
  have nneg : ∀ l, nL (-l) = nL l := fun l => spectralNorm_neg (nalg l)
  have n1 : nL 1 = 1 := spectralNorm_one
  have hα : nL α = 1 := by
    have e : nL α ^ c = 1 := by
      have : ∀ j : ℕ, nL (α ^ j) = nL α ^ j := fun j => by
        induction j with
        | zero => simp [n1]
        | succ j ih => rw [pow_succ, nmul, ih, pow_succ]
      rw [← this, hαc, nK, hu1]
    exact (pow_eq_one_iff_of_nonneg (nn _) h0.ne').1 e
  have hdiscL := disc_L nL nn nmul nadd nK h0 hc1 hζ hα hσα nσ (fun l h => (n0 l).1 h) hcoord hπ
  have hπ0 : 0 < ‖π‖ := norm_pos_iff.2 h0π
  set ρ : ℝ := ‖π‖ ^ ((c : ℝ)⁻¹) with hρ
  have hρc : ρ ^ c = ‖π‖ := Real.rpow_inv_natCast_pow hπ0.le h0.ne'
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hπ0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hπ0.le h1 (by positivity)
  have hdisc' : ∀ l : L, l ≠ 0 → ∃ m : ℤ, nL l = ρ ^ (c * m) := fun l hl => by
    obtain ⟨m, hm⟩ := hdiscL l hl
    exact ⟨m, by rw [hm, zpow_mul, zpow_natCast, hρc]⟩
  have ex := BaseChangeAndInduction.T.exists_reducedCharpoly h0 hd
  have mul := BaseChangeAndInduction.T.reducedNorm_mul₃ h0 hd
  revert ho
  obtain ⟨a, a1, a2, a3, H1⟩ := exists_abs h0 hd hu ex mul
  let _ : NormedDivisionRing B :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist B := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra k B :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : B, ‖x‖ ^ c = _ at a1
  have := FiniteDimensional.proper k B
  have hmt : IsModuleTopology k B := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology k B]
  intro ho
  have H4 : ∀ x : B, spectralValue (minpoly k x) = ‖x‖ := fun x => by
    obtain ⟨q, h⟩ := ex x
    rw [← pow_left_inj₀ (spectralValue_nonneg _) (norm_nonneg _) h0.ne', a1, reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h, norm_mul,
      norm_coeff_zero_eq_spectralValue_pow h0 hd h]
    simp
  let N : B →* k :=
    { toFun := reducedNorm₂ c k
      map_one' := by simpa using BaseChangeAndInduction.T.reducedNorm_algebraMap₂ h0 hd (1 : k)
      map_mul' := mul }
  have hN2 : ∀ x : B, ‖x - 1‖ < 1 → ‖N x - 1‖ ≤ ‖x - 1‖ := fun x hx => by
    obtain ⟨q, h⟩ := ex x
    have := BaseChangeAndInduction.T.norm_reducedNorm_sub_one_le_spectralValue h0 hd hu h (by rw [H4]; exact hx.le)
    rwa [H4] at this
  have hιn : ∀ l, ‖ι l‖ = nL l := fun l =>
    spectralNorm_unique_field_norm_ext (f := a.comp (ι : L →+* B).injective) (fun t => by
      show a (ι (algebraMap k L t)) = ‖t‖
      rw [ι.commutes]; exact a3 t) l
  have hy : ‖y‖ = ρ := by
    have e : ‖y‖ ^ c = ρ ^ c := by
      rw [← norm_pow, hP.un, hcoe, hιn, nK, hρc]
    exact (pow_left_inj₀ (norm_nonneg _) hρ0.le h0.ne').1 e
  have hdiscB : ∀ l : L, l ≠ 0 → ∃ m : ℤ, ‖ι l‖ = ρ ^ (c * m) := fun l hl => by
    rw [hιn]; exact hdisc' l hl
  have hsurj : ∀ x : B, ∃ f : Fin c → L, x = ∑ i, ι (f i) * y ^ (i : ℕ) := fun x => by
    obtain ⟨f, hf⟩ := hP.surj x
    exact ⟨f, by rw [← hf, Phi_apply]; rfl⟩
  have hyl : ∀ l, y * ι l = ι (σ l) * y := fun l => hP.hu l
  have hyi : ∀ (i : ℕ) (x : L), y ^ i * ι x = ι ((σ ^ i) x) * y ^ i := fun i => by
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ y, mul_assoc, hyl, ← mul_assoc, ih, mul_assoc, ← pow_succ, pow_succ σ i, AlgEquiv.mul_apply]
  have hpow : ∀ j : ℕ, (σ ^ j) α = algebraMap k L ζ ^ j * α := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, AlgEquiv.commutes, hσα, pow_succ]; ring
  have hα0 : α ≠ 0 := fun e => by rw [e, (n0 0).2 rfl] at hα; exact zero_ne_one hα
  have hζ0 : ζ ≠ 0 := hζ.ne_zero h0.ne'
  have hια : ι α ≠ 0 := fun h => hα0 ((ι : L →+* B).injective (by simpa using h))
  have hconj : ∀ i : ℕ, 0 < i → i < c → ∃ (s : Bˣ) (e : L), ‖ι (e - 1)‖ = 1 ∧
      ∀ l, (s : B) * (ι l * y ^ i) * ((s⁻¹ : Bˣ) : B) = ι (e * l) * y ^ i := by
    intro i hi0 hi
    let s : Bˣ := Units.mk0 (ι α) hια
    refine ⟨s, (algebraMap k L ζ ^ i)⁻¹, ?_, fun l => ?_⟩
    · rw [hιn, show (algebraMap k L ζ ^ i)⁻¹ - 1 = algebraMap k L ((ζ ^ i)⁻¹ - 1) by simp, nK]
      refine root_far r hcF _ ?_ ?_
      · rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
      · rw [Ne, inv_eq_one]; exact hζ.pow_ne_one_of_pos_of_lt hi0.ne' hi
    · have hs' : ((s⁻¹ : Bˣ) : B) = ι α⁻¹ := by simp [s, map_inv₀]
      rw [hs', show ((s : Bˣ) : B) = ι α from rfl]
      calc ι α * (ι l * y ^ i) * ι α⁻¹ = ι α * ι l * (y ^ i * ι α⁻¹) := by noncomm_ring
        _ = ι α * ι l * (ι ((σ ^ i) α⁻¹) * y ^ i) := by rw [hyi]
        _ = ι (α * l * (σ ^ i) α⁻¹) * y ^ i := by simp only [map_mul]; noncomm_ring
        _ = ι ((algebraMap k L ζ ^ i)⁻¹ * l) * y ^ i := by
          congr 2
          rw [map_inv₀, hpow]
          have : algebraMap k L ζ ≠ 0 := (_root_.map_ne_zero _).2 hζ0
          field_simp
  obtain ⟨V, hV, e⟩ := Units.isEmbedding_val₀.isInducing.isOpen_iff.1 ho
  have h1V : (1 : B) ∈ V := by
    have : (1 : Bˣ) ∈ {g | χ g = 1} := map_one χ
    rwa [← e] at this
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 1 h1V
  have hχ : ∀ g : Bˣ, ‖(g : B) - 1‖ < ε → χ g = 1 := fun g hg =>
    (Set.ext_iff.1 e g).1 (hb (by rwa [Metric.mem_ball, dist_eq_norm]))
  obtain ⟨ψ, hψc, hψ⟩ := exists_char_comp_reducedNorm r h0 hρ0 hρ1 hy hdiscB hsurj hconj hσ hyl N a1 hN2 (BaseChangeAndInduction.T.reducedNorm_algebraMap₂ h0 hd)
    (fun l => reducedNorm_iota hn hσ h0π hP hu l) hq hn χ ε hε hχ
  refine ⟨ψ, hψc, fun g z hz => ?_⟩
  rw [← hψ g]
  congr 1
  exact Units.ext hz.symm

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section
open scoped NumberField Valued
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction WeilDeligneTheory

namespace BaseChangeAndInduction.LocalFieldAuxiliary

theorem open_kernel_char_factors_reducedNorm {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k] [CharZero k]
    {F : Type} [Field F] [Fintype F] (r : Res k F) (π : k) (h0π : π ≠ 0) (h1 : ‖π‖ < 1)
    (hπ : ∀ z : k, z ≠ 0 → ∃ m : ℤ, ‖z‖ = ‖π‖ ^ m) {c : ℕ} (hc : 1 < c) (hq : c ∣ Fintype.card F - 1) :
    ∃ (D : Type) (_ : Ring D) (_ : Algebra k D) (_ : FiniteDimensional k D) (_ : TopologicalSpace D)
      (_ : IsModuleTopology k D), (∀ y : D, y ≠ 0 → IsUnit y) ∧ Algebra.IsCentral k D ∧
      Module.finrank k D = c ^ 2 ∧ ∀ χ : Dˣ →* ℂˣ, IsOpen {g | χ g = 1} →
        ∃ ψ : kˣ →* ℂˣ, Continuous ψ ∧ ∀ (g : Dˣ) (z : kˣ), (z : k) = reducedNorm₂ c k (g : D) → χ g = ψ z := by
  classical
  have h0 : 0 < c := by omega
  obtain ⟨ζ, hζ⟩ := exists_zeta r h0 hq
  obtain ⟨u, hu1, hup⟩ := exists_u r hq
  have H := kummer_irr h0 hζ hup
  obtain ⟨L, _, _, _, _, α, σ, hn, hαc, hσα, hσ, hcoord⟩ := kummer_field h0 hζ H
  obtain ⟨B, iR, _, _, ι, y, hP⟩ := exists_pres hn hσ π
  have hcF : (c : F) ≠ 0 := BaseChangeAndInduction.T.cast_ne hq
  have hc1 : ‖(c : k)‖ = 1 := by
    have := r.ne (x := (c : closedUnitBallSubring₉ k))
    rw [map_natCast] at this
    simpa using this.1 hcF
  let nL : L → ℝ := spectralNorm k L
  have nn : ∀ l, 0 ≤ nL l := fun l => spectralNorm_nonneg l
  have nmul : ∀ x y, nL (x * y) = nL x * nL y := fun x y => by
    simpa [spectralMulAlgNorm_def] using map_mul (spectralMulAlgNorm k L) x y
  have nadd : ∀ x y, nL (x + y) ≤ max (nL x) (nL y) := fun x y => isNonarchimedean_spectralNorm x y
  have nK : ∀ t, nL (algebraMap k L t) = ‖t‖ := fun t => spectralNorm_extends t
  have nσ : ∀ x, nL (σ x) = nL x := fun x => (spectralNorm_eq_of_equiv σ x).symm
  have nalg : ∀ l : L, IsAlgebraic k l := fun l => Algebra.IsAlgebraic.isAlgebraic l
  have n0 : ∀ l, nL l = 0 ↔ l = 0 := fun l => ⟨fun h => by_contra fun hl =>
    (spectralNorm_zero_lt hl (nalg l)).ne' h, fun h => by rw [h]; exact spectralNorm_zero⟩
  have nneg : ∀ l, nL (-l) = nL l := fun l => spectralNorm_neg (nalg l)
  have n1 : nL 1 = 1 := spectralNorm_one
  have hα : nL α = 1 := by
    have e : nL α ^ c = 1 := by
      have : ∀ j : ℕ, nL (α ^ j) = nL α ^ j := fun j => by
        induction j with
        | zero => simp [n1]
        | succ j ih => rw [pow_succ, nmul, ih, pow_succ]
      rw [← this, hαc, nK, hu1]
    exact (pow_eq_one_iff_of_nonneg (nn _) h0.ne').1 e
  have hdiscL := disc_L nL nn nmul nadd nK h0 hc1 hζ hα hσα nσ (fun l h => (n0 l).1 h) hcoord hπ
  have hπ0 : 0 < ‖π‖ := norm_pos_iff.2 h0π
  set ρ : ℝ := ‖π‖ ^ ((c : ℝ)⁻¹) with hρ
  have hρc : ρ ^ c = ‖π‖ := Real.rpow_inv_natCast_pow hπ0.le h0.ne'
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hπ0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hπ0.le h1 (by positivity)
  have hdisc' : ∀ l : L, l ≠ 0 → ∃ m : ℤ, nL l = ρ ^ (c * m) := fun l hl => by
    obtain ⟨m, hm⟩ := hdiscL l hl
    exact ⟨m, by rw [hm, zpow_mul, zpow_natCast, hρc]⟩
  have hdiv : ∀ x : B, x ≠ 0 → IsUnit x := pres_div hn hσ h0π hP nL n0 nn nneg n1 nmul nadd nσ ρ hρ0 hρ1
    (by rw [nK, hρc]) hdisc'
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing B, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  have hfd := (hP.dim hn hσ h0π).1
  have hz := hP.central hn hσ h0π
  let τB : TopologicalSpace B := moduleTopology k B
  refine ⟨B, _, _, hfd, τB, ⟨rfl⟩, hdiv, hz, (hP.dim hn hσ h0π).2, fun χ ho => ?_⟩
  exact reducedNorm_character_of_open_ker r π h0π h1 hπ h0 hq hζ hu1 hαc hσα hσ hn hcoord (hP.dim hn hσ h0π).2 hP χ ho

theorem hd : TameDivisionAlgebraExists := by
  intro x c hc hq
  have := res_fin x.v
  have := Fintype.ofFinite (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.k))
  have hF := card_res x.v
  rw [Nat.card_eq_fintype_card] at hF
  have := properSpace_adicCompletion₂ x.v
  obtain ⟨r⟩ := nonempty_residueData_adicCompletion x.v
  obtain ⟨π, hπ⟩ := AutomorphyLiftingStatement.exists_unif x.v
  have h0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have : CharZero (x.v.adicCompletion x.k) := charZero_of_injective_algebraMap (algebraMap x.k _).injective
  obtain ⟨D, iR, iA, ifd, τ, hτ, hdiv, hz, hdim, hch⟩ := open_kernel_char_factors_reducedNorm r π h0
    ((nlt π).2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp)) (nzpow hπ) hc (hF ▸ hq)
  refine ⟨D, iR, iA, ifd, τ, hτ, hdiv, hz, hdim, fun r1 ho => ?_⟩
  let φ : Dˣ →* ℂ :=
    { toFun := fun g => r1 g 0 0
      map_one' := by simp
      map_mul' := fun a b => by simp [Matrix.mul_apply] }
  let χ : Dˣ →* ℂˣ := φ.toHomUnits
  have hχr : ∀ g, (χ g : ℂ) = (r1 g).trace := fun g => by simp [χ, φ, Matrix.trace_fin_one]
  have hset : {g : Dˣ | χ g = 1} = {g | r1 g = 1} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h' : r1 g 0 0 = 1 := by simpa [χ, φ] using congrArg Units.val h
      ext i j
      fin_cases i; fin_cases j
      simpa using h'
    · intro h
      apply Units.ext
      simp [χ, φ, h]
  obtain ⟨ψ, hψc, hψ⟩ := hch χ (hset ▸ ho)
  exact ⟨ψ, hψc, fun g z hz => by show (r1 g).trace = _; rw [← hχr, hψ g z hz]⟩

end BaseChangeAndInduction.LocalFieldAuxiliary
end
section

theorem BaseChangeAndInduction.tameGL : SimpleTraceFormula.LocalJacquetLanglandsTransfer → BaseChangeAndInduction.TameGL := BaseChangeAndInduction.LocalFieldAuxiliary.tame_of BaseChangeAndInduction.LocalFieldAuxiliary.hd

end
section
namespace BaseChangeAndInduction.Main
theorem glob : Glob := CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha
theorem poleX : PoleOrderAtOneComparison := BaseChangeAndInduction.poleOrderAtOneComparison_of_partial RankinSelbergTheory.Main.part glob
theorem isobaricStrongMultiplicityOne_holds₂ : UnitaryIsobaricStrongMultiplicityOne := BaseChangeAndInduction.isobaricStrongMultiplicityOne_of_partialL_global RankinSelbergTheory.Main.part glob
theorem wOps : WeakLiftFormalProperties := BaseChangeAndInduction.wOps glob
theorem gammaComparisonOverExtensions_holds : GammaComparisonOverExtensions := BaseChangeAndInduction.gammaComparisonOverExtensions_of_functionalEquation RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.part glob
theorem gammaComparison_oneField : AutomorphicTensorProduct.GammaComparisonOfEqualSatake := BaseChangeAndInduction.gammaComparison_oneField_of_functionalEquation RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.part glob
theorem gammaComparisonNonunitary_holds : GammaComparisonNonunitary := BaseChangeAndInduction.gammaComparisonNonunitary_of_functionalEquation RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.part glob
theorem qEx : QEx := qEx_of_quad AutomorphicTensorProduct.fl.quad
theorem supercuspidalGlobalisation_holds₃ : SupercuspidalGlobalisation := SimpleTraceFormula.supercuspidalGlobalisation_holds₄
theorem strongMultiplicityOne_holds₃ : AutomorphicRepresentationsGL.StrongMultiplicityOne₃ := SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ isobaricStrongMultiplicityOne_holds₂ glob
theorem exponentBounds_holds : LocalExponentBounds := BaseChangeAndInduction.exponentBounds_of_nonvanishingRightOfHalf RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.js RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds (twistedFactorsNonvanishingRightOfHalf_of_shalika RankinSelbergTheory.Main.sha)
theorem localJacquetLanglandsTransfer_holds : SimpleTraceFormula.LocalJacquetLanglandsTransfer := SimpleTraceFormula.localJacquetLanglandsTransfer_of isobaricStrongMultiplicityOne_holds₂ glob
theorem tameGL : TameGL := BaseChangeAndInduction.tameGL localJacquetLanglandsTransfer_holds
theorem g1I [Fact AutomorphicRepresentationsGL.CharCusp] : G1I := BaseChangeAndInduction.g1I gammaComparisonOverExtensions_holds glob
theorem g1L : G1L := BaseChangeAndInduction.g1L glob exponentBounds_holds
theorem uniX : IsobaricUnitarityCriterion := BaseChangeAndInduction.isobaricUnitarityCriterion_of_exponentBounds RankinSelbergTheory.Main.part glob exponentBounds_holds
theorem uniW : WeakLiftUnitarity := BaseChangeAndInduction.weakLiftUnitarity_of_exponentBounds RankinSelbergTheory.Main.part glob exponentBounds_holds AutomorphicTensorProduct.places
theorem p1 : P1 := BaseChangeAndInduction.p1 RankinSelbergTheory.Main.part glob exponentBounds_holds AutomorphicTensorProduct.places
theorem locN : WeakLiftNonSplitProperties := BaseChangeAndInduction.locN gammaComparisonOverExtensions_holds glob wOps p1 AutomorphicTensorProduct.places
theorem f33 : CyclicLiftsFromCuspidalCase := BaseChangeAndInduction.f33 p1 isobaricStrongMultiplicityOne_holds₂ wOps glob
theorem patchI : PatchI := BaseChangeAndInduction.patchI poleX isobaricStrongMultiplicityOne_holds₂ glob exponentBounds_holds AutomorphicTensorProduct.places
theorem i1c : I1c := BaseChangeAndInduction.i1c (SimpleTraceFormula.I1_of isobaricStrongMultiplicityOne_holds₂ poleX glob exponentBounds_holds)
theorem cm_all (a : InductionExistsSplitOrSpherical) (b : BC0) : BCw ∧ AIw ∧ Desc ∧ WeakLiftSplitExactness :=
  have x := aic a b f33 patchI qEx locN wOps glob exponentBounds_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  cm_all'' x (bcc x b f33 patchI qEx locN wOps glob exponentBounds_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF) f33 p1 isobaricStrongMultiplicityOne_holds₂ wOps glob exponentBounds_holds
    locN AutomorphicTensorProduct.places
theorem arch (h : RankinSelbergTheory.H2) (g : RankinSelbergTheory.GodementJacquetGammaFactor) (m : RankinSelbergTheory.ArchimedeanComponentProperty) : Arch := BaseChangeAndInduction.arch h gammaComparisonOverExtensions_holds glob RankinSelbergTheory.Main.fe g m p1 wOps
theorem archimedeanBaseChange_of_godementJacquet (g : RankinSelbergTheory.GodementJacquetGammaFactor) (m : RankinSelbergTheory.ArchimedeanComponentProperty) : InfinitesimalCharacterOfLifts := BaseChangeAndInduction.infChar_baseChange_and_induction gammaComparisonOverExtensions_holds glob RankinSelbergTheory.Main.fe g m p1 wOps
theorem arch2 (g : RankinSelbergTheory.GodementJacquetGammaFactor) (m : RankinSelbergTheory.ArchimedeanComponentProperty) : Arch2 := AutomorphicTensorProduct.maass_archimedean_quadratic_baseChange gammaComparisonOverExtensions_holds glob RankinSelbergTheory.Main.fe g m p1 wOps
theorem infOfGam (g : RankinSelbergTheory.GodementJacquetGammaFactor) (m : RankinSelbergTheory.ArchimedeanComponentProperty) : InfOfGam := BaseChangeAndInduction.infOfGam RankinSelbergTheory.Main.fe g m
theorem twC (h : RankinSelbergTheory.H2) : TwistComponentsAgree := BaseChangeAndInduction.twC h glob
end BaseChangeAndInduction.Main
end

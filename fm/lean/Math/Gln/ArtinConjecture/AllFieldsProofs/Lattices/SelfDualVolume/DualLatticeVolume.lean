import Gln.ArtinConjecture.AllFieldsProofs.Lattices.SelfDualVolume.SmallLatticeIndex
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K (idem psi)
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open ArtinSoluble.C.Zeta.Flip.ThetaClass (HaarVolumes.ab HaarVolumes.ball HaarVolumes.dif)
open scoped Classical
namespace ArtinAllFieldsLemmas.SelfDualVolumeWittUnit
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open ArtinAllFieldsLemmas.FourierVariablePoint
variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n]
  (B : MatrixCoordinates₂.Bases k K n 1) (P : Finset (RamanujanSelberg.Pl k)) (V : Finset (RamanujanSelberg.Pl K))
  (G : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) →+ (n → ArtinGalois.Z.FiniteAdeles₈ k))

def lattice : AddSubgroup (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) where
  carrier := {u | (∀ w ∉ V, val w (u 0 0) ≤ 1) ∧ ∀ i, ∀ w ∈ P, val w (G u i) ≤ 1}
  zero_mem' := ⟨fun w _ => by simp, fun i w _ => by simp⟩
  add_mem' {a b} ha hb := ⟨fun w hw => (Valuation.map_add _ _ _).trans (max_le (ha.1 w hw) (hb.1 w hw)),
    fun i w hw => by rw [map_add, Pi.add_apply]; exact (Valuation.map_add _ _ _).trans (max_le (ha.2 i w hw) (hb.2 i w hw))⟩
  neg_mem' {a} ha := ⟨fun w hw => by rw [Matrix.neg_apply, Valuation.map_neg]; exact ha.1 w hw,
    fun i w hw => by rw [map_neg, Pi.neg_apply, Valuation.map_neg]; exact ha.2 i w hw⟩

variable (hV : ∀ v, v ∈ V ↔ v.under (𝓞 k) ∈ P) (G1 : ∀ x, G (lin B.d x) = x) (G2 : ∀ y, lin B.d (G y) = y)
include hV

theorem above_eq : MatrixCoordinates₂.above K (P : Set (RamanujanSelberg.Pl k)) = (V : Set (RamanujanSelberg.Pl K)) :=
  Set.ext fun v => ((hV v).trans Finset.mem_coe.symm).symm

include G1 G2

theorem inv_idem (u : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) : G (idem (V : Set (RamanujanSelberg.Pl K)) • u) = idem (P : Set (RamanujanSelberg.Pl k)) • G u := by
  rw [← G1 (idem (P : Set (RamanujanSelberg.Pl k)) • G u), lin_smul, up_idem, G2, above_eq P V hV]

theorem val_inv (u : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) (i : n) (w : RamanujanSelberg.Pl k) :
    val w (G (idem (V : Set (RamanujanSelberg.Pl K)) • u) i) = if w ∈ P then val w (G u i) else 0 := by
  rw [inv_idem B P V G hV G1 G2, Pi.smul_apply, smul_eq_mul, map_mul, val_eq, ev_idem]
  by_cases h : w ∈ P <;> simp [h]

theorem exists_small_le (cG : Continuous G) : ∃ m : ℕ, m ≠ 0 ∧ small V m ≤ lattice P V G := by
  have hU : {a : ArtinGalois.Z.FiniteAdeles₈ K | ∀ i, ∀ w ∈ P, val w (G (scal a) i) ≤ w.valuation k (1 : k)} ∈ 𝓝 0 :=
    eventually_all.2 fun i => (Filter.eventually_all_finset P).2 fun w _ =>
      ((isClopen_v w one_ne_zero).2.preimage ((continuous_ev w).comp ((continuous_apply i).comp (cG.comp continuous_scal)))).mem_nhds (by simp)
  obtain ⟨m, m0, hm⟩ := exists_natCast_mul_ints_mem_of_mem_nhds (K := K) hU
  refine ⟨m, m0, fun u hu => ⟨fun w _ => (hu w).trans (bd_le V m w), fun i w hw => ?_⟩⟩
  have := hm (algebraMap K _ ((m : K)⁻¹) * (idem (V : Set (RamanujanSelberg.Pl K)) * u 0 0)) (fun v => ?_) i w hw
  · rw [← mul_assoc, ← map_natCast (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 m0), map_one, one_mul, map_one] at this
    rwa [show scal (idem (V : Set (RamanujanSelberg.Pl K)) * u 0 0) = idem (V : Set (RamanujanSelberg.Pl K)) • scal (u 0 0) from rfl, scal_entry,
      val_inv B P V G hV G1 G2, if_pos hw] at this
  · rw [map_mul, map_mul, val_alg, map_inv₀, val_eq (idem _), ev_idem]
    split_ifs with hv
    · rw [map_one, one_mul]
      refine (mul_le_mul_right ((hu v).trans_eq (if_pos (Finset.mem_coe.1 hv))) _).trans ?_
      rw [inv_mul_cancel₀ ((map_ne_zero _).2 (Nat.cast_ne_zero.2 m0))]
    · simp

theorem comap_lattice : (lattice P V G).comap (emb V) = ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.lat P (dK B) := by
  ext y
  rw [ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.mem_lat, AddSubgroup.mem_comap]
  have e : emb V y = idem (V : Set (RamanujanSelberg.Pl K)) • ArtinAllFieldsLemmas.FourierVariablePoint.adelicMatrixHom K 1 ((Matrix.uniqueLinearEquiv (m := Fin 1) (n := Fin 1) (A := K) (R := k)).symm y) := rfl
  have eG (i : n) (w : RamanujanSelberg.Pl k) (hw : w ∈ P) : val w (G (emb V y) i) = w.valuation k ((dK B).repr y i) := by
    rw [e, val_inv B P V G hV G1 G2, if_pos hw, ← lin_diag B.d, G1]
    exact val_alg _
  refine ⟨fun h i w hw => (eG i w hw).symm.trans_le (h.2 i w hw), fun h => ⟨fun w hw => ?_, fun i w hw => (eG i w hw).trans_le (h i w hw)⟩⟩
  rw [val_emb, if_neg hw]; exact zero_le

theorem mem_lattice_iff (u : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) : u ∈ lattice P V G ↔
    u ∈ ArtinSoluble.X.Katz.integralMatricesOff (N := 1) (V : Set (RamanujanSelberg.Pl K)) ∧ mix (V : Set (RamanujanSelberg.Pl K)) u 0 ∈ B.pt (P : Set (RamanujanSelberg.Pl k)) '' ArtinSoluble.Z.K.box .univ 0 1 := by
  have ic : idem (V : Set (RamanujanSelberg.Pl K)) * idem (V : Set (RamanujanSelberg.Pl K))ᶜ = 0 := ev_ext fun v => by
    rw [map_mul, ev_idem, ev_idem, map_zero]; by_cases hv : v ∈ (V : Set (RamanujanSelberg.Pl K)) <;> simp [hv]
  have ii : idem (V : Set (RamanujanSelberg.Pl K)) * idem (V : Set (RamanujanSelberg.Pl K)) = idem (V : Set (RamanujanSelberg.Pl K)) :=
    ev_ext fun v => by rw [map_mul, ev_idem]; by_cases hv : v ∈ (V : Set (RamanujanSelberg.Pl K)) <;> simp [hv]
  have mx : mix (V : Set (RamanujanSelberg.Pl K)) u 0 = idem (V : Set (RamanujanSelberg.Pl K)) • u := by simp [mix]
  rw [mx]
  refine and_congr ⟨fun a w hw i j => ?_, fun a w hw => Valued.toNormedField.norm_le_one_iff.1 (a w hw 0 0)⟩ ⟨fun h => ?_, ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact Valued.toNormedField.norm_le_one_iff.2 (a w hw)
  · refine ⟨idem (P : Set (RamanujanSelberg.Pl k)) • G u, mem_box.2 fun i w _ => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, map_mul, val_eq (idem _), ev_idem, map_one, Finset.mem_coe]
      split_ifs with hw
      · simpa using h i w hw
      · simp
    · show mix _ (lin B.d _) (lin B.b _) = _
      rw [mix, above_eq P V hV, lin_smul, lin_smul, up_idem, G2, above_eq P V hV, smul_smul, smul_smul, ii, mul_comm _ (idem (V : Set (RamanujanSelberg.Pl K))), ic,
        zero_smul, add_zero]
  · rintro ⟨x, hx, e⟩ i w hw
    have e' : idem (V : Set (RamanujanSelberg.Pl K)) • mix (MatrixCoordinates₂.above K (P : Set (RamanujanSelberg.Pl k))) (lin B.d x) (lin B.b x) = idem (V : Set (RamanujanSelberg.Pl K)) • (idem (V : Set (RamanujanSelberg.Pl K)) • u) :=
      congrArg _ e
    rw [mix, above_eq P V hV, smul_add, smul_smul, smul_smul, smul_smul, ii, ic, zero_smul, add_zero] at e'
    have := congrArg (fun z => val w (G z i)) e'
    simp only [val_inv B P V G hV G1 G2, if_pos hw, G1] at this
    rw [← this]
    simpa using mem_box.1 hx i w trivial

omit G1 G2 in
theorem vol_sq {p : ℕ} [Fact p.Prime] (unr : ¬ (p : ℤ) ∣ NumberField.discr k) (hp : ∀ w ∈ P, (p : 𝓞 k) ∈ w.asIdeal) :
    ∃ r : ℝ, B.vol (P : Set (RamanujanSelberg.Pl k)) = r ∧ r ^ 2 = HaarVolumes.ab P (Algebra.discr k (dK B)) := by
  obtain ⟨G, cG, G1, G2⟩ := exists_inv B.d
  obtain ⟨m, m0, hm⟩ := exists_small_le B P V G hV G1 G2 cG
  have mK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 m0
  have iH := relIndex_small V m0 _ hm fun u hu => hu.1
  have iL := relIndex_small V m0 (AdelicMatrixHaarIntegral.lat K 1) (small_le V m) fun u hu w _ => mem_lat.1 hu w
  rw [comap_lattice B P V G hV G1 G2] at iH
  rw [comap_lat] at iL
  have t1 : (m : K) ∈ HaarVolumes.ball V (1 : K) := fun v _ => by rw [map_one]; simpa using v.valuation_le_one (K := K) (m : 𝓞 K)
  have le : HaarVolumes.ball V (m : K) ≤ ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.lat P (dK B) := by
    rw [← comap_lattice B P V G hV G1 G2, ← comap_small]; exact AddSubgroup.comap_mono hm
  have h1 := ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.index_eq hV mK t1 le
  have h4 := ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.index_ball V mK one_ne_zero t1
  rw [map_one, ← iL] at h4
  rw [← iH] at h1
  have dne : Algebra.discr k (dK B) ≠ 0 := Algebra.discr_not_zero_of_basis k (dK B)
  have Npos : (0 : ℝ) < ∏ v ∈ V, (v.asIdeal.absNorm : ℝ) ^ HaarVolumes.dif k v := Finset.prod_pos fun v _ => pow_pos
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))) _
  have fin : (small V m).relIndex (lattice P V G) ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul, zero_pow two_ne_zero] at h1
    exact (mul_ne_zero Npos.ne' (ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.ab_pos P dne).ne') h1.symm
  obtain ⟨s, hJ⟩ := J_lattice V m0 _ hm fin
  have ev : B.vol (P : Set (RamanujanSelberg.Pl k)) = selfDual (V : Set (RamanujanSelberg.Pl K)) * mean ((lattice P V G : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))).indicator 1) := by
    unfold MatrixCoordinates₂.Bases.vol ft
    rw [above_eq P V hV, one_mul, pow_one]
    congr 2
    funext u
    simp only [mul_zero, Matrix.trace_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, Set.indicator_apply, Pi.one_apply, SetLike.mem_coe,
      mem_lattice_iff B P V G hV G1 G2 u, ite_and]
  rw [AdelicMatrixHaarIntegral.mean_eq s] at ev
  refine ⟨selfDual (V : Set (RamanujanSelberg.Pl K)) * (((small V m).relIndex (lattice P V G) : ℝ) * HaarVolumes.ab V (m : K)), ?_, ?_⟩
  · rw [ev, Complex.ofReal_mul]
    congr 1
    have h5 : (((small V m).relIndex (AdelicMatrixHaarIntegral.lat K 1) : ℕ) : ℂ) * (HaarVolumes.ab V (m : K) : ℂ) = 1 := by exact_mod_cast h4
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← hJ]
    linear_combination -(AdelicMatrixHaarIntegral.J ((lattice P V G : Set (SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K))).indicator 1)) * h5
  · have sd : selfDual (V : Set (RamanujanSelberg.Pl K)) = (√(∏ v ∈ V, (v.asIdeal.absNorm : ℝ) ^ HaarVolumes.dif k v))⁻¹ := by
      unfold selfDual
      rw [finprod_mem_coe_finset]
      refine congrArg (fun x => (√x)⁻¹) (Finset.prod_congr rfl fun v hv => ?_)
      rw [ArtinSoluble.C.Zeta.Flip.ThetaClass.HaarVolumes.dif_eq unr (p := p)]
      have := hp _ ((hV v).1 hv)
      simpa using this
    rw [mul_pow, sd, inv_pow, Real.sq_sqrt Npos.le, h1, inv_mul_cancel_left₀ Npos.ne']

end ArtinAllFieldsLemmas.SelfDualVolumeWittUnit

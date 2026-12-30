import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.OperatorsOnCoinvariants
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph
variable {x : LocalCorrespondence.LF} {n m : ℕ}

def sq (x : LocalCorrespondence.LF) : ℂ := (Real.sqrt (qv x.v) : ℂ)

theorem sq_ne : sq x ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (residueCard_pos₃ x.v))

theorem sq_mul : sq x * sq x = (qv x.v : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (residueCard_pos₃ x.v).le]

theorem modulusNegHalf_indicator_eq_prod (S : Finset (Fin m)) :
    (δnh x.v (ind S) : ℂ) = ∏ a ∈ S, sq x ^ (-((m : ℤ) - 1 - 2 * a.val)) := by
  have e : δnh x.v (ind S) = ∏ a ∈ S, Real.sqrt (qv x.v) ^ (-((m : ℤ) - 1 - 2 * a.val)) := by
    rw [δnh, ← Finset.prod_subset (Finset.subset_univ S) fun a _ ha => by simp [ind, ha]]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← Real.rpow_intCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (residueCard_pos₃ x.v).le]
    congr 1
    simp [ind, ha]; ring
  rw [e, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun a _ => by rw [sq, Complex.ofReal_zpow]

variable (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ)

abbrev TorusCoinvariantAlgebra : Subalgebra ℂ (Module.End ℂ (BorelCoinvariantModule σ)) := DiagonalGeneratedAlgebra σ i χ Set.univ

theorem mul_comm_of_mem_RA : ∀ a ∈ TorusCoinvariantAlgebra σ i χ, ∀ b ∈ TorusCoinvariantAlgebra σ i χ, a * b = b * a := fun _ ha _ hb => mul_comm_of_mem_DA σ i χ ha hb

def TorusElement (d : Fin n → x.Kˣ) : TorusCoinvariantAlgebra σ i χ := ⟨TwistedDiagonalAction σ i χ d, Dt_mem_DA σ i χ (Set.mem_univ d)⟩

theorem Te_map_mul (d d' : Fin n → x.Kˣ) : TorusElement σ i χ (d * d') = TorusElement σ i χ d * TorusElement σ i χ d' := Subtype.ext (map_mul _ _ _)

theorem Te_map_one : TorusElement σ i χ 1 = 1 := Subtype.ext (map_one _)

variable {σ i χ}

theorem CharacterOccursAt.of_mul {u : BorelCoinvariantModule σ} {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (e : TorusCoinvariantAlgebra σ i χ) (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (e.1 u) ψ) :
    CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) u ψ := fun r hr => h r (by
  rw [← Module.End.mul_apply, mul_comm_of_mem_RA σ i χ _ r.2 _ e.2, Module.End.mul_apply, hr, map_zero])

theorem CharacterOccursAt.eigen {u : BorelCoinvariantModule σ} {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) u ψ) {r : TorusCoinvariantAlgebra σ i χ} {c : ℂ}
    (hr : r.1 u = c • u) : ψ r = c := by
  have := h (r - algebraMap ℂ _ c) (by
    rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, LinearMap.sub_apply, Module.algebraMap_end_apply, hr, sub_self])
  exact sub_eq_zero.1 (((map_sub ψ _ _).trans (congrArg _ (ψ.commutes c))).symm.trans this)

theorem CharacterOccursAt.nil {u : BorelCoinvariantModule σ} {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) u ψ) {r : TorusCoinvariantAlgebra σ i χ} {c : ℂ} {k : ℕ}
    (hr : ((r.1 - c • 1) ^ k) u = 0) : ψ r = c := by
  have := h ((r - algebraMap ℂ _ c) ^ k) (by
    rw [SubmonoidClass.coe_pow, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]; exact hr)
  rw [map_pow] at this
  exact sub_eq_zero.1 (((map_sub ψ _ _).trans (congrArg _ (ψ.commutes c))).symm.trans (pow_eq_zero_iff'.1 this).1)

theorem Dt_borelQuotient_of_unit_of_fixed {y : JacquetModuleOfRep σ.π i} (hy : IsCompactLeviFixed σ χ y) {d : Fin n → x.Kˣ} (hd : ∀ a, Valued.v (d a : x.K) = 1) :
    TwistedDiagonalAction σ i χ d (jacquetToBorelCoinvariants σ i y) = jacquetToBorelCoinvariants σ i y := by
  rw [← borelQuotient_tauG_diagonal, hy ⟨dd d, diag_lev i d⟩]
  refine Subgroup.mem_subgroupOf.2 (IsIwahoriMatrix₃.mem_integralGL_of_isIwahoriMatrix { int := fun a b => ?_, diagonalUnit₆ := fun a => ?_, low := fun a b hab => ?_ } ?_)
  · rw [diagonalGL_val₅, diagonal_apply]; split_ifs <;> simp [hd]
  · rw [diagonalGL_val₅, diagonal_apply, if_neg hab.ne']; simp
  · rw [diagonalGL_val₅, diagonal_apply, if_pos rfl]; exact hd a
  · rw [diagonalGL_val₅, det_diagonal]; simp [map_prod, hd]

theorem ev_unit {y : JacquetModuleOfRep σ.π i} (hy : IsCompactLeviFixed σ χ y) {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ)
    {d : Fin n → x.Kˣ} (hd : ∀ a, Valued.v (d a : x.K) = 1) : ψ (TorusElement σ i χ d) = 1 :=
  h.eigen ((Dt_borelQuotient_of_unit_of_fixed hy hd).trans (one_smul ℂ _).symm)

variable {a b : Fin n}

theorem extend_adjacentPair_eq_mulSingle (hab : b.val = a.val + 1) (t : x.Kˣ) :
    Function.extend (ff hab) ![t, 1] (fun _ => 1) = Pi.mulSingle a t ∧
    Function.extend (ff hab) ![1, t] (fun _ => 1) = Pi.mulSingle b t := by
  have hne : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
  have key : ∀ (v : Fin 2 → x.Kˣ) (c : Fin n), Function.extend (ff hab) v (fun _ => 1) c =
      if c = a then v 0 else if c = b then v 1 else 1 := fun v c => by
    by_cases ha : c = a
    · rw [if_pos ha, ha]; exact (ff hab).injective.extend_apply v _ 0
    · by_cases hb : c = b
      · rw [if_neg ha, if_pos hb, hb]; exact (ff hab).injective.extend_apply v _ 1
      · rw [if_neg ha, if_neg hb, Function.extend_apply' _ _ _ (by rw [exists_ff_eq_iff]; tauto)]
  constructor <;> funext c <;> rw [key, Pi.mulSingle_apply]
  · split_ifs <;> rfl
  · by_cases hc : c = a
    · subst hc; simp [hne]
    · simp [hc]

theorem borelQuotient_pB_diagonal (hab : b.val = a.val + 1) (hS : Side i (ff hab)) (d : Fin 2 → x.Kˣ) (z : JacquetModuleOfRep σ.π i) :
    jacquetToBorelCoinvariants σ i (pB σ i χ hS (dd d) z) = TwistedDiagonalAction σ i χ (Function.extend (ff hab) d fun _ => 1) (jacquetToBorelCoinvariants σ i z) := by
  rw [← borelQuotient_tauG_diagonal]
  refine congrArg _ (congrArg (fun g => twistedLeviActionOnJacquet σ.π i χ g z) (Subtype.ext ?_))
  exact emb_diagonal_eq_diagonal_extend _ _

variable (hab : b.val = a.val + 1) (hS : Side i (ff hab))

def K2 : Submodule ℂ (JacquetModuleOfRep σ.π i) where
  carrier := {w | ∀ g ∈ RamanujanSelberg.KO x.v 2, pB σ i χ hS g w = w}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hv hw g hg => by rw [map_add, hv g hg, hw g hg]
  smul_mem' := fun c w hw g hg => by rw [map_smul, hw g hg]

def Sop (a b : Fin n) : TorusCoinvariantAlgebra σ i χ :=
  (qv x.v : ℂ) • TorusElement σ i χ (Pi.mulSingle a (unif x.v)) + TorusElement σ i χ (Pi.mulSingle b (unif x.v))

theorem sop_lift_of_mem_K2 {w : JacquetModuleOfRep σ.π i} (hw : w ∈ K2 (χ := χ) hab hS) :
    ∃ w' ∈ K2 (χ := χ) hab hS, jacquetToBorelCoinvariants σ i w' = (Sop (σ := σ) (i := i) (χ := χ) a b).1 (jacquetToBorelCoinvariants σ i w) := by
  obtain ⟨k1, k2, J, -, -, -, hJ⟩ : ∃ (k1 k2 : GL (Fin 2) x.K) (J : Finset (GL (Fin 2) x.K)),
      k1 ∈ RamanujanSelberg.KO x.v 2 ∧ k2 ∈ RamanujanSelberg.KO x.v 2 ∧
      (RamanujanSelberg.blockScalarDiagonal 1 (unif x.v) : GL (Fin 2) x.K) = k1 * tμ 2 x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 1)) * k2 ∧
      DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO x.v 2) (tμ 2 x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 1)) : GL (Fin 2) x.K) J :=
    RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := 2) (unif x.v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif 1 (by norm_num)
  refine ⟨∑ j ∈ J, pB σ i χ hS j w, fun k hk => ?_, ?_⟩
  · rw [map_sum]
    have h := (hJ.isIndexedDoubleCosetReps_mul_left hk).sum (hJ.isIndexedDoubleCosetReps_mul_left (one_mem _)) (fun g => pB σ i χ hS g w) fun g k' hk' => by
      simp only [map_mul, Module.End.mul_apply]; rw [hw k' hk']
    simp only [map_mul, Module.End.mul_apply, one_mul] at h
    simpa using h
  · have hko : IntegralGLSubgroup x.v (Fin 2) = RamanujanSelberg.KO x.v 2 := (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL).symm
    rw [satake (pB σ i χ hS) (jacquetToBorelCoinvariants σ i) (fun u z hu => borelQuotient_pB_unipotent σ i χ hab hS hu z)
      (fun k hk => hw k (hko ▸ hk)) (by norm_num : 1 ≤ 2) (by rw [hko]; exact hJ)]
    have eL : UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 1 = {1} := by decide
    have eU : powersetCard 1 (univ : Finset (Fin 2)) = {{0}, {1}} := by decide
    have t0 : (tμ 2 x.v (ind ({0} : Finset (Fin 2))) : GL (Fin 2) x.K) = dd ![unif x.v, 1] :=
      Units.ext <| Matrix.ext fun p q => by fin_cases p <;> fin_cases q <;> simp [tμ, ind, diagonalGL_val₅, SymplecticTransfer.diagonalGL_val]
    have t1 : (tμ 2 x.v (ind ({1} : Finset (Fin 2))) : GL (Fin 2) x.K) = dd ![1, unif x.v] :=
      Units.ext <| Matrix.ext fun p q => by fin_cases p <;> fin_cases q <;> simp [tμ, ind, diagonalGL_val₅, SymplecticTransfer.diagonalGL_val]
    rw [eL, eU, Finset.sum_pair (by decide), t0, t1, borelQuotient_pB_diagonal, borelQuotient_pB_diagonal, (extend_adjacentPair_eq_mulSingle hab _).1, (extend_adjacentPair_eq_mulSingle hab _).2]
    simp only [modulusNegHalf_indicator_eq_prod, Finset.prod_singleton]
    show _ = (qv x.v : ℂ) • TwistedDiagonalAction σ i χ (Pi.mulSingle a (unif x.v)) (jacquetToBorelCoinvariants σ i w) + TwistedDiagonalAction σ i χ (Pi.mulSingle b (unif x.v)) (jacquetToBorelCoinvariants σ i w)
    rw [smul_add, smul_smul, smul_smul]
    have := sq_ne (x := x)
    congr 1
    · congr 1; norm_num [_root_.zpow_neg_one, sq_mul]
    · norm_num [this]

def ExchangeFixedGenerators (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) (a b : Fin n) : Set (Module.End ℂ (BorelCoinvariantModule σ)) :=
  insert (Sop (σ := σ) (i := i) (χ := χ) a b).1 (TwistedDiagonalAction σ i χ '' {d | d a = d b})

def ExchangeFixedAlgebra (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) (a b : Fin n) : Subalgebra ℂ (Module.End ℂ (BorelCoinvariantModule σ)) :=
  Algebra.adjoin ℂ (ExchangeFixedGenerators σ i χ a b)

theorem Rs_le_RA : ExchangeFixedAlgebra σ i χ a b ≤ TorusCoinvariantAlgebra σ i χ :=
  Algebra.adjoin_le <| Set.insert_subset_iff.2
    ⟨(Sop a b).2, Set.image_subset_iff.2 fun d _ => Dt_mem_DA σ i χ (Set.mem_univ d)⟩

include hab hS in
theorem stable_K2_image_of_mem_Rs {r : Module.End ℂ (BorelCoinvariantModule σ)} (hr : r ∈ ExchangeFixedAlgebra σ i χ a b) :
    ∀ v ∈ (K2 (χ := χ) hab hS).map (jacquetToBorelCoinvariants σ i), r v ∈ (K2 (χ := χ) hab hS).map (jacquetToBorelCoinvariants σ i) := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rintro _ ⟨v, hv, rfl⟩
    rcases (Set.mem_insert_iff.1 hr) with rfl | ⟨d, hd, rfl⟩
    · obtain ⟨v', hv', e⟩ := sop_lift_of_mem_K2 hab hS hv
      exact ⟨v', hv', e⟩
    · refine ⟨twistedLeviActionOnJacquet σ.π i χ ⟨dd d, diag_lev i d⟩ v, fun g hg => ?_, borelQuotient_tauG_diagonal σ i χ d v⟩
      have e : (⟨emb (ff hab) g, side_lev i hS g⟩ : Lev x n i) * ⟨dd d, diag_lev i d⟩ =
          ⟨dd d, diag_lev i d⟩ * ⟨emb (ff hab) g, side_lev i hS g⟩ := Subtype.ext (Units.ext (Matrix.ext fun p q => by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, diagonalGL_val₅, mul_diagonal, diagonal_mul]
        by_cases hpq : (∃ j, ff hab j = p) ∧ ∃ j, ff hab j = q
        · have hd' : (d p : x.K) = d q := by
            rw [exists_ff_eq_iff, exists_ff_eq_iff] at hpq
            rcases hpq with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [show d _ = d _ from hd]
          rw [hd', mul_comm]
        · rw [emb_out _ _ _ _ hpq, one_apply]
          split_ifs with e'
          · rw [e', mul_comm]
          · simp))
      rw [pB_eq_tauG_emb, ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, ← pB_eq_tauG_emb σ i χ hS, hv g hg]
  | algebraMap r => exact fun v hv => by rw [Module.algebraMap_end_apply]; exact Submodule.smul_mem _ r hv
  | add r s _ _ hr hs => exact fun v hv => by rw [LinearMap.add_apply]; exact add_mem (hr v hv) (hs v hv)
  | mul r s _ _ hr hs => exact fun v hv => by rw [Module.End.mul_apply]; exact hr _ (hs v hv)

include hab hS in
theorem sym_eigen {y : JacquetModuleOfRep σ.π i} (hy : IsCompactLeviFixed σ χ y) {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ) :
    ∃ (E : TorusCoinvariantAlgebra σ i χ) (v : JacquetModuleOfRep σ.π i), v ∈ K2 (χ := χ) hab hS ∧ jacquetToBorelCoinvariants σ i v = E.1 (jacquetToBorelCoinvariants σ i y) ∧ E.1 (jacquetToBorelCoinvariants σ i y) ≠ 0 ∧
      ∀ r : TorusCoinvariantAlgebra σ i χ, r.1 ∈ ExchangeFixedAlgebra σ i χ a b → r.1 (E.1 (jacquetToBorelCoinvariants σ i y)) = ψ r • E.1 (jacquetToBorelCoinvariants σ i y) := by
  have := finiteDimensional_borelCoinvariants σ
  obtain ⟨e, he0, hez⟩ := socle (R := ExchangeFixedAlgebra σ i χ a b)
    (fun r hr s hs => mul_comm_of_mem_RA σ i χ r (Rs_le_RA hr) s (Rs_le_RA hs))
    (ψ := ψ.comp (Subalgebra.inclusion Rs_le_RA)) (u := jacquetToBorelCoinvariants σ i y) fun r hr => h (Subalgebra.inclusion Rs_le_RA r) hr
  obtain ⟨v, hv, hev⟩ := stable_K2_image_of_mem_Rs hab hS e.2 _ ⟨y, fun g hg => hy.block hS hg, rfl⟩
  exact ⟨⟨e.1, Rs_le_RA e.2⟩, v, hv, hev, he0, fun r hr => hez ⟨r.1, hr⟩⟩

include hab hS in
theorem pair_case (X X' : TorusCoinvariantAlgebra σ i χ) (hX : X = TorusElement σ i χ (Pi.mulSingle a (unif x.v)))
    (hX' : X' = TorusElement σ i χ (Pi.mulSingle b (unif x.v))) {z : BorelCoinvariantModule σ} {v : JacquetModuleOfRep σ.π i} (hv : v ∈ K2 (χ := χ) hab hS)
    (hev : jacquetToBorelCoinvariants σ i v = z) (hz0 : z ≠ 0) {p p' : ℂ}
    (eQ : (qv x.v : ℂ) • X.1 z + X'.1 z = ((qv x.v : ℂ) * p + p') • z) (eP : X.1 (X'.1 z) = (p * p') • z) :
    p' = p ∨ (X.1 z - p • z ≠ 0 ∧ X.1 (X.1 z - p • z) = (p' / (qv x.v : ℂ)) • (X.1 z - p • z) ∧
      X'.1 (X.1 z - p • z) = ((qv x.v : ℂ) * p) • (X.1 z - p • z)) := by
  have hq0 : (qv x.v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_pos₃ x.v).ne'
  have eQ' : X'.1 z = ((qv x.v : ℂ) * p + p') • z - (qv x.v : ℂ) • X.1 z := by rw [← eQ]; abel
  by_cases hz : X.1 z = p • z
  · left
    subst hX hX'
    refine adj_eq σ i χ hab hS (ϖ := unif x.v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif hv ?_ ?_ (by rw [hev]; exact hz0)
    · rw [borelQuotient_pB_diagonal, (extend_adjacentPair_eq_mulSingle hab (unif x.v)).1, hev]; exact hz
    · rw [borelQuotient_pB_diagonal, (extend_adjacentPair_eq_mulSingle hab (unif x.v)).2, hev]
      refine eQ'.trans ?_
      rw [hz, smul_smul, ← sub_smul, add_sub_cancel_left]
  · right
    have hc : ∀ w, X'.1 (X.1 w) = X.1 (X'.1 w) := fun w => by
      rw [← Module.End.mul_apply, mul_comm_of_mem_RA σ i χ _ X'.2 _ X.2, Module.End.mul_apply]
    have key : (qv x.v : ℂ) • X.1 (X.1 z) = ((qv x.v : ℂ) * p + p') • X.1 z - (p * p') • z := by
      rw [← eP, eQ', map_sub, map_smul, map_smul]; abel
    have c1 : X.1 (X.1 z - p • z) = (p' / (qv x.v : ℂ)) • (X.1 z - p • z) := by
      refine smul_right_injective _ hq0 ?_
      show (qv x.v : ℂ) • X.1 (X.1 z - p • z) = (qv x.v : ℂ) • _
      rw [smul_smul, mul_div_cancel₀ _ hq0, map_sub, map_smul, smul_sub, key]
      module
    refine ⟨sub_ne_zero.2 hz, c1, ?_⟩
    rw [map_sub, map_smul, hc, eP, eQ']
    module

include hab hS in
theorem eigenvalue_eq_or_swapped_character_occurs {y : JacquetModuleOfRep σ.π i} (hy : IsCompactLeviFixed σ χ y) {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ) :
    ψ (TorusElement σ i χ (Pi.mulSingle b (unif x.v))) = ψ (TorusElement σ i χ (Pi.mulSingle a (unif x.v))) ∨
    ∃ ψ' : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ, CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ' ∧
      ψ' (TorusElement σ i χ (Pi.mulSingle a (unif x.v))) = ψ (TorusElement σ i χ (Pi.mulSingle b (unif x.v))) / (qv x.v : ℂ) ∧
      ψ' (TorusElement σ i χ (Pi.mulSingle b (unif x.v))) = (qv x.v : ℂ) * ψ (TorusElement σ i χ (Pi.mulSingle a (unif x.v))) ∧
      ∀ k, k ≠ a → k ≠ b →
        ψ' (TorusElement σ i χ (Pi.mulSingle k (unif x.v))) = ψ (TorusElement σ i χ (Pi.mulSingle k (unif x.v))) := by
  have hne : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
  have := finiteDimensional_borelCoinvariants σ
  obtain ⟨E, v, hv, hev, hz0, eS⟩ := sym_eigen hab hS hy h
  generalize hX : TorusElement σ i χ (Pi.mulSingle a (unif x.v)) = X
  generalize hX' : TorusElement σ i χ (Pi.mulSingle b (unif x.v)) = X'
  have mS : (Sop (σ := σ) (i := i) (χ := χ) a b).1 ∈ ExchangeFixedAlgebra σ i χ a b := Algebra.subset_adjoin (Set.mem_insert _ _)
  have mP : (X * X').1 ∈ ExchangeFixedAlgebra σ i χ a b := by
    rw [← hX, ← hX', ← Te_map_mul]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, by simp [hne, hne.symm], rfl⟩)
  have eQ := eS _ mS
  have eP := eS _ mP
  rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply] at eP
  rw [Sop, hX, hX', map_add, map_smul, smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_smul, LinearMap.add_apply,
    LinearMap.smul_apply] at eQ
  refine (pair_case hab hS X X' hX.symm hX'.symm hv hev hz0 eQ eP).imp id ?_
  rintro ⟨h0, c1, c2⟩
  have hE : ((X - algebraMap ℂ _ (ψ X)) * E).1 (jacquetToBorelCoinvariants σ i y) = X.1 (E.1 (jacquetToBorelCoinvariants σ i y)) - ψ X • E.1 (jacquetToBorelCoinvariants σ i y) := by
    rw [Subalgebra.coe_mul, Module.End.mul_apply, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, LinearMap.sub_apply,
      Module.algebraMap_end_apply]
  obtain ⟨ψ', hψ'⟩ := exists_characterOccursAt (mul_comm_of_mem_RA σ i χ) (u := X.1 (E.1 (jacquetToBorelCoinvariants σ i y)) - ψ X • E.1 (jacquetToBorelCoinvariants σ i y)) h0
  refine ⟨ψ', CharacterOccursAt.of_mul ((X - algebraMap ℂ _ (ψ X)) * E) (by rw [hE]; exact hψ'), hψ'.eigen c1, hψ'.eigen c2,
    fun k hka hkb => hψ'.eigen ?_⟩
  have mk : (TorusElement σ i χ (Pi.mulSingle k (unif x.v))).1 ∈ ExchangeFixedAlgebra σ i χ a b :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, by simp [Ne.symm hka, Ne.symm hkb], rfl⟩)
  have ek := eS _ mk
  rw [map_sub, map_smul, ek, ← Module.End.mul_apply (TorusElement σ i χ _).1 X.1,
    mul_comm_of_mem_RA σ i χ _ (TorusElement σ i χ _).2 _ X.2, Module.End.mul_apply, ek, map_smul, smul_sub, smul_smul, smul_smul, mul_comm]

end ArtinGaloisProofs.BorelFunctionalGoodOrdering

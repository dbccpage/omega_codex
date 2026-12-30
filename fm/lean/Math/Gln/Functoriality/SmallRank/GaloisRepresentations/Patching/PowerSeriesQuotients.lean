import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem girr_univ_integersCompleteLocal (fd : FiniteDimensional ℚ_[l] E) : IsGeometricallyIrreducibleSet (integersCompleteLocal E fd) Set.univ := by
  let x₀ : Pt (integersCompleteLocal E fd) := { toRingHom := algebraMap (OE E) (Ql l), commutes' := fun r => rfl }
  have hu : ∀ x : Pt (integersCompleteLocal E fd), x = x₀ := fun x => AlgHom.ext fun r =>
    (x.commutes r).trans (x₀.commutes r).symm
  refine ⟨⟨x₀, trivial⟩, fun c d h => ?_⟩
  rcases mul_eq_zero.1 (h x₀ trivial) with h1 | h1
  · exact .inl fun x _ => by rwa [hu x]
  · exact .inr fun x _ => by rwa [hu x]

theorem ps_facts (fd : FiniteDimensional ℚ_[l] E) (hC : C.CopIrr) {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {m : ℕ}
    (e : (A.R ⧸ I) ≃ₐ[OE E] MvPowerSeries (Fin m) (OE E)) :
    I.IsPrime ∧ (l : A.R) ∉ I ∧ quotientKrullDim A I = (m + 1 : ℕ) ∧ quotientKrullDim A (I ⊔ lam A) = m ∧ QuotientEllTorsionFree A I ∧
      IsGeometricallyIrreducibleSet A (V A I) ∧ ∀ y ∈ V A I, IharaAvoidanceHypotheses A I I m y := by
  have : IsDomain (MvPowerSeries (Fin m) (OE E)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (A.R ⧸ I) := Function.Injective.isDomain e.toRingEquiv.toRingHom e.toRingEquiv.injective
  have hP : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 this
  have hl : (l : A.R) ∉ I := fun h => by
    have h1 : e (Ideal.Quotient.mk I (l : A.R)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
    rw [map_natCast, map_natCast] at h1
    have h2 := congrArg MvPowerSeries.constantCoeff h1
    rw [map_natCast, map_zero] at h2
    exact LocalLiftingRing.l_ne (by simpa using congrArg Subtype.val h2)
  have hk : quotientKrullDim A I = (m + 1 : ℕ) := by
    unfold quotientKrullDim
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ca1.ringKrullDim_powerSeries_eq fd m]
  obtain ⟨e', _, _, _, h1, h2⟩ := C.norm l E A I fd hP hl
  have he : e' = m := by
    rw [hk] at h1
    have h3 : e' + 1 = m + 1 := by exact_mod_cast h1.symm
    omega
  subst he
  let f : A.R →ₐ[OE E] (th1.psC (integersCompleteLocal E fd) e').R := e.toAlgHom.comp (Ideal.Quotient.mkₐ (OE E) I)
  let f' : (th1.psC (integersCompleteLocal E fd) e').R →ₐ[OE E] A.R ⧸ I := e.symm.toAlgHom
  have hV : V A I = (fun x : Pt (th1.psC (integersCompleteLocal E fd) e') => x.comp f) '' Set.univ := by
    ext x
    refine ⟨fun hx => ⟨(Ideal.Quotient.liftₐ I x fun r hr => hx hr).comp f', trivial,
      AlgHom.ext fun r => by
        change Ideal.Quotient.liftₐ I x (fun r hr => hx hr) (e.symm (e (Ideal.Quotient.mk I r))) = x r
        rw [AlgEquiv.symm_apply_apply]; rfl⟩, ?_⟩
    rintro ⟨y, -, rfl⟩ r hr
    change y (e (Ideal.Quotient.mk I r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
    exact y.map_zero
  have hG : IsGeometricallyIrreducibleSet A (V A I) := by
    rw [hV]
    refine ca1.girr_image_comp _ ?_
    have := (hC l E Unit (fun _ => integersCompleteLocal E fd) e' _ _ _ (fun _ => Set.univ) fd
      (th1.cop_ps (integersCompleteLocal E fd) e') fun _ => girr_univ_integersCompleteLocal fd).1
    simpa using this
  exact ⟨hP, hl, hk, h2, fun r hr => (hP.mem_or_mem hr).resolve_left hl, hG,
    fun y hy => iharaAvoidance_self_of_kd_eq hP hG hy hk⟩

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial

namespace PolarisedDeformation.th3
variable {a : ℕ}

theorem rk_mul_left {A : Type} [CommRing A] {M : Matrix (Fin a) (Fin a) A} {r : ℕ}
    (Xm : Matrix (Fin a) (Fin a) A) (h : TameTaylorWilesSystems.RkLe M r) : TameTaylorWilesSystems.RkLe (Xm * M) r := by
  classical
  intro f g
  have e : (Xm * M).submatrix f g = Matrix.of fun i => ∑ k, Xm (f i) k • fun j => M k (g j) := by
    ext i j; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [e]
  refine ((Matrix.detRowAlternating (R := A) (n := Fin (r + 1))).toMultilinearMap.map_sum
    (fun i k => Xm (f i) k • fun j => M k (g j))).trans (Finset.sum_eq_zero fun κ _ => ?_)
  rw [MultilinearMap.map_smul_univ]
  have := h κ g
  exact (congrArg _ this).trans (smul_zero _)

theorem rk_tr {A : Type} [CommRing A] {M : Matrix (Fin a) (Fin a) A} {r : ℕ}
    (h : TameTaylorWilesSystems.RkLe M r) : TameTaylorWilesSystems.RkLe Mᵀ r := fun f g => by
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]; exact h g f

theorem rk_mul_right {A : Type} [CommRing A] {M : Matrix (Fin a) (Fin a) A} {r : ℕ}
    (Y : Matrix (Fin a) (Fin a) A) (h : TameTaylorWilesSystems.RkLe M r) : TameTaylorWilesSystems.RkLe (M * Y) r := by
  have := rk_tr (rk_mul_left Yᵀ (rk_tr h))
  rwa [← Matrix.transpose_mul, Matrix.transpose_transpose] at this

def cjA {K : Type} [Field K] (X : GL (Fin a) K) : Matrix (Fin a) (Fin a) K →ₐ[K] Matrix (Fin a) (Fin a) K where
  toFun M := X.val * M * X⁻¹.val
  map_one' := by simp
  map_mul' M N := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X⁻¹.val X.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  map_zero' := by simp
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem charpoly_conj_matrix {K : Type} [Field K] (X : GL (Fin a) K) (M : Matrix (Fin a) (Fin a) K) :
    (X.val * M * X⁻¹.val).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem jordanTypeEquations_conj {K : Type} [Field K] {s : ℕ} {n : Fin s → ℕ} {c : Fin s → K} (X : GL (Fin a) K)
    {M : Matrix (Fin a) (Fin a) K} (h : TameTaylorWilesSystems.JordanTypeEquations n c M) : TameTaylorWilesSystems.JordanTypeEquations n c (X.val * M * X⁻¹.val) := by
  refine ⟨(charpoly_conj_matrix X M).trans h.1, fun I => ?_⟩
  have e : aeval (X.val * M * X⁻¹.val) (∏ j ∈ I, (Polynomial.X - Polynomial.C (c j))) =
      X.val * aeval M (∏ j ∈ I, (Polynomial.X - Polynomial.C (c j))) * X⁻¹.val :=
    aeval_algHom_apply (cjA X) M _
  rw [e]
  exact rk_mul_right _ (rk_mul_left _ (h.2 I))

theorem exact_conj_matrix {l : ℕ} [Fact l.Prime] {s : ℕ} {n : Fin s → ℕ} (X : GL (Fin a) (Ql l))
    {M : Matrix (Fin a) (Fin a) (Ql l)} (h : TameTaylorWilesSystems.Exact n M) : TameTaylorWilesSystems.Exact n (X.val * M * X⁻¹.val) := by
  intro j hj
  obtain ⟨I, h1, h2⟩ := h j hj
  refine ⟨I, h1, ?_⟩
  have e : (X.val * M * X⁻¹.val - 1) ^ j = X.val * (M - 1) ^ j * X⁻¹.val := by
    have : X.val * M * X⁻¹.val - 1 = cjA X (M - 1) := by
      simp only [map_sub, map_one]; rfl
    rw [this, ← map_pow]; rfl
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 (X⁻¹).isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit)]
  exact h2

theorem aeval_mapM {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin a) (Fin a) R) (p : R[X]) : (aeval M p).map f = aeval (M.map f) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, ← hp, ← hq]; exact Matrix.map_add _ (map_add f) _ _
  | monomial n c =>
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial, ← RingHom.mapMatrix_apply, map_mul,
      map_pow, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mem_V_Jc_iff_jordanTypeEquations {A : CompleteNoetherianLocalAlgebra E} {s : ℕ} (n : Fin s → ℕ) (c : Fin s → OE E)
    (σ : Matrix (Fin a) (Fin a) A.R) (y : Pt A) :
    y ∈ V A (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c A σ) ↔ TameTaylorWilesSystems.JordanTypeEquations n (fun j => (c j : Ql l)) (σ.map y) := by
  have hc : ∀ j, (y : A.R →+* Ql l) (algebraMap (OE E) A.R (c j)) = (c j : Ql l) := fun j => y.commutes _
  have hp : ∀ I : Finset (Fin s), (∏ j ∈ I, (X - C (algebraMap (OE E) A.R (c j)))).map
      (y : A.R →+* Ql l) = ∏ j ∈ I, (X - C (c j : Ql l)) := fun I => by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hc]
  have hq : (σ.charpoly - ∏ j, (X - C (algebraMap (OE E) A.R (c j))) ^ n j).map (y : A.R →+* Ql l) =
      (σ.map y).charpoly - ∏ j, (X - C (c j : Ql l)) ^ n j := by
    simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hc]
    congr 1
    exact (Matrix.charpoly_map σ (y : A.R →+* Ql l)).symm
  have hm : ∀ (I : Finset (Fin s)) (f g : Fin (a - ∑ j ∈ I, n j + 1) → Fin a),
      y ((aeval σ (∏ j ∈ I, (X - C (algebraMap (OE E) A.R (c j))))).submatrix f g).det =
      ((aeval (σ.map y) (∏ j ∈ I, (X - C (c j : Ql l)))).submatrix f g).det := fun I f g => by
    rw [← hp]
    have := aeval_mapM (y : A.R →+* Ql l) σ (∏ j ∈ I, (X - C (algebraMap (OE E) A.R (c j))))
    simp only [AlgHom.coe_toRingHom] at this
    rw [← this]
    exact RingHom.map_det (y : A.R →+* Ql l) _
  show TameTaylorWilesSystems.TypeIdealOfEigenvalues n c A σ ≤ RingHom.ker y ↔ _
  rw [TameTaylorWilesSystems.TypeIdealOfEigenvalues, TameTaylorWilesSystems.tyI, Ideal.span_le, Set.union_subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨sub_eq_zero.1 (Polynomial.ext fun i => ?_), fun I f g => ?_⟩
    · rw [← hq, Polynomial.coeff_map, Polynomial.coeff_zero]
      exact RingHom.mem_ker.1 (h1 ⟨i, rfl⟩)
    · rw [← hm]; exact RingHom.mem_ker.1 (h2 ⟨I, f, g, rfl⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun r ⟨i, hi⟩ => ?_, fun r ⟨I, f, g, hr⟩ => ?_⟩
    · subst hi
      have := congrArg (Polynomial.coeff · i) hq
      simp only [Polynomial.coeff_map, h1, sub_self, Polynomial.coeff_zero] at this
      exact RingHom.mem_ker.2 this
    · subst hr; exact RingHom.mem_ker.2 ((hm I f g).trans (h2 I f g))

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {K : Fld} {P : Ideal Zb}

theorem mem_loc_of_mem_inertia₂ {g : G} (h : g ∈ Ine P ⊓ Gal K) : g ∈ loc K P :=
  ⟨Ideal.inertia_le_stabilizer P h.1, h.2⟩

theorem q_mod (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (h : loc K P ≤ Gal (cyc l)) : TameTaylorWilesSystems.residueFieldCard₃ K P ≡ 1 [MOD l] := by
  have : NumberField K := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have : NeZero (l : Qb) := ⟨by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb)
    (Polynomial.degree_cyclotomic_pos l Qb (Fact.out : l.Prime).pos).ne.symm
  have hz' : IsPrimitiveRoot z l := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ K P :=
    LocalLiftingRing.B.pow_fix hP hp hpP (LocalLiftingRing.B.cop_l hl hp hpP) hz'.pow_eq_one hφ.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (h (LocalLiftingRing.B.frob_loc hK hP hφ)) z (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero (Fact.out : l.Prime).ne_zero
  have hz1 : z ≠ 1 := fun e => by
    have := hz'.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 (this.1 e))
  have hq : 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ K P := by
    by_contra h0
    rw [Nat.lt_one_iff.1 (not_le.1 h0), pow_zero] at h1
    exact hz1 (h2.symm.trans h1)
  have h3 : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) = 1 := by
    have e : z ^ (TameTaylorWilesSystems.residueFieldCard₃ K P - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e
  exact ((Nat.modEq_iff_dvd' hq).2 (hz'.dvd_of_pow_eq_one _ h3)).symm

theorem sc_one {E : Cf l} {a : ℕ} (B : CompleteNoetherianLocalAlgebra E) (i j : Fin a) :
    Matrix.scalar (Fin a) (algebraMap (OE E) B.R 1) i j =
      algebraMap (OE E) B.R ((1 : Matrix (Fin a) (Fin a) (OE E)) i j) := by
  simp [Matrix.one_apply, apply_ite (algebraMap (OE E) B.R)]

theorem tame_univ (hTG : TameTaylorWilesSystems.T.TameGal) {E : Cf l} {a : ℕ} (hA : TameTaylorWilesSystems.Away l K P)
    (fd : FiniteDimensional ℚ_[l] E) {τ φ : G} (hτ : TameTaylorWilesSystems.GeneratesProLInertia l K P τ) (hφ : IsFrob K P φ)
    {ρb : Rep a (kl l)} (hO : Over E (loc K P) ρb) (h1 : ∀ g ∈ loc K P, ρb g = 1)
    {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep a R.R} (hU : IsUniv E (loc K P) ρb R ρ) :
    TameTaylorWilesSystems.IsUniversalTameLiftingPair (TameTaylorWilesSystems.residueFieldCard₃ K P) (1 : OE E) R (ρ φ).val (ρ τ).val := by
  have hφl : φ ∈ loc K P := LocalLiftingRing.B.frob_loc hA.1 hA.2.1 hφ
  have hτl : τ ∈ loc K P := mem_loc_of_mem_inertia₂ hτ.1
  have hun : Unram K P ρb := fun g hg => h1 g (mem_loc_of_mem_inertia₂ hg)
  obtain ⟨-, hT⟩ := hTG l a E K P hA fd
  have hT' := hT φ τ hφ hτ ρb 1 hO hun (by
    rw [h1 φ hφl, Units.val_one]; exact Matrix.map_one _ (map_zero _) (map_one _))
  obtain ⟨rel, hΦ, hσ, -⟩ := (hT' R).1 ρ hU.1
  refine ⟨⟨fun i j => by rw [sc_one]; exact hΦ i j, hσ, rel⟩, fun A Φ' σ' hP => ?_⟩
  obtain ⟨ρ', hl', e1, e2⟩ := (hT' A).2 Φ' σ' hP.rel (fun i j => by rw [← sc_one]; exact hP.hΦ i j)
    hP.hσ
  obtain ⟨f, hf, hu⟩ := hU.2 A ρ' hl'
  refine ⟨f, ⟨?_, ?_⟩, fun f' ⟨e1', e2'⟩ => hu f' ?_⟩
  · rw [← e1, ← hf φ hφl]; rfl
  · rw [← e2, ← hf τ hτl]; rfl
  · have hl2 := LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal A.R) hU.1 f' (fun r hr => LocalLiftingRing.A.map_max f' hr)
    exact ((hT' A).1 _ hl2).2.2.2 ρ' hl' (Units.ext (e1'.trans e1.symm))
      (Units.ext (e2'.trans e2.symm))

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem isLift_conjRep {H : Subgroup G} {ρb : Rep a (kl l)} {A : CompleteNoetherianLocalAlgebra E} {σ : Rep a A.R}
    (h : IsLift E H ρb (maximalIdeal A.R) σ) {β : GL (Fin a) A.R} (hβ : PolarisedDeformation.One A β) :
    IsLift E H ρb (maximalIdeal A.R) (cj β σ) := by
  refine ⟨fun x hx y hy => ?_, fun N => ?_, fun g hg => (LocalLiftingRing.A.red_iff A _ _).2 ?_⟩
  · simp only [cj, h.hom x hx y hy]; group
  · obtain ⟨U, hU, h1⟩ := h.cont N
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    have e : (cj β σ g).val - 1 = β.val * ((σ g).val - 1) * β⁻¹.val := by
      simp only [cj, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
    rw [e]
    simp only [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _
      (Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (h1 g hg hg' m k))
  · have h2 := (LocalLiftingRing.A.red_iff A (σ g) (ρb g)).1 (h.red g hg)
    have h3 := th1.one_iff.1 hβ
    simp only [cj, map_mul, map_inv, h2, h3, one_mul, inv_one, mul_one]

theorem push_cj' {A B : Type} [CommRing A] [CommRing B] {H : Subgroup G} {ρ : Rep a A} {r : Rep a A}
    {U : GL (Fin a) A} (f : A →+* B) (hc : ∀ g ∈ H, ρ g = cj U r g) {g : G} (hg : g ∈ H) :
    push f ρ g = cj (Matrix.GeneralLinearGroup.map f U) (push f r) g := by
  change Matrix.GeneralLinearGroup.map _ (ρ g) = _
  rw [hc g hg]; exact th1.push_conjRep _ _ _ g

theorem push_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (ρ : Rep a A) (x : G) : push (g.comp f) ρ x = push g (push f ρ) x := by
  ext i j; rfl

def PointsStableUnderConj (H : Subgroup G) (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Ix : Ideal Rv.R) : Prop :=
  ∀ x ∈ V Rv Ix, ∀ (x' : Pt Rv) (β : GL (Fin a) (Ql l)),
    (∀ g ∈ H, push (x' : Rv.R →+* Ql l) ρv g = cj β (push (x : Rv.R →+* Ql l) ρv) g) → x' ∈ V Rv Ix

theorem fin_nil (fd : FiniteDimensional ℚ_[l] E) (hF : C.CopFlat) {H : Subgroup G} {ρb : Rep a (kl l)}
    {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep a Rv.R} (hU : IsUniv E H ρb Rv ρv) {Ix : Ideal Rv.R} (hT : QuotientEllTorsionFree Rv Ix)
    (hS : PointsStableUnderConj H Rv ρv Ix) {B A : CompleteNoetherianLocalAlgebra E} (w : Rv.R →ₐ[OE E] B.R) (u : B.R →ₐ[OE E] A.R)
    {Z : Set (Pt B)} (hZ : ∀ y ∈ Z, y.comp w ∈ V Rv Ix) (hu : van B Z ≤ RingHom.ker u)
    (z : Rv.R →ₐ[OE E] A.R) (δ : GL (Fin a) A.R) (hδ : PolarisedDeformation.One A δ)
    (hz : ∀ g ∈ H, push (z : Rv.R →+* A.R) ρv g =
      cj δ (push ((u.comp w : Rv.R →ₐ[OE E] A.R) : Rv.R →+* A.R) ρv) g) :
    ∀ i ∈ Ix, IsNilpotent (z i) := by
  classical
  let e := (finProdFinEquiv : Fin a × Fin a ≃ Fin (a * a))
  let Cc := th1.psC Rv (a * a)
  let jC := th1.constPowerSeriesAlgHom Rv (a * a)
  let Xm : Matrix (Fin a) (Fin a) Cc.R := fun i j => MvPowerSeries.X (e (i, j))
  have hX : ∀ i j, Xm i j ∈ maximalIdeal Cc.R := fun i j => th1.X_max _
  have hrr : ∀ i j, LocalLiftingRing.A.rr Cc (Xm i j) = 0 := fun i j => by
    rw [← RingHom.mem_ker, LocalLiftingRing.A.ker_residueMap]; exact hX i j
  obtain ⟨U, hU1⟩ := LocalLiftingRing.A.GL_lift Cc (1 + Xm) 1 fun i j => by
    rw [Matrix.add_apply, map_add, hrr, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hUo : PolarisedDeformation.One Cc U := fun i j => by
    rw [hU1, add_sub_cancel_left]; exact hX i j
  have hl := isLift_conjRep (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal Cc.R) hU.1 jC fun r hr => LocalLiftingRing.A.map_max _ hr) hUo
  obtain ⟨c, hc, -⟩ := hU.2 Cc _ hl
  let J : Ideal Cc.R := Ix.map jC
  have hJT : QuotientEllTorsionFree Cc J := by
    have := hF l E Unit (fun _ => Rv) (a * a) Cc (fun _ => jC) MvPowerSeries.X (fun _ => Ix) fd
      (th1.cop_ps Rv (a * a)) fun _ => hT
    simpa [loI, J] using this
  have h3 : ∀ i ∈ Ix, c i ∈ J.radical := fun i hi => by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.2 fun p hp => ?_
    have hlp : (l : Cc.R) ∉ p := fun hl' => by
      obtain ⟨y, hy, hy'⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hl'
      exact hy (hJT y hy')
    refine ca1.van_le fd hp.1.1 hlp (fun x hx => (hp.1.2.trans hx : J ≤ _)) (ca1.mem_van.2 fun x hx => ?_)
    have hx0 : x.comp jC ∈ V Rv Ix := fun r hr => hx (Ideal.mem_map_of_mem jC hr)
    have := hS _ hx0 (x.comp c) (Matrix.GeneralLinearGroup.map (x : Cc.R →+* Ql l) U) fun g hg => by
      rw [AlgHom.comp_toRingHom, push_comp, push_cj' _ hc hg]
      rfl
    exact this hi
  obtain ⟨W, ⟨hW1, hW2⟩, -⟩ := (th1.cop_ps Rv (a * a)).up A (fun _ => u.comp w)
    (fun k => (δ.val - 1) (e.symm k).1 (e.symm k).2) fun k => hδ _ _
  have hWU : Matrix.GeneralLinearGroup.map (W : Cc.R →+* A.R) U = δ := Units.ext <| by
    ext i j
    change W (U.val i j) = δ.val i j
    rw [hU1, Matrix.add_apply, map_add]
    change W ((1 : Matrix (Fin a) (Fin a) Cc.R) i j) + W (MvPowerSeries.X (e (i, j))) = _
    rw [hW2, Equiv.symm_apply_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hWc : W.comp c = z := by
    obtain ⟨f, -, hf⟩ := hU.2 A (push (z : Rv.R →+* A.R) ρv)
      (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal A.R) hU.1 z fun r hr => LocalLiftingRing.A.map_max _ hr)
    refine (hf _ fun g hg => ?_).trans (hf _ fun g hg => rfl).symm
    rw [AlgHom.comp_toRingHom, push_comp, push_cj' _ hc hg, hWU, hz g hg]
    refine congrArg (fun r => cj δ r g) (funext fun g' => ?_)
    rw [← push_comp, ← AlgHom.comp_toRingHom, hW1 ()]
  have hJW : J ≤ RingHom.ker W := Ideal.map_le_iff_le_comap.2 fun r hr => by
    change W (jC r) = 0
    rw [← AlgHom.comp_apply, hW1 ()]
    exact hu (ca1.mem_van.2 fun y hy => hZ y hy hr)
  intro i hi
  obtain ⟨N, hN⟩ := h3 i hi
  refine ⟨N, ?_⟩
  rw [← hWc, AlgHom.comp_apply, ← map_pow]
  exact hJW hN

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem box_iso {K : Fld} {P : Ideal Zb} (t : At l K P) {σ σ' : Rep a (Ol l)}
    (hσ : IsRep (loc K P) σ) (hσ' : IsRep (loc K P) σ') (i : Iso (loc K P) (gen σ) (gen σ')) {h : ℕ}
    (hb : TameTaylorWilesSystems.Box a h K P σ) : TameTaylorWilesSystems.Box a h K P σ' := by
  have L := BreuilKisin.deformationRing_hypotheses_holds.L.res a l K K P σ σ' t t le_rfl hσ hσ' i
  obtain ⟨c, M, d, bd⟩ := hb
  exact ⟨L.1 c, M, L.2 M d, bd⟩

theorem S_iso {K : Fld} {D : Set (Ideal Zb)} {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb)
    (b : Bool) {P : Ideal Zb} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal) {σ σ' : Rep a (Ol l)}
    (hσ : IsRep (loc K P) σ) (hσ' : IsRep (loc K P) σ') (i : Iso (loc K P) (gen σ) (gen σ'))
    (h : Y.S K b P σ) : Y.S K b P σ' := by
  refine ⟨fun hl => box_iso ⟨hK, hP, hl⟩ hσ hσ' i (h.1 hl), fun hT => ?_⟩
  obtain ⟨X, hX⟩ := i
  rw [hX _ (mem_loc_of_mem_inertia₂ (hY.gen P hT).1), Units.val_mul, Units.val_mul]
  exact jordanTypeEquations_conj X (h.2 hT)

theorem cuts_of {K : Fld} {D : Set (Ideal Zb)} {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb)
    (b : Bool) {P : Ideal Zb} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal) {E : Cf l} {Rv : CompleteNoetherianLocalAlgebra E}
    {ρv : Rep a Rv.R} {J : Ideal Rv.R} (fd : FiniteDimensional ℚ_[l] E)
    (hU : IsLift E (loc K P) ρb (maximalIdeal Rv.R) ρv)
    (h : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → σ ∈ Lifts (loc K P) ρb →
      Y.S K b P σ → x ∈ V Rv J) : Cuts (loc K P) ρb Rv ρv (Y.S K b P) J := by
  intro σ γ y hS hL hy
  have r' := isRep_conjRep₂ hL.1 γ
  exact h y _ hy (((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E Rv y fd).2.2 a (loc K P) ρb ρv hU).2 _ hy)
    (S_iso hY b hK hP hL.1 r' (Iso.gen (iso_conjRep₂ γ σ)) hS)

open Classical in
structure LocalLiftingData₂ (K : Fld) (Y : TameTypeData l a) (P : Ideal Zb) (ρb : Rep a (kl l)) {E : Cf l} (Rv : CompleteNoetherianLocalAlgebra E)
    (ρv : Rep a Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ) : Prop where
  univ : IsUniv E (loc K P) ρb Rv ρv
  cutF : Cuts (loc K P) ρb Rv ρv (Y.S K false P) Jf
  cutT : Cuts (loc K P) ρb Rv ρv (Y.S K true P) Jt
  boxF : Box Rv Jf Ix e
  boxT : Box Rv Jt It e
  kdF : quotientKrullDim Rv (Ix ⊔ lam Rv) ≤ e
  kdT : quotientKrullDim Rv (It ⊔ lam Rv) ≤ e
  tf : QuotientEllTorsionFree Rv Ix
  stable_under_conj : PointsStableUnderConj (loc K P) Rv ρv Ix
  ptF : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → Y.S K false P σ → x ∈ V Rv Ix
  geometricallyIrreducible₂ : (V Rv Ix).Nonempty → IsGeometricallyIrreducibleSet Rv (V Rv Ix)
  ia : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → Y.S K true P σ →
    (P ∈ Y.T → TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) → IharaAvoidanceHypotheses Rv It Ix e x
  upper_bound₂ : e ≤ a ^ 2 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0
  ne : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → Y.S K true P σ → (V Rv Ix).Nonempty

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem prod_map {α β : Type} (s : Multiset α) (f : α → β) :
    (s.map f) ×ˢ (s.map f) = (s ×ˢ s).map (Prod.map f f) := by
  have : ∀ t : Multiset α, (t.map f) ×ˢ (s.map f) = (t ×ˢ s).map (Prod.map f f) := fun t => by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => simp [Multiset.cons_product, ih, Multiset.map_map]
  exact this s

theorem inv_map (μ : Fin a → ℕ) :
    PerfectRingCohomology.inv (Finset.univ.val.map fun i => (μ i : ℤ)) ≤ a * (a - 1) / 2 := by
  unfold PerfectRingCohomology.inv
  rw [prod_map, Multiset.filter_map, Multiset.card_map]
  refine le_trans (le_of_eq ?_) (inv_le a μ)
  rw [Finset.card_def, Finset.filter_val, ← Finset.univ_product_univ]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  simp

theorem fs_le {α : Type} (s : Set α) (c : ℕ) : ∑ᶠ τ ∈ s, c ≤ s.ncard * c := by
  by_cases hs : s.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card s hs]
  · by_cases hc : c = 0
    · simp [hc]
    · rw [finsum_mem_eq_zero_of_infinite]
      · exact Nat.zero_le _
      · simpa [Function.support_const hc] using hs

theorem dm_le_sq_add_deg_mul (k : Fld) (P : Ideal Zb) (μ : Fin a → ℕ) :
    PerfectRingCohomology.dm a k P (fun _ : Qb →+* Ql l => Finset.univ.val.map fun i => (μ i : ℤ)) ≤
      a ^ 2 + PerfectRingCohomology.deg l k P * (a * (a - 1) / 2) := by
  unfold PerfectRingCohomology.dm PerfectRingCohomology.deg
  refine Nat.add_le_add_left ((fs_le _ _).trans (Nat.mul_le_mul_left _ (inv_map μ))) _

theorem loc_L (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq)
    (hFL : ∀ (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep a (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep a R.R)
      (Z : Set (Pt R)), At l k P → Dec P ≤ Gal k → FiniteDimensional ℚ_[l] E →
      IsUniv E (loc k P) ρb R ρ →
      Z = {y : Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box a (a - 1) k P σ} →
      Z.Nonempty → IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin a → ℕ, (∀ i, μ i ≤ a - 1) ∧ ∀ σ ∈ Lifts (loc k P) ρb,
        TameTaylorWilesSystems.Box a (a - 1) k P σ → PadicHodge.D.dR a l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld} (fK : FiniteDimensional ℚ K)
    {D : Set (Ideal Zb)} {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hPY : P ∉ Y.T) (hdec : Dec P ≤ Gal K) (lar : Large E K P)
    (ov : Over E (loc K P) ρb) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ),
      LocalLiftingData₂ K Y P ρb Rv ρv Jf Jt Ix It e := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  have t : At l K P := ⟨fK, hP, hl⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData K P E ρb Rv ρv := ⟨t, fE, lar, u⟩
  obtain ⟨J, qJ, -⟩ := hBR a l K P E ρb Rv ρv (a - 1) sit
  have hSb : ∀ b σ, Y.S K b P σ ↔ TameTaylorWilesSystems.Box a (a - 1) K P σ := fun b σ =>
    ⟨fun h => h.1 hl, fun h => ⟨fun _ => h, fun h' => (hPY h').elim⟩⟩
  have hpt : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box a (a - 1) K P σ) := fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt Rv, ∃ σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ := fun x =>
    ((Q.a.ptInt l E Rv x fE).2.2 a _ ρb ρv u.1).1
  have hlift : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → σ ∈ Lifts (loc K P) ρb :=
    fun x σ hx => ((Q.a.ptInt l E Rv x fE).2.2 a _ ρb ρv u.1).2 σ hx
  have hV : V Rv (van Rv (V Rv J)) = V Rv J := V_van J
  have key : ∃ e : ℕ, quotientKrullDim Rv (van Rv (V Rv J) ⊔ lam Rv) ≤ e ∧
      e ≤ a ^ 2 + PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) ∧
      ((V Rv J).Nonempty → IsGeometricallyIrreducibleSet Rv (V Rv J) ∧ quotientKrullDim Rv (van Rv (V Rv J)) = (e + 1 : ℕ)) := by
    by_cases hZ : (V Rv J).Nonempty
    · have hZe : V Rv J = {y : Pt Rv | ∃ σ, IsPt (loc K P) ρv (y : Rv.R →+* Ql l) σ ∧
          TameTaylorWilesSystems.Box a (a - 1) K P σ} := by
        ext x; obtain ⟨σ, hσ⟩ := hex x
        exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', h1, h2⟩ => (hpt x σ' h1).2 h2⟩
      obtain ⟨hG, μ, hμ, hdR⟩ := hFL E K P ρb Rv ρv _ t hdec fE u hZe hZ
      have qD : IsQuot (loc K P) Rv ρv
          (PadicHodge.D.S K K P fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) (van Rv (V Rv J)) := by
        refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => ca1.mem_van.2 fun y hy =>
          eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact ca1.mem_van.1 hn y hy), quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
        change x ∈ V Rv (van Rv (V Rv J)) ↔ _
        rw [hV, hpt x σ hx]
        refine ⟨fun hb => ⟨hdR σ (hlift x σ hx) hb, hb.1⟩, fun hs => ⟨hs.2, _, hs.1, fun j _ z hz => ?_⟩⟩
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
        exact ⟨Nat.cast_nonneg _, by exact_mod_cast hμ i⟩
      have hPr : (van Rv (V Rv J)).IsPrime := ca1.van_prime hG
      exact ⟨_, (hDL a l K P E ρb Rv ρv _ _ sit qD).1, dm_le_sq_add_deg_mul K P μ, fun _ =>
        ⟨hG, hDE a l K P E ρb Rv ρv _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩⟩⟩
    · refine ⟨a ^ 2, ?_, Nat.le_add_right _ _, fun h => (hZ h).elim⟩
      have : van Rv (V Rv J) = ⊤ := by
        rw [Set.not_nonempty_iff_eq_empty.1 hZ]; simp [van]
      rw [this, top_sup_eq, ca1.kd_top_eq_bot]; exact bot_le
  obtain ⟨e, hk, hb, hne⟩ := key
  have hF : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → TameTaylorWilesSystems.Box a (a - 1) K P σ →
      x ∈ V Rv (van Rv (V Rv J)) := fun x σ hx hS => by rw [hV]; exact (hpt x σ hx).2 hS
  refine ⟨Rv, ρv, J, J, van Rv (V Rv J), van Rv (V Rv J), e, u,
    cuts_of hY false fK hP fE u.1 fun x σ hx _ hS => (hpt x σ hx).2 ((hSb _ _).1 hS),
    cuts_of hY true fK hP fE u.1 fun x σ hx _ hS => (hpt x σ hx).2 ((hSb _ _).1 hS),
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx),
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx), hk, hk, quotientEllTorsionFree_van _,
    fun x hx x' β hβ => ?_, fun x σ hx hS => hF x σ hx ((hSb _ _).1 hS),
    fun hn => by rw [hV] at hn ⊢; exact (hne hn).1, fun x σ hx hS _ => ?_, by rw [if_pos hl]; exact hb,
    fun x σ hx hS => ⟨x, hF x σ hx ((hSb _ _).1 hS)⟩⟩
  · rw [hV] at hx
    obtain ⟨σ, hσ⟩ := hex x
    obtain ⟨σ', hσ'⟩ := hex x'
    refine hF x' σ' hσ' (box_iso t (hlift x σ hσ).1 (hlift x' σ' hσ').1 ⟨β, fun g hg => ?_⟩
      ((hpt x σ hσ).1 hx))
    rw [← hσ' g hg, hβ g hg, cj, hσ g hg]
  · have hx' := hF x σ hx ((hSb _ _).1 hS)
    have hn := hne ⟨x, hV ▸ hx'⟩
    have hG : IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv J))) := by rw [hV]; exact hn.1
    exact iharaAvoidance_self_of_kd_eq (ca1.van_prime hn.1) hG hx' hn.2

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem loc_D (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hC : C.CopIrr) {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K k' : Fld}
    (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {Y : TameTypeData l a}
    {ρb : Rep a (kl l)} (ov : Over E (loc K P) ρb) (ha : 0 < a) {X : GL (Fin a) (kl l)}
    {ψ : Fin a → G → (kl l)ˣ} (s1 : K ≤ k') (s2 : FiniteDimensional ℚ k')
    (s3 : ∀ g ∈ loc K P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P)
    (s4 : (loc k' P).relIndex (loc K P) = a) (s5 : ∀ g ∈ loc k' P, cj X ρb g = TensorProductLifting.dg ψ g)
    (s6 : ∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g)
    (s7 : ∀ i j, ∃ g ∈ loc K P, (cj X ρb g).val i j ≠ 0) (hX : ∀ i j, X.val i j ∈ (rs E).range)
    (hq : ¬ TameTaylorWilesSystems.residueFieldCard₃ k' P ≡ 1 [MOD l]) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R), LocalLiftingData₂ K Y P ρb Rv ρv ⊥ ⊥ ⊥ ⊥ (a ^ 2) ∧ (V Rv ⊥).Nonempty := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  have w := hRw l a E K k' P ρb X ψ Rv ρv ⟨fK, hP, hl⟩ fE s1 s2 ha s3 s4 hX s5 s6 s7 u
  obtain ⟨e₀⟩ := w.2.2.2.2.1 hq
  let q : (Rv.R ⧸ (⊥ : Ideal Rv.R)) ≃ₐ[OE E] Rv.R :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.quotientBot Rv.R) fun o => RingEquiv.quotientBot_mk _
  obtain ⟨-, -, -, -, -, hG, hIA⟩ := ps_facts fE hC (q.trans e₀)
  have hV : ∀ x : Pt Rv, x ∈ V Rv ⊥ := fun x r hr => by
    rw [Ideal.mem_bot.1 hr]; exact map_zero _
  have hB : ∀ e, Box Rv ⊥ ⊥ e := fun _ _ _ _ _ => .inl bot_le
  have hk : quotientKrullDim Rv (⊥ ⊔ lam Rv) ≤ (a ^ 2 : ℕ) := by rw [bot_sup_eq]; exact w.2.1
  exact ⟨Rv, ρv, ⟨u, fun _ _ y _ _ _ => hV y, fun _ _ y _ _ _ => hV y, hB _, hB _, hk, hk, w.2.2.1,
    fun _ _ x' _ _ => hV x', fun x _ _ _ => hV x, fun _ => hG, fun x _ _ _ _ => hIA x (hV x),
    Nat.le_add_right _ _, fun x _ _ _ => ⟨x, hV x⟩⟩, hG.1⟩

end PolarisedDeformation.th3
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem loc_Y (hTG : TameTaylorWilesSystems.T.TameGal) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance)
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) {K : Fld} (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hT : P ∈ Y.T) (hla : a < l) (ov : Over E (loc K P) ρb)
    (c : Fin (Y.s P) → OE E) (hc : ∀ j, (c j : Ql l) = Y.c P j) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt Ix It : Ideal Rv.R), LocalLiftingData₂ K Y P ρb Rv ρv Jf Jt Ix It (a ^ 2) := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have : NumberField K := ⟨⟩
  obtain ⟨Rv, ρv, u⟩ := Q.a.univEx l a E (loc K P) ρb fE (Q.good fK hP) ov
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob K P
  have hτ := hY.gen P hT
  have hτl : Y.τ P ∈ loc K P := mem_loc_of_mem_inertia₂ hτ.1
  have tu := tame_univ hTG ⟨fK, hP, hl⟩ fE hτ hφ ov (hY.triv P hT) u
  have ts : TameTaylorWilesSystems.TameRingHypotheses (TameTaylorWilesSystems.residueFieldCard₃ K P) (1 : OE E) (Y.n P) Rv (ρv φ).val (ρv (Y.τ P)).val :=
    ⟨fE, hla, q_mod fK hP hl (hY.q P hT), isUnit_one, hY.sum P hT, tu⟩
  have rc : TameTaylorWilesSystems.IsRegularTameRootsOfUnity (TameTaylorWilesSystems.residueFieldCard₃ K P) c := ⟨fun j j' e => hY.inj P hT (by rw [← hc, ← hc, e]),
    fun j => ⟨Subtype.ext (by rw [SubmonoidClass.coe_pow, hc]; exact (hY.root P hT j).1),
      LocalLiftingRing.mem_lam.2 (by rw [AddSubgroupClass.coe_sub, hc, OneMemClass.coe_one]; exact (hY.root P hT j).2)⟩⟩
  set σ := (ρv (Y.τ P)).val
  set n := Y.n P
  have hm : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → σ.map x = (gen σ' (Y.τ P)).val :=
    fun x σ' hx => congrArg Units.val (hx _ hτl)
  have h1 : (fun j => ((1 : OE E) : Ql l)) = fun (_ : Fin (Y.s P)) => (1 : Ql l) := by
    funext j; exact OneMemClass.coe_one _
  have hcc : (fun j => (c j : Ql l)) = Y.c P := funext hc
  have hV : V Rv (van Rv (V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ))) = V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) := V_van _
  have hkc := hTD l a (Y.s P) _ E 1 n Rv _ σ ts c fun j => (rc.2 j).2
  have hk1 := hTD l a (Y.s P) _ E 1 n Rv _ σ ts (fun _ => 1) fun j => by simp
  obtain ⟨hG, -⟩ := hChi l a (Y.s P) _ E 1 n Rv _ σ ts c rc
  have hF : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K false P σ' →
      x ∈ V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ) := fun x σ' hx hS => by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, hcc]; exact hS.2 hT
  have hTr : ∀ (x : Pt Rv) σ', IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ' → Y.S K true P σ' →
      x ∈ V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) := fun x σ' hx hS => by
    rw [mem_V_Jc_iff_jordanTypeEquations, hm x σ' hx, h1]; exact hS.2 hT
  refine ⟨Rv, ρv, TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ, TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, van Rv (V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)),
    TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ, u, cuts_of hY false fK hP fE u.1 fun x σ' hx _ hS => hF x σ' hx hS,
    cuts_of hY true fK hP fE u.1 fun x σ' hx _ hS => hTr x σ' hx hS,
    fun 𝔮 hq hJ hl' => .inl (ca1.van_le fE hq hl' fun x hx => hJ.trans hx),
    fun _ _ hJ _ => .inl hJ,
    (ca1.quotientKrullDim_antitone (sup_le_sup_right (ca1.le_van le_rfl) _)).trans hkc, hk1, quotientEllTorsionFree_van _,
    fun x hx x' β hβ => ?_, fun x σ' hx hS => (show x ∈ V Rv (van Rv (V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ))) by rw [hV]; exact hF x σ' hx hS),
    fun _ => (show IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)))) by rw [hV]; exact hG),
    fun x σ' hx hS hE => hIA l a (Y.s P) _ E 1 n Rv _ σ ts c rc x (hTr x σ' hx hS)
      (by rw [hm x σ' hx]; exact hE hT), Nat.le_add_right _ _,
    fun _ _ _ _ => (show (V Rv (van Rv (V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n c Rv σ)))).Nonempty by rw [hV]; exact hG.1)⟩
  rw [hV] at hx ⊢
  rw [mem_V_Jc_iff_jordanTypeEquations] at hx ⊢
  have e := congrArg Units.val (hβ _ hτl)
  change σ.map x' = (β * Matrix.GeneralLinearGroup.map (x : Rv.R →+* Ql l) (ρv (Y.τ P)) * β⁻¹).val at e
  rw [e, Units.val_mul, Units.val_mul]
  exact jordanTypeEquations_conj β hx

end PolarisedDeformation.th3
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem union_isSplitPlaceSetAwayFromEll {K : Fld} {D U : Set (Ideal Zb)} (h1 : IsSplitPlaceSetAwayFromEll l K D) (h2 : IsSplitPlaceSetAwayFromEll l K U) : IsSplitPlaceSetAwayFromEll l K (D ∪ U) := by
  obtain ⟨B₁, hB₁⟩ := h1.fin
  obtain ⟨B₂, hB₂⟩ := h2.fin
  refine ⟨fun P hP => hP.elim (h1.max P) (h2.max P), fun P hP => hP.elim (h1.spl P) (h2.spl P),
    fun P hP => hP.elim (h1.ne P) (h2.ne P), ⟨B₁ ∪ B₂, fun P hP => ?_⟩, fun P hP g hg => ?_⟩
  · rcases hP with hP | hP
    · exact fun h => hB₁ P hP fun p hp => h p (Finset.mem_union_left _ hp)
    · exact fun h => hB₂ P hP fun p hp => h p (Finset.mem_union_right _ hp)
  · exact hP.elim (fun h => .inl (h1.inv P h g hg)) fun h => .inr (h2.inv P h g hg)

theorem T_U {K : Fld} {Y : TameTypeData l a} {P : Ideal Zb} (h : P ∈ Y.T) : P ∈ Y.U K :=
  fun ho => ho P h ⟨1, one_mem _, (one_smul _ _).symm⟩

theorem residue_range_mono_coeff {E E' : Cf l} (h : E ≤ E') : (rs E).range ≤ (rs E').range := by
  rintro z ⟨o, rfl⟩
  exact ⟨⟨o.1, h o.2.1, o.2.2⟩, rfl⟩

theorem exists_finiteDimensional_ge_mem (E₀ : Cf l) (h₀ : FiniteDimensional ℚ_[l] E₀) (s : Finset (Ql l)) :
    ∃ E : Cf l, E₀ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ ∀ z ∈ s, z ∈ E := by
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (s : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact ⟨E₀ ⊔ IntermediateField.adjoin ℚ_[l] (s : Set (Ql l)), le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, fun z hz =>
      le_sup_right (a := E₀) (IntermediateField.subset_adjoin _ _ hz)⟩

theorem exists_adequate_large_coeffField {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {R' : Rep a (Ol l)}
    {D U : Set (Ideal Zb)} (hk : Known K ι π' R' D) (hB : Big K (red R')) (hU : IsSplitPlaceSetAwayFromEll l K U)
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T (D ∪ U))
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∪ U ∨ (l : Zb) ∈ P)) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) (Xs : Ideal Zb → GL (Fin a) (kl l)) :
    ∃ E₁ : Cf l, E₀ ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E →
      FiniteDimensional ℚ_[l] E → Res (kp K) K T E (red R') ∧ IsAdequateWithEigenvalues K E (red R') ∧
      (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) ∧ ∀ P ∈ T, ∀ i j, (Xs P).val i j ∈ (rs E).range := by
  classical
  have fdK : FiniteDimensional ℚ K := hk.fd.1.fd
  have rep : IsRep (Gal K) R' := hk.att.1
  have hom := rep.1.red
  have sm := th2.sm_red_of_isRep rep
  have img := th2.fin_img fdK hom sm
  let s : Set (kl l) := (⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})) ∪
    ⋃ P ∈ (T : Set (Ideal Zb)), Set.range (fun p : Fin a × Fin a => (Xs P).val p.1 p.2)
  have hs : s.Finite := (img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)).union
    (T.finite_toSet.biUnion fun P _ => Set.finite_range _)
  obtain ⟨E₁, le, fE, lar, sub⟩ := th2.exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  refine ⟨E₁, le, fE, fun E hE fE' => ?_⟩
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => residue_range_mono_coeff hE (RingHom.mem_range.2 (sub h))
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Or.inl (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩))
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Or.inl (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩))
  refine ⟨⟨hk.fd.1, hk.odd, fE', hT, hne, fun P hP hO => ((hC P hP).1 hO).2,
    fun P hP => ?_, ⟨hom, sm, ent⟩, th2.pol_red E hk.pol, fun P hP hO _ g hg => ?_, hk.irr⟩,
    ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl j hj x hx => hE (lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩)) j hj x hx), fun P hP i j =>
      mem _ (Or.inr (Set.mem_iUnion₂.2 ⟨P, hP, ⟨(i, j), rfl⟩⟩))⟩
  · rcases (hTm P hP).2 with (h | h) | h
    · exact hk.dv.spl P h
    · exact hU.spl P h
    · exact hk.ell P (hTm P hP).1 h
  · have := hk.unr P hP (fun h => ((hC P hP).1 hO).1 (.inl h)) ((hC P hP).1 hO).2 g hg
    simp [red, this]

end PolarisedDeformation.th3
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

def FLi (l a : ℕ) [Fact l.Prime] : Prop := ∀ (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep a (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep a R.R) (Z : Set (Pt R)), At l k P → Dec P ≤ Gal k → FiniteDimensional ℚ_[l] E →
  IsUniv E (loc k P) ρb R ρ →
  Z = {y : Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box a (a - 1) k P σ} →
  Z.Nonempty → IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin a → ℕ, (∀ i, μ i ≤ a - 1) ∧ ∀ σ ∈ Lifts (loc k P) ρb,
    TameTaylorWilesSystems.Box a (a - 1) k P σ → PadicHodge.D.dR a l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ)

def ShD (K : Fld) (P : Ideal Zb) (ρb : Rep a (kl l)) (k' : Fld) (X : GL (Fin a) (kl l))
    (ψ : Fin a → G → (kl l)ˣ) : Prop :=
  K ≤ k' ∧ FiniteDimensional ℚ k' ∧ (∀ g ∈ loc K P, ∀ h ∈ loc k' P, g * h * g⁻¹ ∈ loc k' P) ∧
    (loc k' P).relIndex (loc K P) = a ∧ (∀ g ∈ loc k' P, cj X ρb g = TensorProductLifting.dg ψ g) ∧
    (∀ i j, i ≠ j → ∃ g ∈ Ine P ⊓ Gal k', ψ i g ≠ ψ j g) ∧
    (∀ i j, ∃ g ∈ loc K P, (cj X ρb g).val i j ≠ 0) ∧ ¬ TameTaylorWilesSystems.residueFieldCard₃ k' P ≡ 1 [MOD l]

theorem local_deformation_data_all_places (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hC : C.CopIrr) (hTG : TameTaylorWilesSystems.T.TameGal) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension)
    (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq)
    (hFL : FLi l a) {K : Fld} (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)} {Y : TameTypeData l a}
    {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb) (hla : a < l) (ha : 0 < a)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hYT : Y.T ⊆ T)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∪ Y.U K ∨ (l : Zb) ∈ P))
    (sh : Ideal Zb → Fld) (Xs : Ideal Zb → GL (Fin a) (kl l)) (ψs : Ideal Zb → Fin a → G → (kl l)ˣ)
    (hsh : ∀ P ∈ D, ShD K P ρb (sh P) (Xs P) (ψs P))
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) (ov : Over E (Gal K) ρb)
    (lar : ∀ P ∈ T, (l : Zb) ∈ P → Large E K P) (hX : ∀ P ∈ T, ∀ i j, (Xs P).val i j ∈ (rs E).range)
    (hc : ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E) (P : T) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ),
      LocalLiftingData₂ K Y P.1 ρb Rv ρv Jf Jt Ix It e ∧
        (((l : Zb) ∈ P.1 ∨ P.1 ∈ Y.T) ∨ (Ix = ⊥ ∧ (V Rv Ix).Nonempty)) := by
  obtain ⟨P, hP⟩ := P
  have hle : loc K P ≤ Gal K := inf_le_right
  have ovP : Over E (loc K P) ρb := ⟨ov.1.mono hle, let ⟨N, f, s⟩ := ov.2.1;
    ⟨N, f, fun g hg => s g (hle hg)⟩, fun g hg => ov.2.2 g (hle hg)⟩
  have hM := (hTm P hP).1
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨Rv, ρv, Jf, Jt, Ix, It, e, h⟩ := loc_L hBR hDL hDE hFL fE fK hY hM hl
      (fun h => hY.dv.ne P (T_U h) hl) (hdec P hM hl) (lar P hP hl) ovP
    exact ⟨Rv, ρv, Jf, Jt, Ix, It, e, h, .inl (.inl hl)⟩
  by_cases hYP : P ∈ Y.T
  · refine ⟨_, _, _, _, _, _, _, (loc_Y hTG hTD hChi hIA fE fK hY hM hl hYP hla ovP
      (fun j => ⟨Y.c P j, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hc P hYP j, ?_⟩⟩) fun j => rfl).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec, .inl (.inr hYP)⟩
    have h1 := (hY.root P hYP j).2
    calc ‖Y.c P j‖ = ‖(Y.c P j - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖Y.c P j - 1‖ ‖(1 : Ql l)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le h1.le (by rw [norm_one])
  have hD : P ∈ D := by
    rcases (hTm P hP).2 with (h | h) | h
    · exact h
    · exfalso
      have : ¬ GreenbergWilesCohomology.Out (kp K) Y.T P := h
      simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
      obtain ⟨P', hP', hs⟩ := this
      exact hYP (hT.2 P' (hYT hP') P hP hs ▸ hP')
    · exact (hl h).elim
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, hq⟩ := hsh P hD
  obtain ⟨Rv, ρv, h, hn⟩ := loc_D hRw hC fE fK hM hl (Y := Y) ovP ha s1 s2 s3 s4 s5 s6 s7 (hX P hP) hq
  exact ⟨Rv, ρv, _, _, _, _, _, h, .inr ⟨rfl, hn⟩⟩

end PolarisedDeformation.th3
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l}

theorem coreA (fd : FiniteDimensional ℚ_[l] E) (hCI : C.CopIrr) (hCF : C.CopFlat) {K : Fld}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} {T : Finset (Ideal Zb)} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep a (Rv P).R} {Jf Jt Ix It : ∀ P, Ideal (Rv P).R} {e : T → ℕ}
    (hLD : ∀ P : T, LocalLiftingData₂ K Y P.1 ρb (Rv P) (ρv P) (Jf P) (Jt P) (Ix P) (It P) (e P))
    {g h d : ℕ} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ P, (Rv P).R →ₐ[OE E] R.R} {x : Fin g → R.R}
    {φ : PS E h →ₐ[OE E] R.R} {ψ : Bool → R.R →+* Matrix (Fin d) (Fin d) (PS E h)}
    (hcop : IsCop Rv g R f x) (hh : g + ∑ P, e P ≤ h) (hM : ∀ b, Mod R h d φ (ψ b))
    (hJf : loI f Jf ≤ RingHom.ker (ψ false)) (hJt : loI f Jt ≤ RingHom.ker (ψ true))
    (hcong : ∀ r i j, ψ true r i j - ψ false r i j ∈ maximalIdealExtension E (PS E h))
    {σ : Rep a (Ol l)} {y : Pt R}
    (hy : ∀ P : T, IsPt (loc K P.1) (ρv P) ((y.comp (f P) : (Rv P).R →ₐ[OE E] Ql l) : (Rv P).R →+* Ql l) σ)
    (b : Bool) (hS : ∀ P : T, Y.S K b P.1 σ)
    (hE : b = true → ∀ P : T, P.1 ∈ Y.T → TameTaylorWilesSystems.Exact (Y.n P.1) (gen σ (Y.τ P.1)).val) :
    y ∈ V R (RingHom.ker (ψ b)) := by
  have hne : ∀ P, (V (Rv P) (Ix P)).Nonempty := fun P => by
    cases b
    · exact ⟨_, (hLD P).ptF _ σ (hy P) (hS P)⟩
    · exact (hLD P).ne _ σ (hy P) (hS P)
  obtain ⟨c1, c2⟩ := C.suppL2 hCI hCF l E T Rv g R f x h d φ (ψ false) Jf Ix e fd hcop (hM false) hh hJf
    (fun P => (hLD P).boxF) fun P => ⟨(hLD P).kdF, (hLD P).tf, (hLD P).geometricallyIrreducible₂ (hne P)⟩
  cases b
  · intro r hr
    obtain ⟨n, hn⟩ := c1 hr
    have := ca1.mem_V.2 (fun P => (hLD P).ptF _ σ (hy P) (hS P)) hn
    rw [RingHom.mem_ker, map_pow] at this
    exact eq_zero_of_pow_eq_zero this
  · exact c2 (ψ true) Jt It (hM true) hJt (fun P => (hLD P).boxT) (fun P => (hLD P).kdT) hcong y
      fun P => (hLD P).ia _ σ (hy P) (hS P) (hE rfl P)

theorem isIntegral_of_isNilpotent_image (fd : FiniteDimensional ℚ_[l] E) (hCI : C.CopIrr) (hCF : C.CopFlat) {K : Fld}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} {T : Finset (Ideal Zb)} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep a (Rv P).R} {Jf Jt Ix It : ∀ P, Ideal (Rv P).R} {e : T → ℕ}
    (hLD : ∀ P : T, LocalLiftingData₂ K Y P.1 ρb (Rv P) (ρv P) (Jf P) (Jt P) (Ix P) (It P) (e P))
    {g h d : ℕ} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ P, (Rv P).R →ₐ[OE E] R.R} {x : Fin g → R.R}
    {φ : PS E h →ₐ[OE E] R.R} {ψ : R.R →+* Matrix (Fin d) (Fin d) (PS E h)}
    (hcop : IsCop Rv g R f x) (hh : g + ∑ P, e P ≤ h) (hM : Mod R h d φ ψ)
    (hJf : loI f Jf ≤ RingHom.ker ψ) (hne : ∀ P, (V (Rv P) (Ix P)).Nonempty)
    {A : CompleteNoetherianLocalAlgebra E} (z : R.R →ₐ[OE E] A.R) (hzφ : ∀ i, z (φ (MvPowerSeries.X i)) = 0)
    (hnil : ∀ P : T, ∀ i ∈ Ix P, IsNilpotent (z (f P i))) (r : R.R) : IsIntegral (OE E) (z r) := by
  have c1 := (C.suppL2 hCI hCF l E T Rv g R f x h d φ ψ Jf Ix e fd hcop hM hh hJf
    (fun P => (hLD P).boxF) fun P => ⟨(hLD P).kdF, (hLD P).tf, (hLD P).geometricallyIrreducible₂ (hne P)⟩).1
  set Q := (nilradical A.R).comap (z : R.R →+* A.R)
  have hQr : Q.IsRadical := (Ideal.radical_isRadical ⊥).comap _
  have hQ : loI f Ix ≤ Q := ca1.loI_le_iff_le_comap.2 fun P i hi => (mem_nilradical.2 (hnil P i hi) :)
  have h1 : RingHom.ker ψ ≤ Q.radical := c1.trans (Ideal.radical_mono hQ)
  have hsp : Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)) ≤ Q :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
      change z _ ∈ nilradical A.R
      rw [hzφ]; exact zero_mem _)
  have hfin := (C.supp l E R h d φ ψ fd hM).2.2.2 Q h1
  obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := OE E)
    (Ideal.Quotient.mk (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))) r)
  have h2 : Polynomial.aeval r p ∈ Q := by
    have : Ideal.Quotient.mk (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)))
        (Polynomial.aeval r p) = 0 := by
      have e := Polynomial.aeval_algHom_apply
        (Ideal.Quotient.mkₐ (OE E) (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)))) r p
      rw [Ideal.Quotient.mkₐ_eq_mk] at e
      rw [← e]; exact hp0
    exact sup_le le_rfl hsp (Ideal.Quotient.eq_zero_iff_mem.1 this)
  obtain ⟨k, hk⟩ := mem_nilradical.1 (show z (Polynomial.aeval r p) ∈ nilradical A.R from h2)
  refine ⟨p ^ k, hp.pow k, ?_⟩
  rw [← Polynomial.aeval_def, map_pow, Polynomial.aeval_algHom_apply]
  exact hk

end PolarisedDeformation.th3
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l}

theorem lift_iso {H : Subgroup G} {R R' : Rep a (Ol l)} (h : Iso H (red R) (red R')) :
    ∃ γ : GL (Fin a) (Ol l), ∀ g ∈ H, red (cj γ R) g = red R' g := by
  obtain ⟨X, hX⟩ := h
  choose m hm using fun i j => IsLocalRing.residue_surjective (X.val i j)
  have hmX : (Matrix.of m).map (residue (Ol l)) = X.val := by ext i j; exact hm i j
  have hdet : IsUnit (Matrix.of m).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    change ((Matrix.of m).map (residue (Ol l))).det ≠ 0
    rw [hmX]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
  let γ : GL (Fin a) (Ol l) := ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit
  have hγ : Matrix.GeneralLinearGroup.map (residue (Ol l)) γ = X := Units.ext hmX
  refine ⟨γ, fun g hg => ?_⟩
  simp only [red, cj, map_mul, map_inv, hγ]
  exact (hX g hg).symm

theorem trace_gen_conjRep_eq (γ : GL (Fin a) (Ol l)) (R : Rep a (Ol l)) (x : G) :
    (gen (cj γ R) x).val.trace = (gen R x).val.trace := by
  simp only [gen, cj, map_mul, map_inv, Units.val_mul]
  exact Matrix.trace_units_conj _ _

theorem gpt_cj_of_red_eq {K : Fld} {T : Finset (Ideal Zb)} {D : Set (Ideal Zb)} {R R' : Rep a (Ol l)}
    (hT : Tgt K R R' D) (hC : Cov l K T D) {γ : GL (Fin a) (Ol l)}
    (hγ : ∀ g ∈ Gal K, red (cj γ R) g = red R' g) :
    GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) (cj γ R) := by
  refine ⟨⟨isRep_conjRep₂ hT.rep γ, hγ⟩, fun s hs hsL g hg => ?_, fun P hP hO _ g hg => ?_⟩
  · rw [trace_gen_conjRep_eq, trace_gen_conjRep_eq]; exact hT.pol s hs hsL g hg
  · have := hT.unr P hP ((hC P hP).1 hO).1 ((hC P hP).1 hO).2 g hg
    simp [cj, this]

theorem nil_at (fd : FiniteDimensional ℚ_[l] E) (hCF : C.CopFlat) {H : Subgroup G}
    {ρb : Rep a (kl l)} {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep a Rv.R} (hU : IsUniv E H ρb Rv ρv) {Ix : Ideal Rv.R}
    (hT : QuotientEllTorsionFree Rv Ix) (hS : PointsStableUnderConj H Rv ρv Ix) {S : Rep a (Ol l) → Prop}
    (hpt : ∀ (x : Pt Rv) σ, IsPt H ρv (x : Rv.R →+* Ql l) σ → S σ → x ∈ V Rv Ix)
    {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R} (hL : Lim H ρb A r S) (z' : Rv.R →ₐ[OE E] A.R)
    {γ : GL (Fin a) A.R} (hγ : PolarisedDeformation.One A γ) (hz : ∀ g ∈ H, push (z' : Rv.R →+* A.R) ρv g = cj γ r g) :
    ∀ i ∈ Ix, IsNilpotent (z' i) := by
  obtain ⟨B, σ, u, γ₁, Z, hσ, hγ₁, hu, hvan, hZ⟩ := hL
  obtain ⟨w, hw, -⟩ := hU.2 B σ hσ
  have hZ' : ∀ y ∈ Z, y.comp w ∈ V Rv Ix := fun y hy => by
    obtain ⟨σ', h1⟩ := ((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E B y fd).2.2 a H ρb σ hσ).1
    refine hpt _ σ' (fun g hg => ?_) (hZ y hy σ' h1)
    rw [AlgHom.comp_toRingHom, push_comp]
    change Matrix.GeneralLinearGroup.map _ (push _ ρv g) = _
    rw [hw g hg]; exact h1 g hg
  refine fin_nil fd hCF hU hT hS w u hZ' hvan z' (γ * γ₁⁻¹) (th1.CongruentToOne.mul hγ (th1.CongruentToOne.inv hγ₁))
    fun g hg => ?_
  have e1 : push ((u.comp w : Rv.R →ₐ[OE E] A.R) : Rv.R →+* A.R) ρv g = cj γ₁ r g := by
    rw [AlgHom.comp_toRingHom, push_comp]
    change Matrix.GeneralLinearGroup.map _ (push _ ρv g) = _
    rw [hw g hg]; exact hu g hg
  rw [hz g hg, cj, cj, e1, cj]
  group

open Classical in
theorem sum_e {K : Fld} (hK : FiniteDimensional ℚ K) {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T)
    (hs : ∀ P ∈ T, (l : Zb) ∈ P → Spl K P) (e : T → ℕ)
    (he : ∀ P : T, e P ≤ a ^ 2 + if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) :
    ∑ P, e P ≤ a ^ 2 * T.card + Module.finrank ℚ (kp K) * (a * (a - 1) / 2) := by
  classical
  calc ∑ P, e P ≤ ∑ P : T, (a ^ 2 + if (l : Zb) ∈ P.1 then PerfectRingCohomology.deg l K P.1 * (a * (a - 1) / 2) else 0) :=
        Finset.sum_le_sum fun P _ => he P
    _ = ∑ P ∈ T, (a ^ 2 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0) :=
        Finset.sum_coe_sort T fun P => a ^ 2 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l K P * (a * (a - 1) / 2) else 0
    _ = a ^ 2 * T.card + (∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P) * (a * (a - 1) / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.sum_filter,
          Finset.sum_mul]
    _ ≤ _ := by
        gcongr
        exact th2.degSum hK hT hs

end PolarisedDeformation.th3
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {E : Cf l}

theorem lim_empty (fd : FiniteDimensional ℚ_[l] E) {H : Subgroup G} {ρb : Rep a (kl l)} {Rv : CompleteNoetherianLocalAlgebra E}
    {ρv : Rep a Rv.R} (hU : IsUniv E H ρb Rv ρv) {Ix : Ideal Rv.R} {S : Rep a (Ol l) → Prop}
    (hpt : ∀ (x : Pt Rv) σ, IsPt H ρv (x : Rv.R →+* Ql l) σ → S σ → x ∈ V Rv Ix)
    (h0 : ¬ (V Rv Ix).Nonempty) {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R} (hL : Lim H ρb A r S) :
    Subsingleton A.R := by
  obtain ⟨B, σ, u, γ₁, Z, hσ, -, -, hvan, hZ⟩ := hL
  obtain ⟨w, hw, -⟩ := hU.2 B σ hσ
  have hZe : Z = ∅ := Set.eq_empty_of_forall_notMem fun y hy => h0 ⟨y.comp w, by
    obtain ⟨σ', h1⟩ := ((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E B y fd).2.2 a H ρb σ hσ).1
    refine hpt _ σ' (fun g hg => ?_) (hZ y hy σ' h1)
    rw [AlgHom.comp_toRingHom, push_comp]
    change Matrix.GeneralLinearGroup.map _ (push _ ρv g) = _
    rw [hw g hg]; exact h1 g hg⟩
  have h1 : (1 : B.R) ∈ van B Z := by rw [hZe]; simp [van]
  have := hvan h1
  rw [RingHom.mem_ker, map_one] at this
  exact subsingleton_of_zero_eq_one this.symm

theorem core (hPA : GaloisPatchingTheorem) (hCI : C.CopIrr) (hCF : C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension)
    (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe)
    (hDE : PerfectRingCohomology.T.DimEq) (hFLi : FLi l a) {K : Fld} (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb) (hla : a < l) (ha : 0 < a)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P)
    {T : Finset (Ideal Zb)} (hTr : GreenbergWilesCohomology.Reps (kp K) T) (hYT : Y.T ⊆ T)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∪ Y.U K ∨ (l : Zb) ∈ P))
    (sh : Ideal Zb → Fld) (Xs : Ideal Zb → GL (Fin a) (kl l)) (ψs : Ideal Zb → Fin a → G → (kl l)ˣ)
    (hsh : ∀ P ∈ D, ShD K P ρb (sh P) (Xs P) (ψs P)) (fE : FiniteDimensional ℚ_[l] E)
    (hRes : Res (kp K) K T E ρb) (hAdq : IsAdequateWithEigenvalues K E ρb) (lar : ∀ P ∈ T, (l : Zb) ∈ P → Large E K P)
    (hX : ∀ P ∈ T, ∀ i j, (Xs P).val i j ∈ (rs E).range) (hc : ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E)
    {d : ℕ} {M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)} (hSys : Sys (kp K) K T ρb (Y.S K) M₀) :
    (∀ b σ, GPt (kp K) K T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
      (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
        ∃ z, Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T ρb (TaylorWilesData₂.nil E) A r →
      (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) ρb A r (Y.S K false P)) →
      ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := by
  have hLD := local_deformation_data_all_places hRw hCI hTG hTD hChi hIA hBR hDL hDE hFLi fK hY hla ha hdec hTr hYT hTm sh Xs ψs
    hsh fE hRes.ovr lar hX hc
  choose Rv ρv Jf Jt Ix It e hLDP hDisj using hLD
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hgh, hMod, hcong, hpt, hfin⟩ :=
    hPA l a E (kp K) K T ρb Bool (Y.S K) d M₀ Rv ρv (fun b P => if b then Jt P else Jf P) hRes hAdq
      hSys (fun P => (hLDP P).univ) fun b P => by
        cases b
        · simpa using (hLDP P).cutF
        · simpa using (hLDP P).cutT
  have hh : g + ∑ P, e P ≤ h := le_trans (Nat.add_le_add_left (sum_e fK hTr
    (fun P hP hl => hell P (hTm P hP).1 hl) e fun P => (hLDP P).upper_bound₂) g) hgh
  have hJf : loI f Jf ≤ RingHom.ker (ψ false) := by simpa using (hMod false).2
  have hJt : loI f Jt ≤ RingHom.ker (ψ true) := by simpa using (hMod true).2
  refine ⟨fun b σ hG hS hE => ?_, fun A r hGL hLim gg hgg i => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := hpt σ hG
    exact (hy2 b).1 (coreA fE hCI hCF hLDP hcop hh (fun b => (hMod b).1) hJf hJt
      (fun r i j => hcong true false r i j) hy1 b (fun P => hS P.1 P.2)
      fun hb P hP => hE hb P.1 hP)
  obtain ⟨z, γ, hγ, hCls, hzφ, hrange⟩ := hfin A r hGL
  obtain ⟨r', hr'⟩ := hrange gg hgg i
  rw [← hr']
  by_cases hall : ∀ P, (V (Rv P) (Ix P)).Nonempty
  · refine isIntegral_of_isNilpotent_image fE hCI hCF hLDP hcop hh (hMod false).1 hJf hall z hzφ (fun P j hj => ?_) r'
    rcases hDisj P with hLP | ⟨hbot, -⟩
    · exact nil_at fE hCF (hLDP P).univ (hLDP P).tf (hLDP P).stable_under_conj (hLDP P).ptF
        (hLim P.1 P.2 hLP) (z.comp (f P)) (hγ P) (hCls P) j hj
    · rw [hbot, Ideal.mem_bot] at hj
      rw [hj, map_zero, map_zero]; exact IsNilpotent.zero
  · push Not at hall
    obtain ⟨P, hP⟩ := hall
    rcases hDisj P with hLP | ⟨-, hn⟩
    · have := lim_empty fE (hLDP P).univ (hLDP P).ptF (Set.not_nonempty_iff_eq_empty.2 hP)
        (hLim P.1 P.2 hLP)
      rw [Subsingleton.elim (z.toRingHom r') 0]; exact isIntegral_zero
    · exact (Set.not_nonempty_iff_eq_empty.2 hP hn).elim

end PolarisedDeformation.th3
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedSectionVars false

namespace PolarisedDeformation
open th3

theorem l2 (hPA : GaloisPatchingTheorem) (hS2 : IharaAvoidanceSystems) (hCI : C.CopIrr) (hCF : C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing)
    (hFL : TameTaylorWilesSystems.T.FontaineLaffailleIrreducible) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension) (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe) (hDE : PerfectRingCohomology.T.DimEq) : L2 := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hS2 a
  obtain ⟨C₂, hC₂⟩ := hFL a (a - 1)
  refine ⟨C₁ + C₂ + a, fun l _ K _ ι π' R' D Y hk hTwo hLrg hY hB hDiv => ?_⟩
  have hl1 : C₁ < l := by have := hLrg.1; omega
  have hl2 : C₂ < l := by have := hLrg.1; omega
  have hla : a < l := by have := hLrg.1; omega
  have ha : 0 < a := by have := hk.one; omega
  have fK : FiniteDimensional ℚ K := hk.fd.1.fd
  obtain ⟨T, hYT, hTr, hCov, hTm⟩ := th2.exists_representatives_cover_ell fK (union_isSplitPlaceSetAwayFromEll hk.dv hY.dv) Y.T
    (fun P hP => ⟨hY.reps.1 P hP, .inl (.inr (T_U hP))⟩) hY.reps.2
  have hne : T.Nonempty := by
    obtain ⟨P, hP, -⟩ := hTwo
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := ((hCov P (hk.dv.max P hP)).1 fun P' hP' => by simp [h0] at hP').1
    exact this (.inl hP)
  obtain ⟨E₀, fE₀, hE₀⟩ := hC₁ l K ι π' R' D Y T hk hTwo ⟨hl1, hLrg.2⟩ hY hYT hCov
  have hsh : ∀ P, ∃ (k' : Fld) (X : GL (Fin a) (kl l)) (ψ : Fin a → G → (kl l)ˣ),
      P ∈ D → ShD K P (red R') k' X ψ := fun P => by
    by_cases hP : P ∈ D
    · obtain ⟨k', ⟨s1, s2, s3, s4, X, ψ, s5, s6, s7⟩, hq, -⟩ := hDiv P hP
      exact ⟨k', X, ψ, fun _ => ⟨s1, s2, s3, s4, s5, s6, s7, hq trivial⟩⟩
    · exact ⟨K, 1, fun _ _ => 1, fun h => (hP h).elim⟩
  choose sh Xs ψs hsh using hsh
  classical
  obtain ⟨E₀', hle, fE₀', hmem⟩ := exists_finiteDimensional_ge_mem E₀ fE₀ (Y.T.biUnion fun P => Finset.univ.image (Y.c P))
  obtain ⟨E₁, hle1, fE₁, hE₁⟩ := exists_adequate_large_coeffField hk hB hY.dv hTr hCov hTm hne E₀' fE₀' Xs
  have hFLi : FLi l a := fun E k P ρb R ρ Z => hC₂ l E k P ρb R ρ Z hl2
  have key : ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (d : ℕ)
      (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), (∀ b x, ∃ π, Out ι π' π ((M₀ b).r x) D (Y.U K) ∅ ∧
        Y.Lev ι b π) ∧
      (∀ b σ, GPt (kp K) K T (red R') (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
        (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
          ∃ z, Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
      ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T (red R') (TaylorWilesData₂.nil E) A r →
        (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) (red R') A r (Y.S K false P)) →
        ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := fun E hE fE => by
    obtain ⟨hRes, hAdq, hLar, hXr⟩ := hE₁ E hE fE
    obtain ⟨d, M₀, hSys, hOut⟩ := hE₀ E (hle.trans (hle1.trans hE)) hRes
    exact ⟨d, M₀, hOut, core hPA hCI hCF hRw hTD hChi hIA hTG hBR hDL hDE hFLi fK hY hla ha hLrg.2
      hk.ell hTr hYT hTm sh Xs ψs hsh fE hRes hAdq hLar hXr (fun P hP j => hle1.trans hE
        (hmem _ (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))) hSys⟩
  refine ⟨fun b R hT hS hE => ?_, E₁, fE₁, fun E hE fE A r hl polarization_condition hunr hLim => ?_⟩
  · obtain ⟨d, M₀, hOut, hA, -⟩ := key E₁ le_rfl fE₁
    obtain ⟨γ, hγ⟩ := lift_iso hT.iso
    have hG := gpt_cj_of_red_eq hT hCov hγ
    obtain ⟨z, hz⟩ := hA b (cj γ R) hG (fun P hP => S_iso hY b fK (hTm P hP).1
      (hT.rep.mono inf_le_right) (isRep_conjRep₂ (hT.rep.mono inf_le_right) γ) (Iso.gen (iso_conjRep₂ γ R))
      (hS P (hTm P hP).1)) fun hb P hP => by
        have := exact_conj_matrix (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) γ) (hE hb P hP)
        simpa [gen, cj, map_mul, map_inv] using this
    obtain ⟨π, hπ, hL⟩ := hOut b z
    exact ⟨π, out_iso hπ hT.rep ((Iso.gen (iso_conjRep₂ γ R)).trans hz).symm, hL⟩
  · obtain ⟨d, M₀, -, -, hB'⟩ := key E hE fE
    refine hB' A r ⟨hl, polarization_condition, fun P hP hO _ g hg => hunr P hP (fun h => ((hCov P hP).1 hO).1 h)
      ((hCov P hP).1 hO).2 g hg, fun i => i.elim0⟩ fun P hP h => hLim P (hTm P hP).1 h

end PolarisedDeformation
end

import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.AllPrimes
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.FrobeniusInvariantPeriods
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CharacterPeriod
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct Matrix
open EichlerShimuraIwahori (BQ)
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.FrobeniusIterateFixedPoints ArtinSoluble.P

namespace ArtinGaloisProofs.AdmissibleRegularity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_mem {R : Type} [CommRing R] [IsDomain R] [CharP R p] {x : R} (h : x ^ p = x) :
    ∃ z : ZMod p, ZMod.castHom (dvd_refl p) R z = x := by
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) (Fact.out : p.Prime).one_lt
  have h0 := FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt
  have hP := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hP
  have hs : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Splits := by
    rw [Polynomial.splits_iff_card_roots, hP, hd]
    simp
  have hx : x ∈ ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).map (ZMod.castHom (dvd_refl p) R)).roots := by
    rw [Polynomial.mem_roots']
    refine ⟨(Polynomial.map_ne_zero_iff (ZMod.castHom (dvd_refl p) R).injective).2 h0, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, h, sub_self]
  rw [hs.roots_map, hP, Multiset.mem_map] at hx
  exact ⟨_, hx.choose_spec.2⟩

theorem mem_range_algebraMap_of_frobenius_fixed₂ {w : Ainf p} (h : φA w = w) : w ∈ Set.range (algebraMap ℤ_[p] (Ainf p)) := by
  have hw : ∀ i, w.coeff i ^ p = w.coeff i := fun i => by
    have := iter_coeff 1 w i
    rwa [Function.iterate_one, h, pow_one, eq_comm] at this
  choose v hv using fun i => coeff_mem (hw i)
  refine ⟨(WittVector.equiv p) (WittVector.mk p v), ?_⟩
  change WittVector.map _ (WittVector.fromPadicInt p _) = w
  rw [show WittVector.fromPadicInt p ((WittVector.equiv p) (WittVector.mk p v)) = WittVector.mk p v from
    (WittVector.equiv p).symm_apply_apply _]
  ext i
  rw [WittVector.map_coeff, WittVector.coeff_mk, hv i]

theorem scal {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {c : Bcris p}
    (h : ∀ g ∈ K.fixingSubgroup, σB g c = c) (hφ : φB c = c) : ∃ r : ℚ_[p], c = qm isUnit_p_bcris r := by
  obtain ⟨b, hb, e⟩ := M_inv (K := K) (x := βT ℤ_[p] c) fun g hg => by
    rw [σM, ← βT_σ, h g hg]
  obtain ⟨k, w, hw, ew⟩ := K0_W hb
  have hfb : fB (p := p) ℤ_[p] b = b := bT_injective coef_padicInt₂ (by rw [← φT_b, ← e, ← βT_φ, hφ])
  have hfw : iB ℤ_[p] (φA w) = iB ℤ_[p] w := by
    have := congrArg (fB (p := p) ℤ_[p]) ew
    rw [map_mul, map_pow, map_natCast, hfb, ew] at this
    exact (f_iter 1 w).symm.trans this.symm
  obtain ⟨z, rfl⟩ := mem_range_algebraMap_of_frobenius_fixed₂ (injective_iB hfw)
  refine ⟨(z : ℚ_[p]) / (p : ℚ_[p]) ^ k, (isUnit_p_bcris.pow k).mul_left_cancel ?_⟩
  have e2 : (p : Bcris p) ^ k * qm isUnit_p_bcris ((z : ℚ_[p]) / (p : ℚ_[p]) ^ k) = algebraMap ℤ_[p] _ z := by
    rw [← map_natCast (qm (B := Bcris p) isUnit_p_bcris) p, ← map_pow, ← map_mul,
      mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
    exact qm_algebraMap isUnit_p_bcris z
  rw [e2]
  refine βT_inj ?_
  rw [map_mul, map_pow, map_natCast, e, AlgHom.commutes, ← map_natCast (bT p ℤ_[p]) p, ← map_pow, ← map_mul, ew]
  rfl

theorem cancel {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {b : BQ p} (b0 : b ≠ 0) (bφ : algClosureTensorMap φB b = b) :
    ∀ (n : ℕ) (a : Fin n → Qp p), LinearIndependent ℚ_[p] a → ∀ c : Fin n → Bcris p,
      (∀ i, ∀ g ∈ K.fixingSubgroup, σB g (c i) = c i) → (∑ i, a i ⊗ₜ[ℤ_[p]] c i) * b = 0 → c = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ c _ _ => funext fun i => i.elim0
  | succ n ih =>
    intro a ha c hc hb
    have ha' : LinearIndependent ℚ_[p] (a ∘ Fin.succ) := ha.comp _ (Fin.succ_injective _)
    have R := Cris.regular (p := p) K
    have := R.dom
    by_cases h0 : c 0 = 0
    · have := ih _ ha' (c ∘ Fin.succ) (fun i => hc i.succ) (by
        simpa [Fin.sum_univ_succ, h0] using hb)
      exact funext (Fin.cases h0 (congrFun this))
    exfalso
    obtain ⟨e, he, he1⟩ := R.frac 1 (c 0) h0 fun g hg => by rw [map_one, one_mul, one_mul, hc 0 g hg]
    let d : Fin (n + 1) → Bcris p := fun i => e * c i
    have hd : ∀ i, ∀ g ∈ K.fixingSubgroup, σB g (d i) = d i := fun i g hg => by
      simp only [d, map_mul, he g hg, hc i g hg]
    have hy : (∑ i, a i ⊗ₜ[ℤ_[p]] d i) * b = 0 := by
      have : ((1 : Qp p) ⊗ₜ[ℤ_[p]] e) * (∑ i, a i ⊗ₜ[ℤ_[p]] c i) = ∑ i, a i ⊗ₜ[ℤ_[p]] d i := by
        simp [Finset.mul_sum, d]
      rw [← this, mul_assoc, hb, mul_zero]
    have hφy : (∑ i, a i ⊗ₜ[ℤ_[p]] φB (d i)) * b = 0 := by
      have := congrArg (algClosureTensorMap φB) hy
      rw [map_mul, bφ, map_zero, map_sum] at this
      simpa using this
    have hd0 : d 0 = 1 := he1.symm
    have hσφ : ∀ (g : Γ p) (x : Bcris p), σB g (φB x) = φB (σB g x) := fun g x => W.galois_frobenius_comm_bcris g x
    have hz := ih _ ha' (fun i => φB (d i.succ) - d i.succ)
      (fun i g hg => by rw [map_sub, hσφ, hd _ g hg]) (by
      have := congrArg₂ (· - ·) hφy hy
      simp only [sub_self, ← sub_mul, ← Finset.sum_sub_distrib, ← TensorProduct.tmul_sub] at this
      simpa [Fin.sum_univ_succ, hd0] using this)
    have hfix : ∀ i, φB (d i) = d i := Fin.cases (by rw [hd0, map_one]) fun i => sub_eq_zero.1 (congrFun hz i)
    choose r hr using fun i => scal (hd i) (hfix i)
    have r0 : r 0 = 1 := (qm (B := Bcris p) isUnit_p_bcris).injective (by rw [← hr 0, hd0, map_one])
    have hs : ∑ i, a i ⊗ₜ[ℤ_[p]] d i = (∑ i, r i • a i) ⊗ₜ[ℤ_[p]] (1 : Bcris p) := by
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_tmul_eq_tmul_padic_mul isUnit_p_bcris, ← hr i, mul_one]
    have hA : ∑ i, r i • a i ≠ 0 := fun h =>
      one_ne_zero (α := ℚ_[p]) (r0.symm.trans (Fintype.linearIndependent_iff.1 ha r h 0))
    rw [hs] at hy
    have hu : IsUnit ((∑ i, r i • a i) ⊗ₜ[ℤ_[p]] (1 : Bcris p)) :=
      (isUnit_iff_ne_zero.2 hA).map (algebraMap (Qp p) (BQ p))
    exact b0 (hu.mul_right_eq_zero.1 hy)

theorem indep {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {b : BQ p} (b0 : b ≠ 0) (bφ : algClosureTensorMap φB b = b)
    {f : ℕ} (e : Fin f → Bcris p) (he : ∀ i, ∀ g ∈ K.fixingSubgroup, σB g (e i) = e i)
    (hi : LinearIndependent ℤ_[p] e) :
    LinearIndependent (Qp p) fun j => ((1 : Qp p) ⊗ₜ[ℤ_[p]] e j) * b := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let W := Submodule.span ℚ_[p] (Set.range q)
  have : FiniteDimensional ℚ_[p] W := FiniteDimensional.span_of_finite _ (Set.finite_range q)
  let B0 := Module.finBasis ℚ_[p] W
  have hr0 : ∀ j, ∃ c : Fin _ → ℚ_[p], q j = ∑ i, c i • (B0 i : Qp p) := fun j =>
    ⟨fun i => B0.repr ⟨q j, Submodule.subset_span ⟨j, rfl⟩⟩ i, by
      have := congrArg W.subtype (B0.sum_repr ⟨q j, Submodule.subset_span ⟨j, rfl⟩⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at this
      exact this.symm⟩
  choose r hr using hr0
  have hsum : ∑ i, (B0 i : Qp p) ⊗ₜ[ℤ_[p]] (∑ j, qm isUnit_p_bcris (r j i) * e j) = ∑ j, q j ⊗ₜ[ℤ_[p]] e j := by
    simp only [TensorProduct.tmul_sum, hr, TensorProduct.sum_tmul, smul_tmul_eq_tmul_padic_mul isUnit_p_bcris]
    exact Finset.sum_comm
  have hfix : ∀ g : Γ p, ∀ x : ℚ_[p], σB g (qm isUnit_p_bcris x) = qm isUnit_p_bcris x := fun g => algHom_map_qm isUnit_p_bcris isUnit_p_bcris _
  have hc := cancel (K := K) b0 bφ _ (fun i => (B0 i : Qp p)) (B0.linearIndependent.map' W.subtype W.ker_subtype)
    (fun i => ∑ j, qm isUnit_p_bcris (r j i) * e j) (fun i g hg => by simp [map_sum, hfix, he _ g hg]) (by
      rw [hsum, Finset.sum_mul, ← hq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
  let _ : Algebra ℚ_[p] (Bcris p) := (qm isUnit_p_bcris).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] (Bcris p) := .of_algebraMap_eq fun z => (qm_algebraMap isUnit_p_bcris z).symm
  have hQ : LinearIndependent ℚ_[p] e := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 hi
  intro j
  rw [hr j]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := Fintype.linearIndependent_iff.1 hQ (r · i) (congrFun hc i) j
  rw [this, zero_smul]

theorem adm {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {α : LRep p 1} (hα : IsRepL K.fixingSubgroup α)
    {b : BQ p} (b0 : b ≠ 0) (bφ : algClosureTensorMap φB b = b)
    (bσ : ∀ g ∈ K.fixingSubgroup, (α g).val 0 0 • algClosureTensorMap (σB g) b = b) : Adm σB K.fixingSubgroup α := by
  have R := Cris.regular (p := p) K
  obtain ⟨fin, le, iff, -⟩ := PeriodModulesAndTowers.font p (Bcris p) σB _ _ 1 α R hα
  obtain ⟨e, he, hi, -⟩ := R.rank
  let v : Fin _ → PeriodModulesAndTowers.PeriodInvariants₃ σB K.fixingSubgroup α := fun j =>
    ⟨fun _ => ((1 : Qp p) ⊗ₜ[ℤ_[p]] e j) * b, fun g hg => funext fun l => by
      obtain rfl := Subsingleton.elim l 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply]
      rw [show coeffTensorMap (Qp p) (σB g) = algClosureTensorMap (σB g) from rfl, map_mul, Cris.tensorMap_tmul, he j g hg,
        mul_left_comm, ← Algebra.smul_def, bσ g hg]⟩
  have hv : LinearIndependent (Qp p) v := by
    refine LinearIndependent.of_comp ((LinearMap.proj 0).comp (Submodule.subtype _)) ?_
    exact indep b0 bφ e he hi
  have := fin
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact iff.2 (le_antisymm le (by rwa [one_mul]))

theorem reg : @ArtinGalois.TateSenFontaineInputs.FontaineRegularityCharacters p _ := fun H η ho hη hper => by
  obtain ⟨b, b0, bφ, bσ⟩ := Slope.exists_period (LinearEquiv.refl (Qp p) (Qp p))
    (χ := fun g => (η g : Qp p)) (fun g u => by simp [ofChar, twist]) hper
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  let α : LRep p 1 := fun g => Units.map (Matrix.scalar (Fin 1)).toMonoidHom (η g)
  have hα : IsRepL K.fixingSubgroup α := ⟨ho, fun a ha b hb => by simp [α, hη.1 a ha b hb], by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simpa [α, Subsingleton.elim i 0, Subsingleton.elim j 0] using hη.2⟩
  refine ⟨1, α, ⟨.singleton _ _, fun g _ => ?_⟩, hα, adm hα b0 bφ fun g hg => ?_⟩
  · ext i j; simp [α, Subsingleton.elim i 0, Subsingleton.elim j 0, ofChar, twist]
  · simpa [α] using bσ g hg

end
end ArtinGaloisProofs.AdmissibleRegularity

theorem ArtinGalois.PadicHodgeTateDualityStatements.fontaineRegularityCharactersAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.FontaineRegularityCharactersAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.FontaineRegularityCharactersAllPrimes
  intro q _
  exact ArtinGaloisProofs.AdmissibleRegularity.reg

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.Factorization
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam
open DworkFamily.St (Fld)
open LocalCorrespondence (lf WD)

theorem exists_over_ext {A C : Fld} [NumberField A] [NumberField C] (h : A ≤ C) (w : RamanujanSelberg.Pl C) :
    ∃ e : LocalCorrespondence.Ext (lf (pu h w)) (lf w), EOv h e := by
  letI := alg h
  let v := w.under (𝓞 A)
  let u : v.Extension (𝓞 C) := ⟨w, rfl⟩
  have hl : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have := v.isMaximal
  have := w.isMaximal
  let f : (lf v).K →+* (lf w).K := (Extension.adicCompletionSemialgHom A C u).toRingHom
  letI : Algebra (lf v).K (lf w).K := f.toAlgebra
  haveI : Module.Finite (lf v).K (lf w).K := by
    refine Module.finite_of_finrank_pos ?_
    have key := adicCompletion.ramificationIdx_mul_inertiaDeg_eq_finrank A C u
    refine lt_of_lt_of_eq ?_ key
    rw [Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
    exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
  haveI : IsAlgClosure (lf v).K (lf w).Kb := ⟨inferInstance, Algebra.IsAlgebraic.trans _ (lf w).K _⟩
  let b := IsAlgClosure.equiv (lf v).K (lf v).Kb (lf w).Kb
  refine ⟨⟨f, Extension.adicCompletionSemialgHom_continuous A C u, b.toRingEquiv, fun a => b.commutes a⟩, fun a => ?_⟩
  exact (Extension.adicCompletionSemialgHom A C u).commutes a

theorem ext_cut {A B C : Fld} [NumberField A] [NumberField B] [NumberField C] (h : A ≤ B) (h' : B ≤ C)
    {va : RamanujanSelberg.Pl A} {vb : RamanujanSelberg.Pl B} {vc : RamanujanSelberg.Pl C} (e : LocalCorrespondence.Ext (lf va) (lf vc)) (he : EOv (h.trans h') e)
    (hv : va = pu h vb) (e2 : LocalCorrespondence.Ext (lf vb) (lf vc)) (he2 : EOv h' e2) :
    ∃ e1 : LocalCorrespondence.Ext (lf va) (lf vb), EOv h e1 ∧ ∀ z, e.b z = e2.b (e1.b z) := by
  subst hv
  obtain ⟨e0, he0⟩ := exists_over_ext h vb
  have hf : (e.f : (lf (pu h vb)).K → (lf vc).K) = fun c => e2.f (e0.f c) :=
    ArtinGaloisProofs.e_deg.eq_on e.cont (e2.cont.comp e0.cont) fun a => by
      rw [he a, he0 a]
      refine Eq.trans ?_ (he2 _).symm
      rfl
  refine ⟨⟨e0.f, e0.cont, e.b.trans e2.b.symm, fun a => ?_⟩, he0, fun z => (e2.b.apply_symm_apply _).symm⟩
  show e2.b.symm (e.b _) = _
  rw [e.comm, RingEquiv.symm_apply_eq, e2.comm, congrFun hf a]

theorem exists_weil_arithmeticFrobenius {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (x : LocalCorrespondence.LF) :
    ∃ p : (x.Kb ≃ₐ[x.K] x.Kb), (p, Multiplicative.ofAdd (1 : ℤ)) ∈ x.W ∧
      ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → p ζ = ζ ^ x.q := by
  by_contra hn
  obtain ⟨hs, hnorm, -⟩ := ha x
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one x.K
  obtain ⟨w, hw⟩ := hs (Units.mk0 c (norm_pos_iff.1 hc0))
  have hw' : w.1 = 1 := by
    have h1 := w.2
    have h2 : {w : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ | w.2 = .ofAdd 1 ∧
        ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → w.1 ζ = ζ ^ x.q} ⊆ ∅ := fun u hu => hn
      ⟨u.1, by rw [← hu.1]; exact Subgroup.subset_closure hu, hu.2⟩
    have h3 := Subgroup.closure_mono h2 h1
    rw [Subgroup.closure_empty, Subgroup.mem_bot] at h3
    exact h3
  have := hnorm w
  rw [hw, LocalCorrespondence.LF.deg, hw'] at this
  simp at this
  exact hc1.ne this

theorem exists_frob {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (x : LocalCorrespondence.LF) : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 := by
  obtain ⟨p, hp, -⟩ := exists_weil_arithmeticFrobenius ha x
  exact ⟨⟨_, hp⟩⁻¹, rfl⟩

theorem pow_iter {M : Type} [Monoid M] {ζ : M} {q m : ℕ} (hz : ζ ^ q ^ m = ζ) :
    ∀ k : ℕ, ζ ^ (q ^ m) ^ k = ζ
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_mul, pow_iter hz k, hz]

theorem im_ex {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {f : ℕ} (hq : y.q = x.q ^ f)
    (hf : 0 < f) (u' : y.W) : ∃ u : x.W, e.Im u' u := by
  obtain ⟨u', hu'⟩ := u'
  induction hu' using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨p, hp, hpr⟩ := exists_weil_arithmeticFrobenius ha x
    let b := e.b
    let g' : x.Kb ≃ₐ[x.K] x.Kb := AlgEquiv.ofRingEquiv (f := (b.trans g.1.toRingEquiv).trans b.symm) fun c => by
      show b.symm (g.1 (b _)) = _
      rw [e.comm, g.1.commutes, RingEquiv.symm_apply_eq, e.comm]
    have hg' : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → g' ζ = (p ^ f) ζ := by
      intro ζ m hm hz
      have hp' : ∀ k : ℕ, (p ^ k) ζ = ζ ^ x.q ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hpr ζ m hm hz, ← pow_mul, ← pow_succ']
      have hz2 : (b ζ) ^ y.q ^ m = b ζ := by
        rw [← map_pow, hq]
        refine congrArg b ?_
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_iter hz f
      show b.symm (g.1 (b ζ)) = _
      rw [hg.2 (b ζ) m hm hz2, hp', hq, ← map_pow, RingEquiv.symm_apply_apply]
    have h1 : (p * ((p ^ f)⁻¹ * g'), Multiplicative.ofAdd (1 : ℤ)) ∈ x.W := by
      refine Subgroup.subset_closure ⟨rfl, fun ζ m hm hz => ?_⟩
      show p ((p ^ f).symm (g' ζ)) = _
      rw [hg' ζ m hm hz, AlgEquiv.symm_apply_apply]
      exact hpr ζ m hm hz
    have h2 := mul_mem (Subgroup.pow_mem _ hp f) (mul_mem (inv_mem hp) h1)
    refine ⟨⟨_, h2⟩, fun z => ?_⟩
    show b ((p ^ f * (p⁻¹ * (p * ((p ^ f)⁻¹ * g')))) z) = g.1 (b z)
    rw [← mul_assoc p⁻¹, inv_mul_cancel, one_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    exact b.apply_symm_apply _
  | one => exact ⟨1, fun z => rfl⟩
  | mul g g2 _ _ i1 i2 =>
    obtain ⟨u, hu⟩ := i1
    obtain ⟨u2, hu2⟩ := i2
    refine ⟨u * u2, fun z => ?_⟩
    show e.b (u.1.1 (u2.1.1 z)) = g.1 (g2.1 (e.b z))
    rw [hu, hu2]
  | inv g _ i1 =>
    obtain ⟨u, hu⟩ := i1
    refine ⟨u⁻¹, fun z => ?_⟩
    show e.b (u.1.1.symm z) = g.1.symm (e.b z)
    rw [AlgEquiv.eq_symm_apply]
    have := hu (u.1.1.symm z)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm

theorem exists_weilImage_placeUnder {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {A C : Fld} [NumberField A] [NumberField C] (h : A ≤ C)
    (w : RamanujanSelberg.Pl C) (e : LocalCorrespondence.Ext (lf (pu h w)) (lf w)) (u' : (lf w).W) : ∃ u, e.Im u' u :=
  im_ex ha e (liesOverWithResidueDegree_pu h w).2 (residueDegree_pos₄ h w) u'

variable {x y z : LocalCorrespondence.LF} {n : ℕ}

theorem res_comp {e : LocalCorrespondence.Ext x z} {e1 : LocalCorrespondence.Ext x y} {e2 : LocalCorrespondence.Ext y z} (hb : ∀ a, e.b a = e2.b (e1.b a))
    (hI : ∀ u'', ∃ u', e2.Im u'' u') {V : WD x n} {V1 : WD y n} {V2 : WD z n} (h1 : WD.IsRes e1 V V1)
    (h2 : WD.IsRes e2 V1 V2) : WD.IsRes e V V2 := by
  obtain ⟨X1, n1, r1⟩ := h1
  obtain ⟨X2, n2, r2⟩ := h2
  refine ⟨X2 * X1, ?_, fun u'' u hu => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, n2, mul_assoc, n1, mul_assoc]
  obtain ⟨u', hu'⟩ := hI u''
  have h : e1.Im u' u := fun a => e2.b.injective (by rw [← hb, hu a, hu' (e1.b a), hb])
  rw [Units.val_mul, ← mul_assoc, r2 u'' u' hu', mul_assoc, r1 u' u h, mul_assoc]

theorem res_unique {e : LocalCorrespondence.Ext x y} (hI : ∀ u', ∃ u, e.Im u' u) {V : WD x n} {U U' : WD y n}
    (h : WD.IsRes e V U) (h' : WD.IsRes e V U') : U'.Iso U := by
  obtain ⟨X, hN, hr⟩ := h
  obtain ⟨X', hN', hr'⟩ := h'
  have key : ∀ P Q R : LocalCorrespondence.Mat n, P * X.val = X.val * R → Q * X'.val = X'.val * R →
      P * (X * X'⁻¹).val = (X * X'⁻¹).val * Q := fun P Q R a b => by
    have b' : R * X'⁻¹.val = X'⁻¹.val * Q := by
      rw [← Units.mul_right_inj X', ← mul_assoc, ← b, mul_assoc, X'.mul_inv, mul_one, ← mul_assoc, X'.mul_inv, one_mul]
    rw [Units.val_mul, ← mul_assoc, a, mul_assoc, b', mul_assoc]
  refine ⟨X * X'⁻¹, key _ _ _ hN hN', fun u' => ?_⟩
  obtain ⟨u, hu⟩ := hI u'
  exact key _ _ _ (hr u' u hu) (hr' u' u hu)

theorem iso_trans {U V W : WD x n} (h : WD.Iso U V) (h' : WD.Iso V W) : WD.Iso U W := by
  obtain ⟨X, hN, hr⟩ := h
  obtain ⟨Y, hN', hr'⟩ := h'
  refine ⟨Y * X, ?_, fun u => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hN', mul_assoc, hN, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hr', mul_assoc, hr, mul_assoc]

theorem n_one (V : WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  ext i j
  fin_cases i; fin_cases j
  have hp : ∀ k : ℕ, (V.N ^ k) 0 0 = V.N 0 0 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  exact pow_eq_zero_iff'.1 ((hp k).symm.trans (by rw [hk]; rfl)) |>.1

def cols (j : Fin n → Matrix (Fin n) (Fin 1) ℂ) : LocalCorrespondence.Mat n := Matrix.of fun a i => j i a 0

theorem cols_unit {j : Fin n → Matrix (Fin n) (Fin 1) ℂ}
    (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) : IsUnit (cols j) := by
  refine Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (eq_top_iff.2 ?_) : Function.Surjective (cols j).mulVecLin)
  rw [← h]
  refine iSup_le fun i => ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨Pi.single i (u 0), funext fun a => ?_⟩
  simp [cols, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem cols_mul (P : LocalCorrespondence.Mat n) (j : Fin n → Matrix (Fin n) (Fin 1) ℂ) (c : Fin n → ℂ)
    (h : ∀ i, P * j i = c i • j i) : P * cols j = cols j * Matrix.diagonal c := by
  ext a i
  have := congrFun (congrFun (h i) a) 0
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [cols, Matrix.mul_apply, Matrix.of_apply]
  rw [this, mul_comm]

theorem res_of_sum {e : LocalCorrespondence.Ext x y} {V1 : WD x n} {V2 : WD y n} {U1 : Fin n → WD x 1} {U2 : Fin n → WD y 1}
    (s1 : WD.IsSum U1 0 V1) (s2 : WD.IsSum U2 0 V2) (σ : Equiv.Perm (Fin n))
    (hr : ∀ i, WD.IsRes e (U1 i) (U2 (σ i))) : WD.IsRes e V1 V2 := by
  obtain ⟨-, j1, t1, c1⟩ := s1
  obtain ⟨-, j2, t2, c2⟩ := s2
  obtain ⟨M1, hM1⟩ := cols_unit t1
  let j3 : Fin n → Matrix (Fin n) (Fin 1) ℂ := fun i => j2 (σ i)
  have t3 : ⨆ i, LinearMap.range (j3 i).mulVecLin = ⊤ :=
    (σ.surjective.iSup_comp fun i => LinearMap.range (j2 i).mulVecLin).trans t2
  obtain ⟨M2, hM2⟩ := cols_unit t3
  have hN : ∀ {x : LocalCorrespondence.LF} {V : WD x n} {U : Fin n → WD x 1} {j : Fin n → Matrix (Fin n) (Fin 1) ℂ} {M : GL (Fin n) ℂ},
      M.val = cols j → (∀ i, V.N * j i = j i * (U i).N) → V.N = 0 := by
    intro x V U j M hM hc
    have := cols_mul V.N j (fun _ => 0) fun i => by simp [hc i, n_one]
    rw [← hM, Matrix.diagonal_zero, mul_zero] at this
    exact M.isUnit.mul_left_eq_zero.1 this
  refine ⟨M2 * M1⁻¹, ?_, fun u' u hu => ?_⟩
  · rw [hN hM1 fun i => (c1 i).1, hN hM2 fun i => (c2 (σ i)).1]
    simp
  let c : Fin n → ℂ := fun i => (U1 i).ρ u 0 0
  have hs : ∀ (A : Matrix (Fin 1) (Fin 1) ℂ) (J : Matrix (Fin n) (Fin 1) ℂ), J * A = A 0 0 • J := fun A J => by
    ext a b
    fin_cases b
    simp [Matrix.mul_apply]
    exact mul_comm _ _
  have h1 : V1.ρ u * M1.val = M1.val * Matrix.diagonal c := by
    rw [hM1]
    refine cols_mul _ _ _ fun i => ?_
    rw [(c1 i).2 u, hs]
    simp [c, LocalCorrespondence.LF.nrm]
  have h2 : V2.ρ u' * M2.val = M2.val * Matrix.diagonal c := by
    rw [hM2]
    refine cols_mul _ _ _ fun i => ?_
    obtain ⟨X, -, hX⟩ := hr i
    have h3 := congrFun (congrFun (hX u' u hu) 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one, mul_comm (X.val 0 0)] at h3
    have hX0 : X.val 0 0 ≠ 0 := by
      have := (Matrix.isUnit_iff_isUnit_det X.val).1 X.isUnit
      simpa [Matrix.det_fin_one] using this
    show V2.ρ u' * j2 (σ i) = _
    rw [(c2 (σ i)).2 u', hs, mul_right_cancel₀ hX0 h3]
    simp [c, j3, LocalCorrespondence.LF.nrm]
  rw [Units.val_mul, ← mul_assoc, h2, mul_assoc, mul_assoc]
  congr 1
  rw [← Units.mul_right_inj M1, ← mul_assoc, ← mul_assoc, ← h1, mul_assoc, M1.mul_inv, mul_one, one_mul]

end ArtinGaloisProofs.F8T_tower
end

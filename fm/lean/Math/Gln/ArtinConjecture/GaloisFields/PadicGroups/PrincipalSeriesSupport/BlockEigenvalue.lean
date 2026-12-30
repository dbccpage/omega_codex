import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.FiniteLength
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.BlockMatrices
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.DiagonalExponents
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n i m m' : ℕ}

theorem secondBlockDet_eq_one_of_unipotent_perm {s : Equiv.Perm (Fin n)} {g : GL (Fin n) x.K}
    (hg : ∀ a b, s b ≤ s a → g.val a b = (1 : Matrix (Fin n) (Fin n) x.K) a b) : secondBlockDet i g = 1 := by
  rw [secondBlockDet, det_apply, Finset.sum_eq_single 1]
  · simp [hg _ _ le_rfl]
  · intro π _ hπ
    obtain ⟨a, ha⟩ : ∃ a, s a.1 < s (π a).1 := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have h1 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun a => (s (π a).1).val)
        (g := fun a : {a : Fin n // i ≤ a.val} => (s a.1).val) fun a _ => h a).1
          (Equiv.sum_comp π fun a : {a : Fin n // i ≤ a.val} => (s a.1).val)
      exact hπ (Equiv.ext fun a => Subtype.ext (s.injective (Fin.ext (h1 a (Finset.mem_univ _)))))
    rw [Finset.prod_eq_zero (Finset.mem_univ a), smul_zero]
    rw [submatrix_apply, hg _ _ ha.le, one_apply_ne]
    exact fun e => ha.ne (by rw [e])
  · simp

theorem lev_side {g : GL (Fin n) x.K} {E : Fin m ⊕ Fin m' ≃ Fin n}
    (hE : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E p).val < i ↔ (E q).val < i)) (hg : IsLev i g) :
    ∀ a b, g.val (E (.inl a)) (E (.inr b)) = 0 ∧ g.val (E (.inr b)) (E (.inl a)) = 0 := fun a b => by
  have h := hE (.inl a) (.inr b)
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, false_iff] at h
  exact ⟨hg _ _ (by tauto), hg _ _ (by tauto)⟩

def leviProdEquiv (E : Fin m ⊕ Fin m' ≃ Fin n) (hE : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E p).val < i ↔ (E q).val < i)) :
    GL (Fin m) x.K × GL (Fin m') x.K ≃* ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i :=
  MulEquiv.ofBijective ((blk E).codRestrict (ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i) fun p a b hab => by
    obtain ⟨a', rfl⟩ := E.surjective a
    obtain ⟨b', rfl⟩ := E.surjective b
    have h := hE a' b'
    rw [blk_val]
    rcases a' with a' | a' <;> rcases b' with b' | b' <;> simp at h ⊢ <;> tauto)
    ⟨fun _ _ e => blk_inj E (congrArg Subtype.val e), fun g => by
      obtain ⟨p, hp⟩ := blk_surj E (lev_side hE g.2) (lev_side hE (g⁻¹).2)
      exact ⟨p, Subtype.ext hp⟩⟩

theorem leviProdEquiv_val {E : Fin m ⊕ Fin m' ≃ Fin n} {hE} (g : GL (Fin m) x.K) (h : GL (Fin m') x.K) :
    (leviProdEquiv (i := i) E hE (g, h)).1 = blk E (g, h) := rfl

theorem mem_integralLevi_iff_leviProdEquiv {E : Fin m ⊕ Fin m' ≃ Fin n} {hE} (g : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i) :
    g ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i ↔ ((leviProdEquiv E hE).symm g).1 ∈ IntegralGLSubgroup x.v (Fin m) ∧ ((leviProdEquiv E hE).symm g).2 ∈ IntegralGLSubgroup x.v (Fin m') := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (leviProdEquiv (i := i) E hE).surjective g
  rw [MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, leviProdEquiv_val, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.mem_integralGLSubgroup,
    ← map_inv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun p q => ?_, fun p q => ?_⟩, ⟨fun p q => ?_, fun p q => ?_⟩⟩
    · simpa [blk_val] using h1 (E (.inl p)) (E (.inl q))
    · simpa [blk_val, -Matrix.coe_units_inv] using h2 (E (.inl p)) (E (.inl q))
    · simpa [blk_val] using h1 (E (.inr p)) (E (.inr q))
    · simpa [blk_val, -Matrix.coe_units_inv] using h2 (E (.inr p)) (E (.inr q))
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    refine ⟨fun p q => ?_, fun p q => ?_⟩ <;> obtain ⟨p, rfl⟩ := E.surjective p <;> obtain ⟨q, rfl⟩ := E.surjective q
    · rcases p with p | p <;> rcases q with q | q <;>
        first | simpa [blk_val] using a1 p q | simpa [blk_val] using b1 p q | simp [blk_val]
    · rcases p with p | p <;> rcases q with q | q <;>
        first | simpa [blk_val, -Matrix.coe_units_inv] using a2 p q | simpa [blk_val, -Matrix.coe_units_inv] using b2 p q |
          simp [blk_val, -Matrix.coe_units_inv]

theorem block_ev (σ : LocalCorrespondence.Irr x n) {χ : x.K →*₀ ℂ} (s : Equiv.Perm (Fin n)) {S : Submodule ℂ σ.V} {Λ : σ.V →ₗ[ℂ] ℂ}
    (st : ∀ g ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i, ∀ a ∈ S, σ.π g a ∈ S) (kc : JacquetKernel σ i ≤ S ⊓ LinearMap.ker Λ)
    (inv : ∀ u ∈ (glD x.v (Fin n)).U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) ⊓ (glD x.v (Fin n)).L (ArtinGaloisProofs.JacquetAdmissibility.wt n i),
      ∀ a ∈ S, Λ (σ.π u a) = Λ a)
    (E : Fin m ⊕ Fin m' ≃ Fin n) (hE : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E p).val < i ↔ (E q).val < i))
    (hs : ∀ p q : Fin m, p < q → s (E (.inl p)) < s (E (.inl q))) (zz : Fin m → ℂ) {a : σ.V} (ha : a ∈ S)
    (hy : (Submodule.Quotient.mk a : Jac σ i) ∈ JacquetModuleEigenspace σ i χ)
    (law : ∀ d : Fin m → x.Kˣ, (χ (secondBlockDet i (diagonalGL₂ (fun k => Sum.elim d 1 (E.symm k)))))⁻¹ *
        Λ (σ.π (diagonalGL₂ fun k => Sum.elim d 1 (E.symm k)) a) =
      (∏ r, (‖(d r : x.K)‖ : ℂ) ^ (zz r + ((((m : ℝ) - 1) / 2 - (r : ℕ) : ℝ) : ℂ))) * Λ a)
    {ϖ : x.Kˣ} (hw : RamanujanSelberg.Unif x.v ϖ) (T : Finset (Fin n)) (hT : ∀ b : Fin m', E (.inr b) ∉ T)
    {l : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i} (hl : l.1 = diagonalGL₂ fun k => if k ∈ T then ϖ else 1) :
    ((JacquetKernel σ i).liftQ Λ fun _ h => (kc h).2) (ArtinGaloisProofs.JacquetOperatorsCommute.JacquetHeckeOperator σ χ l (Submodule.Quotient.mk a)) =
      UnitarySimilitudeShimura.HeckePolynomialTransfer.ev x.v m T.card zz * Λ a := by
  set P := leviProdEquiv (x := x) E hE
  set Φ : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i → ℂ := fun g =>
    ((JacquetKernel σ i).liftQ Λ fun _ h => (kc h).2) (ArtinGaloisProofs.JacquetOperatorsCommute.tau σ χ g (Submodule.Quotient.mk a))
  have hΦ : ∀ g, ∀ k ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i, Φ (g * k) = Φ g := fun g k hk => by
    simp only [Φ, map_mul, Module.End.mul_apply, ArtinGaloisProofs.JacquetOperatorsCommute.fixed_of_mem_jacquetEigenspace σ χ hy k hk]
  have hΦ' : ∀ g : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i, Φ g = (χ (secondBlockDet i g.1))⁻¹ * Λ (σ.π g.1 a) := fun g => by
    simp [Φ, ArtinGaloisProofs.JacquetOperatorsCommute.tau_apply, ArtinGaloisProofs.JacquetOperatorsCommute.rho_mk]
  let T' : Finset (Fin m) := Finset.univ.filter fun r => E (.inl r) ∈ T
  have hc : T'.card = T.card := by
    refine Finset.card_bij (fun r _ => E (.inl r)) (fun r hr => (Finset.mem_filter.1 hr).2)
      (fun r _ r' _ e => Sum.inl.inj (E.injective e)) fun k hk => ?_
    obtain ⟨r | b, rfl⟩ := E.surjective k
    · exact ⟨r, by simp [T', hk], rfl⟩
    · exact (hT b hk).elim
  have hj : T.card ≤ m := hc ▸ (Finset.card_le_univ T').trans_eq (Fintype.card_fin m)
  have hL : (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m T.card).card = T'.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun r : Fin m => r.val < m - T.card)
    simp only [not_lt, Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h1
    rw [hc, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]; omega
  let π' : Equiv.Perm (Fin m) := (Finset.equivOfCardEq hL).extendSubtype
  have hπ : ∀ r, π' r ∈ T' ↔ r ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m T.card := fun r => by
    by_cases h : r ∈ UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m T.card
    · simp [h, π', Equiv.extendSubtype_mem _ r h]
    · simp [h, π', Equiv.extendSubtype_not_mem _ r h]
  set Dm := glD x.v (Fin m)
  have hw0 : ∀ r, (0 : Fin m → ℤ) (π' r) = (0 : Fin m → ℤ) r := fun _ => rfl
  let t : GL (Fin m) x.K := tμ m x.v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m T.card))
  let uu : x.Kˣ := ϖ * (unif x.v)⁻¹
  have hu : ‖(uu : x.K)‖ = 1 := by
    have h1 : ‖(ϖ : x.K)‖ = ‖((unif x.v : x.Kˣ) : x.K)‖ :=
      (norm_of_val x.v hw).trans ((_root_.zpow_neg_one _).trans (norm_unif x.v).symm)
    simp only [uu, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, h1]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (Units.ne_zero _))
  let kk : GL (Fin m) x.K := diagonalGL₂ fun r => if r ∈ T' then uu else 1
  have hkk : kk ∈ IntegralGLSubgroup x.v (Fin m) := by
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun p q => ?_, fun p q => ?_⟩
    · show ‖(diagonal fun r => ((if r ∈ T' then uu else 1 : x.Kˣ) : x.K)) p q‖ ≤ 1
      rw [diagonal_apply]; split_ifs <;> simp [hu]
    · show ‖(diagonal fun r => (((if r ∈ T' then uu else 1 : x.Kˣ)⁻¹ : x.Kˣ) : x.K)) p q‖ ≤ 1
      rw [diagonal_apply]; split_ifs <;> simp [hu]
  have el : l = P (Dm.w π' * t * (Dm.w π')⁻¹ * kk, 1) := by
    have e : Dm.w π' * t * (Dm.w π')⁻¹ * kk = diagonalGL₂ fun r => if r ∈ T' then ϖ else 1 := by
      rw [show Dm.w π' * t * (Dm.w π')⁻¹ = diagonalGL₂ fun r => if r ∈ T' then unif x.v else 1 from Units.ext
        (Matrix.ext fun p q => by
          obtain ⟨p, rfl⟩ := π'.surjective p
          obtain ⟨q, rfl⟩ := π'.surjective q
          have h : t.val p q = (Dm.w π' * t * (Dm.w π')⁻¹).val (π' p) (π' q) :=
            Eq.trans (by rw [show (Dm.w π')⁻¹ * (Dm.w π' * t * (Dm.w π')⁻¹) * Dm.w π' = t by group]; rfl) (gt_gl.w_conj hw0 (Dm.w π' * t * (Dm.w π')⁻¹) p q)
          refine h.symm.trans ?_
          simp [t, tμ, diagonalGL_val, diagonalGL₂, diagonal_apply, LocalHarmonicAnalysis.Sph.ind, hπ])]
      exact Units.ext (by simp [kk, diagonalGL₂, diagonal_mul_diagonal, uu]; intro r; split_ifs <;> simp [← mul_assoc, mul_comm _ (ϖ : x.K)])
    refine Subtype.ext (Units.ext (Matrix.ext fun p q => ?_))
    rw [leviProdEquiv_val, blk_val, e, hl]
    obtain ⟨p, rfl⟩ := E.surjective p
    obtain ⟨q, rfl⟩ := E.surjective q
    rcases p with p | p <;> rcases q with q | q <;> simp [diagonalGL₂, diagonal_apply, T', hT, one_apply]
  have w1 : ∀ k ∈ IntegralGLSubgroup x.v (Fin m), P (k, 1) ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i := fun k hk =>
    (mem_integralLevi_iff_leviProdEquiv (hE := hE) _).2 ⟨by simpa [P] using hk, by simp [P, one_mem]⟩
  have hD : ∀ g, g ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviDoubleCoset l ↔ ∃ p ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i, ∃ q ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i,
      g = p * P (t, 1) * q := fun g => by
    have k1 : P (Dm.w π', 1) ∈ ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i := w1 _ (gt_gl.w_K hw0)
    have k2 := mul_mem (inv_mem k1) (w1 _ hkk)
    have e : l = P (Dm.w π', 1) * P (t, 1) * ((P (Dm.w π', 1))⁻¹ * P (kk, 1)) := by
      rw [el, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; simp [mul_assoc]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨p * P (Dm.w π', 1), mul_mem hp k1, _, mul_mem k2 hq, by rw [e]; group⟩
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨p * (P (Dm.w π', 1))⁻¹, mul_mem hp (inv_mem k1), _, mul_mem (inv_mem k2) hq, by rw [e]; group⟩
  obtain ⟨J, hJ, hsum⟩ := exists_reps_doubleCoset_sum_prod P (ArtinGaloisProofs.JacquetOperatorsCommute.LeviIntegralPoints₃ x n i) _ _ (fun g => mem_integralLevi_iff_leviProdEquiv g) t hD (ArtinGaloisProofs.JacquetOperatorsCommute.hfn l) Φ hΦ
  have hT0 : ((JacquetKernel σ i).liftQ Λ fun _ h => (kc h).2) (ArtinGaloisProofs.JacquetOperatorsCommute.JacquetHeckeOperator σ χ l (Submodule.Quotient.mk a)) =
      ∑ j ∈ J, Φ (P (j, 1)) := by
    rw [← hsum, ArtinGaloisProofs.JacquetOperatorsCommute.JacquetHeckeOperator, ArtinGaloisProofs.JacquetOperatorsCommute.op_apply]
    refine ((JacquetKernel σ i).liftQ Λ fun _ h => (kc h).2).toAddMonoidHom.map_finsum ((ArtinGaloisProofs.JacquetOperatorsCommute.hfn l).2.subset fun δ h => ?_) |>.trans ?_
    · simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
      exact fun h' => h (by rw [h', zero_smul])
    · exact finsum_congr fun δ => map_zsmul _ _ _
  rw [hT0, UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_sc zz hj hJ (fun g => Φ (P (g, 1))) (fun g k hk => ?_) fun p hp => ?_, UnitarySimilitudeShimura.HeckePolynomialTransfer.ev]
  · simp [Prod.mk_one_one, Φ]
  · rw [← one_mul (1 : GL (Fin m') x.K), ← Prod.mk_mul_mk, map_mul, hΦ _ _ (w1 k hk), one_mul]
  · have dne : ∀ r, p.val r r ≠ 0 := fun r h => by
      have := (Matrix.isUnit_iff_isUnit_det _).1 p.isUnit
      rw [det_of_upperTriangular fun a b h => hp a b h, isUnit_iff_ne_zero] at this
      exact this (Finset.prod_eq_zero (Finset.mem_univ r) h)
    let d : Fin m → x.Kˣ := fun r => Units.mk0 _ (dne r)
    set X : GL (Fin n) x.K := diagonalGL₂ fun k => Sum.elim d 1 (E.symm k)
    have key : ∀ k k', (blk E (p, 1) * X⁻¹).val k k' =
        (blk E (p, 1)).val k k' * ((Sum.elim d 1 (E.symm k') : x.Kˣ) : x.K)⁻¹ := fun k k' => by
      rw [Units.val_mul]
      exact (mul_diagonal ..).trans (by simp)
    have rad : ∀ a b, s b ≤ s a → (blk E (p, 1) * X⁻¹).val a b = (1 : Matrix (Fin n) (Fin n) x.K) a b :=
      fun a b hab => by
        obtain ⟨a, rfl⟩ := E.surjective a
        obtain ⟨b, rfl⟩ := E.surjective b
        rw [key, blk_val]
        rcases a with a | a <;> rcases b with b | b <;> simp [one_apply]
        · rcases lt_trichotomy a b with h | h | h
          · exact absurd hab (not_le.2 (hs _ _ h))
          · subst h; simp [d, dne]
          · simp [hp a b h, h.ne']
    have hX : X ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i := ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i _
    have hU : blk E (p, 1) * X⁻¹ ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i :=
      mul_mem (leviProdEquiv_val (i := i) (hE := hE) p 1 ▸ (P (p, 1)).2) (inv_mem hX)
    have hUU : blk E (p, 1) * X⁻¹ ∈
        (glD x.v (Fin n)).U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n ∘ s) ⊓ (glD x.v (Fin n)).L (ArtinGaloisProofs.JacquetAdmissibility.wt n i) :=
      ⟨Subgroup.subset_closure fun a b hab => rad a b (by simpa [ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu] using hab),
        mem_weightLeviGL.2 fun a b hab => hU a b (by
          simp only [ArtinGaloisProofs.JacquetAdmissibility.wt] at hab
          by_cases h1 : a.val < i <;> by_cases h2 : b.val < i <;> simp_all)⟩
    have hd : secondBlockDet i (blk E (p, 1)) = secondBlockDet i X := by
      conv_lhs => rw [← inv_mul_cancel_right (blk E (p, 1)) X, ArtinGaloisProofs.JacquetOperatorsCommute.det2_mul hU, secondBlockDet_eq_one_of_unipotent_perm rad, one_mul]
    have e1 : Φ (P (1, 1)) = Λ a := by simp [Prod.mk_one_one, Φ]
    change Φ (P (p, 1)) = _ * Φ (P (1, 1))
    rw [e1, hΦ', leviProdEquiv_val, hd, show Λ (σ.π (blk E (p, 1)) a) = Λ (σ.π X a) by
      rw [← inv_mul_cancel_right (blk E (p, 1)) X, map_mul, Module.End.mul_apply, inv _ hUU _ (st X hX a ha)]]
    exact law d

end ArtinGaloisProofs.BlockSatakeValues

import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.Embedding
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.BlockSphericalValue
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n i : ℕ}

theorem val_one {u : x.K} (h : Valued.v u = 1) : ‖u‖ = 1 := by
  simpa using norm_of_val x.v (k := 0) (by simpa using h)

theorem sqrt_pow (k : ℕ) : (Real.sqrt (x.q : ℝ) : ℂ) ^ k = (qv x.v : ℂ) ^ ((k : ℂ) / 2) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.cpow_nat_mul]
  push_cast
  congr 1
  ring

theorem univ_map {α β γ : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → γ) :
    (Finset.univ.val.map fun a => g (e a)) = Finset.univ.val.map g := by
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]; rfl

theorem iter_eq {V : Type} [AddCommGroup V] [Module ℂ V] (U : Submodule ℂ V) (f : V → V) (φ : V →ₗ[ℂ] ℂ) (c e : ℂ)
    (h : ∀ u ∈ U, f u ∈ U ∧ φ (f u) = e * φ u) {y : V} (hy : y ∈ U) (hne : φ y ≠ 0) (hv : GEv f c y) : c = e := by
  obtain ⟨m, hm⟩ := hv
  have key : ∀ m, (fun u => f u - c • u)^[m] y ∈ U ∧ φ ((fun u => f u - c • u)^[m] y) = (e - c) ^ m * φ y := by
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨sub_mem (h _ ih.1).1 (U.smul_mem c ih.1), ?_⟩
      rw [map_sub, map_smul, (h _ ih.1).2, ih.2, smul_eq_mul]; ring
  have h0 := (key m).2
  rw [hm, map_zero] at h0
  exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h0.symm).resolve_right hne))).symm

theorem supp (σ : LocalCorrespondence.Irr x n) {c : ℕ} (hi : i ≤ n) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ)
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (hp : IsPair χ i A B) {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ)
    (y0 : y ≠ 0) (gP : ∀ j, 1 ≤ j → j ≤ i → GEv (hkQ σ i χ (lp j ϖ)) (chP (n := n) ϖ i A j) y)
    (gM : ∀ j, 1 ≤ j → j ≤ n - i → GEv (hkQ σ i χ (lm i j ϖ)) (chM ϖ i B j) y) :
    ∃ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B ∧ Con C σ := by
  obtain ⟨C, T, inj, eqv, hT⟩ := emb_ps σ hχ hy y0
  refine ⟨C, ?_, con_of σ inj eqv hT⟩
  letI : MeasurableSpace (GL (Fin n) (Fv x.F x.v)) := borel _
  haveI : BorelSpace (GL (Fin n) (Fv x.F x.v)) := ⟨rfl⟩
  let π : Representation ℂ (GL (Fin n) (Fv x.F x.v)) σ.V := σ.π
  set D := glD x.v (Fin n)
  obtain ⟨a0, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have ecv : cv π (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) = JacquetKernel σ i := ArtinGaloisProofs.JacquetAdmissibility.blockWeight_value_eq σ i
  have ha0 : a0 ∉ cv π (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) := fun h => y0 ((Submodule.Quotient.mk_eq_zero _).2 (ecv ▸ h))
  have hsm : ∀ᶠ m in 𝓝 (1 : ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.TT x n), ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.psi C m = 1 :=
    (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.gen_or_smooth C).resolve_left fun e => by
      have := hT a0
      rw [e, Submodule.mem_bot] at this
      exact ha0 (inj (this.trans (map_zero T).symm) ▸ Submodule.zero_mem _)
  let W := nS (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.PrincipalLeviDatum x.v n) 0 (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n) (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.sig C)
  have hsW : Smooth W := LocalHarmonicAnalysis.Jac.smooth_iff.2 fun z => hsm.mono fun m e => by
    rw [ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.nS_sig_eq_psi_mul, e, one_mul]
  let T' : σ.V →ₗ[ℂ] leviInductionSpace _ (D.U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n)) W := T.codRestrict _ fun a => ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.ps_le C (hT a)
  have hT' : ∀ g a, T' (π g a) = leviInducedRepresentation _ (D.U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n)) W g (T' a) := fun g a => Subtype.ext (eqv g a)
  have hTc : T' a0 ∉ cv (leviInducedRepresentation _ (D.U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n)) W) (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) := fun h =>
    ha0 (LocalHarmonicAnalysis.SquareIntegrableExponents.mem_coinvariantKernel_of_injective (D.exh trivial) (ArtinGaloisProofs.JacquetAdmissibility.smooth' σ) (smooth_leviInducedRepresentation _) (fun g a _ => hT' g a)
      (fun a b e => inj (congrArg Subtype.val e)) h)
  have hψ : ∀ k ∈ D.K ⊓ D.L (ArtinGaloisProofs.JacquetAdmissibility.wt n i),
      π k a0 - χ (secondBlockDet i k) • a0 ∈ cv π (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) := fun k hk => by
    have hl : k ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i := ArtinGaloisProofs.JacquetOperatorsCommute.mem_lev.2 (ArtinGaloisProofs.JacquetAdmissibility.mem_L hk.2)
    have h := ArtinGaloisProofs.JacquetOperatorsCommute.fixed_of_mem_jacquetEigenspace σ χ hy ⟨k, hl⟩ (by show k ∈ RamanujanSelberg.KO x.v n; rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk.1)
    rw [ArtinGaloisProofs.JacquetOperatorsCommute.tau_apply, ArtinGaloisProofs.JacquetOperatorsCommute.rho_mk, inv_smul_eq_iff₀ (ArtinGaloisProofs.JacquetOperatorsCommute.chi_ne χ _),
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
    rw [ecv]; exact h
  obtain ⟨s, _, S, Λ, hS0, n0, stP, kc, inv, eig, tor⟩ :=
    exists_cuspidalDatum_eigenvector ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.lv0 hsW (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.cuspidal_of_oneDimensional _) T' hT' (ArtinGaloisProofs.JacquetAdmissibility.wt n i) hTc (fun k => χ (secondBlockDet i k)) hψ
  rw [ecv] at kc
  have st : ∀ g ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i, ∀ a ∈ S, σ.π g a ∈ S := fun g hg a ha =>
    stP g (fun p q hpq => hg p q (by
      simp only [ArtinGaloisProofs.JacquetAdmissibility.wt] at hpq
      by_cases h1 : p.val < i <;> by_cases h2 : q.val < i <;> simp_all)) a ha
  obtain ⟨du, dl⟩ := diag_law σ (χ := χ) (C := C) s n0 st kc
    (fun m hm => (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.nS_sig_eq_psi_mul C m _).symm.trans (eig m hm).2)
    (fun z a ha => (tor z a ha).trans (by rw [smul_eq_mul, ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.nS_sig_eq_psi_mul]))
  have un : ∀ k (u : x.Kˣ), ‖(u : x.K)‖ = 1 → (C (s k) u : ℂ) = if k.val < i then 1 else χ u := fun k u hu => by
    have h := du (Pi.mulSingle k u) fun b => by by_cases hb : b = k <;> simp [Pi.mulSingle_apply, hb, hu]
    rw [Finset.prod_eq_single k (fun b _ hb => by simp [Pi.mulSingle_eq_of_ne hb]) (by simp), Pi.mulSingle_eq_same] at h
    rw [← h, secondBlockDet, diagonalGL₂, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal, map_prod]
    split_ifs with hk
    · exact Finset.prod_eq_one fun b _ => by
        rw [Function.comp_apply, Pi.mulSingle_eq_of_ne (fun e => absurd b.2 (by rw [e]; omega))]; simp
    · rw [Finset.prod_eq_single (⟨k, not_lt.1 hk⟩ : {b : Fin n // i ≤ b.val})]
      · simp
      · intro b _ hb
        rw [Function.comp_apply, Pi.mulSingle_eq_of_ne (fun e => hb (Subtype.ext e))]; simp
      · simp
  have dl' : ∀ a ∈ S, (Submodule.Quotient.mk a : Jac σ i) ∈ JacquetModuleEigenspace σ i χ →
      ∀ (d : Fin n → x.Kˣ) (z : Fin n → ℤ), (∀ k, ‖(d k : x.K)‖ = qv x.v ^ (-z k)) →
        Λ (σ.π (diagonalGL₂ d) a) = ((qv x.v ^ (-(∑ k, z k * kap s i k)) : ℝ) : ℂ) * (∏ k, diagonalModulusWeight C s k (d k)) * Λ a :=
    fun a ha hy => dl a ha fun l hl => by
      rw [ArtinGaloisProofs.JacquetOperatorsCommute.lo_eq] at hl
      have h := ArtinGaloisProofs.JacquetOperatorsCommute.fixed_of_mem_jacquetEigenspace σ χ hy ⟨l, hl.2⟩ hl.1
      rw [ArtinGaloisProofs.JacquetOperatorsCommute.tau_apply, ArtinGaloisProofs.JacquetOperatorsCommute.rho_mk, inv_smul_eq_iff₀ (ArtinGaloisProofs.JacquetOperatorsCommute.chi_ne χ _)] at h
      exact h
  set φ : Jac σ i →ₗ[ℂ] ℂ := (JacquetKernel σ i).liftQ Λ fun _ h => (kc h).2
  let U : Submodule ℂ (Jac σ i) := JacquetModuleEigenspace σ i χ ⊓ S.map (JacquetKernel σ i).mkQ
  have yU : Submodule.Quotient.mk a0 ∈ U := ⟨hy, a0, hS0, rfl⟩
  have stU : ∀ l : ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i, ∀ u ∈ U, hkQ σ i χ l.1 u ∈ U := fun l u hu => by
    refine ArtinGaloisProofs.JacquetOperatorsCommute.jacquetHeckeOperator_eq_hkQ σ χ l hu.1 ▸ ⟨ArtinGaloisProofs.JacquetOperatorsCommute.jacquetHeckeOperator_mem σ χ l hu.1, ?_⟩
    rw [ArtinGaloisProofs.JacquetOperatorsCommute.JacquetHeckeOperator, ArtinGaloisProofs.JacquetOperatorsCommute.op_apply]
    obtain ⟨a, ha, rfl⟩ := hu.2
    refine finsum_induction (· ∈ S.map (JacquetKernel σ i).mkQ) (zero_mem _) (fun _ _ => add_mem) fun δ => ?_
    refine zsmul_mem ?_ _
    rw [ArtinGaloisProofs.JacquetOperatorsCommute.tau_apply]
    exact Submodule.smul_mem _ _ ⟨σ.π δ.out.1 a, st _ δ.out.2 a ha, rfl⟩
  obtain ⟨E, hE, hs1, hs2⟩ := exists_E hi s
  have hE' : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E p).val < i ↔ (E q).val < i) := fun p q => by
    rw [hE, hE]; cases p <;> cases q <;> simp
  let E' : Fin (n - i) ⊕ Fin i ≃ Fin n := (Equiv.sumComm _ _).trans E
  have hE'' : ∀ p q, (p.isLeft = q.isLeft) ↔ ((E' p).val < i ↔ (E' q).val < i) := fun p q => by
    simp only [E', Equiv.trans_apply, Equiv.sumComm_apply, hE]; cases p <;> cases q <;> simp
  have inlt : ∀ r : Fin i, (E (.inl r)).val < i := fun r => (hE _).2 rfl
  have inge : ∀ r : Fin (n - i), ¬ (E (.inr r)).val < i := fun r h => by simpa using (hE _).1 h
  have hw := hχ.1
  have P1 : ∀ j, 1 ≤ j → j ≤ i → (Finset.univ.val.map fun k => A k ϖ).esymm j =
      (Finset.univ.val.map fun r => (C (s (E (.inl r))) ϖ : ℂ)).esymm j := fun j h1 h2 => by
    have hc : (Finset.univ.filter fun k : Fin n => k.val < j).card = j := by
      simp [Fin.card_filter_val_lt]; omega
    have := iter_eq U _ φ _ _ (fun u hu => ⟨stU ⟨lp j ϖ, ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i _⟩ u hu, by
      rw [← ArtinGaloisProofs.JacquetOperatorsCommute.jacquetHeckeOperator_eq_hkQ σ χ ⟨lp j ϖ, ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i _⟩ hu.1]
      obtain ⟨a, ha, rfl⟩ := hu.2
      exact block_val σ hw hχ.2.1 hi s st kc inv un dl' E hE' hs1 0 (fun r => if_pos (inlt r))
        (Finset.univ.filter fun k : Fin n => k.val < j)
        (fun b h => inge b (lt_of_lt_of_le (Finset.mem_filter.1 h).2 h2)) (hc.symm ▸ h2)
        (by simp [ArtinGalois.CyclicBaseChangeInputs.lp]) ha hu.1⟩) yU n0 (gP j h1 h2)
    rw [hc, chP, sqrt_pow, sqrt_pow, ← Complex.cpow_sub _ _ (by exact_mod_cast (residueCard_pos₃ x.v).ne')] at this
    refine mul_left_cancel₀ ?_ (this.trans ?_)
    · simp [Complex.cpow_eq_zero_iff, (residueCard_pos₃ x.v).ne']
    · congr 2
      push_cast [Nat.cast_sub h2, Nat.cast_sub hi]
      ring
  have P2 : ∀ j, 1 ≤ j → j ≤ n - i → (Finset.univ.val.map fun k => B k ϖ).esymm j =
      (Finset.univ.val.map fun r => (C (s (E' (.inl r))) ϖ : ℂ)).esymm j := fun j h1 h2 => by
    have hc : (Finset.univ.filter fun k : Fin n => i ≤ k.val ∧ k.val < i + j).card = j := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin j))) (fun r _ => (⟨i + r.val, by omega⟩ : Fin n))
        (fun r _ => by simp) (fun p _ q _ e => Fin.ext (by simpa using e)) fun b hb => ?_).symm.trans (by simp)
      simp at hb
      exact ⟨⟨b.val - i, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    have := iter_eq U _ φ _ _ (fun u hu => ⟨stU ⟨lm i j ϖ, ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i _⟩ u hu, by
      rw [← ArtinGaloisProofs.JacquetOperatorsCommute.jacquetHeckeOperator_eq_hkQ σ χ ⟨lm i j ϖ, ArtinGaloisProofs.JacquetOperatorsCommute.diag_lev i _⟩ hu.1]
      obtain ⟨a, ha, rfl⟩ := hu.2
      exact block_val σ hw hχ.2.1 hi s st kc inv un dl' E' hE'' hs2 i (fun r => if_neg (inge r))
        (Finset.univ.filter fun k : Fin n => i ≤ k.val ∧ k.val < i + j)
        (fun b h => (Finset.mem_filter.1 h).2.1.not_gt (inlt b)) (hc.symm ▸ h2)
        (by simp [lm]) ha hu.1⟩) yU n0 (gM j h1 h2)
    rw [hc, chM, sqrt_pow, sqrt_pow, ← Complex.cpow_add _ _ (by exact_mod_cast (residueCard_pos₃ x.v).ne')] at this
    refine mul_left_cancel₀ ?_ (this.trans ?_)
    · simp [Complex.cpow_eq_zero_iff, (residueCard_pos₃ x.v).ne']
    · congr 2
      push_cast [Nat.cast_sub h2, Nat.cast_sub hi]
      ring
  refine isAB_of_sphericalValues_eq hi hw s (fun j h1 h2 => ?_) (fun j h1 h2 => ?_) (fun k a ha u hu => ?_) (fun k a ha u hu => ?_)
  · rw [P1 j h1 h2, ← univ_map (Equiv.ofBijective (fun r => (⟨E (.inl r), inlt r⟩ : {a : Fin n // a.val < i}))
      ⟨fun p q e => Sum.inl.inj (E.injective (congrArg Subtype.val e)), fun b => ?_⟩)
      (fun a => (C (s a) ϖ : ℂ))]
    · rfl
    · obtain ⟨b, hb⟩ := b
      obtain ⟨r | r, rfl⟩ := E.surjective b
      · exact ⟨r, rfl⟩
      · exact absurd hb (inge r)
  · rw [P2 j h1 h2, ← univ_map (Equiv.ofBijective (fun r => (⟨E (.inr r), inge r⟩ : {a : Fin n // ¬ a.val < i}))
      ⟨fun p q e => Sum.inr.inj (E.injective (congrArg Subtype.val e)), fun b => ?_⟩)
      (fun a => (C (s a) ϖ : ℂ))]
    · rfl
    · obtain ⟨b, hb⟩ := b
      obtain ⟨r | r, rfl⟩ := E.surjective b
      · exact absurd (inlt r) hb
      · exact ⟨r, rfl⟩
  · rw [un a u (val_one hu), if_pos ha, hp.1 k _ hu]
  · rw [un a u (val_one hu), if_neg ha, hp.2 k _ hu]

end ArtinGaloisProofs.BlockSatakeValues

theorem ArtinGalois.PrincipalSeriesJacquet.suppIn_holds : ArtinGalois.PrincipalSeriesJacquet.SuppIn := by
  unfold ArtinGalois.PrincipalSeriesJacquet.SuppIn
  intro x n i c σ _ hi _ ϖ χ hχ A B hp hne
  obtain ⟨y, ⟨hy, gP, gM⟩, y0⟩ : ∃ y ∈ {y | y ∈ ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ ∧
      (∀ j, 1 ≤ j → j ≤ i → ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.hkQ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (ArtinGalois.ParahoricJacquetModule.chP (n := n) ϖ i A j) y) ∧
      ∀ j, 1 ≤ j → j ≤ n - i → ArtinGalois.ParahoricJacquetModule.GEv (ArtinGalois.ParahoricJacquetModule.hkQ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lm i j ϖ)) (ArtinGalois.ParahoricJacquetModule.chM ϖ i B j) y}, y ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne (Submodule.span_eq_bot.2 h)
  exact ArtinGaloisProofs.BlockSatakeValues.supp σ hi hχ hp hy y0 gP gM

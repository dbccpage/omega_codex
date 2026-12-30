import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.BorelFunctional
import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.SphericalEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem agree_of {A : x.K →*₀ ℂ} {c : x.Kˣ →* ℂˣ} {ϖ : x.Kˣ} (hϖ : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ))
    (hu : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → A (u : x.K) = ((c u : ℂˣ) : ℂ)) (hp : A (ϖ : x.K) = ((c ϖ : ℂˣ) : ℂ)) :
    Agree A c := fun z => by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v (z : x.K) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 z.ne_zero)).symm⟩
  have h1 : Valued.v ((z * ϖ ^ k : x.Kˣ) : x.K) = 1 := by
    rw [Units.val_mul, map_mul, hk, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have := hu _ h1
  rw [Units.val_mul, map_mul, map_mul, Units.val_mul, map_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    map_zpow₀, hp] at this
  exact mul_right_cancel₀ (zpow_ne_zero _ (Units.ne_zero _)) this

theorem sph_emb (i c : ℕ) (σ : LocalCorrespondence.Irr x n) (hin : i ≤ n) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (hχ : IsChi c ϖ χ)
    (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) (hP : IsPair χ i A B) (hA : Apart ϖ i A B)
    (hne : JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥) :
    ∃ C : Fin n → (x.Kˣ →* ℂˣ), IsOrderingOfConcatenation C A B ∧ HasNoNormLinkedPair C ∧ ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ ≠ 0 ∧ BorelFun σ C Λ := by
  obtain ⟨y, ⟨hy, hp, hm⟩, h0⟩ : ∃ y, (y ∈ JacquetModuleEigenspace σ i χ ∧
      (∀ j, 1 ≤ j → j ≤ i → GEv (hkQ σ i χ (lp j ϖ)) (chP (n := n) ϖ i A j) y) ∧
      ∀ j, 1 ≤ j → j ≤ n - i → GEv (hkQ σ i χ (lm i j ϖ)) (chM ϖ i B j) y) ∧ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Submodule.span_eq_bot.2 fun y hy => h y hy)
  have hF := fx_of_mem_jacquetEigenspace hy
  have hu : RamanujanSelberg.Unif x.v ϖ := hχ.1
  have hv : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := hu
  obtain ⟨ψ, hψ, hmono⟩ := best hF fun e => h0 (eq_zero_of_fixed_of_borelQuotient_eq_zero hin hu hF e)
  have hq : (Real.sqrt (x.q : ℝ) : ℂ) = sq x := rfl
  have hs := sq_ne (x := x)
  have e1 : (univ : Finset (Fin i)).val.map (fun a => cv ψ (f1 hin a)) = univ.val.map fun k => A k ϖ := by
    refine esymm_inj (by simp) fun j hj1 hj => ?_
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hj
    have : NeZero i := ⟨by omega⟩
    have e : ArtinGalois.CyclicBaseChangeInputs.lp (n := n) j ϖ = ArtinGaloisProofs.f43.dg ϖ fun a => a.val < j :=
      congrArg diagonalGL₂ (funext fun a => by split_ifs <;> rfl)
    have hk := blockOperator_sub_pow_eq_zero_of_genEigenvector (f1_blk hin) (f1_mono hin) hu hj (p := fun a => a.val < j) hin (fun _ => Iff.rfl)
      (fun a ha => ⟨⟨a.val, lt_of_lt_of_le ha hj⟩, rfl⟩) hy (e ▸ hp j hj1 hj)
    have hb := block_val hj (s := ((n : ℤ) - i))
      (fun a => by simp [ModulusExponent, f1]; ring) hψ hk
    rw [chP, hq, pow_mul _ j (n - i)] at hb
    rw [← Nat.cast_sub hin, _root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, ← pow_mul,
      div_eq_mul_inv, mul_comm (n - i) j] at hb
    exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hs) (inv_ne_zero (pow_ne_zero _ hs))) hb).symm
  have e2 : (univ : Finset (Fin (n - i))).val.map (fun a => cv ψ (f2 (n := n) (i := i) a)) = univ.val.map fun k => B k ϖ := by
    refine esymm_inj (by simp) fun j hj1 hj => ?_
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hj
    have : NeZero (n - i) := ⟨by omega⟩
    have e : lm (n := n) i j ϖ = ArtinGaloisProofs.f43.dg ϖ fun a => i ≤ a.val ∧ a.val < i + j :=
      congrArg diagonalGL₂ (funext fun a => by split_ifs <;> rfl)
    have hk := blockOperator_sub_pow_eq_zero_of_genEigenvector f2_blk f2_mono hu hj (p := fun a => i ≤ a.val ∧ a.val < i + j) hin
      (fun a => by show (i ≤ i + a.val ∧ i + a.val < i + j) ↔ a.val < j; omega)
      (fun a ha => ⟨⟨a.val - i, by omega⟩, Fin.ext (show i + (a.val - i) = a.val by omega)⟩) hy (e ▸ hm j hj1 hj)
    have hb := block_val hj (s := -(i : ℤ))
      (fun a => by show (n : ℤ) - 1 - 2 * ((i + a.val : ℕ) : ℤ) = ((n - i : ℕ) : ℤ) - 1 - 2 * a.val + -(i : ℤ)
                   rw [Nat.cast_sub hin]; push_cast; ring) hψ hk
    rw [chM, hq, neg_neg, zpow_natCast, ← pow_mul, mul_comm i j] at hb
    exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs)) hb).symm
  obtain ⟨p1, hp1⟩ := perm_of e1
  obtain ⟨p2, hp2⟩ := perm_of e2
  let e : Fin i ⊕ Fin (n - i) ≃ Fin n :=
    (Equiv.sumCongr p1 p2).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hin)))
  have el : ∀ k, e (.inl k) = f1 hin (p1 k) := fun k => Fin.ext (by simp [e, f1])
  have er : ∀ k, e (.inr k) = f2 (n := n) (i := i) (p2 k) := fun k => Fin.ext (by simp [e]; rfl)
  have cu : ∀ k, ((OccurringCharacter ψ k ϖ : ℂˣ) : ℂ) = cv ψ k := fun k => Cs_unif hF hψ k hv hχ.2.1
  refine ⟨OccurringCharacter ψ, ⟨e, fun k => ?_, fun k => ?_⟩, fun k l hkl H => ?_, borel_fun hψ⟩
  · rw [el]
    refine agree_of hv (fun u hu' => ?_) (by rw [cu, hp1])
    rw [Cs_unit hF hψ _ hu', if_neg (show ¬ i ≤ (f1 hin (p1 k)).val from Nat.not_le.2 (p1 k).isLt), hP.1 k _ hu']
  · rw [er]
    refine agree_of hv (fun u hu' => ?_) (by rw [cu, hp2])
    rw [Cs_unit hF hψ _ hu', if_pos (show i ≤ (f2 (n := n) (i := i) (p2 k)).val from Nat.le_add_right i _), hP.2 k _ hu']
  · have hn : ‖(ϖ : x.K)‖ = (qv x.v)⁻¹ := by rw [SymplecticTransfer.norm_of_val x.v hv, _root_.zpow_neg_one]
    have hc := H ϖ
    rw [cu, cu, hn] at hc
    have hq1 : 1 < qv x.v := one_lt_residueCard₇ x.v
    by_cases hs' : (k.val < i ↔ l.val < i)
    · have h1 := hmono k l hkl.le hs'
      rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (residueCard_pos₃ x.v))] at h1
      have h2 : 0 < ‖cv ψ l‖ := norm_pos_iff.2 (characterValue_ne_zero₂ l)
      have h3 : (qv x.v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
      nlinarith
    · have hk : k.val < i ∧ i ≤ l.val := by have := Fin.lt_def.1 hkl; omega
      obtain ⟨k', hk'⟩ := p1.surjective ⟨k.val, hk.1⟩
      obtain ⟨l', hl'⟩ := p2.surjective ⟨l.val - i, by omega⟩
      have ek : f1 hin (p1 k') = k := by rw [hk']; rfl
      have el' : f2 (n := n) (i := i) (p2 l') = l := by rw [hl']; exact Fin.ext (show i + (l.val - i) = l.val by omega)
      have hB : ∀ u : x.K, Valued.v u = 1 → B l' u = 1 := fun u hu' => by
        have hu0 : u ≠ 0 := (Valuation.ne_zero_iff Valued.v).1 (by rw [hu']; exact one_ne_zero)
        have hn1 : ‖((Units.mk0 u hu0 : x.Kˣ) : x.K)‖ = 1 := by
          rw [SymplecticTransfer.norm_of_val x.v (k := 0) (by rw [Units.val_mk0, hu']; rfl)]; simp
        have := H (Units.mk0 u hu0)
        rw [Cs_unit hF hψ _ (by rw [Units.val_mk0]; exact hu'), Cs_unit hF hψ _ (by rw [Units.val_mk0]; exact hu'),
          if_neg (Nat.not_le.2 hk.1), if_pos hk.2, hn1, Complex.ofReal_one, mul_one, Units.val_mk0] at this
        rw [hP.2 l' u hu', ← this]
      refine (hA k' l' hB).2.2 ?_
      rw [← hp1 k', ← hp2 l', ek, el', hc, show (x.q : ℂ) = (qv x.v : ℂ) from rfl]
      rw [Complex.ofReal_inv, mul_comm (cv ψ l), mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (residueCard_pos₃ x.v).ne')]

end ArtinGaloisProofs.BorelFunctionalGoodOrdering

theorem ArtinGalois.PrincipalSeriesJacquet.sphEmb_holds : ArtinGalois.PrincipalSeriesJacquet.SphEmb := by
  unfold ArtinGalois.PrincipalSeriesJacquet.SphEmb
  intro x n i c σ hin _ ϖ χ hχ A B hP hA hne
  exact ArtinGaloisProofs.BorelFunctionalGoodOrdering.sph_emb i c σ hin ϖ χ hχ A B hP hA hne

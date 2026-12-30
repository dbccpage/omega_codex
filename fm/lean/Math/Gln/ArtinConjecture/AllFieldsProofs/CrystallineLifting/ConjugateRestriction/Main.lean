import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.FrobeniusOccurrence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugateRestriction.FixedElements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugateRestriction.Restriction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Matrix Polynomial
open Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineTwistRestriction
open ThetaMeasures.CrystallinePath ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mTop_pos (hn : 1 ≤ n) (h : Fin (n + 1) → ℤ) (w : ℕ)
    (hg : ∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) : 1 ≤ mTop h w := by
  have key : ∀ j, ∀ hj : j < n + 1, h ⟨j, hj⟩ + 2 * (j : ℤ) ≤ h 0 := by
    intro j
    induction j with
    | zero => intro hj; simp
    | succ j ih =>
      intro hj
      have := hg ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
      have := ih (by omega)
      push_cast; omega
  have h1 := key n (Nat.lt_succ_self n)
  have h2 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  simp only [mTop]
  rw [show Fin.last n = ⟨n, Nat.lt_succ_self n⟩ from rfl]
  omega

theorem small_deRham_iota_of_small {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : PadicHodge.BmaxPlusWithCoefficients p A →+* PadicHodge.BdRPlusWithCoefficients p A} (hι : PadicHodge.IsIota p A ι)
    (κ b : ℕ) (y : PadicHodge.BmaxPlusWithCoefficients p A) (h : PadicHodge.IsPowMultipleOfAmax p A 0 ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ b * y)) :
    PadicHodge.IsSmallInDeRham p A κ 0 ((p : PadicHodge.BdRPlusWithCoefficients p A) ^ (b + κ) * ι y) := by
  obtain ⟨z, hz⟩ := h
  have := hι.2 κ ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ (b + κ) * y) ⟨z, by
    rw [pow_add, mul_comm ((p : PadicHodge.BmaxPlusWithCoefficients p A) ^ b), mul_assoc, hz, pow_zero, one_mul]⟩
  rwa [map_mul, map_pow, map_natCast] at this

theorem smul_charpoly {N : ℕ} {F : Type} [Field F] [Infinite F] (A : Matrix (Fin N) (Fin N) F) {c : F} (hc : c ≠ 0) (x : F) :
    (c • A).charpoly.eval x = c ^ N * A.charpoly.eval (c⁻¹ * x) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have : Matrix.scalar (Fin N) x - c • A = c • (Matrix.scalar (Fin N) (c⁻¹ * x) - A) := by
    ext i j
    by_cases e : i = j <;> simp [e, mul_sub, hc]
  rw [this, Matrix.det_smul, Fintype.card_fin]

theorem charpoly_twist {N : ℕ} (h : Fin N → ℤ) (w : ℕ) (k : ℤ) (a : Fin N → PadicAlgCl p)
    (A : Matrix (Fin N) (Fin N) (PadicAlgCl p)) (hA : A.charpoly = frobPolyC p h w k a) :
    ((p : PadicAlgCl p) ^ (-(2 * k)) • A).charpoly = frobPoly p h w a := by
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Polynomial.funext fun x => ?_
  rw [smul_charpoly A (zpow_ne_zero _ hp), hA]
  simp only [frobPolyC, frobPoly, eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, mul_sub, Finset.mul_sum]
  have ec : ((p : PadicAlgCl p) ^ (-(2 * k))) ^ N * (((p : PadicAlgCl p) ^ (-(2 * k)))⁻¹ * x) ^ N = x ^ N := by
    rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hp), one_mul]
  rw [ec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  set c := (p : PadicAlgCl p) ^ (-(2 * k)) with hc
  have hc0 : c ≠ 0 := zpow_ne_zero _ hp
  have e1 : c ^ N * (c⁻¹) ^ (N - (i.val + 1)) = c ^ (i.val + 1) := by
    have : c ^ N = c ^ (i.val + 1) * c ^ (N - (i.val + 1)) := by
      rw [← pow_add]; congr 1; have := i.2; omega
    rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, mul_one]
  have e2 : (p : PadicAlgCl p) ^ (2 * k * (i.val + 1) - ShiftedDoublePartialSum h w (i.val + 1)) * c ^ (i.val + 1) =
      (p : PadicAlgCl p) ^ (-ShiftedDoublePartialSum h w (i.val + 1)) := by
    rw [hc, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]; congr 1; push_cast; ring
  rw [← e2, ← e1, mul_pow]; ring

theorem le_of_tower₁₄ {𝒦 𝒦' : PField p} (h : IsGaloisTower₂ 𝒦 𝒦') : 𝒦 ≤ 𝒦' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

def Data (𝒦₁ E : PField p) (h : Fin (n + 1) → ℤ) (w : ℕ) (a : Fin (n + 1) → PadicHodge.OE E)
    (ρ : PadicHodge.LRep p (n + 1)) : Prop :=
  (∃ (e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) (P P' M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))),
    IsEmbeddingIdempotentPair E e₀ e₁ ∧ P.map (PadicHodge.mφ p _).B = P * IdempotentGluedFrobeniusMatrix E e₀ e₁ h w a ∧
    M.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • M ∧
    PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ ∧ (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) ∧
    P' * P = PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) ∧
    ActOn E 𝒦₁.fixingSubgroup (2 * mTop h w) ρ (P' * M)) ∧
  IsCompanionCrystallineRep 𝒦₁ E h w (fun i => (a i : PadicAlgCl p)) (twE ρ (h 0 + w))

set_option maxHeartbeats 1000000 in
theorem construct (h0 : Lemma1 p) (h1 : ExistsEmbeddingIdempotentPair p) (h2 : NPeriods p) (h3 : NDwork p) (h4 : NFrobBasis p)
    (h5 : NPerturb p) (h6 : NAction p) (h7 : ActionRepIsCrystalline p) (h8 : NCharpoly p) (h9 : TwistStep p) (h10 : UnbrokenOfPoly p)
    (hn : 1 ≤ n) (h : Fin (n + 1) → ℤ) (w : ℕ) (hg : ∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) :
    ∃ κ m₀ : ℕ, ∀ (𝒦₁ : PField p) (u' : PadicAlgCl p), FiniteDimensional ℚ_[p] 𝒦₁ → K0 p ≤ 𝒦₁ → u' ∈ 𝒦₁ →
      (∃ r d, PadicHodge.aD p (PadicHodge.tm (PadicHodge.pb p)) - PadicHodge.G.fD p u' = (p : PadicHodge.BdRPlus p) ^ m₀ * PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d) →
      ∀ (E : PField p) (a : Fin (n + 1) → PadicHodge.OE E), IsTotallyRamifiedCoefficientField₂ E → IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p)) →
        ∃ ρ, Data 𝒦₁ E h w a ρ := by
  have hm := mTop_pos hn h w hg
  obtain ⟨c, b₀, hc, hD⟩ := h3 n h w hn hg
  obtain ⟨b, hF⟩ := h4 n h w hn hg b₀
  obtain ⟨C, hL⟩ := h0 (n + 1) (mTop h w) hm (b + 3 * mTop h w)
  obtain ⟨κ, m₀, k, hP⟩ := h5 n h w hn hg c b₀ C hc
  refine ⟨κ, m₀, fun 𝒦₁ u' hfd hK hu ⟨r, d, hap⟩ E a hE ha => ?_⟩
  have := hE.1
  have hA : PadicHodge.Coef p (PadicHodge.OE E) := PadicHodge.integers_isCoefficientRing E
  have hd := PadicHodge.drs _ hA
  obtain ⟨ι, hιI, hι⟩ := hd.iota
  obtain ⟨e₀, e₁, he⟩ := h1 E hE
  obtain ⟨Z, Y, hZ, hZY⟩ := h2 n h w hn hg E a e₀ e₁ hE ha he
  obtain ⟨Xm, hX1, hX2, hX3, hX4⟩ := hD E a e₀ e₁ hE ha he
  have hF' := hF E a e₀ e₁ Z Y Xm hE ha he hZ hZY hX2 hX3 hX4
  simp only at hF'
  set P := (Z.map (PadicHodge.mφ p (PadicHodge.OE E)).R).map (PadicHodge.rB p _) * Xm.val with hPdef
  obtain ⟨hφP, ⟨P', hP'P, hbP, hbP'⟩, W, hW⟩ := hF'
  set X' := (XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u'))) with hX'
  set η := Xm⁻¹.val.map ι * X' - 1 with hη
  have hsη : ∀ i j, PadicHodge.IsSmallInDeRham p _ (3 * mTop h w) C (η i j) :=
    hP u' r d hap E a e₀ e₁ Xm ι hE ha he hι hX1 hX4
  have hT : P'.map ι * P.map ι = PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ mTop h w •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E))) := by
    rw [← Matrix.map_mul, hP'P]
    ext i j
    by_cases e : i = j <;> simp [e, ← hι]
  obtain ⟨Xl, hXl, -, ⟨W₁, hW₁⟩, -⟩ := hL E hE.1 (P.map ι) (P'.map ι) η hT
    (fun i j => small_deRham_iota_of_small hιI (3 * mTop h w) b _ (hbP i j))
    (fun i j => small_deRham_iota_of_small hιI (3 * mTop h w) b _ (hbP' i j)) hsη
  set M := PadicHodge.tB p (PadicHodge.OE E) ^ mTop h w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))) + Xl with hM
  have hmain : P.map (PadicHodge.iota p _) * (Xm⁻¹.val.map (PadicHodge.iota p _) * X') * P'.map (PadicHodge.iota p _) * M.map (PadicHodge.iota p _) =
      PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • W₁.val := by
    rw [← hW₁, ← hι, hη, add_sub_cancel]
  obtain ⟨ρ, hρ, hρE, hact⟩ := h6 n h w k 𝒦₁ u' hn hg hfd hK hu E a e₀ e₁ P P' Xl Xm W W₁ ι hE ha he hι hφP hP'P
    hW hXl hmain
  have hMφ : M.map (PadicHodge.mφ p _).B = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ mTop h w • M := by
    have ht := (PadicHodge.max _ hA).t_phi
    rw [hM, Matrix.map_add _ (fun x y => map_add _ x y), hXl, smul_add]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp [ht, mul_pow]
  have hX'fix : ∀ g ∈ 𝒦₁.fixingSubgroup, X'.map (PadicHodge.gD _ g) = X' := fun g hgK => by
    have hf : ∀ x ∈ 𝒦₁, g x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgK
    obtain ⟨s0, s1⟩ := sigma_e hE he (g := g) (fun x hx => hf x (hK hx))
    exact X'_fix hA s0 s1 h w a k u' (hf u' hu) ι hι
  have hNC : DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w) * X' * P'.map (PadicHodge.iota p _) *
      M.map (PadicHodge.iota p _) = PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • (W⁻¹ * W₁).val := by
    set D := DiagonalPowerCombination (PadicHodge.coeffAinfToBdRPlus p _ e₀) (PadicHodge.coeffAinfToBdRPlus p _ e₁) (PadicHodge.xiD p (PadicHodge.OE E)) (weightGapFirstEmbedding h w) (weightGapSecondEmbedding h w)
    have hW' : P.map (PadicHodge.iota p _) * Xm⁻¹.val.map (PadicHodge.iota p _) = W.val * D := by
      rw [← hW, ← hι]; exact Matrix.map_mul.symm
    have e : W.val * (D * X' * P'.map (PadicHodge.iota p _) * M.map (PadicHodge.iota p _)) =
        PadicHodge.iota p (PadicHodge.OE E) (PadicHodge.tB p (PadicHodge.OE E)) ^ (2 * mTop h w) • W₁.val := by
      rw [← hmain]; simp only [← Matrix.mul_assoc]; rw [← hW']
    rw [Units.val_mul, ← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  obtain ⟨hcr, hFm⟩ := h7 n h w 𝒦₁ hn hg hfd hK E a e₀ e₁ P P' M X' (W⁻¹ * W₁) ρ hE ha he hφP hP'P hMφ hX'fix hNC
    hρ hρE hact
  refine ⟨ρ, ⟨e₀, e₁, P, P', M, he, hφP, hMφ, hρ, hρE, hP'P, hact⟩, ?_⟩
  set c' : ℤ := h 0 + w
  set A := CompanionMatrixFirstRow (fun i => (a i : PadicAlgCl p)) * Matrix.diagonal (fun i => (p : PadicAlgCl p) ^ (weightGapFirstEmbedding h w i + weightGapSecondEmbedding h w i))
  obtain ⟨tc, tF⟩ := h9 𝒦₁ (n + 1) ρ _ c' hfd hcr
  have hpE : ∀ z : ℤ, (p : PadicAlgCl p) ^ z ∈ E := fun z => zpow_mem (natCast_mem E p) z
  have hAE : ∀ i j, ((p : PadicAlgCl p) ^ (-(2 * c')) • A) i j ∈ E := fun i j => by
    refine mul_mem (hpE _) ?_
    simp only [A, Matrix.mul_diagonal, CompanionMatrixFirstRow, Matrix.of_apply]
    refine mul_mem ?_ (pow_mem (natCast_mem E p) _)
    split_ifs <;> first | exact (ha.1 j).1 | exact one_mem E | exact zero_mem E
  have hA₀ : ((p : PadicAlgCl p) ^ (-(2 * c')) • A).charpoly = frobPoly p h w (fun i => (a i : PadicAlgCl p)) :=
    charpoly_twist h w c' _ A (h8 n h w _ hn hg)
  have hwt : IsCrysW 𝒦₁ (wt h w) (twE ρ c') := by
    have : wt (p := p) h w = fun γ i => wt h w γ i + c' - c' := by funext γ i; ring
    rw [this]; exact tc
  have hF2 : ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦₁.fixingSubgroup f → EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦₁.fixingSubgroup (twE ρ c') f
      (((p : PadicAlgCl p) ^ (-(2 * c')) • A) ^ (f / 2)) := fun f hf => by
    obtain ⟨e, rfl⟩ := even_of_residueDegreeDvd_of_le hK hf
    have := tF (e + e) _ (hFm (e + e) hf)
    rw [_root_.smul_pow, ← zpow_natCast, ← zpow_mul]
    convert this using 3
    rw [show (e + e) / 2 = e by omega]; push_cast; ring
  refine ⟨fun g hgK i j => ?_, hwt, ⟨_, hAE, hA₀, hF2⟩, h10 n h w hn hg 𝒦₁ E _ _ _ hfd hK hE ha hAE hA₀ hF2⟩
  have e1 : (twE ρ c' g).val = ((PadicHodge.epsL g ^ c' : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) • (ρ g).val := by
    rw [Algebra.smul_def]; rfl
  rw [e1, Matrix.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val]
  refine mul_mem (zpow_mem ?_ _) (hρE g hgK i j)
  show algebraMap ℤ_[p] (PadicHodge.Qp p) _ ∈ E
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicHodge.Qp p)]
  exact E.algebraMap_mem _

end ArtinAllFieldsProofs.CrystallineTwistRestriction

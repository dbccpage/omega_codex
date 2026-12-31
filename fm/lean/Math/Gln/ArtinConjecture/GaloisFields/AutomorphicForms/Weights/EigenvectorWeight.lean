import Gln.ArtinConjecture.GaloisFields.RealGroups.AlgebraicExtension.Existence
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.DominanceNormBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField UnitaryBaseChange.UClH UnitaryTraceComparison.Wt
open scoped Classical Matrix
open WeilDeligneTheory (Mat)
noncomputable section
namespace ArtinGaloisProofs.WeightsAbovePlaces
variable {K : Type} [Field K] [NumberField K]

theorem vanish {σ : Type} [Fintype σ] (P : MvPolynomial ((K →+* ℂ) × σ) ℂ)
    (h : ∀ x : σ → K, MvPolynomial.eval (fun s => s.1 (x s.2)) P = 0) (z : (K →+* ℂ) × σ → ℂ) :
    MvPolynomial.eval z P = 0 := by
  let B := NumberField.canonicalEmbedding.latticeBasis K
  let f : (K →+* ℂ) × σ → MvPolynomial (Module.Free.ChooseBasisIndex ℤ (𝓞 K) × σ) ℂ := fun s =>
    ∑ i, MvPolynomial.C (B i s.1) * MvPolynomial.X (i, s.2)
  have ev : ∀ c, MvPolynomial.eval c (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun s => ∑ i, B i s.1 * c (i, s.2)) P := fun c => by
    rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
    congr 2
    ext s
    simp [f]
  have h0 : MvPolynomial.bind₁ f P = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun q : ℚ => (q : ℂ)) (fun _ => UnitaryTraceFormula.RationalDefiniteModel.rat_inf) fun c hc => ?_
    choose q hq using fun p => hc p (Set.mem_univ _)
    rw [map_zero, ev]
    refine Eq.trans ?_ (h fun s => ∑ i, NumberField.integralBasis K i * (q (i, s) : K))
    congr 2
    ext s
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_ratCast, ← hq, NumberField.canonicalEmbedding.latticeBasis_apply]
    rfl
  have e : z = fun s => ∑ i, B i s.1 * (B.repr (fun τ => z (τ, s.2)) i) := funext fun s => by
    have := congrFun (B.sum_repr fun τ => z (τ, s.2)) s.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [e, ← ev (fun p => B.repr (fun τ => z (τ, p.2)) p.1), h0, map_zero]

theorem emb_sep (m : (K →+* ℂ) → ℤ) (h : ∀ x : K, x ≠ 0 → ∏ τ : K →+* ℂ, τ x ^ m τ = 1) : m = 0 := by
  let p : (K →+* ℂ) → ℕ := fun τ => (m τ).toNat + 1
  let q : (K →+* ℂ) → ℕ := fun τ => (-m τ).toNat + 1
  let P : MvPolynomial ((K →+* ℂ) × Unit) ℂ :=
    (∏ τ, MvPolynomial.X (τ, ()) ^ p τ) - ∏ τ, MvPolynomial.X (τ, ()) ^ q τ
  have hP : ∀ z, MvPolynomial.eval z P = 0 := vanish P fun x => by
    simp only [P, map_sub, map_prod, map_pow, MvPolynomial.eval_X]
    by_cases h0 : x () = 0
    · simp [h0, p, q]
    rw [sub_eq_zero]
    have e : ∀ τ : K →+* ℂ, τ (x ()) ^ p τ = τ (x ()) ^ q τ * τ (x ()) ^ m τ := fun τ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ((map_ne_zero τ).2 h0)]
      congr 1
      simp only [p, q]; omega
    rw [Finset.prod_congr rfl fun τ _ => e τ, Finset.prod_mul_distrib, h _ h0, mul_one]
  funext τ₀
  have h2 := hP fun s => if s.1 = τ₀ then 2 else 1
  simp only [P, map_sub, map_prod, map_pow, MvPolynomial.eval_X, ite_pow, one_pow, Finset.prod_ite_eq',
    Finset.mem_univ, if_true, sub_eq_zero] at h2
  have h3 : (2 : ℕ) ^ p τ₀ = 2 ^ q τ₀ := by exact_mod_cast h2
  have := Nat.pow_right_injective (le_refl 2) h3
  simp only [p, q] at this
  show m τ₀ = 0
  omega

theorem sep_torus {N : ℕ} (m : (K →+* ℂ) → Fin N → ℤ)
    (h : ∀ t : Fin N → Kˣ, ∏ τ : K →+* ℂ, ∏ a, τ (t a : K) ^ m τ a = 1) : m = 0 := by
  funext τ a
  refine congrFun (emb_sep (fun τ => m τ a) fun x hx => ?_) τ
  refine Eq.trans (Finset.prod_congr rfl fun τ _ => ?_) (h (Function.update 1 a (Units.mk0 x hx)))
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [Function.update_of_ne hb]
  · simp

section tensor
variable {J : Type} [Fintype J] {dd : J → ℕ}

def pair (x : ∀ j, Fin (dd j) → ℂ) (y : (∀ j, Fin (dd j)) → ℂ) : ℂ := ∑ p, (∏ j, x j (p j)) * y p

theorem exists_pair_update_eq_dotProduct (x : ∀ j, Fin (dd j) → ℂ) (y : (∀ j, Fin (dd j)) → ℂ) (j : J) :
    ∃ Y : Fin (dd j) → ℂ, ∀ v, pair (Function.update x j v) y = v ⬝ᵥ Y := by
  refine ⟨fun a => ∑ p, if p j = a then (∏ k ∈ Finset.univ.erase j, x k (p k)) * y p else 0, fun v => ?_⟩
  simp only [pair, dotProduct, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [Function.update_self, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem pair_zero (S : ∀ j, Set (Fin (dd j) → ℂ)) (hS : ∀ j Y, (∀ v ∈ S j, v ⬝ᵥ Y = 0) → Y = 0)
    (y : (∀ j, Fin (dd j)) → ℂ) (h : ∀ x, (∀ j, x j ∈ S j) → pair x y = 0) : y = 0 := by
  have key : ∀ s : Finset J, ∀ x, (∀ j ∉ s, x j ∈ S j) → pair x y = 0 := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun x hx => h x fun j => hx j (by simp)
    | insert j s hj ih =>
      intro x hx
      obtain ⟨Y, hY⟩ := exists_pair_update_eq_dotProduct x y j
      have : Y = 0 := hS j Y fun v hv => by
        rw [← hY]
        refine ih _ fun k hk => ?_
        by_cases e : k = j
        · subst e; rw [Function.update_self]; exact hv
        · rw [Function.update_of_ne e]; exact hx k (by simp [e, hk])
      rw [← Function.update_eq_self j x, hY, this, dotProduct_zero]
  funext p
  have := key Finset.univ (fun j => Pi.single (p j) 1) fun j hj => absurd (Finset.mem_univ j) hj
  rw [pair, Finset.sum_eq_single p] at this
  · simpa using this
  · intro q _ hq
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · simp

theorem pair_mul (w : ∀ j, Fin (dd j) → ℂ) (A : ∀ j, Mat (dd j) ℂ) (y : (∀ j, Fin (dd j)) → ℂ) :
    pair (fun j => w j ᵥ* A j) y = pair w (fun p => ∑ q, (∏ j, A j (p j) (q j)) * y q) := by
  simp only [pair, Matrix.vecMul, dotProduct, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_assoc _ _ _

theorem pair_smul (c : J → ℂ) (x : ∀ j, Fin (dd j) → ℂ) (y : (∀ j, Fin (dd j)) → ℂ) :
    pair (fun j => c j • x j) y = (∏ j, c j) * pair x y := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

end tensor

theorem cov_span {n d : ℕ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} {a : Fin n → ℤ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) {w : Fin d → ℂ}
    (hw0 : w ≠ 0) (Y : Fin d → ℂ) (hY : ∀ g : GL (Fin n) ℂ, Gd g.val → (w ᵥ* ξ g) ⬝ᵥ Y = 0) : Y = 0 := by
  have hall : ∀ g : GL (Fin n) ℂ, cf ξ w Y g = 0 := by
    obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ h.1 w Y
    refine dens hP fun g hg => ?_
    show w ⬝ᵥ (ξ g *ᵥ Y) = 0
    rw [Matrix.dotProduct_mulVec]; exact hY g hg
  have hsp := orb_span (transposeRep_irreducible h.2.1) hw0
  have key : ∀ x ∈ Submodule.span ℂ (Set.range fun g => trR ξ g *ᵥ w), x ⬝ᵥ Y = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      show (trR ξ g *ᵥ w) ⬝ᵥ Y = 0
      rw [transposeRep_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      exact hall (gT g)
    | zero => simp
    | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  rw [hsp] at key
  ext i
  simpa [single_dotProduct] using key (Pi.single i 1) Submodule.mem_top

theorem eig_wt {N : ℕ} {J : Type} [Fintype J] {dd : J → ℕ} (e : J → (K →+* ℂ)) (he : Function.Bijective e)
    (a : (K →+* ℂ) → Fin N → ℤ) (ξ : ∀ j, GL (Fin N) ℂ →* Mat (dd j) ℂ) (hξ : ∀ j, DefiniteUnitaryGroup.IsHighestWeightRep (a (e j)) (ξ j))
    (M : (K →+* ℂ) → Fin N → ℤ) (y : (∀ j, Fin (dd j)) → ℂ) (hy : y ≠ 0)
    (h : ∀ γ : GL (Fin N) K, γ.val.BlockTriangular id → ∀ p,
      (∑ q, (∏ j, ξ j (Matrix.GeneralLinearGroup.map (e j) γ) (p j) (q j)) * y q) =
        (∏ τ : K →+* ℂ, ∏ i, τ (γ.val i i) ^ M τ i) * y p) : a = M := by
  have fix : ∀ k : (K →+* ℂ) → GL (Fin N) ℂ, (∀ τ, (k τ).val.BlockTriangular id) → (∀ τ i, (k τ).val i i = 1) →
      ∀ p, (∑ q, (∏ j, ξ j (k (e j)) (p j) (q j)) * y q) = y p := by
    intro k hk hk1 p
    have hA : ArtinGaloisProofs.ExtensionToEmbeddingProduct.IsRegularFunction₂ fun k : (K →+* ℂ) → GL (Fin N) ℂ => ∑ q, (∏ j, ξ j (k (e j)) (p j) (q j)) * y q := by
      refine ArtinGaloisProofs.ExtensionToEmbeddingProduct.isRegularFunction_sum _ _ fun q _ => ArtinGaloisProofs.ExtensionToEmbeddingProduct.IsRegularFunction₂.mul ?_ (ArtinGaloisProofs.ExtensionToEmbeddingProduct.isRegularFunction_const _)
      refine ArtinGaloisProofs.ExtensionToEmbeddingProduct.isRegularFunction_prod _ _ fun j _ => ?_
      obtain ⟨⟨m, P, hP⟩, -, -⟩ := hξ j
      exact ArtinGaloisProofs.ExtensionToEmbeddingProduct.isRegularFunction_representation_entry (ξ j) P hP (fun k => k (e j)) (fun c d => ArtinGaloisProofs.ExtensionToEmbeddingProduct.isRegularFunction_entry _ c d)
        (fun c d => ArtinGaloisProofs.ExtensionToEmbeddingProduct.isRegularFunction_inv_entry _ c d) _ _
    obtain ⟨P, m, hP⟩ := hA
    let f : (K →+* ℂ) × Fin N × Fin N → MvPolynomial ((K →+* ℂ) × (Fin N × Fin N)) ℂ := fun s =>
      if s.2.1 < s.2.2 then MvPolynomial.X s else if s.2.1 = s.2.2 then 1 else 0
    have ev : ∀ z, MvPolynomial.eval z (MvPolynomial.bind₁ f P - MvPolynomial.C (y p)) = MvPolynomial.eval
        (fun s => if s.2.1 < s.2.2 then z s else if s.2.1 = s.2.2 then 1 else 0) P - y p := fun z => by
      rw [map_sub, MvPolynomial.eval_C, ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval,
        MvPolynomial.aeval_bind₁]
      congr 3
      ext s
      simp only [f]; split_ifs <;> simp
    have hco : ∀ k : (K →+* ℂ) → GL (Fin N) ℂ, (∀ τ, (k τ).val.BlockTriangular id) → (∀ τ i, (k τ).val i i = 1) →
        MvPolynomial.eval (fun s : (K →+* ℂ) × Fin N × Fin N =>
          if s.2.1 < s.2.2 then (k s.1).val s.2.1 s.2.2 else if s.2.1 = s.2.2 then 1 else 0) P =
        ∑ q, (∏ j, ξ j (k (e j)) (p j) (q j)) * y q := fun k hk hk1 => by
      refine Eq.trans ?_ (hP k).symm
      rw [show ArtinGaloisProofs.ExtensionToEmbeddingProduct.dd k = 1 from Finset.prod_eq_one fun τ _ => by
        rw [Matrix.det_of_isUpperTriangular (hk τ)]; simp [hk1], one_pow, div_one]
      congr 2
      ext ⟨τ, i, j⟩
      simp only [ArtinGaloisProofs.ExtensionToEmbeddingProduct.co]
      rcases lt_trichotomy i j with l | l | l
      · rw [if_pos l]
      · subst l; simp [hk1]
      · rw [if_neg l.not_gt, if_neg l.ne']; exact (hk τ l).symm
    have hv := vanish (MvPolynomial.bind₁ f P - MvPolynomial.C (y p)) (fun x => ?_) fun s => (k s.1).val s.2.1 s.2.2
    · rw [ev, sub_eq_zero] at hv
      rw [← hco k hk hk1]; exact hv
    · let u : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => if i < j then x (i, j) else if i = j then 1 else 0
      have ut : u.BlockTriangular id := fun i j hij => by
        simp only [id] at hij; simp [u, hij.not_gt, hij.ne']
      have ud : u.det ≠ 0 := by rw [Matrix.det_of_isUpperTriangular ut]; simp [u]
      let γ : GL (Fin N) K := Matrix.GeneralLinearGroup.mkOfDetNeZero u ud
      have gv : γ.val = u := rfl
      rw [ev, sub_eq_zero]
      have h1 := (hco (fun τ => Matrix.GeneralLinearGroup.map τ γ)
        (fun τ i j hij => by show τ (u i j) = 0; rw [ut hij, map_zero])
        (fun τ i => by show τ (u i i) = 1; simp [u])).trans (h γ ut p)
      have h2 : (∏ τ : K →+* ℂ, ∏ i, τ (γ.val i i) ^ M τ i) = 1 := by simp [gv, u]
      rw [h2, one_mul] at h1
      rw [← h1]
      congr 2
      ext ⟨τ, i, j⟩
      by_cases l : i < j
      · simp only [if_pos l]; show τ (x (i, j)) = τ (u i j); simp [u, l]
      · simp only [if_neg l]
  choose w hw0 hwL hwT using fun j => ArtinGaloisProofs.B3weyl.ex_cov (hξ j)
  have hne : pair w y ≠ 0 := fun h0 => hy <| pair_zero (fun j => {v | ∃ g : GL (Fin N) ℂ, Gd g.val ∧ v = w j ᵥ* ξ j g})
    (fun j Y hY => cov_span (hξ j) (hw0 j) Y fun g hg => hY _ ⟨g, hg, rfl⟩) y fun x hx => by
      choose g hg hxg using hx
      have hd : ∀ j, ∃ (s : Fin N → ℂˣ) (u : GL (Fin N) ℂ), u.val.BlockTriangular id ∧ (∀ i, u.val i i = 1) ∧
          x j = ch (a (e j)) s • (w j ᵥ* ξ j u) := fun j => by
        obtain ⟨L, l1, l2, l3⟩ := ex_L (g j) (hg j)
        let b := L * g j
        have bne : ∀ i, b.val i i ≠ 0 := fun i => by
          have := DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne b
          rw [Matrix.det_of_isUpperTriangular (show b.val.BlockTriangular id from l3)] at this
          exact Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
        let s : Fin N → ℂˣ := fun i => Units.mk0 _ (bne i)
        have si : ∀ i, ((s i)⁻¹ : ℂˣ).val = (b.val i i)⁻¹ := fun i => Units.val_inv_eq_inv_val _
        refine ⟨s, (dg s)⁻¹ * b, ?_, ?_, ?_⟩
        · rw [← map_inv, Units.val_mul, diagonalGL_val₃]
          intro i k hik; rw [Matrix.diagonal_mul]; simp [show b.val i k = 0 from l3 hik]
        · intro i; rw [← map_inv, Units.val_mul, diagonalGL_val₃, Matrix.diagonal_mul, Pi.inv_apply, si]
          exact inv_mul_cancel₀ (bne i)
        · rw [← Matrix.smul_vecMul, ← hwT j s, Matrix.vecMul_vecMul, ← map_mul, mul_inv_cancel_left, hxg j,
            map_mul, ← Matrix.vecMul_vecMul, hwL j L l1 l2]
      choose s u hu hu1 hxu using hd
      rw [funext hxu, pair_smul, pair_mul]
      let k : (K →+* ℂ) → GL (Fin N) ℂ := fun τ => u ((Equiv.ofBijective e he).symm τ)
      have hk : ∀ j, k (e j) = u j := fun j => by
        show u ((Equiv.ofBijective e he).symm ((Equiv.ofBijective e he) j)) = u j
        rw [Equiv.symm_apply_apply]
      have := fix k (fun τ => hu _) (fun τ i => hu1 _ i)
      simp only [hk] at this
      simp [this, h0]
  have := sep_torus (fun τ => a τ - M τ) fun t => by
    let γ : GL (Fin N) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i => (t i : K))
      (by simp [Matrix.det_diagonal, Finset.prod_ne_zero_iff])
    have gv : γ.val = Matrix.diagonal fun i => (t i : K) := rfl
    have gm : ∀ τ : K →+* ℂ, Matrix.GeneralLinearGroup.map τ γ = dg fun i => Units.map τ.toMonoidHom (t i) :=
      fun τ => Units.ext (by
        rw [diagonalGL_val₃]; ext i k
        show τ (γ.val i k) = _
        rw [gv]; by_cases l : i = k <;> simp [l])
    have hp := pair_mul w (fun j => ξ j (Matrix.GeneralLinearGroup.map (e j) γ)) y
    rw [show (fun p => ∑ q, (∏ j, ξ j (Matrix.GeneralLinearGroup.map (e j) γ) (p j) (q j)) * y q) = fun p =>
      (∏ τ : K →+* ℂ, ∏ i, τ (γ.val i i) ^ M τ i) * y p from funext (h γ (by rw [gv]; exact Matrix.blockTriangular_diagonal _))] at hp
    simp only [gm, hwT, pair_smul, torusCharacter_apply] at hp
    rw [show pair w (fun p => (∏ τ : K →+* ℂ, ∏ i, τ (γ.val i i) ^ M τ i) * y p) =
      (∏ τ : K →+* ℂ, ∏ i, τ (γ.val i i) ^ M τ i) * pair w y by simp [pair, Finset.mul_sum, mul_left_comm]] at hp
    have hp' := mul_right_cancel₀ hne hp
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at hp'
    rw [Fintype.prod_bijective e he _ (fun τ => ∏ i, τ (t i : K) ^ a τ i) fun j => rfl] at hp'
    simp only [Pi.sub_apply]
    calc ∏ τ : K →+* ℂ, ∏ i, τ (t i : K) ^ (a τ i - M τ i)
        = (∏ τ : K →+* ℂ, ∏ i, τ (t i : K) ^ a τ i) / ∏ τ : K →+* ℂ, ∏ i, τ (t i : K) ^ M τ i := by
          simp only [zpow_sub₀ ((map_ne_zero _).2 (Units.ne_zero _)), Finset.prod_div_distrib]
      _ = 1 := by
        rw [hp']; simp only [gv, Matrix.diagonal_apply_eq]
        refine div_self ?_
        simp [Finset.prod_ne_zero_iff, zpow_ne_zero]
  funext τ i
  exact sub_eq_zero.1 (congrFun (congrFun this τ) i)

end ArtinGaloisProofs.WeightsAbovePlaces

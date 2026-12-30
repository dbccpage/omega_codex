import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.Comparison
set_option autoImplicit false
open NumberField Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RepresentationPolynomialMatch
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass

set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def Pol (f : ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ) : Prop :=
  ∃ Q : MvPolynomial ((K →+* ℂ) × Fin N × Fin N) ℂ, ∀ z, f z = MvPolynomial.eval (fun x => z x.1 x.2.1 x.2.2) Q

theorem Pol.mul {f g : ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ} : Pol f → Pol g → Pol fun z => f z * g z
  | ⟨Q, hQ⟩, ⟨R, hR⟩ => ⟨Q * R, fun z => by simp [hQ, hR]⟩

theorem Pol.sub {f g : ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ} : Pol f → Pol g → Pol fun z => f z - g z
  | ⟨Q, hQ⟩, ⟨R, hR⟩ => ⟨Q - R, fun z => by simp [hQ, hR]⟩

theorem Pol.pow {f : ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ} (n : ℕ) : Pol f → Pol fun z => f z ^ n
  | ⟨Q, hQ⟩ => ⟨Q ^ n, fun z => by simp [hQ]⟩

theorem Pol.prod {α : Type} (s : Finset α) {f : α → ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (h : ∀ i, Pol (f i)) : Pol fun z => ∏ i ∈ s, f i z := by
  choose Q hQ using h
  exact ⟨∏ i ∈ s, Q i, fun z => by simp [hQ]⟩

theorem pol_det (σ : K →+* ℂ) : Pol fun z : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ => (z σ).det := by
  refine ⟨(Matrix.of fun i j : Fin N => (MvPolynomial.X (σ, i, j) : MvPolynomial _ ℂ)).det, fun z => ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

theorem pol_eval (σ : K →+* ℂ) (p : MvPolynomial (Fin N × Fin N) ℂ) :
    Pol fun z : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ => MvPolynomial.eval (fun x => z σ x.1 x.2) p :=
  ⟨MvPolynomial.rename (fun x => (σ, x)) p, fun z => by rw [MvPolynomial.eval_rename]; rfl⟩

theorem rho_eval (𝒱 : ArtinSoluble.L.Loc.Weight N) (u v : 𝒱.d) (h : Matrix (Fin N) (Fin N) ℂ) :
    𝒱.ρ h u v = MvPolynomial.eval (fun x => h x.1 x.2) (MvPolynomial.map (Int.castRingHom ℂ) (𝒱.poly u v)) := by
  rw [MvPolynomial.eval_map]
  rfl

theorem rho_cont (𝒱 : ArtinSoluble.L.Loc.Weight N) (u v : 𝒱.d) :
    Continuous fun h : Matrix (Fin N) (Fin N) ℂ => 𝒱.ρ h u v := by
  simp only [rho_eval]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun x => continuous_id.matrix_elem x.1 x.2)

theorem pol_zero {f : ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ} (hf : Pol f)
    (h : ∀ g : Matrix (Fin N) (Fin N) K, f (fun σ => g.map σ) = 0) (z) : f z = 0 := by
  obtain ⟨Q, hQ⟩ := hf
  let b := NumberField.canonicalEmbedding.latticeBasis K
  let w := NumberField.integralBasis K
  let L : (K →+* ℂ) × Fin N × Fin N → MvPolynomial (Module.Free.ChooseBasisIndex ℤ (𝓞 K) × Fin N × Fin N) ℂ :=
    fun x => ∑ l, MvPolynomial.C (x.1 (w l)) * MvPolynomial.X (l, x.2)
  have h0 : MvPolynomial.bind₁ L Q = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun q : ℚ => (q : ℂ))
      (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun c hc => ?_
    choose q hq using fun i => hc i (Set.mem_univ i)
    rw [map_zero, ← h (Matrix.of fun i j => ∑ l, (q (l, i, j) : K) * w l), hQ]
    change MvPolynomial.eval₂Hom (RingHom.id ℂ) c (MvPolynomial.bind₁ L Q) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval (fun x => MvPolynomial.eval c (L x)) Q = _
    congr 2
    funext x
    simp [L, ← hq, mul_comm]
  have h1 := congrArg (MvPolynomial.eval fun x => b.repr (fun σ => z σ x.2.1 x.2.2) x.1) h0
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) _ (MvPolynomial.bind₁ L Q) = MvPolynomial.eval _ 0 at h1
  rw [MvPolynomial.eval₂Hom_bind₁, map_zero] at h1
  rw [hQ, ← h1]
  change _ = MvPolynomial.eval _ Q
  congr 2
  funext x
  have h2 := congrFun (b.sum_repr fun σ => z σ x.2.1 x.2.2) x.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, NumberField.canonicalEmbedding.latticeBasis_apply,
    NumberField.canonicalEmbedding.apply_at] at h2
  rw [← h2]
  simp [L, b, w, mul_comm]

variable (X : Setup K N) {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
  (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (eq : X.δ ≃ (E → 𝒱.d))

theorem ext_id (hM : Match X e Φ 𝒱 k U eq) (z : (K →+* ℂ) → GL (Fin N) ℂ) (a b : X.δ) :
    ∏ σ, X.ξ σ (z σ)⁻¹ (a σ) (b σ) =
      ∏ τ, (z (e τ)).val.det ^ (k τ + 𝒱.shift) * 𝒱.ρ (z (e τ)).val (eq b τ) (eq a τ) := by
  choose ξ' hξ' hHW using X.hw
  choose m P hP using fun σ => (hHW σ).1
  have hxi : ∀ σ (h : GL (Fin N) ℂ) i j, X.ξ σ h⁻¹ i j = ξ' σ h j i := fun σ h i j => by
    rw [hξ']; rfl
  let n : (K →+* ℂ) → ℤ := fun σ => k (e.symm σ) + 𝒱.shift
  let c : (K →+* ℂ) → ℕ := fun σ => (n σ).natAbs
  let d : (K →+* ℂ) → ℕ := fun σ => (n σ + (m σ + c σ : ℕ)).toNat
  have hd : ∀ σ, (d σ : ℤ) = n σ + (m σ + c σ : ℕ) := fun σ => Int.toNat_of_nonneg (by simp only [c]; omega)
  let f : ((K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) → ℂ := fun z =>
    ((∏ σ, MvPolynomial.eval (fun x => z σ x.1 x.2) (P σ (b σ) (a σ)) * (z σ).det ^ c σ) -
      ∏ σ, (z σ).det ^ d σ * 𝒱.ρ (z σ) (eq b (e.symm σ)) (eq a (e.symm σ))) * ∏ σ, (z σ).det
  have hf : Pol f := by
    refine ((Pol.prod _ fun σ => (pol_eval σ _).mul ((pol_det σ).pow _)).sub (Pol.prod _ fun σ => ?_)).mul
      (Pol.prod _ pol_det)
    refine ((pol_det σ).pow _).mul ?_
    simp only [rho_eval]
    exact pol_eval σ _
  have key : ∀ z : (K →+* ℂ) → GL (Fin N) ℂ, f (fun σ => (z σ).val) =
      ((∏ σ, X.ξ σ (z σ)⁻¹ (a σ) (b σ)) -
        ∏ τ, (z (e τ)).val.det ^ (k τ + 𝒱.shift) * 𝒱.ρ (z (e τ)).val (eq b τ) (eq a τ)) *
        (∏ σ, (z σ).val.det ^ (m σ + c σ)) * ∏ σ, (z σ).val.det := fun z => by
    have h0 : ∀ σ, (z σ).val.det ≠ 0 := fun σ => ((Matrix.isUnit_iff_isUnit_det _).1 (z σ).isUnit).ne_zero
    simp only [f]
    congr 1
    rw [sub_mul, ← Finset.prod_mul_distrib]
    conv_rhs => arg 2; rw [← Equiv.prod_comp e.symm, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun σ _ => ?_
      rw [hxi, ← hP, pow_add, mul_assoc]
    · refine Finset.prod_congr rfl fun σ _ => ?_
      simp only [Equiv.apply_symm_apply]
      rw [← zpow_natCast, hd, zpow_add₀ (h0 σ), zpow_natCast]
      ring
  have hdiag : ∀ g : Matrix (Fin N) (Fin N) K, f (fun σ => g.map σ) = 0 := fun g => by
    by_cases hg : g.det = 0
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (K →+* ℂ))) ?_)
      exact (RingHom.map_det _ g).symm.trans (by rw [hg, map_zero])
    · let G : GL (Fin N) K := GeneralLinearGroup.mkOfDetNeZero g hg
      have h1 := hM.2.2.2.2 G⁻¹ a b
      have h2 : X.ρ false G⁻¹ a b = ∏ σ, X.ξ σ (GeneralLinearGroup.map σ G)⁻¹ (a σ) (b σ) := by
        simp only [Setup.ρ, Bool.false_eq_true, if_false, Setup.tensorRepMatrix, Matrix.of_apply]
        refine Finset.prod_congr rfl fun σ _ => ?_
        have hu : ((G⁻¹).val.map σ).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).1 (GeneralLinearGroup.map σ G⁻¹).isUnit).ne_zero
        rw [dif_pos hu, ← map_inv]
        exact congrArg (fun x => X.ξ σ x (a σ) (b σ)) (Units.ext rfl)
      have h3 : ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k G (eq b) (eq a) = ∏ τ, (GeneralLinearGroup.map (e τ) G).val.det ^
          (k τ + 𝒱.shift) * 𝒱.ρ (GeneralLinearGroup.map (e τ) G).val (eq b τ) (eq a τ) := by
        simp only [ArtinSoluble.L.Op.complexTwistedRep, ArtinSoluble.L.Loc.Weight.twist, ArtinSoluble.L.Loc.Weight.tens, ArtinSoluble.L.Loc.Weight.rep,
          MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          MonoidHom.finsetProd_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun τ _ => ?_
        have h0 := ((Matrix.isUnit_iff_isUnit_det _).1 (GeneralLinearGroup.map (e τ) G).isUnit).ne_zero
        rw [zpow_add₀ h0, MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
          GeneralLinearGroup.val_det_apply, ← mul_assoc]
        congr 2
        congr 1
        exact RingHom.map_det (e τ) G.val
      rw [inv_inv, h2, h3] at h1
      have h4 := key fun σ => GeneralLinearGroup.map σ G
      rw [h1, sub_self, zero_mul, zero_mul] at h4
      exact h4
  have h5 := (key z).symm.trans (pol_zero hf hdiag _)
  have h0 : ∀ σ, (z σ).val.det ≠ 0 := fun σ => ((Matrix.isUnit_iff_isUnit_det _).1 (z σ).isUnit).ne_zero
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rcases mul_eq_zero.1 h6 with h7 | h7
    · exact sub_eq_zero.1 h7
    · exact absurd h7 (Finset.prod_ne_zero_iff.2 fun σ _ => pow_ne_zero _ (h0 σ))
  · exact absurd h6 (Finset.prod_ne_zero_iff.2 fun σ _ => h0 σ)

theorem eq_of_cont {α : Type} [Finite α] (F G : (α → Matrix (Fin N) (Fin N) ℂ) → ℂ) (hF : Continuous F)
    (hG : Continuous G) (h : ∀ U, (∀ i, (U i).det ≠ 0) → F U = G U) (U : α → Matrix (Fin N) (Fin N) ℂ) : F U = G U := by
  have : Fintype α := Fintype.ofFinite α
  let S : Finset ℂ := Finset.univ.biUnion fun i => (-(U i)).charpoly.roots.toFinset
  have hd : Dense ((S : Set ℂ)ᶜ) := S.countable_toSet.dense_compl ℝ
  have hc : Continuous fun t : ℂ => fun i => U i + Matrix.scalar (Fin N) t := by
    refine continuous_pi fun i => continuous_const.add ?_
    change Continuous fun t : ℂ => Matrix.diagonal fun _ : Fin N => t
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal
  have h1 : (fun t : ℂ => F fun i => U i + Matrix.scalar (Fin N) t) =
      fun t : ℂ => G fun i => U i + Matrix.scalar (Fin N) t := by
    refine Continuous.ext_on hd (hF.comp hc) (hG.comp hc) fun t ht => h _ fun i hi => ht ?_
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
      Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
    exact hi
  simpa using congrFun h1 0

end ArtinGaloisProofs.RepresentationPolynomialMatch

open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGaloisProofs.RepresentationPolynomialMatch in
theorem ArtinGalois.GaussianShuffleComparison.repMatch_holds : ArtinGalois.GaussianShuffleComparison.RepMatch := by
  unfold ArtinGalois.GaussianShuffleComparison.RepMatch
  intro K _ _ N X E _ _ e Φ 𝒱 k eq P hM _ hPol U g s t
  refine eq_of_cont
    (fun U : X.Φ → Matrix (Fin N) (Fin N) ℂ => ∏ σ, P σ (if h : σ ∈ X.Φ then U ⟨σ, h⟩ else g.val.map σ) (s σ) (t σ))
    (fun U : X.Φ → Matrix (Fin N) (Fin N) ℂ => 𝒱.tens (fun τ => if h : τ ∈ Φ then
        (U ⟨e τ, (hM.2.1 τ).mpr h⟩).det ^ (k τ + 𝒱.shift - N).toNat • 𝒱.ρ (U ⟨e τ, (hM.2.1 τ).mpr h⟩)
      else e τ g.val.det ^ (-k τ) • 𝒱.rep (g⁻¹.map (e τ))) (eq t) (eq s)) ?_ ?_ ?_ U
  · refine continuous_finsetProd _ fun σ _ => ?_
    refine ((hPol σ).1.comp ?_).matrix_elem _ _
    by_cases h : σ ∈ X.Φ
    · simp only [dif_pos h]; exact continuous_apply _
    · simp only [dif_neg h]; exact continuous_const
  · simp only [ArtinSoluble.L.Loc.Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
    refine continuous_finsetProd _ fun τ _ => ?_
    by_cases h : τ ∈ Φ
    · simp only [dif_pos h, Matrix.smul_apply, smul_eq_mul]
      exact ((continuous_apply _).matrix_det.pow _).mul ((rho_cont 𝒱 _ _).comp (continuous_apply _))
    · simp only [dif_neg h]; exact continuous_const
  intro U hU
  let z : (K →+* ℂ) → GL (Fin N) ℂ := fun σ => if h : σ ∈ X.Φ then GeneralLinearGroup.mkOfDetNeZero _ (hU ⟨σ, h⟩)
    else GeneralLinearGroup.map σ g⁻¹
  let c : (K →+* ℂ) → ℂ := fun σ => if σ ∈ X.Φ then (z σ).val.det ^ (-(N : ℤ)) else 1
  have hL : ∀ σ, P σ (if h : σ ∈ X.Φ then U ⟨σ, h⟩ else g.val.map σ) (s σ) (t σ) =
      c σ * X.ξ σ (z σ)⁻¹ (s σ) (t σ) := fun σ => by
    by_cases h : σ ∈ X.Φ
    · have := (hPol σ).2 (GeneralLinearGroup.mkOfDetNeZero _ (hU ⟨σ, h⟩))
      rw [if_pos h] at this
      simp only [z, c, dif_pos h, if_pos h]
      exact congrArg (fun M : Matrix _ _ ℂ => M (s σ) (t σ)) this
    · have := (hPol σ).2 (GeneralLinearGroup.map σ g)
      rw [if_neg h] at this
      simp only [z, c, dif_neg h, if_neg h, one_mul, map_inv, inv_inv]
      exact congrArg (fun M : Matrix _ _ ℂ => M (s σ) (t σ)) this
  simp only [hL, Finset.prod_mul_distrib, ext_id X e Φ 𝒱 k eq hM z s t]
  simp only [ArtinSoluble.L.Loc.Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  rw [← Equiv.prod_comp e c]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  by_cases h : τ ∈ Φ
  · have h' : e τ ∈ X.Φ := (hM.2.1 τ).mpr h
    have hn : 0 ≤ k τ + 𝒱.shift - N := by
      obtain ⟨i, hi⟩ := 𝒱.isLeast.1
      have := (X.crit (e τ) i).2 h'
      rw [hM.2.2.1 τ i, hi] at this
      simp only [ArtinSoluble.L.Loc.Weight.shift]
      omega
    have h0 := hU ⟨e τ, h'⟩
    simp only [z, c, dif_pos h', if_pos h', dif_pos h, Matrix.smul_apply, smul_eq_mul]
    change (U ⟨e τ, h'⟩).det ^ (-(N : ℤ)) * ((U ⟨e τ, h'⟩).det ^ (k τ + 𝒱.shift) * 𝒱.ρ (U ⟨e τ, h'⟩) _ _) = _
    rw [← mul_assoc, ← zpow_add₀ h0, ← zpow_natCast _ (k τ + 𝒱.shift - N).toNat, Int.toNat_of_nonneg hn,
      show -(N : ℤ) + (k τ + 𝒱.shift) = k τ + 𝒱.shift - N by ring]
  · have h' : e τ ∉ X.Φ := fun h' => h ((hM.2.1 τ).mp h')
    simp only [z, c, dif_neg h', if_neg h', dif_neg h, one_mul, Matrix.smul_apply, smul_eq_mul,
      ArtinSoluble.L.Loc.Weight.rep, MonoidHom.coe_mk, OneHom.coe_mk]
    have h0 := ((Matrix.isUnit_iff_isUnit_det _).1 (GeneralLinearGroup.map (e τ) g⁻¹).isUnit).ne_zero
    have h6 : e τ g.val.det = (GeneralLinearGroup.map (e τ) g⁻¹).val.det⁻¹ := by
      rw [map_inv, ← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val,
        inv_inv, GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply]
      exact RingHom.map_det (e τ) g.val
    rw [Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, h6, _root_.inv_zpow', neg_neg, zpow_add₀ h0,
      mul_assoc]

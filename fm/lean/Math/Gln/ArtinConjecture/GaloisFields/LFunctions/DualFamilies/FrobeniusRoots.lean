import Gln.ArtinConjecture.GaloisFields.LFunctions.DualFamilies.WeilDeligneLocalData
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.FrobeniusRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.UnramifiedRoots
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.dualConj
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a12_l1d Polynomial Matrix

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem inv_eig (V : WD x n) (g : x.W) (v : Fin n → ℂ) (ν : ℂ) (hν : ν ≠ 0) (h : V.ρ g *ᵥ v = ν • v) :
    V.ρ g⁻¹ *ᵥ v = ν⁻¹ • v := by
  have e : V.ρ g⁻¹ *ᵥ (V.ρ g *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  conv_rhs => rw [← e]
  rw [smul_smul, inv_mul_cancel₀ hν, one_smul]

theorem zpow_eig (V : WD x n) (g : x.W) (v : Fin n → ℂ) (ν : ℂ) (hν : ν ≠ 0) (h : V.ρ g *ᵥ v = ν • v) (k : ℤ) :
    V.ρ (g ^ k) *ᵥ v = ν ^ k • v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, zpow_add_one₀ hν,
      mul_comm]
  | pred k ih =>
    rw [_root_.zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, inv_eig V g v ν hν h, Matrix.mulVec_smul, ih, smul_smul,
      zpow_sub_one₀ hν, mul_comm]

theorem deg_zpow (g : x.W) (k : ℤ) : deg (g ^ k) = k * deg g := by
  induction k using Int.induction_on with
  | zero => simp [deg]
  | succ k ih => rw [_root_.zpow_add_one, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ih]; ring
  | pred k ih => rw [_root_.zpow_sub_one, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ih, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv]; ring

theorem rt_eq_map_of_eigenbasis (V : WD x n) (w : x.W) {d : ℕ} (b : Module.Basis (Fin d) ℂ V.inertiaInvariantsKerMonodromy) (μ : Fin d → ℂ)
    (hμ : ∀ i, fr V w (b i) = μ i • b i) : rt V w = Finset.univ.val.map μ := by
  have hM : LinearMap.toMatrix b b (fr V w) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hμ j, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [rt, ← LinearMap.charpoly_toMatrix (fr V w) b, hM, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (μ i)) =
      (Finset.univ.val.map μ).map fun c => Polynomial.X - Polynomial.C c by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem zero_not_mem_frobenius_roots (V : WD x n) (g : x.W) : (0 : ℂ) ∉ rt V g := fun h0 => by
  obtain ⟨a, -, ha, he⟩ := exists_eigenvector_of_mem_frobeniusRoots V g h0
  have e : V.ρ g⁻¹ *ᵥ (V.ρ g *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [he, zero_smul, Matrix.mulVec_zero] at e
  exact ha e.symm

theorem rt_eq_map_zpow_neg_deg (V : WD x n) {Φ : x.W} (hΦ : deg Φ = -1) (w : x.W) :
    rt V w = (rt V Φ).map fun c => c ^ (-deg w) := by
  obtain ⟨d, b, ν, hν, hr, -, -⟩ := eig_basis V Φ
  have hν0 : ∀ i, ν i ≠ 0 := fun i h0 => zero_not_mem_frobenius_roots V Φ (by rw [hr, ← h0]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  rw [hr, Multiset.map_map]
  refine rt_eq_map_of_eigenbasis V w b _ fun i => Subtype.ext ?_
  have e1 : V.ρ Φ *ᵥ (b i).1 = ν i • (b i).1 := congrArg Subtype.val (hν i)
  have hw : w = Φ ^ (-deg w) * (Φ ^ (deg w) * w) := by group
  have h0 : deg (Φ ^ (deg w) * w) = 0 := by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, deg_zpow, hΦ]; ring
  show V.ρ w *ᵥ (b i).1 = ν i ^ (-deg w) • (b i).1
  conv_lhs => rw [hw]
  rw [map_mul, ← Matrix.mulVec_mulVec, ((mem_inertiaInvariantKernel_iff V _).1 (b i).2).1 _ h0, zpow_eig V Φ _ (ν i) (hν0 i) e1]

theorem multiset_eq_of_prod_one_sub_mul_eq₂ {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    (h : ∀ t : ℂ, t ≠ 0 → (A.map fun c => 1 - t * c).prod = (B.map fun c => 1 - t * c).prod) : A = B := by
  let P : Multiset ℂ → ℂ[X] := fun S => (S.map fun c => (1 - C c * X : ℂ[X])).prod
  have hev : ∀ S t, (P S).eval t = (S.map fun c => 1 - t * c).prod := fun S t => by
    simp only [P, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_one, eval_mul,
      eval_C, eval_X, mul_comm]
  have hfac : ∀ c : ℂ, c ≠ 0 → (1 - C c * X : ℂ[X]) = C (-c) * (X - C c⁻¹) := fun c hc => by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hc]; simp; ring
  have hroots : ∀ S : Multiset ℂ, (0 : ℂ) ∉ S → (P S).roots = S.map fun c => c⁻¹ := fun S hS => by
    have hS' : ∀ c ∈ S, c ≠ 0 := fun c hc e => hS (e ▸ hc)
    rw [Polynomial.roots_multiset_prod]
    · rw [Multiset.bind_map]
      rw [show (S.bind fun c => (1 - C c * X : ℂ[X]).roots) = S.bind fun c => {c⁻¹} from
        Multiset.bind_congr fun c hc => by
          rw [hfac c (hS' c hc), Polynomial.roots_C_mul _ (neg_ne_zero.2 (hS' c hc)), Polynomial.roots_X_sub_C]]
      rw [Multiset.bind_singleton]
    · intro hm
      obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 hm
      rw [hfac c (hS' c hc)] at e
      exact (mul_ne_zero (C_ne_zero.2 (neg_ne_zero.2 (hS' c hc))) (X_sub_C_ne_zero _)) e
  have hP : P A = P B := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (fun t (ht : t ∈ ({0}ᶜ : Set ℂ)) => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
    show (P A).eval t = (P B).eval t
    rw [hev, hev]; exact h t ht
  have e := congrArg (Multiset.map fun c : ℂ => c⁻¹) ((hroots A hA).symm.trans ((congrArg roots hP).trans (hroots B hB)))
  simpa [Multiset.map_map, Function.comp_def] using e

theorem q_ne_one (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 1 := by
  intro e
  have : x.q = 1 := by exact_mod_cast e
  exact (x.v.isPrime.ne_top) (Ideal.absNorm_eq_one_iff.1 this)

theorem cpow_surj (x : LocalCorrespondence.LF) (t : ℂ) (ht : t ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = t := by
  have hq := LocalCorrespondence.LocalFieldBasicFacts.q_ne x
  have hl : Complex.log (x.q : ℂ) ≠ 0 := fun e => q_ne_one x (by rw [← Complex.exp_log hq, e, Complex.exp_zero])
  refine ⟨-(Complex.log t / Complex.log (x.q : ℂ)), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero hq, mul_div_cancel₀ _ hl, Complex.exp_log ht]

theorem all_deg {m : ℕ} (U : WD x n) (U' : WD x m)
    (h : ∀ Φ : x.W, deg Φ = -1 → ∀ s, U'.WeilDeligneLFactorInv Φ (starRingEnd ℂ s) = starRingEnd ℂ (U.WeilDeligneLFactorInv Φ s)) (w : x.W) (s : ℂ) :
    U'.WeilDeligneLFactorInv w (starRingEnd ℂ s) = starRingEnd ℂ (U.WeilDeligneLFactorInv w s) := by
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  have hr : rt U' Φ = (rt U Φ).map (starRingEnd ℂ) := by
    refine multiset_eq_of_prod_one_sub_mul_eq₂ (zero_not_mem_frobenius_roots U' Φ) (fun h0 => ?_) fun t ht => ?_
    · obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 h0
      exact zero_not_mem_frobenius_roots U Φ (by rw [(map_eq_zero _).1 e] at hc; exact hc)
    · obtain ⟨s, rfl⟩ := cpow_surj x t ht
      have e := h Φ hΦ (starRingEnd ℂ s)
      rw [Complex.conj_conj, Linv_eq_prod_rt, Linv_eq_prod_rt, map_multiset_prod, Multiset.map_map] at e
      rw [e, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
      simp only [Function.comp_apply, map_sub, map_one, map_mul, conj_cpow_nat, map_neg, Complex.conj_conj]
  rw [Linv_eq_prod_rt, Linv_eq_prod_rt, rt_eq_map_zpow_neg_deg U' hΦ, rt_eq_map_zpow_neg_deg U hΦ, hr, map_multiset_prod, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
  simp only [Function.comp_apply, map_sub, map_one, map_mul, conj_cpow_nat, map_neg, map_zpow₀]

end ArtinGaloisProofs.dualConj

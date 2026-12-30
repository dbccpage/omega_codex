import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.VanishingOffEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem hom_eigenvalue_pow {W : Subgroup F} {T : MulAut F} (hT : Continuous T) (hK : Keeps T W)
    {y : F} {u : ℤ_[p]} (he : ∀ lam, IsHom p W lam → lam (T y) = u * lam y) :
    ∀ m : ℕ, ∀ lam, IsHom p W lam → lam ((T ^ m) y) = u ^ m * lam y := by
  intro m
  induction m with
  | zero => intro lam _; simp
  | succ m ih =>
    intro lam hlam
    have hg : IsHom p W (fun x => lam (T x)) := e_hom_T p T hT hK hlam
    have h1 := ih (fun x => lam (T x)) hg
    rw [pow_succ', MulAut.mul_apply, h1, he lam hlam]
    ring

theorem exists_chart_eq_one_add_sq_smul {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]}
    (hπ : ∀ i, IsHom p V (π i)) (hsurj : ∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i)
    (hrep : ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x)
    (T : MulAut F) (hT : Continuous T) (hK : Keeps T V)
    (hsmall : ∀ i, ∀ x ∈ V, ‖π i (T x) - π i x‖ ≤ (p : ℝ) ^ (-2 : ℤ)) :
    ∃ L : Module.End ℤ_[p] (Lat p (Fin h)), ∀ x ∈ V,
      (fun i => π i (T x)) = One p 2 L (fun i => π i x) := by
  classical
  have hc := fun i => hrep _ (e_hom_T p T hT hK (hπ i))
  choose c hc using hc
  have hA : ∀ i, ∀ x ∈ V, π i (T x) = ∑ k, c i k * π k x := fun i x hx => hc i x hx
  choose e he1 he2 using fun k : Fin h => hsurj (Pi.single k 1)
  have hdiv : ∀ i k, ∃ b : ℤ_[p], c i k - (if i = k then 1 else 0) = (p : ℤ_[p]) ^ 2 * b := by
    intro i k
    have h1 := hsmall i (e k) (he1 k)
    rw [hA i (e k) (he1 k)] at h1
    have hsum : ∑ l, c i l * π l (e k) = c i k := by
      simp only [he2, Pi.single_apply]
      simp
    have hei : π i (e k) = if i = k then 1 else 0 := by
      rw [he2, Pi.single_apply]
    rw [hsum, hei] at h1
    have h2 : ‖c i k - (if i = k then 1 else 0)‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ)) := by
      simpa using h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).mp h2)
    exact ⟨b, hb⟩
  choose B hB using hdiv
  refine ⟨Matrix.mulVecLin (Matrix.of fun i k => B i k), fun x hx => ?_⟩
  funext i
  rw [hA i x hx]
  simp only [ChartLinearAlgebra.One, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  have hck : ∀ k, c i k = (if i = k then 1 else 0) + (p : ℤ_[p]) ^ 2 * B i k := fun k => by
    rw [← hB i k]; ring
  simp only [hck, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

end Group

theorem non_eigenvectors_open_of_nonEigenvectorSetOpen (hCL : NonEigenvectorSetOpen p) : NEOpen_Cut p := by
  intro F _ _ _ φ V hφ hVo hAb hO d hdV hne
  classical
  obtain ⟨⟨h, π, hπ, hsurj, hrep⟩, -⟩ := hAb
  obtain ⟨c, hc⟩ := hO
  set T : MulAut F := φ ^ p ^ (0 + c) with hTdef
  have hT : Continuous T := continuous_mulAut_pow₆ hφ _
  have hK : Keeps T V := (hc 0).1
  have hsmall : ∀ i, ∀ x ∈ V, ‖π i (T x) - π i x‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun i x hx =>
    (hc 0).2.2 V (by rw [e_NS0 p V]) le_rfl (π i) (hπ i) x hx
  obtain ⟨L, hL⟩ := exists_chart_eq_one_add_sq_smul p hπ hsurj hrep T hT hK hsmall
  set pv : F → Lat p (Fin h) := fun x i => π i x with hpv
  have hit : ∀ m : ℕ, ∀ x ∈ V, pv ((T ^ m) x) = (One p 2 L ^ m) (pv x) := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      rw [pow_succ, MulAut.mul_apply, ih (T x) ((hK x).mpr hx), pow_succ, Module.End.mul_apply]
      exact congrArg _ (hL x hx)
  have hpow : ∀ j, (φ ^ p ^ (j + c) : MulAut F) = T ^ (p ^ j) := by
    intro j
    rw [hTdef, ← pow_mul, ← pow_add]
    congr 2
    omega
  have hto : ∀ y ∈ V, ¬ IsNotEigenvector p φ V y → ∃ j, Eig p (One p 2 L ^ p ^ j) (pv y) := by
    intro y hy hy'
    obtain ⟨j, u, hKj, he⟩ := not_not.mp hy'
    have hTj : Continuous (φ ^ p ^ j : MulAut F) := continuous_mulAut_pow₆ hφ _
    have h2 := hom_eigenvalue_pow p hTj hKj he (p ^ c)
    refine ⟨j, u ^ p ^ c, ?_⟩
    rw [← hit _ y hy]
    funext i
    have h3 := h2 (π i) (hπ i)
    rw [← pow_mul, ← pow_add] at h3
    have h4 : (φ ^ (p ^ (j + c)) : MulAut F) = T ^ (p ^ j) := hpow j
    rw [h4] at h3
    simpa [hpv] using h3
  have hfrom : ∀ y ∈ V, (∃ j, Eig p (One p 2 L ^ p ^ j) (pv y)) → ¬ IsNotEigenvector p φ V y := by
    rintro y hy ⟨j, u, hu⟩ hN
    apply hN
    refine ⟨j + c, u, (hc j).1, fun lam hlam => ?_⟩
    obtain ⟨a, ha⟩ := hrep lam hlam
    have hmem : (T ^ (p ^ j)) y ∈ V := (keeps_pow_of_keeps hK _ y).mpr hy
    rw [hpow j, ha _ hmem, ha y hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := congrFun (hit (p ^ j) y hy) i
    rw [hu] at h5
    simp only [hpv, Pi.smul_apply, smul_eq_mul] at h5
    rw [h5]; ring
  have hE := hCL h L
  have hpvc : ContinuousOn pv V := continuousOn_pi.mpr fun i => (hπ i).1
  refine ⟨(V : Set F) ∩ pv ⁻¹' {v | ¬ ∃ j : ℕ, Eig p (One p 2 L ^ p ^ j) v},
    hpvc.isOpen_inter_preimage hVo hE, ⟨hdV, fun hh => hfrom d hdV hh hne⟩,
    fun x hx => hx.1, fun y hy hN => hy.2 (hto y hy.1 (not_not.mpr hN))⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent

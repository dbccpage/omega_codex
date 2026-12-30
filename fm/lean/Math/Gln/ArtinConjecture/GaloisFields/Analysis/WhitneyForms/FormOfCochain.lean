import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.PartitionAtComponent
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinSoluble ArtinSoluble.L.Op

section gen
variable {τ E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem fs_apply (F : τ → E [⋀^Fin n]→L[ℝ] V) (hF : (Function.support F).Finite) (v : Fin n → E) :
    (∑ᶠ i, F i) v = ∑ᶠ i, F i v :=
  (ContinuousAlternatingMap.applyAddHom v).map_finsum hF

theorem fs_pi {ι M : Type} [AddCommMonoid M] {m : ℕ} (S : Finset ι) (f : (Fin m → ι) → M)
    (hf : ∀ t, f t ≠ 0 → ∀ i, t i ∈ S) : ∑ᶠ t, f t = ∑ t : Fin m → S, f (fun i => (t i : ι)) := by
  have hinj : Function.Injective (fun (t : Fin m → S) (i : Fin m) => (t i : ι)) := fun t t' h =>
    funext fun i => Subtype.ext (congrFun h i)
  rw [finsum_eq_sum_of_support_subset f (s := Finset.univ.image fun (t : Fin m → S) (i : Fin m) => (t i : ι)),
    Finset.sum_image fun t _ t' _ h => hinj h]
  intro t ht
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  exact ⟨fun i => ⟨t i, hf t ht i⟩, rfl⟩

theorem fs_one {ι M : Type} [AddCommMonoid M] (S : Finset ι) (f : ι → M) (hf : ∀ g, f g ≠ 0 → g ∈ S) :
    ∑ᶠ g, f g = ∑ g : S, f g := by
  rw [finsum_eq_sum_of_support_subset f (s := S) fun g hg => Finset.mem_coe.2 (hf g hg), Finset.sum_coe_sort]

theorem coe_insertNth {ι : Type} {S : Set ι} {m : ℕ} (k : Fin (m + 2)) (g : S) (t : Fin (m + 1) → S) :
    (fun i => ((Fin.insertNth (α := fun _ => S) k g t i : S) : ι)) = Fin.insertNth k (g : ι) (fun i => (t i : ι)) := by
  funext i
  induction i using Fin.succAboveCases k with
  | x => simp
  | p j => simp

theorem alg {M S : Type} [AddCommGroup M] [Module ℝ M] [Fintype S] {m : ℕ} (f : (Fin (m + 2) → S) → ℝ)
    (c : (Fin (m + 1) → S) → M) :
    ∑ t : Fin (m + 1) → S, (∑ g : S, ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val * f (Fin.insertNth k g t)) • c t =
      ∑ t' : Fin (m + 2) → S, f t' • ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val • c (fun j => t' (k.succAbove j)) := by
  simp only [Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun g _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 2) → S)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => S) k) _ _ fun p => rfl]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove, mul_smul, smul_comm (f _)]
  rfl

end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}
  {Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ}
  {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} {D : Type}

def cf (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) {n : ℕ} (t : Fin (n + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) : X.δ → ℂ :=
  fun i => η (List.ofFn t) a (eq i)

def WhitneyFormOfCochain (Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ)
    (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) : X.ValuedDifferentialForm X.q := fun x a =>
  ∑ᶠ t : Fin (X.q + 1) → GL (Fin N) K, (Wh (fa φ a) X.q t x).smulRight (cf η eq t a)

variable (hO : IsWhitneyFormSystem Wh φ) (hP : EquivariantPartitionOfUnity₂ X φ)
include hO hP

theorem loc (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) :
    ∃ U ∈ nhds x, ∃ S : Finset (GL (Fin N) K), ∀ n t, ∀ y ∈ U, Wh (fa φ a) n t y ≠ 0 → ∀ i, t i ∈ S :=
  loc_fin (hO.supp a) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (good hP a).2.1 hx

theorem fin_supp (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (n : ℕ) :
    {t : Fin (n + 1) → GL (Fin N) K | Wh (fa φ a) n t x ≠ 0}.Finite := by
  obtain ⟨U, hU, S, hS⟩ := loc hO hP a hx
  exact (Set.Finite.pi (t := fun _ => (S : Set (GL (Fin N) K))) fun _ => S.finite_toSet).subset
    fun t ht => Set.mem_univ_pi.2 fun i => hS n t x (mem_of_mem_nhds hU) ht i

theorem W_apply (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (v : Fin X.q → X.H) :
    WhitneyFormOfCochain Wh φ η eq x a v = ∑ᶠ t, Wh (fa φ a) X.q t x v • cf η eq t a := by
  unfold WhitneyFormOfCochain
  rw [fs_apply _ ((fin_supp hO hP a hx X.q).subset fun t ht h => ht (by rw [h]; ext; simp))]
  simp only [ContinuousAlternatingMap.smulRight_apply]

omit hO in
theorem W_lev (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) (hη : ∀ u ∈ X.U, ∀ s a, η s (a * u) = η s a) {u : FiniteAdelicGeneralLinear₂ K N}
    (hu : u ∈ X.U) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) : WhitneyFormOfCochain Wh φ η eq x (a * u) = WhitneyFormOfCochain Wh φ η eq x a := by
  have h1 : fa φ (a * u) = fa φ a := funext fun g => funext fun y => hP.lev u hu g y a
  have h2 : ∀ t : Fin (X.q + 1) → GL (Fin N) K, cf η eq t (a * u) = cf η eq t a := fun t =>
    funext fun i => by simp only [cf, hη u hu]
  simp only [WhitneyFormOfCochain, h1, h2]

theorem W_scale (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) (r : ℝ) (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) : WhitneyFormOfCochain Wh φ η eq (r • x) a (r • v) = WhitneyFormOfCochain Wh φ η eq x a v := by
  rw [W_apply hO hP η eq a (smul_cone hr hx), W_apply hO hP η eq a hx]
  congr 1
  funext t
  congr 1
  exact hO.nat a a (r • ContinuousLinearMap.id ℝ X.H) id (fun y hy => smul_cone hr hy)
    (fun g y hy => hP.scale r hr g y hy a) X.q t x hx v

theorem W_basic (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H)
    (i : Fin X.q) (hv : v i = x) : WhitneyFormOfCochain Wh φ η eq x a v = 0 := by
  rw [W_apply hO hP η eq a hx]
  simp [hO.basic a X.q _ x hx v i hv]


theorem W_eqv {E : Type} [Fintype E] [DecidableEq E] {e : E ≃ (K →+* ℂ)} {Φ : Finset E} {𝒱 : ArtinSoluble.L.Loc.Weight N}
    {k : E → ℤ} {eq : X.δ ≃ (E → 𝒱.d)} (hM : Match X e Φ 𝒱 k X.U eq) {η : AdelicCochain K N ℂ (E → 𝒱.d)}
    (hη : IsComplexCochain (complexTwistedRep e 𝒱 k) X.U η) (γ : GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (v : Fin X.q → X.H) :
    WhitneyFormOfCochain Wh φ η eq (X.act γ x) (iK K N γ * a) (fun i => X.act γ (v i)) = X.ρ false γ *ᵥ WhitneyFormOfCochain Wh φ η eq x a v := by
  rw [W_apply hO hP η eq _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hx), W_apply hO hP η eq a hx]
  let eγ : (Fin (X.q + 1) → GL (Fin N) K) ≃ (Fin (X.q + 1) → GL (Fin N) K) :=
    Equiv.piCongrRight fun _ => Equiv.mulLeft γ
  rw [← finsum_comp_equiv eγ]
  have key : ∀ t, Wh (fa φ (iK K N γ * a)) X.q (eγ t) (X.act γ x) (fun i => X.act γ (v i)) =
      Wh (fa φ a) X.q t x v := fun t =>
    hO.nat a _ (hermitianActionCLM X γ) (γ * ·) (fun y hy => ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hy) (fun g y hy => hP.eqv γ g y hy a)
      X.q t x hx v
  have hc : ∀ t, cf η eq (eγ t) (iK K N γ * a) = X.ρ false γ *ᵥ cf η eq t a := fun t => by
    have h1 := hη.left γ (List.ofFn t) a
    have h2 : η ((List.ofFn t).map (γ * ·)) (iK K N γ * a) = η (List.ofFn t) a ᵥ* complexTwistedRep e 𝒱 k γ⁻¹ := by
      rw [← h1, vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one]
    funext i
    show η (List.ofFn fun j => γ * t j) (iK K N γ * a) (eq i) = _
    rw [show (List.ofFn fun j => γ * t j) = (List.ofFn t).map (γ * ·) by rw [List.map_ofFn]; rfl, h2]
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, cf]
    symm
    refine Fintype.sum_equiv eq _ _ fun b => ?_
    rw [hM.2.2.2.2, mul_comm]
  simp only [key, hc, ← Matrix.mulVec_smul]
  refine (((X.ρ false γ).mulVecLin.toAddMonoidHom).map_finsum ?_).symm
  exact (fin_supp hO hP a hx X.q).subset fun t ht h => ht (by show Wh (fa φ a) X.q t x v • _ = 0; rw [h]; simp)

theorem W_smooth_d (hL : LocallyFiniteFormSums) (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) (a : FiniteAdelicGeneralLinear₂ K N) :
    ContDiffOn ℝ ∞ (WhitneyFormOfCochain Wh φ η eq · a) X.cone ∧ ∀ x ∈ X.cone, ∀ v, extDeriv (WhitneyFormOfCochain Wh φ η eq · a) x v =
      ∑ᶠ t, extDeriv (Wh (fa φ a) X.q t) x v • cf η eq t a :=
  hL X.H (X.δ → ℂ) (Fin (X.q + 1) → GL (Fin N) K) X.cone X.q (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (fun t => Wh (fa φ a) X.q t)
    (fun t => cf η eq t a) (fun t => hO.smooth a X.q t) fun x hx => by
      obtain ⟨U, hU, S, hS⟩ := loc hO hP a hx
      exact ⟨U, hU, (Set.Finite.pi (t := fun _ => (S : Set (GL (Fin N) K))) fun _ => S.finite_toSet).subset
        fun t ⟨y, hy, h⟩ => Set.mem_univ_pi.2 fun i => hS _ t y hy h i⟩

theorem W_closed (hL : LocallyFiniteFormSums) (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) (hc : ArtinSoluble.Z.K.cob η = 0) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H}
    (hx : x ∈ X.cone) : extDeriv (WhitneyFormOfCochain Wh φ η eq · a) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = (0 : X.δ → ℂ)
  rw [(W_smooth_d hO hP hL η eq a).2 x hx v]
  obtain ⟨U, hU, S, hS⟩ := loc hO hP a hx
  have hxU : x ∈ U := mem_of_mem_nhds hU
  simp only [hO.d a X.q _ x hx v]
  have inner : ∀ t : Fin (X.q + 1) → GL (Fin N) K, (∑ᶠ g, ∑ k : Fin (X.q + 2),
      (-1 : ℝ) ^ k.val * Wh (fa φ a) (X.q + 1) (Fin.insertNth k g t) x v) =
      ∑ g : S, ∑ k : Fin (X.q + 2), (-1 : ℝ) ^ k.val * Wh (fa φ a) (X.q + 1) (Fin.insertNth k (g : GL (Fin N) K) t) x v :=
    fun t => fs_one S _ fun g hg => by
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      have h := hS _ (Fin.insertNth k g t) x hxU (fun h0 => hk (by simp [h0])) k
      simpa using h
  simp only [inner]
  rw [fs_pi S]
  · simp only [← coe_insertNth]
    rw [alg (fun t' : Fin (X.q + 2) → S => Wh (fa φ a) (X.q + 1) (fun i => (t' i : GL (Fin N) K)) x v)
      (fun t : Fin (X.q + 1) → S => cf η eq (fun i => (t i : GL (Fin N) K)) a)]
    apply Finset.sum_eq_zero
    intro t' _
    have hz : ∑ k : Fin (X.q + 2), (-1 : ℝ) ^ k.val • cf η eq (fun j => ((t' (k.succAbove j) : S) : GL (Fin N) K)) a = 0 := by
      funext i
      have h0 := congrFun (congrFun (congrFun hc (List.ofFn fun j => (t' j : GL (Fin N) K))) a) (eq i)
      rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_ofFn] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, cf, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ArtinGaloisProofs.StokesNonClosed.sign_smul]
    rw [hz, smul_zero]
  · intro t ht i
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_smul ht)
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have h := hS _ (Fin.insertNth k (g : GL (Fin N) K) t) x hxU (fun h0 => hk (by simp [h0])) (k.succAbove i)
    simpa using h

end ArtinGaloisProofs.WhitneyFormSplit

import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetValueLipschitz
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing.ShVal
open ArtinAllFields ArtinAllFields.EF.An ArtinAllFields.EF.An.Overconvergence ArtinAllFields.EF.An.Circ ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.L.Vec.OverconvergentVectorExistence (compactSubgroupGL)
open ArtinSoluble.C.Rec (Pole)
open BoundaryVector (dom)
open ArtinSoluble.C.Rec (ppow)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K} {s : Bool}

theorem dom_translate {χ : Kˣ →ₜ* ℂ_[p]ˣ} {φ : GL (Fin N) K → ℂ_[p]} (m : φ ∈ dom N s χ) (a b : GL (Fin N) K) :
    (fun x => φ (a * x * b)) ∈ dom N s χ := by
  obtain ⟨h, c, u⟩ := m
  obtain ⟨h', c', H⟩ := exists_under_doms_translate s h a b
  replace H := fun g hg => (H g hg).mono (le_abs_self c')
  refine ⟨h', _, BoundedFunctionSets.of_eq (BoundedFunctionSets.const_smul ((u.comp (fun x => a * x * b) (abs_nonneg c') H)) (χ (a * b).det : ℂ_[p])) fun x => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Units.val_mul]
  field_simp

def scaleEquiv (ι : Type) (l : ℤ) : Pole p ι ≃ Pole p ι where
  toFun := scalePole l
  invFun := scalePole (-l)
  left_inv a := by
    have : ppow p (-l) * ppow p l = 1 := Subtype.ext (by simp [ppow, zpow_ne_zero, (Fact.out : p.Prime).ne_zero])
    simp only [scalePole, ← mul_assoc, this, one_mul]
  right_inv a := by
    have : ppow p l * ppow p (-l) = 1 := Subtype.ext (by simp [ppow, zpow_ne_zero, (Fact.out : p.Prime).ne_zero])
    simp only [scalePole, ← mul_assoc, this, one_mul]

theorem algebraMap_pullCoeff (g h : GL (Fin N) K) (α β : Pole p (F.Idx N)) :
    algebraMap (NormalClosureIntegers K) ℂ_[p] (cf F g h α β) = F.pull g h (.single α) β :=
  (𝔈.coe_mat (F.isUnit_mulMat g h) α β)

theorem pull_scale (g h : GL (Fin N) K) (n : ℤ) (a b : Pole p (F.Idx N)) :
    F.pull g h (.single (scalePole (-(2 * n)) a)) (scalePole (-(2 * n)) b) = F.pull g h (.single a) b := by
  obtain ⟨a, rfl⟩ : ∃ a', scaleEquiv (p := p) (F.Idx N) (2 * n) a' = a := ⟨_, Equiv.apply_symm_apply _ a⟩
  rw [show scalePole (-(2 * n)) (scaleEquiv (p := p) (F.Idx N) (2 * n) a) = a from (scaleEquiv _ (2 * n)).symm_apply_apply a]
  have e := congrFun (Vec.CoefficientExtension₂.op_dilate (𝔈 := 𝔈) (F.isUnit_mulMat g h) n (.single a)) b
  refine (e.symm.trans ?_)
  rw [Curve.op, tsum_eq_single (scalePole (2 * n) a) fun c hc => ?_]
  · simp [dilate, C.Rec.M.single_apply, scaleEquiv, show scalePole (-(2 * n)) (scalePole (2 * n) a) = a from (scaleEquiv _ (2 * n)).symm_apply_apply a,
      Algebra.smul_def, ← algebraMap_pullCoeff, cf]
    rfl
  · rw [dilate, C.Rec.M.single_apply, if_neg, smul_zero]
    exact fun he => hc ((scaleEquiv _ (2 * n)).symm.injective (he.trans ((scaleEquiv _ (2 * n)).symm_apply_apply a).symm))

theorem weakSum_tn_translate {x : Vec.Pt K} {φ : GL (Fin N) K → ℂ_[p]} (m : φ ∈ dom N s x.χ) (g h : GL (Fin N) K) (β) :
    HasSum (fun α => algebraMap (NormalClosureIntegers K) ℂ_[p] (cf F g h α β) * tn F s φ x α)
      ((x.χ (g * h).det : ℂ_[p])⁻¹ * tn F s (fun y => φ (g * y * h)) x β) := by
  obtain ⟨h₀, c, u⟩ := m
  obtain ⟨h', c', u'⟩ := dom_translate (s := s) ⟨h₀, c, u⟩ g h
  let n : ℤ := (x.n / 2 : ℕ)
  have k := (scaleEquiv (p := p) (F.Idx N) (-(2 * n))).hasSum_iff.2 (tt_translate F u g h (scalePole (-(2 * n)) β))
  have e : (fun y => (x.χ (g * y * h).det : ℂ_[p])⁻¹ • φ (g * y * h)) =
      (x.χ (g * h).det : ℂ_[p])⁻¹ • fun y => (x.χ y.det : ℂ_[p])⁻¹ • φ (g * y * h) :=
    funext fun y => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mul, mul_inv]; ring
  simp only [Function.comp_def, scaleEquiv, Equiv.coe_fn_mk, pull_scale] at k
  rw [e, tt_smul F u', Pi.smul_apply, smul_eq_mul] at k
  simpa only [BoundaryVector.dilatedDistribution_eq_dilate, dilate, algebraMap_pullCoeff, smul_eq_mul, n] using k

def prods (s : Bool) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Submodule ℂ_[p] (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
  .span ℂ_[p] {Ω | ∃ f ∈ dom N s χ, ∃ g ∈ dom N (!s) χ, Ω = fun k => f k.1 * g k.2}

variable (F) in
def doublePairing (s : Bool) (Ω : GL (Fin N) K × GL (Fin N) K → ℂ_[p]) (x : Vec.Pt K) (α β : Pole p (F.Idx N)) : ℂ_[p] :=
  tn F s (fun k => tn F (!s) (fun k' => Ω (k, k')) x β) x α

variable {x : Vec.Pt K} {Ω : GL (Fin N) K × GL (Fin N) K → ℂ_[p]}

theorem secs (m : Ω ∈ prods s x.χ) : (∀ k, (fun k' => Ω (k, k')) ∈ dom N (!s) x.χ) ∧
    ∀ β, (fun k => tn F (!s) (fun k' => Ω (k, k')) x β) ∈ dom N s x.χ := by
  induction m using Submodule.span_induction with
  | zero =>
    refine ⟨fun _ => zero_mem _, fun β => ?_⟩
    obtain ⟨T, e⟩ := BoundaryVector.exists_form F (!s) x β
    simp [e _ (zero_mem _), ← Pi.zero_def, zero_mem]
  | add Ω Ω' _ _ a b =>
    refine ⟨fun k => add_mem (a.1 k) (b.1 k), fun β => ?_⟩
    obtain ⟨T, e⟩ := BoundaryVector.exists_form F (!s) x β
    have := add_mem (a.2 β) (b.2 β)
    simp only [e _ (a.1 _), e _ (b.1 _)] at this
    simp only [Pi.add_apply, e _ (add_mem (a.1 _) (b.1 _)), ← Pi.add_def, map_add]
    exact this
  | smul c Ω _ a =>
    refine ⟨fun k => Submodule.smul_mem _ c (a.1 k), fun β => ?_⟩
    obtain ⟨T, e⟩ := BoundaryVector.exists_form F (!s) x β
    have := Submodule.smul_mem _ c (a.2 β)
    simp only [e _ (a.1 _)] at this
    simp only [Pi.smul_apply, e _ (Submodule.smul_mem _ c (a.1 _)), ← Pi.smul_def, map_smul]
    exact this
  | mem Ω h =>
    obtain ⟨f, hf, g, hg, rfl⟩ := h
    refine ⟨fun k => Submodule.smul_mem _ (f k) hg, fun β => ?_⟩
    obtain ⟨T, e⟩ := BoundaryVector.exists_form F (!s) x β
    have h := fun k => e _ (Submodule.smul_mem (dom N (!s) x.χ) (f k) hg)
    simp only [Pi.smul_def, smul_eq_mul] at h
    refine Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.smul_mem _ (T g) hf)
    exact (h k).trans ((T.map_smul (f k) g).trans (mul_comm _ _))

theorem exists_pair_form (x : Vec.Pt K) (α β : Pole p (F.Idx N)) : ∃ T : _ →ₗ[ℂ_[p]] ℂ_[p], ∀ Ω ∈ prods (N := N) s x.χ, doublePairing F s Ω x α β = T Ω := by
  obtain ⟨T, e⟩ := BoundaryVector.exists_form F (!s) x β
  obtain ⟨T', e'⟩ := BoundaryVector.exists_form F s x α
  refine ⟨T' ∘ₗ LinearMap.pi fun k => T ∘ₗ LinearMap.funLeft ℂ_[p] _ (fun k' => (k, k')), fun Ω m => ?_⟩
  obtain ⟨a, b⟩ := secs (F := F) m
  rw [doublePairing, e' _ (b β)]
  simp only [e _ (a _)]; rfl

theorem prods_translate (m : Ω ∈ prods s x.χ) (a b c d : GL (Fin N) K) : (fun k => Ω (a * k.1 * b, c * k.2 * d)) ∈ prods s x.χ := by
  induction m using Submodule.span_induction with
  | zero => exact zero_mem _
  | add Ω Ω' _ _ e e' => exact add_mem e e'
  | smul r Ω _ e => exact Submodule.smul_mem _ r e
  | mem Ω h =>
    obtain ⟨f, hf, g, hg, rfl⟩ := h
    exact Submodule.subset_span ⟨_, dom_translate hf a b, _, dom_translate hg c d, rfl⟩

theorem pair_gen {f g : GL (Fin N) K → ℂ_[p]} (hf : f ∈ dom N s x.χ) (hg : g ∈ dom N (!s) x.χ) (α β : Pole p (F.Idx N)) :
    doublePairing F s (fun k => f k.1 * g k.2) x α β = tn F s f x α * tn F (!s) g x β := by
  obtain ⟨T, e⟩ := BoundaryVector.exists_form F (!s) x β
  obtain ⟨T', e'⟩ := BoundaryVector.exists_form F s x α
  have i (k) : tn F (!s) (fun k' => f k * g k') x β = tn F (!s) g x β * f k := by
    rw [show (fun k' => f k * g k') = f k • g from rfl, e _ hg, e _ (Submodule.smul_mem (dom N (!s) x.χ) (f k) hg), map_smul, smul_eq_mul, mul_comm]
  simp only [doublePairing, i]
  rw [show (fun k => tn F (!s) g x β * f k) = tn F (!s) g x β • f from rfl, e' _ hf, e' _ (Submodule.smul_mem (dom N s x.χ) (tn F (!s) g x β) hf),
    map_smul, smul_eq_mul, mul_comm]

theorem hasSum_doublePairing_right (m : Ω ∈ prods s x.χ) (g h : GL (Fin N) K) (α β : Pole p (F.Idx N)) :
    HasSum (fun β' => algebraMap (NormalClosureIntegers K) ℂ_[p] (cf F g h β' β) * doublePairing F s Ω x α β')
      ((x.χ (g * h).det : ℂ_[p])⁻¹ * doublePairing F s (fun k => Ω (k.1, g * k.2 * h)) x α β) := by
  choose T hT using fun β' => exists_pair_form (F := F) (s := s) x α β'
  have m' : (fun k => Ω (k.1, g * k.2 * h)) ∈ prods s x.χ := by simpa using prods_translate m 1 1 g h
  rw [hT β _ m']
  simp only [hT _ _ m]
  change HasSum _ (_ * T β (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun k : GL (Fin N) K × GL (Fin N) K => (k.1, g * k.2 * h)) Ω))
  clear m'
  induction m using Submodule.span_induction with
  | zero => simp [hasSum_zero]
  | add Ω Ω' _ _ e e' => simpa [mul_add] using e.add e'
  | smul r Ω _ e => simpa [mul_left_comm r] using e.mul_left r
  | mem Ω k =>
    obtain ⟨f, hf, f', hf', rfl⟩ := k
    have tr := dom_translate hf' g h
    simp only [← hT _ _ (Submodule.subset_span ⟨f, hf, f', hf', rfl⟩)]
    change HasSum _ (_ * T β (fun k : GL (Fin N) K × GL (Fin N) K => f k.1 * f' (g * k.2 * h)))
    rw [← hT _ _ (Submodule.subset_span ⟨f, hf, _, tr, rfl⟩), pair_gen hf tr]
    simpa [pair_gen hf hf', mul_left_comm] using (weakSum_tn_translate (F := F) hf' g h β).mul_left (tn F s f x α)

theorem hasSum_doublePairing_left (m : Ω ∈ prods s x.χ) (g h : GL (Fin N) K) (α β : Pole p (F.Idx N)) :
    HasSum (fun α' => algebraMap (NormalClosureIntegers K) ℂ_[p] (cf F g h α' α) * doublePairing F s Ω x α' β)
      ((x.χ (g * h).det : ℂ_[p])⁻¹ * doublePairing F s (fun k => Ω (g * k.1 * h, k.2)) x α β) := by
  choose T hT using fun α' => exists_pair_form (F := F) (s := s) x α' β
  have m' : (fun k => Ω (g * k.1 * h, k.2)) ∈ prods s x.χ := by simpa using prods_translate m g h 1 1
  rw [hT α _ m']
  simp only [hT _ _ m]
  change HasSum _ (_ * T α (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun k : GL (Fin N) K × GL (Fin N) K => (g * k.1 * h, k.2)) Ω))
  clear m'
  induction m using Submodule.span_induction with
  | zero => simp [hasSum_zero]
  | add Ω Ω' _ _ e e' => simpa [mul_add] using e.add e'
  | smul r Ω _ e => simpa [mul_left_comm r] using e.mul_left r
  | mem Ω k =>
    obtain ⟨f, hf, f', hf', rfl⟩ := k
    have tr := dom_translate hf g h
    simp only [← hT _ _ (Submodule.subset_span ⟨f, hf, f', hf', rfl⟩)]
    change HasSum _ (_ * T α (fun k : GL (Fin N) K × GL (Fin N) K => f (g * k.1 * h) * f' k.2))
    rw [← hT _ _ (Submodule.subset_span ⟨_, tr, f', hf', rfl⟩), pair_gen tr hf']
    simpa [pair_gen hf hf', mul_assoc] using (weakSum_tn_translate (F := F) hf g h α).mul_right (tn F (!s) f' x β)

include F in
theorem indicator_dom {h : ℕ} {A : Set (GL (Fin N) K)} (le : A ⊆ Vec.cpt K N) (st : ∀ a ∈ A, ∀ u ∈ lev K N h, a * u ∈ A)
    {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ) {D : Emb p K → ℤ} (big : ∀ σ, (N : ℤ) + D σ ≤ integerWeights χ σ) (m) : A.indicator (monom m D) ∈ dom N s χ := by
  have c : IsClopen A := BoundaryVector.clopen (mem_of_superset (basis_lev.mem h) fun u k a m => st a m u k)
  have z (f : _ → ℂ_[p]) (x) (n : x ∉ Vec.cpt K N) : A.indicator f x = 0 := Set.indicator_of_notMem (fun m => n (le m)) _
  obtain ⟨h, c, u⟩ := (tt_pol F (s := s) (Φ := A.indicator 1) (φ := fun x => A.indicator (monom m D) x / algHom (integerWeights χ) x.det)
    ⟨(LocallyConstant.charFn ℂ_[p] c).2, .intro Vec.RationalInterpolation.isCompact_cpt (z 1)⟩ (fun σ => ∏ i, ∏ j, .X (i, j) ^ m σ i j) (k := integerWeights χ - D)
    (fun σ _ => le_sub_iff_add_le.2 (big σ)) fun x => by
      conv_lhs => rw [← add_sub_cancel D (integerWeights χ), BoundaryVector.algHom_add]
      by_cases k : x ∈ A <;> simp [k, monom, mul_div_mul_left]).1
  obtain ⟨h, c, u⟩ := BoundaryVector.IsUniformlyDominant.sm (φ := fun _ : Unit => A.indicator (monom m D)) alg ⟨h, c, fun _ => u⟩ fun _ => z _
  exact ⟨h, c, u ()⟩

include F in
theorem monom_prods {h : ℕ} {U : Set (GL (Fin N) K × GL (Fin N) K)} (le : U ⊆ Vec.cpt K N ×ˢ Vec.cpt K N)
    (st : ∀ k, ∀ u ∈ lev K N h, ∀ v ∈ lev K N h, (k.1 * u, k.2 * v) ∈ U ↔ k ∈ U)
    {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ) {D : Emb p K → ℤ} (big : ∀ σ, (N : ℤ) + D σ ≤ integerWeights χ σ) (m) (a b : GL (Fin N) K) :
    U.indicator (fun k => monom m D (a * (k.1 * k.2) * b)) ∈ prods s χ := by
  obtain ⟨T, r, hr⟩ := exists_cells (p := p) N K h
  let A (t : GL (Fin N) K) : Set (GL (Fin N) K) := {x | x ∈ Vec.cpt K N ∧ r x = t}
  have hA (t) : ∀ y ∈ A t, ∀ u ∈ lev K N h, y * u ∈ A t := fun y hy u hu =>
    ⟨(compactSubgroupGL K N).mul_mem hy.1 (iw_le_cptG (lev_le hu)), ((hr y hy.1).2.2 _ (by simpa using hu)).trans hy.2⟩
  let Z : Submonoid (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) := ⟨⟨{f | ∃ m m', ∀ k : GL (Fin N) K × GL (Fin N) K, f k = monom m 0 k.1 * monom m' 0 k.2},
    fun ⟨m, m', e⟩ ⟨n, n', e'⟩ => ⟨m + n, m' + n', fun k => by
      rw [Pi.mul_apply, e, e', mul_mul_mul_comm, ← BoundaryVector.monom_add, ← BoundaryVector.monom_add, add_zero]⟩⟩, 0, 0, by simp [monom, algHom_apply]⟩
  let P : GL (Fin N) K × GL (Fin N) K → ℂ_[p] := ∏ σ, ∏ i, ∏ j, (∑ r, ∑ c, ∑ d, (embIn ℂ_[p] σ (b⁻¹ i r) * embIn ℂ_[p] σ (a⁻¹ d j)) •
    fun k : GL (Fin N) K × GL (Fin N) K => embIn ℂ_[p] σ (k.1⁻¹ c d) * embIn ℂ_[p] σ (k.2⁻¹ r c)) ^ m σ i j
  have mem : P ∈ Algebra.adjoin ℂ_[p] (Z : Set _) := prod_mem fun σ _ => prod_mem fun i _ => prod_mem fun j _ => pow_mem
    (sum_mem fun r _ => sum_mem fun c _ => sum_mem fun d _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin
      (by exact ⟨_, _, fun k => (congrArg₂ _ (BoundaryVector.monom_single σ c d k.1) (BoundaryVector.monom_single σ r c k.2)).symm⟩)) _) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  have box (t t') : (fun k => (A t).indicator (monom 0 D) k.1 * (A t').indicator (monom 0 D) k.2) * P ∈ prods (N := N) s χ := by
    refine (Submodule.span_le (p := (prods (N := N) s χ).comap (LinearMap.mulLeft ℂ_[p]
      fun k : GL (Fin N) K × GL (Fin N) K => (A t).indicator (monom 0 D) k.1 * (A t').indicator (monom 0 D) k.2))).2 ?_ mem
    rintro f ⟨m, m', e⟩
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.subset_span
      ⟨_, indicator_dom (F := F) (fun _ k => k.1) (hA t) alg big m, _, indicator_dom (F := F) (fun _ k => k.1) (hA t') alg big m', rfl⟩))
    rw [LinearMap.mulLeft_apply, Pi.mul_apply, e, mul_mul_mul_comm]
    simp only [← Set.indicator_mul_left, ← BoundaryVector.monom_add, zero_add, add_zero]
  have ent (k : GL (Fin N) K × GL (Fin N) K) (σ i j) : ∑ r, ∑ c, ∑ d, embIn ℂ_[p] σ (b⁻¹ i r) * embIn ℂ_[p] σ (a⁻¹ d j) * (embIn ℂ_[p] σ (k.1⁻¹ c d) * embIn ℂ_[p] σ (k.2⁻¹ r c)) =
      embIn ℂ_[p] σ ((a * (k.1 * k.2) * b)⁻¹ i j) := by
    simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hP (k : GL (Fin N) K × GL (Fin N) K) : P k = ∏ σ, ∏ i, ∏ j, embIn ℂ_[p] σ ((a * (k.1 * k.2) * b)⁻¹ i j) ^ m σ i j := by
    simp only [P, Finset.prod_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => congrArg (· ^ _) (ent k σ i j)
  clear_value P
  let Q (t : GL (Fin N) K × GL (Fin N) K) : GL (Fin N) K × GL (Fin N) K → ℂ_[p] :=
    ((algHom D a.det : ℂ_[p]) * algHom D b.det * U.indicator (fun _ => 1) t) • ((fun k => (A t.1).indicator (monom 0 D) k.1 * (A t.2).indicator (monom 0 D) k.2) * P)
  have all : (∑ t ∈ T ×ˢ T, Q t) ∈ prods (N := N) s χ := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (box t.1 t.2)
  refine Set.mem_of_eq_of_mem (funext fun k => ?_) all
  rw [Finset.sum_apply]
  by_cases mk : k ∈ Vec.cpt K N ×ˢ Vec.cpt K N
  · have e₁ := hr _ mk.1
    have e₂ := hr _ mk.2
    have iff : (r k.1, r k.2) ∈ U ↔ k ∈ U := by simpa using (st (r k.1, r k.2) _ e₁.2.1 _ e₂.2.1).symm
    rw [Finset.sum_eq_single_of_mem (r k.1, r k.2) (Finset.mem_product.2 ⟨e₁.1, e₂.1⟩) fun t _ n => by
      by_cases k₁ : k.1 ∈ A t.1 <;> by_cases k₂ : k.2 ∈ A t.2 <;> simp [Q, k₁, k₂]
      exact absurd (Prod.ext k₁.2.symm k₂.2.symm) n]
    have k₁ : k.1 ∈ A (r k.1) := ⟨mk.1, rfl⟩
    have k₂ : k.2 ∈ A (r k.2) := ⟨mk.2, rfl⟩
    simp only [Q, hP, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Set.indicator_of_mem k₁, Set.indicator_of_mem k₂]
    by_cases u : k ∈ U
    · simp [u, iff.2 u, monom, -mul_inv_rev, -Matrix.coe_units_inv]; ring
    · simp [u, mt iff.1 u]
  · rw [Set.indicator_of_notMem fun u => mk (le u)]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    by_cases k₁ : k.1 ∈ A t.1 <;> by_cases k₂ : k.2 ∈ A t.2 <;> simp [Q, k₁, k₂]
    exact absurd ⟨k₁.1, k₂.1⟩ mk

end ArtinAllFieldsProofs.AnalyticPairing.ShVal

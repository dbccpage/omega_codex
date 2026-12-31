import Mathlib
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
section
noncomputable section
namespace UniformisedCohomology
def sphereInv (x : OnePoint ℂ) : OnePoint ℂ := x.elim ((0 : ℂ) : OnePoint ℂ) fun c => if c = 0 then OnePoint.infty else ((c⁻¹ : ℂ) : OnePoint ℂ)
structure IsPlace₂ (K : Type) [Field K] [Algebra ℂ K] (v : K → OnePoint ℂ) : Prop where
  alg : ∀ c : ℂ, v (algebraMap ℂ K c) = (c : OnePoint ℂ)
  add : ∀ (a b : K) (x y : ℂ), v a = x → v b = y → v (a + b) = ((x + y : ℂ) : OnePoint ℂ)
  mul : ∀ (a b : K) (x y : ℂ), v a = x → v b = y → v (a * b) = ((x * y : ℂ) : OnePoint ℂ)
  inv : ∀ a : K, a ≠ 0 → v a⁻¹ = sphereInv (v a)
def Pl (K : Type) [Field K] [Algebra ℂ K] : Type := {v : K → OnePoint ℂ // IsPlace₂ K v}
instance (K : Type) [Field K] [Algebra ℂ K] : TopologicalSpace (Pl K) := instTopologicalSpaceSubtype
def Pl.val {K : Type} [Field K] [Algebra ℂ K] (t : Pl K) (a : K) : OnePoint ℂ := t.1 a
def Pl.cv {K : Type} [Field K] [Algebra ℂ K] (t : Pl K) (a : K) : ℂ := (t.val a).elim 0 id
def Pl.res {K K' : Type} [Field K] [Algebra ℂ K] [Field K'] [Algebra ℂ K'] [Algebra K K'] [IsScalarTower ℂ K K']
    (t : Pl K') : Pl K :=
  ⟨fun a => t.1 (algebraMap K K' a),
    ⟨fun c => by rw [← IsScalarTower.algebraMap_apply]; exact t.2.alg c,
     fun a b x y ha hb => by rw [map_add]; exact t.2.add _ _ x y ha hb,
     fun a b x y ha hb => by rw [map_mul]; exact t.2.mul _ _ x y ha hb,
     fun a ha => by rw [map_inv₀]; exact t.2.inv _ ((map_ne_zero _).2 ha)⟩⟩
section ff
open scoped Classical
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K]
def zc : K := algebraMap (RatFunc ℂ) K RatFunc.X
variable [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K]
def Pl.z {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] (t : Pl K) : OnePoint ℂ := t.val (zc K)
def HolOn (W : Set ℂ) (F : Pl K → ℂ) : Prop := ∀ (U : Set ℂ) (σ : U → Pl K), IsOpen U → U ⊆ W → Continuous σ →
  (∀ c, (σ c).z = ((c : ℂ) : OnePoint ℂ)) → DifferentiableOn ℂ (fun c => if h : c ∈ U then F (σ ⟨c, h⟩) else 0) U
def ModOn (W : Set ℂ) (F : Pl K → ℂ) : Prop := ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ C : Set ℂ, IsCompact C → C ⊆ W →
  ∃ M : ℝ, ∀ (t : Pl K) (c : ℂ), c ∈ C → t.z = (c : OnePoint ℂ) → ‖Q.eval c * F t‖ ≤ M
end ff
end UniformisedCohomology
end
end
section
open Filter Topology OnePoint
noncomputable section
namespace UniformisedCohomology
namespace PlaceTopology

theorem sphereInv_coe_of_ne_zero {c : ℂ} (h : c ≠ 0) : sphereInv (c : OnePoint ℂ) = ((c⁻¹ : ℂ) : OnePoint ℂ) := by
  simp [sphereInv, h]

theorem sphereInv_coe_zero : sphereInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  simp [sphereInv]

theorem sphereInv_infty : sphereInv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

theorem tendsto_sphereInv_infty :
    Tendsto (fun c : ℂ => sphereInv (c : OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 (sphereInv OnePoint.infty)) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, sphereInv_infty]
  have h1 : Tendsto (fun c : ℂ => ((c⁻¹ : ℂ) : OnePoint ℂ)) (Bornology.cobounded ℂ)
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
    (OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
  refine h1.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with c hc
  exact (sphereInv_coe_of_ne_zero hc).symm

theorem continuous_sphereInv_coe : Continuous (fun c : ℂ => sphereInv (c : OnePoint ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro c
  by_cases hc : c = 0
  · subst hc
    show Tendsto _ _ (𝓝 (sphereInv ((0 : ℂ) : OnePoint ℂ)))
    rw [sphereInv_coe_zero, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
    constructor
    · have h1 : Tendsto (fun c : ℂ => ((c⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
        have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
        exact h2.comp tendsto_inv₀_nhdsNE_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact (sphereInv_coe_of_ne_zero hc).symm
    · rw [tendsto_pure_left]
      intro s hs
      simpa [sphereInv_coe_zero] using mem_of_mem_nhds hs
  · have h1 : ContinuousAt (fun c : ℂ => ((c⁻¹ : ℂ) : OnePoint ℂ)) c :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hc)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hc] with d hd
    exact (sphereInv_coe_of_ne_zero hd).symm

theorem continuous_sphereInv : Continuous sphereInv :=
  (OnePoint.continuous_iff sphereInv).2 ⟨tendsto_sphereInv_infty, continuous_sphereInv_coe⟩

theorem isClosed_op (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
    IsClosed {p : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ |
      ∀ x y : ℂ, p.1 = x → p.2.1 = y → p.2.2 = ((f (x, y) : ℂ) : OnePoint ℂ)} := by
  have hE : Topology.IsOpenEmbedding
      (Prod.map (Prod.map ((↑) : ℂ → OnePoint ℂ) ((↑) : ℂ → OnePoint ℂ)) (id : OnePoint ℂ → OnePoint ℂ)) :=
    (OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe).prodMap
      Topology.IsOpenEmbedding.id
  have hW : IsOpen {q : (ℂ × ℂ) × OnePoint ℂ | q.2 ≠ ((f q.1 : ℂ) : OnePoint ℂ)} :=
    isOpen_ne_fun continuous_snd (OnePoint.continuous_coe.comp (hf.comp continuous_fst))
  have hI := hE.isOpenMap _ hW
  have hc : IsClosed (((fun p : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ => ((p.1, p.2.1), p.2.2)) ⁻¹'
      (Prod.map (Prod.map ((↑) : ℂ → OnePoint ℂ) ((↑) : ℂ → OnePoint ℂ)) (id : OnePoint ℂ → OnePoint ℂ) ''
      {q : (ℂ × ℂ) × OnePoint ℂ | q.2 ≠ ((f q.1 : ℂ) : OnePoint ℂ)}))ᶜ) :=
    (hI.preimage (by fun_prop)).isClosed_compl
  convert hc using 1
  ext ⟨a, b, g⟩
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, not_exists, not_and]
  constructor
  · rintro h ⟨⟨x, y⟩, e⟩ hne heq
    simp only [Prod.map_apply, id, Prod.mk.injEq] at heq
    obtain ⟨⟨h1, h2⟩, h3⟩ := heq
    exact hne (h3.trans (h x y h1.symm h2.symm))
  · intro h x y h1 h2
    by_contra hne
    exact h ((x, y), g) hne (by simp [h1, h2])

theorem isClosed_setOf_isPlace (K : Type) [Field K] [Algebra ℂ K] : IsClosed {v : K → OnePoint ℂ | IsPlace₂ K v} := by
  have hset : {v : K → OnePoint ℂ | IsPlace₂ K v} =
      (⋂ c : ℂ, {v | v (algebraMap ℂ K c) = (c : OnePoint ℂ)}) ∩
      (⋂ a : K, ⋂ b : K, {v | (v a, v b, v (a + b)) ∈ {p : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ |
        ∀ x y : ℂ, p.1 = x → p.2.1 = y → p.2.2 = (((fun q : ℂ × ℂ => q.1 + q.2) (x, y) : ℂ) : OnePoint ℂ)}}) ∩
      (⋂ a : K, ⋂ b : K, {v | (v a, v b, v (a * b)) ∈ {p : OnePoint ℂ × OnePoint ℂ × OnePoint ℂ |
        ∀ x y : ℂ, p.1 = x → p.2.1 = y → p.2.2 = (((fun q : ℂ × ℂ => q.1 * q.2) (x, y) : ℂ) : OnePoint ℂ)}}) ∩
      (⋂ a : K, ⋂ _ : a ≠ 0, {v | v a⁻¹ = sphereInv (v a)}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.alg, h.add⟩, h.mul⟩, h.inv⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [hset]
  refine (((isClosed_iInter fun c => ?_).inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => ?_)).inter
    (isClosed_iInter fun a => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact (isClosed_op (fun q : ℂ × ℂ => q.1 + q.2) (by fun_prop)).preimage
      ((continuous_apply a).prodMk ((continuous_apply b).prodMk (continuous_apply (a + b))))
  · exact (isClosed_op (fun q : ℂ × ℂ => q.1 * q.2) (by fun_prop)).preimage
      ((continuous_apply a).prodMk ((continuous_apply b).prodMk (continuous_apply (a * b))))
  · exact isClosed_eq (continuous_apply _) (continuous_sphereInv.comp (continuous_apply _))

theorem compactSpace (K : Type) [Field K] [Algebra ℂ K] : CompactSpace (Pl K) :=
  isCompact_iff_compactSpace.1 (isClosed_setOf_isPlace K).isCompact

theorem t2Space (K : Type) [Field K] [Algebra ℂ K] : T2Space (Pl K) :=
  inferInstanceAs (T2Space {v : K → OnePoint ℂ // IsPlace₂ K v})

theorem continuous_val (K : Type) [Field K] [Algebra ℂ K] : Continuous (fun t : Pl K => t.1) :=
  continuous_subtype_val

theorem continuous_res (K K' : Type) [Field K] [Algebra ℂ K] [Field K'] [Algebra ℂ K'] [Algebra K K']
    [IsScalarTower ℂ K K'] : Continuous (Pl.res : Pl K' → Pl K) :=
  continuous_induced_rng.2 (continuous_pi fun a =>
    (continuous_apply (algebraMap K K' a)).comp (continuous_val K'))

end PlaceTopology
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace RationalLocalFactorization

lemma ne_of_dvd {p q : ℂ[X]} (h : p ∣ q) {c : ℂ} (hq : q.eval c ≠ 0) : p.eval c ≠ 0 := by
  obtain ⟨r, rfl⟩ := h; rw [eval_mul] at hq; exact left_ne_zero_of_mul hq

def locAt (c : ℂ) : Subring (RatFunc ℂ) where
  carrier := {q | (RatFunc.denom q).eval c ≠ 0}
  mul_mem' {a b} ha hb := ne_of_dvd (RatFunc.denom_mul_dvd a b) (by rw [eval_mul]; exact mul_ne_zero ha hb)
  one_mem' := by simp
  add_mem' {a b} ha hb := ne_of_dvd (RatFunc.denom_add_dvd a b) (by rw [eval_mul]; exact mul_ne_zero ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    have : -a = RatFunc.C (-1) * a := by simp
    show (RatFunc.denom (-a)).eval c ≠ 0
    rw [this]; exact ne_of_dvd (RatFunc.denom_mul_dvd _ _) (by rw [eval_mul, RatFunc.denom_C]; simpa using ha)

lemma mem_locAt {c : ℂ} {q : RatFunc ℂ} : q ∈ locAt c ↔ (RatFunc.denom q).eval c ≠ 0 := Iff.rfl

def evAt (c : ℂ) : locAt c →+* ℂ where
  toFun q := RatFunc.eval (RingHom.id ℂ) c q
  map_one' := RatFunc.eval_one (RingHom.id ℂ) c
  map_mul' a b := RatFunc.eval_mul (RingHom.id ℂ) c (x := a.1) (y := b.1) a.2 b.2
  map_zero' := RatFunc.eval_zero (RingHom.id ℂ) c
  map_add' a b := RatFunc.eval_add (RingHom.id ℂ) c (x := a.1) (y := b.1) a.2 b.2

lemma poly_mem (c : ℂ) (p : ℂ[X]) : algebraMap ℂ[X] (RatFunc ℂ) p ∈ locAt c := by
  rw [mem_locAt, RatFunc.denom_algebraMap (K := ℂ)]; simp

lemma evAt_poly (c : ℂ) (p : ℂ[X]) : evAt c ⟨_, poly_mem c p⟩ = p.eval c := by
  show RatFunc.eval _ c _ = _; rw [RatFunc.eval_algebraMap]; simp

lemma div_mem {c : ℂ} (p q : ℂ[X]) (hq : q.eval c ≠ 0) :
    algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q ∈ locAt c :=
  ne_of_dvd (RatFunc.denom_div_dvd p q) hq

lemma evAt_div {c : ℂ} (p q : ℂ[X]) (hq : q.eval c ≠ 0) :
    evAt c ⟨_, div_mem p q hq⟩ = p.eval c / q.eval c := by
  have hq0 : algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 := by
    intro h; apply hq; rw [(IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h.trans (map_zero _).symm)]; simp
  have e : (⟨_, div_mem p q hq⟩ : locAt c) * ⟨_, poly_mem c q⟩ = ⟨_, poly_mem c p⟩ := by
    apply Subtype.ext; simp [div_mul_cancel₀ _ hq0]
  have := congrArg (evAt c) e
  rw [map_mul, evAt_poly, evAt_poly] at this
  rw [← this, mul_div_cancel_right₀ _ hq]

lemma bad_finite (q : RatFunc ℂ) : {c : ℂ | q ∉ locAt c}.Finite := by
  have : {c : ℂ | q ∉ locAt c} = {c | IsRoot (RatFunc.denom q) c} := by ext c; simp [mem_locAt]
  rw [this]; exact Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero q)

lemma factor (c : ℂ) {q : RatFunc ℂ} (hq : q ≠ 0) : ∃ (n : ℤ) (u : locAt c), evAt c u ≠ 0 ∧
    q = (RatFunc.X - RatFunc.C c) ^ n * (u : RatFunc ℂ) := by
  have hn : RatFunc.num q ≠ 0 := by rwa [Ne, RatFunc.num_eq_zero_iff]
  obtain ⟨p1, h1, d1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hn c
  obtain ⟨p2, h2, d2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (RatFunc.denom_ne_zero q) c
  rw [dvd_iff_isRoot] at d1 d2
  change eval c p1 ≠ 0 at d1; change eval c p2 ≠ 0 at d2
  refine ⟨(rootMultiplicity c (RatFunc.num q) : ℤ) - rootMultiplicity c (RatFunc.denom q),
    ⟨_, div_mem p1 p2 d2⟩, by rw [evAt_div p1 p2 d2]; exact div_ne_zero d1 d2, ?_⟩
  have hX : (RatFunc.X - RatFunc.C c : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (X - C c) := by simp
  have h0 : (RatFunc.X - RatFunc.C c : RatFunc ℂ) ≠ 0 := by
    rw [hX]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_sub_C_ne_zero c)
  have hd : algebraMap ℂ[X] (RatFunc ℂ) p2 ≠ 0 := by
    intro h; apply d2; rw [(IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h.trans (map_zero _).symm)]; simp
  conv_lhs => rw [← RatFunc.num_div_denom q, h1, h2]
  simp only [map_mul, map_pow, ← hX, zpow_sub₀ h0, zpow_natCast]
  field_simp

end RationalLocalFactorization
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace RationalPlaceValues
variable {K : Type} [Field K] [Algebra ℂ K] (t : Pl K)

lemma sphereInv_coe_eq_inv {x : ℂ} (hx : x ≠ 0) : sphereInv (x : OnePoint ℂ) = ((x⁻¹ : ℂ) : OnePoint ℂ) := by
  show (if x = 0 then OnePoint.infty else ((x⁻¹ : ℂ) : OnePoint ℂ)) = _; rw [if_neg hx]
lemma sphereInv_zero_eq_infty : sphereInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  show (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = _; rw [if_pos rfl]
lemma sphereInv_infty_eq_zero : sphereInv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

lemma v_alg (c : ℂ) : t.1 (algebraMap ℂ K c) = c := t.2.alg c
lemma v_zero : t.1 0 = (0 : ℂ) := by simpa using t.2.alg 0
lemma v_one : t.1 1 = (1 : ℂ) := by simpa using t.2.alg 1
lemma v_add {a b : K} {x y : ℂ} (ha : t.1 a = x) (hb : t.1 b = y) : t.1 (a + b) = ((x + y : ℂ) : OnePoint ℂ) :=
  t.2.add a b x y ha hb
lemma v_mul {a b : K} {x y : ℂ} (ha : t.1 a = x) (hb : t.1 b = y) : t.1 (a * b) = ((x * y : ℂ) : OnePoint ℂ) :=
  t.2.mul a b x y ha hb
lemma v_neg {a : K} {x : ℂ} (ha : t.1 a = x) : t.1 (-a) = ((-x : ℂ) : OnePoint ℂ) := by
  have : -a = algebraMap ℂ K (-1) * a := by simp
  rw [this]; simpa using v_mul t (v_alg t (-1)) ha
lemma v_sub {a b : K} {x y : ℂ} (ha : t.1 a = x) (hb : t.1 b = y) : t.1 (a - b) = ((x - y : ℂ) : OnePoint ℂ) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact v_add t ha (v_neg t hb)
lemma v_add_infty {a b : K} {y : ℂ} (ha : t.1 a = OnePoint.infty) (hb : t.1 b = y) :
    t.1 (a + b) = OnePoint.infty := by
  rcases h : t.1 (a + b) with _ | w
  · rfl
  · have := v_sub t h hb; rw [add_sub_cancel_right, ha] at this; exact absurd this (by simp)
lemma v_pow {a : K} {x : ℂ} (ha : t.1 a = x) (n : ℕ) : t.1 (a ^ n) = ((x ^ n : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => simpa using v_one t
  | succ n ih => rw [pow_succ, pow_succ]; exact v_mul t ih ha
lemma v_sum {ι : Type*} (s : Finset ι) (f : ι → K) (g : ι → ℂ) (h : ∀ i ∈ s, t.1 (f i) = g i) :
    t.1 (∑ i ∈ s, f i) = ((∑ i ∈ s, g i : ℂ) : OnePoint ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v_zero t
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact v_add t (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
lemma v_prod {ι : Type*} (s : Finset ι) (f : ι → K) (g : ι → ℂ) (h : ∀ i ∈ s, t.1 (f i) = g i) :
    t.1 (∏ i ∈ s, f i) = ((∏ i ∈ s, g i : ℂ) : OnePoint ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v_one t
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact v_mul t (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
lemma ne_zero_of {a : K} {x : ℂ} (ha : t.1 a = x) (hx : x ≠ 0) : a ≠ 0 := by
  rintro rfl; rw [v_zero] at ha; exact hx (OnePoint.coe_injective ha).symm
lemma ne_zero_of_infty {a : K} (ha : t.1 a = OnePoint.infty) : a ≠ 0 := by
  rintro rfl; rw [v_zero] at ha; exact OnePoint.coe_ne_infty _ ha
lemma v_inv {a : K} {x : ℂ} (ha : t.1 a = x) (hx : x ≠ 0) : t.1 a⁻¹ = ((x⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [t.2.inv a (ne_zero_of t ha hx), ha, sphereInv_coe_eq_inv hx]
lemma v_inv_zero {a : K} (ha : t.1 a = (0 : ℂ)) (h0 : a ≠ 0) : t.1 a⁻¹ = OnePoint.infty := by
  rw [t.2.inv a h0, ha, sphereInv_zero_eq_infty]
lemma v_inv_infty {a : K} (ha : t.1 a = OnePoint.infty) : t.1 a⁻¹ = (0 : ℂ) := by
  rw [t.2.inv a (ne_zero_of_infty t ha), ha, sphereInv_infty_eq_zero]
lemma v_of_inv {a : K} (ha : t.1 a⁻¹ = (0 : ℂ)) (h0 : a ≠ 0) : t.1 a = OnePoint.infty := by
  simpa using v_inv_zero t ha (inv_ne_zero h0)

section rat
variable [Algebra (RatFunc ℂ) K] [IsScalarTower ℂ (RatFunc ℂ) K]
open RationalLocalFactorization

lemma v_poly {c : ℂ} (hz : t.z = c) (p : ℂ[X]) :
    t.1 (algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) p)) = p.eval c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using v_add t hp hq
  | monomial n a =>
    have hX : t.1 (algebraMap (RatFunc ℂ) K RatFunc.X) = c := hz
    have e : algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) (monomial n a)) =
        algebraMap ℂ K a * algebraMap (RatFunc ℂ) K RatFunc.X ^ n := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rw [e]; simpa using v_mul t (v_alg t a) (v_pow t hX n)

lemma v_rat {c : ℂ} (hz : t.z = c) (q : locAt c) :
    t.1 (algebraMap (RatFunc ℂ) K q) = ((evAt c q : ℂ) : OnePoint ℂ) := by
  have hd : (RatFunc.denom (q : RatFunc ℂ)).eval c ≠ 0 := q.2
  have e : (q : RatFunc ℂ) = algebraMap ℂ[X] _ (RatFunc.num (q : RatFunc ℂ)) *
      (algebraMap ℂ[X] _ (RatFunc.denom (q : RatFunc ℂ)))⁻¹ := by
    rw [← div_eq_mul_inv, RatFunc.num_div_denom]
  have hq : evAt c q = (RatFunc.num (q : RatFunc ℂ)).eval c / (RatFunc.denom (q : RatFunc ℂ)).eval c := by
    rw [← evAt_div _ _ hd]; congr 1; exact Subtype.ext (RatFunc.num_div_denom _).symm
  rw [hq]; conv_lhs => rw [e, map_mul, map_inv₀]
  rw [div_eq_mul_inv]
  exact v_mul t (v_poly t hz _) (v_inv t (v_poly t hz _) hd)

lemma place_X_sub_C_eq_zero {c : ℂ} (hz : t.z = c) :
    t.1 (algebraMap (RatFunc ℂ) K (RatFunc.X - RatFunc.C c)) = (0 : ℂ) := by
  have hX : t.1 (algebraMap (RatFunc ℂ) K RatFunc.X) = c := hz
  have e : algebraMap (RatFunc ℂ) K (RatFunc.C c) = algebraMap ℂ K c := by
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  rw [map_sub, e]
  simpa using v_sub t hX (v_alg t c)

end rat
end RationalPlaceValues
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace RegularAtMinpoly
open RationalLocalFactorization RationalPlaceValues

def RegAt (c : ℂ) (F : (RatFunc ℂ)[X]) : Prop := ∀ n, F.coeff n ∈ locAt c

lemma regAt_iff {c : ℂ} {F : (RatFunc ℂ)[X]} : RegAt c F ↔ ∃ F' : (locAt c)[X], F'.map (locAt c).subtype = F := by
  constructor
  · intro h; exact ⟨F.toSubring (locAt c) (fun x hx => by
      obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx; exact h n), map_toSubring _ _ _⟩
  · rintro ⟨F', rfl⟩ n; rw [coeff_map]; exact (F'.coeff n).2

open scoped Classical in
def evalAtRegular (c w : ℂ) (F : (RatFunc ℂ)[X]) : ℂ :=
  if h : RegAt c F then eval₂ (evAt c) w (Classical.choose (regAt_iff.1 h)) else 0

lemma evalAtRegular_map {c w : ℂ} (F' : (locAt c)[X]) : evalAtRegular c w (F'.map (locAt c).subtype) = eval₂ (evAt c) w F' := by
  have h : RegAt c (F'.map (locAt c).subtype) := regAt_iff.2 ⟨F', rfl⟩
  rw [evalAtRegular, dif_pos h]; congr 1
  exact Polynomial.map_injective _ Subtype.val_injective (Classical.choose_spec (regAt_iff.1 h))

lemma evalAtRegular_add {c w : ℂ} {F G : (RatFunc ℂ)[X]} (hF : RegAt c F) (hG : RegAt c G) :
    RegAt c (F + G) ∧ evalAtRegular c w (F + G) = evalAtRegular c w F + evalAtRegular c w G := by
  obtain ⟨F', rfl⟩ := regAt_iff.1 hF; obtain ⟨G', rfl⟩ := regAt_iff.1 hG
  rw [← Polynomial.map_add]; exact ⟨regAt_iff.2 ⟨_, rfl⟩, by rw [evalAtRegular_map, evalAtRegular_map, evalAtRegular_map, eval₂_add]⟩

lemma evalAtRegular_mul {c w : ℂ} {F G : (RatFunc ℂ)[X]} (hF : RegAt c F) (hG : RegAt c G) :
    RegAt c (F * G) ∧ evalAtRegular c w (F * G) = evalAtRegular c w F * evalAtRegular c w G := by
  obtain ⟨F', rfl⟩ := regAt_iff.1 hF; obtain ⟨G', rfl⟩ := regAt_iff.1 hG
  rw [← Polynomial.map_mul]; exact ⟨regAt_iff.2 ⟨_, rfl⟩, by rw [evalAtRegular_map, evalAtRegular_map, evalAtRegular_map, eval₂_mul]⟩

lemma regAt_C_mul_X_pow {c : ℂ} {q : RatFunc ℂ} (hq : q ∈ locAt c) (n : ℕ) : RegAt c (monomial n q) :=
  regAt_iff.2 ⟨monomial n ⟨q, hq⟩, by simp⟩

lemma bad_set_finite (F : (RatFunc ℂ)[X]) : {c : ℂ | ¬ RegAt c F}.Finite := by
  refine ((F.support.finite_toSet.biUnion fun n _ => bad_finite (F.coeff n))).subset ?_
  intro c hc; simp only [RegAt, not_forall, Set.mem_ofPred_eq] at hc; obtain ⟨n, hn⟩ := hc
  refine Set.mem_biUnion (x := n) ?_ hn
  by_contra h0; simp only [Finset.mem_coe, mem_support_iff, not_not] at h0; rw [h0] at hn; exact hn (locAt c).zero_mem

section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K]

def ratFuncPowerBasis : PowerBasis (RatFunc ℂ) K := Field.powerBasisOfFiniteOfSeparable (RatFunc ℂ) K
def generatorMinpoly : (RatFunc ℂ)[X] := minpoly (RatFunc ℂ) (ratFuncPowerBasis K).gen
def coordP (a : K) : (RatFunc ℂ)[X] := ∑ i : Fin (ratFuncPowerBasis K).dim, monomial (i : ℕ) ((ratFuncPowerBasis K).basis.repr a i)

lemma dim_eq : (ratFuncPowerBasis K).dim = Module.finrank (RatFunc ℂ) K := (ratFuncPowerBasis K).finrank.symm
lemma generatorMinpoly_monic : (generatorMinpoly K).Monic := minpoly.monic (ratFuncPowerBasis K).isIntegral_gen
lemma natDegree_generatorMinpoly : (generatorMinpoly K).natDegree = (ratFuncPowerBasis K).dim := (ratFuncPowerBasis K).natDegree_minpoly
lemma aeval_generatorMinpoly : aeval (ratFuncPowerBasis K).gen (generatorMinpoly K) = 0 := minpoly.aeval _ _
lemma aeval_coordP (a : K) : aeval (ratFuncPowerBasis K).gen (coordP K a) = a := by
  conv_rhs => rw [← (ratFuncPowerBasis K).basis.sum_repr a]
  simp [coordP, map_sum, aeval_monomial, Algebra.smul_def, PowerBasis.basis_eq_pow, mul_comm]

lemma coordP_coeff (a : K) (n : ℕ) : (coordP K a).coeff n =
    if h : n < (ratFuncPowerBasis K).dim then (ratFuncPowerBasis K).basis.repr a ⟨n, h⟩ else 0 := by
  simp only [coordP, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩ (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp)]; simp
  · exact Finset.sum_eq_zero fun b _ => if_neg (fun e : (b : ℕ) = n => h (e ▸ b.2))

lemma generatorMinpoly_separable : (generatorMinpoly K).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) (ratFuncPowerBasis K).gen

end ff

section pl
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K] (t : Pl K)

lemma v_aeval {c w : ℂ} (hz : t.z = c) (y : K) (hy : t.1 y = w) (F : (RatFunc ℂ)[X]) (hF : RegAt c F) :
    t.1 (aeval y F) = ((evalAtRegular c w F : ℂ) : OnePoint ℂ) := by
  obtain ⟨F', rfl⟩ := regAt_iff.1 hF
  rw [evalAtRegular_map]
  clear hF
  induction F' using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.map_add] using v_add t hp hq
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, eval₂_monomial]
    exact v_mul t (v_rat t hz a) (v_pow t hy n)

end pl
end RegularAtMinpoly
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace SpecializedMinpoly
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly

open scoped Classical in
def mapAt (c : ℂ) (F : (RatFunc ℂ)[X]) : ℂ[X] :=
  if h : RegAt c F then (Classical.choose (regAt_iff.1 h)).map (evAt c) else 0

lemma mapAt_eq {c : ℂ} (F' : (locAt c)[X]) : mapAt c (F'.map (locAt c).subtype) = F'.map (evAt c) := by
  have h : RegAt c (F'.map (locAt c).subtype) := regAt_iff.2 ⟨F', rfl⟩
  rw [mapAt, dif_pos h]; congr 1
  exact Polynomial.map_injective _ Subtype.val_injective (Classical.choose_spec (regAt_iff.1 h))

lemma evalAtRegular_eq_eval_mapAt {c : ℂ} {F : (RatFunc ℂ)[X]} (h : RegAt c F) (w : ℂ) : evalAtRegular c w F = (mapAt c F).eval w := by
  obtain ⟨F', rfl⟩ := regAt_iff.1 h; rw [evalAtRegular_map, mapAt_eq, eval_map]

section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K]

lemma exists_bezout_generatorMinpoly : ∃ A B : (RatFunc ℂ)[X], A * generatorMinpoly K + B * derivative (generatorMinpoly K) = 1 := generatorMinpoly_separable K
def bezoutLeft : (RatFunc ℂ)[X] := Classical.choose (exists_bezout_generatorMinpoly K)
def bezoutRight : (RatFunc ℂ)[X] := Classical.choose (Classical.choose_spec (exists_bezout_generatorMinpoly K))
lemma bezout_generatorMinpoly_eq_one : bezoutLeft K * generatorMinpoly K + bezoutRight K * derivative (generatorMinpoly K) = 1 :=
  Classical.choose_spec (Classical.choose_spec (exists_bezout_generatorMinpoly K))

def GoodAt (c : ℂ) : Prop := RegAt c (generatorMinpoly K) ∧ RegAt c (bezoutLeft K) ∧ RegAt c (bezoutRight K)

lemma bad_finite' : {c : ℂ | ¬ GoodAt K c}.Finite := by
  refine ((bad_set_finite (generatorMinpoly K)).union ((bad_set_finite (bezoutLeft K)).union (bad_set_finite (bezoutRight K)))).subset ?_
  intro c hc; simp only [GoodAt, not_and_or, Set.mem_ofPred_eq, Set.mem_union] at hc ⊢; tauto

variable {K}
lemma good_monic {c : ℂ} (h : GoodAt K c) : (mapAt c (generatorMinpoly K)).Monic ∧ (mapAt c (generatorMinpoly K)).natDegree = (ratFuncPowerBasis K).dim := by
  obtain ⟨P', hP⟩ := regAt_iff.1 h.1
  have hm : P'.Monic := by
    have h1 := generatorMinpoly_monic K
    rw [← hP, Monic, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective] at h1
    exact Subtype.ext h1
  have hd : P'.natDegree = (ratFuncPowerBasis K).dim := by
    rw [← natDegree_generatorMinpoly K, ← hP, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
  rw [← hP, mapAt_eq]; exact ⟨hm.map _, by rw [hm.natDegree_map, hd]⟩

lemma good_sep {c : ℂ} (h : GoodAt K c) : (mapAt c (generatorMinpoly K)).Separable := by
  obtain ⟨P', hP⟩ := regAt_iff.1 h.1; obtain ⟨A', hA⟩ := regAt_iff.1 h.2.1; obtain ⟨B', hB⟩ := regAt_iff.1 h.2.2
  have e : A' * P' + B' * derivative P' = 1 := Polynomial.map_injective (locAt c).subtype Subtype.val_injective (by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, hP, hA, hB,
      bezout_generatorMinpoly_eq_one, Polynomial.map_one])
  rw [← hP, mapAt_eq]
  refine ⟨A'.map (evAt c), B'.map (evAt c), ?_⟩
  rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
    Polynomial.map_one]

lemma good_roots {c : ℂ} (h : GoodAt K c) :
    (mapAt c (generatorMinpoly K)).roots.Nodup ∧ (mapAt c (generatorMinpoly K)).roots.card = (ratFuncPowerBasis K).dim :=
  ⟨nodup_roots (good_sep h), by rw [IsAlgClosed.card_roots_eq_natDegree, (good_monic h).2]⟩

lemma deriv_ne {p : ℂ[X]} (hp : p.Separable) {w : ℂ} (hw : p.eval w = 0) : (derivative p).eval w ≠ 0 := by
  obtain ⟨a, b, e⟩ := hp
  intro h0; have := congrArg (eval w) e; simp [hw, h0] at this

end ff

section pl
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] [Algebra ℂ K]
  [IsScalarTower ℂ (RatFunc ℂ) K] (t : Pl K)

lemma v_gen {c : ℂ} (hz : t.z = c) (h : RegAt c (generatorMinpoly K)) :
    ∃ w : ℂ, t.1 (ratFuncPowerBasis K).gen = w ∧ (mapAt c (generatorMinpoly K)).eval w = 0 := by
  set y := (ratFuncPowerBasis K).gen
  rcases hy : t.1 y with _ | w
  · exfalso
    have hy0 : y ≠ 0 := ne_zero_of_infty t hy
    have hu := v_inv_infty t hy
    set N := (generatorMinpoly K).natDegree
    have key : (0 : K) = ∑ i ∈ Finset.range (N + 1), algebraMap (RatFunc ℂ) K ((generatorMinpoly K).coeff i) * y⁻¹ ^ (N - i) := by
      have e0 := aeval_generatorMinpoly K
      rw [aeval_eq_sum_range] at e0
      have : (0 : K) = (∑ i ∈ Finset.range (N + 1), (generatorMinpoly K).coeff i • y ^ i) * y⁻¹ ^ N := by rw [e0, zero_mul]
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [Algebra.smul_def, mul_assoc, pow_sub₀ _ (inv_ne_zero hy0) hi']
      simp only [inv_pow, inv_inv]; ring
    have hv := v_sum t (Finset.range (N + 1)) _ (fun i => evAt c ⟨(generatorMinpoly K).coeff i, h i⟩ * (0 : ℂ) ^ (N - i))
      (fun i _ => v_mul t (v_rat t hz ⟨_, h i⟩) (v_pow t hu (N - i)))
    rw [← key, v_zero, Finset.sum_eq_single N (fun i hi hne => by
        rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne)),
          mul_zero]) (by simp)] at hv
    have h1 : (⟨(generatorMinpoly K).coeff N, h N⟩ : locAt c) = 1 := Subtype.ext (generatorMinpoly_monic K)
    rw [h1, map_one, Nat.sub_self, pow_zero, mul_one] at hv
    exact zero_ne_one (OnePoint.coe_injective hv)
  · refine ⟨w, rfl, ?_⟩
    have := v_aeval t hz y hy (generatorMinpoly K) h
    rw [aeval_generatorMinpoly, v_zero, evalAtRegular_eq_eval_mapAt h] at this
    exact (OnePoint.coe_injective this).symm

end pl
end SpecializedMinpoly
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace AlgebraicFunctionAnalysis

def SimpleRootAnalytic : Prop := ∀ (G : Polynomial (Polynomial ℂ)) (c₀ w₀ : ℂ), (G.eval (C w₀)).eval c₀ = 0 →
  ((derivative G).eval (C w₀)).eval c₀ ≠ 0 →
  ∃ U ∈ 𝓝 c₀, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ U ∧ ψ c₀ = w₀ ∧ ∀ c ∈ U, (G.eval (C (ψ c))).eval c = 0

def StMeroBound : Prop := ∀ (g : ℂ → ℂ) (r : ℂ) (h : ℕ) (M : ℝ), (∀ᶠ c in 𝓝[≠] r, DifferentiableAt ℂ g c) →
  (∀ᶠ c in 𝓝[≠] r, ‖g c‖ ≤ M * ‖c - r‖⁻¹ ^ h) → MeromorphicAt g r

def StRatGrowth : Prop := ∀ (g : ℂ → ℂ) (B : Finset ℂ) (k : ℕ) (M ρ : ℝ), (∀ c ∉ B, DifferentiableAt ℂ g c) →
  (∀ c ∈ B, MeromorphicAt g c) → (∀ c, ρ ≤ ‖c‖ → ‖g c‖ ≤ M * ‖c‖ ^ k) →
  ∃ (q : RatFunc ℂ) (B' : Finset ℂ), ∀ c ∉ B', g c = RatFunc.eval (RingHom.id ℂ) c q

def StCharEval : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (c : ℂ) (M : Matrix n n (RatFunc ℂ))
  (hM : ∀ i j, M i j ∈ RationalLocalFactorization.locAt c) (W : Matrix n n ℂ) (d : n → ℂ), IsUnit W.det →
  W * Matrix.of (fun i j => RationalLocalFactorization.evAt c ⟨M i j, hM i j⟩) = Matrix.diagonal d * W →
  (∀ k, ∃ h : M.charpoly.coeff k ∈ RationalLocalFactorization.locAt c, RationalLocalFactorization.evAt c ⟨_, h⟩ = (∏ i, (X - C (d i))).coeff k) ∧
  ∃ h : M.trace ∈ RationalLocalFactorization.locAt c, RationalLocalFactorization.evAt c ⟨_, h⟩ = ∑ i, d i

def StFibreCard : Prop := ∀ (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [Algebra ℂ K]
  [IsScalarTower ℂ (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] (c : ℂ) (s : Finset (Pl K)),
  (∀ t ∈ s, t.z = (c : OnePoint ℂ)) → s.card ≤ Module.finrank (RatFunc ℂ) K

end AlgebraicFunctionAnalysis
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace TwoVariablePolynomial

def twoVar (G : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ) : ℂ := (G.eval (C p.2)).eval p.1

theorem twoVar_eq_map (G : Polynomial (Polynomial ℂ)) (c w : ℂ) :
    (G.eval (C w)).eval c = (G.map (evalRingHom c)).eval w := by
  change evalRingHom c (eval₂ (RingHom.id _) (C w) G) = _
  rw [hom_eval₂, eval_map]
  simp

theorem twoVar_eq_sum (G : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ) :
    twoVar G p = ∑ i ∈ Finset.range (G.natDegree + 1), (G.coeff i).eval p.1 * p.2 ^ i := by
  rw [twoVar, twoVar_eq_map, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
  simp

theorem twoVar_contDiff (G : Polynomial (Polynomial ℂ)) : ContDiff ℂ 1 (twoVar G) := by
  have h : twoVar G = fun p : ℂ × ℂ =>
      ∑ i ∈ Finset.range (G.natDegree + 1), (G.coeff i).eval p.1 * p.2 ^ i :=
    funext (twoVar_eq_sum G)
  rw [h]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_snd.pow i)
  have h1 : ContDiff ℂ 1 (fun x : ℂ => (G.coeff i).eval x) := by
    simpa [coe_aeval_eq_eval] using (G.coeff i).contDiff_aeval (𝕜 := ℂ) 1
  exact h1.comp contDiff_fst

theorem twoVar_slope (G : Polynomial (Polynomial ℂ)) (c₀ w₀ : ℂ) :
    fderiv ℂ (twoVar G) (c₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ =
      (((derivative G).eval (C w₀)).eval c₀) • ContinuousLinearMap.id ℂ ℂ := by
  have hF : HasFDerivAt (twoVar G) (fderiv ℂ (twoVar G) (c₀, w₀)) (c₀, w₀) :=
    ((twoVar_contDiff G).differentiable (by norm_num) _).hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => ((c₀, w) : ℂ × ℂ)) (ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
    hasFDerivAt_prodMk_right c₀ w₀
  have h1 := HasFDerivAt.comp w₀ hF hi
  have h2 : HasDerivAt (fun w : ℂ => twoVar G (c₀, w))
      (((derivative G).eval (C w₀)).eval c₀) w₀ := by
    have h3 := (G.map (evalRingHom c₀)).hasDerivAt w₀
    have e : (fun w : ℂ => twoVar G (c₀, w)) = fun w => (G.map (evalRingHom c₀)).eval w :=
      funext fun w => twoVar_eq_map G c₀ w
    rw [e, twoVar_eq_map, ← derivative_map]
    exact h3
  have h4 := h1.unique h2.hasFDerivAt
  rw [show (fderiv ℂ (twoVar G) (c₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) = _ from h4]
  ext
  simp

theorem stRootAn : AlgebraicFunctionAnalysis.SimpleRootAnalytic := by
  intro G c₀ w₀ h0 h1
  have cd : ContDiffAt ℂ 1 (twoVar G) (c₀, w₀) := (twoVar_contDiff G).contDiffAt
  have pn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have inv : (fderiv ℂ (twoVar G) (c₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [twoVar_slope]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1), ?_⟩
    ext
    simp
  have e1 := cd.eventually_apply_implicitFunction pn inv
  have e2 := (cd.contDiffAt_implicitFunction pn inv).eventually (by simp)
  refine ⟨{c | twoVar G (c, cd.implicitFunction pn inv c) = twoVar G (c₀, w₀) ∧
    ContDiffAt ℂ 1 (cd.implicitFunction pn inv) c}, e1.and e2,
    cd.implicitFunction pn inv, ?_, cd.implicitFunction_apply_self pn inv, ?_⟩
  · intro c hc
    exact (hc.2.differentiableAt (by norm_num)).differentiableWithinAt
  · intro c hc
    have := hc.1
    simpa [twoVar, h0] using this

end TwoVariablePolynomial
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace ClearedDenominatorRoots
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly

section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K]

def minpolyDenomProd : ℂ[X] := ∏ j ∈ Finset.range ((generatorMinpoly K).natDegree + 1), RatFunc.denom ((generatorMinpoly K).coeff j)
def clearG : Polynomial (Polynomial ℂ) := ∑ i ∈ Finset.range ((generatorMinpoly K).natDegree + 1),
  monomial i (RatFunc.num ((generatorMinpoly K).coeff i) *
    ∏ j ∈ (Finset.range ((generatorMinpoly K).natDegree + 1)).erase i, RatFunc.denom ((generatorMinpoly K).coeff j))

variable {K}
lemma evAt_eq {c : ℂ} (q : locAt c) : evAt c q = (RatFunc.num (q : RatFunc ℂ)).eval c / (RatFunc.denom (q : RatFunc ℂ)).eval c := rfl

lemma eval_minpolyDenomProd_ne_zero {c : ℂ} (h : RegAt c (generatorMinpoly K)) : (minpolyDenomProd K).eval c ≠ 0 := by
  rw [minpolyDenomProd, eval_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => h j

lemma clearG_map {c : ℂ} (h : RegAt c (generatorMinpoly K)) :
    (clearG K).map (evalRingHom c) = C ((minpolyDenomProd K).eval c) * mapAt c (generatorMinpoly K) := by
  obtain ⟨P', hP⟩ := regAt_iff.1 h
  ext n
  rw [coeff_map, coeff_C_mul, ← hP, mapAt_eq, coeff_map, clearG, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hc : (P'.coeff n : RatFunc ℂ) = (generatorMinpoly K).coeff n := by rw [← hP, coeff_map]; rfl
  split_ifs with hn
  · rw [coe_evalRingHom, evAt_eq, hc, eval_mul, eval_prod, minpolyDenomProd, eval_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hn)]
    have h0 : (RatFunc.denom ((generatorMinpoly K).coeff n)).eval c ≠ 0 := h n
    field_simp
  · have : (generatorMinpoly K).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : P'.coeff n = 0 := Subtype.ext (by rw [hc, this]; rfl)
    rw [h2]; simp

lemma root_fun {c₀ w₀ : ℂ} (h : GoodAt K c₀) (hw : (mapAt c₀ (generatorMinpoly K)).eval w₀ = 0) :
    ∃ U ∈ 𝓝 c₀, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ U ∧ ψ c₀ = w₀ ∧
      ∀ c ∈ U, RegAt c (generatorMinpoly K) → (mapAt c (generatorMinpoly K)).eval (ψ c) = 0 := by
  have e0 := clearG_map h.1
  obtain ⟨U, hU, ψ, hd, h0, hr⟩ := TwoVariablePolynomial.stRootAn (clearG K) c₀ w₀
    (by rw [TwoVariablePolynomial.twoVar_eq_map, e0, eval_mul, hw, mul_zero])
    (by rw [TwoVariablePolynomial.twoVar_eq_map, ← Polynomial.derivative_map, e0, derivative_mul, derivative_C, zero_mul, zero_add,
          eval_mul, eval_C]
        exact mul_ne_zero (eval_minpolyDenomProd_ne_zero h.1) (deriv_ne (good_sep h) hw))
  refine ⟨U, hU, ψ, hd, h0, fun c hc hreg => ?_⟩
  have := hr c hc
  rw [TwoVariablePolynomial.twoVar_eq_map, clearG_map hreg, eval_mul, eval_C] at this
  exact (mul_eq_zero.1 this).resolve_left (eval_minpolyDenomProd_ne_zero hreg)

variable (K)
lemma evalAtRegular_congr (F G : (RatFunc ℂ)[X]) (h : aeval (ratFuncPowerBasis K).gen F = aeval (ratFuncPowerBasis K).gen G) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ c ∉ S, RegAt c F ∧ ∀ w, (mapAt c (generatorMinpoly K)).eval w = 0 → evalAtRegular c w F = evalAtRegular c w G := by
  obtain ⟨Q, hQ⟩ : generatorMinpoly K ∣ F - G := minpoly.dvd _ _ (by rw [map_sub, h, sub_self])
  refine ⟨{c | ¬ RegAt c G} ∪ {c | ¬ RegAt c (generatorMinpoly K)} ∪ {c | ¬ RegAt c Q},
    ((bad_set_finite G).union (bad_set_finite _)).union (bad_set_finite Q), fun c hc => ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  obtain ⟨⟨hG, hP⟩, hQr⟩ := hc
  have hF : F = G + generatorMinpoly K * Q := by rw [← hQ]; ring
  have m := evalAtRegular_mul (w := 0) hP hQr
  refine ⟨hF ▸ (evalAtRegular_add (w := 0) hG m.1).1, fun w hw => ?_⟩
  rw [hF, (evalAtRegular_add hG (evalAtRegular_mul (w := w) hP hQr).1).2, (evalAtRegular_mul hP hQr).2, evalAtRegular_eq_eval_mapAt hP, hw, zero_mul, add_zero]

end ff
end ClearedDenominatorRoots
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace MeromorphicValue

open scoped Classical in
def puncturedLimitValue (f : ℂ → ℂ) (c : ℂ) : OnePoint ℂ :=
  if h : ∃ x, Tendsto f (𝓝[≠] c) (𝓝 x) then ((Classical.choose h : ℂ) : OnePoint ℂ) else OnePoint.infty

def MeromorphicValueSpec : Prop :=
  (∀ (f : ℂ → ℂ) (c x : ℂ), Tendsto f (𝓝[≠] c) (𝓝 x) → puncturedLimitValue f c = x) ∧
  (∀ (f : ℂ → ℂ) (c x : ℂ), puncturedLimitValue f c = x → Tendsto f (𝓝[≠] c) (𝓝 x)) ∧
  (∀ (f g : ℂ → ℂ) (c : ℂ), f =ᶠ[𝓝[≠] c] g → puncturedLimitValue f c = puncturedLimitValue g c) ∧
  (∀ (f g : ℂ → ℂ) (c : ℂ), MeromorphicAt f c → (∀ᶠ z in 𝓝[≠] c, f z * g z = 1) → puncturedLimitValue g c = sphereInv (puncturedLimitValue f c)) ∧
  (∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → MeromorphicOn f U → ContinuousOn (fun c => puncturedLimitValue f c) U)

def RatFuncMeromorphic : Prop :=
  (∀ (q : RatFunc ℂ) (c : ℂ), MeromorphicAt (fun z => RatFunc.eval (RingHom.id ℂ) z q) c) ∧
  (∀ (q : RatFunc ℂ) (c : ℂ), q ∈ RationalLocalFactorization.locAt c → AnalyticAt ℂ (fun z => RatFunc.eval (RingHom.id ℂ) z q) c)

end MeromorphicValue
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace PuncturedLimitValue₂
open MeromorphicValue

lemma limitValue_eq_of_tendsto {f : ℂ → ℂ} {c x : ℂ} (h : Tendsto f (𝓝[≠] c) (𝓝 x)) : puncturedLimitValue f c = x := by
  have hx : ∃ x, Tendsto f (𝓝[≠] c) (𝓝 x) := ⟨x, h⟩
  unfold puncturedLimitValue
  rw [dif_pos hx, tendsto_nhds_unique (Classical.choose_spec hx) h]

lemma meromorphicValue_of_not_tendsto {f : ℂ → ℂ} {c : ℂ} (h : ¬ ∃ x, Tendsto f (𝓝[≠] c) (𝓝 x)) :
    puncturedLimitValue f c = OnePoint.infty := by
  unfold puncturedLimitValue; rw [dif_neg h]

lemma tendsto_of_meromorphicValue_eq {f : ℂ → ℂ} {c x : ℂ} (h : puncturedLimitValue f c = x) : Tendsto f (𝓝[≠] c) (𝓝 x) := by
  by_cases hx : ∃ y, Tendsto f (𝓝[≠] c) (𝓝 y)
  · obtain ⟨y, hy⟩ := hx
    rw [limitValue_eq_of_tendsto hy] at h
    rwa [← OnePoint.coe_injective h]
  · rw [meromorphicValue_of_not_tendsto hx] at h; exact absurd h.symm (OnePoint.coe_ne_infty x)

lemma meromorphicValue_congr {f g : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[𝓝[≠] c] g) : puncturedLimitValue f c = puncturedLimitValue g c := by
  by_cases hx : ∃ y, Tendsto f (𝓝[≠] c) (𝓝 y)
  · obtain ⟨y, hy⟩ := hx
    rw [limitValue_eq_of_tendsto hy, limitValue_eq_of_tendsto (hy.congr' h)]
  · have hg : ¬ ∃ y, Tendsto g (𝓝[≠] c) (𝓝 y) :=
      fun ⟨y, hy⟩ => hx ⟨y, hy.congr' h.symm⟩
    rw [meromorphicValue_of_not_tendsto hx, meromorphicValue_of_not_tendsto hg]

lemma meromorphicValue_of_tendsto_cobounded {f : ℂ → ℂ} {c : ℂ} (h : Tendsto f (𝓝[≠] c) (Bornology.cobounded ℂ)) :
    puncturedLimitValue f c = OnePoint.infty :=
  meromorphicValue_of_not_tendsto fun ⟨_, hx⟩ => not_tendsto_atTop_of_tendsto_nhds hx.norm
    (tendsto_norm_atTop_iff_cobounded.2 h)

lemma limit_cases {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) :
    (∃ x, Tendsto f (𝓝[≠] c) (𝓝 x)) ∨ Tendsto f (𝓝[≠] c) (Bornology.cobounded ℂ) := by
  rcases lt_or_ge (meromorphicOrderAt f c) 0 with ho | ho
  · exact Or.inr (tendsto_cobounded_of_meromorphicOrderAt_neg ho)
  · exact Or.inl (tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho)

lemma meromorphicValue_of_mul_eq_one {f g : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c)
    (h : ∀ᶠ z in 𝓝[≠] c, f z * g z = 1) : puncturedLimitValue g c = sphereInv (puncturedLimitValue f c) := by
  have hg : g =ᶠ[𝓝[≠] c] fun z => (f z)⁻¹ := by
    filter_upwards [h] with z hz using eq_inv_of_mul_eq_one_right hz
  rcases limit_cases hf with ⟨x, hx⟩ | hc
  · rw [limitValue_eq_of_tendsto hx]
    by_cases h0 : x = 0
    · subst h0
      have hne : Tendsto f (𝓝[≠] c) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hx, ?_⟩
        filter_upwards [h] with z hz
        exact left_ne_zero_of_mul_eq_one hz
      have hi : Tendsto g (𝓝[≠] c) (Bornology.cobounded ℂ) :=
        (tendsto_inv₀_nhdsNE_zero.comp hne).congr' hg.symm
      rw [meromorphicValue_of_tendsto_cobounded hi, RationalPlaceValues.sphereInv_zero_eq_infty]
    · rw [RationalPlaceValues.sphereInv_coe_eq_inv h0]
      exact limitValue_eq_of_tendsto ((hx.inv₀ h0).congr' hg.symm)
  · have hi : Tendsto g (𝓝[≠] c) (𝓝 0) := (tendsto_inv₀_cobounded.comp hc).congr' hg.symm
    rw [meromorphicValue_of_tendsto_cobounded hc, RationalPlaceValues.sphereInv_infty_eq_zero]
    exact limitValue_eq_of_tendsto hi

lemma meromorphicValue_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : puncturedLimitValue f z = f z :=
  limitValue_eq_of_tendsto (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

lemma tendsto_coe_cobounded {α : Type*} {l : Filter α} {f : α → ℂ}
    (h : Tendsto f l (Bornology.cobounded ℂ)) :
    Tendsto (fun a => (f a : OnePoint ℂ)) l (𝓝 OnePoint.infty) := by
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h
  exact OnePoint.tendsto_coe_infty.comp h

lemma continuousAt_meromorphicValue {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) :
    ContinuousAt (fun z => puncturedLimitValue f z) c := by
  rw [continuousAt_iff_punctured_nhds]
  have he : (fun z => (f z : OnePoint ℂ)) =ᶠ[𝓝[≠] c] fun z => puncturedLimitValue f z := by
    filter_upwards [hf.eventually_analyticAt] with z hz using (meromorphicValue_of_analyticAt hz).symm
  refine Tendsto.congr' he ?_
  rcases limit_cases hf with ⟨x, hx⟩ | hc
  · rw [limitValue_eq_of_tendsto hx]
    exact (OnePoint.continuous_coe.tendsto x).comp hx
  · rw [meromorphicValue_of_tendsto_cobounded hc]
    exact tendsto_coe_cobounded hc

theorem stMval : MeromorphicValueSpec :=
  ⟨fun _ _ _ h => limitValue_eq_of_tendsto h, fun _ _ _ h => tendsto_of_meromorphicValue_eq h, fun _ _ _ h => meromorphicValue_congr h,
    fun _ _ _ hf h => meromorphicValue_of_mul_eq_one hf h,
    fun _ _ _ hf c hc => (continuousAt_meromorphicValue (hf c hc)).continuousWithinAt⟩

end PuncturedLimitValue₂
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RationalFunctionAnalytic

lemma polynomial_eval_analyticAt (p : Polynomial ℂ) (c : ℂ) : AnalyticAt ℂ (fun z => p.eval z) c :=
  (p.differentiable (𝕜 := ℂ)).analyticAt c

lemma evalEq (q : RatFunc ℂ) :
    (fun z => RatFunc.eval (RingHom.id ℂ) z q) = fun z => q.num.eval z / q.denom.eval z := by
  funext z
  simp only [RatFunc.eval, Polynomial.eval₂_id]

theorem stRatAn : MeromorphicValue.RatFuncMeromorphic := by
  refine ⟨fun q c => ?_, fun q c hq => ?_⟩
  · rw [evalEq]
    exact (polynomial_eval_analyticAt _ c).meromorphicAt.div (polynomial_eval_analyticAt _ c).meromorphicAt
  · rw [evalEq]
    exact (polynomial_eval_analyticAt _ c).div (polynomial_eval_analyticAt _ c) (RationalLocalFactorization.mem_locAt.1 hq)

end RationalFunctionAnalytic
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace SheetFunctionAlgebra
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly ClearedDenominatorRoots MeromorphicValue

lemma eventually_nhdsNE_notMem_finite {S : Set ℂ} (hS : S.Finite) (c : ℂ) : ∀ᶠ z in 𝓝[≠] c, z ∉ S := by
  have h1 : (S \ {c})ᶜ ∈ 𝓝 c := (hS.sdiff).isClosed.compl_mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z hz hz'
  intro hzS; exact hz ⟨hzS, hz'⟩

lemma evalAtRegular_C {c w : ℂ} {q : RatFunc ℂ} (hq : q ∈ locAt c) : evalAtRegular c w (C q) = evAt c ⟨q, hq⟩ := by
  have h := evalAtRegular_map (c := c) (w := w) (C (⟨q, hq⟩ : locAt c)); rw [Polynomial.map_C, eval₂_C] at h; exact h
lemma evalAtRegular_X {c w : ℂ} : evalAtRegular c w X = w := by
  have := evalAtRegular_map (c := c) (w := w) X; rw [Polynomial.map_X] at this; rw [this, eval₂_X]

section ff
variable (K : Type) [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K]

structure Sheet (U : Set ℂ) where
  ψ : ℂ → ℂ
  isOpen : IsOpen U
  diff : DifferentiableOn ℂ ψ U
  root : ∀ c ∈ U, RegAt c (generatorMinpoly K) → (mapAt c (generatorMinpoly K)).eval (ψ c) = 0

variable {K}
def sheetFunction (ψ : ℂ → ℂ) (a : K) : ℂ → ℂ := fun c =>
  ∑ i ∈ Finset.range (ratFuncPowerBasis K).dim, RatFunc.eval (RingHom.id ℂ) c ((coordP K a).coeff i) * ψ c ^ i

lemma dim_pos : 0 < (ratFuncPowerBasis K).dim := by rw [dim_eq]; exact Module.finrank_pos

lemma sheetFun_eq_eval_of_regAt (ψ : ℂ → ℂ) (a : K) {c : ℂ} (h : RegAt c (coordP K a)) :
    sheetFunction ψ a c = evalAtRegular c (ψ c) (coordP K a) := by
  rw [evalAtRegular_eq_eval_mapAt h]
  have hd : (mapAt c (coordP K a)).natDegree < (ratFuncPowerBasis K).dim := by
    have h1 : (mapAt c (coordP K a)).natDegree ≤ (ratFuncPowerBasis K).dim - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
      obtain ⟨F', hF⟩ := regAt_iff.1 h
      have hc : (F'.map (locAt c).subtype).coeff n = 0 := by rw [hF, coordP_coeff, dif_neg (by omega)]
      rw [coeff_map] at hc
      have h0 : F'.coeff n = 0 := Subtype.ext hc
      rw [← hF, mapAt_eq, coeff_map, h0, map_zero]
    have := dim_pos (K := K); omega
  rw [eval_eq_sum_range' hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨F', hF⟩ := regAt_iff.1 h
  rw [← hF, mapAt_eq, coeff_map, coeff_map]
  rfl


lemma meromorphicAt_sheetFun {U : Set ℂ} (S : Sheet K U) (a : K) {c : ℂ} (hc : c ∈ U) : MeromorphicAt (sheetFunction S.ψ a) c := by
  have hψ : AnalyticAt ℂ S.ψ c := S.diff.analyticAt (S.isOpen.mem_nhds hc)
  exact MeromorphicAt.fun_sum fun i _ => (RationalFunctionAnalytic.stRatAn.1 _ c).mul (hψ.meromorphicAt.pow i)

lemma analyticAt_sheetFun {U : Set ℂ} (S : Sheet K U) (a : K) {c : ℂ} (hc : c ∈ U) (h : RegAt c (coordP K a)) :
    AnalyticAt ℂ (sheetFunction S.ψ a) c := by
  have hψ : AnalyticAt ℂ S.ψ c := S.diff.analyticAt (S.isOpen.mem_nhds hc)
  exact Finset.analyticAt_fun_sum _ fun i _ => (RationalFunctionAnalytic.stRatAn.2 _ c (h i)).mul (hψ.pow i)

lemma eventually_sheetFun_eq_eval {U : Set ℂ} (S : Sheet K U) (a : K) (F : (RatFunc ℂ)[X]) (hF : aeval (ratFuncPowerBasis K).gen F = a) {c : ℂ} (hc : c ∈ U) :
    ∀ᶠ z in 𝓝[≠] c, sheetFunction S.ψ a z = evalAtRegular z (S.ψ z) F := by
  obtain ⟨T, hT, hT'⟩ := evalAtRegular_congr K (coordP K a) F (by rw [aeval_coordP, hF])
  filter_upwards [eventually_nhdsNE_notMem_finite hT c, eventually_nhdsNE_notMem_finite (bad_set_finite (generatorMinpoly K)) c,
    mem_nhdsWithin_of_mem_nhds (S.isOpen.mem_nhds hc)] with z h1 h2 h3
  have h2' : RegAt z (generatorMinpoly K) := by simpa using h2
  rw [sheetFun_eq_eval_of_regAt _ _ (hT' z h1).1]; exact (hT' z h1).2 _ (S.root z h3 h2')

lemma eventually_sheetFun_algebraMap {U : Set ℂ} (S : Sheet K U) (q : RatFunc ℂ) {c : ℂ} (hc : c ∈ U) :
    ∀ᶠ z in 𝓝[≠] c, sheetFunction S.ψ (algebraMap (RatFunc ℂ) K q) z = RatFunc.eval (RingHom.id ℂ) z q := by
  filter_upwards [eventually_sheetFun_eq_eval S _ (C q) (aeval_C _ _) hc, eventually_nhdsNE_notMem_finite (bad_finite q) c] with z h1 h2
  rw [h1, evalAtRegular_C (by simpa using h2)]; rfl

lemma eventually_sheetFun_gen {U : Set ℂ} (S : Sheet K U) {c : ℂ} (hc : c ∈ U) : ∀ᶠ z in 𝓝[≠] c, sheetFunction S.ψ (ratFuncPowerBasis K).gen z = S.ψ z := by
  filter_upwards [eventually_sheetFun_eq_eval S _ X (aeval_X _) hc] with z h1
  rw [h1, evalAtRegular_X]

lemma eventually_sheetFun_add {U : Set ℂ} (S : Sheet K U) (a b : K) {c : ℂ} (hc : c ∈ U) :
    ∀ᶠ z in 𝓝[≠] c, sheetFunction S.ψ (a + b) z = sheetFunction S.ψ a z + sheetFunction S.ψ b z := by
  filter_upwards [eventually_sheetFun_eq_eval S _ (coordP K a + coordP K b) (by rw [map_add, aeval_coordP, aeval_coordP]) hc,
    eventually_nhdsNE_notMem_finite (bad_set_finite (coordP K a)) c, eventually_nhdsNE_notMem_finite (bad_set_finite (coordP K b)) c] with z h1 h2 h3
  have ha : RegAt z (coordP K a) := by simpa using h2
  have hb : RegAt z (coordP K b) := by simpa using h3
  rw [h1, (evalAtRegular_add ha hb).2, sheetFun_eq_eval_of_regAt _ _ ha, sheetFun_eq_eval_of_regAt _ _ hb]

lemma eventually_sheetFun_mul {U : Set ℂ} (S : Sheet K U) (a b : K) {c : ℂ} (hc : c ∈ U) :
    ∀ᶠ z in 𝓝[≠] c, sheetFunction S.ψ (a * b) z = sheetFunction S.ψ a z * sheetFunction S.ψ b z := by
  filter_upwards [eventually_sheetFun_eq_eval S _ (coordP K a * coordP K b) (by rw [map_mul, aeval_coordP, aeval_coordP]) hc,
    eventually_nhdsNE_notMem_finite (bad_set_finite (coordP K a)) c, eventually_nhdsNE_notMem_finite (bad_set_finite (coordP K b)) c] with z h1 h2 h3
  have ha : RegAt z (coordP K a) := by simpa using h2
  have hb : RegAt z (coordP K b) := by simpa using h3
  rw [h1, (evalAtRegular_mul ha hb).2, sheetFun_eq_eval_of_regAt _ _ ha, sheetFun_eq_eval_of_regAt _ _ hb]

end ff
end SheetFunctionAlgebra
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace SheetPlaceContinuity
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly ClearedDenominatorRoots SheetFunctionAlgebra MeromorphicValue

section ff
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] [Algebra ℂ K]
  [IsScalarTower ℂ (RatFunc ℂ) K]

lemma mv_eq {f : ℂ → ℂ} {c x : ℂ} (h : Tendsto f (𝓝[≠] c) (𝓝 x)) : puncturedLimitValue f c = x := PuncturedLimitValue₂.stMval.1 f c x h
lemma mv_tendsto {f : ℂ → ℂ} {c x : ℂ} (h : puncturedLimitValue f c = x) : Tendsto f (𝓝[≠] c) (𝓝 x) := PuncturedLimitValue₂.stMval.2.1 f c x h

lemma isPlace_meromorphicValue_sheetFun {U : Set ℂ} (S : Sheet K U) {c : ℂ} (hc : c ∈ U) : IsPlace₂ K (fun a => puncturedLimitValue (sheetFunction S.ψ a) c) where
  alg x := by
    have e : algebraMap ℂ K x = algebraMap (RatFunc ℂ) K (RatFunc.C x) := by
      rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rw [e]; apply mv_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sheetFun_algebraMap S (RatFunc.C x) hc] with z hz; rw [hz, RatFunc.eval_C]; rfl
  add a b x y ha hb := mv_eq (((mv_tendsto ha).add (mv_tendsto hb)).congr' ((eventually_sheetFun_add S a b hc).mono fun z hz => hz.symm))
  mul a b x y ha hb := mv_eq (((mv_tendsto ha).mul (mv_tendsto hb)).congr' ((eventually_sheetFun_mul S a b hc).mono fun z hz => hz.symm))
  inv a ha := by
    apply PuncturedLimitValue₂.stMval.2.2.2.1 _ _ c (meromorphicAt_sheetFun S a hc)
    filter_upwards [eventually_sheetFun_mul S a a⁻¹ hc, eventually_sheetFun_algebraMap S 1 hc] with z h1 h2
    rw [← h1, mul_inv_cancel₀ ha, ← map_one (algebraMap (RatFunc ℂ) K), h2, RatFunc.eval_one]

def sheetPlace {U : Set ℂ} (S : Sheet K U) (c : U) : Pl K := ⟨fun a => puncturedLimitValue (sheetFunction S.ψ a) c, isPlace_meromorphicValue_sheetFun S c.2⟩

lemma sheet_z {U : Set ℂ} (S : Sheet K U) (c : U) : (sheetPlace S c).z = ((c : ℂ) : OnePoint ℂ) := by
  show puncturedLimitValue (sheetFunction S.ψ (algebraMap (RatFunc ℂ) K RatFunc.X)) c = _
  apply mv_eq
  refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
  filter_upwards [eventually_sheetFun_algebraMap S RatFunc.X c.2] with z hz; rw [hz, RatFunc.eval_X]; rfl

lemma sheet_gen {U : Set ℂ} (S : Sheet K U) (c : U) : (sheetPlace S c).1 (ratFuncPowerBasis K).gen = ((S.ψ c : ℂ) : OnePoint ℂ) := by
  show puncturedLimitValue (sheetFunction S.ψ (ratFuncPowerBasis K).gen) c = _
  apply mv_eq
  have hψ : ContinuousAt S.ψ c := (S.diff.differentiableAt (S.isOpen.mem_nhds c.2)).continuousAt
  exact (tendsto_nhdsWithin_of_tendsto_nhds hψ.tendsto).congr' (EventuallyEq.symm (eventually_sheetFun_gen S c.2))

lemma sheet_cont {U : Set ℂ} (S : Sheet K U) : Continuous (sheetPlace S) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  exact (PuncturedLimitValue₂.stMval.2.2.2.2 _ _ S.isOpen (fun z hz => meromorphicAt_sheetFun S a hz)).comp_continuous continuous_subtype_val
    (fun x => x.2)

lemma sheet_val {U : Set ℂ} (S : Sheet K U) (c : U) (a : K) (h : RegAt c (coordP K a)) :
    (sheetPlace S c).1 a = ((sheetFunction S.ψ a c : ℂ) : OnePoint ℂ) := by
  have h1 := v_aeval (sheetPlace S c) (sheet_z S c) (ratFuncPowerBasis K).gen (sheet_gen S c) (coordP K a) h
  rw [aeval_coordP] at h1; rw [h1, sheetFun_eq_eval_of_regAt _ _ h]

end ff
end SheetPlaceContinuity
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial
namespace UniformisedCohomology
namespace PlaceFibreCardinality
open RationalLocalFactorization RationalPlaceValues

section places
variable {K : Type} [Field K] [Algebra ℂ K]

def shiftInv (l : ℂ) (v : OnePoint ℂ) : ℂ := v.elim 0 fun x => (x - l)⁻¹

lemma sphere_cases (v : OnePoint ℂ) : v = OnePoint.infty ∨ ∃ x : ℂ, v = x := by
  rcases v with _ | x
  · exact Or.inl rfl
  · exact Or.inr ⟨x, rfl⟩

lemma shiftInv_infty (l : ℂ) : shiftInv l OnePoint.infty = 0 := rfl
lemma shiftInv_coe (l x : ℂ) : shiftInv l (x : OnePoint ℂ) = (x - l)⁻¹ := rfl

lemma shiftInv_ne {l : ℂ} {v w : OnePoint ℂ} (hv : v.elim 0 id ≠ l) (hw : w.elim 0 id ≠ l)
    (h : v ≠ w) : shiftInv l v ≠ shiftInv l w := by
  rcases sphere_cases v with rfl | ⟨x, rfl⟩ <;> rcases sphere_cases w with rfl | ⟨y, rfl⟩
  · exact absurd rfl h
  · have hy : y ≠ l := hw
    rw [shiftInv_infty, shiftInv_coe]
    exact (inv_ne_zero (sub_ne_zero.2 hy)).symm
  · have hx : x ≠ l := hv
    rw [shiftInv_infty, shiftInv_coe]
    exact inv_ne_zero (sub_ne_zero.2 hx)
  · rw [shiftInv_coe, shiftInv_coe]
    intro e
    exact h (congrArg _ (sub_left_injective (inv_injective e)))

lemma value_inv_shift (r : Pl K) {b : K} {l : ℂ} (hl : r.cv b ≠ l) :
    r.1 (b - algebraMap ℂ K l)⁻¹ = ((shiftInv l (r.1 b) : ℂ) : OnePoint ℂ) := by
  rcases sphere_cases (r.1 b) with h | ⟨x, h⟩
  · have h1 : r.1 (b + -algebraMap ℂ K l) = OnePoint.infty := v_add_infty r h (v_neg r (v_alg r l))
    rw [← sub_eq_add_neg] at h1
    rw [v_inv_infty r h1, h, shiftInv_infty]
  · have hx : x ≠ l := by
      intro e; apply hl; show (r.1 b).elim 0 id = l; rw [h]; exact e
    rw [v_inv r (v_sub r h (v_alg r l)) (sub_ne_zero.2 hx), h, shiftInv_coe]

lemma exists_sep (s : Finset (Pl K)) {t t' : Pl K} (ht : t ∈ s) (ht' : t' ∈ s) (hne : t ≠ t') :
    ∃ u : K, t.1 u = ((1 : ℂ) : OnePoint ℂ) ∧ t'.1 u = ((0 : ℂ) : OnePoint ℂ) ∧
      ∀ r ∈ s, ∃ x : ℂ, r.1 u = x := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, t.1 b ≠ t'.1 b := by
    by_contra h
    push Not at h
    exact hne (Subtype.ext (funext h))
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (s.image fun r : Pl K => r.cv b)
  have hl' : ∀ r ∈ s, r.cv b ≠ l := fun r hr h => hl (h ▸ Finset.mem_image_of_mem _ hr)
  have hpq := sub_ne_zero.2 (shiftInv_ne (hl' t ht) (hl' t' ht') hb)
  set p := shiftInv l (t.1 b)
  set q := shiftInv l (t'.1 b)
  have hu : ∀ r ∈ s, r.1 (((b - algebraMap ℂ K l)⁻¹ - algebraMap ℂ K q) * algebraMap ℂ K (p - q)⁻¹) =
      (((shiftInv l (r.1 b) - q) * (p - q)⁻¹ : ℂ) : OnePoint ℂ) := fun r hr =>
    v_mul r (v_sub r (value_inv_shift r (hl' r hr)) (v_alg r q)) (v_alg r _)
  refine ⟨_, ?_, ?_, fun r hr => ⟨_, hu r hr⟩⟩
  · rw [hu t ht]; exact congrArg _ (mul_inv_cancel₀ hpq)
  · rw [hu t' ht']; show (((q - q) * (p - q)⁻¹ : ℂ) : OnePoint ℂ) = _; simp

open Classical in
lemma exists_dual (s : Finset (Pl K)) {t : Pl K} (ht : t ∈ s) :
    ∃ e : K, ∀ r ∈ s, r.1 e = (((if r = t then 1 else 0) : ℂ) : OnePoint ℂ) := by
  choose! f hf1 hf0 hfin using fun t' (h : t' ∈ s.erase t) =>
    exists_sep s ht (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h).symm
  refine ⟨∏ i ∈ s.erase t, f i, fun r hr => ?_⟩
  by_cases h : r = t
  · subst h
    simpa using v_prod r (s.erase r) f (fun _ => 1) hf1
  · have hr' : r ∈ s.erase t := Finset.mem_erase.2 ⟨h, hr⟩
    choose! w hw using fun i (hi : i ∈ s.erase t) => hfin i hi r hr
    have h0 : w r = 0 := OnePoint.coe_injective ((hw r hr').symm.trans (hf0 r hr'))
    rw [v_prod r (s.erase t) f w hw, Finset.prod_eq_zero hr' h0, if_neg h]

end places

lemma exists_scale (c : ℂ) {ι : Type*} [Fintype ι] (g : ι → RatFunc ℂ) (i0 : ι) (hi0 : g i0 ≠ 0) :
    ∃ (m : RatFunc ℂ) (h : ι → RationalLocalFactorization.locAt c) (j : ι), (∀ i, m * g i = h i) ∧ RationalLocalFactorization.evAt c (h j) ≠ 0 := by
  classical
  choose! n u hu hgu using fun i (h : g i ≠ 0) => RationalLocalFactorization.factor c h
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => g i ≠ 0) n
    ⟨i0, by simp [hi0]⟩
  have hj0 : g j ≠ 0 := (Finset.mem_filter.1 hj).2
  have hX : (RatFunc.X - RatFunc.C c : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (X - C c) := by simp
  have hZ0 : (RatFunc.X - RatFunc.C c : RatFunc ℂ) ≠ 0 := by
    rw [hX]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_sub_C_ne_zero c)
  have hZ : (RatFunc.X - RatFunc.C c : RatFunc ℂ) ∈ RationalLocalFactorization.locAt c := by
    rw [hX]; exact RationalLocalFactorization.poly_mem c _
  let Z : RationalLocalFactorization.locAt c := ⟨_, hZ⟩
  refine ⟨(RatFunc.X - RatFunc.C c) ^ (-n j),
    fun i => if g i = 0 then 0 else Z ^ (n i - n j).toNat * u i, j, fun i => ?_, ?_⟩
  · by_cases hi : g i = 0
    · simp [hi]
    · have hle : n j ≤ n i := hmin i (by simp [hi])
      have hn : (((n i - n j).toNat : ℕ) : ℤ) = n i - n j := Int.toNat_of_nonneg (by omega)
      simp only [if_neg hi]
      conv_lhs => rw [hgu i hi]
      show _ = (RatFunc.X - RatFunc.C c) ^ (n i - n j).toNat * (u i : RatFunc ℂ)
      rw [← zpow_natCast, hn, zpow_sub₀ hZ0, ← mul_assoc, zpow_neg]
      congr 1
      field_simp
  · simp only [if_neg hj0]
    simpa using hu j hj0

theorem stFibreCard : AlgebraicFunctionAnalysis.StFibreCard := by
  intro K _ _ _ _ _ c s hs
  classical
  choose e he using fun t : s => exists_dual s t.2
  have hli : LinearIndependent (RatFunc ℂ) e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i0
    by_contra hi0
    obtain ⟨m, h, j, hmh, hj⟩ := exists_scale c g i0 hi0
    have e0 : ∑ i, algebraMap (RatFunc ℂ) K (h i) * e i = 0 := by
      have := congrArg (fun x => algebraMap (RatFunc ℂ) K m * x) hg
      simp only [mul_zero, Finset.mul_sum, Algebra.smul_def, ← mul_assoc, ← map_mul, hmh] at this
      exact this
    have tj := v_sum j.1 Finset.univ (fun i => algebraMap (RatFunc ℂ) K (h i) * e i)
      (fun i => RationalLocalFactorization.evAt c (h i) * if j.1 = i.1 then 1 else 0)
      (fun i _ => v_mul j.1 (v_rat j.1 (hs _ j.2) (h i)) (he i j.1 j.2))
    rw [e0, v_zero] at tj
    have h0 := OnePoint.coe_injective tj
    simp only [Subtype.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
    exact hj h0.symm
  simpa using hli.fintype_card_le_finrank

end PlaceFibreCardinality
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace SheetExhaustion
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly ClearedDenominatorRoots SheetFunctionAlgebra SheetPlaceContinuity

section ff
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] [Algebra ℂ K]
  [IsScalarTower ℂ (RatFunc ℂ) K]

omit [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K] in
lemma good_nhds {c₀ : ℂ} (h : GoodAt K c₀) : ∀ᶠ c in 𝓝 c₀, GoodAt K c := by
  have := (bad_finite' K).isClosed.compl_mem_nhds (show c₀ ∉ {c | ¬ GoodAt K c} by simpa using h)
  filter_upwards [this] with c hc; simpa using hc

omit [Algebra ℂ K] [IsScalarTower ℂ (RatFunc ℂ) K] in
lemma cover {c₀ : ℂ} (h : GoodAt K c₀) : ∃ V : Set ℂ, IsOpen V ∧ c₀ ∈ V ∧ (∀ c ∈ V, GoodAt K c) ∧
    ∃ S : Fin (ratFuncPowerBasis K).dim → Sheet K V, ∀ c ∈ V, ∀ k l, (S k).ψ c = (S l).ψ c → k = l := by
  set p := mapAt c₀ (generatorMinpoly K)
  have hr := good_roots h
  have hcard : p.roots.toFinset.card = (ratFuncPowerBasis K).dim := by rw [Multiset.toFinset_card_of_nodup hr.1, hr.2]
  set e : Fin (ratFuncPowerBasis K).dim ≃ p.roots.toFinset := (p.roots.toFinset.equivFinOfCardEq hcard).symm
  have hw : ∀ k, p.eval ((e k : ℂ)) = 0 := fun k => by
    have := (e k).2; rw [Multiset.mem_toFinset, mem_roots'] at this; exact this.2
  choose U hU ψ hd h0 hroot using fun k => root_fun h (hw k)
  have hcont : ∀ k, ContinuousAt (ψ k) c₀ := fun k => ((hd k).differentiableAt (hU k)).continuousAt
  have ev : ∀ᶠ c in 𝓝 c₀, (∀ k, c ∈ interior (U k)) ∧ GoodAt K c ∧ ∀ k l, k ≠ l → ψ k c ≠ ψ l c := by
    refine (eventually_all.2 fun k => interior_mem_nhds.2 (hU k)).and ((good_nhds h).and
      (eventually_all.2 fun k => eventually_all.2 fun l => ?_))
    by_cases hkl : k = l
    · exact Eventually.of_forall fun c hne => absurd hkl hne
    · have hne : ψ k c₀ ≠ ψ l c₀ := by
        rw [h0, h0]; intro heq; exact hkl (e.injective (Subtype.ext heq))
      filter_upwards [((hcont k).sub (hcont l)).tendsto.eventually_ne (sub_ne_zero.2 hne)] with c hc _ using sub_ne_zero.1 hc
  obtain ⟨V, hV, hVo, hc0⟩ := eventually_nhds_iff.1 ev
  refine ⟨V, hVo, hc0, fun c hc => (hV c hc).2.1,
    fun k => ⟨ψ k, hVo, (hd k).mono (fun c hc => interior_subset ((hV c hc).1 k)),
      fun c hc hreg => hroot k c (interior_subset ((hV c hc).1 k)) hreg⟩,
    fun c hc k l hkl => by_contra fun hne => (hV c hc).2.2 k l hne hkl⟩

lemma fibre_le (c : ℂ) (s : Finset (Pl K)) (hs : ∀ t ∈ s, t.z = (c : OnePoint ℂ)) : s.card ≤ (ratFuncPowerBasis K).dim := by
  rw [dim_eq]; exact PlaceFibreCardinality.stFibreCard K c s hs

lemma sheets_exhaust {V : Set ℂ} (S : Fin (ratFuncPowerBasis K).dim → Sheet K V)
    (hS : ∀ c ∈ V, ∀ k l, (S k).ψ c = (S l).ψ c → k = l) (c : V) (t : Pl K) (ht : t.z = ((c : ℂ) : OnePoint ℂ)) :
    ∃! k, sheetPlace (S k) c = t := by
  classical
  have inj : Function.Injective fun k => sheetPlace (S k) c := fun k l hkl => by
    have := congrArg (fun t : Pl K => t.1 (ratFuncPowerBasis K).gen) hkl
    simp only [sheet_gen] at this
    exact hS c c.2 k l (OnePoint.coe_injective this)
  refine existsUnique_of_exists_of_unique ?_ fun k l hk hl => inj (hk.trans hl.symm)
  by_contra hne; simp only [not_exists] at hne
  have hnot : t ∉ Finset.univ.image fun k => sheetPlace (S k) c := by simpa using fun k => hne k
  have := fibre_le c (insert t (Finset.univ.image fun k => sheetPlace (S k) c)) (by
    intro s hs; rw [Finset.mem_insert, Finset.mem_image] at hs
    rcases hs with rfl | ⟨k, -, rfl⟩
    · exact ht
    · exact sheet_z _ _)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ inj, Finset.card_univ,
    Fintype.card_fin] at this
  omega

end ff
end SheetExhaustion
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace SheetHolomorphy
open scoped Classical
open RationalLocalFactorization RationalPlaceValues RegularAtMinpoly SpecializedMinpoly ClearedDenominatorRoots SheetFunctionAlgebra SheetPlaceContinuity SheetExhaustion

def extendByConst {X : Type} (U : Set ℂ) (f : U → X) (x₀ : X) : ℂ → X := fun c => if h : c ∈ U then f ⟨c, h⟩ else x₀

lemma extendByConst_apply {X : Type} {U : Set ℂ} (f : U → X) (x₀ : X) {c : ℂ} (h : c ∈ U) : extendByConst U f x₀ c = f ⟨c, h⟩ := by
  simp [extendByConst, h]

lemma continuousAt_extendByConst {X : Type} [TopologicalSpace X] {U : Set ℂ} (hU : IsOpen U) {f : U → X} (hf : Continuous f)
    (x₀ : X) {c : ℂ} (hc : c ∈ U) : ContinuousAt (extendByConst U f x₀) c := by
  have : ContinuousOn (extendByConst U f x₀) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hf using 1; funext x; simp [extendByConst, x.2]
  exact this.continuousAt (hU.mem_nhds hc)

section ff
variable {K : Type} [Field K] [Algebra (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K] [Algebra ℂ K]
  [IsScalarTower ℂ (RatFunc ℂ) K]

lemma complexValue_eq_of_val_eq {t : Pl K} {a : K} {x : ℂ} (h : t.val a = x) : t.cv a = x := by
  simp only [Pl.cv, h]; rfl

def irregularPointSet (a : K) : Set ℂ := {c | ¬ GoodAt K c} ∪ {c | ¬ RegAt c (coordP K a)}
lemma irregularPointSet_finite (a : K) : (irregularPointSet a).Finite := (bad_finite' K).union (bad_set_finite _)

lemma holOn (a : K) : HolOn K (irregularPointSet a)ᶜ (fun t => t.cv a) := by
  haveI : T2Space (Pl K) := inferInstanceAs (T2Space {v : K → OnePoint ℂ // IsPlace₂ K v})
  intro U σ hU hUW hσ hz
  intro c₁ hc₁
  have hgood : GoodAt K c₁ := by have := hUW hc₁; simp only [irregularPointSet, Set.mem_compl_iff, Set.mem_union,
    Set.mem_ofPred_eq, not_or, not_not] at this; exact this.1
  obtain ⟨V, hVo, hc₁V, -, S, hS⟩ := cover hgood
  set x₀ := σ ⟨c₁, hc₁⟩
  obtain ⟨k₁, hk₁, -⟩ := sheets_exhaust S hS ⟨c₁, hc₁V⟩ x₀ (hz _)
  have hne : ∀ l, l ≠ k₁ → extendByConst U σ x₀ c₁ ≠ extendByConst V (sheetPlace (S l)) x₀ c₁ := by
    intro l hl; rw [extendByConst_apply _ _ hc₁, extendByConst_apply _ _ hc₁V]; intro e
    obtain ⟨m, -, hm⟩ := sheets_exhaust S hS ⟨c₁, hc₁V⟩ x₀ (hz _)
    exact hl ((hm l e.symm).trans (hm k₁ hk₁).symm)
  have ev : ∀ᶠ c in 𝓝 c₁, c ∈ U ∧ c ∈ V ∧ ∀ l, l ≠ k₁ → extendByConst U σ x₀ c ≠ extendByConst V (sheetPlace (S l)) x₀ c := by
    have e1 : ∀ᶠ c in 𝓝 c₁, c ∈ U := hU.mem_nhds hc₁
    have e2 : ∀ᶠ c in 𝓝 c₁, c ∈ V := hVo.mem_nhds hc₁V
    refine e1.and (e2.and (eventually_all.2 fun l => ?_))
    by_cases hl : l = k₁
    · exact Eventually.of_forall fun c h => absurd hl h
    · have ht := ((continuousAt_extendByConst hU hσ x₀ hc₁).prodMk_nhds (continuousAt_extendByConst hVo (sheet_cont (S l)) x₀ hc₁V))
      filter_upwards [ht.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hne l hl))] with c hc _
      exact hc
  have ev2 : (fun c => if h : c ∈ U then (σ ⟨c, h⟩).cv a else 0) =ᶠ[𝓝 c₁] sheetFunction (S k₁).ψ a := by
    filter_upwards [ev] with c ⟨hcU, hcV, hl⟩
    rw [dif_pos hcU]
    obtain ⟨m, hm, -⟩ := sheets_exhaust S hS ⟨c, hcV⟩ (σ ⟨c, hcU⟩) (hz _)
    have hmk : m = k₁ := by
      by_contra h; apply hl m h; rw [extendByConst_apply _ _ hcU, extendByConst_apply _ _ hcV, hm]
    have hreg : RegAt c (coordP K a) := by
      have := hUW hcU; simp only [irregularPointSet, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at this
      exact this.2
    rw [← hm, hmk]; exact complexValue_eq_of_val_eq (sheet_val (S k₁) ⟨c, hcV⟩ a hreg)
  have hreg₁ : RegAt c₁ (coordP K a) := by
    have := hUW hc₁; simp only [irregularPointSet, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at this
    exact this.2
  exact ((analyticAt_sheetFun (S k₁) a hc₁V hreg₁).differentiableAt.congr_of_eventuallyEq ev2).differentiableWithinAt

end ff
end SheetHolomorphy
end UniformisedCohomology
end
end
section
noncomputable section
open Polynomial Filter Topology
namespace UniformisedCohomology
namespace MeromorphicGrowthLiouville

theorem stMeroBound : AlgebraicFunctionAnalysis.StMeroBound := by
  intro g r h M hd hb
  refine ⟨h + 1, ?_⟩
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hd] with c hc
    exact ((differentiableAt_id.sub_const r).pow (h + 1)).smul hc
  · rw [continuousAt_iff_punctured_nhds]
    have h0 : (r - r) ^ (h + 1) • g r = 0 := by simp
    rw [h0]
    have hlim : Tendsto (fun c : ℂ => M * ‖c - r‖) (𝓝[≠] r) (𝓝 0) := by
      have hc : Continuous fun c : ℂ => M * ‖c - r‖ := by fun_prop
      have := hc.tendsto r
      simp only [sub_self, norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hb, self_mem_nhdsWithin] with c hc hne
    have hpos : 0 < ‖c - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    calc ‖(c - r) ^ (h + 1) • g c‖ = ‖c - r‖ ^ (h + 1) * ‖g c‖ := by
          rw [norm_smul, norm_pow]
      _ ≤ ‖c - r‖ ^ (h + 1) * (M * ‖c - r‖⁻¹ ^ h) := by gcongr
      _ = M * ‖c - r‖ := by
          rw [inv_pow]
          field_simp
          ring

theorem polyLiouville (N : ℕ) : ∀ (F : ℂ → ℂ) (K ρ : ℝ), Differentiable ℂ F →
    (∀ c, ρ ≤ ‖c‖ → ‖F c‖ ≤ K * ‖c‖ ^ N) → ∃ p : ℂ[X], ∀ c, F c = p.eval c := by
  induction N with
  | zero =>
    intro F K ρ hF hb
    obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    have hbd : Bornology.IsBounded (Set.range F) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max K L, ?_⟩
      rintro _ ⟨c, rfl⟩
      by_cases hc : ρ ≤ ‖c‖
      · exact (by simpa using hb c hc : ‖F c‖ ≤ K).trans (le_max_left _ _)
      · refine (hL c ?_).trans (le_max_right _ _)
        simpa using (not_le.mp hc).le
    obtain ⟨a, ha⟩ := hF.exists_const_forall_eq_of_bounded hbd
    exact ⟨C a, fun c => by simp [ha c]⟩
  | succ N ih =>
    intro F K ρ hF hb
    have hG : Differentiable ℂ (dslope F 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn
    have hmul : ∀ c, c * dslope F 0 c = F c - F 0 := fun c => by
      simpa using sub_smul_dslope F 0 c
    obtain ⟨p, hp⟩ := ih (dslope F 0) (|K| + ‖F 0‖) (max ρ 1) hG (by
      intro c hc
      have h1 : 1 ≤ ‖c‖ := (le_max_right _ _).trans hc
      have hρ : ρ ≤ ‖c‖ := (le_max_left _ _).trans hc
      have hpos : 0 < ‖c‖ := by linarith
      have hpow : 1 ≤ ‖c‖ ^ (N + 1) := one_le_pow₀ h1
      have key : ‖c‖ * ‖dslope F 0 c‖ ≤ ‖c‖ * ((|K| + ‖F 0‖) * ‖c‖ ^ N) := by
        calc ‖c‖ * ‖dslope F 0 c‖ = ‖F c - F 0‖ := by rw [← norm_mul, hmul]
          _ ≤ ‖F c‖ + ‖F 0‖ := norm_sub_le _ _
          _ ≤ K * ‖c‖ ^ (N + 1) + ‖F 0‖ * ‖c‖ ^ (N + 1) := by
              have := hb c hρ
              have h2 : ‖F 0‖ ≤ ‖F 0‖ * ‖c‖ ^ (N + 1) :=
                le_mul_of_one_le_right (norm_nonneg _) hpow
              linarith
          _ ≤ |K| * ‖c‖ ^ (N + 1) + ‖F 0‖ * ‖c‖ ^ (N + 1) := by
              gcongr
              exact le_abs_self K
          _ = ‖c‖ * ((|K| + ‖F 0‖) * ‖c‖ ^ N) := by ring
      exact le_of_mul_le_mul_left key hpos)
    refine ⟨C (F 0) + X * p, fun c => ?_⟩
    have := hmul c
    rw [hp c] at this
    simp only [eval_add, eval_C, eval_mul, eval_X]
    rw [this]
    ring

theorem polyGrowth (D : ℂ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℂ, 1 ≤ ‖c‖ →
    ‖D.eval c‖ ≤ K * ‖c‖ ^ D.natDegree := by
  refine ⟨∑ i ∈ Finset.range (D.natDegree + 1), ‖D.coeff i‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun c hc => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hi' : i ≤ D.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  gcongr

theorem ratEval (p D : ℂ[X]) (hD : D ≠ 0) : ∃ (q : RatFunc ℂ) (S : Finset ℂ), ∀ c ∉ S,
    D.eval c ≠ 0 → RatFunc.eval (RingHom.id ℂ) c q = p.eval c / D.eval c := by
  classical
  let q : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) D
  refine ⟨q, (RatFunc.denom q).roots.toFinset, fun c hc hDc => ?_⟩
  have hq0 : RatFunc.denom q ≠ 0 := RatFunc.denom_ne_zero q
  have hden : (RatFunc.denom q).eval c ≠ 0 := fun h0 =>
    hc (Multiset.mem_toFinset.mpr ((mem_roots hq0).mpr h0))
  have hinj := RatFunc.algebraMap_injective ℂ
  have hD' : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 := fun h0 => hD (hinj (by simpa using h0))
  have hd' : algebraMap ℂ[X] (RatFunc ℂ) (RatFunc.denom q) ≠ 0 := fun h0 =>
    hq0 (hinj (by simpa using h0))
  have hrel : RatFunc.num q * D = p * RatFunc.denom q := by
    apply hinj
    have h1 := RatFunc.num_div_denom q
    have h2 : algebraMap ℂ[X] (RatFunc ℂ) (RatFunc.num q) /
        algebraMap ℂ[X] (RatFunc ℂ) (RatFunc.denom q) =
        algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) D := h1
    rw [div_eq_div_iff hd' hD'] at h2
    simpa only [map_mul] using h2
  have hev := congrArg (Polynomial.eval c) hrel
  simp only [eval_mul] at hev
  simp only [RatFunc.eval, eval₂_id]
  rw [div_eq_div_iff hden hDc]
  exact hev

theorem stRatGrowth : AlgebraicFunctionAnalysis.StRatGrowth := by
  classical
  intro g B k M ρ hd hm hb
  choose! m hm using hm
  let D : ℂ[X] := ∏ b ∈ B, (X - C b) ^ m b
  have hmon : D.Monic := monic_prod_of_monic _ _ fun b _ => (monic_X_sub_C b).pow _
  have hne : ∀ c ∉ B, D.eval c ≠ 0 := by
    intro c hc
    simp only [D, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun b hbB => pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rintro rfl
    exact hc hbB
  have hF : Differentiable ℂ fun z => D.eval z * g z := by
    intro c
    by_cases hc : c ∈ B
    · let Q : ℂ[X] := ∏ b ∈ B.erase c, (X - C b) ^ m b
      have hDQ : ∀ z, D.eval z * g z = Q.eval z * ((z - c) ^ m c • g z) := by
        intro z
        have : D = (X - C c) ^ m c * Q := (Finset.mul_prod_erase B _ hc).symm
        rw [this]
        simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]
        ring
      have h1 : DifferentiableAt ℂ (fun z => Q.eval z) c := Q.differentiable c
      have h2 := (hm c hc).differentiableAt
      have h3 := h1.mul h2
      exact h3.congr_of_eventuallyEq (Eventually.of_forall hDQ)
    · exact (D.differentiable c).mul (hd c hc)
  obtain ⟨K, hK, hgr⟩ := polyGrowth D
  obtain ⟨p, hp⟩ := polyLiouville (D.natDegree + k) _ (K * M) (max ρ 1) hF (by
    intro c hc
    have h1 : 1 ≤ ‖c‖ := (le_max_right _ _).trans hc
    have hρ : ρ ≤ ‖c‖ := (le_max_left _ _).trans hc
    rw [norm_mul]
    calc ‖D.eval c‖ * ‖g c‖ ≤ (K * ‖c‖ ^ D.natDegree) * (M * ‖c‖ ^ k) :=
          mul_le_mul (hgr c h1) (hb c hρ) (norm_nonneg _) (by positivity)
      _ = K * M * ‖c‖ ^ (D.natDegree + k) := by rw [pow_add]; ring)
  obtain ⟨q, S, hq⟩ := ratEval p D hmon.ne_zero
  refine ⟨q, B ∪ S, fun c hc => ?_⟩
  have hcB : c ∉ B := fun h => hc (Finset.mem_union_left _ h)
  have hcS : c ∉ S := fun h => hc (Finset.mem_union_right _ h)
  rw [hq c hcS (hne c hcB), ← hp c]
  field_simp [hne c hcB]

end MeromorphicGrowthLiouville
end UniformisedCohomology
end
end

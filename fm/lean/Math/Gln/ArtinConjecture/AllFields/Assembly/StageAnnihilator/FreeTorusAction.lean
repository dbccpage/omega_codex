import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.TorusModule
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.Specialisation
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]

theorem norm_eigen_lt {F : Type} [NormedField F] [IsUltrametricDist F] {u r : GL (Fin N) F} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i j, ‖(u.val - 1) i j‖ ≤ ε) (tri : ∀ i j, j < i → (r⁻¹ * u * r).val i j = 0) (i : Fin N) : ‖(r⁻¹ * u * r).val i i - 1‖ ≤ ε := by
  generalize hb : r⁻¹ * u * r = b at *
  have d : (b.val - b.val i i • 1).det = 0 := by
    rw [Matrix.det_of_upperTriangular fun j k (l : k < j) => by simp [tri j k l, l.ne']]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  generalize b.val i i = c at *
  rw [← Matrix.det_units_conj r, show r.val * (b.val - c • 1) * r⁻¹.val = u.val - 1 - (c - 1) • 1 by
    subst hb; simp [-Matrix.coe_units_inv, mul_sub, sub_mul, mul_assoc, sub_smul]] at d
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hx
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 x0)
  rw [← norm_smul, ← hx, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (by positivity) fun k _ =>
    norm_mul_le_of_le (hu j k) (norm_le_pi_norm x k)

structure IsFrame (θ : GLa K N → TorusQuotient₂ N S A) : Prop where
  lc : IsLocallyConstant θ
  mul : ∀ {h t}, IsBorelWithTorusPart S h t → ∀ g, θ (g * h) = θ g * tq S A t

theorem exists_frame (hA : ∀ v ∈ S, IsOpen (A v : Set (Fv K v)ˣ)) : ∃ θ : GLa K N → TorusQuotient₂ N S A, IsFrame θ := by
  have near : ∀ᶠ u in 𝓝 (1 : GLa K N), ∀ v ∈ S, ∀ r t, IsBorelWithTorusPart S (r⁻¹ * u * r) t → ∀ i, t v i ∈ A v := by
    refine S.eventually_all.2 fun v hv => ?_
    have m := (hA v hv).mem_nhds (A v).one_mem
    rw [Units.isEmbedding_val₀.nhds_eq_comap] at m
    obtain ⟨ε, hε, sub⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 m
    have c (i j : Fin N) : Continuous fun u : GLa K N => ‖((localComponentGL v u).val - 1) i j‖ :=
      (((Units.continuous_val.comp (continuous_cmp v)).sub continuous_const).matrix_elem i j).norm
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      ((c i j).tendsto' 1 0 (by simp)).eventually (ge_mem_nhds hε)] with u hu r t H i
    have e : (localComponentGL v r)⁻¹ * localComponentGL v u * localComponentGL v r = localComponentGL v (r⁻¹ * u * r) := by simp
    have := norm_eigen_lt (r := localComponentGL v r) hε.le hu (by rw [e]; exact H.tri v hv) i
    rw [e, (H.diag v hv i).1] at this
    exact sub (mem_closedBall_iff_norm.2 this)
  obtain ⟨U, hU, -, sub⟩ := exists_small near
  let H : Subgroup (GLa K N) := ⟨⟨⟨{h | ∃ t, IsBorelWithTorusPart S h t}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, isBorelAt_mul a b⟩⟩, ⟨_, isBorelAt_one_one⟩⟩, fun ⟨_, a⟩ => ⟨_, isBorelAt_inv a⟩⟩
  obtain ⟨r, r1, r2⟩ : ∃ r : GLa K N → GLa K N, (∀ g, ∃ u h, u ∈ U ∧ (∃ t, IsBorelWithTorusPart S h t) ∧ r g = u * g * h) ∧
      ∀ g, ∀ u ∈ U, ∀ h t, IsBorelWithTorusPart S h t → r g = r (u * g * h) :=
    ⟨fun g => (DoubleCoset.mk U H g).out, CompatibilityTheory.DoubleCoset.mk_out_eq_mul U H,
      fun g u hu h t b => congrArg Quotient.out ((CompatibilityTheory.DoubleCoset.eq U H _ _).2 ⟨u, hu, h, ⟨t, b⟩, rfl⟩)⟩
  choose u b hu ht e using r1
  choose t ht using ht
  have key (g x) (hx : x ∈ U) {h s} (hs : IsBorelWithTorusPart S h s) : (tq S A (t (x * g * h)))⁻¹ = (tq S A (t g))⁻¹ * tq S A s := by
    have e' := r2 g x hx h s hs
    rw [e, e] at e'
    have := isBorelAt_mul (ht g) (isBorelAt_inv (isBorelAt_mul hs (ht (x * g * h))))
    rw [show b g * (h * b (x * g * h))⁻¹ = g⁻¹ * ((u g)⁻¹ * u (x * g * h) * x) * g by rw [eq_inv_mul_of_mul_eq e']; group] at this
    have := (tq_eq_one_iff (A := A)).2 fun v hv => sub (U.mul_mem (U.mul_mem (U.inv_mem (hu g)) (hu _)) hx) v hv _ _ this
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    rw [this, map_mul]; group
  refine ⟨fun g => (tq S A (t g))⁻¹, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_,
    fun hs g => by simpa only [one_mul] using key g 1 U.one_mem hs⟩
  filter_upwards [(continuous_mul_const g⁻¹).tendsto' g 1 (by simp) (hU.mem_nhds U.one_mem)] with x hx
  simpa only [mul_one, map_one, inv_mul_cancel_right] using key g (x * g⁻¹) hx isBorelAt_one_one

variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] {χ : Chars K N Λ}
  (X : SchwartzModule₂ S A χ B V) {θ : GLa K N → TorusQuotient₂ N S A} (hθ : IsFrame θ)
namespace SchwartzModule₂
include hθ in
theorem bounded (v : V) : ∃ s : Finset (TorusQuotient₂ N S A), ∀ g, X.ι v g ≠ 0 → θ g ∈ s := by
  obtain ⟨-, -, C, hC, d⟩ := mem_ind.1 (X.mem v)
  refine ⟨(finite_image hθ.lc hC).toFinset, fun g hg => ?_⟩
  obtain ⟨h, t, H, e, m⟩ := d g hg
  exact (Set.Finite.mem_toFinset _).2 ⟨_, m, by rw [hθ.mul H, e, mul_one]⟩

include hθ in
theorem graded : ∃ gr : V →ₗ[Λ] TorusQuotient₂ N S A →₀ V, Graded X.τ gr ∧ ∀ v e g, X.ι (gr v e) g = if θ g = e then X.ι v g else 0 := by
  have this (v e) : ∃ w, X.ι w = fun g => if θ g = e then X.ι v g else 0 := by
    obtain ⟨a, b, C, hC, d⟩ := mem_ind.1 (X.mem v)
    refine X.range.2 (mem_ind.2 ⟨hθ.lc.comp₂ a fun x y => if x = e then y else 0, fun h t H q g => ?_, C, hC,
      fun g hg => d g fun z => hg (by simp [z])⟩)
    simp only [hθ.mul H, q, mul_one, smul_ite, b h t H q, smul_zero]
  choose c hc using this
  obtain ⟨gr, hg⟩ := exists_cod (ι := (Finsupp.lcoeFun : (TorusQuotient₂ N S A →₀ V) →ₗ[Λ] _)) DFunLike.coe_injective
    (⟨⟨c, fun _ _ => funext fun _ => X.inj (funext fun _ => by simp [hc, ite_add_zero])⟩,
      fun _ _ => funext fun _ => X.inj (funext fun _ => by simp [hc])⟩ : V →ₗ[Λ] TorusQuotient₂ N S A → V) fun v => by
    obtain ⟨s, hs⟩ := X.bounded hθ v
    refine ⟨.onFinset s (c v) fun e => Not.imp_symm fun he => X.inj (funext fun g => ?_), rfl⟩
    rw [hc, map_zero]
    exact ite_eq_right_iff.2 fun z => not_not.1 fun n => he (z ▸ hs g n)
  have hg (v e g) : X.ι (gr v e) g = if θ g = e then X.ι v g else 0 := by
    rw [show gr v e = c v e from congrFun (hg v) e, hc]
  refine ⟨gr, ⟨fun v => X.inj (funext fun g => ?_), fun a v e => X.inj (funext fun g => ?_)⟩, hg⟩
  · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (θ g) (fun e _ h => by rw [hg, if_neg h.symm])
      fun h => by rw [Finsupp.notMem_support_iff.1 h, map_zero]; rfl, hg, if_pos rfl]
  · obtain ⟨t, rfl⟩ := inv_surjective.comp torusQuotient_surjective a
    simp only [comp_apply, hg, X.τ_apply (borel_dia t), hθ.mul (borel_dia t), eq_inv_mul_iff_mul_eq, mul_comm (θ g), mul_ite, mul_zero]

variable {Λ' : Type} [CommRing Λ'] (π : Λ →+* Λ') (ψ : TorusQuotient₂ N S A →* Λ') {χ' : Chars K N Λ'}

def term (v : V) (g : GLa K N) (x : TorusQuotient₂ N S A) : Λ' := ψ x * π (X.ι (X.τ x⁻¹ • v) g)

variable {π ψ}
theorem of_term_ne {v g x} (h : X.term π ψ v g x ≠ 0) : ∃ t, tq S A t = x ∧ X.ι v (g * torusDiagonalEmbedding S t) ≠ 0 := by
  obtain ⟨t, rfl⟩ := torusQuotient_surjective x
  exact ⟨t, rfl, fun e => h (by simp [term, X.τ_apply (borel_dia t), e])⟩

theorem sum_term_smul (v g y) : ∑ᶠ x, X.term π ψ (X.τ y • v) g x = ψ y * ∑ᶠ x, X.term π ψ v g x := by
  rw [← finsum_comp_equiv (Equiv.mulLeft y)]
  refine Eq.trans (finsum_congr fun x => ?_) ((AddMonoidHom.mulLeft (ψ y)).map_finsum_of_injective ((Group.isUnit y).map ψ).mul_right_injective _).symm
  simp only [term, Equiv.coe_mulLeft, smul_smul, ← X.τ.map_mul, mul_inv_rev, inv_mul_cancel_right, ψ.map_mul]
  exact mul_assoc _ _ _

include hθ
variable (π ψ) in
theorem term_bounded (v) : ∃ s : Finset (TorusQuotient₂ N S A), ∀ g, support (X.term π ψ v g) ⊆ s.image ((θ g)⁻¹ * ·) := by
  obtain ⟨s, hs⟩ := X.bounded hθ v
  refine ⟨s, fun g x hx => ?_⟩
  obtain ⟨t, rfl, h⟩ := X.of_term_ne hx
  exact Finset.mem_image.2 ⟨_, hs _ h, by rw [hθ.mul (borel_dia t), inv_mul_cancel_left]⟩

theorem term_finite (v g) : (support (X.term π ψ v g)).Finite :=
  (X.term_bounded hθ π ψ v).elim fun _ h => (Finset.finite_toSet _).subset (h g)

variable (hψ : ∀ t, psi S χ' t = ψ (tq S A t) * π (psi S χ t))
include hψ in
theorem finsum_term_mem_ind (v) : (fun g => ∑ᶠ x, X.term π ψ v g x) ∈ (χ'.on S fun _ => ⊤).ind Λ' := by
  obtain ⟨-, -, C, hC, d⟩ := mem_ind.1 (X.mem v)
  refine mem_ind.2 ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun h t H _ g => ?_, C, hC, fun g hg => ?_⟩
  · obtain ⟨s, hs⟩ := X.term_bounded hθ π ψ v
    filter_upwards [hθ.lc.eventually_eq g, (s.image ((θ g)⁻¹ * ·)).eventually_all.2 fun x _ => (X.mem (X.τ x⁻¹ • v)).1.eventually_eq g]
      with y p q
    rw [finsum_eq_sum_of_support_subset _ (hs y), finsum_eq_sum_of_support_subset _ (hs g), p]
    exact Finset.sum_congr rfl fun x hx => by simp only [term, q x hx]
  · rw [smul_finsum' _ (X.term_finite hθ _ _)]
    refine Eq.trans (finsum_congr fun x => ?_) (finsum_comp_equiv (Equiv.mulLeft (tq S A t)))
    simp only [term, Equiv.coe_mulLeft, mul_inv, map_mul, mul_smul, X.τ_apply H, hψ, smul_eq_mul]; ring
  · obtain ⟨x, hx⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hg)
    obtain ⟨t, -, e⟩ := X.of_term_ne hx
    obtain ⟨h, s, H, -, m⟩ := d _ e
    exact ⟨_, _, isBorelAt_mul (borel_dia t) H, torusQuotient_top _, by rwa [← mul_assoc]⟩

include hψ in
theorem exists_semilinear_eq_finsum_term : ∃ a : V →ₛₗ[π] (χ'.on S fun _ => ⊤).ind Λ', ∀ v g, (a v).1 g = ∑ᶠ x, X.term π ψ v g x := by
  refine ⟨⟨⟨fun v => ⟨_, X.finsum_term_mem_ind hθ hψ v⟩, fun v w => Subtype.ext (funext fun g => ?_)⟩, fun c v => Subtype.ext (funext fun g => ?_)⟩, fun _ _ => rfl⟩
  · exact Eq.trans (finsum_congr fun x => by simp only [term, smul_add, X.ι.map_add, Pi.add_apply, π.map_add, mul_add]) (finsum_add_distrib (f := X.term π ψ v g) (g := X.term π ψ w g) (X.term_finite hθ v g) (X.term_finite hθ w g))
  · exact Eq.trans (finsum_congr fun x => by 
      simp only [term, smul_comm (X.τ _) c, X.ι.map_smul, Pi.smul_apply, smul_eq_mul, π.map_mul, mul_left_comm]) (smul_finsum' (π c) (X.term_finite hθ v g)).symm

variable [Finite Λ] {a : V →ₛₗ[π] (χ'.on S fun _ => ⊤).ind Λ'} (ha : ∀ v g, (a v).1 g = ∑ᶠ x, X.term π ψ v g x)
include ha

include hψ in
theorem univ : Univ X.τ ψ a := by
  obtain ⟨gr, G, hg⟩ := X.graded hθ
  have eqv (x v) : a (X.τ x • v) = ψ x • a v := Subtype.ext (funext fun g => by rw [ha, sum_term_smul, ← ha]; rfl)
  have one (v g) (e : θ g = 1) : (a (gr v 1)).1 g = π (X.ι v g) := by
    rw [ha, finsum_eq_single _ 1 fun x hx => not_not.1 fun n => ?_]
    · simp [term, hg, e]
    · obtain ⟨t, rfl, h⟩ := X.of_term_ne n
      exact h (by rw [hg, hθ.mul (borel_dia t), e, one_mul, if_neg hx])
  have span (P : Submodule Λ' ((χ'.on S fun _ => ⊤).ind Λ')) (hP : ∀ v, a (gr v 1) ∈ P) (q) : q ∈ P := by
    let _ := π.toAlgebra
    choose s hs using torusQuotient_surjective (N := N) (S := S) (A := A)
    obtain ⟨p, b, C, hC, d⟩ := mem_ind.1 q.2
    have : (fun g => if θ g = 1 then q.1 g else 0) ∈ (χ.on S A).ind Λ' := by
      refine mem_ind.2 ⟨hθ.lc.comp₂ p fun x y => if x = 1 then y else 0, fun h t H e g => ?_, _,
        hC.image (continuous_id.mul (hθ.lc.comp fun x => torusDiagonalEmbedding S (s x⁻¹)).continuous), fun g n => ?_⟩
      · rw [hθ.mul H, ← b h t H (torusQuotient_top _) g, hψ, e, map_one, one_mul, mul_one, smul_ite, smul_zero]; rfl
      · obtain ⟨e, n⟩ := ite_ne_right_iff.1 n
        obtain ⟨h, t, H, -, m⟩ := d g n
        exact ⟨_, _, isBorelAt_mul H (borel_dia (s (θ (g * h))⁻¹)), by rw [map_mul, hs, hθ.mul H, e, one_mul, mul_inv_cancel], _, m, mul_assoc _ _ _⟩
    obtain ⟨n, f, y, e⟩ := exists_sum this
    choose v hv using fun i => X.range.2 (f i).2
    obtain ⟨r, m, hr⟩ : ∃ r ∈ P, ∀ g, θ g = 1 → r.1 g = q.1 g := by
      refine ⟨∑ i, (if θ (y i) = 1 then q.1 (y i) else 0) • a (gr (v i) 1), P.sum_mem fun i _ => P.smul_mem _ (hP _), fun g z => ?_⟩
      refine Eq.trans ?_ ((e g).symm.trans (if_pos z))
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, Pi.smul_apply, one _ _ z, hv]; exact mul_comm _ _
    suffices r = q from this ▸ m
    refine Subtype.ext (funext fun g => ?_)
    have H := borel_dia (S := S) (s (θ g)⁻¹)
    rw [← b _ _ H (torusQuotient_top _) g, ← (mem_ind.1 r.2).2.1 _ _ H (torusQuotient_top _) g, hr _ (by rw [hθ.mul H, hs, mul_inv_cancel])]
  refine ⟨eqv, fun P hP => span P fun _ => hP _, fun M _ _ u hu => ?_⟩
  obtain ⟨l, hl⟩ := exists_factor (a := Finsupp.linearCombination Λ' fun v => a (gr v 1))
    (span (LinearMap.range (Finsupp.linearCombination Λ' fun v => a (gr v 1))) fun v => ⟨.single v 1, by simp⟩) (Finsupp.linearCombination Λ' fun v => u (gr v 1)) fun c hc => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort] at hc ⊢
    have z (g) : ∑ v : c.support, c v * π (X.ι (gr v 1) g) = 0 := by
      by_cases e : θ g = 1
      · simpa [hg, e, one _ _ e] using congrFun (congrArg Subtype.val hc) g
      · simp [hg, e]
    obtain ⟨n, f, y, e⟩ := exists_sum_pi fun v : c.support => X.e (gr v 1)
    have e (v : c.support) : u (gr v 1) = u (∑ i, X.ι (gr v 1) (y i) • X.e.symm (f i)) :=
      congrArg u (X.e.injective (by simp only [map_sum, map_smul, X.e.apply_symm_apply]; exact e v))
    simp only [e, map_sum, u.map_smulₛₗ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z, zero_smul, Finset.sum_const_zero]
  refine ⟨l, fun v => ?_⟩
  rw [← G.sum v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := G.eqv e (X.τ e⁻¹ • v) 1
  rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, mul_one] at this
  rw [this, eqv, hu]
  simpa using hl (.single (X.τ e⁻¹ • v) (ψ e))

omit hθ in
theorem average_equivariant (γ v) : a (X.ρ γ v) = (χ'.on S fun _ => ⊤).rho Λ' γ (a v) := Subtype.ext (funext fun g => by
  change _ = (a v).1 ((rationalToAdelicGL₅ K N γ)⁻¹ * g)
  simp only [ha, term, ← (X.ρ γ).map_smul, ρ_apply])

theorem apply_hecke_smul_eq_act_map (T v) : a (X.hk T • v) = act (MvPolynomial.map π T) (a v) := by
  induction T using MvPolynomial.induction_on generalizing v with
  | C c => rw [MvPolynomial.algHom_C, algebraMap_smul, a.map_smulₛₗ, MvPolynomial.map_C, act_C]
  | add p q hp hq => simp only [map_add, add_smul, act_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, mul_smul, hp, act_mul, MvPolynomial.map_X]
    refine congrArg _ (Subtype.ext (funext fun g => ?_))
    rw [act_X, ha]
    by_cases m : x.1 ∈ S
    · simp [term, smul_comm (X.τ _) (X.hk _), hecke_X_smul_eq_ite, m]
    · rw [if_neg m]
      simp only [hecke_eq_sum, ha]
      rw [sum_finsum_comm _ _ fun _ _ => X.term_finite hθ _ _]
      simp only [term, smul_comm (X.τ _) (X.hk _), hecke_X_smul_eq_ite, if_neg m, hecke_eq_sum, map_sum, Finset.mul_sum]
end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator

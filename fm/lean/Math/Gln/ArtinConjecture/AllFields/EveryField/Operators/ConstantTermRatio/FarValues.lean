import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.ClassicalVectors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open scoped Weak
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  (ι : Λ →+* ℂ_[p]) (w : Emb p K → ℤ) {P : Type}

variable (𝔈) in
def farTwistsOfWeight : Filter (Pt K × Chars G ℂ_[p]) := S.far 𝔈 ℂ_[p] ⊓ 𝓟 {y | y.1.χ = y.2.comp S.π ∧ IsAlg y.1.χ ∧ integerWeights y.1.χ = w}

variable (𝔈) in
theorem farTwistsOfWeight_spec : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, y.1.χ = y.2.comp S.π ∧ IsAlg y.1.χ ∧ integerWeights y.1.χ = w := mem_inf_of_right (mem_principal_self _)

variable (𝔈) in
structure HasOverconvergentValues (x : E.𝔸 Λ) (c : Pt K × Chars G ℂ_[p] → ℂ_[p]) : Prop where
  isOver : x.IsOver
  eq : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, E.val ι x y.2 = c y

variable (𝔈) in
structure FarValueEvaluation (x : P → E.𝔸 Λ) (t : Pt K × Chars G ℂ_[p] → P → ℂ_[p]) : Prop where
  null : x ∈ CoefficientExtension₂.nulls P Λ E
  eq : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, ∀ α, E.val ι (x α) y.2 = t y α

variable {S ι w} {x x' : E.𝔸 Λ} {c c' : Pt K × Chars G ℂ_[p] → ℂ_[p]} {v v' : P → E.𝔸 Λ} {t t' : Pt K × Chars G ℂ_[p] → P → ℂ_[p]}

theorem of_near {Q : Chars G ℂ_[p] → Prop} (h : ∀ᶠ χ in E.near ℂ_[p], Q χ) : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, Q y.2 := (S.of_near h).filter_mono inf_le_left
theorem of_far {Q : Pt K → Prop} (h : ∀ᶠ x in far 𝔈 K, Q x) : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, Q y.1 := (S.of_far h).filter_mono inf_le_left

theorem HasOverconvergentValues.congr (h : HasOverconvergentValues 𝔈 S ι w x c) (e : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, c y = c' y) : HasOverconvergentValues 𝔈 S ι w x c' := ⟨h.1, (h.2.and e).mono fun _ k => k.1.trans k.2⟩

theorem FarValueEvaluation.congr (h : FarValueEvaluation 𝔈 S ι w v t) (k : ∀ α, v α = v' α) (e : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, ∀ α, t y α = t' y α) : FarValueEvaluation 𝔈 S ι w v' t' :=
  funext k ▸ ⟨h.1, (h.2.and e).mono fun _ k α => (k.1 α).trans (k.2 α)⟩

theorem FarValueEvaluation.apply (h : FarValueEvaluation 𝔈 S ι w v t) (α) : HasOverconvergentValues 𝔈 S ι w (v α) (t · α) := ⟨h.1.elim fun _ k => k.1.elim fun _ k => (k α).isOver, h.2.mono fun _ k => k α⟩

variable (K Λ) in
def cyclotomicPowChar (j : ℕ) : Kˣ →* Λ where
  toFun u := algebraMap _ Λ (toUnramifiedQuadraticIntegers (cyc u.val ^ j))
  map_one' := by simp [KappaUniqueness.cyc_one]
  map_mul' u v := by simp only [Units.val_mul, KappaUniqueness.cyc_mul u.ne_zero v.ne_zero, mul_pow, map_mul]

variable {f f' : GL (Fin N) K → Λ} {ϰ : (Z2 p)ˣ →* Λˣ}

theorem mv_eq (j) : mv F s S j f = mu F s S Λ fun g => algebraMap Λ _ (cyclotomicPowChar K Λ j g.det * f g) := by simp only [mv, Algebra.smul_def]; rfl

theorem isCont_cyclotomicPowChar_mul (h : IsCc f) (j) : IsCont (maximalIdeal Λ) fun g => cyclotomicPowChar K Λ j g.det * f g := (IsCont.of_cc h).mul_left fun e => LocalMeasure.smooth_iff.2 fun g => by
  have t : Tendsto (fun x : GL (Fin N) K => (g⁻¹ * x).det.val) (𝓝 g) (𝓝 1) :=
    (Units.continuous_val.comp (continuous_const_mul g⁻¹)).matrix_det.tendsto' _ _ (by simp only [Function.comp_apply, inv_mul_cancel, Units.val_one, det_one])
  filter_upwards [t.eventually (KappaUniqueness.cyc_near e)] with x d
  have d := map_dvd ((algebraMap _ Λ).comp toUnramifiedQuadraticIntegers) (d.trans (sub_one_dvd_pow_sub_one _ j))
  rw [map_pow, map_natCast, map_sub, map_one] at d
  rw [← mul_inv_cancel_left g x, map_mul, map_mul, ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ d (Ideal.pow_mem_pow (ArtinSoluble.PComplete.mem_maximalIdeal p Λ) e))

theorem mv_add (h : IsCc f) (k : IsCc f') (j α) : mv F s S j (fun g => f g + f' g) α = mv F s S j f α + mv F s S j f' α := by
  simp only [mv_eq, mul_add, map_add]
  exact adic_add ((isMeas F s N S Λ).dist α) ((isCont_cyclotomicPowChar_mul h j).map _ (Weak.max_le Λ E)) ((isCont_cyclotomicPowChar_mul k j).map _ (Weak.max_le Λ E))

variable {F} in
theorem HasNebentypus₃.right (h : HasNebentypus₃ F ϰ f) (k) : HasNebentypus₃ F ϰ fun x => f (x * k) := ⟨cc_right h.1 k, fun z g => by rw [mul_assoc, h.2]⟩

variable {F} in
theorem HasNebentypus₃.induction (h : HasNebentypus₃ F ϰ f) {Q : (GL (Fin N) K → Λ) → Prop} (base : ∀ f, HasNebentypus₃ F ϰ f → support f ⊆ cpt K N → Q f)
    (move : ∀ f k, IsCc f → Q f → Q fun x => f (x * k)) (add : ∀ f f', IsCc f → IsCc f' → Q f → Q f' → Q fun x => f x + f' x) : Q f := by
  obtain ⟨T, le⟩ := IsCompact.elim_finite_subcover h.1.2 (fun k => (· * k) ⁻¹' cpt K N) (fun k => RationalInterpolation.isClopen_cpt.2.preimage (continuous_mul_const k))
    fun x _ => Set.mem_iUnion.2 ⟨x⁻¹, by simpa using RationalInterpolation.one_mem_cpt⟩
  replace le (x) (n : f x ≠ 0) : ∃ k ∈ T, x * k ∈ cpt K N := by simpa using le (subset_tsupport f n)
  induction T using Finset.induction generalizing f with
  | empty => exact base f h fun x n => by simpa using le x n
  | insert k T _ ih =>
    have n : HasNebentypus₃ F ϰ ((cpt K N).indicator fun x => f (x * k⁻¹)) := ⟨GroupRingFactorisation.cc_ind (h.right _).1.1, fun z g => by simp [Set.indicator, GroupRingFactorisation.cen_mul_mem, mul_assoc, h.2]⟩
    have r := n.right k
    have d : HasNebentypus₃ F ϰ fun x => f x - (cpt K N).indicator (fun x => f (x * k⁻¹)) (x * k) :=
      ⟨⟨h.1.1.sub r.1.1, h.1.2.sub r.1.2⟩, fun z g => by rw [mul_sub, h.2, r.2]⟩
    simpa using add _ _ d.1 r.1 (ih d fun x => by
      by_cases m : x * k ∈ cpt K N
      · simp [m]
      · simpa [m] using le x) (move _ k n.1 (base _ n Set.support_indicator_subset))

variable (hι : IsEmb ι)
include hι

theorem HasOverconvergentValues.mul (h : HasOverconvergentValues 𝔈 S ι w x c) (k : HasOverconvergentValues 𝔈 S ι w x' c') : HasOverconvergentValues 𝔈 S ι w (x * x') fun y => c y * c' y :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2, of_near (E.val_mul hι.pt h.1 k.1)] with y a b c; rw [c, a, b]⟩

theorem HasOverconvergentValues.sum [Fintype P] (h : ∀ i, HasOverconvergentValues 𝔈 S ι w (v i) (t · i)) : HasOverconvergentValues 𝔈 S ι w (∑ i, v i) fun y => ∑ i, t y i :=
  ⟨(Bdry.dagger _ _).sum_mem fun i _ => (h i).1, by
    filter_upwards [eventually_all.2 fun i => (h i).2, of_near (E.val_sum hι.pt .univ fun i _ => (h i).1)] with y a b; simp only [b, a]⟩

theorem HasOverconvergentValues.unique (hS : S.IsUniv) (h : HasOverconvergentValues 𝔈 S ι w x c) (k : HasOverconvergentValues 𝔈 S ι w x' c') (e : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, c y = c' y) : x = x' := by
  replace e : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, E.val ι (x - x') y.2 = 0 := by
    filter_upwards [h.2, k.2, of_near (E.val_sub hι.pt h.1 k.1), e] with y a b c e; rw [c, a, b, e, sub_self]
  obtain ⟨δ, hδ⟩ := hS.exists_character_weights_eq w
  obtain ⟨z, l⟩ := hS.exists_tendsto 𝔈
  exact sub_eq_zero.1 <| E.eq_zero hι.pt z hι.inj (h.1.sub k.1) δ fun ξ k =>
    (tendsto_id.const_mul_atTop' two_pos).frequently ((eventually_inf_principal.1 ((l (δ * ξ)).eventually (eventually_inf_principal.1 e))).mono
      fun n a => a (hδ ξ k _ _).1 ⟨rfl, hδ ξ k _ _⟩).frequently

theorem FarValueEvaluation.rows (h : FarValueEvaluation 𝔈 S ι w v t) : ∃ x : (P → Λ) → E.𝔸 Λ, (∀ D, (x D).IsOver ∧ HasSum (fun α => D α • v α) (x D)) ∧
    ∀ᶠ y in farTwistsOfWeight 𝔈 S w, ∀ D, HasSum (fun α => ι (D α) * t y α) (E.val ι (x D) y.2) := by
  obtain ⟨c, n⟩ := h.1
  choose x o l using fun D : P → Λ => (n.mul_left (m := 0) fun α => Bdry.over_algebraMap (algebraMap Λ _ (D α))).exists_sum
  simp only [← CoefficientExtension₂.smul_eq] at l
  choose m o using o
  refine ⟨x, fun D => ⟨(o D).isOver, Weak.of_tends (l D)⟩, ?_⟩
  obtain ⟨_, b⟩ := n.1
  filter_upwards [of_near (E.eventually_conv hι.pt c), of_near (CoefficientExtension₂.val_smul hι.pt h.1), h.2] with y k e e' D
  refine (k.tendsto (o D) (l D)).congr fun s => ?_
  rw [k.val_sum s fun a _ => CoefficientExtension₂.over_smul _ (b a)]
  exact Finset.sum_congr rfl fun a _ => (e _ a).trans (congrArg _ (e' a))

theorem FarValueEvaluation.row (h : FarValueEvaluation 𝔈 S ι w v t) (D : P → Λ) : ∃ x, HasSum (fun α => D α • v α) x ∧ HasOverconvergentValues 𝔈 S ι w x fun y => ∑' α, ι (D α) * t y α :=
  (h.rows hι).elim fun _ k => ⟨_, (k.1 D).2, (k.1 D).1, k.2.mono fun _ e => (e D).tsum_eq.symm⟩

variable (S ι w) in
def Gives (j : ℕ) (l : E.𝔸 Λ) (u : Pt K → ℂ_[p]) (f : GL (Fin N) K → Λ) : Prop :=
  FarValueEvaluation 𝔈 S ι w (fun α => l * mv F s S j f α) fun y α => u y.1 * dilate (y.1.n / 2 : ℕ) (tv F s (lower j y.1.χ) fun g => ι (f g)) α

variable {F s} {j : ℕ} {l : E.𝔸 Λ} {u : Pt K → ℂ_[p]} (pos : ∀ i, (N + j : ℤ) ≤ w (F.emb (s, i)))
include pos

theorem Gives.right (h : Gives F s S ι w j l u f) (cc : IsCc f) (k : GL (Fin N) K) : Gives F s S ι w j l u fun x => f (x * k) := by
  obtain ⟨x, su, ev⟩ := FarValueEvaluation.rows hι h
  obtain ⟨c, n⟩ := h.1
  have A := LocalMeasure.hasSum_act F (LocalMeasure.null_of h.1) 1 k
  replace n := (LocalMeasure.act_over F n 1 k).1
  generalize F.act 1 k (fun α => l * mv F s S j f α) = z at A n
  refine FarValueEvaluation.congr ⟨⟨_, n.mul_left (m := 0) fun _ => Bdry.over_algebraMap (algebraMap Λ _ (cyclotomicPowChar K Λ j k.det⁻¹) * ArtinSoluble.Iwasawa.of Λ (S.π k.det))⟩,
    (of_near (CoefficientExtension₂.val_mul hι.pt ⟨_, n⟩)).mono fun y e α => e _ α⟩ (fun β => ?_) ?_
  · have m := ((mu_act F s S Λ ((isCont_cyclotomicPowChar_mul cc j).map _ (Weak.max_le Λ E)) 1 k β).mul_left l).hasSum
    have e (g : GL (Fin N) K) : algebraMap Λ (E.𝔸 Λ) (cyclotomicPowChar K Λ j (g * k).det * f (g * k)) =
        algebraMap Λ _ (cyclotomicPowChar K Λ j k.det) * algebraMap Λ _ (cyclotomicPowChar K Λ j g.det * f (g * k)) := by simp only [map_mul]; ring
    simp only [one_mul, e, ← mv_eq, mul_smul_comm] at m
    rw [(A β).unique m, mu, adic_const_mul ((isMeas F s N S Λ).dist β) ((isCont_cyclotomicPowChar_mul (cc_right cc k) j).map _ (Weak.max_le Λ E)), mv_eq, map_mul,
      ← IsScalarTower.algebraMap_apply, ← Edge.coe_univ, mul_left_comm, mul_assoc, map_inv (E.univ Λ), Units.mul_inv_cancel_left, ← mul_assoc (algebraMap Λ _ _),
      ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul, mu]
  filter_upwards [ev, farTwistsOfWeight_spec 𝔈 S w] with y ev ⟨e, al, wt⟩ β
  have ps : F.PosOn s (triv N) (lower j y.1.χ) := (posOn_iff F s).2 ((alg_lower al j).imp_right fun e i => by have := pos i; simp only [e, wt]; omega)
  have c := cc_comp cc ι (map_zero _)
  have d (χ n) : dl χ n (fun g => ι (f (g * k))) = fun g => dl χ n (fun g => ι (f g)) (1 * g * k) := funext fun g => by
    simp only [dl, one_mul, mul_assoc, GeneralLinearGroup.scalar_commute]
  rw [(A β).unique (su _).2, ← (ev _).tsum_eq, dilate_classicalVector ps c, dilate_classicalVector ps (cc_right c k), d, tv_translate_eq_det_mul_pull ps (isCc_dilate c _), mul_left_comm (u _)]
  congr 1
  · rw [ev_single, one_mul, lower_apply, div_eq_mul_inv, e, ← hι.z2]
    exact congrArg ((y.2 (S.π k.det)).val * ·) (map_inv (ι.toMonoidHom.comp (cyclotomicPowChar K Λ j)) _)
  · simp only [mul_left_comm _ (u _), hι.z2]
    exact ((LocalModelAction.hasSum_pull 𝔈 (F.isUnit_mulMat 1 k) _ β).mul_left _).tsum_eq

theorem HasNebentypus₃.gives (h : HasNebentypus₃ F ϰ f) (base : ∀ f, HasNebentypus₃ F ϰ f → support f ⊆ cpt K N → Gives F s S ι w j l u f) : Gives F s S ι w j l u f := by
  refine h.induction base (fun f k c h => h.right hι pos c k) fun f f' c c' h k => ?_
  simp only [Gives, mv_add F s c c', mul_add, map_add]
  refine ⟨add_mem h.1 k.1, ?_⟩
  filter_upwards [h.2, k.2, of_near (CoefficientExtension₂.val_add hι.pt h.1 k.1), farTwistsOfWeight_spec 𝔈 S w] with y a b e sp α
  rw [e, a, b, classicalVector_add F s (alg_lower sp.2.1 j).1 (cc_comp c ι (map_zero _)) (cc_comp c' ι (map_zero _)), ← mul_add]; rfl

end ArtinAllFields.EF.Op.ConstantTermRatio

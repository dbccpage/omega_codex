import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.LinearDisjointness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.RationalCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorRules
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec.CoefficientExtension₂
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (F : Model 𝔈 K) (𝒱 : Weight N) (S : Site K E)
  (u : Scalars K) (s : Bool)

structure FunctionWithNebentypus where
  ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ
  Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]
  cc : IsCc Φ
  neb : ∀ z k, (ϰ z : ℂ_[p]) • Φ (cen N F z * k) = Φ k

variable (K) in
def integralCoefficients₂ : Submodule (Z2 p) (GL (Fin N) K → Z2 p) :=
  (RationalInterpolation.coefs K 𝒱).comap (σ₁₂ := inc) ⟨⟨fun f k => inc (f k), fun _ _ => funext fun _ => map_add inc _ _⟩, fun _ _ => funext fun _ => map_mul inc _ _⟩

def pos : Filter (Pt K × Chars G ℂ_[p]) := S.far 𝔈 ℂ_[p] ⊓ 𝓟 {y | F.PosOn s 𝒱 y.1.χ}

structure Base where
  T : (GL (Fin N) K → ℂ_[p]) →ₗ[ℂ_[p]] Pt K → Pole p (F.Idx N) → ℂ_[p]
  A : integralCoefficients₂ K 𝒱 → Pole p (F.Idx N) → E.𝔸 (Z2 p)
  null : ∀ f, A f ∈ nulls _ _ E
  unit : ∀ f : integralCoefficients₂ K 𝒱, (∃ k, IsUnit (f.1 k)) → ∃ α, IsUnit (A f α)
  val : ∀ f, ∀ᶠ y in pos F 𝒱 S s, ∀ α, E.val inc (A f α) y.2 = T (fun k => inc (f.1 k)) y.1 α
  neb : ∀ n : FunctionWithNebentypus F 𝒱, ∀ᶠ y in pos F 𝒱 S s, ∀ α,
    T (coef 𝒱 n.Φ) y.1 α = dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ n.Φ) α / u s n.ϰ y.1.n y.1.χ

theorem continuous_cen : Continuous (cen N F) :=
  have : Continuous (ofUnramifiedQuadraticIntegers F) := continuous_subtype_val.subtype_mk _
  Continuous.units_map _ ((continuous_algebraMap K (Matrix (Fin N) (Fin N) K)).comp this)

variable {𝒱} in
theorem mem_span (f : integralCoefficients₂ K 𝒱) : (fun k => inc (f.1 k)) ∈ Submodule.span ℂ_[p] (.range fun n : FunctionWithNebentypus F 𝒱 => coef 𝒱 n.Φ) := by
  obtain ⟨-, Φ, h, e⟩ : IsCoef 𝒱 fun k => inc (f.1 k) := f.2
  obtain ⟨I, _, ϰ, Ψ, a, b, rfl⟩ := exists_sum_nebentypus_eigenfunctions ℂ_[p] _ (continuous_cen F) h.1 h.2
  rw [e, show coef 𝒱 (∑ i, Ψ i) = ∑ i, coef 𝒱 (Ψ i) by ext; simp [coef, Finset.sum_mul]]
  exact sum_mem fun i _ => Submodule.subset_span ⟨⟨ϰ i, Ψ i, ⟨(a i).1, (a i).2⟩, b i⟩, rfl⟩

variable {F 𝒱 S u s}

theorem ev_pos : ∀ᶠ y in pos F 𝒱 S s, F.PosOn s 𝒱 y.1.χ := mem_inf_of_right (mem_principal_self _)
theorem to_pos {P : Pt K × Chars G ℂ_[p] → Prop} (h : ∀ᶠ y in S.far 𝔈 ℂ_[p], P y) : ∀ᶠ y in pos F 𝒱 S s, P y := mem_inf_of_left h

theorem FunctionWithNebentypus.cc_smul (n : FunctionWithNebentypus F 𝒱) (c : ℂ_[p]) : IsCc (c • n.Φ) := ⟨n.cc.1.comp (c • ·), n.cc.2.comp_left (g := (c • ·)) (smul_zero c)⟩
theorem coef_smul (c : ℂ_[p]) (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) : coef 𝒱 (c • Φ) = c • coef 𝒱 Φ := by ext; simp [coef]
theorem FunctionWithNebentypus.boundaryVector_smul_nebentypus (n : FunctionWithNebentypus F 𝒱) {χ} (h : F.PosOn s 𝒱 χ) (c : ℂ_[p]) : tf F 𝒱 s χ (c • n.Φ) = c • tf F 𝒱 s χ n.Φ := by
  obtain ⟨L, e⟩ := exists_linearMap_boundaryVector h
  rw [← e _ n.cc, ← e _ (n.cc_smul c), coef_smul, map_smul]

theorem nonempty_base (h : ∀ f : GL (Fin N) K → Z2 p, IsCoef 𝒱 (fun k => inc (f k)) → ∃ A : Pole p (F.Idx N) → E.𝔸 (Z2 p),
    (∃ c, Bdry.Null c A) ∧ ((∃ k, IsUnit (f k)) → ∃ α, IsUnit (A α)) ∧
      ∀ (I : Type) [Fintype I] (ϰ : I → (Z2 p)ˣ →* ℂ_[p]ˣ) (Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]), (∀ i, IsCc (Φ i)) →
        (∀ i z k, (ϰ i z : ℂ_[p]) • Φ i (cen N F z * k) = Φ i k) → (∀ k, inc (f k) = ∑ i, coef 𝒱 (Φ i) k) →
        ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s 𝒱 y.1.χ → ∀ α,
          E.val inc (A α) y.2 = ∑ i, dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ (Φ i)) α / u s (ϰ i) y.1.n y.1.χ) :
    Nonempty (Base F 𝒱 S u s) := by
  choose A null unit val using fun f : integralCoefficients₂ K 𝒱 => h f f.2
  let P := Finsupp.linearCombination ℂ_[p] fun n : FunctionWithNebentypus F 𝒱 => coef 𝒱 n.Φ
  let Q := Finsupp.linearCombination ℂ_[p] fun (n : FunctionWithNebentypus F 𝒱) (x : Pt K) α => dilate (x.n / 2 : ℕ) (tf F 𝒱 s x.χ n.Φ) α / u s n.ϰ x.n x.χ
  replace val (f : integralCoefficients₂ K 𝒱) (c) (e : P c = fun k => inc (f.1 k)) : ∀ᶠ y in pos F 𝒱 S s, ∀ α, E.val inc (A f α) y.2 = Q c y.1 α := by
    simp only [P, Q, Finsupp.linearCombination_apply, Finsupp.sum, ← c.support.sum_coe_sort] at e ⊢
    refine eventually_inf_principal.2 ((val f c.support (·.1.ϰ) (fun n => c n • n.1.Φ) (fun n => n.1.cc_smul _)
      (fun n z k => by rw [Pi.smul_apply, smul_comm, n.1.neb]; rfl) fun k => ?_).mono fun y h o α => ?_)
    · simp only [← congrFun e k, coef_smul, Finset.sum_apply]
    · simp [h o, FunctionWithNebentypus.boundaryVector_smul_nebentypus _ o, dilate, mul_div_assoc]
  have gi {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (P : V →ₗ[k] W) :
      ∃ R : W →ₗ[k] V, ∀ g ∈ LinearMap.range P, P (R g) = g := by
    obtain ⟨R, e⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
    obtain ⟨R, rfl⟩ := R.exists_extend
    exact ⟨R, fun g h => congrArg Subtype.val (LinearMap.congr_fun e ⟨g, h⟩)⟩
  obtain ⟨R, hR⟩ := gi P
  refine ⟨Q ∘ₗ R, A, null, unit, fun f => val f _ (hR _ ((Finsupp.range_linearCombination _).ge (mem_span F f))), fun n => ?_⟩
  filter_upwards [val 0 0 (by ext; simp), val 0 (R (P (.single n 1)) - .single n 1) (by rw [map_sub, hR _ ⟨_, rfl⟩]; ext; simp)] with y a b α
  simpa [a, P, Q, sub_eq_zero] using (b α).symm

theorem isOver {α : Type} {x} (h : x ∈ nulls α (Z2 p) E) (a : α) : (x a).IsOver := h.elim fun _ h => h.1.elim fun _ h => (h a).isOver

theorem ident (hS : S.IsUniv) {a b : E.𝔸 (Z2 p)} (ha : a.IsOver) (hb : b.IsOver)
    (h : ∀ᶠ y in pos F 𝒱 S s, E.val inc a y.2 = E.val inc b y.2) : a = b := by
  refine sub_eq_zero.1 (hS.eq_zero (𝔈 := 𝔈) (fun _ => 1 - 𝒱.low) (ha.sub hb) ?_)
  filter_upwards [eventually_inf_principal.1 h, S.of_near (E.val_sub isPoint_inc ha hb),
    S.of_far (P := fun x => IsAlg x.χ) (eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩)] with y h e o w
  rw [e, h ⟨o, by simp [w]⟩, sub_self]

theorem op_dilate {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι (Q2 p)} (h : IsUnit Γ) (n : ℤ) (β : M p ι) :
    𝔈.op Γ (dilate n β) = dilate n (𝔈.pull Γ β) := by
  have k := LocalModelAction.isUnit_zpow (p := p) (ι := ι) n
  rw [← 𝔈.op_eq_pull h, ← 𝔈.op_zpow, ← 𝔈.op_zpow, ← 𝔈.op_mul h k β.tendsto, ← 𝔈.op_mul k h β.tendsto,
    ← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal]

namespace Base
variable (B : Base F 𝒱 S u s) (hS : S.IsUniv)

theorem eventually_dilate_boundaryVector_eq (hu : IsScalars F 𝒱 u) (n : FunctionWithNebentypus F 𝒱) : ∀ᶠ y in pos F 𝒱 S s, ∀ α,
    dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ n.Φ) α = u s n.ϰ y.1.n y.1.χ * B.T (coef 𝒱 n.Φ) y.1 α := by
  by_cases h : n.Φ = (0 : ℂ_[p]) • n.Φ
  · filter_upwards [ev_pos] with y o α
    rw [h, n.boundaryVector_smul_nebentypus o, coef_smul]; simp [dilate]
  rw [zero_smul] at h
  obtain ⟨k, hk⟩ := ne_iff.1 h
  have : IsLocallyConstant n.ϰ := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    filter_upwards [(n.cc.1.comp_continuous ((continuous_cen F).mul_const k)).eventually_eq z] with w (e : n.Φ (_ * k) = n.Φ (_ * k))
    have := (n.neb w k).trans (n.neb z k).symm
    rw [e] at this
    exact Units.ext (smul_left_injective ℂ_[p] (right_ne_zero_of_smul ((n.neb z k).trans_ne hk)) this)
  filter_upwards [ev_pos, B.neb n, to_pos (S.of_far (hu.ne_zero s _ (isOfFinOrder_iff.2 this)))] with y o e h α
  rw [e, mul_div_cancel₀ _ (h o)]

theorem T_act {f} (hf : f ∈ Submodule.span ℂ_[p] (.range fun n : FunctionWithNebentypus F 𝒱 => coef 𝒱 n.Φ)) (g h : GL (Fin N) K) :
    ∀ᶠ y in pos F 𝒱 S s, ∃ β : M p (F.Idx N), ∀ α, B.T f y.1 α = dilate (y.1.n / 2 : ℕ) β α ∧
      B.T (LinearMap.funLeft ℂ_[p] _ (g * · * h) f) y.1 α = y.1.χ (g * h).det * dilate (y.1.n / 2 : ℕ) (F.pull g h β) α := by
  induction hf using Submodule.span_induction with
  | zero => exact .of_forall fun y => ⟨0, by simp [dilate]⟩
  | add f f' _ _ a b => exact (a.and b).mono fun y ⟨⟨β, a⟩, γ, b⟩ => ⟨β + γ, by simp [a, b, dilate, mul_add]⟩
  | smul c f _ a => exact a.mono fun y ⟨β, a⟩ => ⟨c • β, by simp [a, dilate, mul_left_comm c]⟩
  | mem f k =>
    obtain ⟨n, rfl⟩ := k
    let V := 𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ)
    let t := (Homeomorph.mulLeft g).trans (.mulRight h)
    let m : FunctionWithNebentypus F 𝒱 := ⟨n.ϰ, fun k => V g⁻¹ * n.Φ (g * k * h) * V h⁻¹, ⟨(n.cc.1.comp_continuous t.continuous).comp (V g⁻¹ * · * V h⁻¹),
      (n.cc.2.comp_homeomorph t).comp_left (g := (V g⁻¹ * · * V h⁻¹)) (by simp)⟩, fun z k => by
        have : cen N F z * g = g * cen N F z := Units.ext (Algebra.commutes (ofUnramifiedQuadraticIntegers F z) g.1)
        rw [← n.neb z (g * k * h)]; simp only [← mul_assoc, this, mul_smul_comm, smul_mul_assoc]⟩
    have e : coef 𝒱 m.Φ = LinearMap.funLeft ℂ_[p] _ (g * · * h) (coef 𝒱 n.Φ) := funext fun k => by
      simp only [coef, m, V, LinearMap.funLeft_apply, mul_inv_rev, map_mul, mul_assoc]
      rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
    filter_upwards [B.neb n, B.neb m, ev_pos] with y a b o
    refine ⟨(u s n.ϰ y.1.n y.1.χ)⁻¹ • tf F 𝒱 s y.1.χ n.Φ, fun α => ⟨(a α).trans (div_eq_inv_mul _ _), ?_⟩⟩
    rw [← e, b, boundaryVector_eq_smul_pull o n.cc m.cc g h (congrFun e), map_smul, div_eq_inv_mul]
    exact mul_left_comm _ _ _

include hS

theorem lin {σ : Type} (t : Finset σ) (z : σ → Z2 p) (f : σ → integralCoefficients₂ K 𝒱) (α) : B.A (∑ i ∈ t, z i • f i) α = ∑ i ∈ t, z i • B.A (f i) α := by
  refine (ident (F := F) (𝒱 := 𝒱) (s := s) hS (isOver (B.null _) α)
    (isOver (Submodule.sum_smul_mem _ (t := t) z fun i _ => B.null (f i)) α) ?_).trans (Finset.sum_apply ..)
  filter_upwards [B.val (∑ i ∈ t, z i • f i), t.eventually_all.2 fun i _ => B.val (f i),
    to_pos (S.of_near (val_lin isPoint_inc t z fun i => B.null (f i)))] with y a b c
  rw [a, c, show (fun k => inc ((∑ i ∈ t, z i • f i).1 k)) = ∑ i ∈ t, inc (z i) • fun k => inc ((f i).1 k) by ext; simp]
  simp +contextual [b]

theorem act {f f' : integralCoefficients₂ K 𝒱} {g h : GL (Fin N) K} (e : ∀ k, f'.1 k = f.1 (g * k * h)) (d : ‖((g * h).det : K)‖ = 1) :
    ∃ c, ∀ β, Sums c (fun α => 𝔈.mat (F.mulMat g.1 h.1) α β • B.A f α) (E.univ (Z2 p) (S.π (g * h).det)⁻¹ * B.A f' β) := by
  obtain ⟨X, c, hX, l, v⟩ := exists_op (𝔈 := 𝔈) (F.isUnit_mulMat g h) (B.null f).choose_spec
  refine ⟨c, fun β => ?_⟩
  rw [Edge.coe_univ, ident (F := F) (𝒱 := 𝒱) (s := s) hS ((Bdry.isOver_algebraMap _).mul (isOver (B.null f') β)) (isOver ⟨c, hX⟩ β)]
  · exact l β
  filter_upwards [B.val f, B.val f', to_pos ((S.of_near (v.and (val_mul isPoint_inc (B.null f')))).and S.ev_lifts),
    B.T_act (mem_span F f) g h] with y a b ⟨v, l⟩ ⟨γ, k⟩
  rw [v.1, v.2, b, funext fun α => (a α).trans (k α).1, op_dilate (F.isUnit_mulMat g h), ev_of, map_inv, Units.val_inv_eq_inv_val, l _ d]
  simp only [e, Algebra.algebraMap_self_apply]
  exact (inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _)).2 (k β).2

end Base
end ArtinSoluble.L.Vec.CoefficientExtension₂

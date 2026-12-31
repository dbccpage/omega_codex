import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.GroupRingFamiliesFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UnitCoordinate
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.GroupRingFactorisation
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G α β I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E} (hS : S.IsUniv)
  (F : Model 𝔈 K) (𝒱 : Weight N) {Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]} {f : GL (Fin N) K → ℂ_[p]} {ϰ : Ch p} {x : Pt K} {s : Bool}
open OverconvergentVectorExistence (cf)

structure Eig (ϰ : Ch p) (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) : Prop where
  fin : IsOfFinOrder ϰ
  cc : IsCc Φ
  supp : ∀ k ∉ cpt K N, Φ k = 0
  eq : ∀ z k, Φ (cen N F z * k) = (ϰ z⁻¹).1 • Φ k

def tv (s : Bool) (Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]) (n : ℕ) (a : Pole p (F.Idx N)) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : ℂ_[p] := dilate (n / 2 : ℕ) (tf F 𝒱 s χ Φ) a

structure Base where
  pr : GL (Fin N) K → (Z2 p)ˣ
  cont : Continuous pr
  eq : ∀ z k, pr (cen N F z * k) = z * pr k
  C : 𝒱.End K ℂ_[p]
  int : ∀ k ∈ cpt K N, cf 𝒱 C k ∈ W2 p
  one : ∃ k ∈ cpt K N, cf 𝒱 C k = 1
  ω : (Z2 p)ˣ → ℂ_[p]
  coefficient_central : ∀ z D k, cf 𝒱 D (cen N F z * k) = ω z * cf 𝒱 D k

theorem nonempty_base : Nonempty (Base F 𝒱) := by
  have : Nonempty (Fin N) := 𝒱.isLeast.1.nonempty
  have : Nonempty 𝒱.d := (ne_iff.1 𝒱.vec_ne).nonempty
  obtain ⟨pr, c, e⟩ := exists_continuous_center_equivariant (N := N) F
  obtain ⟨-, -, o, k⟩ := exists_subgroup_cpt (K := K) (N := N)
  obtain ⟨n, g, C, m, int, one, sp⟩ := exists_lagrange 𝒱 o k ⟨_, cen_mem F 1⟩
  rcases n with _ | n; · simpa using sp 1
  have (z : (Z2 p)ˣ) : ∃ c, Matrix.scalar _ c = TwoAux.V 𝒱 (cen N F z)⁻¹ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j =>
    Commute.span_left (R := ℂ_[p]) (by rintro _ ⟨g, -, rfl⟩; exact ((OverconvergentVectorExistence.cen_comm F z g).inv_left.map (TwoAux.V 𝒱)).symm) _
      ((𝒱.span_loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) isOpen_univ Set.univ_nonempty).ge trivial)
  choose ω h using this
  refine ⟨pr, c, e, C 0, int 0, ⟨g 0, (m 0).1, by simp [cf, one]⟩, ω, fun z D k => ?_⟩
  rw [cf, coef, mul_inv_rev, map_mul, ← h, Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal, Matrix.mul_smul, Matrix.trace_smul]; rfl

variable {F 𝒱}

theorem cen_mul_mem {z k} : cen N F z * k ∈ cpt K N ↔ k ∈ cpt K N := (OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem_cancel_left (cen_mem F z)

theorem cc_ind [Zero α] {f : GL (Fin N) K → α} (h : IsLocallyConstant f) : IsCc ((cpt K N).indicator f) :=
  let ⟨_, _, o, k⟩ := exists_subgroup_cpt (K := K) (N := N)
  ⟨(LocallyConstant.indicator ⟨f, h⟩ ⟨k.isClosed, o⟩).2, .intro k fun _ h => Set.indicator_of_notMem h _⟩

theorem coef_eq (k) : coef 𝒱 Φ k = cf 𝒱 (Φ k) k := rfl

theorem Eig.isCoef (h : Eig F 𝒱 ϰ Φ) : IsCoef 𝒱 (coef 𝒱 Φ) :=
  ⟨support_subset_iff'.2 fun k n => by rw [coef_eq, h.supp k n, OverconvergentVectorExistence.matrixCoeff_zero], Φ, h.cc, rfl⟩

def at' {ι : Type} [Fintype ι] [DecidableEq ι] (a : Pole p ι) : M p ι →L[ℂ_[p]] ℂ_[p] :=
  LinearMap.mkContinuous ⟨⟨(· a), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun α => M.norm_le_iff.1 (one_mul ‖α‖).ge a

theorem boundaryValue_eq_at_scalePole (n a χ) : tv F 𝒱 s Φ n a χ = at' (scalePole (-(2 * (n / 2 : ℕ))) a) (tf F 𝒱 s χ Φ) := rfl

theorem Eig.cont (h : Eig F 𝒱 ϰ Φ) {χ} (hχ : F.PosOn s 𝒱 χ) (n a) : Cont s (tv F 𝒱 s Φ n a) χ := by
  obtain ⟨h1, h2⟩ := tendsto_app.1 (tendsto_id (x := app s χ))
  rw [funext (boundaryValue_eq_at_scalePole n a)]
  exact ((at' _).continuous.tendsto _).comp (tendsto_finset_sum _ fun u _ => tendsto_finset_sum _ fun v _ =>
    hχ.tendsto_vectorEntries (TwoAux.cc_map h.cc (· v u) rfl) (fun g n => by_contra fun k => n (by rw [h.supp g (k ·.2)]; rfl)) h1 h2 u v)

theorem tv_congr_of_eq_on_norm_one (h : ∀ k ∉ cpt K N, Φ k = 0) {χ χ' : Kˣ →ₜ* ℂ_[p]ˣ} (e : ∀ z : Kˣ, ‖z.1‖ = 1 → χ z = χ' z) (n a) :
    tv F 𝒱 s Φ n a χ = tv F 𝒱 s Φ n a χ' := by
  have := CoefficientExtension₂.ultra K
  have w : integerWeights χ = integerWeights χ' := funext fun σ => by
    rw [integerWeights, wt_congr (((CoefficientExtension₂.isOpen_U K).eventually_mem (CoefficientExtension₂.U K).one_mem).mono fun u h => e u (Pow.norm_of_sub_one h)), integerWeights]
  have k (u v g) : Φ g v u / sm χ g.det = Φ g v u / sm χ' g.det := by
    by_cases m : g ∈ cpt K N
    · rw [show sm χ g.det = χ g.det / algHom (integerWeights χ) g.det from rfl, e _ m.2, w]; rfl
    · simp [h g m]
  simp only [tv, tf, Model.tM, w, k]

def condSwap (s : Bool) (k : α × α) : α × α := cond s k k.swap
theorem involutive_swap (s) : Involutive (condSwap (α := α) s) := fun _ => by cases s <;> rfl

def join : Pole p α × Pole p α ≃ Pole p (α ⊕ α) where
  toFun a := ⟨Sum.elim a.1.e a.2.e, Sum.rec a.1.pos a.2.pos⟩
  invFun a := (subPole .inl a, subPole .inr a)
  right_inv a := by simp [subPole]

theorem good_swap {f} (h : IsGood F 𝒱 f) : IsGood F 𝒱 fun k => f k.swap := by
  refine ⟨?_, fun k n => ?_, fun k => h.int k.swap, fun z a b => by simpa only [Prod.swap] using (h.inv z b a).symm⟩
  · replace h := h.mem
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨Φ, Φ', a, b, rfl⟩ := h; exact Submodule.subset_span ⟨Φ', Φ, b, a, by simp only [Prod.swap, mul_comm]⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ a b => exact Submodule.add_mem _ a b
    | smul c _ _ a => exact Submodule.smul_mem _ c a
  · simpa only [Set.mem_prod, Prod.swap, and_comm] using h.supp (a := k.swap) n

namespace Base
variable (B : Base F 𝒱)

theorem ω_mem (z) : B.ω z ∈ W2 p := by
  obtain ⟨k, m, e⟩ := B.one
  simpa only [B.coefficient_central, e, mul_one] using B.int (cen N F z * k) (cen_mul_mem.2 m)

theorem ω_inv (z) : B.ω z * B.ω z⁻¹ = 1 := by
  obtain ⟨k, m, e⟩ := B.one
  rw [← mul_one (B.ω z⁻¹), ← e, ← B.coefficient_central, ← B.coefficient_central, map_inv, mul_inv_cancel_left]

theorem _root_.ArtinSoluble.L.Vec.GroupRingFactorisation.norm_unit {a b : ℂ_[p]} (ha : a ∈ W2 p) (hb : b ∈ W2 p) (e : a * b = 1) : ‖a‖ = 1 :=
  (OverconvergentVectorExistence.mem_unramifiedQuadraticSubfield_and_norm_le ha).2.antisymm (by simpa [e] using norm_mul_le_of_le (le_refl ‖a‖) (OverconvergentVectorExistence.mem_unramifiedQuadraticSubfield_and_norm_le hb).2)

theorem norm_ω (z) : ‖B.ω z‖ = 1 := norm_unit (B.ω_mem _) (B.ω_mem _) (B.ω_inv z)

theorem coef_cen (h : Eig F 𝒱 ϰ Φ) (z k) : B.ω z * coef 𝒱 Φ (cen N F z⁻¹ * k) = ϰ z * coef 𝒱 Φ k := by
  rw [coef_eq, B.coefficient_central, ← mul_assoc, ω_inv, one_mul, h.eq, inv_inv, OverconvergentVectorExistence.matrixCoeff_smul, coef_eq]

def g₀ : GL (Fin N) K → ℂ_[p] := (cpt K N).indicator (cf 𝒱 B.C)
def φ (ϰ : Ch p) : GL (Fin N) K → ℂ_[p] := (cpt K N).indicator fun k => ϰ (B.pr k)⁻¹
def g (ϰ : Ch p) (k : GL (Fin N) K) : 𝒱.End K ℂ_[p] := B.φ ϰ k • B.C

theorem g₀_mem (k) : B.g₀ k ∈ W2 p := by by_cases h : k ∈ cpt K N <;> simp [g₀, h, B.int]
theorem coef_g (k) : coef 𝒱 (B.g ϰ) k = ϰ (B.pr k)⁻¹ * B.g₀ k := by
  rw [coef_eq, g, OverconvergentVectorExistence.matrixCoeff_smul]; by_cases h : k ∈ cpt K N <;> simp [g₀, h, φ]
theorem cc_φ (h : IsOfFinOrder ϰ) : IsCc (B.φ ϰ) := cc_ind (((isOfFinOrder_iff.1 h).comp_continuous B.cont.inv).comp Units.val)

theorem eig (h : IsOfFinOrder ϰ) (D) : Eig F 𝒱 ϰ fun k => B.φ ϰ k • D :=
  ⟨h, TwoAux.cc_map (B.cc_φ h) (· • D) (zero_smul _ _), fun k n => by simp [φ, n], fun z k => by
    by_cases h : k ∈ cpt K N <;> simp [φ, cen_mul_mem, h, B.eq, smul_smul, mul_comm]⟩

theorem eig_g (h : IsOfFinOrder ϰ) : Eig F 𝒱 ϰ (B.g ϰ) := B.eig h _

def two (f : GL (Fin N) K → ℂ_[p]) (k : GG K N) : ℂ_[p] := B.ω (B.pr k.2)⁻¹ * f (cen N F (B.pr k.2) * k.1) * B.g₀ k.2

theorem good (h : IsCoef 𝒱 f) (int : ∀ k, f k ∈ W2 p) (s) : IsGood F 𝒱 fun k => B.two f (condSwap s k) := by
  suffices IsGood F 𝒱 (B.two f) by cases s; exacts [good_swap this, this]
  have su : support (B.two f) ⊆ cpt K N ×ˢ cpt K N := fun k n =>
    ⟨cen_mul_mem.1 (h.1 (right_ne_zero_of_mul (left_ne_zero_of_mul n))), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul n)⟩
  refine ⟨?_, su, fun k => mul_mem (mul_mem (B.ω_mem _) (int _)) (B.g₀_mem _), fun z a b => ?_⟩
  · obtain ⟨-, Φ, cc, rfl⟩ := h
    have o := cc_ind (K := K) (N := N) (.const (1 : ℂ_[p]))
    have c : Continuous fun k : GG K N => cen N F (B.pr k.2) * k.1 :=
      ((Continuous.units_map _ (OverconvergentVectorExistence.continuous_scalar F) : Continuous (cen N F)).comp B.cont.snd').mul continuous_fst
    have ex (D : 𝒱.End K ℂ_[p]) (k) : ∑ u, ∑ v, D u v * coef 𝒱 (fun _ => .single u v 1) k = cf 𝒱 D k := by
      simp only [coef, Matrix.trace_single_mul, one_smul]; rfl
    refine (congrArg (· ∈ coef₂ K 𝒱) (funext fun k => ?_)).mpr (Submodule.sum_mem _ (t := .univ) fun u _ => Submodule.sum_mem _ (t := .univ) fun v _ =>
      mul_coef_mem (TwoAux.cc_mul (TwoAux.cc_prod o o) ((cc.1.comp_continuous c).comp (· u v))) (.single u v 1) B.C)
    by_cases m : k.1 ∈ cpt K N ∧ k.2 ∈ cpt K N
    · simp only [Finset.sum_apply, Set.indicator_of_mem, m, const_apply, one_mul, comp_apply, ← mul_assoc, ← Finset.sum_mul, ex, two, g₀]
      rw [coef_eq, B.coefficient_central, mul_left_comm, ← mul_assoc, ω_inv, one_mul]; rfl
    · rw [support_subset_iff'.1 su k m]; rcases not_and_or.1 m with m | m <;> simp [m]
  by_cases m : b ∈ cpt K N; swap; · simp [two, g₀, cen_mul_mem, m]
  simp only [two, g₀, Set.indicator_of_mem, m, cen_mul_mem, mul_right_comm _ (f _), ← B.coefficient_central, B.eq]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right, mul_comm z]

def nb (s : Bool) (f : GL (Fin N) K → ℂ_[p]) (x : Pt K) (a : Pole p (F.Idx N) × Pole p (F.Idx N)) : ℂ_[p] :=
  at' (join (condSwap s a)) (nt F 𝒱 x fun k => B.two f (condSwap s k))

theorem baseVector_sum [Fintype I] {c : I → ℂ_[p]} {g : I → GL (Fin N) K → ℂ_[p]} (e : ∀ k, f k = ∑ i, c i * g i k) (a) : B.nb s f x a = ∑ i, c i * B.nb s (g i) x a := by
  simp only [nb, ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 2; funext k
  simp only [two, e, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem nb_coef_eq_of_eig (h : Eig F 𝒱 ϰ Φ) (hx : Pos F 𝒱 x) (a) :
    B.nb s (coef 𝒱 Φ) x a = ϰ x.η₂ * fac F 𝒱 x * (tv F 𝒱 s Φ x.n a.1 x.χ * tv F 𝒱 (!s) (B.g ϰ) x.n a.2 x.χ) := by
  have key {Φ Ψ} (h : Eig F 𝒱 ϰ Φ) (k : Eig F 𝒱 ϰ Ψ) (a) : nt F 𝒱 x (fun k => coef 𝒱 Φ k.1 * coef 𝒱 Ψ k.2) a =
      ϰ x.η₂ * fac F 𝒱 x * (tv F 𝒱 true Φ x.n (subPole .inl a) x.χ * tv F 𝒱 false Ψ x.n (subPole .inr a) x.χ) := by
    have : tf F 𝒱 false x.χ (fun g => Ψ (cen N F x.η₂⁻¹ * g)) = (ϰ x.η₂).1 • tf F 𝒱 false x.χ Ψ := by
      simp only [k.eq, inv_inv, tf, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => TwoAux.tM_smul_of_isCc (hx _) (TwoAux.cc_map k.cc (· v u) rfl) _ u v
    rw [nt_apply_eq_dilate_mul_dilate hx h.cc k.cc, ← tv, ← tv]; simp only [boundaryValue_eq_at_scalePole, this, map_smul, smul_eq_mul]; ring
  have e (k) : B.two (coef 𝒱 Φ) k = coef 𝒱 Φ k.1 * coef 𝒱 (B.g ϰ) k.2 := by
    have := B.coef_cen h (B.pr k.2)⁻¹ k.1
    rw [inv_inv] at this
    rw [two, this, coef_g]; ring
  simp only [nb, e]
  cases s
  · simp only [mul_comm (coef 𝒱 Φ _), mul_comm (tv F 𝒱 false Φ _ _ _)]; exact key (B.eig_g h.fin) h (join a.swap)
  · exact key h (B.eig_g h.fin) (join a)

variable (h7 : 7 ≤ p) (h : IsCoef 𝒱 f) (int : ∀ k, f k ∈ W2 p)
include h7 h int

theorem nb_comp_mem_ov (s) {j : α → _} (hj : Injective j) : (fun x a => B.nb s f x (j a)) ∈ overconvergentVectors hS F 𝒱 α :=
  let ⟨_, h⟩ := (B.good h int s).isOverconvergentVector_of_isGood h7 hS; comp_mem_ov_of_interp h (join.injective.comp ((involutive_swap s).injective.comp hj))

theorem exists_isUnit_va_eq_nb (s) {k} (hk : ‖f k‖ = 1) : ∃ a r, Bdry.IsOver r ∧ IsUnit r ∧ ∀ᶠ x in pf F 𝒱, va 𝔈 hS r x.χ = B.nb s f x a := by
  obtain ⟨A, hA⟩ := (B.good h int s).isOverconvergentVector_of_isGood h7 hS
  obtain ⟨l, m, e⟩ := B.one
  obtain ⟨a, u⟩ := (B.good h int s).exists_isUnit h7 hS (k := condSwap s ((cen N F (B.pr l))⁻¹ * k, l)) (by simp [involutive_swap s _, two, g₀, m, e, hk, norm_ω]) hA
  obtain ⟨a, rfl⟩ := join.surjective.comp (involutive_swap s).surjective a
  obtain ⟨c, ⟨m, o⟩, -⟩ := hA.null
  exact ⟨a, _, (o _).isOver, u, eventually_inf_principal.2 ((down hS hA.val).mono fun _ h k => h k _)⟩

end Base

end ArtinSoluble.L.Vec.GroupRingFactorisation

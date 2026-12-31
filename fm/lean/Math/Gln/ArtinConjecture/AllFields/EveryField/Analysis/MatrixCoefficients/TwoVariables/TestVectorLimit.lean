import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L Filter Topology _root_.ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Cx (integ)
open _root_.ArtinAllFields.Kron (IsDist)
variable {p e : ℕ} {O B X W : Type} [CommRing O] [Ring B]

variable (p B) in
def IsPadicallyComplete : Prop := ∀ x : ℕ → B, (∀ a b, a ≤ b → (p : B) ^ a ∣ x a - x b) → ∃ y, ∀ e, (p : B) ^ e ∣ x e - y

variable (O) in
theorem mem_iff_dvd [Module O B] {b : B} : b ∈ Ideal.span {(p : O)} ^ e • (⊤ : Submodule O B) ↔ (p : B) ^ e ∣ b := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, ← Nat.cast_pow, ← Nat.cast_pow]
  simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Submodule.mem_top, true_and, dvd_def, eq_comm]

theorem isPadicallyComplete_of_isAdicComplete [Module O B] (h : IsAdicComplete (Ideal.span {(p : O)}) B) : IsPadicallyComplete p B := fun x => by
  simpa only [SModEq.sub_mem, mem_iff_dvd] using h.prec' x

theorem dvd_left {b : B} (h : (p : B) ^ e ∣ b) (a : B) : (p : B) ^ e ∣ a * b := h.elim fun c k => ⟨a * c, by rw [k, ((Nat.cast_commute p a).pow_left e).left_comm]⟩

theorem dvd_tr {d a b c : B} (h : d ∣ a - b) (k : d ∣ a - c) : d ∣ b - c := by simpa using dvd_sub k h

theorem psum_spec (c : IsPadicallyComplete p B) {x : X → B} (h : ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ x i) : ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ psum p x - ∑ i ∈ s, x i := by
  let s (e) := (eventually_cofinite.1 (h e)).toFinset
  have k (e t) (l : s e ⊆ t) : (p : B) ^ e ∣ ∑ i ∈ s e, x i - ∑ i ∈ t, x i := by
    rw [dvd_sub_comm, ← Finset.sum_sdiff_eq_sub l]; exact Finset.dvd_sum (by simp [s])
  obtain ⟨y, H⟩ := c _ fun a b l => k a (s b) (Set.Finite.toFinset_mono fun _ => mt (pow_dvd_pow _ l).trans)
  exact Classical.epsilon_spec (p := fun y => ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ y - ∑ i ∈ s, x i)
    ⟨y, fun e => (eventually_ge_atTop (s e)).mono fun t l => dvd_tr (H e) (k e t l)⟩

theorem psum_congr (c : IsPadicallyComplete p B) {x y : X → B} (hx : ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ x i) (hy : ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ y i)
    (h : ∀ i, (p : B) ^ e ∣ x i - y i) (a : X → B) : (p : B) ^ e ∣ (psum p fun i => a i * x i) - psum p fun i => a i * y i := by
  obtain ⟨s, u, v⟩ := ((psum_spec c (fun e => (hx e).mono fun i h => dvd_left h (a i)) e).and (psum_spec c (fun e => (hy e).mono fun i h => dvd_left h (a i)) e)).exists
  simpa [mul_sub] using (u.add (s.dvd_sum fun i _ => dvd_left (h i) (a i))).sub v

variable [TopologicalSpace X] {f g : X → B} {m : Set X → O}

variable (p f) in
def Step : Prop := ∀ e : ℕ, ∃ g, IsSch .univ g ∧ ∀ x, (p : B) ^ e ∣ f x - g x

theorem Step.of_near (c : HasCompactSupport f) (h : ∀ (e : ℕ) x, ∀ᶠ y in 𝓝 x, (p : B) ^ e ∣ f y - f x) : Step p f := fun e => by
  let M := Ideal.span {(p : ℤ)} ^ e • (⊤ : Submodule ℤ B)
  have k {a b} : M.mkQ a = M.mkQ b ↔ (p : B) ^ e ∣ a - b := (Submodule.Quotient.eq M).trans (mem_iff_dvd ℤ)
  have s : IsSch .univ (M.mkQ ∘ f) := ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => (h e x).mono fun _ => k.2, c.comp_left rfl, Set.subset_univ _⟩
  choose r hr using M.mkQ_surjective
  exact ⟨_, s.comp (r · - r 0) (sub_self _), fun x => k.1 (by rw [map_sub, hr, hr, sub_zero]; rfl)⟩

theorem Step.ite (h : Step p f) {c : X → Prop} [DecidablePred c] (s : IsLocallyConstant c) : Step p fun x => if c x then f x else 0 := fun e =>
  let ⟨g, k, d⟩ := h e
  ⟨fun x => if c x then g x else 0, k.of_le (by convert s.comp₂ k.1 fun c b => if c then b else 0) (by simp +contextual), fun x => by by_cases h : c x <;> simp [h, d]⟩

theorem Step.pow_dvd_padicIntegral_sub_sum (h : Step p f) (c : IsPadicallyComplete p B) (j : O →+* B) (d : IsDist .univ m) (s : IsSch .univ g) (k : ∀ x, (p : B) ^ e ∣ f x - g x) :
    (p : B) ^ e ∣ padicIntegral p (fun V => j (m V)) f - ∑ b ∈ s.finite.toFinset, j (m (g ⁻¹' {b})) * b := by
  let _ := Module.compHom B j
  have two {e : ℕ} {g g'} (s : IsSch .univ g) (s' : IsSch .univ g') (k : ∀ x, (p : B) ^ e ∣ f x - g x) (k' : ∀ x, (p : B) ^ e ∣ f x - g' x) :
      (p : B) ^ e ∣ integ m g - integ m g' := by
    rw [← integ_sub d s s', ← mem_iff_dvd O]; exact integ_mem d.empty (s.minus s') fun x => (mem_iff_dvd O).2 (dvd_tr (k x) (k' x))
  choose t st ht using h
  obtain ⟨y, H⟩ := c _ fun a b l => two (st a) (st b) (ht a) fun x => (pow_dvd_pow _ l).trans (ht b x)
  have := Classical.epsilon_spec (p := fun y => ∀ (e : ℕ) g, Loc.IsCc g → (∀ x, (p : B) ^ e ∣ f x - g x) → (p : B) ^ e ∣ y - integ m g)
    ⟨y, fun e g s k => dvd_tr (H e) (two (st e) ⟨s.1, s.2, Set.subset_univ _⟩ (ht e) k)⟩ e g ⟨s.1, s.2⟩ k
  rwa [s.integ_eq d.empty] at this

section
variable [AddCommGroup W] (q : B →+ W) (nil : ∀ b, p ^ e • q b = 0)
include nil

theorem eq_of_dvd {a b : B} (h : (p : B) ^ e ∣ a - b) : q a = q b := h.elim fun c k => by
  rw [← sub_eq_zero, ← map_sub, k, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nil]

theorem Step.isSchwartz_comp_of_step (h : Step p f) : IsSch .univ fun x => q (f x) := by
  obtain ⟨g, s, k⟩ := h e
  simpa only [eq_of_dvd q nil (k _)] using s.comp q q.map_zero

theorem Step.map_pint_eq_integ [Module O W] (h : Step p f) (c : IsPadicallyComplete p B) {j : O →+* B} (lin : ∀ a b, q (j a * b) = a • q b) (d : IsDist .univ m) :
    q (An.padicIntegral p (fun V => j (m V)) f) = integ m fun x => q (f x) := by
  obtain ⟨g, s, k⟩ := h e
  simp only [eq_of_dvd q nil (k _), eq_of_dvd q nil (h.pow_dvd_padicIntegral_sub_sum c j d s k), integ_comp d s q q.map_zero, map_sum, lin]
end

theorem isTest_of_near {N : ℕ} [Fact p.Prime] {𝔈 : Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Loc.Model 𝔈 K} [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B]
    {P : Par N} {ρ : GL (Fin N) K → B} {G : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G} {S : Vec.Site K E} (cp : IsPadicallyComplete p B) {t}
    (h : ∀ e : ℕ, ∃ t', IsTest F P ρ S t' ∧ ∀ c α, (p : B) ^ e ∣ t c α - t' c α) (sep : ∀ b : B, (∀ e : ℕ, (p : B) ^ e ∣ b) → b = 0) : IsTest F P ρ S t := by
  choose s T d using h
  have n (c) (e : ℕ) := ((T e).null c e).mono fun α => (dvd_iff_dvd_of_dvd_sub (d e c α)).2
  refine ⟨⟨n, fun g i h j c β => sub_eq_zero.1 (sep _ fun e => dvd_tr ?_ (dvd_sub_comm.1 (d e c β)))⟩,
    fun e => ((T e).cts e).imp fun U k u m c α => by simpa using ((d e (c * u) α).add (k u m c α)).sub (d e c α)⟩
  rw [← (T e).act g i h j c β, ← sub_mul, ← mul_sub]
  exact (dvd_left (psum_congr cp ((T e).null _) (n _) (fun _ => dvd_sub_comm.1 (d e _ _)) _) _).mul_right _

end ArtinAllFields.EF.An.Diag

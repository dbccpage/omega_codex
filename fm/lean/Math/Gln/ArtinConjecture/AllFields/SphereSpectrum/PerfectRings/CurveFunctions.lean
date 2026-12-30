import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.PolarParts
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.PointwiseRegularity
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [Fintype J] [DecidableEq J]
  [One 𝔞] [One 𝔟] (D : Kernel p E 𝔞 𝔟 k) {φ φ' : 𝔞 × 𝔟 → k} {a b : E} {x : 𝔞} {f g : 𝔞 → PseudoMeasure 𝔟 k}
  {U : Type} [AddCommGroup U] [TopologicalSpace U] [Tate U]
namespace Kernel

def ΘL (b a : E) : (𝔞 × 𝔟 → k) →ₗ[k] k where
  toFun := D.Θ b a
  map_add' _ _ := by unfold KernelData.Θ dif; simp only [Pi.add_apply, int_add, int_sub]; ring
  map_smul' _ _ := by unfold KernelData.Θ dif; simp only [Pi.smul_apply, smul_eq_mul, int_mul, int_sub, RingHom.id_apply]; ring

theorem Θ_eq : D.Θ b a = D.ΘL b a := rfl

def num (b a : E) (φ : 𝔞 × 𝔟 → k) (x : 𝔞) : Meas 𝔟 k := .of fun ψ => D.ΘL b a fun y => φ (y + (x, 0)) * ψ y.2

theorem num_eq (h : IsSch φ) {ψ : 𝔟 → k} (c : Continuous ψ) : D.num b a φ x ψ = D.ΘL b a fun y => φ (y + (x, 0)) * ψ y.2 :=
  of_apply (isMeas_mul _ (h.move _) continuous_snd) c

theorem _root_.ArtinAllFields.SphereSpectrum.PerfectRings.IsSch.snd (h : IsSch φ) (x) : IsSch fun l => φ (x, l) := h.comp (x, ·) Prod.snd
theorem _root_.ArtinAllFields.SphereSpectrum.PerfectRings.IsSch.eventually_periodic_of_schwartz (h : IsSch φ) : ∀ᶠ t in 𝓝 0, Periodic φ (0, t) := ((Continuous.prodMk_right 0).tendsto 0).eventually h.per

theorem fn_spec (h : IsSch φ) (q : Periodic φ (0, a • 1)) : ps (D.num b a φ x) = τ k (a • 1) * D.fn b φ x := by
  have q (x l) : φ (x, l + a • 1) = φ (x, l) := by simpa using q (x, l)
  rw [fn, kr, mul_add, mul_add, ← D.pol_spec ((h.dif _).snd x) (by simp [dif, q]), ← ps.commutes, τ, ← map_mul, ← map_mul, ← map_add, ← map_add]
  congr 1; ext ψ c
  have d : Continuous (dif (a • 1) ψ) := by unfold dif; fun_prop
  rw [D.num_eq h c, ← Θ_eq, KernelData.Θ, Meas.add_apply, Meas.add_apply, dif_apply c, dif_apply c, D.katz_eq ((h.dif _).move _) d, D.bern_eq ((h.dif _).snd x) c,
    Meas.algebraMap_apply d, ← int_mul', add_right_comm]
  refine congrArg₂ _ (congrArg₂ _ (congrArg _ (funext fun ⟨y, l⟩ => ?_)) (congrArg _ (funext fun l => ?_))) (congrArg _ (funext fun y => ?_)) <;>
    simp only [dif, Prod.mk_add_mk, add_zero, q]
  · rw [add_right_comm y]; ring
  · rw [zero_add, zero_add, add_comm x]; ring
  · ring

theorem fn_lin (c : k) (h : IsSch φ) (g : IsSch φ') : D.fn b (c • φ + φ') = c • D.fn b φ + D.fn b φ' := funext fun x => by
  have s := (h.smul c).add g
  obtain ⟨a, a0, q, r, t⟩ := exists_rat E (h.eventually_periodic_of_schwartz.and (g.eventually_periodic_of_schwartz.and s.eventually_periodic_of_schwartz))
  refine (D.line𝔟.wild k a0).isUnit.mul_left_cancel ?_
  rw [Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm, ← D.fn_spec h q, ← D.fn_spec g r, ← D.fn_spec s t, ← map_smul, ← map_add]; congr 1; ext
  meas [D.num_eq, add_mul, mul_assoc]

theorem fn_zero : D.fn b 0 = 0 := by simpa using D.fn_lin (b := b) 1 .zero .zero

theorem fn_move (t) : D.fn b φ (x + t) = D.fn b (fun y => φ (y + (t, 0))) x := by
  simp only [fn, kr, dif, add_assoc, Prod.mk_add_mk, add_zero, add_comm t]

theorem fn_swap (a b : E) (h : IsSch φ) : D.fn a (dif (b • 1, 0) φ) = D.fn b (dif (a • 1, 0) φ) := funext fun x => by
  unfold fn; congr 2
  · ext y; simp only [dif]; rw [add_right_comm y]; ring
  · have := D.trα.swap a b (h.comp (fun y => (y + x, 0)) (·.1 - x))
    unfold dif at this; simpa [dif, add_right_comm _ x] using this

theorem fn_const (h : IsSch φ) (z : dif (b • 1, 0) φ = 0) : D.fn b φ = algebraMap k _ (D.α b fun y => φ (y, 0)) := funext fun x => by
  have : D.kr 0 x = 0 := by simpa [fn, int_zero, (dif_eq_zero (φ := (0 : 𝔞 × 𝔟 → k))).2 fun _ => rfl] using congrFun (D.fn_zero (b := b)) x
  rw [fn, z, this, zero_add, D.trα.inv D.line𝔞 (h.comp (·, 0) Prod.fst) fun y => by simpa using dif_eq_zero.1 z (y, 0)]; rfl

theorem fn_twist (h : IsSch φ) (χ c) : PseudoMeasure.twist χ c (D.fn b φ x) = D.fn b (fun y => φ y * χ y.2) x := by
  have s := h.mul c.snd'
  obtain ⟨a, a0, q, r, t⟩ := exists_rat E (h.eventually_periodic_of_schwartz.and (s.eventually_periodic_of_schwartz.and (char_per c)))
  refine (D.line𝔟.wild k a0).isUnit.mul_left_cancel ?_
  rw [← D.fn_spec s r, ← twist_τ c t, ← map_mul, ← D.fn_spec h q, PseudoMeasure.twist_ps]; congr 1; ext ψ _
  meas [D.num_eq, mul_assoc, mul_comm (ψ _)]

theorem fn_scal {γ : E} (ne : γ ≠ 0) : ∃ c : k, ∀ {j j' : 𝔟 →ₜ+ U} (s : Split j) (s' : Split j'), (∀ y, j' y = j (γ • y)) → ∀ b φ x, IsSch φ →
    PseudoMeasure.map s' (D.fn b φ (γ • x)) = c • PseudoMeasure.map s (D.fn (γ⁻¹ * b) (fun y => φ (γ • y.1, γ⁻¹ • y.2)) x) := (D.scal γ ne).imp fun c e j j' s s' hj b φ x h => by
  have g := h.comp (fun y : 𝔞 × 𝔟 => (γ • y.1, γ⁻¹ • y.2)) (fun y => (γ⁻¹ • y.1, γ • y.2)) (by simp [ne])
  obtain ⟨a, a0, q⟩ := exists_rat E h.eventually_periodic_of_schwartz
  refine ((D.line𝔟.wild k a0).isUnit.map (PseudoMeasure.map s')).mul_left_cancel ?_
  rw [← map_mul, ← D.fn_spec h q, PseudoMeasure.map_τ, hj, ← PseudoMeasure.map_τ s, mul_smul_comm, ← map_mul, smul_smul,
    ← D.fn_spec g fun y => by simpa [mul_smul, ne] using q (γ • y.1, γ⁻¹ • y.2), PseudoMeasure.map_ps, PseudoMeasure.map_ps, ← map_smul]
  congr 1; ext ψ _; meas [D.num_eq h, D.num_eq g]
  simpa [Θ_eq, ne, hj, Prod.add_def] using e b a _ ((g.move (x, 0)).mul (ψ := fun y => ψ (j y.2)) (by fun_prop))

variable {Φ : (𝔞 × 𝔟) × 𝔞 × 𝔟 → k} {j j' : 𝔟 →ₜ+ U} {x' : 𝔞} {a' : E}

variable (Φ a b a' j j' x x') in
def dbl : Meas U k := .of fun ψ => D.ΘL 1 a fun y => D.ΘL b a' fun z => Φ (y + (x, 0), z + (x', 0)) * ψ (j' z.2 + j y.2)

theorem dbl_eq (h : IsSch Φ) {ψ : U → k} (c : Continuous ψ) :
    D.dbl a b x Φ j j' x' a' ψ = D.ΘL 1 a fun y => D.ΘL b a' fun z => Φ (y + (x, 0), z + (x', 0)) * ψ (j' z.2 + j y.2) :=
  of_apply (isMeas_mul (D.ΘL 1 a ∘ₗ .pi fun y => D.ΘL b a' ∘ₗ .funLeft k k (Prod.mk y)) (h.move ((x, 0), x', 0)) (f := fun y => j' y.2.2 + j y.1.2) (by fun_prop)) c

theorem dbl_sum {ι : Type} (h : IsSch Φ) (s : Finset ι) (f g : ι → 𝔞 × 𝔟 → k) (t : ∀ i, IsSch (f i) ∧ IsSch (g i)) (e : ∀ y z, Φ (y, z) = ∑ i ∈ s, f i y * g i z) :
    D.dbl a b x Φ j j' x' a' = ∑ i ∈ s, Meas.map j (D.num 1 a (f i) x) * Meas.map j' (D.num b a' (g i) x') := by
  ext ψ c; meas [D.dbl_eq h, e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.num_eq (t i).1 (by cts)]; meas [D.num_eq (t i).2, mul_assoc]

theorem fay_identity_measure (h : IsSch Φ) (j j' : 𝔟 →ₜ+ U) : ∃ Φ₁ Φ₂, IsSch Φ₁ ∧ IsSch Φ₂ ∧ ∀ᶠ t : 𝔟 in 𝓝 0, ∀ a : E, t = a • 1 → ∀ (a' : E) x x',
    δ k ((j + j') (a' • 1)) * D.dbl a 1 x (dif ((0, a' • 1), 0, a' • 1) (dif ((1, 0), -1, 0) Φ)) j j' x' a +
      (δ k ((j + j') (a' • 1)) - 1) * D.dbl a 1 x (dif ((1, 0), -1, 0) Φ) j j' x' a =
    (δ k (j' t) - 1) * D.dbl a 1 x Φ₁ j (j + j') (x + x') a' + (δ k (j t) - 1) * D.dbl a' (-1) (x + x') Φ₂ (j + j') j' x' a := by
  have s₁ := (h.dif ((1, 0), 0)).comp (fun y : (𝔞 × 𝔟) × 𝔞 × 𝔟 => ((y.1.1, y.1.2 + y.2.2), y.2.1 - y.1.1, y.2.2)) fun y => ((y.1.1, y.1.2 - y.2.2), y.2.1 + y.1.1, y.2.2)
  have s₂ := (h.dif (0, 1, 0)).comp (fun y : (𝔞 × 𝔟) × 𝔞 × 𝔟 => ((y.1.1 - y.2.1, y.1.2), y.2.1, y.1.2 + y.2.2)) fun y => ((y.1.1 + y.2.1, y.1.2), y.2.1, y.2.2 - y.1.2)
  refine ⟨_, _, s₁, s₂, ?_⟩
  filter_upwards [(Continuous.tendsto (f := fun t : 𝔟 => (((0, t), 0) : (𝔞 × 𝔟) × 𝔞 × 𝔟)) (by fun_prop) 0).eventually h.per,
    (Continuous.tendsto (f := fun t : 𝔟 => ((0, 0, t) : (𝔞 × 𝔟) × 𝔞 × 𝔟)) (by fun_prop) 0).eventually h.per]
  rintro _ q r a rfl a' x x'
  have q (x l z) : Φ ((x, l + a • 1), z) = Φ ((x, l), z) := by simpa using q ((x, l), z)
  have r (x l z) : Φ (z, x, l + a • 1) = Φ (z, x, l) := by simpa using r (z, x, l)
  ext ψ c
  have d (t) : Continuous (dif t ψ) := by unfold dif; fun_prop
  have := D.fay_identity a a a' _ ((h.move ((x, 0), x', 0)).mul (ψ := fun y => ψ (j' y.2.2 + j y.1.2)) (by fun_prop))
  simp only [Θ_eq] at this
  simp only [Meas.add_apply, dif_apply c]
  rw [Meas.mul_apply c, δ_apply (by cts), D.dbl_eq ((h.dif _).dif _) (by fun_prop), D.dbl_eq (h.dif _) (d _), D.dbl_eq s₁ (d _), D.dbl_eq s₂ (d _), ← int_add]
  have e (y) : (j + j') y = j y + j' y := rfl
  refine .trans ?_ (this.trans (congrArg₂ _ ?_ ?_)) <;> refine congrArg _ (funext fun ⟨y, l⟩ => ?_) <;> (try rw [← int_add]) <;>
    refine congrArg _ (funext fun ⟨z, m⟩ => ?_) <;> simp only [dif, Prod.mk_add_mk, add_zero, q, r, e, map_add] <;> abel_nf <;> ring

def fns : Submodule k (𝔞 → PseudoMeasure 𝔟 k) where
  carrier := D.fn 1 '' {φ | IsSch φ}
  zero_mem' := ⟨0, IsSch.zero, D.fn_zero⟩
  add_mem' := by rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, g, rfl⟩; exact ⟨_, IsSch.add h g, by simpa using D.fn_lin (b := 1) 1 h g⟩
  smul_mem' := by rintro c _ ⟨φ, h, rfl⟩; exact ⟨_, IsSch.smul h c, by simpa [fn_zero] using D.fn_lin (b := 1) c h .zero⟩

include D in
theorem exists_dif (h : IsSch φ) : ∃ ψ, IsSch ψ ∧ dif ((1 : E) • 1, 0) ψ = φ := h.exists_dif (Wild.comap (.fst 𝔞 𝔟) (D.line𝔞.wild k one_ne_zero))

theorem fn_mem_curveFunctions (b) (h : IsSch φ) : D.fn b φ ∈ D.fns := by
  obtain ⟨ψ, s, rfl⟩ := D.exists_dif h
  exact ⟨_, s.dif _, D.fn_swap 1 b s⟩

include D in
theorem exists_dif₂ (h : IsSch Φ) : ∃ Ψ, IsSch Ψ ∧ dif ((1, 0), -1, 0) Ψ = Φ :=
  h.exists_dif (Wild.comap (.fst _ _) (Wild.comap (.fst 𝔞 𝔟) (by simpa using D.line𝔞.wild k one_ne_zero)))

theorem mul_mem_curveFunctions : f ∈ D.fns → g ∈ D.fns → f * g ∈ D.fns := by
  rintro ⟨φ, h, rfl⟩ hg
  have s₀ : Split (.id 𝔟) := ⟨.id 𝔟, fun _ => rfl⟩
  have s : Split (-.id 𝔟) := ⟨-.id 𝔟, neg_neg⟩
  have n (y : 𝔟) : (-ContinuousAddMonoidHom.id 𝔟) y = -y := rfl
  have i₀ (m : Meas 𝔟 k) : Meas.map (.id 𝔟) m = m := by ext; meas []
  have i : PseudoMeasure.map (k := k) s₀ = .id k _ := PseudoMeasure.hom_ext (by simp [i₀])
  have nn : (PseudoMeasure.map (k := k) s).comp (PseudoMeasure.map s) = .id k _ := PseudoMeasure.hom_ext fun m => by simp; congr 1; ext; meas [n]
  have neg {g} : g ∈ D.fns → conj (PseudoMeasure.map s) (-·) g ∈ D.fns := by
    rintro ⟨φ, h, rfl⟩
    obtain ⟨c, e⟩ := D.fn_scal (U := 𝔟) (γ := -1) (by simp)
    convert D.fns.smul_mem c (D.fn_mem_curveFunctions (-1) (IsSch.comp h (fun y : 𝔞 × 𝔟 => (-y.1, -y.2)) (-·))) using 1
    ext x; simpa [i] using e s₀ s (by simp [n]) 1 φ x h
  obtain ⟨φ', h', e'⟩ := neg hg
  have e' (x) : PseudoMeasure.map s (D.fn 1 φ' (-x)) = g x := by rw [e', conj_apply, neg_neg]; exact DFunLike.congr_fun nn _
  obtain ⟨Ψ, t', e⟩ := (IsSch.prod h h').exists_dif (u := ((0, (1 : E) • 1), 0, (1 : E) • 1)) (Wild.comap (.fst _ _) (Wild.comap (.snd 𝔞 𝔟) (D.line𝔟.wild k one_ne_zero)))
  obtain ⟨Φ, t, rfl⟩ := D.exists_dif₂ t'
  obtain ⟨Φ₁, Φ₂, t₁, t₂, fay_identity⟩ := D.fay_identity_measure t (.id 𝔟) (-.id 𝔟)
  obtain ⟨s₁, f₁, g₁, h₁, e₁⟩ := t₁.sep
  obtain ⟨s₂, f₂, g₂, h₂, e₂⟩ := t₂.sep
  obtain ⟨a, a0, fay_identity, q, q', q₁, q₂⟩ := exists_rat E (fay_identity.and ((IsSch.eventually_periodic_of_schwartz h).and ((IsSch.eventually_periodic_of_schwartz h').and
    ((s₁.eventually_all.2 fun i _ => (h₁ i).1.eventually_periodic_of_schwartz).and (s₂.eventually_all.2 fun i _ => (h₂ i).2.eventually_periodic_of_schwartz)))))
  have z (m : Meas 𝔟 k) : Meas.map (0 : 𝔟 →ₜ+ 𝔟) m = algebraMap k _ (mass m) := by
    ext ψ c; rw [Meas.map_apply c, Meas.algebraMap_apply c, mass_apply, ← int_mul']; simp
  have u := (D.line𝔟.wild k a0).isUnit
  convert add_mem (D.fns.sum_mem fun i (_ : i ∈ s₁) => D.fns.smul_mem (mass (D.num 1 1 (g₁ i) 0)) (D.fn_mem_curveFunctions 1 (h₁ i).1))
    (D.fns.sum_mem fun i (_ : i ∈ s₂) => D.fns.smul_mem (mass (D.num 1 1 (f₂ i) 0)) (neg (D.fn_mem_curveFunctions (-1) (h₂ i).2))) using 1
  refine funext fun x => (u.mul (u.map (PseudoMeasure.map s))).mul_left_cancel (.trans ?_ ((congrArg ps (fay_identity a rfl 1 x (-x))).trans ?_))
  · rw [e, D.dbl_sum (IsSch.prod h h') {()} (fun _ => φ) (fun _ => φ') (fun _ => ⟨h, h'⟩) (by simp), add_neg_cancel]
    simp [i₀, ← PseudoMeasure.map_ps s, D.fn_spec h q, D.fn_spec h' q', e', -PseudoMeasure.map_ps]; ring
  · simp only [D.dbl_sum t₁ _ _ _ h₁ e₁, D.dbl_sum t₂ _ _ _ h₂ e₂, add_neg_cancel, z, i₀, map_add, map_mul, map_sum, Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum,
      ← τ.eq_1, AlgHom.commutes, Pi.smul_apply, conj_apply]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i m => ?_) (Finset.sum_congr rfl fun i m => ?_)
    · rw [D.fn_spec (h₁ i).1 (q₁ i m), PseudoMeasure.map_τ, Algebra.smul_def]; ring
    · rw [← PseudoMeasure.map_ps s, D.fn_spec (h₂ i).2 (q₂ i m), map_mul, PseudoMeasure.map_τ, Algebra.smul_def, show ContinuousAddMonoidHom.id 𝔟 (a • 1) = a • 1 from rfl]; ring

theorem one_mem_curveFunctions : 1 ∈ D.fns := by
  obtain ⟨φ, s, q, n⟩ := D.trα.ne_at D.line𝔞 one_ne_zero
  obtain ⟨L, c, -⟩ := D.line𝔟.lattice
  have t := s.prod (isSch_cs c 0)
  have := D.fns.smul_mem (D.α 1 φ)⁻¹ (D.fn_mem_curveFunctions 1 t)
  rw [D.fn_const t (dif_eq_zero.2 fun y => by simp only [Prod.fst_add, Prod.snd_add, q _, add_zero])] at this
  simpa [cs, Algebra.algebraMap_eq_smul_one, n] using this

theorem mem_curve : f ∈ D.curve ↔ ∃ φ, IsSch φ ∧ D.fn 1 φ = f :=
  SetLike.ext_iff.1 (Algebra.adjoin_eq (D.fns.toSubalgebra D.one_mem_curveFunctions fun _ _ => D.mul_mem_curveFunctions)) f

theorem fn_mem (b) (h : IsSch φ) : D.fn b φ ∈ D.curve := D.mem_curve.2 (D.fn_mem_curveFunctions b h)

theorem addition {X : Type} {j₃} (s : Split j) (s' : Split j') (s₃ : Split j₃) (e₃ : j₃ = j + j') (v w : X → 𝔞) (M : Submodule k (X → PseudoMeasure U k))
    (le : ∀ f ∈ D.curve, ∀ g ∈ D.curve, conj (PseudoMeasure.map s) v f * conj (PseudoMeasure.map s₃) (v + w) g ∈ M ∧ conj (PseudoMeasure.map s') w f * conj (PseudoMeasure.map s₃) (v + w) g ∈ M)
    (hf : f ∈ D.curve) (hg : g ∈ D.curve) : conj (PseudoMeasure.map s) v f * conj (PseudoMeasure.map s') w g ∈ M := by
  obtain ⟨φ, h, rfl⟩ := D.mem_curve.1 hf
  obtain ⟨φ', h', rfl⟩ := D.mem_curve.1 hg
  obtain ⟨Φ, t, e⟩ := D.exists_dif₂ (h.prod h')
  obtain ⟨Φ₁, Φ₂, t₁, t₂, fay_identity⟩ := D.fay_identity_measure t j j'
  obtain ⟨s₁, f₁, g₁, h₁, e₁⟩ := t₁.sep
  obtain ⟨s₂, f₂, g₂, h₂, e₂⟩ := t₂.sep
  obtain ⟨a, a0, fay_identity, q, q', q₁, q₂⟩ := exists_rat E (fay_identity.and (h.eventually_periodic_of_schwartz.and (h'.eventually_periodic_of_schwartz.and
    ((s₁.eventually_all.2 fun i _ => (h₁ i).1.eventually_periodic_of_schwartz.and (h₁ i).2.eventually_periodic_of_schwartz).and (s₂.eventually_all.2 fun i _ => (h₂ i).1.eventually_periodic_of_schwartz.and (h₂ i).2.eventually_periodic_of_schwartz)))))
  rw [← e₃, e] at fay_identity
  have u := (D.line𝔟.wild k a0).isUnit
  convert add_mem (M.sum_mem fun i (_ : i ∈ s₁) => (le _ (D.fn_mem 1 (h₁ i).1) _ (D.fn_mem 1 (h₁ i).2)).1)
    (M.sum_mem fun i (_ : i ∈ s₂) => (le _ (D.fn_mem (-1) (h₂ i).2) _ (D.fn_mem 1 (h₂ i).1)).2) using 1
  refine funext fun x => (((u.map (PseudoMeasure.map s)).mul (u.map (PseudoMeasure.map s'))).mul (u.map (PseudoMeasure.map s₃))).mul_left_cancel (.trans ?_ ((congrArg ps (fay_identity a rfl a (v x) (w x))).trans ?_))
  · rw [dif_eq_zero.2 (by exact fun y => congrArg₂ (· * ·) (q y.1) (q' y.2)), D.dbl_sum (h.prod h') {()} (fun _ => φ) (fun _ => φ') (fun _ => ⟨h, h'⟩) (by simp),
      D.dbl_sum .zero ∅ (fun _ : Unit => φ) (fun _ => φ') (fun _ => ⟨h, h'⟩) (by simp)]
    simp only [Finset.sum_empty, mul_zero, zero_add, Finset.sum_singleton, map_mul, ← PseudoMeasure.map_ps s, ← PseudoMeasure.map_ps s', D.fn_spec h q, D.fn_spec h' q', ← τ.eq_1, PseudoMeasure.map_τ, Pi.mul_apply, conj_apply]
    ring
  · simp only [D.dbl_sum t₁ _ _ _ h₁ e₁, D.dbl_sum t₂ _ _ _ h₂ e₂, map_add, map_mul, map_sum, Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum,
      ← τ.eq_1, Pi.mul_apply, conj_apply, ← PseudoMeasure.map_ps s, ← PseudoMeasure.map_ps s', ← PseudoMeasure.map_ps s₃]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i m => ?_) (Finset.sum_congr rfl fun i m => ?_)
    · simp only [D.fn_spec (h₁ i).1 (q₁ i m).1, D.fn_spec (h₁ i).2 (q₁ i m).2, map_mul, PseudoMeasure.map_τ]; ring
    · simp only [D.fn_spec (h₂ i).1 (q₂ i m).1, D.fn_spec (h₂ i).2 (q₂ i m).2, map_mul, PseudoMeasure.map_τ]; ring

theorem fn_pol (b φ x) : D.fn b φ x - D.pol (fun l => dif (b • 1, 0) φ (x, l)) ∈ reg 𝔟 k := by
  rw [fn, kr, add_right_comm, add_sub_cancel_right]; exact add_mem (ps_mem _) (Subalgebra.algebraMap_mem _ _)

theorem curve_bdd (hf : f ∈ D.curve) : f ∈ Bdd 𝔟 𝔞 k := by
  obtain ⟨φ, h, rfl⟩ := D.mem_curve.1 hf
  obtain ⟨a, a0, q⟩ := exists_rat E h.eventually_periodic_of_schwartz
  refine ⟨_, τ_mem _, (D.line𝔟.wild k a0).isUnit, (((Continuous.prodMk_left 0).tendsto 0).eventually h.per).mono fun t r x => ?_,
    _, IsCompact.image h.2 continuous_snd, fun x => ⟨_, fun ψ c z => ?_, D.fn_spec h q⟩⟩
  · simp only [fn_move, r _]
  · rw [D.num_eq h c]
    exact (congrArg _ (funext fun y => mul_eq_zero_of_ne_zero_imp_eq_zero fun n => z _ ⟨_, subset_tsupport _ n, add_zero y.2⟩)).trans (int_zero _)

theorem curve_pole (hf : f ∈ D.curve) : ∀ᶠ t in 𝓝 0, ∀ x, τ k t * f x ∈ reg 𝔟 k := by
  obtain ⟨φ, h, rfl⟩ := D.mem_curve.1 hf
  have s := h.dif ((1 : E) • 1, 0)
  obtain ⟨L, -, q⟩ := exists_small s.eventually_periodic_of_schwartz
  filter_upwards [L.mem_nhds_zero] with t m x
  convert add_mem (mul_mem (τ_mem t) (D.fn_pol 1 φ x)) (D.τ_pol (s.snd x) (fun t m l => by simpa using q t m (x, l)) m) using 1; ring

theorem curve_far (hf : f ∈ D.curve) : ∃ K : OpenAddSubgroup 𝔞, IsCompact (K : Set 𝔞) ∧ ∀ x ∉ K, f x ∈ reg 𝔟 k := by
  obtain ⟨φ, h, rfl⟩ := D.mem_curve.1 hf
  refine (Tate.large _ (IsCompact.image (h.dif ((1 : E) • 1, 0)).2 continuous_fst)).imp fun K c => ⟨c.1, fun x n => ?_⟩
  have z (l) : dif ((1 : E) • 1, 0) φ (x, l) = 0 := image_eq_zero_of_notMem_tsupport fun m => n (c.2 ⟨_, m, rfl⟩)
  simpa only [z, pol_zero, sub_zero] using D.fn_pol 1 φ x

theorem liouville (hf : f ∈ D.curve) (r : ∀ x, f x ∈ reg 𝔟 k) : ∃ c, f = algebraMap k _ c := by
  obtain ⟨φ, h, rfl⟩ := D.mem_curve.1 hf
  exact ⟨_, D.fn_const h (funext fun y => D.eq_zero_of_pol ((h.dif _).snd y.1) (by simpa using sub_mem (r y.1) (D.fn_pol 1 φ y.1)) y.2)⟩

theorem exists_curve (q : IsPer g) (h : ∀ x, g x ∈ pole 𝔟 k) {K : OpenAddSubgroup 𝔞} (c : IsCompact (K : Set 𝔞)) (r : ∀ x ∉ K, g x ∈ reg 𝔟 k) :
    ∃ f ∈ D.curve, ∀ x, g x - f x ∈ reg 𝔟 k := by
  choose! ψ s e using fun g => D.exists_pol (g := g)
  have fin : (g '' K).Finite := let _ : TopologicalSpace (PseudoMeasure 𝔟 k) := ⊥; have := discreteTopology_bot (PseudoMeasure 𝔟 k); (c.image q.const.continuous).finite_of_discrete
  have := fin.fintype
  obtain ⟨φ, t, d⟩ := D.exists_dif (IsSch.sum .univ fun a : g '' K =>
    ((isSch_cs c 0).mul (q.const.comp fun b => if a.1 = b then (1 : k) else 0).continuous).prod (s a (by obtain ⟨_, x, -, rfl⟩ := a; exact h x)))
  refine ⟨_, D.fn_mem 1 t, fun x => ?_⟩
  have := D.fn_pol 1 φ x
  rw [d] at this
  by_cases m : x ∈ K
  · have i (a : g '' K) : a.1 = g x ↔ a = ⟨g x, x, m, rfl⟩ := Subtype.ext_iff.symm (b := a.1 = (⟨g x, x, m, rfl⟩ : g '' K).1)
    simpa [cs_zero m, i] using sub_mem (e _ (h x)) this
  · simpa [cs, m] using sub_mem (r x m) this

theorem curve_perfect [PerfectRing k p] (h : g ^ p ∈ D.curve) : g ∈ D.curve := by
  obtain ⟨K, c, r⟩ := D.curve_far h
  obtain ⟨f, m, r⟩ := D.exists_curve (per_perfect p E (Bdd.per (D.curve_bdd h))) (fun x => pole_perfect p E ((D.curve_pole h).mono fun _ h => h x)) c
    fun x n => reg_perfect p E (r x n)
  obtain ⟨c, e⟩ := D.liouville (sub_mem h (pow_mem m p)) fun x => by simpa [sub_pow_char] using pow_mem (r x) p
  obtain ⟨c, rfl⟩ := surjective_frobenius k p c
  have : g - f = algebraMap k _ c := funext fun x => (PseudoMeasure.perfect 𝔟 k p E).1.1 (by simpa [sub_pow_char, frobenius_def] using congrFun e x)
  rw [sub_eq_iff_eq_add.1 this]; exact add_mem (Subalgebra.algebraMap_mem _ _) m

end Kernel
end ArtinAllFields.SphereSpectrum.PerfectRings

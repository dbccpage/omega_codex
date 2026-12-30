import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Defs
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorCompletion
import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.Chart

noncomputable section
namespace ArthurParameters.Carrier
open RamanujanBound Variety MvPowerSeries

namespace Germs
variable {σ R : Type} [CommRing R] {n : ℕ} {f u : MvPowerSeries σ R}

def small (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | n ≤ f.order}
  zero_mem' := by simp
  add_mem' a b := (le_min a b).trans min_order_le_add
  smul_mem' _ _ h := (le_add_left h).trans le_order_mul

theorem mem_small : f ∈ small n ↔ n ≤ f.order := .rfl
theorem mem_small_one : f ∈ small 1 ↔ constantCoeff f = 0 := one_le_order_iff_constCoeff_eq_zero
theorem small_anti {m : ℕ} (l : m ≤ n) (h : f ∈ small n) : f ∈ small m := mem_small.2 ((Nat.cast_le.2 l).trans (mem_small.1 h))
theorem mem_small_iff : f ∈ small n ↔ ∀ α : σ →₀ ℕ, α.degree < n → coeff α f = 0 :=
  ⟨fun h _ l => coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le h), nat_le_order⟩
theorem pow_mem_small (h : constantCoeff f = 0) (n : ℕ) : f ^ n ∈ small n := le_order_pow_of_constantCoeff_eq_zero n h

theorem exists_polynomial {k : Type} [Field k] {p d : ℕ} [hp : Fact p.Prime] [CharP k p] {y : Fin d → MvPowerSeries (Fin d) k}
    (b : Formal.IsPBasis p y) (φ : MvPowerSeries (Fin d) k) (n : ℕ) : ∃ f ∈ Algebra.adjoin k (.range y), φ - f ∈ small n := by
  obtain ⟨q, h⟩ := b.exists_polynomial (k := k) ⟨constantCoeff, fun _ => rfl⟩ n φ
  refine ⟨_, ?_, Ideal.span_le.2 ?_ h⟩
  · exact Algebra.adjoin_le (Set.range_subset_iff.2 fun i => sub_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (algebraMap_mem ..))
      ((Algebra.adjoin_range_eq_range_aeval k _).ge ⟨q, rfl⟩)
  · rintro _ ⟨f, z, rfl⟩
    exact small_anti (Nat.lt_pow_self hp.out.one_lt).le (pow_mem_small z _)

end Germs

namespace Germ
open Germs
variable {k : Type} [Field k] {X : Variety k} {d n : ℕ} (γ : Germ X d) {g : X.G} {a : X.A} {s : X.Form} {φ : MvPowerSeries (Fin d) k}

instance : IsDomain (MvPowerSeries (Fin d) k) := NoZeroDivisors.to_isDomain _

theorem mem_pt (h : a ∈ X.deg g) : a ∈ γ.pt.ideal ↔ constantCoeff (γ.eval a) = 0 := γ.coords.mem_pt h
theorem isUnit_iff (h : a ∈ X.deg g) : IsUnit (γ.eval a) ↔ a ∉ γ.pt.ideal := by
  rw [γ.mem_pt h, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
variable {γ} in
theorem isUnit (h : s.val ∉ γ.pt.ideal) : IsUnit (γ.eval s.val) := (γ.isUnit_iff s.mem).2 h

theorem eval_mem_small (h : a ∈ γ.pt.ideal ^ n) : γ.eval a ∈ small n := by
  induction n generalizing a with
  | zero => simp [mem_small]
  | succ n ih =>
    rw [pow_succ] at h
    exact (Ideal.mul_le (K := (small (n + 1)).comap γ.eval)).2 (fun a ha b hb => mem_small.2 <| (add_le_add (mem_small.1 (ih ha))
      (mem_small.1 (mem_small_one.2 (γ.coords.mem_zeros.1 (le_refl γ.pt.ideal) b hb)))).trans (by rw [map_mul]; exact le_order_mul)) h

def chart (s : X.Form) : Subalgebra k (MvPowerSeries (Fin d) k) where
  carrier := {φ | ∃ n : ℕ, ∃ a ∈ X.deg (n • s.deg), γ.eval s.val ^ n * φ = γ.eval a}
  mul_mem' := fun ⟨m, a, ha, e⟩ ⟨n, b, hb, e'⟩ => ⟨m + n, _, X.mul_mem ha hb (add_smul ..).symm, by rw [map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨m, a, ha, e⟩ ⟨n, b, hb, e'⟩ => ⟨m + n, _, add_mem (X.mul_mem ha (X.pow_mem s.mem n) (add_smul ..).symm)
    (X.mul_mem (X.pow_mem s.mem m) hb (add_smul ..).symm), by simp only [map_add, map_mul, map_pow, ← e, ← e']; ring⟩
  algebraMap_mem' c := ⟨0, algebraMap k _ c, by simpa using SetLike.algebraMap_mem_graded X.deg c, by simp⟩

structure IsEtale : Prop where
  smooth {x : X.Point} : x ≤ γ.pt → Algebra.IsSmoothAt k x.ideal
  dim_eq : X.dim = d
  near {g : X.G} {a : X.A} {n : ℕ} : a ∈ X.deg g → γ.eval a ∈ small n → a ∈ γ.pt.near (γ.pt.ideal ^ n)
  flat {J : Ideal X.A} [X.Homog J] {a : X.Form} : γ.eval a.val ∈ J.map γ.eval → a.val ∈ γ.pt.near J

variable {γ}

theorem eventually_chart (h : φ ∈ γ.chart s) : ∀ᶠ n : ℕ in .atTop, ∃ a ∈ X.deg (n • s.deg), γ.eval s.val ^ n * φ = γ.eval a := by
  obtain ⟨m, a, ha, e⟩ := h
  refine (Filter.eventually_ge_atTop m).mono fun n l => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_, X.mul_mem ha (X.pow_mem s.mem n) (add_smul ..).symm, by rw [map_mul, map_pow, ← e]; ring⟩

variable (h : s.val ∉ γ.pt.ideal)

def expand : s.Chart →ₐ[k] MvPowerSeries (Fin d) k := (IsLocalization.Away.liftAlgHom s.val (isUnit h)).comp s.Chart.val

theorem expand_frac (ha : a ∈ X.deg (n • s.deg)) : γ.eval s.val ^ n * expand h (s.frac n a) = γ.eval a := by
  simpa [expand, mul_comm] using congrArg (IsLocalization.Away.liftAlgHom s.val (isUnit h)) (s.frac_spec ha)

theorem associated_frac (ha : a ∈ X.deg (n • s.deg)) : Associated (expand h (s.frac n a)) (γ.eval a) :=
  expand_frac h ha ▸ associated_unit_mul_right _ _ ((isUnit h).pow n)

theorem range_expand : (expand h).range = γ.chart s := by
  refine le_antisymm ?_ fun φ ⟨n, a, ha, e⟩ => ⟨s.frac n a, ((isUnit h).pow n).mul_left_cancel ((expand_frac h ha).trans e.symm)⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac f
  exact ⟨n, a, ha, expand_frac h ha⟩

theorem expand_injective (inj : ∀ a : X.Form, γ.eval a.val = 0 → a.val = 0) : Function.Injective (expand h) :=
  (injective_iff_map_eq_zero _).2 fun f e => by
    obtain ⟨n, a, ha, rfl⟩ := s.exists_frac f
    rw [show a = 0 from inj ⟨_, a, ha⟩ ((associated_frac h ha).eq_zero_iff.1 e), map_zero]

def chartEquiv (inj : ∀ a : X.Form, γ.eval a.val = 0 → a.val = 0) : s.Chart ≃ₐ[k] γ.chart s :=
  (AlgEquiv.ofInjective _ (expand_injective h inj)).trans (Subalgebra.equivOfEq _ _ (range_expand h))

variable [X.Projective] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

include h in
theorem exists_coordinates (irr : s.val ∈ X.irr) : ∃ y : Fin d → MvPowerSeries (Fin d) k, (∀ i, y i ∈ γ.chart s) ∧ Formal.IsPBasis p y := by
  let L : MvPowerSeries (Fin d) k →ₗ[k] Fin d → k := .pi fun j => coeff (.single j 1)
  have top : (γ.chart s).toSubmodule.map L = ⊤ := by
    by_contra ne
    obtain ⟨v, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
    have z := γ.immersion (fun i => v fun j => if i = j then 1 else 0) fun a z => by
      obtain ⟨n, b, hb, nb⟩ := γ.pt.exists_nsmul_mem_cone (Ideal.le_radical irr) h (-a.deg)
      have m : b * a.val ∈ X.deg (n • s.deg) := X.mul_mem hb a.mem
      obtain ⟨u, e⟩ : Associated (γ.eval a.val) (expand h (s.frac n (b * a.val))) := .symm <| (associated_frac h m).trans <| by
        rw [map_mul]; exact associated_unit_mul_left _ _ ((γ.isUnit_iff hb).2 nb)
      have : v (L (γ.eval a.val * u)) = 0 := le ⟨_, (range_expand h).le ⟨_, e.symm⟩, rfl⟩
      rw [show L (γ.eval a.val * u) = constantCoeff u.1 • L (γ.eval a.val) by
        ext j; simp [L, coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, z, mul_comm],
        map_smul, smul_eq_zero_iff_right (u.isUnit.map _).ne_zero, v.pi_apply_eq_sum_univ] at this
      simpa [L, mul_comm] using this
    exact ne (LinearMap.ext fun x => by rw [v.pi_apply_eq_sum_univ]; simp [funext_iff.1 z])
  choose y m e using fun i => top.ge (x := (1 : Matrix (Fin d) (Fin d) k) i) trivial
  refine ⟨y, m, Formal.isPBasis_iff_linearDet.2 ?_⟩
  rw [Formal.linearDet, show (Matrix.of fun i j => (y i).coeff (.single j 1)) = 1 from funext e]
  simp

include p in
variable (γ) in
theorem dense (g : X.G) (φ : MvPowerSeries (Fin d) k) (n : ℕ) :
    ∃ s : X.Form, s.val ∉ γ.pt.ideal ∧ ∃ a ∈ X.deg (g + s.deg), γ.eval s.val * φ - γ.eval a ∈ small n := by
  obtain ⟨s, irr, h⟩ := γ.pt.exists_form
  obtain ⟨y, m, b⟩ := exists_coordinates h p irr
  obtain ⟨l, ⟨t, ht, nt⟩, u, hu, nu⟩ := γ.pt.exists_add_mem_cone g
  obtain ⟨ψ, e⟩ := ((γ.isUnit_iff hu).2 nu).dvd (a := γ.eval t * φ)
  obtain ⟨f, hf, z⟩ := exists_polynomial b ψ n
  obtain ⟨j, a, ha, e'⟩ := Algebra.adjoin_le (S := γ.chart s) (Set.range_subset_iff.2 m) hf
  refine ⟨⟨l, t, ht⟩ * s ^ j, γ.pt.isPrime.mul_notMem nt (mt (γ.pt.isPrime.mem_of_pow_mem j) h), _, X.mul_mem hu ha (add_assoc ..), ?_⟩
  convert Ideal.mul_mem_left _ (γ.eval u * γ.eval s.val ^ j) z using 1
  simp only [Form.val_mul, Form.val_pow, map_mul, map_pow, ← e']
  linear_combination γ.eval s.val ^ j * e

omit [PerfectField k] in
theorem exists_function (irr : s.val ∈ X.irr) (ha : a ∈ X.deg g) : ∃ f, Associated (expand h f) (γ.eval a) ∧
    ∀ J, (a ∈ J → f ∈ s.chartIdeal J) ∧ ∀ t, IsUnit (expand h t) → t * f ∈ s.chartIdeal J → a ∈ γ.pt.near J := by
  obtain ⟨j, u, hu, nu⟩ := γ.pt.exists_nsmul_mem_cone (Ideal.le_radical irr) h (-g)
  have m : u * a ∈ X.deg (j • s.deg) := X.mul_mem hu ha
  refine ⟨s.frac j (u * a), (associated_frac h m).trans ?_, fun J =>
    ⟨fun z => (s.frac_mem_chartIdeal m).2 ⟨0, J.mul_mem_left _ (J.mul_mem_left _ z)⟩, fun t unit z => ?_⟩⟩
  · rw [map_mul]; exact associated_unit_mul_left _ _ ((γ.isUnit_iff hu).2 nu)
  obtain ⟨l, t, ht, rfl⟩ := s.exists_frac t
  rw [s.frac_mul ht, s.frac_mem_chartIdeal (X.mul_mem ht m (add_smul ..).symm)] at z
  obtain ⟨i, e⟩ := z
  exact Point.near_of_smul (s := ⟨_, u, hu⟩) nu (Point.near_of_smul (s := ⟨_, t, ht⟩) ((γ.isUnit_iff ht).1 ((associated_frac h ht).isUnit unit))
    ⟨s ^ i, mt (γ.pt.isPrime.mem_of_pow_mem i) h, e⟩)

omit [PerfectField k] [X.Projective] in
theorem comap_le : (IsLocalRing.maximalIdeal _).comap (expand h) ≤ s.chartIdeal γ.pt.ideal := fun f z => by
  obtain ⟨i, a, ha, rfl⟩ := s.exists_frac f
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, (associated_frac h ha).isUnit_iff, γ.isUnit_iff ha, not_not] at z
  exact (s.frac_mem_chartIdeal ha).2 ⟨0, Ideal.mul_mem_left _ _ z⟩

theorem isTaylor (irr : s.val ∈ X.irr) {y : Fin d → s.Chart} (b : Formal.IsPBasis p y) : Formal.IsTaylor (expand h) := b.isTaylor fun φ n => by
  obtain ⟨y, m, b⟩ := exists_coordinates h p irr
  obtain ⟨f, hf, z⟩ := exists_polynomial b φ n
  obtain ⟨f, rfl⟩ := (range_expand h).ge (Algebra.adjoin_le (S := γ.chart s) (Set.range_subset_iff.2 m) hf)
  exact ⟨f, sub_mem_comm_iff.1 (Formal.mem_maximalIdeal_pow.2 (mem_small_iff.1 z))⟩

include h in
theorem isEtale_of_pBasis [X.Integral] (c : s.IsChart) {y : Fin d → s.Chart} (b : Formal.IsPBasis p y) : γ.IsEtale where
  smooth {x} l := c.smooth_iff.1 ⟨b.formallySmooth k, inferInstance⟩ x fun m => h (l m)
  dim_eq := c.dim_eq (p := p) (y := y) h b
  near {g a n} ha z := by
    obtain ⟨f, e, near⟩ := exists_function h c.mem_irr ha
    refine (near _).2 1 (by simp) ?_
    rw [one_mul, Formal.Example.chartIdeal_pow c]
    have := (isTaylor h p c.mem_irr b).mem_pow (f := f) (N := n) (Formal.mem_maximalIdeal_pow.2 (mem_small_iff.1 (Ideal.mem_of_dvd _ e.symm.dvd z)))
    exact Ideal.pow_right_mono (comap_le h) n this
  flat {J _ a} z := by
    obtain ⟨f, e, near⟩ := exists_function h c.mem_irr a.mem
    have le : J.map γ.eval ≤ (s.chartIdeal J).map (expand h) := Ideal.map_le_iff_le_comap.2 <| le_of_forms fun a m =>
      (exists_function h c.mem_irr a.mem).elim fun f e => Ideal.mem_comap.2 (Ideal.mem_of_dvd _ e.1.dvd (Ideal.mem_map_of_mem _ ((e.2 J).1 m)))
    obtain ⟨t, n, m⟩ := (isTaylor h p c.mem_irr b).exists_mul_mem (f := f) (J := s.chartIdeal J) fun _ => Ideal.mem_sup_left (Ideal.mem_of_dvd _ e.symm.dvd (le z))
    exact (near J).2 t (isUnit_iff_constantCoeff.2 n.isUnit) m

end Germ
end ArthurParameters.Carrier

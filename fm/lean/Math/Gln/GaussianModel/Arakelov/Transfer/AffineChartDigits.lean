import Gln.GaussianModel.Arakelov.Transfer.EisensteinDigitBound
import Gln.GaussianModel.Arakelov.Digits.AdmissiblePolynomials
import Gln.GaussianModel.Varieties.Jets.Reduced
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Primes
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Transfer
open RamanujanBound RamanujanBound.Variety GaussianVarieties
open MvPolynomial hiding funext funext_iff
open Function (Surjective Injective)
open Fintype (card)
variable {S : Blocks} {g : S.ι → ℤ} {f : S.Poly Qbar}

def blockDegree₃ (k : S.ι) : (S.Var →₀ ℕ) →+ ℕ := ⟨⟨fun m => ∑ j, m ⟨k, j⟩, by simp⟩, by simp [Finset.sum_add_distrib]⟩

theorem affineChart_bdeg_apply (k m) : blockDegree₃ (S := S) k m = ∑ j, m ⟨k, j⟩ := rfl

theorem mem_forms : f ∈ S.forms Qbar g ↔ ∀ m ∈ f.support, ∀ k, blockDegree₃ k m = g k := forall_congr' fun m => by
  simp [funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sigma, Pi.single_apply, affineChart_bdeg_apply]

theorem monomial_mem_forms {m} (c) (h : ∀ k, blockDegree₃ k m = g k) : monomial m c ∈ S.forms Qbar g := mem_forms.2 fun _ e => Finset.mem_singleton.1 (support_monomial_subset e) ▸ h

theorem forms_le {Y} (h : ∀ m, (∀ k, blockDegree₃ k m = g k) → monomial m 1 ∈ Y) : S.forms Qbar g ≤ Y := fun f m =>
  f.as_sum ▸ sum_mem fun n e => by simpa [smul_monomial] using Y.smul_mem (f.coeff n) (h n (mem_forms.1 m n e))

theorem trdeg_chart_quotient_eq_dim {k : Type} [Field k] {X : Variety k} [X.Projective] {s : X.Form} (h : s.IsAffine) (x) : Dim.td k (s.Chart ⧸ (h.primes x).asIdeal) = x.1.dim := by
  induction e : x.1.dim generalizing x with
  | zero => exact Dim.td_quotient_of_isMax k _ (h.primes.isMax_apply.2 fun _ l => Point.dim_eq_zero.1 e l)
  | succ n ih =>
    obtain ⟨z, l, max, m⟩ := Point.exists_isMax_notMem x.2
    obtain ⟨y, c, l⟩ := Point.exists_covBy (l.lt_of_ne (by rintro rfl; simp [Point.dim_eq_zero.2 max] at e))
    rw [Dim.td_quotient_of_covBy k (h.primes x) (h.primes ⟨y, fun e => m (l e)⟩) ((apply_covBy_apply_iff h.primes).2 ⟨c.1, fun _ l => c.2 l⟩), ih _ (by simpa [e] using (Point.dim_covBy c).symm)]

variable (S) in
structure Affine where
  {A : Type}
  [ring : CommRing A]
  [algebra : Algebra Qbar A]
  map : S.Poly Qbar →ₐ[Qbar] A
  onto : Surjective map
  reduced : IsReduced A
  pure : ∀ p ∈ minimalPrimes A, Algebra.trdeg Qbar (A ⧸ p) = S.dim
  one (k) : map (X ⟨k, 0⟩) = 1
  regular (v z) : map (X v) * z = 0 → z = 0
  kills : S.ideal Qbar ≤ RingHom.ker map
  ker : ∀ g, ∀ f ∈ S.forms Qbar g, map f = 0 → f ∈ S.ideal Qbar

attribute [instance] Affine.ring Affine.algebra

theorem nonempty_affine (V : Variety Qbar) [e : Embedded V S] : Nonempty (Affine S) := by
  have := Jets.reduced V
  let t (k) : V.Form := { deg := _, val := _, mem := (e.system k).mem 0 }
  let s : V.Form := { deg := e.unit 1, val := Jets.mon e 0 1, mem := by simpa [Blocks.axes, Jets.mon] using! e.reduce_mem (S.axes_mem Qbar 1 0) }
  have dvd (k) : (t k).val ∣ s.val := by simpa [s, Jets.mon] using Finset.dvd_prod_of_mem (t · |>.val) (Finset.mem_univ k)
  have unit (k) := isUnit_of_dvd_unit (map_dvd _ (dvd k)) s.isUnit_away
  have chart : s.IsChart := ⟨e.irr_eq ▸ Ideal.prod_mem_prod fun k _ => Ideal.subset_span ⟨0, (pow_one _).symm⟩, e.degree.surjective.forall.2 fun g => by
    obtain ⟨n, h⟩ := (Filter.eventually_all.2 fun k => Filter.eventually_ge_atTop (g k).natAbs).exists
    refine ⟨n, _, Set.mem_of_subset_of_mem (Eq.le ?_) (e.reduce_mem (S.axes_mem Qbar (fun k => (g k + n).toNat) 0)), 2 * n, ?_⟩
    · simp only [s, Embedded.unit, ← map_nsmul, ← map_add]; congr 3; ext k; have := h k; simp; omega
    · simp only [Blocks.axes, s, Jets.mon, map_prod, map_pow, ← Finset.prod_pow, ← pow_mul]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun k _ => pow_dvd_pow _ (by have := h k; simp; omega)⟩
  let φ : S.Poly Qbar →ₐ[Qbar] s.Chart := aeval fun v => (t v.1).ratioIn s.Away (e.reduce (X v))
  have var (v : S.Var) : (φ (X v)).1 * algebraMap V.A _ (t v.1).val = algebraMap V.A _ (e.reduce (X v)) := by
    rw [aeval_X]; exact Form.ratioIn_spec (unit _) ((e.system v.1).mem v.2)
  have key {g f} (m : f ∈ S.forms Qbar g) : (φ f).1 * ∏ k, algebraMap V.A _ (t k).val ^ (g k).toNat = algebraMap V.A _ (e.reduce f) := by
    rw [f.as_sum]; simp only [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n h => ?_
    simp only [← mem_forms.1 m n h, Int.toNat_natCast, affineChart_bdeg_apply]
    simp [monomial_eq, ← var, Fintype.prod_sigma, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc, ← IsScalarTower.algebraMap_apply]
  have inj := IsLocalization.injective s.Away (Submonoid.powers_le.2 (Jets.mon_regular (X := V) 0 1))
  have := s.finiteType_chart
  refine ⟨φ, fun z => ?_, isReduced_of_injective s.Chart.val Subtype.val_injective, fun p m => ?_, fun k => (aeval_X ..).trans (Form.ratioIn_self (unit k)), fun v z h => ?_, ?_,
    fun g f m z => e.reduce_eq_zero.1 (inj (by simp [← key m, z]))⟩
  · obtain ⟨n, a, m, rfl⟩ := s.exists_frac z
    obtain ⟨f, h, rfl⟩ := (e.deg_eq (n • 1)).le (map_nsmul e.degree n 1 ▸ m)
    exact ⟨f, (s.eq_frac_iff m).2 (.trans (by simp only [Pi.smul_apply, Pi.one_apply, nsmul_one, Int.toNat_natCast, Finset.prod_pow, ← map_prod]; congr 3; simp [s, Jets.mon, t]) (key h))⟩
  · have := m.1.1
    obtain ⟨x, h⟩ := chart.isAffine.primes.surjective ⟨p, this⟩
    have d := trdeg_chart_quotient_eq_dim chart.isAffine x
    have min : IsMin x := chart.isAffine.primes.isMin_apply.1 (h ▸ PrimeSpectrum.isMin_iff.2 m)
    rw [h, e.smooth.2 _ fun y l => min (b := ⟨y, fun m => x.2 (l m)⟩) l] at d
    exact (Dim.trdeg_eq ..).trans (congrArg _ d)
  · have reg : e.reduce (X v) ∈ nonZeroDivisors V.A := by
      have := Jets.mon_regular (X := V) (Pi.single v.1 v.2) 1
      rw [Jets.mon, Fintype.prod_eq_mul_prod_compl v.1] at this
      simpa using! (mul_mem_nonZeroDivisors.1 this).1
    refine Subtype.ext ((IsLocalization.nonZeroDivisors_le_comap (.powers s.val) s.Away reg).1 _ ?_)
    rw [← var, mul_right_comm, ← Subalgebra.coe_mul, h]; simp
  · refine Ideal.span_le.2 (Set.iUnion_subset fun k => Set.image_subset_iff.2 fun f m => Subtype.ext ?_)
    obtain ⟨n, h⟩ := (S.factor k).homogeneous m
    refine (IsUnit.prod_univ_iff.2 fun k => (unit k).pow _).mul_left_eq_zero.1 ((key (S.aeval_mem_forms h)).trans ?_)
    rw [e.reduce_eq_zero.2 (Ideal.subset_span (Set.mem_iUnion.2 ⟨k, f, m, rfl⟩)), map_zero]

instance : Nonempty (Affine S) := nonempty_affine (S.var Qbar)

variable {A B T I ι : Type} [CommRing A] [CommRing B] [CommRing T] [Fintype ι] {u : I → ℕ}

theorem exists_coefs [Algebra B T] [IsNoetherianRing B] (φ : A →+* T) {n : ι → T} {t : T} (h : ∀ a, t * φ a ∈ Submodule.span B (.range n)) {a : I → A} (d : Digits u a) :
    ∃ b : ι → I → B, (∀ j, Digits u (b j)) ∧ ∀ i, ∑ j, b j i • n j = t * φ (a i) := by
  classical
  obtain ⟨r, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 ((Submodule.fg_span (R := B) (Set.finite_range n)).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 h)))
  have mem {x} := Submodule.mem_span_range_iff_exists_fun B (v := g) (x := x)
  have gen (p) := e.le (Submodule.subset_span ⟨p, rfl⟩)
  choose M hM using fun a p => mem.1 (e.ge ((Submodule.span_le (p := (Submodule.span B (.range (t * φ ·))).comap (.mulRight B (φ a)))).2
    (Set.range_subset_iff.2 fun b => Submodule.subset_span ⟨b * a, by simp [mul_assoc]⟩) (gen p)))
  obtain ⟨S, c, fin, few, cost⟩ := d.cost
  let S' := ⋃ s ∈ S, Set.range (M s).uncurry
  let W (x : T) (c : ℕ) := ∃ (b : Fin r → B) (k : Fin r → ℕ), (∀ q, HasGeneratedWeightLeCost S' (b q) (k q)) ∧ ∑ q, k q ≤ c ∧ ∑ q, b q • g q = x
  have le {x c c'} : W x c → c ≤ c' → W x c' := fun ⟨b, k, h, l, e⟩ l' => ⟨b, k, h, l.trans l', e⟩
  have all {a c} (h : HasGeneratedWeightLeCost S a c) (p) : W (g p * φ a) (c ^ (r + 1)) := by
    induction h generalizing p with
    | zero => exact ⟨0, 0, fun _ => .zero, by simp⟩
    | one => exact ⟨(if · = p then 1 else 0), (if · = p then 1 else 0), fun _ => by dsimp only; split_ifs; exacts [.one, .zero], by simp⟩
    | mem m => exact ⟨_, _, fun q => .mem (Set.mem_biUnion m ⟨(p, q), rfl⟩), by simp [pow_succ, Nat.lt_two_pow_self.le], hM _ p⟩
    | neg _ h => obtain ⟨b, k, h, l, e⟩ := h p; exact ⟨_, k, (h · |>.neg), l, by simp [e]⟩
    | add _ _ x y =>
      obtain ⟨⟨b, k, h, l, e⟩, b', k', h', l', e'⟩ := And.intro (x p) (y p)
      exact ⟨_, _, fun q => (h q).add (h' q), by grw [Finset.sum_add_distrib, l, l', pow_add_pow_le] <;> simp, by simp [add_smul, Finset.sum_add_distrib, e, e', mul_add]⟩
    | mul _ _ x y =>
      obtain ⟨b, k, h, l, e⟩ := x p
      choose b' k' h' l' e' using y
      refine ⟨_, _, fun q => HasGeneratedWeightLeCost.sum (s := .univ) fun p _ => (h p).mul (h' p q), ?_, ?_⟩
      · grw [Finset.sum_comm, mul_pow, ← l, Finset.sum_mul]; gcongr with p; grw [← Finset.mul_sum, l']
      · simp only [map_mul, ← mul_assoc, ← e, Finset.sum_mul, smul_mul_assoc, ← e', Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
    | le _ l h => exact le (h p) (by gcongr)
  choose b k hb l eq using fun i => all (cost i)
  obtain ⟨x, hx⟩ := mem.1 (e.ge (Submodule.subset_span ⟨1, rfl⟩))
  choose y hy using fun p => (Submodule.mem_span_range_iff_exists_fun B).1 (Submodule.span_le.2 (Set.range_subset_iff.2 h) (gen p))
  refine ⟨fun j i => ∑ p, ∑ q, x p * b i p q * y q j, fun j => .finset_sum fun p _ => .finset_sum fun q _ => ((Digits.const _).mul
    (.cost_digits_of_hasFewDigits (fin.biUnion fun _ _ => Set.finite_range _) (few.pow _) fun i => (hb i p q).le ((Finset.single_le_sum (by simp) (by simp)).trans (l i p)))).mul (.const _), fun i => ?_⟩
  simp only [map_one, mul_one] at hx
  simp only [← hx, Finset.sum_mul, smul_mul_assoc, ← eq]
  simp only [← hy, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm_cycle.symm

theorem exists_degree {σ : Type} {f : I → MvPolynomial σ A} (h : Digits u f) : ∃ C, ∀ i, (f i).totalDegree ≤ C * (u i + 1) :=
  h.degree.imp fun _ h i => Finset.sup_le fun m e => h ⟨i, m, e⟩

namespace Chart
variable {k σ : Type} [Field k] [Fintype σ] [DecidableEq σ] [Algebra k A] (c : Chart k σ A)

theorem exists_coords {h} (le : ∀ a, h * c.map a ∈ c.fibre.order) {a : I → A} (d : Digits u a) :
    ∃ p : _ → I → _, (∀ j, Digits u (p j)) ∧ ∀ i, c.fibre.frame (p · i) = h * c.map (a i) := by
  let := (plain (k := k) (σ := σ) (ν := c.ν)).toAlgebra
  simp only [Fibre.frame_apply]
  exact exists_coefs (B := MvPolynomial σ k) c.map.toRingHom (n := fun j : Fin _ => c.fibre.y ^ j.1)
    (fun a => (Submodule.mem_span_range_iff_exists_fun _).2 ((le a).imp fun _ => (Fibre.frame_apply ..).symm.trans)) d

theorem exists_preimage [IsNoetherianRing A] {z} (le : ∀ f ∈ c.fibre.order, z * f ∈ c.map.range) :
    ∃ a : Fin (card c.ν) × (σ →₀ ℕ) → A, Digits (·.2.degree) a ∧ ∀ p, c.map (a p) = z * c.fibre.frame (Pi.single p.1 (monomial p.2 1)) := by
  let := c.map.toAlgebra
  obtain ⟨b, d, e⟩ := exists_coefs (B := A) c.fibre.order.val.toRingHom (n := fun _ : Unit => 1) (t := z)
    (fun f => (le f f.2).elim fun a e => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => a, by simpa [Algebra.smul_def] using! e⟩)
    (((Digits.monomial (m := Prod.snd) .refl (.const 1)).map (plain.codRestrict _ c.fibre.plain_mem)).mul
      (.finite (fun j : Fin (card c.ν) => ⟨_, c.fibre.pow_mem j⟩) Prod.fst))
  exact ⟨_, d (), fun p => by simpa [Algebra.smul_def, Fibre.frame_single] using! e p⟩

end Chart
end Arakelov.Transfer

import Gln.GaussianModel.Corollaries.Primes.ExplicitFormula
import Gln.GaussianModel.Corollaries.Primes.EulerProducts
import Gln.GaussianModel.Corollaries.Primes.HigherDegreePrimes

namespace ModelCorollaries.Primes

open GaussianFoundations Filter LanglandsGroupTheory LanglandsGroupTheory.Forms Matrix ModelCorollaries.Statement
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.SlidingFunctions.Consequences (Continues factorsOver)
open Maass.Legs (primesAbove eventually_primesAbove)
open Automorphic (IsChar)
open Automorphic.Curve (real_mem)
open SteinbergRankThree.Full.Input (Mean)
open Complex (I exp)

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z}
  {Λ : Labels K E} {n : ℕ} {α : Place E → Multiset ℂ} {Fr : Place E → Λ.group}

theorem mean_fixed {G : Type} [Group G] [TopologicalSpace G] (ρ : Rep G n) : Mean (fun g => (ρ g).1.trace) (fixed fun g => (ρ g).1) := by
  have : {x | ∀ g, (ρ g).1 *ᵥ x = x} = SteinbergRankThree.Full.Input.fixed (mat ρ) := Set.ext fun _ => (SteinbergRankThree.Full.Input.mem_fixed (ρ := mat ρ)).symm
  have mean := SteinbergRankThree.Full.Input.mean_trace (ρ := mat ρ) (mat_inv ρ)
  rw [fixed, this, Set.finrank, Submodule.span_eq]
  simpa only [mat_apply] using mean

variable (Λ) in
theorem exists_choice : ∃ Fr : Place E → Λ.group, (∀ᶠ v in cofinite, Λ.IsFrob v (Fr v)) ∧ ∀ v, Z.pos (Fr v) = Real.log (pnorm v) := by
  have (v : Place E) : ∃ u : Λ.group, ((∃ w, Λ.IsFrob v w) → Λ.IsFrob v u) ∧ Z.pos u = Real.log (pnorm v) := by
    obtain ⟨u, f⟩ | no := em (∃ w, Λ.IsFrob v w)
    exacts [⟨u, fun _ => f, f.pos⟩, ⟨⟨_, real_mem Λ.isOpen (Real.log (pnorm v))⟩, fun h => (no h).elim, Z.pos_real _⟩]
  choose Fr h pos using this
  exact ⟨Fr, Λ.eventually_exists.mono fun v => h v, pos⟩

theorem roots_eq {ρ : Rep Λ.group n} (h : Corresponds Λ ρ α) (fr : ∀ᶠ v in cofinite, Λ.IsFrob v (Fr v)) :
    ∀ᶠ v in cofinite, (ρ (Fr v)).1.charpoly.roots = α v := (h.and fr).mono fun _ h => h.1.2 _ h.2

variable (fr : ∀ᶠ v in cofinite, Λ.IsFrob v (Fr v))

include fr

theorem obeys_of_flow (ρ : Rep Λ.group n) (flow : ∀ t, ρ ⟨_, real_mem Λ.isOpen t⟩ = 1) (τ : ℝ) :
    Obeys (if τ = 0 then fixed fun g => (ρ g).1 else 0) fun v => (ρ (Fr v)).1.charpoly.roots.map (· * (v.asIdeal.absNorm : ℂ) ^ (τ * I)) := by
  obtain ⟨α, h⟩ := exists_corresponds ρ
  obtain ⟨a, z, o, e⟩ := exists_formula h flow (mean_fixed ρ)
  have bound v : ∀ z ∈ (ρ (Fr v)).1.charpoly.roots, ‖z‖ ≤ 1 := fun _ k => ((isSpectrum_iff.2 ⟨n, ρ, rfl⟩).norm_eq k).le
  have : Continues (factorsOver .univ α) (Module.finrank ℚ E * n) (fixed fun g => (ρ g).1) z := ⟨a, o, (Integers.eventually_prime e).mono fun p e prime s l => by
    rw [(e prime).2 s l, ← finprod_mem_coe_finset]
    exact finprod_mem_congr (Set.ext fun v => Maass.Legs.mem_primesAbove.trans (by simp)) fun v _ => congrFun (factor_eq α v) s⟩
  obtain ⟨F, f, -⟩ := (this.change (good' := .univ) ((roots_eq h fr).mono fun _ e => ⟨.rfl, e.symm⟩)).exists_isLFunction fun v _ => ⟨(card_roots _).le, bound v⟩
  exact obeys_twist f bound τ

theorem obeys_of_char (pos : ∀ v, Z.pos (Fr v) = Real.log (pnorm v)) {f : Λ.group → ℂ} (c : IsChar n f) :
    ∃ α m, Obeys m α ∧ Mean f m ∧ ∀ v (j : ℕ), f (Fr v ^ j) = powerSum (α v) j := by
  refine Automorphic.Curve.char_induction (P := fun _ f => ∃ α m, Obeys m α ∧ Mean f m ∧ ∀ v (j : ℕ), f (Fr v ^ j) = powerSum (α v) j) c
    ⟨_, 0, obeys_zero, by simpa using! SteinbergRankThree.Full.Input.mean_const 0, fun _ _ => rfl⟩
    (fun _ _ ⟨_, _, a, m, e⟩ ⟨_, _, b, m', e'⟩ => ⟨_, _, a.add b, by simpa using m.add m', by simp [e, e', powerSum_add]⟩) fun {d} ρ cont inv irr => ?_
  obtain ⟨τ, e⟩ := Automorphic.Curve.exists_frequency Λ.isOpen ρ cont inv irr
  let q : Λ.group →* Λ.group := (Z.phase.comp Λ.group.subtype).codRestrict _ fun g => mul_mem (real_mem Λ.isOpen _) g.2
  have twist g : ρ g = exp (τ * Z.pos g * I) • ρ (q g) := by
    rw [← smul_one_mul, ← e, ← map_mul]; exact congrArg ρ (Subtype.ext (Z.real_mul_phase g).symm)
  let σ : Rep Λ.group (d + 1) := ⟨(ρ.comp q).codRestrict _ fun g => mem_unitaryGroup_iff.2 (by simp [← inv, ← map_mul]),
    (cont.comp ((Z.continuous_phase.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  have flow t : σ ⟨_, real_mem Λ.isOpen t⟩ = 1 :=
    Subtype.ext ((congrArg ρ (Subtype.ext (show Z.phase (Z.real t) = 1 by simp [Z.phase_apply, Z.real_neg]))).trans ρ.map_one)
  replace twist g : (ρ g).trace = (σ g).1.trace * exp (τ * Z.pos g * I) := by rw [twist, trace_smul]; exact mul_comm ..
  refine ⟨_, _, obeys_of_flow fr σ flow τ, ?_, fun v j => ?_⟩
  · split_ifs with zero
    · simpa [twist, zero] using mean_fixed σ
    have half : ρ ⟨_, real_mem Λ.isOpen (Real.pi / τ)⟩ = -1 := by simp [e, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 zero)]
    exact ⟨Fin 2, .univ, fun _ => 2⁻¹, ![1, ⟨_, real_mem Λ.isOpen (Real.pi / τ)⟩], by simp, by simp [half]⟩
  dsimp only
  rw [twist, powerSum_mul]
  refine congrArg₂ _ (Forms.trace_pow (mat σ) _ j) ?_
  rw [Subgroup.coe_pow, (isChar_exp Z τ).map_pow, pos, show v.asIdeal.absNorm = pnorm v from rfl,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (Ideles.one_lt_pnorm v).ne_bot), Complex.natCast_log]
  congr 2; ring

omit fr

theorem exists_bound {ρ : Rep Λ.group n} (h : Corresponds Λ ρ α) : ∃ B, ∀ p, ∑ v ∈ primesAbove E p, ‖(α v).sum‖ ≤ B := by
  refine (IsBoundedUnder.bddAbove_range_of_cofinite (f := fun p => ∑ v ∈ primesAbove E p, ‖(α v).sum‖)
    ⟨Λ.group.index * n, eventually_map.2 ?_⟩).imp fun _ h p => h ⟨p, rfl⟩
  filter_upwards [Λ.cycles, eventually_primesAbove.2 h] with p cycles h
  obtain ⟨g, bij, -⟩ := cycles _ (isFrobenius_frob K p)
  rw [Subgroup.index, ← Nat.card_eq_of_bijective _ bij, Nat.card_sigma, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  refine Finset.sum_le_sum fun v _ => .trans ?_ (le_mul_of_one_le_left n.cast_nonneg (by simpa using! primeDegree_pos v.1))
  obtain ⟨⟨u, f⟩, e⟩ := h v v.2
  rw [← e u f, ← trace_eq_sum_roots_charpoly]; exact (isChar_mat ρ).norm_le u

theorem _root_.ModelCorollaries.Statement.Corresponds.half_plane {ρ : Rep Λ.group n} (h : Corresponds Λ ρ α) {S : Finset (Place E)}
    (good : ∀ v ∉ S, ∀ z ∈ α v, ‖z‖ ≤ 1) : ∃ f, InHalfPlane S α f ∧ meromorphicOrderAt f 1 = (-fixed fun u => (ρ u).1 : ℤ) := by
  obtain ⟨Fr, fr, pos⟩ := exists_choice Λ
  obtain ⟨β, m, obeys, mean, e⟩ := obeys_of_char fr pos (isChar_mat ρ)
  obtain rfl : m = _ := Nat.cast_injective (mean.unique (mean_fixed ρ))
  exact obeys.inHalfPlane ((roots_eq h fr).mono fun v => (Motives.Arithmetic.eq_of_power_sums fun j =>
    (e v j).symm.trans (Forms.trace_pow (mat ρ) _ j)).trans) good

theorem _root_.ModelCorollaries.Statement.Corresponds.hasSharpMean {ρ : Rep Λ.group n} (h : Corresponds Λ ρ α) (flow : ∀ (u : Λ.group) (t : ℝ), u = Z.real t → ρ u = 1) :
    HasSharpMean (fun v => (α v).sum) (fixed fun u => (ρ u).1) :=
  have ⟨_, _, o, e⟩ := exists_formula h (fun t => flow _ t rfl) (mean_fixed ρ)
  have ⟨_, le⟩ := exists_bound h
  hasSharpMean_of_formula o le (e.mono fun _ => And.left)

end ModelCorollaries.Primes

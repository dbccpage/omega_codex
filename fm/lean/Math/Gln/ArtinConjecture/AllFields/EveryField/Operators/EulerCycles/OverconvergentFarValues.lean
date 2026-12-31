import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CentralCharacters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.LiftFromStages
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Function Filter Topology PowerSeries MC
variable (p : ℕ) [hp : Fact p.Prime] (O : Type) [CommRing O] [IsCNL O] [PComplete p O] [ι : Ints p O]

def far : Filter (ℕ × ℂ_[p]) := atTop.comap Prod.fst ⊓ 𝓟 {t | IsPrimitiveRoot t.2 (p ^ (2 * t.1))}

def OverconvergentRing : Type := Bdry.dagger (Val.𝔪 O) X
instance : CommRing (OverconvergentRing O) := inferInstanceAs (CommRing (Bdry.dagger (Val.𝔪 O) X))
variable {p O}
def OverconvergentRing.out : OverconvergentRing O →+* 𝕆 O := (Bdry.dagger (Val.𝔪 O) X).val.toRingHom
def OverconvergentRing.C : O →+* OverconvergentRing O := (algebraMap O⟦X⟧ (Bdry.dagger (Val.𝔪 O) X)).comp PowerSeries.C
def OverconvergentRing.at (x : OverconvergentRing O) (t : ℕ × ℂ_[p]) : ℂ_[p] := Bdry.val (Val.ser (t.2 - 1)) (t.2 - 1) x.out

theorem eventually_far {P : ℕ × ℂ_[p] → Prop} : (∀ᶠ t in far p, P t) ↔ ∀ᶠ n in atTop, ∀ ζ, IsPrimitiveRoot ζ (p ^ (2 * n)) → P (n, ζ) := by
  rw [far, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun n => ⟨fun h ζ => h (n, ζ) rfl, by rintro h t rfl; exact h t.2⟩)

theorem far_of {P : ℕ → ℂ_[p] → Prop} (h : ∀ᶠ n in atTop, ∀ ζ, IsPrimitiveRoot ζ (p ^ (2 * n)) → P n ζ) : ∀ᶠ t in far p, P t.1 t.2 := eventually_far.2 h

theorem far_of_seq {P : ℂ_[p] → Prop} (h : ∀ t : ℕ → ℂ_[p], Tendsto (fun n => ‖t n‖) atTop (𝓝[<] 1) → ∀ᶠ n in atTop, P (t n)) : ∀ᶠ t in far p, P (t.2 - 1) := by
  obtain ⟨ζ, r, l⟩ := Val.exists_far p
  have le {n} {a b : ℂ_[p]} (h : IsPrimitiveRoot a (p ^ n)) (k : IsPrimitiveRoot b (p ^ n)) : ‖b - 1‖ ≤ ‖a - 1‖ := by
    obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one k.1
    rw [← geom_sum_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ =>
      (h.isOfFinOrder (NeZero.ne _)).pow.norm_eq_one.le)
  have (n : ℕ) : ∃ z : ℂ_[p], IsPrimitiveRoot z (p ^ (2 * n)) ∧ (P (z - 1) → ∀ z, IsPrimitiveRoot z (p ^ (2 * n)) → P (z - 1)) := by
    by_contra! c
    obtain ⟨-, z, a, b⟩ := c _ (r n)
    exact b (c z a).1
  choose z a b using this
  exact eventually_far.2 ((h (z · - 1) (l.congr fun n => (le (a n) (r n)).antisymm (le (r n) (a n)))).mono b)

variable (p O) in
theorem far_hom : ∀ᶠ t in far p, ∃ f : O⟦X⟧ →+* ℂ_[p], Val.ser (t.2 - 1) = f ∧ ∀ a : Multiplicative ℤ_[p], f (onePow O a) ^ p ^ (2 * t.1) = 1 := by
  filter_upwards [far_of_seq (p := p) (P := (‖·‖ < 1)) fun _ h => h self_mem_nhdsWithin, (mem_inf_of_right (mem_principal_self _) : _ ∈ far p)] with t lt r
  obtain ⟨f, e, x, -⟩ := Val.exists_hom O lt
  refine ⟨f, e, fun a => ?_⟩
  have := RingHom.ker_isPrime f
  let π := Ideal.Quotient.mk (RingHom.ker f)
  have := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have := Sh.FixedFieldPlaces.padicInt_monoidHom_ext (p := p) (map_natCast π p ▸ map_nonunit π _ (PComplete.mem_maximalIdeal p O⟦X⟧))
    (f := π.toMonoidHom.comp ((Units.coeHom _).comp (onePow O) ^ p ^ (2 * t.1))) (f' := 1)
    (fun a => map_nonunit π ((onePow O a).val ^ p ^ (2 * t.1) - 1) fun u => by
      have c : constantCoeff (onePow O a).val = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact (coeff_map ..).trans (by simp)
      simpa [c] using u.map constantCoeff) (by simp) (f.kerLift_injective <| by
      have c : binomialSeries ℤ_[p] (1 : ℤ_[p]) = 1 + X := by simpa using binomialSeries_nat (A := ℤ_[p]) (R := ℤ_[p]) 1
      simpa [π, onePow, c, x] using r.1) a
  simpa [π] using congrArg f.kerLift this

namespace OverconvergentRing
theorem inj : Injective (out (O := O)) := Subtype.val_injective
theorem out_C (a : O) : out (C a) = algebraMap O _ a := 𝕆.of_C a
theorem isOver_iff {x : 𝕆 O} : Bdry.IsOver x ↔ ∃ y : OverconvergentRing O, y.out = x := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩
theorem isOver (x : OverconvergentRing O) : Bdry.IsOver x.out := x.2

variable (p)
theorem conv (c) : ∀ᶠ t in far p, Bdry.Conv (Val.𝔪 O) X c (Val.ser (t.2 - 1)) (t.2 - 1) :=
  far_of_seq (P := fun t => Bdry.Conv (Val.𝔪 O) X c (Val.ser t) t) fun _ h => Val.conv O h c

theorem at_C : ∀ᶠ t in far p, ∀ a : O, (C a).at t = ι.e a := (conv p (O := O) 0).mono fun _ h a =>
  have := Val.regular p O
  (h.val_algebraMap (.C a)).trans ((tsum_eq_single 0 fun n h => by simp [coeff_C, h]).trans (by simp))

theorem at_ops (x y : OverconvergentRing O) : ∀ᶠ t in far p, (x + y).at t = x.at t + y.at t ∧ (x * y).at t = x.at t * y.at t := by
  obtain ⟨n, a, b⟩ := (x.isOver.eventually.and y.isOver.eventually).exists
  have := Val.regular p O
  exact (conv p (O := O) n).mono fun _ h => ⟨h.val_add a b, h.val_mul a b⟩

theorem at_sum {J : Type} (s : Finset J) (x y : J → OverconvergentRing O) : ∀ᶠ t in far p, (∑ j ∈ s, x j * y j).at t = ∑ j ∈ s, (x j).at t * (y j).at t := by
  induction s using Finset.induction with
  | empty => exact (at_C p (O := O)).mono fun _ h => by simpa using h 0
  | insert j s m ih =>
    filter_upwards [ih, at_ops p (x j) (y j), at_ops p (x j * y j) (∑ j ∈ s, x j * y j)] with t a b c
    rw [Finset.sum_insert m, Finset.sum_insert m, c.1, b.2, a]

theorem ext_far {x y : OverconvergentRing O} (h : ∀ᶠ t in far p, x.at t = y.at t) : x = y := by
  obtain ⟨ζ, r, l⟩ := Val.exists_far p
  have : ∀ᶠ t in far p, (x - y).at t = 0 := by filter_upwards [h, at_ops p (x - y) y] with t a b; simpa [a] using b.1
  exact sub_eq_zero.1 (inj (Val.eq_zero l ⟨(x - y).isOver, (eventually_far.1 this).mono fun n h => h _ (r n)⟩))
end OverconvergentRing

variable (p) in
include p in
theorem dvd_const {x : 𝕆 O} (h : x ≠ 0) : ∃ a ≠ (0 : O), x ∣ algebraMap O _ a := by
  have := ι.inj.isDomain
  obtain ⟨a, e : _ = Ideal.span {a}⟩ := ι.pid.principal (maximalIdeal O)
  have m (y : 𝕆 O) : ¬ IsUnit y ↔ algebraMap O _ a ∣ y := by
    rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span, ← e, ← 𝕆.maximalIdeal_eq]; rfl
  obtain ⟨k, u, hu, rfl⟩ := WfDvdMonoid.max_power_factor' h ((m _).2 dvd_rfl)
  rw [← map_pow] at h ⊢
  exact ⟨a ^ k, fun z => h (by rw [z, map_zero, zero_mul]), (not_not.1 (mt (m u).1 hu)).mul_right_dvd.2 dvd_rfl⟩

variable {M κ J : Type} [Fintype κ]

def Vals (L : M → ℕ × ℂ_[p] → ℂ_[p]) (θ : M → 𝕆 O) : Prop :=
  ∃ l ≠ (0 : 𝕆 O), ∃ C : _ → ℂ_[p], ∀ q, ∃ y : OverconvergentRing O, y.out = l * θ q ∧ ∀ᶠ t in far p, (C t ≠ 0 → L q t ≠ 0) ∧ y.at t = C t * L q t

def Ratio (L L' : ℕ × ℂ_[p] → ℂ_[p]) (a b : OverconvergentRing O) : Prop := ∀ᶠ t in far p, ∃ C, (C ≠ 0 → L t ≠ 0 ∧ L' t ≠ 0) ∧ a.at t = C * L t ∧ b.at t = C * L' t

theorem vals_of {L : M → ℕ × ℂ_[p] → ℂ_[p]} {θ : M → 𝕆 O} {m : J → O} {j₀} (m0 : m j₀ ≠ 0) {l : κ → 𝕆 O} (l0 : ∀ k, l k ≠ 0) {V : κ → M → J → 𝕆 O}
    {Y : κ → M → J → OverconvergentRing O} (hY : ∀ k q j, (Y k q j).out = l k * V k q j) (hV : ∀ q j, ∑ k, V k q j = m j • θ q)
    (key : ∀ c : κ → OverconvergentRing O, (∀ q j, ∀ᶠ t in far p, ι.e (m j₀) * (∑ k, c k * Y k q j).at t = ι.e (m j) * (∑ k, c k * Y k q j₀).at t) →
      ∀ o q, Ratio (L o) (L q) (∑ k, c k * Y k o j₀) (∑ k, c k * Y k q j₀)) : Vals L θ := by
  have := ι.inj.isDomain
  have z : ∀ᶠ t in far p, (0 : OverconvergentRing O).at t = 0 := OverconvergentRing.at_sum p (∅ : Finset κ) 0 0
  by_cases n : θ = 0
  · exact ⟨1, one_ne_zero, 0, fun q => ⟨0, by simp [n], z.mono fun _ z => by simp [z]⟩⟩
  obtain ⟨o, -⟩ := Function.ne_iff.1 n
  have := (OverconvergentRing.inj (O := O)).isDomain
  let _ := (OverconvergentRing.out (O := O)).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (OverconvergentRing O) (𝕆 O)).2 OverconvergentRing.inj
  have ne {a : O} (h : a ≠ 0) : OverconvergentRing.C a ≠ 0 := fun e => h <| by
    have e : 𝕆.of O (.C a) = 𝕆.of O 0 := (congrArg OverconvergentRing.out e).trans (by simp)
    have := congrArg (𝕆.coeff 0) e
    rw [𝕆.coeff_of, 𝕆.coeff_of] at this
    simpa
  obtain ⟨W, t0, w0, h⟩ := (exists_ratio (R := fun q => Ratio (O := O) (L o) (L q)) (m := fun j => OverconvergentRing.C (m j))
    (fun q b r => OverconvergentRing.ext_far p (by filter_upwards [r, z] with t ⟨C, h⟩ z; grind))
    (fun q a b a' b' r r' => OverconvergentRing.ext_far p (by
      filter_upwards [r, r', OverconvergentRing.at_ops p a b', OverconvergentRing.at_ops p b a'] with t ⟨C, _, h⟩ ⟨C', _, h'⟩ e e'
      simp only [e, e', h, h']; ring)) o (ne m0) l0 hY (θ := θ)
    (fun q j => (hV q j).trans (by rw [Algebra.smul_def, ← OverconvergentRing.out_C]; rfl)) fun c h => key c (fun q j => by
      filter_upwards [OverconvergentRing.at_C p (O := O), OverconvergentRing.at_ops p (.C (m j₀)) (∑ k, c k * Y k q j), OverconvergentRing.at_ops p (.C (m j)) (∑ k, c k * Y k q j₀)] with t a b d
      rw [← a, ← a, ← b.2, ← d.2, h]) o).resolve_left n
  obtain ⟨a, a0, u, e⟩ := dvd_const p t0
  rw [← OverconvergentRing.out_C] at e
  refine ⟨u * (W o).out, mul_ne_zero (right_ne_zero_of_mul (e ▸ (map_ne_zero_iff _ OverconvergentRing.inj).2 (ne a0))) ((map_ne_zero_iff _ OverconvergentRing.inj).2 w0),
    fun t => ι.e a * ((W o).at t / L o t), fun q => ⟨.C a * W q, ?_, ?_⟩⟩
  · have : (W o).out * θ q = (W q).out * θ o := (h q).2
    rw [map_mul, e]; linear_combination -u * this
  filter_upwards [(h q).1, OverconvergentRing.at_C p (O := O), OverconvergentRing.at_ops p (.C a) (W q)] with t ⟨C, n, h⟩ e e'
  by_cases c : C = 0
  exacts [by simp [e', h, c], by simp [e', e, h, n c, mul_assoc]]

end ArtinAllFields.EF.Op.EulerCycleRatio

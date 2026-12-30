import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.SupersingularCharts
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.CompleteRings

noncomputable section

namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound Legs Legs.Gauge TopologicalSpace Filter Matrix
open RamanujanBound.Tube (Test)
open scoped DualNumber

variable {𝔖 : Setup} {𝔅 : 𝔖.Base} {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] {U : Opens 𝔅.Z} {n : ℕ}

def form (f : 𝔅.deg ⊤ n) : Form 𝔅.Γ n where
  val x := val x over_top f
  map a _ := val_map over_top a _
  smul h _ := by simpa using val_smul over_top f.2 h
  sl {_ _ _ _ x y γ} m w g := by
    obtain rfl : y = γ • x := Display.ext congr(($w).U) congr(($w).V) (funext g)
    rw [val_sl over_top m]

variable (U) in
structure Separates (A : Set (𝔅.deg ⊤ n)) : Prop where
  exists_ne (x : 𝔖.Display 𝔖.k) : 𝔅.Over U x → ∃ f ∈ A, val x over_top f.1 ≠ 0
  eq (S : Test 𝔖.k) (x y : 𝔖.Display S) (o : 𝔅.Over U x) (c) : Witt.SqZero (nilradical S) →
    (∀ f ∈ A, val x over_top f.1 = c * val y over_top f.1) → ∃ o', val₀ x o = val₀ y o'

theorem IsChart.eventually_separates (c : 𝔅.IsChart U) {e : ℕ} (pos : 0 < e) {s} (d : s ∈ 𝔅.deg ⊤ e) (b : 𝔅.rings.IsBasic s U)
    (h : ∀ f ∈ 𝔅.deg U 0, ∃ m : ℕ, ∃ a ∈ 𝔅.deg ⊤ (m * e), res le_top s ^ m * f - res le_top a ∈ ideal U ^ 2) :
    ∀ᶠ l : ℕ in atTop, ∀ n > 0, l.factorial ∣ n → ∃ A : Set (𝔅.deg ⊤ n), A.Finite ∧ Separates U A := by
  choose m a deg mem using fun f : 𝔅.deg U 0 => h f f.2
  obtain ⟨R, q, sur, ker, -⟩ := c.sheet.some.exists_quotient (J := (ideal U ^ 2).comap (algebraMap (𝔅.deg U 0) _)) <|
    c.radical_eq ▸ Ideal.radical_le_radical_iff.2 fun _ m => ⟨2, Ideal.le_comap_pow _ _ (Ideal.pow_mem_pow m 2)⟩
  choose r hr using id sur
  obtain ⟨t, top⟩ := R.finiteType.out
  filter_upwards [eventually_ge_atTop e, t.eventually_all.2 fun f _ => eventually_ge_atTop (e * m (r f))] with l le large n p dvd
  obtain ⟨j, rfl⟩ := (Nat.dvd_factorial pos le).trans dvd
  replace large (f : t) : m (r f) ≤ j := Nat.le_of_mul_le_mul_left ((large f f.2).trans (l.self_le_factorial.trans (Nat.le_of_dvd p dvd))) pos
  refine ⟨insert ⟨s ^ j, by simpa [mul_comm] using SetLike.pow_mem_graded j d⟩ (.range fun f : t => ⟨s ^ (j - m (r f)) * a (r f), ?_⟩), Set.toFinite _,
    fun x o => ⟨_, .inl rfl, by simp [((over_basic d b over_top).1 o).ne_zero]⟩, fun S x y o z sq k => ?_⟩
  · convert SetLike.mul_mem_graded (SetLike.pow_mem_graded _ d) (deg _) using 2; simp [large f]; ring
  simp only [Set.forall_mem_insert, Set.forall_mem_range, map_mul, map_pow] at k
  have u := ((over_basic d b over_top).1 o).pow j
  have o' : 𝔅.Over U y := (over_basic d b over_top).2 ((isUnit_pow_iff (by rintro rfl; simp at p)).1 (isUnit_of_mul_isUnit_right (k.1 ▸ u)))
  have zero {x : 𝔖.Display S} (o : 𝔅.Over U x) : ideal U ^ 2 ≤ RingHom.ker (val x o) := (c.pow_le o 2).2 <| by
    have : Ideal.span (.range x.t) ≤ nilradical S :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => nil_of_points fun s : S →ₐ[𝔖.k] 𝔖.k => by rw [← x.t_map, Display.t_eq_zero])
    exact le_bot_iff.1 ((pow_two _).trans_le (Ideal.mul_le.2 fun a i b j => sq a (this i) b (this j)))
  have key {x : 𝔖.Display S} (o : 𝔅.Over U x) (f) : val x over_top (a f) = val x over_top s ^ m f * val₀ x o f := by
    simpa using ((RingHom.sub_mem_ker_iff _).1 (zero o (mem f))).symm
  obtain ⟨φ, v⟩ := exists_factor sur (val₀ x o) fun f h => zero o ((ker f).1 h)
  obtain ⟨ψ, w⟩ := exists_factor sur (val₀ y o') fun f h => zero o' ((ker f).1 h)
  suffices φ = ψ from ⟨o', by rw [v, w, this]⟩
  refine AlgHom.ext_of_adjoin_eq_top top fun f i => u.mul_left_cancel ?_
  have := k.2 ⟨f, i⟩
  rw [key o, key o', ← mul_assoc, ← mul_assoc (_ ^ _), pow_sub_mul_pow _ (large _), pow_sub_mul_pow _ (large _), ← mul_assoc, ← k.1, v, w] at this
  simpa only [AlgHom.comp_apply, hr] using this

theorem mul_inv_mem_parahoric {u} (unit : IsUnit (jac U u)) (sq : Witt.SqZero (nilradical S)) {x y : 𝔖.Display S} (c : Display.Cong (nilradical S) y x)
    {o : 𝔅.Over U x} {o' : 𝔅.Over U y} (e : val₀ x o = val₀ y o') : (x.V * y.V⁻¹).1 ∈ Witt.ParahoricSubring _ 𝔖.Tᶜ := by
  have a := c.V.mul_right y.V⁻¹.1
  have b := c.U.mul_right y.U⁻¹.1
  obtain ⟨g, k⟩ := Display.exists_off sq a b c.g (by simp [-coe_units_inv, add_mul]) (by simp [-coe_units_inv, add_mul])
  have zero {v : 𝔖.Dir → S} {n} (k : x = g • y.shift v n) (i) : v i = 0 := by
    rw [val₀_eq (o'.shift v n) o (one_mem _) (k.trans (one_smul ..).symm)] at e
    have := (isUnit_iff_isUnit_det _).2 (val_jac o' u ▸ unit.map (val y o'))
    suffices v ∘ 𝔖.number.symm = 0 by simpa using congrFun this (𝔖.number i)
    refine mulVec_injective_of_isUnit this (funext fun j => ?_)
    have := val_shift o' (.id _ _) (fun i j => sq _ (n i) _ (n j)) n (u j)
    simp only [Display.map_id, ← val₀_apply, e, AlgHom.id_apply, left_eq_add] at this
    rw [mulVec_zero]; exact (𝔖.number.symm.sum_comp _).trans this
  intro i p j q
  simp only [Finset.mem_compl, not_not] at p q
  simpa [-coe_units_inv, off, sub_mul, (ne_of_mem_of_not_mem q p).symm] using zero k (.inl (⟨i, p⟩, ⟨j, q⟩))

open TrivSqZeroExt in
theorem embeds {ι : Type} {f : ι → 𝔅.deg ⊤ n} (h : ∀ z, ∃ U, z ∈ U ∧ 𝔅.IsChart U ∧ ∃ A ⊆ .range f, Separates U A) : Form.Embeds fun i => form (f i) where
  exists_ne x := by
    obtain ⟨U, m, -, A, l, s⟩ := h (𝔅.pt x.pair)
    obtain ⟨_, m, n⟩ := s.exists_ne x (over_iff.2 m)
    obtain ⟨i, rfl⟩ := l m
    exact ⟨i, n⟩
  separates x y c e := by
    obtain ⟨U, m, ⟨⟨C⟩, -⟩, A, l, s⟩ := h (𝔅.pt x.pair)
    obtain ⟨o, e⟩ := s.eq (.of 𝔖.k) x y (over_iff.2 m) c (by simp [Witt.SqZero]) fun _ m => by obtain ⟨i, rfl⟩ := l m; exact e i
    obtain ⟨T, a, t, -, k, γ, m, h, e⟩ := C.locally_eq e (.id _ _)
    replace e := congr(($e).map t)
    simp only [Display.map_sl, Display.map_smul, Display.map_map, k, Display.map_id] at e
    refine ⟨γ, m, Gauge.map t h, by rw [e]; rfl, fun s => ?_⟩
    rw [e, Display.sl_g, Display.smul_g, mul_assoc, mul_assoc, ← Matrix.map_mul, map_inv, Units.inv_mul]; simp
  immersion x c e := by
    let π := fstHom 𝔖.k 𝔖.k 𝔖.k
    have nil {z : 𝔖.k[ε]} : z ∈ nilradical _ ↔ z.fst = 0 := isNilpotent_iff_isNilpotent_fst.trans isNilpotent_iff_eq_zero
    have sq : Witt.SqZero (nilradical 𝔖.k[ε]) := fun a i b j => by ext <;> simp [nil.1 i, nil.1 j]
    have one (s : 𝔖.k[ε] →ₐ[𝔖.k] 𝔖.k) : s = π := DualNumber.algHom_ext (apply_nil s DualNumber.isNilpotent_eps)
    obtain ⟨U, m, ⟨-, u, unit⟩, A, l, s⟩ := h (𝔅.pt (x.map π).pair)
    have o : 𝔅.Over U x := fun s => one s ▸ m
    obtain ⟨o', e⟩ := s.eq (.of 𝔖.k[ε]) x (x.map 𝔖.flat) o c sq fun _ m => by obtain ⟨i, rfl⟩ := l m; rw [val_map over_top]; exact e i
    have k (z) (h : 𝔖.flat z = 0) : z ∈ nilradical _ := nil.2 congr(($h).fst)
    have i (z) : 𝔖.flat z = 𝔖.flat (𝔖.flat z) := rfl
    have c : Display.Cong (nilradical _) (x.map 𝔖.flat) x := ⟨funext fun s => congrArg x.g ((one _).trans (one _).symm),
      tiny_of_map (𝔖.map_ι₁ 𝔖.flat) k (by ext : 3; exact i _), tiny_of_map (𝔖.map_ι₀ 𝔖.flat) k (by ext : 3; exact i _)⟩
    exact mul_inv_mem_parahoric unit sq c e

end ArthurParameters.Ambient.Setup.Base

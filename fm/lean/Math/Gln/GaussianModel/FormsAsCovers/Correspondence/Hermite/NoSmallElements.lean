import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.IdentityNeighbourhood
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Kernel

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations Filter Topology MeasureTheory Polynomial FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (DegOne)
open GaussianFoundations.Zeros (haar polys integrable_haar continuous_mean)

variable {F : Type} [Field F] [NumberField F] {Z : Flow} {R : Recurrence F} {Fr : DegOne F → Z} {ε δ B : ℝ} {a b g : Z} {f : Z → ℂ} {r : ℂ}

variable (Z) in
def tiny : Filter (Subgroup Z) := (𝓝 (1 : Z)).smallSets.comap (↑)

theorem eventually_le_ker {H : Type} [Group H] [TopologicalSpace H] [Lie.IsLie H] (ρ : Z →* H) (c : Continuous ρ) : ∀ᶠ T in tiny Z, T ≤ ρ.ker :=
  ((Lie.IsLie.eventually_le_ker ρ c).comap _).mono fun T h => h T le_rfl

theorem small_apply (h : a ∈ small R Fr ε) (m : f ∈ space R Fr) (l : ∀ g, Z.pos g = 0 → ‖f g‖ ≤ B) (p : Z.pos b = 0) : ‖f (a * b) - f b‖ ≤ ε * B := by
  simpa using h.2 _ (right_mem m b) B fun g q => l _ (by simp [p, q])

theorem small_mono (h : a ∈ small R Fr ε) (l : ε ≤ δ) : a ∈ small R Fr δ :=
  ⟨h.1, fun f m B b => (h.2 f m B b).trans (mul_le_mul_of_nonneg_right l ((norm_nonneg _).trans (b a h.1)))⟩

theorem one_small (l : 0 ≤ ε) : 1 ∈ small R Fr ε := small_mono (by simp [small]) l

theorem mul_small (h : a ∈ small R Fr ε) (k : b ∈ small R Fr δ) : a * b ∈ small R Fr (ε + δ) :=
  ⟨by simp [h.1, k.1], fun f m B l => by simpa [add_mul] using norm_add_le_of_le (small_apply h m l k.1) (k.2 f m B l)⟩

theorem inv_small (h : a ∈ small R Fr ε) : a⁻¹ ∈ small R Fr ε :=
  ⟨by simp [h.1], fun f m B l => by simpa [norm_sub_rev] using small_apply (b := a⁻¹) h m l (by simp [h.1])⟩

theorem conj_small (h : a ∈ small R Fr ε) (g : Z) : g * a * g⁻¹ ∈ small R Fr ε :=
  ⟨by simp [h.1], fun f m B l => by simpa using h.2 _ (translate_mem m g g⁻¹) B fun x p => l _ (by simp [p])⟩

variable (R Fr) in
def fixingSubgroup₂ : Subgroup Z := ⟨⟨⟨small R Fr 0, fun h k => by simpa using mul_small h k⟩, one_small le_rfl⟩, inv_small⟩

instance : (fixingSubgroup₂ R Fr).Normal := ⟨fun _ => conj_small⟩

theorem fixer_le (m : f ∈ space R Fr) : fixingSubgroup₂ R Fr ≤ kernel f := fun g h a b => by
  have m := translate_mem m a b
  obtain ⟨B, l⟩ := Z.isCompact_ker.exists_bound_of_continuousOn m.1.continuousOn
  simpa [sub_eq_zero] using h.2 _ m B l

theorem exists_max (c : Continuous f) : ∃ x, Z.pos x = 0 ∧ ∀ g, Z.pos g = 0 → ‖f g‖ ≤ ‖f x‖ :=
  Z.isCompact_ker.exists_isMaxOn ⟨1, Z.pos_one⟩ c.norm.continuousOn

theorem mem_fixingSubgroup₂_of_pow (h : ∀ n : ℕ, g ^ n ∈ small R Fr (1 / 2)) : g ∈ fixingSubgroup₂ R Fr := by
  have z : Z.pos g = 0 := by simpa using (h 1).1
  refine ⟨z, fun f m B l => ?_⟩
  have u := sub_mem (act_mem m g) m
  obtain ⟨x, p, top⟩ := exists_max u.1
  have := drift_le (a := fun k => f (g ^ k * x)) (ν := 1) (u := (act g f - f) x) (B := 1 / 2 * ‖(act g f - f) x‖) norm_one (fun k => l _ (by simp [p, z]))
    fun k => by simpa [pow_succ', mul_assoc] using small_apply (h k) u top p
  simpa using (top 1 Z.pos_one).trans (by linarith : _ ≤ (0 : ℝ))

variable (R Fr) in
def spec (g : Z) : Set ℂ := {r | ∃ f ∈ space R Fr, f 1 ≠ 0 ∧ ∀ σ, f (g * σ) = r * f σ}

theorem norm_sub_one_le (h : g ∈ small R Fr ε) : r ∈ spec R Fr g → ‖r - 1‖ ≤ ε := fun ⟨f, m, n, e⟩ => by
  obtain ⟨x, p, top⟩ := exists_max m.1
  have := small_apply h m top p
  rw [e, ← sub_one_mul, norm_mul] at this
  exact le_of_mul_le_mul_right this ((norm_pos_iff.2 n).trans_le (top 1 Z.pos_one))

theorem eventually_mem_spec : r ∈ spec R Fr g → ∀ᶠ T in tiny Z, ∀ t ∈ T, Z.pos t = 0 → r ∈ spec R Fr (g * t) := fun ⟨f, m, n, e⟩ => by
  have d : Continuous f := m.1
  obtain ⟨_, ⟨σ, M, rfl⟩, n⟩ : ∃ p ∈ polys Z, ∫ h, p h * f h ∂haar Z ≠ 0 := by
    by_contra! h; exact n (eq_zero_of_polys (u := fun h : Z.ker => f h) (by fun_prop) h 1)
  have c := σ.continuous_coeff M
  filter_upwards [eventually_le_ker (σ.hom.codRestrict _ σ.mem_unitary) (σ.continuous.subtype_mk _)] with T le t k p
  have one : σ.hom t = 1 := congrArg Subtype.val (le k)
  refine ⟨fun z => ∫ h, σ.coeff M h * f (z * h) ∂haar Z, ⟨continuous_mean (by fun_prop), m.2.mono fun v k a b => ?_⟩, by simpa using n, fun z => ?_⟩
  · simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
    simp [mul_left_comm _ (σ.coeff M _), ← Finset.mul_sum, mul_assoc _ b, k a _]
  dsimp only
  rw [← integral_const_mul, eq_comm, ← integral_mul_left_eq_self _ (⟨z⁻¹ * t * z, by simp [p]⟩ : Z.ker)]
  congr 1; ext h
  have : σ.hom (z⁻¹ * t * z * h) = σ.hom h := by rw [map_mul, map_mul, map_mul, one, mul_one, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp only [Subgroup.coe_mul, Zeros.URep.coeff, this]
  simp [mul_assoc, e, mul_left_comm r]

variable (c : IsChebotarev Fr)
include c

variable (R) in
theorem finite_spec (g : Z) : (spec R Fr g).Finite ∧ (spec R Fr g).ncard ≤ R.degree := by
  classical
  obtain ⟨H, ne, le, k⟩ := exists_kills R c g
  have sub : spec R Fr g ⊆ H.roots.toFinset := fun r ⟨f, m, n, e⟩ => by
    simpa [ne, n] using congrFun ((Module.End.aeval_apply_of_hasEigenvector (f := act g) (μ := r) (p := H)
      ⟨Module.End.mem_eigenspace_iff.2 (funext e), fun z => n (congrFun z 1)⟩).symm.trans (k f m).aeval) 1
  refine ⟨(Finset.finite_toSet _).subset sub, (Set.ncard_le_ncard sub).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (H.card_roots'.trans le)

theorem small_of_spec (z : Z.pos g = 0) (p : 0 ≤ ε) (h : ∀ r ∈ spec R Fr g, ‖r - 1‖ ≤ ε) : g ∈ small R Fr ((2 ^ R.degree - 1) * ε) := by
  classical
  obtain ⟨μ, k⟩ := exists_roots R c g
  refine small_mono (ε := (2 ^ Fintype.card {i // (μ i : ℂ) ∈ spec R Fr g} - 1) * ε) ⟨z, fun f m B l =>
    move_le (n := 1) (g := g) (μ := fun i : {i // (μ i : ℂ) ∈ spec R Fr g} => μ i) (δ := ε) (fun i => by simpa using h _ i.2) .univ ?_
      (fun n => l _ (by simp [z])) |>.trans_eq' (by rw [pow_one])⟩ (by gcongr; exacts [one_le_two, (Fintype.card_subtype_le _).trans (by simp)])
  have := k f m
  rw [← Fintype.prod_subtype_mul_prod_subtype fun i => (μ i : ℂ) ∈ spec R Fr g, mul_comm, map_mul] at this
  refine Finset.prod_induction _ (fun P : ℂ[X] => ∀ f ∈ space R Fr, aeval (act g) P f = 0 → f = 0)
    (fun P Q a b f m e => b f m (a _ (aeval_mem m g Q) (by rwa [map_mul] at e))) (by simp) (fun i _ f m e => funext fun σ => ?_) _ (aeval_mem m g _) this
  by_contra n
  exact i.2 ⟨_, right_mem m σ, by simpa using n, fun x => by simpa [mul_assoc] using congrFun (sub_eq_zero.1 (by simpa using e) : act g f = (μ i : ℂ) • f) (x * σ)⟩

variable (R)

theorem exists_gap : ∃ ε > 0, ∀ᶠ T in tiny Z, ∀ t ∈ T, t ∈ small R Fr ε → t ∈ fixingSubgroup₂ R Fr := by
  classical
  have ex : ∃ n, ∃ ε > 0, ε ≤ 1 ∧ ∀ g ∈ small R Fr ε, (spec R Fr g).ncard < n :=
    ⟨_, 1, one_pos, le_rfl, fun g _ => Nat.lt_succ_of_le (finite_spec R c g).2⟩
  obtain ⟨ε, p, one, top⟩ := Nat.find_spec ex
  obtain ⟨η, q, le, e⟩ : ∃ η > 0, η ≤ ε / 4 ∧ 2 ^ R.degree * η = ε / 4 :=
    ⟨ε / 4 / 2 ^ R.degree, by positivity, div_le_self (by positivity) (one_le_pow₀ one_le_two), by field_simp⟩
  have := Nat.find_min ex (Nat.sub_one_lt_of_lt (top 1 (one_small p.le)))
  push Not at this
  obtain ⟨g, s, many⟩ := this η q (by linarith)
  refine ⟨ε / 4, by positivity, ?_⟩
  filter_upwards [(finite_spec R c g).1.eventually_all.2 fun _ => eventually_mem_spec] with T h
  have step (t) (m : t ∈ T) (k : t ∈ small R Fr (ε / 4 + ε / 4)) : t ∈ small R Fr (ε / 4) := by
    have gt := small_mono (mul_small s k) (δ := ε) (by linarith)
    have := top _ gt
    have eq := Set.eq_of_subset_of_ncard_le (fun r a => h r a t m k.1) (by omega) (finite_spec R c (g * t)).1
    simpa using small_mono (δ := ε / 4) (mul_small (inv_small s) (small_of_spec c gt.1 q.le (eq ▸ fun _ => norm_sub_one_le s))) (by linarith)
  refine fun t m k => mem_fixingSubgroup₂_of_pow fun n => small_mono (ε := ε / 4) ?_ (by linarith)
  induction n with
  | zero => simpa using one_small (by positivity)
  | succ n ih => exact step _ (pow_mem m _) (pow_succ t n ▸ mul_small ih k)

theorem exists_exponent : ∃ e ≥ 2, ∀ᶠ T in tiny Z, ∀ t ∈ T, Z.pos t = 0 → t ^ e ∈ fixingSubgroup₂ R Fr := by
  obtain ⟨ε, p, h⟩ := exists_gap R c
  obtain ⟨N, k⟩ := exists_pow_small R c p
  refine ⟨2 * ∏ k ∈ N, (k : ℕ), Nat.le_mul_of_pos_right _ (Finset.prod_pos fun k _ => k.2), h.mono fun T h t m z => ?_⟩
  obtain ⟨k, a, s⟩ := k t z
  obtain ⟨n, e⟩ := (Finset.dvd_prod_of_mem (fun k : ℕ+ => (k : ℕ)) a).mul_left 2
  rw [e, pow_mul]
  exact pow_mem (h _ (pow_mem m _) s) _

end FormsAsCovers.Close.Hermite

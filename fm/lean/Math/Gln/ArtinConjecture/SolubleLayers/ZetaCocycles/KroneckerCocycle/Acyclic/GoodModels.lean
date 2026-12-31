import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.IntegralThetaRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}

theorem normalisedValue_sum_mem_chartIdealDegree [Fintype I] {d : I → Ch v D L} {θ' g : I → (J → ℂ) → ℂ} (e : ∀ i, normalisedValue (d i).H (θ' i) = (d i).f)
    (hg : ∀ i, normalisedValue (H - (d i).H) (g i) ∈ IntegralThetaSubgroup v D L (H - (d i).H) 1) (s : Finset I) : normalisedValue H (∑ i ∈ s, g i * θ' i) ∈ ChartIdealDegree d H := by
  classical
  refine ⟨fun i => if i ∈ s then normalisedValue (H - (d i).H) (g i) else 0, fun i => ?_, fun z => ?_⟩
  · dsimp only; split_ifs; exacts [hg i, zero_mem _]
  · simp only [ite_apply, ite_mul, ← e, ← normalisedValue_mul, sub_add_cancel]
    simp [normalisedValue, Finset.mul_sum]

theorem normalizedValue_pow_fun {θ} (m : ℕ) : normalisedValue H θ ^ m = normalisedValue (m • H) (θ ^ m) := funext fun _ => (normalisedValue_pow m).symm

theorem normalizedValue_add_fun {θ θ'} : normalisedValue H (θ + θ') = normalisedValue H θ + normalisedValue H θ' := funext fun _ => normalizedValue_add_apply

theorem normalizedValue_sixteen_smul_mul {θ θ'} : normalisedValue (16 • H) (θ * θ') = normalisedValue (8 • H) θ * normalisedValue (8 • H) θ' := by
  rw [add_smul 8 8 H]; exact funext fun _ => normalisedValue_mul

theorem in_complex {θ} (h : θ ∈ theta L H) : normalisedValue H θ ∈ IntegralThetaSubgroup 1 ⊤ L H 1 := ⟨normalizedValue_mem_Nm h, fun _ _ => Valuation.one_apply_le_one _⟩

theorem good_complex : Good 1 ⊤ L where
  max {H f} c _ hf f0 := by
    rintro ⟨x, -, hx⟩
    obtain ⟨θ, hθ, rfl⟩ := exists_theta hf
    obtain ⟨η, hη, e⟩ := exists_theta c.mem.1
    simp only [← e, Valuation.one_apply_eq_one_iff, Ne, Th.normalizedValue_eq_zero_iff] at hx ⊢
    obtain ⟨z, a, b⟩ : ∃ z, η z ≠ 0 ∧ θ z ≠ 0 := by
      by_contra! n
      have := AnalyticOnNhd.eq_of_eventuallyEq (fun y _ => hθ.1 y) analyticOnNhd_const (((hη.1 x).continuousAt.eventually_ne hx).mono n)
      exact f0 (funext fun z => Th.normalizedValue_eq_zero_iff.2 (congrFun this z))
    exact ⟨z, trivial, a, b, fun w _ =>
      (Valuation.one_apply_le_one _).trans (Valuation.one_apply_eq_one_iff.2 (mt Th.normalizedValue_eq_zero_iff.1 b)).ge⟩
  unit h x _ :=
    let ⟨θ, hθ, n⟩ := (h.nsmul two_ne_zero).exists_ne_zero x
    ⟨_, in_complex hθ, Valuation.one_apply_eq_one_iff.2 (mt Th.normalizedValue_eq_zero_iff.1 n)⟩
  normal h S hS f hf := by
    obtain ⟨θ, hθ, rfl⟩ := exists_theta hf.1
    have e := (h.nsmul two_ne_zero).mul_eq
    simp only [smul_smul, Nat.reduceMul] at e
    refine Submodule.mul_induction_on (e.ge hθ) (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [normalizedValue_sixteen_smul_mul]; exact hS _ (in_complex ha) _ (in_complex hb)
    · rw [normalizedValue_add_fun]; exact add_mem ha hb
  null d hd c := by
    choose θ hθ e using fun c : Ch 1 ⊤ L => exists_theta c.mem.1
    obtain ⟨m, s, g, hg, eq⟩ := c.pol.nullstellensatz (hθ c) (fun i => (d i).H) (fun i => θ (d i)) (fun i => ⟨(d i).pol, hθ _⟩)
      fun z _ => by simpa only [← e, Ne, Th.normalizedValue_eq_zero_iff] using hd.gen z
    exact ⟨m, by rw [← e, normalizedValue_pow_fun, eq]; exact normalisedValue_sum_mem_chartIdealDegree (fun i => e _) (fun i => in_complex (hg i)) s⟩
  reg c G r _ := by
    obtain ⟨θ, hθ, e⟩ := exists_theta c.mem.1
    simp only [← e, Ne, Th.normalizedValue_eq_zero_iff] at r ⊢
    obtain ⟨m, a, ha, e⟩ := (c.pol.isReg_iff hθ).1 r
    exact ⟨m, _, in_complex ha, fun z hz => by rw [← normalisedValue_pow, normalizedValue_div]; exact e z hz⟩

theorem tors_of_le (h : IsLat L) (h' : IsLat L') (le : L' ≤ L) : tors L' = tors L := by
  have := h.discrete; have : IsZLattice ℝ L := ⟨h.span⟩; have := h'.discrete; have : IsZLattice ℝ L' := ⟨h'.span⟩
  have := (L'.comap L.subtype).finiteQuotientOfFreeOfRankEq
    (by rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq, ZLattice.rank ℝ L, ZLattice.rank ℝ L'])
  refine (tors_mono le).antisymm fun x ⟨m, hm, e⟩ => ⟨Nat.card (L ⧸ L'.comap L.subtype) * m, mul_ne_zero Nat.card_pos.ne' hm, ?_⟩
  rw [mul_smul]; exact (L'.comap L.subtype).toAddSubgroup.nsmul_index_mem ⟨_, e⟩

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) (n : Type)

def val : Valuation ℂ ℝ≥0 := NormedField.valuation.comap X.ι

def pts : AddSubgroup (n × X.Φ → ℂ) := (emb X.Φ).range

theorem coe_val (a : ℂ) : (val X a : ℝ) = ‖X.ι a‖ := rfl

theorem val_p : val X p < 1 := by
  show ‖X.ι p‖ < 1
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

variable {X n} [Fintype n] {L : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} (hL : tors L = X.M n)
include hL

theorem in_int {θ} (h : IsInt X.ι L H θ) : normalisedValue H θ ∈ IntegralThetaSubgroup (val X) (pts X n) L H 1 := ⟨normalizedValue_mem_Nm h.1, fun x hx => h.2 x (hL.ge hx)⟩

theorem exists_int {f} (h : f ∈ IntegralThetaSubgroup (val X) (pts X n) L H 1) : ∃ θ, IsInt X.ι L H θ ∧ normalisedValue H θ = f := by
  obtain ⟨θ, hθ, rfl⟩ := exists_theta h.1
  exact ⟨θ, ⟨hθ, fun x hx => h.2 x (hL.le hx)⟩, rfl⟩

def ofChart (c : Chart X.ι L) : Ch (val X) (pts X n) L := ⟨_, _, c.pol, in_int hL c.int⟩

theorem ofChart_surj : Function.Surjective (ofChart hL) := by
  rintro ⟨H, f, pol, m⟩
  obtain ⟨θ, hθ, rfl⟩ := exists_int hL m
  exact ⟨⟨H, θ, pol, hθ⟩, rfl⟩

theorem mem_gen {c : Chart X.ι L} {z} : z ∈ c.gen ↔ (ofChart hL c).f z ≠ 0 := Th.normalizedValue_eq_zero_iff.not.symm

theorem mem_tube {c : Chart X.ι L} {x} : x ∈ c.tube ↔ x ∈ pts X n ∧ val X ((ofChart hL c).f x) = 1 :=
  and_congr (Set.ext_iff.1 hL x) (NNReal.coe_eq_one (r := val X _))

theorem good_cm : Good (val X) (pts X n) L where
  max {H f} c pol hf f0 hc := by
    obtain ⟨θ, hθ, rfl⟩ := exists_theta hf
    obtain ⟨c, rfl⟩ := ofChart_surj hL c
    obtain ⟨x, ⟨e, he⟩, mx⟩ := X.exists_max hL pol hθ
    have x0 : normalisedValue H θ x ≠ 0 := fun e => f0 <| by
      have := (Th.diff hθ).continuous.ext_on (Th.dense_pow pol.lat one_lt_two) (continuous_const (y := 0))
        fun z ⟨r, hr⟩ => (Th.normalizedValue_eq_zero_iff (H := H)).1 (by simpa [e] using mx z (hL.le ⟨2 ^ r, by simp, hr⟩))
      exact funext fun z => Th.normalizedValue_eq_zero_iff.2 (congrFun this z)
    obtain ⟨z, hz, -, z1⟩ := X.tube_inter hL hL c ⟨H, (normalisedValue H θ x)⁻¹ • θ, pol, Submodule.smul_mem _ _ hθ, fun z hz => by
      simpa [normalisedValue_smul] using inv_mul_le_one_of_le₀ (mx z (hL.le hz)) (norm_nonneg _)⟩ (hc.imp fun _ => (mem_tube hL).2)
      ⟨x, ⟨2 ^ e, by simp, he⟩, by simp [normalisedValue_smul, x0]⟩
    simp only [normalisedValue_smul, map_mul, map_inv₀, norm_mul, norm_inv] at z1
    rw [mem_tube hL] at hz
    exact ⟨z, hz.1, hz.2, fun e => by simp [e] at z1, fun w hw =>
      NNReal.coe_le_coe.1 ((mx w hw).trans ((inv_mul_eq_one₀ (by simpa)).1 z1).le)⟩
  unit h := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, e, m⟩ := X.exists_unit_two hL h {x}
    exact ⟨_, in_cast (ofChart hL c).mem e, ((mem_tube hL).1 (m x (by simp))).2⟩
  normal h S hS f hf := by
    obtain ⟨θ, hθ, rfl⟩ := exists_int hL hf
    refine AddSubmonoid.closure_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (X.isInt_mul_eq hL h hθ)
    · rintro _ ⟨a, b, ha, hb, rfl⟩; rw [normalizedValue_sixteen_smul_mul]; exact hS _ (in_int hL ha) _ (in_int hL hb)
    · convert S.zero_mem; ext; simp [normalisedValue]
    · rw [normalizedValue_add_fun]; exact add_mem ha hb
  null d hd c := by
    obtain ⟨c, rfl⟩ := ofChart_surj hL c
    obtain ⟨d, rfl⟩ := (ofChart_surj hL).comp_left d
    obtain ⟨m, s, g, hg, eq⟩ := X.nullstellensatz hL c d (fun z _ => mem_iUnion.2 ((hd.gen z).imp fun _ => (mem_gen hL).2))
      fun x hx => mem_iUnion.2 ((hd.tube x (hL.le hx.1)).imp fun _ h => (mem_tube hL).2 ⟨hL.le hx.1, h⟩)
    refine ⟨m, ?_⟩
    show normalisedValue c.H c.θ ^ m ∈ _
    rw [normalizedValue_pow_fun, eq]; exact normalisedValue_sum_mem_chartIdealDegree (d := ofChart hL ∘ d) (fun i => rfl) (fun i => in_int hL (hg i)) s
  reg c G r b := by
    obtain ⟨c, rfl⟩ := ofChart_surj hL c
    simp only [← mem_gen] at r ⊢
    obtain ⟨m, a, ha, e⟩ := (X.isFn_iff hL c).2 ⟨r, fun x hx => ((mem_tube hL).1 hx).elim (b x)⟩
    exact ⟨m, _, in_int hL ha, fun z hz => by simp only [ofChart]; rw [← normalisedValue_pow, normalizedValue_div]; exact e z hz⟩

end ArtinSoluble.Z.K.CechAcyclicity

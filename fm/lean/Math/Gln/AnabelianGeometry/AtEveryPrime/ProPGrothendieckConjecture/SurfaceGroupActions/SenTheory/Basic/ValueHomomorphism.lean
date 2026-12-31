import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) {V : X.ValuationRings} (hV : IsPlaceTrivialOnConstants ℚ_[p] V) {f g : X.Ω}

def bas_e_atEveryPrime : V →+* Qb p := ((ev p X hp).1 V hV).1.choose

theorem bas_e_apply_atEveryPrime (f : V) : bas_e_atEveryPrime ev hp hV f = X.ev V f := (((ev p X hp).1 V hV).1.choose_spec f).1
include ev hp hV

theorem bas_ev_c_atEveryPrime (a : Qb p) : X.ev V (X.c a) = a := ((ev p X hp).1 V hV).2.1 a

theorem bas_ev_zero_atEveryPrime : X.ev V 0 = 0 := by simpa using bas_ev_c_atEveryPrime ev hp hV 0

theorem bas_ev_add_atEveryPrime (hf : f ∈ V) (hg : g ∈ V) : X.ev V (f + g) = X.ev V f + X.ev V g := by
  have h := map_add (bas_e_atEveryPrime ev hp hV) ⟨f, hf⟩ ⟨g, hg⟩
  simp only [bas_e_apply_atEveryPrime] at h
  exact h

theorem bas_ev_neg_atEveryPrime (hf : f ∈ V) : X.ev V (-f) = -X.ev V f := by
  have h := map_neg (bas_e_atEveryPrime ev hp hV) ⟨f, hf⟩
  simp only [bas_e_apply_atEveryPrime] at h
  exact h

theorem bas_ev_mul_atEveryPrime (hf : f ∈ V) (hg : g ∈ V) : X.ev V (f * g) = X.ev V f * X.ev V g := by
  have h := map_mul (bas_e_atEveryPrime ev hp hV) ⟨f, hf⟩ ⟨g, hg⟩
  simp only [bas_e_apply_atEveryPrime] at h
  exact h

theorem bas_ev_pow_atEveryPrime (hf : f ∈ V) (n : ℕ) : X.ev V (f ^ n) = X.ev V f ^ n := by
  have h := map_pow (bas_e_atEveryPrime ev hp hV) ⟨f, hf⟩ n
  simp only [bas_e_apply_atEveryPrime] at h
  exact h

theorem bas_ev_sum_atEveryPrime {ι : Type*} (s : Finset ι) {u : ι → X.Ω} (hu : ∀ i ∈ s, u i ∈ V) : X.ev V (∑ i ∈ s, u i) = ∑ i ∈ s, X.ev V (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bas_ev_zero_atEveryPrime ev hp hV
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ V := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bas_ev_add_atEveryPrime ev hp hV (hu a (Finset.mem_insert_self _ _)) (sum_mem hs), ih hs]

theorem isPlace_smul₂_atEveryPrime (s : X.Au) : IsPlaceTrivialOnConstants ℚ_[p] (s • V) := (((ev p X hp).1 V hV).2.2.1 s).1

theorem bas_ev_smul_atEveryPrime (s : X.Au) (hf : f ∈ V) : X.ev (s • V) (s f) = X.res s (X.ev V f) := (((ev p X hp).1 V hV).2.2.1 s).2 f hf

theorem bas_eq_of_pow_atEveryPrime (hf : f ∈ V) (hg : g ∈ V) {n : ℕ} (hn : n ≠ 0) (h : f ^ n = g ^ n) (he : X.ev V f = X.ev V g) (h0 : X.ev V g ≠ 0) : f = g := by
  have h1 := geom_sum₂_mul f g n
  rw [h, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h2 => ?_
  have h3 := bas_ev_sum_atEveryPrime ev hp hV (Finset.range n) (u := fun i => f ^ i * g ^ (n - 1 - i)) fun i _ => mul_mem (pow_mem hf _) (pow_mem hg _)
  rw [h2, bas_ev_zero_atEveryPrime ev hp hV, Finset.sum_congr rfl fun i _ => by
    rw [bas_ev_mul_atEveryPrime ev hp hV (pow_mem hf _) (pow_mem hg _), bas_ev_pow_atEveryPrime ev hp hV hf, bas_ev_pow_atEveryPrime ev hp hV hg, he], geom_sum₂_self] at h3
  exact mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h0) h3.symm

end

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
variable {c} {f g : X.Ω} {M N : ℝ}
variable (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p)
include ev hp

theorem placesOver_point_nonempty_atEveryPrime (z : Qb p) : (X.PP (c.τ 0) {z}).Nonempty := (((ev p X hp).2 _ c.tr).2.1 z).1

variable (c) in
theorem chart_Y0_nonempty_atEveryPrime : c.Y0.Nonempty := by
  obtain ⟨z, hz⟩ := (bas_Z0_infinite c).nonempty
  obtain ⟨V, h⟩ := placesOver_point_nonempty_atEveryPrime (c := c) ev hp z
  exact ⟨V, h.1, h.2.1, h.2.2 ▸ hz⟩

variable (c) in
theorem bas_Y_nonempty_atEveryPrime : c.Y.Nonempty := (chart_Y0_nonempty_atEveryPrime c ev hp).mono (chart_Y0_subset_Y c)

theorem bas_ev_T_smul_atEveryPrime {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (hV : V ∈ c.Y) : c.τ 0 ∈ s • V ∧ X.ev (s • V) (c.τ 0) = X.res s (X.ev V (c.τ 0)) := by
  have h1 := bas_ev_smul_atEveryPrime ev hp hV.1 s hV.2.1
  have h2 := (bas_smul_mem (s := s)).2 hV.2.1
  rw [(bas_mem_G c).1 hs] at h1 h2
  exact ⟨h2, h1⟩

theorem bas_smul_Y_atEveryPrime {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (hV : V ∈ c.Y) : s • V ∈ c.Y :=
  ⟨isPlace_smul₂_atEveryPrime ev hp hV.1 s, (bas_ev_T_smul_atEveryPrime ev hp hs hV).1, (bas_ev_T_smul_atEveryPrime ev hp hs hV).2 ▸ bas_Z_gal c _ hV.2.2⟩

theorem smul_mem_chart_Y0_atEveryPrime {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (hV : V ∈ c.Y0) : s • V ∈ c.Y0 := by
  have h := bas_smul_Y_atEveryPrime ev hp hs (chart_Y0_subset_Y c hV)
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rw [(bas_ev_T_smul_atEveryPrime ev hp hs (chart_Y0_subset_Y c hV)).2]
  simpa using hV.2.2.2

theorem bas_ev_τ_atEveryPrime {V : X.ValuationRings} (hV : V ∈ c.Y) (m : ℕ) : X.ev V (c.τ m) ^ p ^ m = X.ev V (c.τ 0) := by
  rw [← bas_ev_pow_atEveryPrime ev hp hV.1 (bas_τ_mem c hV m), bas_τ_pow]

theorem bas_ev_τ_ne_atEveryPrime {V : X.ValuationRings} (hV : V ∈ c.Y0) (m : ℕ) : X.ev V (c.τ m) ≠ 0 := fun h => hV.2.2.2 (by
  rw [← bas_ev_τ_atEveryPrime ev hp (chart_Y0_subset_Y c hV) m, h, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]; rfl)

theorem bas_Bd_nonneg_atEveryPrime (h : c.Bd f M) : 0 ≤ M := by
  obtain ⟨V, hV⟩ := bas_Y_nonempty_atEveryPrime c ev hp
  exact (norm_nonneg _).trans (h V hV).2

theorem bas_Bd_add_atEveryPrime (hf : c.Bd f M) (hg : c.Bd g N) : c.Bd (f + g) (max M N) := fun V hV => ⟨add_mem (hf V hV).1 (hg V hV).1, by
  rw [bas_ev_add_atEveryPrime ev hp hV.1 (hf V hV).1 (hg V hV).1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hf V hV).2 (hg V hV).2)⟩

theorem bas_Bd_neg_atEveryPrime (hf : c.Bd f M) : c.Bd (-f) M := fun V hV => ⟨neg_mem (hf V hV).1, by
  rw [bas_ev_neg_atEveryPrime ev hp hV.1 (hf V hV).1, norm_neg]; exact (hf V hV).2⟩

theorem bas_Bd_mul_atEveryPrime (hf : c.Bd f M) (hg : c.Bd g N) : c.Bd (f * g) (M * N) := fun V hV => ⟨mul_mem (hf V hV).1 (hg V hV).1, by
  rw [bas_ev_mul_atEveryPrime ev hp hV.1 (hf V hV).1 (hg V hV).1, norm_mul]
  exact mul_le_mul (hf V hV).2 (hg V hV).2 (norm_nonneg _) (bas_Bd_nonneg_atEveryPrime ev hp hf)⟩

theorem bas_Bd_c_atEveryPrime (a : Qb p) : c.Bd (X.c a) ‖a‖ := fun V hV => ⟨bas_c_mem hV.1 a, by rw [bas_ev_c_atEveryPrime ev hp hV.1]⟩

theorem bas_Bd_c_iff_atEveryPrime {a : Qb p} : c.Bd (X.c a) M ↔ ‖a‖ ≤ M := by
  obtain ⟨V, hV⟩ := bas_Y_nonempty_atEveryPrime c ev hp
  exact ⟨fun h => bas_ev_c_atEveryPrime ev hp hV.1 a ▸ (h V hV).2, bas_Bd_mono (bas_Bd_c_atEveryPrime ev hp a)⟩

theorem bas_Bd_zero_atEveryPrime (hM : 0 ≤ M) : c.Bd 0 M := by simpa using (bas_Bd_c_iff_atEveryPrime (c := c) ev hp (a := 0)).2 (by simpa using hM)

theorem bas_Bd_one_atEveryPrime : c.Bd 1 1 := by simpa using bas_Bd_c_atEveryPrime (c := c) ev hp 1

theorem bas_Bd_smul_atEveryPrime {s : X.Au} (hs : s ∈ c.G) (h : c.Bd f M) : c.Bd (s f) M := fun V hV => by
  have h1 := bas_smul_Y_atEveryPrime ev hp (inv_mem hs) hV
  have h2 := bas_ev_smul_atEveryPrime ev hp h1.1 s (h _ h1).1
  have h3 := (bas_smul_mem (s := s)).2 (h _ h1).1
  rw [smul_inv_smul] at h2 h3
  exact ⟨h3, by rw [h2, bas_norm_gal]; exact (h _ h1).2⟩

theorem map_mem_unramified_atEveryPrime {s : X.Au} (hs : s ∈ c.G) (h : f ∈ c.UnramifiedElements) : s f ∈ c.UnramifiedElements := fun V hV t ht hVt => by
  have h1 := h _ (smul_mem_chart_Y0_atEveryPrime ev hp (inv_mem hs) hV) (s⁻¹ * t * s) (mem_pointwiseFixer_iff₂.2 ?_) (by rw [mul_smul, mul_smul, smul_inv_smul, hVt])
  · simpa using congrArg s h1
  · rintro _ (rfl | ⟨a, rfl⟩)
    · have h2 := (bas_mem_G c).1 hs
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, mem_pointwiseFixer_iff₂.1 ht _ (Or.inl rfl), (bas_mem_G c).1 (inv_mem hs)]
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, bas_s_c, mem_pointwiseFixer_iff₂.1 ht _ (Or.inr ⟨_, rfl⟩), ← bas_s_c]; simp

theorem tau_mem_unramified_atEveryPrime (m : ℕ) : c.τ m ∈ c.UnramifiedElements := fun V hV s hs h => by
  have hm := bas_τ_mem c (chart_Y0_subset_Y c hV) m
  have h1 := bas_ev_smul_atEveryPrime ev hp hV.1 s hm
  have h2 := (bas_smul_mem (s := s)).2 hm
  rw [h] at h1 h2
  rw [bas_res_eq_one.2 (mem_pointwiseFixer_iff₂.2 fun x hx => mem_pointwiseFixer_iff₂.1 hs x (Or.inr hx))] at h1
  refine bas_eq_of_pow_atEveryPrime ev hp hV.1 h2 hm (pow_ne_zero m (Fact.out : p.Prime).ne_zero) ?_ h1 (bas_ev_τ_ne_atEveryPrime ev hp hV m)
  rw [← map_pow, bas_τ_pow, mem_pointwiseFixer_iff₂.1 hs _ (Or.inl rfl)]

theorem const_mem_boundedUnramified_atEveryPrime (a : Qb p) : X.c a ∈ c.Rb := ⟨const_mem_unramified c a, _, bas_Bd_c_atEveryPrime ev hp a⟩

theorem map_mem_boundedUnramified_atEveryPrime {s : X.Au} (hs : s ∈ c.G) (h : f ∈ c.Rb) : s f ∈ c.Rb := ⟨map_mem_unramified_atEveryPrime ev hp hs h.1, h.2.imp fun _ => bas_Bd_smul_atEveryPrime ev hp hs⟩

variable (c) in
def boundedUnramifiedSubring₂AtEveryPrime : Subring X.Ω where
  carrier := c.Rb
  mul_mem' := fun ⟨h, _, h'⟩ ⟨k, _, k'⟩ => ⟨(unramifiedSubfield c).mul_mem h k, _, bas_Bd_mul_atEveryPrime ev hp h' k'⟩
  add_mem' := fun ⟨h, _, h'⟩ ⟨k, _, k'⟩ => ⟨(unramifiedSubfield c).add_mem h k, _, bas_Bd_add_atEveryPrime ev hp h' k'⟩
  one_mem' := ⟨(unramifiedSubfield c).one_mem, _, bas_Bd_one_atEveryPrime ev hp⟩
  zero_mem' := ⟨(unramifiedSubfield c).zero_mem, _, bas_Bd_zero_atEveryPrime ev hp le_rfl⟩
  neg_mem' := fun ⟨h, _, h'⟩ => ⟨(unramifiedSubfield c).neg_mem h, _, bas_Bd_neg_atEveryPrime ev hp h'⟩

end

end ProPGrothendieck.SenTheoryCharts

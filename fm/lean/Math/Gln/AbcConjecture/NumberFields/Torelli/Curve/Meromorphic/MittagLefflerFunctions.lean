import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology Classical

namespace MittagLefflerFunctions

private def poleOrd (o : WithTop ℤ) : ℕ := (-(o.untopD 0)).toNat

private theorem nonneg_of_poleOrd_eq_zero {o : WithTop ℤ} (h : poleOrd o = 0) : 0 ≤ o := by
  induction o using WithTop.recTopCoe with
  | top => exact le_top
  | coe n =>
    simp only [poleOrd, WithTop.untopD_coe] at h
    exact_mod_cast (show (0 : ℤ) ≤ n by omega)

private theorem poleOrd_eq_zero_of_nonneg {o : WithTop ℤ} (h : 0 ≤ o) : poleOrd o = 0 := by
  induction o using WithTop.recTopCoe with
  | top => simp [poleOrd]
  | coe n =>
    have : (0 : ℤ) ≤ n := by exact_mod_cast h
    simp only [poleOrd, WithTop.untopD_coe]
    omega

private theorem eq_of_poleOrd_pos {o : WithTop ℤ} (h : 0 < poleOrd o) :
    o = ((-(poleOrd o : ℤ) : ℤ) : WithTop ℤ) := by
  induction o using WithTop.recTopCoe with
  | top => simp [poleOrd] at h
  | coe n =>
    simp only [poleOrd, WithTop.untopD_coe] at h ⊢
    congr 1
    omega

private theorem poleOrd_antitone {o o' : WithTop ℤ} (h : o ≤ o') : poleOrd o' ≤ poleOrd o := by
  induction o' using WithTop.recTopCoe with
  | top => simp [poleOrd]
  | coe n =>
    induction o using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe k =>
      have : k ≤ n := by exact_mod_cast h
      simp only [poleOrd, WithTop.untopD_coe]
      omega

private theorem poleOrd_lt {o : WithTop ℤ} {k : ℕ} (hk : 0 < k) (h : ((-(k : ℤ) : ℤ) : WithTop ℤ) < o) :
    poleOrd o < k := by
  induction o using WithTop.recTopCoe with
  | top => simpa [poleOrd] using hk
  | coe n =>
    have : -(k : ℤ) < n := by exact_mod_cast h
    simp only [poleOrd, WithTop.untopD_coe]
    omega

private theorem min_le_order_sub_mul {u v : ℂ → ℂ} {c : ℂ} (hu : MeromorphicAt u c)
    (hv : MeromorphicAt v c) (t : ℂ) :
    min (meromorphicOrderAt u c) (meromorphicOrderAt v c) ≤
      meromorphicOrderAt (fun z => u z - t * v z) c := by
  have hw : MeromorphicAt (fun z => -(t * v z)) c := by fun_prop
  have hord : meromorphicOrderAt v c ≤ meromorphicOrderAt (fun z => -(t * v z)) c := by
    rw [← meromorphicOrderAt_fun_neg]
    by_cases ht : t = 0
    · have h0 : meromorphicOrderAt (fun z => t * v z) c = ⊤ :=
        meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun z => by simp [ht])
      rw [h0]; exact le_top
    · rw [show (fun z => t * v z) = t • v from rfl,
        meromorphicOrderAt_const_smul_eq_meromorphicOrderAt ht]
  have key := meromorphicOrderAt_add hu hw
  have e : u + (fun z => -(t * v z)) = fun z => u z - t * v z := by
    funext z; simp [sub_eq_add_neg]
  rw [e] at key
  exact le_trans (min_le_min le_rfl hord) key

private theorem exists_order_lt_sub_mul {u v : ℂ → ℂ} {c : ℂ} {n : ℤ} (hu : MeromorphicAt u c)
    (hv : MeromorphicAt v c) (hun : meromorphicOrderAt u c = n)
    (hvn : meromorphicOrderAt v c = n) :
    ∃ t : ℂ, (n : WithTop ℤ) < meromorphicOrderAt (fun z => u z - t * v z) c := by
  obtain ⟨φ, hφ, -, hφe⟩ := (meromorphicOrderAt_eq_int_iff hu).1 hun
  obtain ⟨ψ, hψ, hψ0, hψe⟩ := (meromorphicOrderAt_eq_int_iff hv).1 hvn
  refine ⟨φ c / ψ c, ?_⟩
  set t := φ c / ψ c
  have hw : AnalyticAt ℂ (fun z => φ z - t * ψ z) c := hφ.sub (analyticAt_const.mul hψ)
  have hw0 : (fun z => φ z - t * ψ z) c = 0 := by
    simp [t, div_mul_cancel₀ _ hψ0]
  have hpos : 0 < meromorphicOrderAt (fun z => φ z - t * ψ z) c := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hw.meromorphicAt]
    have := hw.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
    have hw0' : φ c - t * ψ c = 0 := hw0
    rwa [hw0'] at this
  have e : (fun z => u z - t * v z) =ᶠ[𝓝[≠] c] fun z => (z - c) ^ n * (φ z - t * ψ z) := by
    filter_upwards [hφe, hψe] with z h1 h2
    rw [h1, h2, smul_eq_mul, smul_eq_mul]
    ring
  rw [meromorphicOrderAt_congr e]
  show (n : WithTop ℤ) < meromorphicOrderAt (((· - c) ^ n) * fun z => φ z - t * ψ z) c
  rw [meromorphicOrderAt_mul (by fun_prop) hw.meromorphicAt, meromorphicOrderAt_zpow_id_sub_const]
  induction h : meromorphicOrderAt (fun z => φ z - t * ψ z) c using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [h] at hpos
    have : (0 : ℤ) < k := by exact_mod_cast hpos
    exact_mod_cast (show n < n + k by omega)

section Places
variable {F X : Type} [Field F] [Algebra ℂ F] (V : Places F X)

private theorem sum_single_apply (E : Finset X) (Q : X) :
    (∑ P ∈ E, Finsupp.single P (1 : ℤ)) Q = if Q ∈ E then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem divisor_zero_eq_zero : V.dv 0 = 0 := by
  simpa using V.const 0

private theorem order_add_nonneg {f f' : F} {P : X} (hf : 0 ≤ V.dv f P) (hf' : 0 ≤ V.dv f' P) :
    0 ≤ V.dv (f + f') P := by
  by_cases h0 : f = 0
  · simpa [h0] using hf'
  by_cases h0' : f' = 0
  · simpa [h0'] using hf
  by_cases hs : f + f' = 0
  · simp [hs, divisor_zero_eq_zero]
  exact le_trans (le_min hf hf') (V.add f f' P h0 h0' hs)

private theorem order_smul_nonneg {f : F} {P : X} (hf : 0 ≤ V.dv f P) (t : ℂ) : 0 ≤ V.dv (t • f) P := by
  by_cases ht : t = 0
  · simp [ht, divisor_zero_eq_zero]
  by_cases h0 : f = 0
  · simp [h0, divisor_zero_eq_zero]
  rw [Algebra.smul_def, V.mul _ _ (by simpa using ht) h0, V.const, zero_add]
  exact hf

private theorem degree_sum_single (E : Finset X) :
    (∑ P ∈ E, Finsupp.single P (1 : ℤ)).degree = E.card := by
  rw [map_sum]
  simp [Finsupp.degree_single]

variable [UptoMLForm] [Nonempty X] {g : ℕ} {K : X →₀ ℤ}

private theorem exists_points [Infinite X] (hRR : V.PlacesRiemannRoch g K) (T : Finset X) :
    ∃ E : Finset X, E.card = g ∧ Disjoint E T ∧ V.l (K - ∑ P ∈ E, Finsupp.single P 1) = 0 := by
  have step : ∀ j ≤ g, ∃ E : Finset X, E.card = j ∧ Disjoint E T ∧
      V.l (K - ∑ P ∈ E, Finsupp.single P 1) = g - j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅, by simp, by simp, by simpa using Places.PlacesRiemannRoch.l_canonical V hRR⟩
    | succ j ih =>
      intro hj
      obtain ⟨E, hc, hd, hl⟩ := ih (by omega)
      obtain ⟨f, hf0, hf⟩ := (Places.l_pos_iff V).1 (show 0 < V.l (K - ∑ P ∈ E, Finsupp.single P 1)
        by omega)
      obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset
        ((V.dv f + (K - ∑ P ∈ E, Finsupp.single P 1)).support ∪ T ∪ E)
      simp only [Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hP
      obtain ⟨⟨hPz, hPT⟩, hPE⟩ := hP
      have hlt := (Places.l_lt_iff V P).2 ⟨f, hf0, hf, by simpa using hPz⟩
      have hle := Places.l_add_single V (K - ∑ P ∈ E, Finsupp.single P 1 - Finsupp.single P 1) P
      rw [sub_add_cancel] at hle
      refine ⟨insert P E, by rw [Finset.card_insert_of_notMem hPE, hc],
        Finset.disjoint_insert_left.2 ⟨hPT, hd⟩, ?_⟩
      rw [Finset.sum_insert hPE, show K - (Finsupp.single P 1 + ∑ P ∈ E, Finsupp.single P 1) =
        K - ∑ P ∈ E, Finsupp.single P 1 - Finsupp.single P 1 by abel]
      omega
  obtain ⟨E, hc, hd, hl⟩ := step g le_rfl
  exact ⟨E, hc, hd, by simpa using hl⟩

private theorem exists_exact_pole (hRR : V.PlacesRiemannRoch g K) {E : Finset X} (hcard : E.card = g)
    (hl : V.l (K - ∑ P ∈ E, Finsupp.single P 1) = 0) {Q : X} (hQ : Q ∉ E) {k : ℤ} (hk : 1 ≤ k) :
    ∃ f ≠ 0, 0 ≤ V.dv f + (∑ P ∈ E, Finsupp.single P 1) + Finsupp.single Q k ∧ V.dv f Q = -k := by
  set ED := ∑ P ∈ E, Finsupp.single P (1 : ℤ) with hED
  have dim : ∀ j : ℤ, 0 ≤ j → (V.l (ED + Finsupp.single Q j) : ℤ) = j + 1 := by
    intro j hj
    have h0 : V.l (K - (ED + Finsupp.single Q j)) = 0 := by
      have := Places.l_mono V (show K - (ED + Finsupp.single Q j) ≤ K - ED from
        sub_le_sub_left (le_add_of_nonneg_right (Finsupp.single_nonneg.2 hj)) K)
      omega
    have := hRR.2 (ED + Finsupp.single Q j)
    rw [h0, map_add, degree_sum_single, Finsupp.degree_single, hcard] at this
    push_cast at this
    linarith
  have h1 := dim k (by omega)
  have h2 := dim (k - 1) (by omega)
  have e : ED + Finsupp.single Q k - Finsupp.single Q 1 = ED + Finsupp.single Q (k - 1) := by
    rw [Finsupp.single_sub]; abel
  obtain ⟨f, hf0, hf, hQf⟩ := (Places.l_lt_iff V Q (D := ED + Finsupp.single Q k)).1
    (by rw [e]; omega)
  refine ⟨f, hf0, by simpa [add_assoc] using hf, ?_⟩
  have : ED Q = 0 := by simp [hED, sum_single_apply, hQ]
  simp only [Finsupp.coe_add, Pi.add_apply, this, Finsupp.single_eq_same, zero_add] at hQf
  omega

private theorem exists_form_div (hRR : V.PlacesRiemannRoch g K) {E : Finset X} (hcard : E.card = g)
    (hl : V.l (K - ∑ P ∈ E, Finsupp.single P 1) = 0) {R : X} (hR : R ∈ E) :
    ∃ f ≠ 0, 0 ≤ V.dv f + (K - (∑ P ∈ E, Finsupp.single P 1) + Finsupp.single R 1) ∧
      V.dv f R + (K - (∑ P ∈ E, Finsupp.single P 1) + Finsupp.single R 1 : X →₀ ℤ) R = 0 := by
  set D0 := ∑ P ∈ E.erase R, Finsupp.single P (1 : ℤ)
  have hsplit : (∑ P ∈ E, Finsupp.single P (1 : ℤ)) = Finsupp.single R 1 + D0 :=
    (Finset.add_sum_erase E _ hR).symm
  have hD0 : 0 ≤ D0 := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.2 zero_le_one
  have hpos : 1 ≤ V.l D0 := by
    have := Places.l_mono V hD0
    rw [Places.l_zero] at this
    exact this
  have hg : 1 ≤ g := by
    rw [← hcard]; exact Finset.card_pos.2 ⟨R, hR⟩
  have hrr := hRR.2 D0
  rw [degree_sum_single, Finset.card_erase_of_mem hR, hcard] at hrr
  have eK : K - D0 = K - (∑ P ∈ E, Finsupp.single P 1) + Finsupp.single R 1 := by
    rw [hsplit]; abel
  rw [eK] at hrr
  have hcast : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  rw [hcast] at hrr
  apply (Places.l_lt_iff V R).1
  rw [add_sub_cancel_right, hl]
  omega

end Places

variable [UptoMLForm]

private def Fits {S : Surf} (Φ : S.MeromorphicFunctionField₃) (U : Finset S.C) (m : S.C → ℂ → ℂ) (f : Φ.F) : Prop :=
  (∀ P ∈ U, 0 ≤ meromorphicOrderAt (S.rd 0 0 (Φ.r f) P - m P) (S.pt P)) ∧
    ∀ P ∉ U, 0 ≤ Φ.V.dv f P

omit [UptoMLForm] in
private theorem chartCoeff_eventuallyEq_of_cofinite {S : Surf} {a b : S.C → ℂ} (h : a =ᶠ[cofinite] b) (P : S.C) :
    S.rd 0 0 a P =ᶠ[𝓝[≠] S.pt P] S.rd 0 0 b P := by
  exact Surf.chartCoeff_congr_punctured (h.filter_mono (Surf.nhdsNE_le_cofinite P))

omit [UptoMLForm] in
private theorem meromorphicOrderAt_chartCoeff_eq_divisor {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} (hf : f ≠ 0) (P : S.C) :
    meromorphicOrderAt (S.rd 0 0 (Φ.r f) P) (S.pt P) = Φ.V.dv f P := by
  exact (Φ.div f hf).2 P

omit [UptoMLForm] in
private theorem meromorphicAt_chartCoeff_function {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F) (P : S.C) :
    MeromorphicAt (S.rd 0 0 (Φ.r f) P) (S.pt P) := by
  exact (Φ.nice f).1 P

omit [UptoMLForm] in
private theorem planeResidue_mul_eq_zero {S : Surf} {u : ℂ → ℂ} {b : S.C → ℂ} {P : S.C}
    (hu : MeromorphicAt u (S.pt P)) (hb : S.HolAt 1 b P)
    (h : 0 ≤ meromorphicOrderAt u (S.pt P) + S.ord 1 b P) :
    planeResidue (u * S.rd 1 0 b P) (S.pt P) = 0 := by
  have hb' : MeromorphicAt (S.rd 1 0 b P) (S.pt P) := hb.merAt
  apply planeResidue_eq_zero_of_order_nonneg (hu.mul hb')
  rw [meromorphicOrderAt_mul hu hb']
  exact h

private theorem sum_planeResidue_function_mul_form {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F) (U : Finset S.C)
    (hf : ∀ P ∉ U, 0 ≤ Φ.V.dv f P) {b : S.C → ℂ} (hb : ∀ P, S.HolAt 1 b P) :
    ∑ P ∈ U, planeResidue (S.rd 0 0 (Φ.r f) P * S.rd 1 0 b P) (S.pt P) = 0 := by
  have hmer : S.IsMeromorphicTensor 1 (fun Q => Φ.r f Q * b Q) := fun P => ((Φ.nice f).1 P).fun_mul (hb P).merAt
  have key := Surf.sum_res hmer U
    (fun P hP => (((Φ.holAt_iff f P).2 (hf P hP)).fun_mul (hb P)).ord_nonneg)
  refine (Finset.sum_congr rfl fun P _ => ?_).trans key
  show planeResidue _ _ = planeResidue _ _
  congr 1
  funext z
  unfold Surf.rd
  rw [Pi.mul_apply, Surf.pull_fun_mul, Surf.pull_zero]

private theorem pairing_sub {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F) (t : ℂ) (U : Finset S.C)
    (hf : ∀ P ∉ U, 0 ≤ Φ.V.dv f P) {m : S.C → ℂ → ℂ} (hm : ∀ P ∈ U, MeromorphicAt (m P) (S.pt P))
    {b : S.C → ℂ} (hb : ∀ P, S.HolAt 1 b P)
    (h : ∑ P ∈ U, planeResidue (m P * S.rd 1 0 b P) (S.pt P) = 0) :
    ∑ P ∈ U, planeResidue ((fun z => m P z - t * S.rd 0 0 (Φ.r f) P z) * S.rd 1 0 b P) (S.pt P) = 0 := by
  have hfb := sum_planeResidue_function_mul_form Φ f U hf hb
  have e : ∀ P ∈ U, planeResidue ((fun z => m P z - t * S.rd 0 0 (Φ.r f) P z) * S.rd 1 0 b P) (S.pt P) =
      planeResidue (m P * S.rd 1 0 b P) (S.pt P) -
        t * planeResidue (S.rd 0 0 (Φ.r f) P * S.rd 1 0 b P) (S.pt P) := by
    intro P hP
    have h1 : MeromorphicAt (m P * S.rd 1 0 b P) (S.pt P) := (hm P hP).mul (hb P).merAt
    have h2 : MeromorphicAt (S.rd 0 0 (Φ.r f) P * S.rd 1 0 b P) (S.pt P) :=
      (meromorphicAt_chartCoeff_function Φ f P).mul (hb P).merAt
    have h3 : MeromorphicAt (fun u => -t * (S.rd 0 0 (Φ.r f) P * S.rd 1 0 b P) u) (S.pt P) :=
      (MeromorphicAt.const (-t) _).mul h2
    calc planeResidue ((fun z => m P z - t * S.rd 0 0 (Φ.r f) P z) * S.rd 1 0 b P) (S.pt P)
        = planeResidue (fun u => (m P * S.rd 1 0 b P) u +
            -t * (S.rd 0 0 (Φ.r f) P * S.rd 1 0 b P) u) (S.pt P) := by
          congr 1; funext u; simp only [Pi.mul_apply]; ring
      _ = _ := by rw [planeResidue_add h1 h3, planeResidue_const_mul h2]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, h, hfb]
  simp

private theorem fits_add {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f f' : Φ.F} (t : ℂ) {U : Finset S.C}
    (hf : ∀ P ∉ U, 0 ≤ Φ.V.dv f P) {m : S.C → ℂ → ℂ}
    (h : Fits Φ U (fun P z => m P z - t * S.rd 0 0 (Φ.r f) P z) f') :
    Fits Φ U m (f' + t • f) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun P hP => ?_, fun P hP => ?_⟩
  · have e1 : Φ.r (f' + t • f) =ᶠ[cofinite] Φ.r f' + fun Q => t * Φ.r f Q :=
      (Φ.add f' (t • f)).trans (EventuallyEq.rfl.add (Surf.MeromorphicFunctionField₃.r_smul Φ t f))
    have e2 := chartCoeff_eventuallyEq_of_cofinite e1 P
    have e3 : S.rd 0 0 (Φ.r (f' + t • f)) P - m P =ᶠ[𝓝[≠] S.pt P]
        S.rd 0 0 (Φ.r f') P - (fun z => m P z - t * S.rd 0 0 (Φ.r f) P z) := by
      filter_upwards [e2] with z hz
      simp only [Pi.sub_apply, hz]
      simp only [Surf.chartCoeff_type_zero_zero, Pi.add_apply]
      ring
    rw [meromorphicOrderAt_congr e3]
    exact h1 P hP
  · exact order_add_nonneg Φ.V (h2 P hP) (order_smul_nonneg Φ.V (hf P hP) t)

private theorem exists_test_form {S : Surf} {g : ℕ} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {K : S.C →₀ ℤ}
    (ha : S.IsDiv 1 a K) (hRR : Φ.V.PlacesRiemannRoch g K) {E : Finset S.C} (hcard : E.card = g)
    (hl : Φ.V.l (K - ∑ P ∈ E, Finsupp.single P 1) = 0) {R : S.C} (hR : R ∈ E) :
    ∃ b, (∀ P, S.HolAt 1 b P) ∧ (∀ P ∈ E, P ≠ R → 1 ≤ S.ord 1 b P) ∧ S.ord 1 b R = 0 := by
  obtain ⟨f, hf0, h1, h2⟩ := exists_form_div Φ.V hRR hcard hl hR
  obtain ⟨b, hbn, hbd, -⟩ := Surf.MeromorphicFunctionField₃.exists_tensor Φ ha hf0
  have hord : ∀ P, S.ord 1 b P = ((Φ.V.dv f + K) P : ℤ) := hbd.2
  have hED := sum_single_apply E
  have hval : ∀ P, 0 ≤ Φ.V.dv f P + (K P - (if P ∈ E then 1 else 0) + (if R = P then 1 else 0)) := by
    intro P
    have := Finsupp.le_def.1 h1 P
    simpa [hED, Finsupp.single_apply] using this
  have hR0 : Φ.V.dv f R + (K R - 1 + 1) = 0 := by
    simpa [hED, hR, Finsupp.single_apply] using h2
  refine ⟨b, fun P => hbn.2 P ?_, fun P hP hPR => ?_, ?_⟩
  · rw [hord P]
    have := hval P
    have : 0 ≤ Φ.V.dv f P + K P := by
      by_cases hPE : P ∈ E
      · rw [ite_eq_left hPE] at this
        split_ifs at this <;> omega
      · have hRP : R ≠ P := fun e => hPE (e ▸ hR)
        rw [ite_eq_right hPE, ite_eq_right hRP] at this
        omega
    exact_mod_cast this
  · rw [hord P]
    have := hval P
    have hRP : R ≠ P := fun e => hPR e.symm
    rw [ite_eq_left hP, ite_eq_right hRP] at this
    have : 1 ≤ Φ.V.dv f P + K P := by omega
    exact_mod_cast this
  · rw [hord R]
    have : Φ.V.dv f R + K R = 0 := by omega
    simp [this]

private theorem order_nonneg_of_pairing {S : Surf} {g : ℕ} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {K : S.C →₀ ℤ}
    (ha : S.IsDiv 1 a K) (hRR : Φ.V.PlacesRiemannRoch g K) {T E : Finset S.C} (hcard : E.card = g)
    (hl : Φ.V.l (K - ∑ P ∈ E, Finsupp.single P 1) = 0)
    {m : S.C → ℂ → ℂ} (hm : ∀ P ∈ T ∪ E, MeromorphicAt (m P) (S.pt P))
    (hT : ∀ P ∈ T, 0 ≤ meromorphicOrderAt (m P) (S.pt P))
    (hE : ∀ P ∈ E, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (m P) (S.pt P))
    (hpair : ∀ b, (∀ P, S.HolAt 1 b P) → ∑ P ∈ T ∪ E, planeResidue (m P * S.rd 1 0 b P) (S.pt P) = 0)
    {R : S.C} (hR : R ∈ E) : 0 ≤ meromorphicOrderAt (m R) (S.pt R) := by
  obtain ⟨b, hb, hbE, hbR⟩ := exists_test_form Φ ha hRR hcard hl hR
  have hsum := hpair b hb
  have hRU : R ∈ T ∪ E := Finset.mem_union_right _ hR
  rw [Finset.sum_eq_single_of_mem R hRU (fun P hP hPR => ?_)] at hsum
  · by_contra hneg
    have h1 := hE R hR
    have hne : meromorphicOrderAt (m R) (S.pt R) ≠ ⊤ := fun h => hneg (h ▸ le_top)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hn] at h1 hneg
    have hn1 : (-1 : ℤ) ≤ n := by exact_mod_cast h1
    have hn0 : ¬ (0 : ℤ) ≤ n := fun h => hneg (by exact_mod_cast h)
    have hm1 : meromorphicOrderAt (m R) (S.pt R) = ((-1 : ℤ) : WithTop ℤ) := by
      rw [← hn]; congr 1; omega
    apply planeResidue_ne_zero_of_simple_pole ((hm R hRU).mul (hb R).merAt) _ hsum
    rw [meromorphicOrderAt_mul (hm R hRU) (hb R).merAt, hm1]
    change _ + S.ord 1 b R = _
    rw [hbR]
    rfl
  · apply planeResidue_mul_eq_zero (hm P hP) (hb P)
    rcases Finset.mem_union.1 hP with hT' | hE'
    · exact add_nonneg (hT P hT') (hb P).ord_nonneg
    · have h1 := hE P hE'
      have h2 := hbE P hE' hPR
      calc (0 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) + 1 := rfl
        _ ≤ _ := add_le_add h1 h2

private theorem fits_zero {S : Surf} (Φ : S.MeromorphicFunctionField₃) {U : Finset S.C} {m : S.C → ℂ → ℂ}
    (hm : ∀ P ∈ U, 0 ≤ meromorphicOrderAt (m P) (S.pt P)) : Fits Φ U m 0 := by
  refine ⟨fun P hP => ?_, fun P _ => ?_⟩
  · have e : S.rd 0 0 (Φ.r 0) P - m P = -(m P) := by
      rw [Surf.MeromorphicFunctionField₃.r_zero]; funext z; simp [Surf.chartCoeff_type_zero_zero]
    rw [e, ← meromorphicOrderAt_neg]
    exact hm P hP
  · simp [divisor_zero_eq_zero]

private theorem exists_fits {S : Surf} {g : ℕ} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {K : S.C →₀ ℤ}
    (ha : S.IsDiv 1 a K) (hRR : Φ.V.PlacesRiemannRoch g K) {T E : Finset S.C} (hcard : E.card = g)
    (hdisj : Disjoint E T) (hl : Φ.V.l (K - ∑ P ∈ E, Finsupp.single P 1) = 0) :
    ∀ (n : ℕ) (m : S.C → ℂ → ℂ), ∑ P ∈ T, poleOrd (meromorphicOrderAt (m P) (S.pt P)) = n →
      (∀ P ∈ T ∪ E, MeromorphicAt (m P) (S.pt P)) →
      (∀ P ∈ E, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (m P) (S.pt P)) →
      (∀ b, (∀ P, S.HolAt 1 b P) → ∑ P ∈ T ∪ E, planeResidue (m P * S.rd 1 0 b P) (S.pt P) = 0) →
      ∃ f, Fits Φ (T ∪ E) m f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro m hn hm hE hpair
  by_cases h0 : ∀ P ∈ T, 0 ≤ meromorphicOrderAt (m P) (S.pt P)
  · refine ⟨0, fits_zero Φ fun P hP => ?_⟩
    rcases Finset.mem_union.1 hP with hP | hP
    · exact h0 P hP
    · exact order_nonneg_of_pairing Φ ha hRR hcard hl hm h0 hE hpair hP
  push Not at h0
  obtain ⟨Q, hQT, hQ⟩ := h0
  have hQE : Q ∉ E := fun h => Finset.disjoint_left.1 hdisj h hQT
  set k := poleOrd (meromorphicOrderAt (m Q) (S.pt Q)) with hk
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact absurd (nonneg_of_poleOrd_eq_zero h) (not_le.2 hQ)
    · exact h
  have hmQ : meromorphicOrderAt (m Q) (S.pt Q) = ((-(k : ℤ) : ℤ) : WithTop ℤ) :=
    eq_of_poleOrd_pos hkpos
  obtain ⟨f, hf0, hfD, hfQ⟩ :=
    exists_exact_pole Φ.V hRR hcard hl hQE (k := (k : ℤ)) (by omega)
  have hD : ∀ P, 0 ≤ Φ.V.dv f P + (if P ∈ E then 1 else 0) + (if Q = P then (k : ℤ) else 0) := by
    intro P
    have := hfD P
    simpa [Finsupp.add_apply, sum_single_apply, Finsupp.single_apply] using this
  have hoff : ∀ P ∉ T ∪ E, 0 ≤ Φ.V.dv f P := by
    intro P hP
    have hPE : P ∉ E := fun h => hP (Finset.mem_union_right _ h)
    have hPQ : Q ≠ P := fun h => hP (h ▸ Finset.mem_union_left _ hQT)
    simpa [hPE, hPQ] using hD P
  have hTo : ∀ P ∈ T, P ≠ Q → 0 ≤ Φ.V.dv f P := by
    intro P hP hPQ
    have hPE : P ∉ E := fun h => Finset.disjoint_left.1 hdisj h hP
    simpa [hPE, Ne.symm hPQ] using hD P
  have hEo : ∀ P ∈ E, -1 ≤ Φ.V.dv f P := by
    intro P hP
    have hPQ : Q ≠ P := fun h => hQE (h ▸ hP)
    have := hD P
    simp only [hP, hPQ, ↓reduceIte] at this
    omega
  obtain ⟨t, ht⟩ := exists_order_lt_sub_mul (hm Q (Finset.mem_union_left _ hQT))
    (meromorphicAt_chartCoeff_function Φ f Q) hmQ (by rw [meromorphicOrderAt_chartCoeff_eq_divisor Φ hf0, hfQ])
  have hmer : ∀ P ∈ T ∪ E,
      MeromorphicAt (fun z => m P z - t * S.rd 0 0 (Φ.r f) P z) (S.pt P) := by
    intro P hP
    have h1 := hm P hP
    have h2 := meromorphicAt_chartCoeff_function Φ f P
    fun_prop
  have hlt : ∑ P ∈ T, poleOrd (meromorphicOrderAt
      (fun z => m P z - t * S.rd 0 0 (Φ.r f) P z) (S.pt P)) < n := by
    rw [← hn]
    refine Finset.sum_lt_sum (fun P hP => ?_) ⟨Q, hQT, ?_⟩
    · by_cases hPQ : P = Q
      · subst hPQ
        exact (poleOrd_lt hkpos ht).le
      · have hmin := min_le_order_sub_mul (hm P (Finset.mem_union_left _ hP))
          (meromorphicAt_chartCoeff_function Φ f P) t
        refine (poleOrd_antitone hmin).trans ?_
        rcases min_cases (meromorphicOrderAt (m P) (S.pt P))
            (meromorphicOrderAt (S.rd 0 0 (Φ.r f) P) (S.pt P)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
        · rw [h1, poleOrd_eq_zero_of_nonneg]
          · exact Nat.zero_le _
          · rw [meromorphicOrderAt_chartCoeff_eq_divisor Φ hf0]
            exact_mod_cast hTo P hP hPQ
    · exact poleOrd_lt hkpos ht
  obtain ⟨f', hf'⟩ := ih _ hlt (fun P z => m P z - t * S.rd 0 0 (Φ.r f) P z) rfl hmer
    (fun P hP => (le_min (hE P hP) (by rw [meromorphicOrderAt_chartCoeff_eq_divisor Φ hf0]; exact_mod_cast hEo P hP)).trans
      (min_le_order_sub_mul (hm P (Finset.mem_union_right _ hP)) (meromorphicAt_chartCoeff_function Φ f P) t))
    (fun b hb => pairing_sub Φ f t _ hoff hm hb (hpair b hb))
  exact ⟨f' + t • f, fits_add Φ t hoff hf'⟩

private theorem mittagLefflerFun_of_rr {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ}
    (ha : S.IsDiv 1 a K) : S.MittagLefflerFunctionStatement := by
  intro T m hm hpair
  obtain ⟨Φ⟩ := S.exists_functionField₂
  have hRR : Φ.V.PlacesRiemannRoch g K := h Φ a K ha
  obtain ⟨E, hcard, hdisj, hl⟩ := exists_points Φ.V hRR T
  have hz : ∀ c : ℂ, meromorphicOrderAt (0 : ℂ → ℂ) c = ⊤ := fun c =>
    meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)
  have hm0 : ∀ P ∈ T ∪ E,
      MeromorphicAt ((fun P => if P ∈ T then m P else 0) P) (S.pt P) := by
    intro P hP
    by_cases hPT : P ∈ T
    · simpa [hPT] using hm P hPT
    · simp only [hPT, ↓reduceIte]
      exact (analyticAt_const (v := (0 : ℂ))).meromorphicAt
  have hE0 : ∀ P ∈ E, ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt ((fun P => if P ∈ T then m P else 0) P) (S.pt P) := by
    intro P hP
    have hPT : P ∉ T := fun h => Finset.disjoint_left.1 hdisj hP h
    simp only [hPT, ↓reduceIte, hz]
    exact le_top
  have hpair0 : ∀ b, (∀ P, S.HolAt 1 b P) → ∑ P ∈ T ∪ E,
      planeResidue ((fun P => if P ∈ T then m P else 0) P * S.rd 1 0 b P) (S.pt P) = 0 := by
    intro b hb
    rw [Finset.sum_union hdisj.symm]
    have h1 : ∑ P ∈ E, planeResidue ((fun P => if P ∈ T then m P else 0) P * S.rd 1 0 b P) (S.pt P)
        = 0 := by
      refine Finset.sum_eq_zero fun P hP => ?_
      have hPT : P ∉ T := fun h => Finset.disjoint_left.1 hdisj hP h
      simp only [hPT, ↓reduceIte, zero_mul]
      exact planeResidue_eq_zero_of_order_nonneg (analyticAt_const (v := (0 : ℂ))).meromorphicAt
        (by rw [hz]; exact le_top)
    rw [h1, add_zero, ← hpair b hb]
    exact Finset.sum_congr rfl fun P hP => by simp [hP]
  obtain ⟨f, hfU, hfo⟩ := exists_fits Φ ha hRR hcard hdisj hl _ _ rfl hm0 hE0 hpair0
  refine ⟨Φ.r f, Φ.nice f, fun P hP => ?_, fun P hP => ?_⟩
  · simpa [hP] using hfU P (Finset.mem_union_left _ hP)
  · by_cases hPE : P ∈ E
    · have h1 := hfU P (Finset.mem_union_right _ hPE)
      simp only [hP, ↓reduceIte, sub_zero] at h1
      exact (Φ.nice f).2 P h1
    · exact (Φ.holAt_iff f P).2 (hfo P (by simp [hP, hPE]))

end MittagLefflerFunctions

theorem mittagLefflerFunctionLemmas_holds : MittagLefflerFunctionLemmasOf := by
  intro _
  exact ⟨@fun _ _ _ h _ ha => MittagLefflerFunctions.mittagLefflerFun_of_rr h ha⟩

end AbcNumberFields.Torelli

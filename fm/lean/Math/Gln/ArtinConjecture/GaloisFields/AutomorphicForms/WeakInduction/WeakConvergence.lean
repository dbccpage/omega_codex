import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.SpanLimits
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section clo
variable {F G : Type} [Field F] [NumberField F] [Field G] [NumberField G]

theorem approx_tendsto {f : ℕ → ℂ} {L : ℂ}
    (h : ∀ ε > 0, ∃ (g : ℕ → ℂ) (M : ℂ), Tendsto g atTop (𝓝 M) ∧ (∀ i, ‖f i - g i‖ ≤ ε) ∧ ‖L - M‖ ≤ ε) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨g, M, hg, h1, h2⟩ := h (δ / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (δ / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h3 := hN i hi
  rw [dist_eq_norm] at h3 ⊢
  have e : f i - L = (f i - g i) + (g i - M) + (M - L) := by ring
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_lt ?_
  rw [norm_sub_rev M L]
  linarith [h1 i]

theorem norm_dataInner_sub_le {a a' c c' : Dat F} (ha : HasFiniteNorm a) (ha' : HasFiniteNorm a') (hc : HasFiniteNorm c) (hc' : HasFiniteNorm c') :
    ‖ip a c - ip a' c'‖ ≤ √(nq (a - a')) * √(nq c) + √(nq a') * √(nq (c - c')) := by
  have e : ip a c - ip a' c' = ip (a - a') c + ip a' (c - c') := by
    rw [dataInner_sub_left ha ha' hc, dataInner_sub_right ha' hc hc']; ring
  rw [e]; exact (norm_add_le _ _).trans (add_le_add (cs' (fin_sub ha ha') hc) (cs' ha' (fin_sub hc hc')))

def MemDataClosure (S : Set (Dat G)) (b : Dat G) : Prop := ∀ ε > 0, ∃ u ∈ S, nq (b - u) < ε

theorem sqrt_T {T : Dat G → Dat F} {d : ℝ} (hd : 0 ≤ d) (hT : IsBoundedDataMap T d) {x : Dat G} (hx : HasFiniteNorm x) :
    √(nq (T x)) ≤ √d * √(nq x) := by
  rw [← Real.sqrt_mul hd]; exact Real.sqrt_le_sqrt (hT.nq x hx)

theorem sqrt_near {b u : Dat G} (hb : HasFiniteNorm b) (hu : HasFiniteNorm u) : √(nq u) ≤ √(nq b) + √(nq (b - u)) := by
  have := sqrt_normSq_sub_le hb (fin_sub hb hu)
  rwa [sub_sub_cancel] at this

theorem small_choice {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ √η * C ≤ ε := by
  refine ⟨min 1 ((ε / C) ^ 2), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have : √(min 1 ((ε / C) ^ 2)) ≤ ε / C := by
    calc √(min 1 ((ε / C) ^ 2)) ≤ √((ε / C) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = ε / C := Real.sqrt_sq (by positivity)
  rwa [le_div_iff₀ hC] at this

theorem qLim_of_clo {S : Set (Dat G)} (hSf : ∀ x ∈ S, HasFiniteNorm x) {T : ℕ → Dat G → Dat F} {d : ℝ} (hd : 0 ≤ d)
    (hT : ∀ i, IsBoundedDataMap (T i) d) (hQ : ∀ x ∈ S, ∀ y ∈ S, InnerTendsto T x y) {b b' : Dat G} (hb : HasFiniteNorm b) (hb' : HasFiniteNorm b')
    (cb : MemDataClosure S b) (cb' : MemDataClosure S b') : InnerTendsto T b b' := by
  refine approx_tendsto fun ε hε => ?_
  set A := √(nq b) + √(nq b') + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨η, hη0, hη1, hsη⟩ := small_choice hε (show 0 < 4 * (d + 1) * A by positivity)
  obtain ⟨u, hu, hbu⟩ := cb η hη0
  obtain ⟨u', hu', hbu'⟩ := cb' η hη0
  have huf := hSf u hu
  have huf' := hSf u' hu'
  set s := √η
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hη1
  have e1 : √(nq (b - u)) ≤ s := Real.sqrt_le_sqrt hbu.le
  have e1' : √(nq (b' - u')) ≤ s := Real.sqrt_le_sqrt hbu'.le
  have e2 : √(nq u) ≤ A := by
    have := sqrt_near hb huf; have := Real.sqrt_nonneg (nq b'); linarith
  have e2' : √(nq b') ≤ A := by have := Real.sqrt_nonneg (nq b); linarith
  have e2'' : √(nq b) ≤ A := by have := Real.sqrt_nonneg (nq b'); linarith
  have hdd : √d * √d = d := Real.mul_self_sqrt hd
  have hsd := Real.sqrt_nonneg d
  refine ⟨fun i => ip (T i u) (T i u'), ip u u', hQ u hu u' hu', fun i => ?_, ?_⟩
  · have h := norm_dataInner_sub_le ((hT i).fin _ hb) ((hT i).fin _ huf) ((hT i).fin _ hb') ((hT i).fin _ huf')
    rw [← (hT i).sub, ← (hT i).sub] at h
    have t1 := sqrt_T hd (hT i) (fin_sub hb huf)
    have t2 := sqrt_T hd (hT i) hb'
    have t3 := sqrt_T hd (hT i) huf
    have t4 := sqrt_T hd (hT i) (fin_sub hb' huf')
    refine h.trans ?_
    have p1 : √(nq (T i (b - u))) * √(nq (T i b')) ≤ (√d * s) * (√d * A) :=
      mul_le_mul (t1.trans (mul_le_mul_of_nonneg_left e1 hsd)) (t2.trans (mul_le_mul_of_nonneg_left e2' hsd))
        (Real.sqrt_nonneg _) (by positivity)
    have p2 : √(nq (T i u)) * √(nq (T i (b' - u'))) ≤ (√d * A) * (√d * s) :=
      mul_le_mul (t3.trans (mul_le_mul_of_nonneg_left e2 hsd)) (t4.trans (mul_le_mul_of_nonneg_left e1' hsd))
        (Real.sqrt_nonneg _) (by positivity)
    have : (√d * s) * (√d * A) + (√d * A) * (√d * s) = 2 * d * s * A := by
      rw [show 2 * d * s * A = 2 * (√d * √d) * s * A by rw [hdd]]; ring
    nlinarith
  · have h := norm_dataInner_sub_le hb huf hb' huf'
    refine h.trans ?_
    have p1 : √(nq (b - u)) * √(nq b') ≤ s * A := mul_le_mul e1 e2' (Real.sqrt_nonneg _) hs0
    have p2 : √(nq u) * √(nq (b' - u')) ≤ A * s := mul_le_mul e2 e1' (Real.sqrt_nonneg _) hA0.le
    nlinarith

theorem weak_ext {S : Set (Dat G)} (hL : Lin S) (hSf : ∀ x ∈ S, HasFiniteNorm x) {w : ℕ → Dat G} {N : ℝ} (hN : 0 < N)
    (hwS : ∀ i, w i ∈ S) (hwN : ∀ i, nq (w i) ≤ N) {b : Dat G} (hb : HasFiniteNorm b) (cb : MemDataClosure S b)
    (hv : ∀ v ∈ S, Tendsto (fun i => ip (w i) v) atTop (𝓝 (ip b v))) {c : Dat G} (hc : HasFiniteNorm c) :
    Tendsto (fun i => ip (w i) c) atTop (𝓝 (ip b c)) := by
  refine approx_tendsto fun ε hε => ?_
  set A := √N + √(nq b) + √(nq c + 1) + 3 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨η, hη0, hη1, hsη⟩ := small_choice hε (show 0 < 2 * A by positivity)
  obtain ⟨uc, huc, hcu⟩ := exists_normSq_lt_infDistSq_add c hL.1 hη0
  obtain ⟨ub, hub, hbu⟩ := cb η hη0
  have hucf := hSf uc huc
  have hubf := hSf ub hub
  have hyf := fin_sub hc hucf
  have hD0 := infDistSq_nonneg hSf hc hL.1
  have hD1 : infDistSq S c ≤ nq c := by have := infDistSq_le hSf hc hL.1; rwa [sub_zero] at this
  set s := √η
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hη1
  refine ⟨fun i => ip (w i) uc, ip b uc, hv uc huc, fun i => ?_, ?_⟩
  · have e : ip (w i) c - ip (w i) uc = ip (w i) (c - uc) := (dataInner_sub_right (hSf _ (hwS i)) hc hucf).symm
    rw [e, datumInner_conj_symm hyf (hSf _ (hwS i)), norm_star]
    have h := near_orth hL hSf hc huc (hwS i) hN (hwN i) hcu.le
    have h2 : ‖ip (c - uc) (w i)‖ ≤ √(η * N) := Real.le_sqrt_of_sq_le h
    rw [Real.sqrt_mul hη0.le] at h2
    have : √N ≤ A := by have := Real.sqrt_nonneg (nq b); have := Real.sqrt_nonneg (nq c + 1); linarith
    nlinarith
  · have e : ip b c - ip b uc = ip ub (c - uc) + ip (b - ub) (c - uc) := by
      rw [dataInner_sub_left (hb) hubf (hyf), dataInner_sub_right hb hc hucf]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hN' : (0 : ℝ) < nq ub + 1 := by have := nq_nonneg₂ hubf; linarith
    have h := near_orth hL hSf hc huc hub hN' (by linarith) hcu.le
    rw [datumInner_conj_symm hyf hubf, norm_star]
    have h2 : ‖ip (c - uc) ub‖ ≤ √(η * (nq ub + 1)) := Real.le_sqrt_of_sq_le h
    rw [Real.sqrt_mul hη0.le] at h2
    have hsu : √(nq ub) ≤ √(nq b) + 1 := by
      have := sqrt_near hb hubf
      have : √(nq (b - ub)) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    have hsu1 : √(nq ub + 1) ≤ √(nq b) + 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (nq_nonneg₂ hubf), Real.sq_sqrt (nq_nonneg₂ hb), Real.sqrt_nonneg (nq b), Real.sqrt_nonneg (nq ub)]
    have h3 := cs' (fin_sub hb hubf) hyf
    have h4 : √(nq (b - ub)) ≤ s := Real.sqrt_le_sqrt hbu.le
    have h5 : √(nq (c - uc)) ≤ √(nq c + 1) := Real.sqrt_le_sqrt (by linarith)
    have hA1 : √(nq b) + 2 + √(nq c + 1) ≤ A := by have := Real.sqrt_nonneg N; linarith
    have h6 : √(nq (b - ub)) * √(nq (c - uc)) ≤ s * √(nq c + 1) :=
      mul_le_mul h4 h5 (Real.sqrt_nonneg _) hs0
    have h7 : s * √(nq ub + 1) ≤ s * (√(nq b) + 2) := mul_le_mul_of_nonneg_left hsu1 hs0
    nlinarith [Real.sqrt_nonneg (nq c + 1)]

end clo
end ArtinGaloisProofs.e_core

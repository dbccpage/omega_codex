import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.TwistStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.GaussProperty

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open Filter Topology

variable {CC : Type*} [NontriviallyNormedField CC]

def subfieldAdjoinFamily {ι : Type*} (C' : Subfield CC) (r : ι → CC) : Subfield CC :=
  Subfield.closure ((C' : Set CC) ∪ Set.range r)

theorem mvPolynomial_eval_mem_subfieldAdjoinFamily {ι : Type*} (C' : Subfield CC) (r : ι → CC) (Q : MvPolynomial ι C') :
    MvPolynomial.eval₂ C'.subtype r Q ∈ subfieldAdjoinFamily C' r := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact Subfield.subset_closure (Or.inl a.2)
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact add_mem hP hQ
  | mul_X P i hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact mul_mem hP (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem exists_div_of_mem_subfieldAdjoinFamily {ι : Type*} (C' : Subfield CC) (r : ι → CC) (x : CC) (hx : x ∈ subfieldAdjoinFamily C' r) :
    ∃ P Q : MvPolynomial ι C', MvPolynomial.eval₂ C'.subtype r Q ≠ 0 ∧
      x = MvPolynomial.eval₂ C'.subtype r P / MvPolynomial.eval₂ C'.subtype r Q := by
  set ev := MvPolynomial.eval₂Hom C'.subtype r with hev
  have hle : subfieldAdjoinFamily C' r ≤ Subfield.closure (ev.range : Set CC) := by
    rw [subfieldAdjoinFamily, Subfield.closure_le]
    rintro y (hy | ⟨i, rfl⟩)
    · exact Subfield.subset_closure ⟨MvPolynomial.C ⟨y, hy⟩, by simp [hev]⟩
    · exact Subfield.subset_closure ⟨MvPolynomial.X i, by simp [hev]⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.mp (hle hx)
  rw [Subring.closure_eq] at hy hz
  obtain ⟨P, rfl⟩ := hy
  obtain ⟨Q, rfl⟩ := hz
  by_cases hQ : ev Q = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [← hyz, hQ]; simp
  · exact ⟨P, Q, hQ, hyz.symm⟩

theorem exists_norm_preserving_extension_closure [CompleteSpace CC] {ι : Type*} (C' : Subfield CC) (r s : ι → CC)
    (hn : ∀ Q : MvPolynomial ι C',
      ‖MvPolynomial.eval₂ C'.subtype r Q‖ = ‖MvPolynomial.eval₂ C'.subtype s Q‖) :
    ∃ Φ : CC → CC,
      (∀ x ∈ subfieldAdjoinFamily C' r, Φ x ∈ subfieldAdjoinFamily C' s) ∧
      (∀ x ∈ closure (subfieldAdjoinFamily C' r : Set CC), Φ x ∈ closure (subfieldAdjoinFamily C' s : Set CC)) ∧
      (∀ x ∈ closure (subfieldAdjoinFamily C' r : Set CC), ∀ y ∈ closure (subfieldAdjoinFamily C' r : Set CC),
        Φ (x + y) = Φ x + Φ y ∧ Φ (x * y) = Φ x * Φ y) ∧
      (∀ x ∈ closure (subfieldAdjoinFamily C' r : Set CC), ‖Φ x‖ = ‖x‖) ∧
      (∀ c ∈ C', Φ c = c) ∧ (∀ i, Φ (r i) = s i) ∧
      (∀ x ∈ closure (subfieldAdjoinFamily C' r : Set CC), ∀ u : ℕ → CC, (∀ n, u n ∈ subfieldAdjoinFamily C' r) →
        Tendsto u atTop (𝓝 x) → Tendsto (fun n => Φ (u n)) atTop (𝓝 (Φ x))) := by
  classical
  set L := subfieldAdjoinFamily C' r with hLdef
  set ev := MvPolynomial.eval₂Hom C'.subtype r with hev
  set es := MvPolynomial.eval₂Hom C'.subtype s with hes
  have hn' : ∀ Q, ‖ev Q‖ = ‖es Q‖ := hn
  have hwd : ∀ P Q, ev P = ev Q → es P = es Q := by
    intro P Q h
    have h1 := hn' (P - Q)
    rw [map_sub, map_sub, h, sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp h1.symm)
  have hnz : ∀ Q, ev Q ≠ 0 → es Q ≠ 0 := by
    intro Q hQ h; apply hQ; rw [← norm_eq_zero, hn', h, norm_zero]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : CC → CC, ∀ P Q, ev Q ≠ 0 → Ψ (ev P / ev Q) = es P / es Q := by
    refine ⟨fun x =>
      if h : ∃ PQ : MvPolynomial ι C' × MvPolynomial ι C', ev PQ.2 ≠ 0 ∧ x = ev PQ.1 / ev PQ.2
      then es h.choose.1 / es h.choose.2 else 0, ?_⟩
    intro P Q hQ
    have h : ∃ PQ : MvPolynomial ι C' × MvPolynomial ι C', ev PQ.2 ≠ 0 ∧
        ev P / ev Q = ev PQ.1 / ev PQ.2 := ⟨(P, Q), hQ, rfl⟩
    dsimp only
    rw [dif_pos h]
    obtain ⟨hQ', heq⟩ := h.choose_spec
    rw [div_eq_div_iff hQ hQ'] at heq
    rw [div_eq_div_iff (hnz _ hQ') (hnz _ hQ)]
    have h2 := hwd (P * h.choose.2) (h.choose.1 * Q) (by rw [map_mul, map_mul]; exact heq)
    rw [map_mul, map_mul] at h2
    exact h2.symm
  have hrep : ∀ x ∈ L, ∃ P Q, ev Q ≠ 0 ∧ x = ev P / ev Q := exists_div_of_mem_subfieldAdjoinFamily C' r
  have hLs : ∀ Q, es Q ∈ subfieldAdjoinFamily C' s := fun Q => mvPolynomial_eval_mem_subfieldAdjoinFamily C' s Q
  have hΨadd : ∀ x ∈ L, ∀ y ∈ L, Ψ (x + y) = Ψ x + Ψ y := by
    intro x hx y hy
    obtain ⟨P1, Q1, h1, rfl⟩ := hrep x hx
    obtain ⟨P2, Q2, h2, rfl⟩ := hrep y hy
    have h12 : ev (Q1 * Q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h1 h2
    have e : ev P1 / ev Q1 + ev P2 / ev Q2 = ev (P1 * Q2 + P2 * Q1) / ev (Q1 * Q2) := by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp
    rw [e, hΨ _ _ h12, hΨ _ _ h1, hΨ _ _ h2]
    have hs1 := hnz _ h1
    have hs2 := hnz _ h2
    rw [map_add, map_mul, map_mul, map_mul]; field_simp
  have hΨmul : ∀ x ∈ L, ∀ y ∈ L, Ψ (x * y) = Ψ x * Ψ y := by
    intro x hx y hy
    obtain ⟨P1, Q1, h1, rfl⟩ := hrep x hx
    obtain ⟨P2, Q2, h2, rfl⟩ := hrep y hy
    have h12 : ev (Q1 * Q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h1 h2
    have e : ev P1 / ev Q1 * (ev P2 / ev Q2) = ev (P1 * P2) / ev (Q1 * Q2) := by
      rw [map_mul, map_mul]; field_simp
    rw [e, hΨ _ _ h12, hΨ _ _ h1, hΨ _ _ h2]
    rw [map_mul, map_mul]; field_simp
  have hΨnorm : ∀ x ∈ L, ‖Ψ x‖ = ‖x‖ := by
    intro x hx
    obtain ⟨P, Q, h, rfl⟩ := hrep x hx
    rw [hΨ _ _ h, norm_div, norm_div, hn', hn']
  have hΨmem : ∀ x ∈ L, Ψ x ∈ subfieldAdjoinFamily C' s := by
    intro x hx
    obtain ⟨P, Q, h, rfl⟩ := hrep x hx
    rw [hΨ _ _ h]; exact div_mem (hLs P) (hLs Q)
  have hev1 : ev 1 = 1 := map_one ev
  have hΨC : ∀ c ∈ C', Ψ c = c := by
    intro c hc
    have h1 := hΨ (MvPolynomial.C ⟨c, hc⟩) 1 (by rw [hev1]; exact one_ne_zero)
    rw [hev1, map_one, div_one, div_one, hev, hes, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_C] at h1
    exact h1
  have hΨr : ∀ i, Ψ (r i) = s i := by
    intro i
    have h1 := hΨ (MvPolynomial.X i) 1 (by rw [hev1]; exact one_ne_zero)
    rw [hev1, map_one, div_one, div_one, hev, hes, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_X'] at h1
    exact h1
  have hΨsub : ∀ x ∈ L, ∀ y ∈ L, Ψ (x - y) = Ψ x - Ψ y := by
    intro x hx y hy
    have := hΨadd (x - y) (sub_mem hx hy) y hy
    rw [sub_add_cancel] at this
    linear_combination -this
  have hΨlip : ∀ x ∈ L, ∀ y ∈ L, dist (Ψ x) (Ψ y) = dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, ← hΨsub x hx y hy, hΨnorm _ (sub_mem hx hy)]
  have hlim : ∀ x ∈ closure (L : Set CC), ∃ z, Tendsto Ψ (𝓝[(L : Set CC)] x) (𝓝 z) := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
    have hc : CauchySeq (fun n => Ψ (u n)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hux.cauchySeq ε hε
      exact ⟨N, fun m hm n hn => by rw [hΨlip _ (hu m) _ (hu n)]; exact hN m hm n hn⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨z, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / 3, by positivity, ?_⟩
    intro w hw hwx
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hux) (ε / 3) (by positivity)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hz) (ε / 3) (by positivity)
    have hn1 := hN1 (max N1 N2) (le_max_left _ _)
    have hn2 := hN2 (max N1 N2) (le_max_right _ _)
    calc dist (Ψ w) z ≤ dist (Ψ w) (Ψ (u (max N1 N2))) + dist (Ψ (u (max N1 N2))) z :=
          dist_triangle _ _ _
      _ = dist w (u (max N1 N2)) + dist (Ψ (u (max N1 N2))) z := by
          rw [hΨlip _ hw _ (hu _)]
      _ ≤ dist w x + dist (u (max N1 N2)) x + dist (Ψ (u (max N1 N2))) z := by
          gcongr; rw [dist_comm (u _) x]; exact dist_triangle _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
      _ = ε := by ring
  set Φ := extendFrom (L : Set CC) Ψ with hΦdef
  have hΦt : ∀ x ∈ closure (L : Set CC), Tendsto Ψ (𝓝[(L : Set CC)] x) (𝓝 (Φ x)) :=
    fun x hx => tendsto_extendFrom (hlim x hx)
  have hΦL : ∀ x ∈ L, Φ x = Ψ x := by
    intro x hx
    refine extendFrom_eq (subset_closure hx) ?_
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    exact ⟨ε, hε, fun w hw hwx => by rw [hΨlip _ hw _ hx]; exact hwx⟩
  have hseq : ∀ x ∈ closure (L : Set CC), ∀ u : ℕ → CC, (∀ n, u n ∈ L) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => Ψ (u n)) atTop (𝓝 (Φ x)) :=
    fun x hx u hu hux => (hΦt x hx).comp (tendsto_nhdsWithin_iff.mpr ⟨hux, Eventually.of_forall hu⟩)
  have hK : ∀ x ∈ closure (L : Set CC), ∀ y ∈ closure (L : Set CC),
      x + y ∈ closure (L : Set CC) ∧ x * y ∈ closure (L : Set CC) := by
    intro x hx y hy
    exact ⟨(L.topologicalClosure).add_mem hx hy, (L.topologicalClosure).mul_mem hx hy⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hΦL x hx]; exact hΨmem x hx
  · intro x hx
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
    exact mem_closure_of_tendsto (hseq x hx u hu hux) (Eventually.of_forall fun n => hΨmem _ (hu n))
  · intro x hx y hy
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨v, hv, hvy⟩ := mem_closure_iff_seq_limit.mp hy
    constructor
    · have t1 := hseq (x + y) (hK x hx y hy).1 (fun n => u n + v n) (fun n => add_mem (hu n) (hv n))
        (hux.add hvy)
      have t2 : Tendsto (fun n => Ψ (u n + v n)) atTop (𝓝 (Φ x + Φ y)) := by
        have e : (fun n => Ψ (u n + v n)) = fun n => Ψ (u n) + Ψ (v n) :=
          funext fun n => hΨadd _ (hu n) _ (hv n)
        rw [e]; exact (hseq x hx u hu hux).add (hseq y hy v hv hvy)
      exact tendsto_nhds_unique t1 t2
    · have t1 := hseq (x * y) (hK x hx y hy).2 (fun n => u n * v n) (fun n => mul_mem (hu n) (hv n))
        (hux.mul hvy)
      have t2 : Tendsto (fun n => Ψ (u n * v n)) atTop (𝓝 (Φ x * Φ y)) := by
        have e : (fun n => Ψ (u n * v n)) = fun n => Ψ (u n) * Ψ (v n) :=
          funext fun n => hΨmul _ (hu n) _ (hv n)
        rw [e]; exact (hseq x hx u hu hux).mul (hseq y hy v hv hvy)
      exact tendsto_nhds_unique t1 t2
  · intro x hx
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
    have t1 := (hseq x hx u hu hux).norm
    have e : (fun n => ‖Ψ (u n)‖) = fun n => ‖u n‖ := funext fun n => hΨnorm _ (hu n)
    rw [e] at t1
    exact tendsto_nhds_unique t1 hux.norm
  · intro c hc
    rw [hΦL c (Subfield.subset_closure (Or.inl hc))]; exact hΨC c hc
  · intro i
    rw [hΦL _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))]; exact hΨr i
  · intro x hx u hu hux
    have e : (fun n => Φ (u n)) = fun n => Ψ (u n) := funext fun n => hΦL _ (hu n)
    rw [e]; exact hseq x hx u hu hux

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end

import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem lattice_neg₃ {n : ℤ} {v : V} (h : Lat n v) : Lat n (-v) := fun k => by
  obtain ⟨a, ha⟩ := h k
  exact ⟨-a, by simp [ha]⟩

private theorem isClosed_scaledLattice (n : ℤ) : IsClosed {v : V | Lat n v} := by
  have h : IsClosed (((↑) : ℤ → ℝ) '' Set.range (fun m : ℤ => n * m)) :=
    Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
  have : {v : V | Lat n v} = ⋂ k, (fun v : V => v k) ⁻¹'
      (((↑) : ℤ → ℝ) '' Set.range (fun m : ℤ => n * m)) := by
    ext v
    simp only [Lat, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_image,
      Set.mem_range, exists_exists_eq_and]
    simp only [eq_comm]
  rw [this]
  exact isClosed_iInter fun k => h.preimage (continuous_apply k)

private def ee : V ≃L[ℝ] ℂ := Complex.basisOneI.equivFunL.symm

private theorem norm_le_norm_ee (v : V) : ‖v‖ ≤ ‖ee v‖ := by
  obtain ⟨z, rfl⟩ := ee.symm.surjective v
  rw [ee.apply_symm_apply, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  fin_cases k
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private def lv (m : Fin 2 → ℤ) : V := fun k => ((2 * m k : ℤ) : ℝ)

private theorem iso1 (hI : T.Iso) {A : Type} [Finite A] (c : A → unitInterval → V)
    (hc : ∀ a, Continuous (c a)) (hs : ∀ a b t, a ≠ b → ¬ Lat 2 (c a t - c b t)) :
    ∃ Ψ : unitInterval × V → V, Continuous Ψ ∧ (∀ v, Ψ (0, v) = v) ∧ (∀ a t, Ψ (t, c a 0) = c a t) ∧
      ∀ a t v, Lat 2 (Ψ (t, v) - c a t) → Lat 2 (v - c a 0) := by
  have hQ : IsCompact (⋃ q : {q : A × A // q.1 ≠ q.2}, Set.range fun t => c q.1.1 t - c q.1.2 t) :=
    isCompact_iUnion fun q => isCompact_range ((hc _).sub (hc _))
  obtain ⟨δ, h0, hδ⟩ := hQ.exists_thickening_subset_open (isClosed_scaledLattice 2).isOpen_compl (by
    rintro _ ⟨_, ⟨q, rfl⟩, t, rfl⟩
    exact hs _ _ t q.2)
  refine (hI Unit (A × (Fin 2 → ℤ)) (min δ 1)
    (fun z j => ee (c j.1 z.2 + lv j.2)) ⟨lt_min h0 one_pos, ?_, ?_⟩).elim fun Φ ⟨hF, h1, h2, _⟩ => ?_
  rotate_right
  · refine ⟨fun w => ee.symm (Φ ((), w.1) (ee w.2)), ?_, fun v => by simp [h1], fun a t => ?_, fun a t v h => ?_⟩
    · exact ee.symm.continuous.comp (hF.1.comp (f := fun w : unitInterval × V => (((), w.1), ee w.2))
        (by fun_prop))
    · have := h2 () t (a, 0)
      have e : lv 0 = 0 := funext fun k => by simp [lv]
      simp only [e, add_zero] at this
      simp only [this, ee.symm_apply_apply]
    · choose m hm using h
      have e : ee.symm (Φ ((), t) (ee v)) = c a t + lv m := by
        rw [← sub_eq_iff_eq_add']; exact funext hm
      rw [ee.symm_apply_eq, ← h2 () t (a, m)] at e
      have e2 := ee.injective ((Φ _).injective e)
      intro k
      exact ⟨m k, by rw [e2]; simp [lv]⟩
  · rintro z ⟨a, m⟩ ⟨b, n⟩ h
    rw [← map_sub]
    refine le_trans ?_ (norm_le_norm_ee _)
    by_cases e : a = b
    · subst e
      obtain ⟨k, hk⟩ := Function.ne_iff.1 (show m ≠ n from fun e => h (by rw [e]))
      refine (min_le_right _ _).trans (le_trans ?_ (norm_le_pi_norm _ k))
      have : (1 : ℤ) ≤ |2 * m k - 2 * n k| := Int.one_le_abs (by omega)
      have h3 : (1 : ℝ) ≤ |2 * (m k : ℝ) - 2 * n k| := by exact_mod_cast this
      simpa [lv] using h3
    · refine (min_le_left _ _).trans (not_lt.1 fun hl => ?_)
      refine hδ (a := lv n - lv m) (Metric.mem_thickening_iff.2
        ⟨_, Set.mem_iUnion.2 ⟨⟨(a, b), e⟩, z.2, rfl⟩, ?_⟩) fun k => ⟨n k - m k, ?_⟩
      · rw [dist_comm, dist_eq_norm]
        exact lt_of_eq_of_lt (congrArg norm (by
          change c a z.2 - c b z.2 - (lv n - lv m) = c a z.2 + lv m - (c b z.2 + lv n)
          abel)) hl
      · simp [lv, mul_sub]
  · intro z ε hε
    have : ∀ᶠ z' in 𝓝 z, ∀ a, ‖ee (c a z'.2) - ee (c a z.2)‖ < ε := by
      refine eventually_all.2 fun a => ?_
      have := hc a
      exact (by fun_prop : Continuous fun z' : Unit × unitInterval =>
        ‖ee (c a z'.2) - ee (c a z.2)‖).continuousAt.eventually_lt continuousAt_const (by simpa)
    filter_upwards [this] with z' h j
    simpa using h j.1

private def hv (e : Fin 2 → Fin 2) : V := fun k => ((e k : ℕ) : ℝ)

private theorem l1_of {v : V} {e} (h : Lat 2 (v - hv e)) : Lat 1 v := fun k => by
  obtain ⟨m, hm⟩ := h k
  refine ⟨2 * m + (e k : ℕ), ?_⟩
  simp only [Pi.sub_apply, hv] at hm
  push_cast at hm ⊢
  linarith

private theorem of_l1 {v : V} (h : Lat 1 v) : ∃ e, Lat 2 (v - hv e) := by
  have : ∀ k, ∃ e : Fin 2, ∃ m : ℤ, v k - ((e : ℕ) : ℝ) = (2 * m : ℤ) := fun k => by
    obtain ⟨m, hm⟩ := h k
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
    · exact ⟨0, n, by simp [hm]⟩
    · exact ⟨1, n, by simp [hm]⟩
  choose e he using this
  exact ⟨e, he⟩

private theorem add_not_mem_lattice_of_admissible {L : Type} {x : L → V} (h : IsAdmissibleTuple x) (i j : L) : ¬ Lat 2 (x i + x j) := by
  by_cases e : i = j
  · subst e
    refine fun hl => h.1 i fun k => ?_
    obtain ⟨m, hm⟩ := hl k
    refine ⟨m, ?_⟩
    simp only [Pi.add_apply] at hm
    push_cast at hm ⊢
    linarith
  · exact (h.2 i j e).2

private theorem iso2 (hI : T.Iso) {L : Type} [Finite L] (x : unitInterval → L → V)
    (hc : Continuous x) (ho : ∀ t, IsAdmissibleTuple (x t)) :
    ∃ Ψ : unitInterval × V → V, Continuous Ψ ∧ (∀ v, Ψ (0, v) = v) ∧ (∀ a t, Ψ (t, x 0 a) = x t a) ∧
      ∀ t v, (Lat 1 (Ψ (t, v)) → Lat 1 v) ∧ ∀ a, (Lat 2 (Ψ (t, v) - x t a) → Lat 2 (v - x 0 a)) ∧
        (Lat 2 (Ψ (t, v) + x t a) → Lat 2 (v + x 0 a)) := by
  refine (iso1 hI (A := (Fin 2 → Fin 2) ⊕ L ⊕ L)
    (Sum.elim (fun e _ => hv e) (Sum.elim (fun a t => x t a) fun a t => - x t a)) ?_ ?_).elim
    fun Ψ ⟨h1, h2, h3, h4⟩ => ?_
  rotate_right
  · refine ⟨Ψ, h1, h2, fun a => h3 (.inr (.inl a)), fun t v => ⟨fun h => ?_, fun a =>
      ⟨h4 (.inr (.inl a)) t v, ?_⟩⟩⟩
    · obtain ⟨e, he⟩ := of_l1 h
      exact l1_of (h4 (.inl e) t v he)
    · simpa using h4 (.inr (.inr a)) t v
  · rintro (e | a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · rintro (e | a | a) (f | b | b) t h hl <;> simp only [Sum.elim_inl, Sum.elim_inr] at hl
    · refine h (congrArg _ (funext fun k => Fin.ext ?_))
      obtain ⟨m, hm⟩ := hl k
      simp only [Pi.sub_apply, hv] at hm
      have : ((e k : ℕ) : ℤ) - (f k : ℕ) = 2 * m := by exact_mod_cast hm
      omega
    · exact (ho t).1 b (l1_of (by simpa using lattice_neg₃ hl))
    · have h5 := lattice_neg₃ hl
      rw [neg_sub] at h5
      exact (ho t).1 b (by simpa using lattice_neg₃ (l1_of h5))
    · exact (ho t).1 a (l1_of hl)
    · exact ((ho t).2 a b fun e => h (by rw [e])).1 hl
    · exact add_not_mem_lattice_of_admissible (ho t) a b (by simpa using hl)
    · exact (ho t).1 a (by simpa using lattice_neg₃ (l1_of hl))
    · exact add_not_mem_lattice_of_admissible (ho t) b a (by simpa using lattice_neg₃ hl)
    · exact ((ho t).2 b a fun e => h (by rw [e])).1 (by rwa [neg_sub_neg] at hl)

private theorem hom (hI : T.Iso) {K : Type} [Finite K] {ρ : Option K ↪ ℚ} {z z' : RationalTupleSpace ρ} (p : Path z z') :
    ∃ F : C(unitInterval × MovingPointFibre z.1.2 none, RationalTupleSpace ρ), (∀ y, (F (0, y)).1 = (z.1.1, y.1)) ∧
      (∀ t y, (F (t, y)).1.1 = (p t).1.1) ∧ ∀ t, F (t, fb0 _ _) = p t := by
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := iso2 hI (fun t => (p t).1.2.1.2) (by fun_prop) fun t => (p t).1.2.2
  simp only [p.source] at h3 h4
  have hok : ∀ w : unitInterval × MovingPointFibre z.1.2 none, IsAdmissibleTuple fun o : Option K =>
      o.elim (Ψ (w.1, w.2.1.1.2 none)) fun i => (p w.1).1.2.1.2 (some i) := by
    rintro ⟨t, y⟩
    have h5 : ∀ i, ¬ Lat 2 (Ψ (t, y.1.1.2 none) - (p t).1.2.1.2 (some i)) ∧
        ¬ Lat 2 (Ψ (t, y.1.1.2 none) + (p t).1.2.1.2 (some i)) := fun i => by
      have h6 := y.1.2.2 none (some i) (by simp)
      rw [y.2.2 (some i) (by simp)] at h6
      exact ⟨fun h => h6.1 (((h4 _ _).2 _).1 h), fun h => h6.2 (((h4 _ _).2 _).2 h)⟩
    refine ⟨?_, ?_⟩
    · rintro (_ | i)
      exacts [fun h => y.1.2.1 none ((h4 _ _).1 h), (p t).1.2.2.1 _]
    · rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · exact h5 j
      · exact ⟨fun h => (h5 i).1 (by simpa using lattice_neg₃ h), by rw [add_comm]; exact (h5 i).2⟩
      · exact (p t).1.2.2.2 _ _ h
  refine ⟨⟨fun w => ⟨((p w.1).1.1, ⟨((p w.1).1.2.1.1, _), hok w⟩), (p w.1).2.1, (p w.1).2.2⟩, ?_⟩,
    fun y => ?_, fun _ _ => rfl, fun t => ?_⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk
      (Continuous.prodMk (by fun_prop) (continuous_pi ?_)) _)) _
    rintro (_ | i) <;> simp only [Option.elim] <;> fun_prop
  · refine Prod.ext (congrArg (fun u : RationalTupleSpace ρ => u.1.1) p.source :) (Subtype.ext (Prod.ext
      ((congrArg (fun u : RationalTupleSpace ρ => u.1.2.1.1) p.source).trans y.2.1.symm) (funext ?_)))
    rintro (_ | i)
    · exact h2 _
    · exact (congrArg (fun u : RationalTupleSpace ρ => u.1.2.1.2 (some i)) p.source).trans (y.2.2 _ (by simp)).symm
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (funext ?_))))
    rintro (_ | i)
    exacts [h3 none t, rfl]

theorem rc_y1 (l : BaseFacts) (hp : UniformizationBaseFact) : Y1 := by
  intro K _ ρ k hk z z' p hpz r hr
  rw [mem_Pi] at hr
  have key : P z z' ⊆ (fun p => p * profinitePathMap (k z) r * p⁻¹) ⁻¹'
      (profinitePathMap (k z') '' P (fb0 z'.1.2 none) (fb0 z'.1.2 none)) := by
    refine P.ind (((P.compact _ _).image (profinitePathMap _).continuous).isClosed.preimage (by fun_prop)) fun q => ?_
    obtain ⟨F, h0, h1, h2⟩ := hom l.tb.hIso q
    have h3 : ∀ y, (F (1, y)).1.1 = z'.1.1 := fun y => by rw [h1, q.target]
    let h : C(MovingPointFibre z.1.2 none, MovingPointFibre z'.1.2 none) := ⟨fun y => ⟨(F (1, y)).1.2,
      by rw [(F (1, y)).2.1, z'.2.1, h3], by
        rintro (_ | i) h
        · exact (h rfl).elim
        · rw [(F (1, y)).2.2, z'.2.2, h3]⟩, Continuous.subtype_mk (by fun_prop) _⟩
    have h4 : h (fb0 _ _) = fb0 _ _ := Subtype.ext (by
      change (F (1, fb0 _ _)).1.2 = z'.1.2
      rw [h2, q.target])
    let H : (k z).Homotopy ((k z').comp h) := ⟨F, fun y => Subtype.ext ((h0 y).trans (hk z y).symm),
      fun y => Subtype.ext ((Prod.ext (h3 y) rfl : (F (1, y)).1 = (z'.1.1, (h y).1)).trans (hk z' (h y)).symm)⟩
    have h5 := (l.ta.homotopy_holds _ _ _ _ H _ _).2 r hr
    rw [cls_congr (H.evalAt (fb0 _ _)) q h2, profinitePathMap_comp] at h5
    refine ⟨profinitePathMap h r, h4 ▸ P.map h hr, ?_⟩
    simp only [← h5, mul_inv_cancel_right]
  obtain ⟨r', h1, h2⟩ := key hpz
  exact ⟨r', mem_Pi.2 h1, h2.symm⟩
end R
end PadicSections.GrothendieckTeichmullerTheory

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.NormedFieldEmbedding

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open Finset AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
variable {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {ν : PS m CC → ℝ}
variable [IsUltrametricDist CC] [CharZero CC] (M : isometricFieldEmbedding β r ν) {F : Set CC} {k : ℕ}

def groupRingImage (F : Set CC) (k : ℕ) : Subring M.E := ((GroupRingImage₂ β F (pA p h k)).comap M.Rg.subtype).map M.j

def groupRingFractionClosure (F : Set CC) (k : ℕ) : Subfield M.E := (Subfield.closure (groupRingImage M F k : Set M.E)).topologicalClosure

omit [IsUltrametricDist CC] [CharZero CC] in
lemma mem_groupRingFractionClosure_of_mem_image {z : M.E} (hz : z ∈ groupRingImage M F k) : z ∈ groupRingFractionClosure M F k :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure hz)

omit [IsUltrametricDist CC] [CharZero CC] in
lemma translationsIsometric_of_norm_eq (H : ∀ (T : Finset (Fin h → ℤ)) (x : (Fin h → ℤ) → CC) (y : Fin h → ℂ_[p]),
      (∀ a ∈ T, x a ∈ Subring.closure F) → (∀ l, ‖y l - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k)) →
      ν (∑ a ∈ T, C (io (∏ l, y l ^ a l) * x a) * br β fun l => (a l : ℤ_[p])) =
        ν (∑ a ∈ T, C (x a) * br β fun l => (a l : ℤ_[p]))) :
    translationsIsometric p (M.c.comp io) ((Subring.closure F).map M.c) M.b k := by
  intro T x y hx hy
  have : ∀ a, ∃ z, a ∈ T → z ∈ Subring.closure F ∧ M.c z = x a := fun a => by
    by_cases ha : a ∈ T
    · obtain ⟨z, hz⟩ := hx a ha
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose z hz using this
  have := H T z y (fun a ha => (hz a ha).1) hy
  rw [M.nu_sum, M.nu_sum] at this
  refine Eq.trans (congrArg _ (sum_congr rfl fun a ha => ?_)) (this.trans (congrArg _ (sum_congr rfl fun a ha => ?_)))
  · rw [map_mul, (hz a ha).2]; rfl
  · rw [(hz a ha).2]

lemma pderiv_exponential_sum {ι : Type} (s : Finset ι) (x : ι → CC) (a : ι → Fin h → ℤ_[p]) (i : Fin (m + 1)) :
    pderiv (R := CC) i (∑ t ∈ s, C (x t) * br β (a t)) = ∑ t ∈ s, C (x t * β i (a t)) * br β (a t) := by
  rw [map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← smul_eq_C_mul, Derivation.map_smul, br, pderiv_expSeries, smul_eq_C_mul, map_mul, mul_assoc]

lemma norm_pderiv_le_of_mem_groupRing (hL : Lin io β) (hch : isContinuousUnitCharacter M.b) (H : translationsIsometric p (M.c.comp io) ((Subring.closure F).map M.c) M.b k)
    (i : Fin (m + 1)) {k' : ℕ} {w : PS m CC} (hw : w ∈ GroupRingImage₂ β F (pA p h k')) :
    ν (pderiv (R := CC) i w) ≤ (∑ l, ‖β i (Pi.single l 1)‖) * p * ν w := by
  obtain ⟨s, x, -, hx, rfl⟩ := nf_ps hL hw
  rw [pderiv_exponential_sum, M.nu_sum, M.nu_sum]
  have e1 : ∑ t ∈ s, M.c (x t * β i t) * M.b t =
      ∑ l, M.c (β i (Pi.single l 1)) * ∑ t ∈ s, M.c (x t) * (M.c.comp io) (GaussFieldAbelConverse.zc p (t l)) * M.b t := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [(hL.2 i).2 t, map_mul, map_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun l _ => by rw [map_mul, RingHom.comp_apply]; ring
  rw [e1, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul, M.norm_c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (der_pad (fun x => (M.norm_c _).trans (hL.1 x)) H hch s (fun t => t) _
    (fun t _ => ⟨x t, hx t, rfl⟩) l) (norm_nonneg _)

lemma norm_component_le_groupRingImage (hL : Lin io β) (hch : isContinuousUnitCharacter M.b) (H : translationsIsometric p (M.c.comp io) ((Subring.closure F).map M.c) M.b k)
    (hres : ∀ S : Finset ℂ_[p], ∃ x : ℂ_[p], ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (T : Finset (Fin h → ℤ_[p])) (hT : ∀ a ∈ T, ∀ a' ∈ T, a - a' ∈ pA p h k → a = a') {a0 : Fin h → ℤ_[p]}
    (h0 : a0 ∈ T) (w : (Fin h → ℤ_[p]) → M.E) (hw : ∀ a ∈ T, w a ∈ groupRingImage M F k) :
    ‖w a0‖ ≤ (p : ℝ) ^ h * ‖∑ a ∈ T, M.b a * w a‖ := by
  have : ∀ a, ∃ (s : Finset (Fin h → ℤ_[p])) (x : (Fin h → ℤ_[p]) → CC), (∀ t ∈ s, t ∈ pA p h k) ∧
      (∀ t, x t ∈ Subring.closure F) ∧ (a ∈ T → w a = ∑ t ∈ s, M.c (x t) * M.b t) := fun a => by
    by_cases ha : a ∈ T
    · obtain ⟨f, hf, e⟩ := hw a ha
      obtain ⟨s, x, hs, hx, e'⟩ := nf_ps hL (w := (f : PS m CC)) hf
      exact ⟨s, x, hs, hx, fun _ => e.symm.trans (M.j_sum s x (fun t => t) f e')⟩
    · exact ⟨∅, fun _ => 0, by simp, fun _ => Subring.zero_mem _, fun h => absurd h ha⟩
  choose s x hs hx e using this
  have e1 : ∀ T' ⊆ T, ∑ j ∈ T'.sigma s, M.c (x j.1 j.2) * M.b (j.1 + j.2) = ∑ a ∈ T', M.b a * w a := fun T' hT' => by
    rw [sum_sigma]
    refine sum_congr rfl fun a ha => ?_
    rw [e a (hT' ha), mul_sum]
    exact sum_congr rfl fun t _ => by rw [hch.add]; ring
  have := norm_sum_congruence_class_le (fun x => (M.norm_c _).trans (hL.1 x)) hres H hch (T.sigma s) (fun j => j.1 + j.2)
    (fun j => M.c (x j.1 j.2)) (fun j _ => ⟨_, hx _ _, rfl⟩) a0 (({a0} : Finset _).sigma s) fun j => by
      simp only [mem_sigma, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1 ▸ h0, h2⟩, ?_⟩
        rw [← h1, add_sub_cancel_left]
        exact hs _ _ h2
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨hT _ h1 _ h0 ?_, h2⟩
        have := (primePowMultiples₂ p h k).sub_mem h3 (hs _ _ h2)
        rwa [show j.1 + j.2 - a0 - j.2 = j.1 - a0 by ring] at this
  rwa [e1 T subset_rfl, e1 {a0} (singleton_subset_iff.2 h0), sum_singleton, norm_mul, hch.one, one_mul] at this

omit [IsUltrametricDist CC] [CharZero CC] in
lemma mem_fraction_closure_of_mem_Gp {FF : Set CC} (hF : ∀ x ∈ FF, M.c x ∈ groupRingFractionClosure M F k) (u : M.Rg) (hu : (u : PS m CC) ∈ GroupRingImage₂ β FF (pA p h k)) :
    M.j u ∈ groupRingFractionClosure M F k := by
  have : GroupRingImage₂ β FF (pA p h k) ≤ ((groupRingFractionClosure M F k).toSubring.comap M.j).map M.Rg.subtype := by
    rw [GroupRingImage₂, Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨⟨C c, M.hC c⟩, hF c hc, rfl⟩
    · exact ⟨⟨br β a, M.hb a⟩, mem_groupRingFractionClosure_of_mem_image M ⟨_, Subring.subset_closure (Or.inr ⟨a, ha, rfl⟩), rfl⟩, rfl⟩
  obtain ⟨v, hv, e⟩ := this hu
  rwa [show v = u from Subtype.ext e] at hv

lemma norm_component_le_fractionClosure (hL : Lin io β) (hch : isContinuousUnitCharacter M.b) (H : translationsIsometric p (M.c.comp io) ((Subring.closure F).map M.c) M.b k)
    (hres : ∀ S : Finset ℂ_[p], ∃ x : ℂ_[p], ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    {FF : Set CC} (hF : ∀ x ∈ FF, M.c x ∈ groupRingFractionClosure M F k)
    (T : Finset (Fin h → ℤ_[p])) (hT : ∀ a ∈ T, ∀ a' ∈ T, a - a' ∈ pA p h k → a = a') {a0 : Fin h → ℤ_[p]}
    (h0 : a0 ∈ T) (u : (Fin h → ℤ_[p]) → PS m CC) (hu : ∀ a, u a ∈ GroupRingImage₂ β FF (pA p h k)) :
    ν (u a0) ≤ (p : ℝ) ^ h * ν (∑ a ∈ T, br β a * u a) := by
  let U : (Fin h → ℤ_[p]) → M.Rg := fun a => ⟨u a, M.gp _ _ (hu a)⟩
  have := component_bound_closure_fractions (groupRingImage M F k) T M.b _ a0 (norm_component_le_groupRingImage M hL hch H hres T hT h0) (fun a => M.j (U a))
    fun a _ => mem_fraction_closure_of_mem_Gp M hF (U a) (hu a)
  have e1 : ∑ a ∈ T, M.b a * M.j (U a) = M.j (∑ a ∈ T, ⟨br β a, M.hb a⟩ * U a) := by
    rw [map_sum]; exact sum_congr rfl fun a _ => (map_mul _ _ _).symm
  rwa [e1, M.hj, M.hj, AddSubmonoidClass.coe_finsetSum] at this

lemma norm_pderiv_le_fractionClosure (hL : Lin io β) (hG : Gen β r) (hN : IsMultiplicativeSpectralNorm β r ν) (hch : isContinuousUnitCharacter M.b)
    (H : translationsIsometric p (M.c.comp io) ((Subring.closure F).map M.c) M.b k)
    {FF : Set CC} {k' : ℕ} (hF : ∀ x ∈ FF, M.c x ∈ groupRingFractionClosure M F k') (i : Fin (m + 1)) {u : PS m CC}
    (hu : u ∈ GroupRingImage₂ β FF (pA p h k')) : ν (pderiv (R := CC) i u) ≤ 2 * ((∑ l, ‖β i (Pi.single l 1)‖) * p) * ν u := by
  obtain ⟨D, hD0, hD⟩ := exists_pderiv_bound hL hG hN i
  set S := (∑ l, ‖β i (Pi.single l 1)‖) * (p : ℝ) with hS
  have hS0 : 0 ≤ S := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  let d : M.Rg → M.Rg := fun f => ⟨pderiv (R := CC) i f, (M.mem _).2 (hD _ ((M.mem _).1 f.2)).1⟩
  have hd : ∀ f, ‖M.j (d f)‖ ≤ D * ‖M.j f‖ := fun f => by
    rw [M.hj, M.hj]; exact (hD _ ((M.mem _).1 f.2)).2
  have hd1 : ∀ f : M.Rg, (f : PS m CC) ∈ GroupRingImage₂ β F (pA p h k') → ‖M.j (d f)‖ ≤ S * ‖M.j f‖ := fun f hf => by
    rw [M.hj, M.hj]; exact norm_pderiv_le_of_mem_groupRing M hL hch H i hf
  let U : M.Rg := ⟨u, M.gp _ _ hu⟩
  suffices hs : ‖M.j (d U)‖ ≤ 2 * S * ‖M.j U‖ by rwa [M.hj, M.hj] at hs
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := η / (D + S + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hη' : (D + S + 1) * ε = η := by rw [hε]; field_simp
  obtain ⟨z, hz, hzε⟩ := Metric.mem_closure_iff.1 (mem_fraction_closure_of_mem_Gp M hF U hu) ε hε0
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0, hw⟩ := exists_common_denominator_closure (groupRingImage M F k') {()} (fun _ => z) fun _ _ => hz
  obtain ⟨w, hw, ew⟩ := hw () (mem_singleton_self _)
  rw [dist_eq_norm] at hzε
  have hvp : 0 < ‖M.j v‖ := norm_pos_iff.2 hv0
  have e1 : ‖M.j (U * v - w)‖ ≤ ε * ‖M.j v‖ := by
    rw [map_sub, map_mul, ew, mul_comm (M.j v), ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hzε.le hvp.le
  have e2 : ‖M.j w‖ ≤ (‖M.j U‖ + ε) * ‖M.j v‖ := by
    rw [ew, norm_mul, mul_comm]
    have := norm_sub_norm_le z (M.j U)
    rw [norm_sub_rev] at this
    exact mul_le_mul_of_nonneg_right (by linarith) hvp.le
  have e3 : d U * v = d (U * v - w) + d w - U * d v := by
    apply Subtype.ext
    change pderiv (R := CC) i u * v = pderiv (R := CC) i (u * v - w) + pderiv (R := CC) i w - u * pderiv (R := CC) i v
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have e4 : ‖M.j (d U)‖ * ‖M.j v‖ ≤ ‖M.j (d (U * v - w))‖ + ‖M.j (d w)‖ + ‖M.j U‖ * ‖M.j (d v)‖ := by
    rw [← norm_mul, ← map_mul, e3, map_sub, map_add, map_mul, ← norm_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have e5 := (hd (U * v - w)).trans (mul_le_mul_of_nonneg_left e1 hD0)
  have e6 := (hd1 w hw).trans (mul_le_mul_of_nonneg_left e2 hS0)
  have e7 := mul_le_mul_of_nonneg_left (hd1 v hv) (norm_nonneg (M.j U))
  refine le_of_mul_le_mul_right ?_ hvp
  rw [← hη']
  have e8 := mul_pos hε0 hvp
  nlinarith

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De

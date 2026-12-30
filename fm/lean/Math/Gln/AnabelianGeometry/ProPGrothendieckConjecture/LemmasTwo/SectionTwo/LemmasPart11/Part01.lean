import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SenTheoryCharts (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] {k n : ℕ} {x : Fin n → Q}
omit [Fact p.Prime] in
theorem edge_relation_from_side (G : CuspidalGraphOfGroups Q k n) {e : Fin k} (r : G.t e * G.y (.inl (e, false)) * (G.t e)⁻¹ * G.y (.inl (e, true)) = 1) (s : Bool) {t₀ : Q} (ht : t₀ = if s then (G.t e)⁻¹ else G.t e) :
    G.y (.inl (e, !s)) = t₀ * (G.y (.inl (e, s)))⁻¹ * t₀⁻¹ := by
  subst ht
  cases s
  · simp only [Bool.not_false, Bool.false_eq_true, if_false]
    rw [eq_inv_of_mul_eq_one_right r]
    group
  · simp only [Bool.not_true, if_true]
    rw [eq_inv_of_mul_eq_one_right r]
    group
omit [Fact p.Prime] in
theorem mem_vertexGroup_of_edge_elem_conj (G : CuspidalGraphOfGroups Q k n) (rg : G.Rig) {e : Fin k} (r : G.t e * G.y (.inl (e, false)) * (G.t e)⁻¹ * G.y (.inl (e, true)) = 1) {s : Bool} {v v' : Fin (G.r + 1)} (ne : v ≠ v') (hv' : G.vx (.inl (e, !s)) = v')
    {t₀ : Q} (ht : t₀ = if s then (G.t e)⁻¹ else G.t e) {z h : Q} (z1 : z ≠ 1) (zc : z ∈ Cyc (G.y (.inl (e, !s)))) (hz : h⁻¹ * z * h ∈ G.D v) : t₀⁻¹ * h ∈ G.D v := by
  subst ht
  cases s
  · simp only [Bool.false_eq_true, if_false]
    exact (rg.2.1 e v h z z1 zc hz).elim (fun o => (ne (o.1.trans hv')).elim) fun o => o.2
  · simp only [if_true, inv_inv]
    have m : G.t e * z * (G.t e)⁻¹ ∈ Cyc (G.c e) := by
      have := map_mem_cyc_map₄ (MulAut.conj (G.t e)) (continuous_mulAut_conj₅ _) zc
      rw [MulAut.conj_apply, MulAut.conj_apply, show G.t e * G.y (.inl (e, !true)) * (G.t e)⁻¹ = (G.c e)⁻¹ from eq_inv_of_mul_eq_one_left r] at this
      rwa [Cyc, Subgroup.zpowers_inv] at this
    exact (rg.2.1 e v (G.t e * h) _ (fun o => z1 (conj_eq_one_iff.1 o)) m (by convert hz using 1; group)).elim (fun o => o.2) fun o => (ne (o.1.trans hv')).elim
theorem c1_nz (G : CuspidalGraphOfGroups Q k n) (st : G.Str p x) (cs : G.Cls x) (rg : G.Rig) {e : Fin k} {s : Bool} {v v' : Fin (G.r + 1)} (ne : v ≠ v') (al : ∀ w, w = v ∨ w = v') (e1 : ∀ e', e' = e)
    (hv : G.vx (.inl (e, s)) = v) (hv' : G.vx (.inl (e, !s)) = v') (lg : ∀ i, G.vx (.inr i) = v') (n0 : 0 < n) (φ : MulAut Q) (cφ : Continuous φ) (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G) (nat : G.NatBy p G φ u I)
    (mk : ∀ i, ConjCyc (x i) (φ (x i))) {t₀ : Q} (ht : t₀ = if s then (G.t e)⁻¹ else G.t e) :
    ∃ q, (∀ d, d ∈ G.D v' ↔ q * φ d * q⁻¹ ∈ G.D v') ∧ ∀ d, d ∈ G.D v ↔ t₀⁻¹ * (q * φ (t₀ * d * t₀⁻¹) * q⁻¹) * t₀ ∈ G.D v := by
  have cj : ∀ {H : Subgroup Q} {a : Q} (b : Q), a ∈ H → (a * b * a⁻¹ ∈ H ↔ b ∈ H) := fun {H a} b m => (H.mul_mem_cancel_right (inv_mem m)).trans (H.mul_mem_cancel_left m)
  have uf : ∀ b, G.vx b = v → b = .inl (e, s) := by
    rintro (⟨e', s'⟩ | i) h
    · rw [e1 e'] at h ⊢
      by_cases o : s' = s
      · rw [o]
      · rw [show s' = !s by cases s <;> cases s' <;> simp_all, hv'] at h
        exact (ne h.symm).elim
    · exact (ne (h.symm.trans (lg i))).elim
  have σ' : I.σ v' = v' := (al _).resolve_left fun o => Sum.inl_ne_inr (I.τ.injective
    ((uf _ ((I.hvx (.inl (e, !s))).trans (by rw [hv', o]))).trans (uf _ ((I.hvx (.inr ⟨0, n0⟩)).trans (by rw [lg, o]))).symm))
  have σv : I.σ v = v := (al _).resolve_right fun o => ne (I.σ.injective (o.trans σ'.symm))
  have τs : I.τ (.inl (e, s)) = .inl (e, s) := uf _ ((I.hvx _).trans (by rw [hv, σv]))
  have τn : I.τ (.inl (e, !s)) = .inl (e, !s) := (I.hfl (.inl (e, s))).trans (congrArg MarkedGraphOfGroups.flip τs)
  obtain ⟨f, f1, f2⟩ := nat
  obtain ⟨d, hd, pw⟩ := f2 (.inl (e, !s))
  rw [hv', σ'] at hd
  rw [hv', τn] at pw
  have rel := edge_relation_from_side G (st.2.1 e) s ht
  have y1 : G.y (.inl (e, !s)) ≠ 1 := fun o => (cs.1 e).1.1 (by
    have r := st.2.1 e
    cases s
    · exact o
    · rw [show G.y (.inl (e, false)) = 1 from o] at r
      exact (by simpa using r : G.y (.inl (e, true)) = 1))
  have z1 : (f v' * d)⁻¹ * φ (G.y (.inl (e, !s))) * (f v' * d) ≠ 1 := fun o => y1 (by
    have := (MarkedGraphOfGroups.cyc_eq_of_padicPower_unit pw).ge (self_mem_cyc₇ _)
    rw [o] at this
    exact Subgroup.mem_bot.1 (cyc_le_of_isClosed_of_mem (D := ⊥) isClosed_singleton (one_mem _) this))
  have key := mem_vertexGroup_of_edge_elem_conj G rg (st.2.1 e) ne hv' ht (h := (f v' * d)⁻¹ * φ t₀ * f v) z1 (MarkedGraphOfGroups.power_mem_aux pw) (by
    have := (f1 v (G.y (.inl (e, s)))⁻¹).1 (inv_mem (hv ▸ G.hy (.inl (e, s))))
    rw [σv] at this
    convert this using 1
    rw [rel]
    simp only [map_mul, map_inv]
    group)
  refine ⟨(f v' * d)⁻¹, fun a => ?_, fun a => ?_⟩
  · rw [f1 v' a, σ', ← cj ((f v')⁻¹ * φ a * f v') (inv_mem hd)]
    exact iff_of_eq (congrArg (· ∈ G.D v') (by group))
  · rw [f1 v a, σv, ← cj ((f v)⁻¹ * φ a * f v) key]
    refine iff_of_eq (congrArg (· ∈ G.D v) ?_)
    simp only [map_mul, map_inv]
    group
end ProPGrothendieck.MotivicMarkedExtensions.G

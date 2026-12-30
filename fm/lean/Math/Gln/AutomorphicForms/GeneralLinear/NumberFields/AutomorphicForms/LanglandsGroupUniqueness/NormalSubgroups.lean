import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Function Topology Filter
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique.PairP

variable {G G' : Cpt} {R : G → G' → Prop}

theorem one_one (h : Half R) : R 1 1 := by
  obtain ⟨g', r⟩ := h.total 1
  simpa using h.pow _ _ 0 r

theorem twin_rep (h : Half R) {d : ℕ} (ρ : Rep G d) : ∃ ρ' : Rep G' d, AgreeOnRelated R (tr ρ) (tr ρ') ∧ Pair R (componentMapKernel ρ) (componentMapKernel ρ') := by
  obtain ⟨f', c, t⟩ := h.twin _ (isCh_tr_rep ρ)
  obtain ⟨ρ', rfl⟩ := c.rep (d := d) (by rw [← t 1 1 (one_one h), tr_one])
  exact ⟨ρ', t, inferInstance, inferInstance, isClosed_continuousHomKer _, isClosed_continuousHomKer _, fun g g' r => by rw [mem_ker_iff_trace_eq_dim, mem_ker_iff_trace_eq_dim, t g g' r]⟩

theorem eq_one (h1 : St_char) (h : Half R) {g} (r : R g 1) : g = 1 :=
  isConj_one_left.1 ((h1 G).2.2.1 _ _ fun f c => by
    obtain ⟨f', -, t⟩ := h.twin f c
    rw [t _ _ r, t _ _ (one_one h)])

end GeneralLinearForms.Unique.PairP

namespace GeneralLinearForms.Unique
open PairP

theorem s_pair (h1 : St_char) : St_pair := by
  intro G G' R h
  refine ⟨⟨inferInstance, inferInstance, isClosed_singleton, isClosed_singleton, fun g g' r => ⟨?_, ?_⟩⟩, fun g g' e => ?_, fun d => twin_rep h.1,
    fun M M' g g' k k' p r r' m => ?_⟩
  · rintro (rfl : g = 1); exact eq_one h1 h.2 r
  · rintro (rfl : g' = 1); exact eq_one h1 h.1 r
  · obtain ⟨g'', r⟩ := h.1.total g
    obtain ⟨y, rfl⟩ := isConj_iff.1 ((h1 G').2.2.1 g'' g' fun f' c' => by
      obtain ⟨f, c, t⟩ := h.2.twin f' c'
      rw [t _ _ r, e f f' c c' fun a b s => (t b a s).symm])
    exact h.2.conj _ _ y r
  · obtain ⟨n, n', c, c', p⟩ := p
    obtain ⟨y, hy⟩ := isConj_iff.1 ((h1 (G'.quot M' c')).2.2.1 (proj M' g') (proj M' k') fun f ⟨d, σ, e⟩ => by
      obtain ⟨ρ, t, q⟩ := twin_rep h.2 (σ.comp (proj M'))
      obtain ⟨x, s⟩ := h.1.total (g⁻¹ * k)
      have : ρ (g⁻¹ * k) = 1 := (q.2.2.2.2 x _ s).1 (by
        show σ (QuotientGroup.mk x) = 1
        rw [(QuotientGroup.eq_one_iff x).2 ((p _ _ s).1 m), map_one])
      rw [map_mul, map_inv, inv_mul_eq_one] at this
      subst e
      exact (t _ _ r).trans ((congrArg (fun u : Matrix.unitaryGroup (Fin d) ℂ => u.1.trace) this).trans (t _ _ r').symm))
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨y, QuotientGroup.eq.1 hy⟩

end GeneralLinearForms.Unique

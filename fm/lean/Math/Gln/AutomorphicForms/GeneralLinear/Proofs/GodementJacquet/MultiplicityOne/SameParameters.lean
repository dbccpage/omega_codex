import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspSumsSameParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

theorem main : RankinSelbergIntegrals.St_ok0 → IsobaricUniqueness.St_uniq → St_same := by
  intro hok hu k _ _ x x' S hpar hev
  let σ : ℝ × Form k × Sys k → ℝ × Sys k := fun p => (p.1, fun v => if v ∈ S then 0 else p.2.2 v)
  have hx : ∀ p ∈ x, p ∈ x + x' := fun p hp => Multiset.mem_add.2 (Or.inl hp)
  have hx' : ∀ p ∈ x', p ∈ x + x' := fun p hp => Multiset.mem_add.2 (Or.inr hp)
  have hsum : ∀ y : Multiset (ℝ × Form k × Sys k), (∀ p ∈ y, p ∈ x + x') → IsobaricUniqueness.IsSum satakeSystemTheory S (y.map σ) := by
    intro y hy u hu'
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hu'
    refine ⟨⟨p.2.1, fun v hv => ?_⟩, fun v hv => if_pos hv⟩
    show Sat v p.2.1.φ (if v ∈ S then 0 else p.2.2 v)
    rw [if_neg hv]; exact hpar p (hy p hp) v hv
  have hcof : ∀ᶠ v in cofinite, v ∉ S :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => by simpa using hv)
  have key : ∀ (y : Multiset (ℝ × Form k × Sys k)) (v : Pl k), v ∉ S →
      IsobaricUniqueness.ev (y.map σ) v = y.bind fun p => (p.2.2 v).map (· * ((q v ^ p.1 : ℝ) : ℂ)) := by
    intro y v hv
    unfold IsobaricUniqueness.ev
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun p _ => by simp only [σ, if_neg hv]
  have hm : x.map σ = x'.map σ := by
    refine hu satakeSystemTheory hok k S _ _ (hsum x hx) (hsum x' hx') ?_
    filter_upwards [hcof, hev] with v hv hc
    rw [key x v hv, key x' v hv, hc]
  have hr : Multiset.Rel (fun p p' => σ p = σ p') x x' := Multiset.rel_map.1 (Multiset.rel_eq.2 hm)
  refine hr.mono fun p hp p' hp' he => ⟨by have h1 := congrArg Prod.fst he; exact h1, ?_⟩
  show ∀ᶠ v in cofinite, ∃ a, Sat v p.2.1.φ a ∧ Sat v p'.2.1.φ a
  filter_upwards [hcof] with v hv
  have e : p.2.2 v = p'.2.2 v := by
    have := congrFun (congrArg Prod.snd he) v
    simpa [σ, hv] using this
  refine ⟨p.2.2 v, hpar p (hx p hp) v hv, ?_⟩
  rw [e]; exact hpar p' (hx' p' hp') v hv

end GeneralLinearForms.GodementJacquet.CuspSumsSameParameters

import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

namespace GeneralLinearForms.Proofs₂.IsobaricLift

section
variable {k : Type} [Field k] [NumberField k]

theorem shift (S : Finset (Pl k)) (γ : Sys k) (t : ℝ) (h : Aut S γ) :
    Aut S (fun v => (γ v).map (· * ((q v ^ t : ℝ) : ℂ))) := by
  obtain ⟨m, hm, he⟩ := h
  refine ⟨m.map (fun x => (x.1 + t, x.2)), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hm y hy
  · intro v hv
    have hq : (0 : ℝ) < q v := by
      have : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by
        rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
      unfold q; exact_mod_cast this
    show _ = Multiset.map _ (γ v)
    rw [← he v hv]
    unfold ev
    rw [Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun x _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [Real.rpow_add hq]; push_cast; ring

theorem ev_cons (x : ℝ × Sys k) (m : Multiset (ℝ × Sys k)) (v : Pl k) :
    ev (x ::ₘ m) v = (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ)) + ev m v := by
  unfold ev; rw [Multiset.cons_bind]

end

theorem main : RecurrencesAndSeparation.St_pt → St_a0 → AutomorphicSumClosureProperties → LiftsOfSumsAreSums := by
  intro hpt ha0 hr k K _ _ _ _ _ S S' γ hst hov ⟨m, hm, he⟩
  have key : ∀ m : Multiset (ℝ × Sys k), IsSum satakeSystemTheory S m → Aut S' (res K (ev m)) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro _
      exact ⟨0, fun x hx => absurd hx (Multiset.notMem_zero x), fun w _ => by simp [ev, res]⟩
    | cons x m ih =>
      intro h
      have h1 := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
      obtain ⟨⟨f, hf⟩, -⟩ := h x (Multiset.mem_cons_self x m)
      have h2 : Aut S' (res K x.2) := (ha0 K S' _).2 (hst.1 f x.2 hf)
      have h3 := (hr K S').2.1 _ _ (shift S' _ x.1 h2) h1
      refine (hr K S').2.2.2.1 _ _ ?_ h3
      intro w _
      rw [Pi.add_apply]
      unfold res
      rw [ev_cons, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp]
      have hq : q w = q (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) := by
        unfold q; rw [((hpt k K).2.1 w).1]; push_cast; rfl
      have hp : (0 : ℝ) ≤ q (w.under (𝓞 k)) := by unfold q; positivity
      rw [mul_pow, hq, ← Real.rpow_natCast, ← Real.rpow_mul hp, mul_comm (_ : ℝ) x.1, Real.rpow_mul hp,
        Real.rpow_natCast]
      push_cast; rfl
  refine (hr K S').2.2.2.1 _ _ ?_ (key m hm)
  intro w hw
  unfold res
  rw [he _ fun h => hw ((hov w).2 h)]

end GeneralLinearForms.Proofs₂.IsobaricLift

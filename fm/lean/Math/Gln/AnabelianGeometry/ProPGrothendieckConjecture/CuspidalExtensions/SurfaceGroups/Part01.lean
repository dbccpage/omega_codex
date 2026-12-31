import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem CI_of : CentralisersProcyclicMalnormal → HyperbolicSurfaceCuspLemma → NoInvariantFunctional := by
  intro hZ hU p _ g n F _ _ _ S j k m h hm φ h1
  have key : ∀ (γ : F) (a : Fin j) (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))), γ ≠ 1 → (∀ t, Commute (t a) γ → φ t = 0) → m φ = 0 := by
    intro γ a φ hγ h0
    obtain ⟨x, -, x2, x3⟩ := hZ p g n F S γ h hγ
    have c1 : Continuous fun y : (Fin j → F) × ℤ_[p] => MulAut.conj (x (ofAdd y.2)) ∘ y.1 := continuous_pi fun i => by
      change Continuous fun y : (Fin j → F) × ℤ_[p] => x (ofAdd y.2) * y.1 i * (x (ofAdd y.2))⁻¹
      fun_prop
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ((gr_lc _ (φ.2.comp_continuous c1)).eventually_eq 0)
    obtain ⟨b, b0, hb⟩ : ∃ b : ℤ_[p], b ≠ 0 ∧ ‖b‖ < ε := by
      obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p e0
      exact ⟨p ^ N, pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), by rwa [PadicInt.norm_p_pow]⟩
    let c : Multiplicative ℤ_[p] →* MulAut F := MulAut.conj.comp (x.toMonoidHom.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft b)))
    let A : MulAction (Multiplicative ℤ_[p]) (Fin j → F) := MulAction.compHom _ c
    have hA : ∀ (s : Multiplicative ℤ_[p]) (t : Fin j → F), s • t = MulAut.conj (x (ofAdd (b * toAdd s))) ∘ t := fun _ _ => rfl
    have : ContinuousSMul (Multiplicative ℤ_[p]) (Fin j → F) := ⟨c1.comp (f := fun y : Multiplicative ℤ_[p] × (Fin j → F) => (y.2, b * toAdd y.1)) (by fun_prop)⟩
    have : Pf (Multiplicative ℤ_[p]) := { toCompactSpace := inferInstanceAs (CompactSpace ℤ_[p]), toTotallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p]) }
    have hi : ∀ (s : Multiplicative ℤ_[p]) t, φ (s • t) = φ t := fun s t => by
      have := congrFun (he (y := b * toAdd s) (by
        rw [dist_zero_right, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hb)) t
      simpa [hA] using this
    obtain ⟨ξ, y1, y2⟩ := cocycleZeroOnStabilisersBounds_holds (Multiplicative ℤ_[p]) (Fin j → F) _ (fun y => PadicInt.toZModPow k (toAdd y.1) * φ y.2)
      (((isLocallyConstant_toZModPow₉ k).comp_continuous (by fun_prop)).mul (φ.2.comp_continuous continuous_snd)) (fun s s' t => by simp [hi, add_mul]) fun s t e => by
        by_cases s0 : toAdd s = 0
        · simp [s0]
        · have := (mul_inv_eq_iff_eq_mul.1 (congrFun e a)).symm
          simp only [h0 t ((x2 _).2 (x3 (t a) (ofAdd (b * toAdd s)) _ (mul_ne_zero b0 s0) (mul_inv_eq_iff_eq_mul.2 this))), mul_zero]
    have := hm (x (ofAdd (b * 1))) ⟨ξ, y1⟩ (⟨ξ, y1⟩ + φ) fun t => by
      have := y2 (ofAdd 1) t
      rw [toAdd_ofAdd, map_one, one_mul, eq_sub_iff_add_eq'] at this
      exact this
    simpa using this
  obtain ⟨C, -, c1, c2⟩ := (φ.2 {0}).isClosed_compl.isCompact.induction_on
    (p := fun s => ∃ C, IsClopen C ∧ s ⊆ C ∧ ∀ φ : LocallyConstant (Fin j → F) (ZMod (p ^ k)), (∀ t ∉ C, φ t = 0) → m φ = 0)
    ⟨∅, isClopen_empty, le_rfl, fun φ e => (congrArg m (LocallyConstant.ext fun t => e t id)).trans m.map_zero⟩
    (fun s t l ⟨C, a, b, c⟩ => ⟨C, a, l.trans b, c⟩) (fun s t ⟨C, a, b, c⟩ ⟨C', a', b', c'⟩ => ⟨C ∪ C', a.union a', Set.union_subset_union b b', fun φ e => by
      have h1 := c (φ.indicator a) fun t ht => φ.indicator_of_notMem a ht
      have h2 := c' (φ - φ.indicator a) fun t ht => by
        by_cases o : t ∈ C
        · exact sub_eq_zero.2 (φ.indicator_of_mem a o).symm
        · exact sub_eq_zero.2 ((e t fun z => z.elim o ht).trans (φ.indicator_of_notMem a o).symm)
      rwa [map_sub, h1, sub_zero] at h2⟩) fun t ht => by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (show t ≠ 1 from fun e => ht (e ▸ h1))
      obtain ⟨γ, hγ⟩ := not_forall.1 fun e => ha ((hU p g n F S h).1.le (Subgroup.mem_center_iff.2 e))
      obtain ⟨C, c1, c2, c3⟩ := compact_exists_isClopen_in_isOpen (U := {s : Fin j → F | γ * s a ≠ s a * γ}) (isOpen_ne_fun (by fun_prop) (by fun_prop)) hγ
      exact ⟨C, mem_nhdsWithin_of_mem_nhds (c1.isOpen.mem_nhds c2), C, c1, le_rfl, fun φ e => key γ a φ (fun e => hγ (by simp [e])) fun s hs => e s fun o => c3 o hs.eq.symm⟩
  exact c2 φ fun t ht => not_not.1 fun o => ht (c1 o)
end ProPGrothendieck.CuspidalExtension

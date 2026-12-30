import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferInverseCuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.GammaMultiplicativity

theorem q_nn {k : Type} [Field k] [NumberField k] (v : Pl k) : 0 ≤ q v := by
  unfold q; exact Nat.cast_nonneg _

theorem eval_map_neg_inverse_eq_map_inv {k : Type} [Field k] [NumberField k] (m : Multiset (ℝ × Sys k)) (v : Pl k) :
    ev (m.map fun x => (-x.1, iv x.2)) v = (ev m v).map (·⁻¹) := by
  unfold ev
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => ?_
  simp only [iv, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [Real.rpow_neg (q_nn v), mul_inv, Complex.ofReal_inv]

theorem cusp_inverseSystem (h0 : RankinSelbergIntegrals.St_ok0) {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (a : Sys k)
    (h : satakeSystemTheory.Cusp S a) : satakeSystemTheory.Cusp S (iv a) :=
  (h0.api k).congr S _ _ (fun v hv => (((h0.api k).uni S a h v hv).1).symm) ((h0.api k).cj S a h)

theorem main : RankinSelbergIntegrals.St_ok0 → WhittakerExponentBound.St_cIv → InductionShiftsNonneg → InductionHasNoShift := by
  intro h0 hI h1 k K _ _ _ _ _ T T' b m hA hO hb hm he x hx
  have p1 := h1 k K T T' b m hA hO hb hm he x hx
  have p2 := h1 k K T T' (iv b) (m.map fun x => (-x.1, iv x.2)) hA hO (cusp_inverseSystem h0 T' b hb)
    (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      refine ⟨cusp_inverseSystem h0 T _ (hm z hz).1, fun v hv => ?_⟩
      simp [iv, (hm z hz).2 v hv])
    (by
      intro v hv
      rw [eval_map_neg_inverse_eq_map_inv, he v hv, ← hI k K b]; rfl)
    (-x.1, iv x.2) (Multiset.mem_map.2 ⟨x, hx, rfl⟩)
  simp only at p2
  linarith

end GeneralLinearForms.Proofs₂.TransferInverseCuspidal

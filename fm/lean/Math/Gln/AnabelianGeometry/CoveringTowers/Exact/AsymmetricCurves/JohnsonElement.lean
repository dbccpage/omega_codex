import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.AdamsOperations
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.LeadingTermsOfTraces
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.JohnsonMagnusFirstOrder

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Matrix First
open PadicInt (toZMod)

variable {p g : ℕ} [Fact p.Prime]

theorem exists_form_eq (f : (Fin g ⊕ Fin g → ℤ_[p]) →+ ZMod p) : ∃ t, ∀ v, toZMod (Symplectic.form t v) = f v := by
  choose y hy using fun i => ZMod.ringHom_surjective toZMod (f (Pi.single i 1))
  refine (Symplectic.exists_form_eq_dotProduct y).imp fun t ht v => ?_
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  rw [ht, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨n, d, h⟩ := exists_eq_natCast_add (v i)
  rw [map_mul, h, ← nsmul_eq_mul, ← nsmul_one, Pi.single_add, Pi.single_smul', Pi.single_smul']
  simp only [map_add, map_nsmul]
  simp [hy, mul_comm]

theorem isAsymmetric_of_hasJohnsonElement : AsymmetricOfJohnsonElement := fun p g _ G ρ Φ hg hp h H => by
  have small {k : ℕ} (h₀ : 0 < k) (h₁ : k < p) : (k : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff ..).not.2 (Nat.not_dvd_of_pos_of_lt h₀ h₁)
  have : NeZero (g - 1) := ⟨by omega⟩
  obtain ⟨M⟩ := nonempty_model Φ (by omega)
  obtain ⟨c, hc, s, s', f, a, x, hf, ha, ha', hx, hx', moved⟩ := H.exists_johnsonElement_mem_torelli h (small (k := 2) two_pos (by omega))
  obtain ⟨t, ht⟩ := exists_form_eq (.mk' (fun v => (Layer.lift s.toHom ((layerEquiv h).symm (.ofAdd v))).toAdd)
    (by simp))
  have hs (y) : toZMod (pairing (layerEquiv h) t (Layer.mk _ y)).toAdd = s y := by simp [toAdd_pairing, ht]
  obtain ⟨w, hw⟩ := Symplectic.exists_isFrame (l' := Fin (g - 1)) (t := t) (by simp only [Fintype.card_fin]; omega) <| by
    rw [← hs, Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal, toAdd_pairing,
      Symplectic.form, dotProduct] at ha
    exact (IsLocalRing.exists_of_isUnit_sum ha).imp fun _ hi => isUnit_of_mul_isUnit_left hi.2
  let r := ρ.comap Φ.proj Φ.proj_surjective
  obtain ⟨V, hV⟩ := exists_fibreLattice_point (ρ := r) M.action (layerEquiv_layerAction h) hw
  have one {e : Φ.group} (he : e ∈ torelli Φ) : r.hom e = 1 := (mem_torelli_iff_hom_eq_one h).1 he
  have le : torelli Φ ≤ pairingStabilizer r t := fun e he x => by rw [one he, one_mulVec]
  have full (v b) : ∃ (e : _) (m : ZMod p), m ≠ 0 ∧ ScalarLevel.reduce (V.rep e) = m • Symplectic.transvection v b := by
    obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective toZMod b
    obtain ⟨v, rfl⟩ := (ZMod.ringHom_surjective toZMod).comp_left v
    obtain ⟨e, he⟩ := r.full _ (Symplectic.transvection_mem (w *ᵥ v) b)
    have := hV ⟨e, mem_pairingStabilizer he (hw.orthogonal v)⟩ _ _ he
    rw [mulVec_mulVec, hw.coordinates_mul, one_mulVec] at this
    exact ⟨_, this⟩
  refine isAsymmetric_of_leading_trace h M (by omega) (pairing (layerEquiv h) t) fun μ h₀ h₁ => ?_
  obtain ⟨d, u, hd, hu, mem⟩ := exists_leading_trace (F := ZMod p) (σ := V.rep) (D := (torelli Φ).subgroupOf _)
    (small Fintype.card_pos (by simp; omega)) (fun v b => (full v b).imp fun _ => .imp fun _ => And.right)
    Subgroup.normal_subgroupOf (fun e he => by
      obtain ⟨m, -, hm⟩ := hV e 0 0 ((one he).trans (by simp [Symplectic.transvection]))
      exact ScalarLevel.mem_level_succ (F := ZMod p) (a := 0) (c := 0) (B := V.rep e) (d := m) (by simp)
        (hm.trans (by simp [Symplectic.transvection])))
    (fun scalar => moved (apply_conj_eq_of_mem_level V (by omega) (full · 1) hs (c := ⟨c, le hc⟩) hc (scalar hc)
      hf ha ha' hx hx')) h₀ h₁
  refine ⟨d, u, hd, hu, Submodule.span_mono (Set.image_subset_iff.2 fun e he => ?_) mem⟩
  rw [← Subgroup.inclusion_range le, ← map_commutator_eq] at he
  obtain ⟨e, he, rfl⟩ := he
  exact ⟨e, he, (V.trace_rep (Subgroup.inclusion le e) (M.magnus e) _ (M.magnus_apply e) (M.complex.hasTrace_trace _)).symm⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve

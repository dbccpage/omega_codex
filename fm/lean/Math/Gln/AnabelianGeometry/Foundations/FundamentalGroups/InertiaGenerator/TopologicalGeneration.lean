import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Uniqueness

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T] [IsGalois L T]

theorem pow_apply_mem_valuationSubring_iff₂ (W : ValuationSubring T) (σ : T ≃ₐ[L] T) (hσ : ∀ x, σ x ∈ W ↔ x ∈ W)
    (n : ℕ) : ∀ x, (σ ^ n) x ∈ W ↔ x ∈ W := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [pow_succ', AlgEquiv.mul_apply, hσ, ih]

theorem isClosed_valuationDecompositionGroup (W : ValuationSubring T) :
    IsClosed (valuationDecompositionGroup (F' := L) W : Set (T ≃ₐ[L] T)) := by
  have e : (valuationDecompositionGroup (F' := L) W : Set (T ≃ₐ[L] T)) =
      ⋂ a : T, {σ : T ≃ₐ[L] T | σ a ∈ W ↔ a ∈ W} := by
    ext σ; simp only [Set.mem_iInter]; rfl
  rw [e]
  refine isClosed_iInter fun a => ?_
  obtain ⟨K, h1, -, ha⟩ := exists_finite_galois_layer_mem (L := L) a
  haveI := h1
  exact isClosed_of_determined_on_finite_layer _ K (fun σ σ' hag hσ => by
    change σ' a ∈ W ↔ a ∈ W
    rw [← hag a ha]; exact hσ)

theorem valuationDecompositionGroup_topologically_generated [IsAlgClosed k] (hL : IsFunField k L) {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (hN : ∀ N : Subgroup (T ≃ₐ[L] T), N.Normal → IsOpen (N : Set (T ≃ₐ[L] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    {z : ℕ → k} (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a)
    (W : ValuationSubring T) (hW : W ≠ ⊤) (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (V : HPlace k L) (hV : W.comap (algebraMap L T) = V.1) {t : L} (ht : IsUnif V t)
    (si : T ≃ₐ[L] T) (hsi : canonicalCongruencesAt W l z t si) :
    valuationDecompositionGroup (F' := L) W = (Subgroup.zpowers si).topologicalClosure := by
  apply le_antisymm
  · intro g hg
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff_nhds]
    intro U hU
    have hs : (fun h => g * h) ⁻¹' U ∈ nhds (1 : T ≃ₐ[L] T) :=
      (continuous_mul_left g).continuousAt.preimage_mem_nhds (by rwa [mul_one])
    obtain ⟨E, hEf, hEs⟩ := (krullTopology_mem_nhds_one_iff L T _).1 hs
    set K := IntermediateField.normalClosure L ↥E T
    have hEK : E ≤ K := IntermediateField.le_normalClosure E
    obtain ⟨π, b, c, hπK, hπ0, hπ1, hval, hte, hres, -, hc⟩ :=
      exists_uniformizer_on_layer hL hl hN W hW hk V hV ht K
    have ht1 := valuation_uniformizer_lt_one W V hV ht
    have hgW : ∀ x, g x ∈ W ↔ x ∈ W := hg
    obtain ⟨c₀, hc₀, hgπ⟩ := exists_rootOfUnity_congr_uniformizer_quotient W K hk hres hπK hπ0 hte ht1 g (fun x _ => hgW x)
    haveI : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
    obtain ⟨n, -, hn⟩ := (hz b).1.eq_pow_of_pow_eq_one hc₀
    set ζ := algebraMap L T (algebraMap k L (z b))
    have hζ1 : W.valuation ζ = 1 :=
      valuation_const_eq_one₅ ((algebraMap L T).comp (algebraMap k L)) W hk (compatibleRoots_ne_zero hl.pos hz b)
    have hpow : ∀ m : ℕ, W.valuation ((si ^ m) π / π - ζ ^ m) < 1 := by
      intro m
      induction m with
      | zero => simp [div_self hπ0]
      | succ m ih =>
        set x := (si ^ m) π
        have hx0 : x ≠ 0 := (map_ne_zero _).2 hπ0
        have hvx : W.valuation x = W.valuation π :=
          valuation_map_uniformizer_eq W K (si ^ m) (fun y _ => pow_apply_mem_valuationSubring_iff₂ W si hsi.1 m y) hπK hπ0 hte ht1
        have hte' : W.valuation (algebraMap L T t) = W.valuation x ^ (l ^ b) := by rw [hvx, hte]
        have hA := hsi.2 x b 1 hx0 (valuation_pow_mul_zpow_neg_one_eq_one hx0 hte')
        rw [zpow_one] at hA
        have hζm : W.valuation (ζ ^ m) = 1 := by rw [map_pow, hζ1, one_pow]
        have hprod := valuation_mul_sub_mul_units_lt_one W hζ1 hζm hA ih
        rw [div_mul_div_cancel₀ hx0, ← pow_succ'] at hprod
        rw [pow_succ', AlgEquiv.mul_apply]
        exact hprod
    have hc0 : c₀ ≠ 0 := by
      intro h; rw [h, zero_pow (pow_ne_zero _ hl.ne_zero)] at hc₀; exact zero_ne_one hc₀
    have hζc := valuation_const_eq_one₅ ((algebraMap L T).comp (algebraMap k L)) W hk hc0
    have h2 : W.valuation ((si ^ n) π / π - algebraMap L T (algebraMap k L c₀)) < 1 := by
      rw [← hn, map_pow, map_pow]; exact hpow n
    have hagree := aut_eq_on_layer_of_tameCharacter_eq W K hk hres hπK hπ0 hval hc (hz c).1
      (by push_cast; exact pow_ne_zero _ hlk) g (si ^ n) (fun x _ => hgW x)
      (fun x _ => pow_apply_mem_valuationSubring_iff₂ W si hsi.1 n x) hζc hgπ h2
    refine ⟨si ^ n, ?_, pow_mem (Subgroup.mem_zpowers si) n⟩
    have hmem : g⁻¹ * si ^ n ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change g⁻¹ ((si ^ n) x) = x
      rw [← hagree x (hEK hx), AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have := hEs hmem
    simpa using this
  · refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_valuationDecompositionGroup W)
    rw [Subgroup.zpowers_le]
    exact hsi.1

end

end G
end PadicSections

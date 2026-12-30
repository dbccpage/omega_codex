import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem regularForm_map_ringAut {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} (σ : RingAut F) (hv : ∀ a, v (σ a) = v a)
    (hD : ∀ a, D (σ a) = σ (D a)) (hc : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ c) (hL : ∀ a, σ a ∈ L ↔ a ∈ L') {ξ : F} (h : ReducesToRegularForm v D L' ξ) : ReducesToRegularForm v D L (σ ξ) := by
  refine ⟨(hL ξ).2 h.1, fun W s pt un => ?_⟩
  let W' : ValuationSubring F := W.comap (σ : F →+* F)
  have mW : ∀ a, a ∈ W' ↔ σ a ∈ W := fun a => ValuationSubring.mem_comap
  have e : (W'.valuation).IsEquiv (W.valuation.comap (σ : F →+* F)) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    exact mW x
  have le : ∀ a b, W'.valuation a ≤ W'.valuation b ↔ W.valuation (σ a) ≤ W.valuation (σ b) := fun a b => e a b
  have lt : ∀ a, W'.valuation a < 1 ↔ W.valuation (σ a) < 1 := fun a => by
    have := le 1 a
    rw [map_one, map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have ss : σ (σ.symm s) = s := σ.apply_symm_apply s
  have pt' : IsSpecialFibrePoint₂ p v W' := ⟨fun a m => hv a ▸ pt.1 _ ((mW a).1 m), fun a m => (mW a).2 (pt.2.1 _ (by rwa [hv])), fun c m => (mW _).2 (by rw [hc]; exact pt.2.2.1 c m), by
    obtain ⟨a, a1, a2⟩ := pt.2.2.2
    exact ⟨σ.symm a, by rw [← hv, σ.apply_symm_apply]; exact a1, fun m => a2 (by simpa using (mW _).1 m)⟩⟩
  have un' : IsParameterAt L' W' (σ.symm s) := ⟨(hL _).1 (by rw [ss]; exact un.1), (lt _).2 (by rw [ss]; exact un.2.1), fun a m n => (le _ _).2 (by rw [ss]; exact un.2.2 _ ((hL a).2 m) ((lt a).1 n))⟩
  have := (mW _).1 (h.2 W' _ pt' un')
  rwa [map_div₀, ← hD, ss] at this
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {U V H : Subgroup X.P} {l : ℕ}
theorem inv_mem_decomposition {δ : X.P} (h : δ ∈ X.DecompositionSet₂ X.v) : δ⁻¹ ∈ X.DecompositionSet₂ X.v := fun a => by
  have := h (X.T.af δ⁻¹ a)
  rwa [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply, eq_comm] at this
abbrev v2_c (H : Subgroup X.P) (g : X.P) : Subgroup X.P := H.comap (MulAut.conj g).toMonoidHom
theorem v2_cm {g x : X.P} : x ∈ v2_c X H g ↔ g * x * g⁻¹ ∈ H := Iff.rfl
theorem isLineSubgroup_conj [nU : U.Normal] [nV : V.Normal] (g : X.P) (h : IsLineSubgroup X U V l H) : IsLineSubgroup X U V l (v2_c X H g) := by
  refine ⟨fun x m => h.1 (nV.conj_mem x m g), fun x m => by simpa [mul_assoc] using nU.conj_mem _ (h.2.1 m) g⁻¹, ?_⟩
  rw [Subgroup.relIndex_comap, show U.map (MulAut.conj g).toMonoidHom = U from Subgroup.ext fun x => ⟨by rintro ⟨y, m, rfl⟩; exact nU.conj_mem y m g, fun m => ⟨g⁻¹ * x * g, by simpa using nU.conj_mem x m g⁻¹, by simp [mul_assoc]⟩⟩]
  exact h.2.2
theorem noNewExactForm_conj_of_mem_decomposition [nU : U.Normal] [nV : V.Normal] {δ : X.P} (hδ : δ ∈ X.DecompositionSet₂ X.v) (h : NoNewExactForm X U V l H) : NoNewExactForm X U V l (v2_c X H δ) := by
  refine ⟨isLineSubgroup_conj X δ h.1, fun s hs ns G hG vG rg sm => ?_⟩
  have af2 : ∀ a b x, X.T.af (a * b) x = X.T.af a (X.T.af b x) := fun a b x => by rw [map_mul]; rfl
  have hL : ∀ a, X.T.af δ a ∈ fx (Qb p) X.T.af H ↔ a ∈ fx (Qb p) X.T.af (v2_c X H δ) := fun a => by
    rw [tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun w d m => (X.T.af δ).injective ?_, fun w d m => ?_⟩
    · rw [← af2, show δ * d = δ * d * δ⁻¹ * δ by group, af2, w (δ * d * δ⁻¹) m]
    · rw [← af2, show d * δ = δ * (δ⁻¹ * d * δ) by group, af2, w _ (show δ * (δ⁻¹ * d * δ) * δ⁻¹ ∈ H by simpa [mul_assoc] using m)]
  have := h.2 (δ * s * δ⁻¹) (nU.conj_mem s hs δ) ns (X.T.af δ G) ((hL G).2 hG) (by rw [hδ]; exact vG) (by
    rw [T1.H.derivation_action_comm₂]; exact regularForm_map_ringAut (X.T.af δ) hδ (fun a => T1.H.derivation_action_comm₂ X δ a) (fun c => X.T.lin.1 δ c) hL rg) (by
    have e : ∑ j ∈ Finset.range l, X.T.af ((δ * s * δ⁻¹) ^ j) (X.D (X.T.af δ G)) = X.T.af δ (∑ j ∈ Finset.range l, X.T.af (s ^ j) (X.D G)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [T1.H.derivation_action_comm₂, ← af2, ← af2, conj_pow]
      congr 2; group
    rw [e, hδ]; exact sm)
  rwa [T1.H.derivation_action_comm₂, hδ] at this
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

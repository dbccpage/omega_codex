import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Generators
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {g h x φ : 𝔾 p} {w : Place p} {S : Set (Place p)}
variable {A B : Type} [CommRing A] [CommRing B] (θ : D.W →* Aˣ)

theorem V_map (f : A →+* B) : (D.V θ).map f = D.V ((Units.map f.toMonoidHom).comp θ) := by
  ext g i j; simp [V_apply, apply_ite f]

theorem V_K1 {g : D.GK} (hg : (g : 𝔾 p) ∈ D.K1) : D.V θ g = Matrix.diagonal fun j => (θ (D.ξ j g) : A) := by
  ext i j
  rw [V_apply, D.act_K1 hg, Matrix.diagonal_apply]
  split_ifs with h <;> simp [*]

theorem V_mulVec (g : D.GK) (v : ZMod p → A) (j) : (D.V θ g).mulVec v (D.act g j) = θ (D.ξ j g) * v j := by
  have : ∀ k, D.act g j = D.act g k ↔ j = k := fun k => by
    rcases Int.units_eq_one_or (D.ω g) with h | h <;> simp [act, h]
  simp [Matrix.mulVec, dotProduct, V_apply, this]

theorem V_N {g : D.GK} (hg : (g : 𝔾 p) ∈ D.N) : D.V θ g = 1 := by simp [D.V_K1 θ (D.N_le_K1 hg), D.ξ_N hg]

theorem V_unram (hw : w ∉ pPlaces p) {g : D.GK} (hg : (g : 𝔾 p) ∈ w.I) : D.V θ g = 1 := by
  simp [D.V_K1 θ (D.K1_unram w ⟨hg, D.K_le_F g.2⟩), D.ξ_unram _ w hw g hg g.2]

theorem V_cK_eq_V_inv_neg (g : D.GK) (i j) : D.V θ (D.cK g) i j = D.V θ g⁻¹ (-j) (-i) := by
  have hg := D.K_le_F g.2
  have h1 : D.act (D.cK g) j = -D.act g (-j) := by
    have := D.act_mul (D.K_le_F (D.cK g).2) D.c_mem_F (-j)
    simpa [D.act_mul D.c_mem_F hg] using this.symm
  rw [V_apply, V_apply, h1, coe_conj_complexConjugation, D.ξ_c _ _ g.2, Subgroup.coe_inv]
  by_cases h : i = -D.act g (-j)
  · have e := D.ξ_mul (inv_mem g.2) g.2 (-j)
    rw [inv_mul_cancel, ξ_one] at e
    rw [if_pos h, h, neg_neg, ← D.act_mul (inv_mem hg) hg, inv_mul_cancel, act_one, if_pos rfl,
      eq_inv_of_mul_eq_one_left e.symm]
  · rw [if_neg h, if_neg fun e => h ?_]
    rw [e, ← D.act_mul hg (inv_mem hg)]; simp

theorem V_isRep [IsLocalRing A] (hp : (p : A) ∈ IsLocalRing.maximalIdeal A)
    (hθ : ∀ x, (θ x : A) - 1 ∈ IsLocalRing.maximalIdeal A) (hS : pPlaces p ⊆ S) : (D.V θ).IsRep A S := by
  refine ⟨hp, MatRep.cont_iff.2 fun n => ?_, fun g ⟨w, hw, hg⟩ => D.V_unram θ (fun h => hw (hS h)) hg⟩
  obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem hp hθ n
  have h1 : ∀ᶠ g : D.GK in nhds 1, (g : 𝔾 p) ∈ D.K1 :=
    (D.K1.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem D.K1)
  have h2 : ∀ j, ∀ᶠ g : D.GK in nhds 1, D.ξ j g ∈ U := fun j =>
    (U.isOpen.preimage ((D.ξ_continuousOn j).comp_continuous continuous_subtype_val
      fun g : D.GK => g.2)).mem_nhds (by simp)
  filter_upwards [h1, Filter.eventually_all.2 h2] with g a b i j
  rw [D.V_K1 θ a]
  by_cases h : i = j
  · simpa [h] using hU _ (b j)
  · simp [h]

theorem constantCoeff_θ₀ (x : D.W) : MvPowerSeries.constantCoeff (D.θ₀ x).1 = 1 := by
  rw [coe_θ₀, Iwasawa.constantCoeff_coords]; simp

theorem θ₀_injective : Function.Injective D.θ₀ := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have h : Iwasawa.of (ZMod p) a = 1 := by simpa [coe_θ₀] using congrArg Units.val ha
  refine Aux.eq_one_of_forall_mem fun O => (QuotientGroup.eq_one_iff (N := O.toSubgroup) a).1 ?_
  refine MonoidAlgebra.of_injective (R := ZMod p) ?_
  simpa [MonoidAlgebra.one_def] using congrArg (Iwasawa.proj O) h

end ArtinSoluble.R.Setting

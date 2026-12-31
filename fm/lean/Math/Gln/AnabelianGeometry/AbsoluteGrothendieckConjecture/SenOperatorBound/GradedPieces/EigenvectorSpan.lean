import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.GradedPieces.HomogeneousParts
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {R : ℕ} (Θ : W0 R 4 → W0 R 4 → ℂ_[p])
open Submodule

def seriesOfLengthGe (d : ℕ) : Submodule ℂ_[p] (W0 R 4 → ℂ_[p]) where
  carrier := {y | Low p d y}
  add_mem' := fun {x z} hx hz => gr_low_add p x z hx hz
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx w hw => by simp [show x w = 0 from hx w hw]

theorem mem_seriesOfLengthGe {d : ℕ} {y : W0 R 4 → ℂ_[p]} : y ∈ seriesOfLengthGe p d ↔ Low p d y := Iff.rfl

theorem gr_low_five {d : ℕ} (hd : 5 ≤ d) {y : W0 R 4 → ℂ_[p]} (hy : Low p d y) : y = 0 := by
  funext w; exact hy w (by have := w.2; omega)

def gr_E : Set (W0 R 4 → ℂ_[p]) := {z | ∃ e, IsLowWeightEigenvectorModLength3 p Θ z e}

def eigenvectorProducts : ℕ → Set (W0 R 4 → ℂ_[p])
  | 0 => {truncOne}
  | n + 1 => Set.image2 truncMul (gr_E p Θ) (eigenvectorProducts n)

theorem eigenvectorProducts_zero : eigenvectorProducts p Θ 0 = {truncOne} := rfl
theorem eigenvectorProducts_succ (n : ℕ) : eigenvectorProducts p Θ (n + 1) = Set.image2 truncMul (gr_E p Θ) (eigenvectorProducts p Θ n) := rfl

theorem low_of_mem_eigenvectorProducts (n : ℕ) : ∀ x ∈ eigenvectorProducts p Θ n, Low p n x := by
  induction n with
  | zero => intro x _ w hw; omega
  | succ n ih =>
    rintro x ⟨z, ⟨e, he⟩, x', hx', rfl⟩
    exact gr_low_mono p (by omega) _ (gr_low_mul p z x' he.2.1 (ih x' hx'))

theorem span_eigenvectorProducts_le_seriesOfLengthGe (n : ℕ) : span ℂ_[p] (eigenvectorProducts p Θ n) ≤ seriesOfLengthGe p n :=
  span_le.mpr fun x hx => low_of_mem_eigenvectorProducts p Θ n x hx

theorem gr_span_E_low : span ℂ_[p] (gr_E p Θ) ≤ seriesOfLengthGe p 1 :=
  span_le.mpr fun _ ⟨_, he⟩ => he.2.1

def gr_M : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] (W0 R 4 → ℂ_[p]) :=
  LinearMap.mk₂ ℂ_[p] truncMul add_truncMul smul_truncMul truncMul_add truncMul_smul

theorem gr_mul_span {A B : Set (W0 R 4 → ℂ_[p])} {a b : W0 R 4 → ℂ_[p]} (ha : a ∈ span ℂ_[p] A)
    (hb : b ∈ span ℂ_[p] B) : truncMul a b ∈ span ℂ_[p] (Set.image2 truncMul A B) := by
  have := apply_mem_map₂ (gr_M p) ha hb
  rw [map₂_span_span] at this
  simpa [gr_M] using this

def gr_lp : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) where
  toFun y := fun i => y (s1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mem_span_eigenvectors_sup_seriesOfLengthGe_two (hS : Str p Θ) (y : W0 R 4 → ℂ_[p]) (hy : Low p 1 y) :
    y ∈ span ℂ_[p] (gr_E p Θ) ⊔ seriesOfLengthGe p 2 := by
  have h1 : gr_lp p y ∈ (span ℂ_[p] (gr_E p Θ)).map (gr_lp p) := by
    rw [map_span]
    have : gr_lp p '' gr_E p Θ = {a | ∃ z e, IsLowWeightEigenvectorModLength3 p Θ z e ∧ a = fun i => z (s1 i)} := by
      ext a; constructor
      · rintro ⟨z, ⟨e, he⟩, rfl⟩; exact ⟨z, e, he, rfl⟩
      · rintro ⟨z, e, he, rfl⟩; exact ⟨z, ⟨e, he⟩, rfl⟩
    rw [this, hS.2]; exact mem_top
  obtain ⟨v, hv, hvy⟩ := h1
  refine mem_sup.mpr ⟨v, hv, y - v, ?_, by abel⟩
  have hv1 : Low p 1 v := gr_span_E_low p Θ hv
  rintro ⟨_ | ⟨i, _ | ⟨j, l⟩⟩, hl⟩ hw
  · simp [show y emptyWord = 0 from hy emptyWord (by simp), show v emptyWord = 0 from hv1 emptyWord (by simp)]
  · have := congrFun hvy i
    simp only [gr_lp, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp [this]
  · simp at hw

theorem gr_mul_sup {n : ℕ} {a b : W0 R 4 → ℂ_[p]} (ha : a ∈ span ℂ_[p] (gr_E p Θ) ⊔ seriesOfLengthGe p 2)
    (hb : b ∈ span ℂ_[p] (eigenvectorProducts p Θ n) ⊔ seriesOfLengthGe p (n + 1)) :
    truncMul a b ∈ span ℂ_[p] (eigenvectorProducts p Θ (n + 1)) ⊔ seriesOfLengthGe p (n + 1 + 1) := by
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_sup.mp ha
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_sup.mp hb
  have l1 : Low p 1 a1 := gr_span_E_low p Θ ha1
  have l2 : Low p n b1 := span_eigenvectorProducts_le_seriesOfLengthGe p Θ n hb1
  have l3 : Low p 2 a2 := ha2
  have l4 : Low p (n + 1) b2 := hb2
  rw [add_truncMul, truncMul_add, truncMul_add, add_assoc (truncMul a1 b1)]
  refine add_mem_sup (gr_mul_span p ha1 hb1) ((seriesOfLengthGe p _).add_mem ?_ ((seriesOfLengthGe p _).add_mem ?_ ?_))
  · exact gr_low_mono p (by omega) _ (gr_low_mul p _ _ l1 l4)
  · exact gr_low_mono p (by omega) _ (gr_low_mul p _ _ l3 l2)
  · exact gr_low_mono p (by omega) _ (gr_low_mul p _ _ l3 l4)

theorem gr_span (hS : Str p Θ) (n : ℕ) :
    ∀ y, Low p n y → y ∈ span ℂ_[p] (eigenvectorProducts p Θ n) ⊔ seriesOfLengthGe p (n + 1) := by
  induction n with
  | zero =>
    intro y _
    refine mem_sup.mpr ⟨y emptyWord • truncOne, smul_mem _ _ (subset_span (Set.mem_singleton _)),
      y - y emptyWord • truncOne, ?_, by abel⟩
    intro w hw
    have : w = emptyWord := Subtype.ext (List.length_eq_zero_iff.mp (by omega))
    subst this; simp [truncOne]
  | succ n ih =>
    intro y hy
    rw [gr_dec p y, show y emptyWord = 0 from hy emptyWord (by simp), zero_smul, zero_add]
    exact sum_mem fun i _ => gr_mul_sup p Θ (mem_span_eigenvectors_sup_seriesOfLengthGe_two p Θ hS _ (gr_low_X p i)) (ih _ (gr_low_sh p i y hy))

end
end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusGradedPieces

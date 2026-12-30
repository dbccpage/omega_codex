import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModule
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S T : Set (Pl K)} {F : Type} [AddCommGroup F] [Module R F]


theorem pi_fine {w : GA K n → Rˣ} (le : S ⊆ T) {g : GA K n → F}
    (hg : g ∈ coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w))) {y : GA K n} (hy : y ∈ 𝔫.fine X S) (x : GA K n) :
    (w y : R) • g (x * part S y) = g x := by
  obtain ⟨h', hh', e⟩ := Submodule.mem_map.1 (hg.1 x)
  have e' (a : GA K n) : h' (part T a) = g (x * part T a) := congrFun e a
  have k := (hh'.1 1).1 (y, (), (w y : R)) ⟨hy, rfl⟩ 1
  have s1 : part T (part S y) = part S y := by rw [part_part, Set.inter_eq_right.2 le]
  simp only [one_mul, map_one] at k
  rw [← s1, ← e', s1]
  have := e' 1
  simp only [map_one, mul_one] at this
  rw [← this]
  simpa using k



theorem one_mem_set : (1 : GroupTimesTorus n M K) ∈ 𝔫.set S :=
  ⟨by simpa [cut] using 𝔫.𝕂.one_mem, ⟨1, funext fun i => by simp [cut]⟩⟩

theorem tri_inv (fin : B.V.Finite) {b : GA K n} {g : GA K M} {t : Fin n → (Af K)ˣ} (h : B.IsTri X b g t) : B.IsTri X b⁻¹ g⁻¹ t⁻¹ := by
  obtain ⟨π, τ, -, -, k⟩ := Par.exists_proj X fin
  have m := Par.tri_mem h
  obtain ⟨e1, e2⟩ := Par.tri_unique (k ⟨b, m⟩) h
  have := k (⟨b, m⟩⁻¹)
  rw [map_inv, map_inv, e1, e2] at this
  exact this

theorem pi_congr {w : GA K n → Rˣ} (hw : ∀ z, B.IsTri X (part S z) 1 1 → w z = 1) (fin : B.V.Finite) (le : S ⊆ T) {g : GA K n → F}
    (hg : g ∈ coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w))) {y₁ y₂ : GA K n} {h : GA K M} {t : Fin n → (Af K)ˣ}
    (h₁ : B.IsTri X (part S y₁) h t) (h₂ : B.IsTri X (part S y₂) h t) (x : GA K n) : g (x * part S y₁) = g (x * part S y₂) := by
  have hz : B.IsTri X (part S (y₁⁻¹ * y₂)) 1 1 := by
    have := Par.tri_mul (tri_inv X fin h₁) h₂
    simpa only [map_mul, map_inv, inv_mul_cancel] using this
  have := pi_fine X 𝔫 le hg ⟨1, one_mem_set 𝔫, hz⟩ (x * part S y₁)
  rw [hw _ hz, Units.val_one, one_smul, mul_assoc, ← map_mul, mul_inv_cancel_left] at this
  exact this.symm

theorem weight_scalar_eq_wt_inv_mul_nu (δ : Fin n → (Af K)ˣ →* Rˣ) (fin : B.V.Finite) {x : GA K n} {g : GA K M} {t : Fin n → (Af K)ˣ} (h : B.IsTri X (part S x) g t) (m : (g, t) ∈ 𝔫.set S) :
    (if h : ∃ a ∈ 𝔫.set S, B.IsTri X (part S x) a.1 a.2 then
      ((X.wt S δ) h.choose.2)⁻¹ * ∏ᶠ (v : Pl K) (_ : v ∈ B.V), eps p {v} R (X.cls h.choose.1) ^ (if v ∈ X.P then B.o v else n - M - B.o v)
      else 1) = (X.wt S δ t)⁻¹ * Par.nu R X B g := by
  have ex : ∃ a ∈ 𝔫.set S, B.IsTri X (part S x) a.1 a.2 := ⟨(g, t), m, h⟩
  rw [dif_pos ex]
  obtain ⟨e1, e2⟩ := Par.tri_unique ex.choose_spec.2 h
  rw [e1, e2, Par.nu_eq X fin, finprod_mem_eq_finite_toFinset_prod _ fin]

theorem fin_V {B' : Blk n M K} (𝔫' : NeatLevel p B') : B'.V.Finite := (Lc.finite_wild p K).subset 𝔫'.wild

theorem torRel_iff (δ : Fin n → (Af K)ˣ →* Rˣ) (fin : B.V.Finite) {y : GA K n} {c : GroupTimesTorus n M K} {r : R} :
    (y, c, r) ∈ torRel X S δ B id ↔ B.IsTri X (part S y) c.1 c.2 ∧ r = ((X.wt S δ c.2)⁻¹ * Par.nu R X B c.1).val := by
  constructor
  · rintro ⟨m, t, k, e⟩
    obtain ⟨t', k', hr⟩ := (Par.mem_rel fin).1 m
    obtain ⟨-, ht⟩ := Par.tri_unique k k'
    have e' : c.2 = t' := (e.trans rfl).trans ht
    simp only at k k' hr
    rw [e']
    exact ⟨k', hr⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(Par.mem_rel fin).2 ⟨_, k, rfl⟩, c.2, k, rfl⟩

end ArtinAllFieldsProofs.StepFrameModP

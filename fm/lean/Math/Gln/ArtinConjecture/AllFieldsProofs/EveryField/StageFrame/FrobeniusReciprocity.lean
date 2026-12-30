import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocitySupport
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocitySurjective
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K)) (δ : Fin n → (Af K)ˣ →* Rˣ)

variable {S} {T : Set (Pl K)} {F : Type} [AddCommGroup F] [Module R F] {V : Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S F)

include e in
theorem same_sub (hδ : IsChar p S δ) (lev : IsLev p T) (le : S ⊆ T) (pos : n ≠ 0) :
    ∀ f ∈ coef S (cong p K n) (indSub (torRel X S δ B id) V), evalOneCompIso 𝔫 e ∘ f ∈ coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F (blockDiagonalScalar X 𝔫 S δ))) := by
  intro f hf
  rw [coef_pi le]
  obtain ⟨h1, h2, h3, C, hC, h4⟩ := hf
  refine ⟨fun x => ⟨sub_rel X 𝔫 δ e (h1 x), (h1 x).2.1.mono fun z hz g => by simp only [Function.comp_apply]; exact congrArg (evalOneCompIso 𝔫 e) (hz g), sub_supp X 𝔫 δ e hδ (h1 x)⟩,
    fun u hu a => congrArg (evalOneCompIso 𝔫 e) (h2 u hu a), h3.mono fun z hz a => congrArg (evalOneCompIso 𝔫 e) (hz a), C, hC, fun a ha => ?_⟩
  simp [h4 a ha]


include e in
theorem same_inj (hδ : IsChar p S δ) (lev : IsLev p T) (le : S ⊆ T) (pos : n ≠ 0) :
    ∀ s, ∀ f ∈ coef S (cong p K n) (indSub (torRel X S δ B id) V), (∀ a ∈ X.alive ∅ s, evalOneCompIso 𝔫 e (f a) = 0) → ∀ a ∈ X.alive ∅ s, f a = 0 := by
  intro s f hf hz a ha
  have hz' : ∀ a', evalOneCompIso 𝔫 e (f a') = 0 := fun a' => hz a' (ExactFreeChains.mem_alive_of_mem_alive X (.inl rfl) ha a')
  have hBS : B.V ⊆ S := 𝔫.wild.trans hδ.lev.wild
  have fin : B.V.Finite := hδ.lev.finite.subset hBS
  suffices h : e.hom.hom (f a) = 0 by
    have := congrArg e.inv.hom h
    simpa using this
  apply Subtype.ext; funext y
  rw [basic_cut 𝔫 (e.hom.hom (f a)) y]
  obtain ⟨x, hx⟩ := exists_tri_cut X fin hBS y
  have hb : (x, cut S B y, (((X.wt S δ (cut S B y).2)⁻¹ * ∏ᶠ (v : Pl K) (_ : v ∈ B.V),
      eps p {v} R (X.cls (cut S B y).1) ^ (if v ∈ X.P then B.o v else n - M - B.o v) : Rˣ) : R)) ∈ torRel X S δ B id :=
    ⟨⟨(cut S B y).2, hx, rfl⟩, (cut S B y).2, hx, rfl⟩
  have hrel := (hf.1 (a * (part S a)⁻¹)).1 _ hb a
  simp only [map_mul, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at hrel
  have hρ : ∀ (g z : GroupTimesTorus n M K) (ψ : 𝔫.basic R S F), ((𝔫.basic R S F).ρ g ψ).1 z = ψ.1 (g⁻¹ * z) := fun _ _ _ => rfl
  have h0 := hz' (a * part S x)
  simp only [evalOneCompIso, ev, LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, Submodule.coe_subtype] at h0
  rw [← hrel, map_smul, Rep.hom_comm_apply, Submodule.coe_smul, Pi.smul_apply, hρ, inv_mul_cancel]
  have h0' : ((e.hom.hom (f (a * part S x))).1 1 : F) = 0 := h0
  rw [h0', smul_zero]; rfl


include e in
theorem same_surj (hδ : IsChar p S δ) (lev : IsLev p T) (le : S ⊆ T) (pos : n ≠ 0) :
    ∀ g ∈ coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F (blockDiagonalScalar X 𝔫 S δ))), ∃ f ∈ coef S (cong p K n) (indSub (torRel X S δ B id) V), evalOneCompIso 𝔫 e ∘ f = g := by
  intro g hg
  have fin : B.V.Finite := fin_V 𝔫
  have hVS : B.V ⊆ S := 𝔫.wild.trans hδ.lev.wild
  have hw : ∀ y (a : GroupTimesTorus n M K), a ∈ 𝔫.set S → B.IsTri X (part S y) a.1 a.2 →
      blockDiagonalScalar X 𝔫 S δ y = (X.wt S δ a.2)⁻¹ * Par.nu R X B a.1 := fun y a m h => weight_scalar_eq_wt_inv_mul_nu X 𝔫 δ fin h m
  obtain ⟨f, hf, ef⟩ := surj_of (fin := fin) hw le hVS hg e hδ (phi_supp_off (fin := fin) le hg)
  exact ⟨f, hf, funext fun a => ef a⟩



theorem same (hδ : IsChar p S δ) (lev : IsLev p T) (le : S ⊆ T) (pos : n ≠ 0) :
    ExactFreeChains.Same X S T ∅ (indSub (torRel X S δ B id) V) (pi p S T (piZero X 𝔫 S R F (blockDiagonalScalar X 𝔫 S δ))) (evalOneCompIso 𝔫 e) :=
  ⟨same_sub X 𝔫 δ e hδ lev le pos, same_inj X 𝔫 δ e hδ lev le pos, same_surj X 𝔫 δ e hδ lev le pos⟩

end ArtinAllFieldsProofs.StepFrameModP

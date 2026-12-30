import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.SemidefiniteBoxes
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanCone
open ArtinGalois.Z ArtinGalois.LoewnerFineOrderedFan ArtinGalois.OpenConeFanExistence

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem box_open (δ : ℝ) (x : X.H) : IsOpen (box X δ x) := by
  have : box X δ x = ⋃ s ∈ Set.Ioi (0 : ℝ), ((fun y => y - ((1 - δ) * s) • x) ⁻¹' X.cone ∩
      (fun y => ((1 + δ) * s) • x - y) ⁻¹' X.cone) := by
    ext y; simp only [box, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
  rw [this]
  exact isOpen_biUnion fun s _ => ((cone_open X).preimage (continuous_id.sub continuous_const)).inter
    ((cone_open X).preimage (continuous_const.sub continuous_id))

theorem box_sub {δ : ℝ} (hδ : δ < 1) (x : X.H) (hx : x ∈ X.cone) : box X δ x ⊆ X.cone := by
  rintro y ⟨s, hs, h1, _⟩
  have e : y = (y - ((1 - δ) * s) • x) + ((1 - δ) * s) • x := by module
  rw [e]
  exact cone_add X h1 (cone_smul X x hx _ (mul_pos (by linarith) hs))

theorem box_smul (δ : ℝ) (x y : X.H) (hy : y ∈ box X δ x) (t : ℝ) (ht : 0 < t) : t • y ∈ box X δ x := by
  obtain ⟨s, hs, h1, h2⟩ := hy
  refine ⟨t * s, mul_pos ht hs, ?_, ?_⟩
  · have e : t • y - ((1 - δ) * (t * s)) • x = t • (y - ((1 - δ) * s) • x) := by module
    rw [e]; exact cone_smul X _ h1 t ht
  · have e : ((1 + δ) * (t * s)) • x - t • y = t • (((1 + δ) * s) • x - y) := by module
    rw [e]; exact cone_smul X _ h2 t ht

theorem self_box {δ : ℝ} (hδ : 0 < δ) (x : X.H) (hx : x ∈ X.cone) : x ∈ box X δ x := by
  refine ⟨1, one_pos, ?_, ?_⟩
  · have e : x - ((1 - δ) * 1) • x = δ • x := by module
    rw [e]; exact cone_smul X x hx δ hδ
  · have e : ((1 + δ) * 1) • x - x = δ • x := by module
    rw [e]; exact cone_smul X x hx δ hδ

theorem stabilizerActionHom_inv_apply_apply (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (γ : stab X q) (x : X.H) : stabilizerActionHom X q γ⁻¹ (stabilizerActionHom X q γ x) = x := by
  rw [stabilizerActionHom_apply, stabilizerActionHom_apply, ← act_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, act_one]

theorem stabilizerActionHom_apply_inv_apply (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (γ : stab X q) (x : X.H) : stabilizerActionHom X q γ (stabilizerActionHom X q γ⁻¹ x) = x := by
  rw [stabilizerActionHom_apply, stabilizerActionHom_apply, ← act_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, act_one]

theorem box_image (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (δ : ℝ) (x : X.H) (γ : stab X q) :
    (stabilizerActionHom X q γ) '' box X δ x = box X δ (stabilizerActionHom X q γ x) := by
  ext y
  constructor
  · rintro ⟨z, ⟨s, hs, h1, h2⟩, rfl⟩
    refine ⟨s, hs, ?_, ?_⟩
    · rw [← map_smul, ← map_sub, stabilizerActionHom_apply]; exact act_cone X _ _ h1
    · rw [← map_smul, ← map_sub, stabilizerActionHom_apply]; exact act_cone X _ _ h2
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨stabilizerActionHom X q γ⁻¹ y, ⟨s, hs, ?_, ?_⟩, stabilizerActionHom_apply_inv_apply X q γ y⟩
    · have e : stabilizerActionHom X q γ⁻¹ y - ((1 - δ) * s) • x =
          stabilizerActionHom X q γ⁻¹ (y - ((1 - δ) * s) • stabilizerActionHom X q γ x) := by
        rw [map_sub, map_smul, stabilizerActionHom_inv_apply_apply]
      rw [e, stabilizerActionHom_apply]; exact act_cone X _ _ h1
    · have e : ((1 + δ) * s) • x - stabilizerActionHom X q γ⁻¹ y =
          stabilizerActionHom X q γ⁻¹ (((1 + δ) * s) • stabilizerActionHom X q γ x - y) := by
        rw [map_sub, map_smul, stabilizerActionHom_inv_apply_apply]
      rw [e, stabilizerActionHom_apply]; exact act_cone X _ _ h2

theorem cov_adm (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : Adm (stabilizerActionHom X q) X.cone (cov X δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro V ⟨x, hx, rfl⟩
    exact ⟨box_open X δ x, box_sub X hδ1 x hx, box_smul X δ x⟩
  · rintro γ V ⟨x, hx, rfl⟩
    exact ⟨stabilizerActionHom X q γ x, act_cone X _ _ hx, box_image X q δ x γ⟩
  · intro x hx
    exact Set.mem_sUnion.mpr ⟨box X δ x, ⟨x, hx, rfl⟩, self_box X hδ x hx⟩

end ArtinGaloisProofs.OrderedFanCone

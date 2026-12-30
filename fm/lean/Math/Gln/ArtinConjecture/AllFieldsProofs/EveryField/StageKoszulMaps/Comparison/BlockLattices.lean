import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.FineSet
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {B : Blk n M K}

theorem cut_mul (x y : GroupTimesTorus n M K) : cut S B (x * y) = cut S B x * cut S B y := by
  ext <;> simp [cut, map_mul]

theorem cut_inv (x : GroupTimesTorus n M K) : cut S B x⁻¹ = (cut S B x)⁻¹ := by
  ext <;> simp [cut, map_inv]

theorem cut_cut (x : GroupTimesTorus n M K) : cut S B (cut S B x) = cut S B x := by
  ext <;> simp [cut, part_part]

theorem cut_one : cut S B (1 : GroupTimesTorus n M K) = 1 := by
  ext <;> simp [cut]

variable (𝔫 : NeatLevel p B)

omit [Fact p.Prime] in
theorem mem_set_of_cut {x : GroupTimesTorus n M K} (h : cut S B x = 1) : x ∈ 𝔫.set S :=
  ⟨by rw [h]; exact 𝔫.𝕂.one_mem, 1, by rw [h, one_pow]; rfl⟩

variable [Algebra ℤ_[p] R]

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem hasBlockLattices_basic (F : Type) [AddCommGroup F] [Module R F] : IsSmoothOfLevel S B (𝔫.basic R S F) where
  smooth f := ((continuous_inv.tendsto' 1 1 inv_one).eventually f.2.2.1).mono fun _ h => Subtype.ext (funext h)
  at_ a := by
    have key (d g : GroupTimesTorus n M K) (f : indSub {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1} (.trivial R Unit F))
        (hd : cut S B d = 1) : f.1 (d * g) = f.1 g := by
      have hb : (g⁻¹ * d * g, (), (1 : R)) ∈ {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1} :=
        ⟨mem_set_of_cut 𝔫 (by rw [cut_mul, cut_mul, hd, mul_one, cut_inv, inv_mul_cancel]), rfl⟩
      have := f.2.1 _ hb g
      simpa [mul_assoc] using this
    refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
    show f.1 ((cut S B a)⁻¹ * g) = f.1 (a⁻¹ * g)
    have hd : cut S B (a⁻¹ * cut S B a) = 1 := by rw [cut_mul, cut_cut, cut_inv, inv_mul_cancel]
    rw [show a⁻¹ * g = (a⁻¹ * cut S B a) * ((cut S B a)⁻¹ * g) by group, key _ _ f hd]

theorem hasBlockLattices_of_iso {V V' : Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ V') (h : IsSmoothOfLevel S B V') : IsSmoothOfLevel S B V := by
  have hi (v : V) : e.inv.hom (e.hom.hom v) = v := by
    simp
  have rep (x : GroupTimesTorus n M K) (v : V) : V.ρ x v = e.inv.hom (V'.ρ x (e.hom.hom v)) := by
    rw [← Rep.hom_comm_apply, hi]
  refine ⟨fun v => (h.smooth (e.hom.hom v)).mono fun x hx => ?_, fun a => LinearMap.ext fun v => ?_⟩
  · rw [rep, hx, hi]
  · rw [rep, rep, h.at_]

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem IsBasic.hasBlockLattices_of_isBasic {V : Rep.{0} R (GroupTimesTorus n M K)} (h : 𝔫.IsBasic S V) : IsSmoothOfLevel S B V :=
  let ⟨_, ⟨e⟩⟩ := h
  hasBlockLattices_of_iso e (hasBlockLattices_basic 𝔫 _)

end ArtinAllFieldsProofs.StageKoszulMapReduction

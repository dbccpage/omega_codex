import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.MonomialPermutations
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
noncomputable section

section
variable {F D : Type} [Group F] [Group D] (i : F →* D) (W : Subgroup D)

def imageCosets : Set (D ⧸ W) := Set.range (fun f : F => ((i f : D) : D ⧸ W))

theorem smul_mem_imageCosets_iff (f : F) (q : D ⧸ W) : (i f) • q ∈ imageCosets i W ↔ q ∈ imageCosets i W := by
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨f⁻¹ * f', ?_⟩
    have : q = (i f)⁻¹ • ((i f) • q) := by rw [inv_smul_smul]
    rw [this, ← hf', MulAction.Quotient.smul_mk, smul_eq_mul]
    show ((i (f⁻¹ * f') : D) : D ⧸ W) = _
    rw [map_mul, map_inv]
  · rintro ⟨f', rfl⟩
    refine ⟨f * f', ?_⟩
    show ((i (f * f') : D) : D ⧸ W) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, map_mul]

theorem cuspidalDouble_O_one : ((1 : D) : D ⧸ W) ∈ imageCosets i W := ⟨1, by
  show ((i 1 : D) : D ⧸ W) = _
  rw [map_one]⟩

open Classical in
def imageCosetSection (q : D ⧸ W) : D :=
  if q = ((1 : D) : D ⧸ W) then 1 else if h : q ∈ imageCosets i W then i (Classical.choose h) else q.out

theorem imageCosetSection_coe (q : D ⧸ W) : ((imageCosetSection i W q : D) : D ⧸ W) = q := by
  classical
  unfold imageCosetSection
  by_cases h1 : q = ((1 : D) : D ⧸ W)
  · rw [if_pos h1, h1]
  · rw [if_neg h1]
    by_cases h2 : q ∈ imageCosets i W
    · rw [dif_pos h2]; exact Classical.choose_spec h2
    · rw [dif_neg h2]; exact QuotientGroup.out_eq' q

theorem imageCosetSection_one : imageCosetSection i W ((1 : D) : D ⧸ W) = 1 := by
  classical
  unfold imageCosetSection; rw [if_pos rfl]

theorem sig_O {q : D ⧸ W} (h : q ∈ imageCosets i W) : ∃ f, imageCosetSection i W q = i f := by
  classical
  unfold imageCosetSection
  by_cases h1 : q = ((1 : D) : D ⧸ W)
  · exact ⟨1, by rw [if_pos h1, map_one]⟩
  · exact ⟨Classical.choose h, by rw [if_neg h1, dif_pos h]⟩

theorem exists_adapted_cosetSection (z : D) : ∃ g : D ⧸ W → D, (∀ q, g q ∈ W) ∧ ∀ q, ∃ (q0 : D ⧸ W) (n j : ℤ),
    z ^ j • q0 = q ∧ (imageCosetSection i W (z • q) * g (z • q))⁻¹ * z * (imageCosetSection i W q * g q) =
      (imageCosetSection i W q0)⁻¹ * z ^ n * imageCosetSection i W q0 ∧ g q = (imageCosetSection i W q)⁻¹ * (z ^ j * imageCosetSection i W q0) := by
  classical
  let H := Subgroup.zpowers z
  let ρ : D ⧸ W → D ⧸ W := fun q => (Quotient.mk (MulAction.orbitRel H (D ⧸ W)) q).out
  have hρz : ∀ q, ρ (z • q) = ρ q := fun q => by
    show (Quotient.mk _ (z • q)).out = (Quotient.mk _ q).out
    congr 1
    apply Quotient.sound
    exact ⟨⟨z, Subgroup.mem_zpowers z⟩, rfl⟩
  have hρ : ∀ q, ∃ j : ℤ, z ^ j • ρ q = q := fun q => by
    obtain ⟨⟨h, hh⟩, he⟩ := Quotient.mk_out (s := MulAction.orbitRel H (D ⧸ W)) q
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have he' : z ^ j • q = ρ q := he
    refine ⟨-j, ?_⟩
    rw [← he', ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  choose jj hjj using hρ
  let σ := imageCosetSection i W
  refine ⟨fun q => (σ q)⁻¹ * (z ^ jj q * σ (ρ q)), fun q => ?_, fun q => ?_⟩
  · apply QuotientGroup.eq.mp
    rw [imageCosetSection_coe, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, imageCosetSection_coe, hjj]
  · refine ⟨ρ q, -jj (z • q) + 1 + jj q, jj q, hjj q, ?_, rfl⟩
    have e1 : ∀ q, σ q * ((σ q)⁻¹ * (z ^ jj q * σ (ρ q))) = z ^ jj q * σ (ρ q) :=
      fun q => mul_inv_cancel_left _ _
    show (σ (z • q) * ((σ (z • q))⁻¹ * (z ^ jj (z • q) * σ (ρ (z • q)))))⁻¹ * z *
      (σ q * ((σ q)⁻¹ * (z ^ jj q * σ (ρ q)))) = (σ (ρ q))⁻¹ * z ^ (-jj (z • q) + 1 + jj q) * σ (ρ q)
    rw [e1, e1, hρz]
    simp only [zpow_add, zpow_neg, zpow_one]
    group
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble

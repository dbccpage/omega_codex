import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.DistinctConjugateCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise Matrix
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff val_indRep val_indRep_diag isRep_indRep mat)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

namespace InductionData
variable (S : InductionData p d2) {H : Subgroup AbsGaloisRat} (hHk : ∀ g ∈ H, g ∈ Gal d2.k)
  (hHl : ∀ g ∈ H, g ∈ Gal (sqrtF (d2.l1 : ℚ)))
include hHk hHl

theorem irr {ψ : Rep p 1} (hψ : IsRep S.InducingField ψ)
    (tr : ∀ a b, ∃ h ∈ H, (S.s a)⁻¹ * h * S.s b ∈ Gal S.InducingField)
    (ds : ∀ a b, a ≠ b → ∃ h ∈ H, S.c h = 0 ∧ ψ ((S.s a)⁻¹ * h * S.s a) ≠ ψ ((S.s b)⁻¹ * h * S.s b)) :
    AutomorphyLiftingStatement.Irr H (IndRep S.s S.InducingField ψ) := by
  intro V hV
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have proj : ∀ T : Finset (Fin p), a ∉ T → ∃ w ∈ V, w a = v a ∧ ∀ b ∈ T, w b = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨v, hvV, rfl, by simp⟩
    | insert b T hbT ih =>
      intro haT
      have hab : a ≠ b := fun e => haT (e ▸ Finset.mem_insert_self _ _)
      obtain ⟨w, hw, hwa, hwT⟩ := ih (fun h => haT (Finset.mem_insert_of_mem h))
      obtain ⟨h, hH, h0, hne⟩ := ds a b hab
      have hD : (IndRep S.s S.InducingField ψ h).val = Matrix.diagonal fun c => (ψ ((S.s c)⁻¹ * h * S.s c)).val 0 0 :=
        val_indRep_diag hψ S.cos' (hHk h hH) (fun c => (S.conj_zero (hHk h hH) (hHl h hH) h0 c c).2 rfl)
      have hαβ : (ψ ((S.s a)⁻¹ * h * S.s a)).val 0 0 - (ψ ((S.s b)⁻¹ * h * S.s b)).val 0 0 ≠ 0 :=
        sub_ne_zero.2 (fun e => hne (gl_one_ext₃ e))
      refine ⟨((ψ ((S.s a)⁻¹ * h * S.s a)).val 0 0 - (ψ ((S.s b)⁻¹ * h * S.s b)).val 0 0)⁻¹ •
        ((IndRep S.s S.InducingField ψ h).val *ᵥ w - (ψ ((S.s b)⁻¹ * h * S.s b)).val 0 0 • w),
        V.smul_mem _ (V.sub_mem (hV h hH w hw) (V.smul_mem _ hw)), ?_, ?_⟩
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hD, Matrix.mulVec_diagonal]
        rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ hαβ, one_mul, hwa]
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hD, Matrix.mulVec_diagonal]
          rw [sub_self, mul_zero]
        · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hD, Matrix.mulVec_diagonal, hwT c hc]
          simp
  have ea : Pi.single a (1 : Ql p) ∈ V := by
    obtain ⟨w, hw, hwa, hwT⟩ := proj (Finset.univ.erase a) (by simp)
    have e : Pi.single a (1 : Ql p) = (v a)⁻¹ • w := by
      ext c
      by_cases hc : c = a
      · subst hc; simp [hwa, ha]
      · simp [Pi.single_apply, hc, hwT c (by simp [hc])]
    rw [e]; exact V.smul_mem _ hw
  have eb : ∀ b, Pi.single b (1 : Ql p) ∈ V := by
    intro b
    obtain ⟨h, hH, hm⟩ := tr b a
    have hM := val_indRep hψ S.cos' (hHk h hH)
    have hu : (ψ ((S.s b)⁻¹ * h * S.s a)).val 0 0 ≠ 0 := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 (ψ ((S.s b)⁻¹ * h * S.s a)).isUnit
      rw [Matrix.det_fin_one] at this
      exact this.ne_zero
    have hcol : (IndRep S.s S.InducingField ψ h).val *ᵥ Pi.single a (1 : Ql p) =
        (ψ ((S.s b)⁻¹ * h * S.s a)).val 0 0 • Pi.single b (1 : Ql p) := by
      ext c
      rw [hM]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      unfold mat
      by_cases hc : c = b
      · subst hc; simp [hm]
      · have : (S.s c)⁻¹ * h * S.s a ∉ Gal S.InducingField := fun h' => hc (S.cos'.2.1 c b (by
          have := (Gal S.InducingField).mul_mem h' ((Gal S.InducingField).inv_mem hm)
          rwa [show (S.s c)⁻¹ * h * S.s a * ((S.s b)⁻¹ * h * S.s a)⁻¹ = (S.s c)⁻¹ * S.s b by group] at this))
        simp [this, hc]
    have h1 := hV h hH _ ea
    rw [hcol] at h1
    have h2 := V.smul_mem ((ψ ((S.s b)⁻¹ * h * S.s a)).val 0 0)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at h2
  rw [eq_top_iff]
  intro x _
  have : x = ∑ b, x b • Pi.single b (1 : Ql p) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact V.sum_mem fun b _ => V.smul_mem _ (eb b)

theorem finite_image_indRep {ψ : Rep p 1} (hψ : IsRep S.InducingField ψ) (Z : Set (GL (Fin 1) (Ql p))) (hZ : Z.Finite)
    (hz : ∀ h ∈ H, S.c h = 0 → ∀ a, ψ ((S.s a)⁻¹ * h * S.s a) ∈ Z) :
    ((IndRep S.s S.InducingField ψ) '' (H : Set AbsGaloisRat)).Finite := by
  have hr := isRep_indRep S.finiteDimensional_inducingField hψ S.cos'
  obtain ⟨t, ht, hdec⟩ : ∃ t ∈ H, ∀ g ∈ H, ∃ n : Fin p, ∃ g' ∈ H, S.c g' = 0 ∧ g = t ^ (n : ℕ) * g' := by
    by_cases hc : ∃ t ∈ H, S.c t ≠ 0
    · obtain ⟨t, ht, hct⟩ := hc
      refine ⟨t, ht, fun g hg => ⟨ι (S.c g / S.c t), (t ^ ((ι (S.c g / S.c t) : Fin p) : ℕ))⁻¹ * g,
        H.mul_mem (H.inv_mem (H.pow_mem ht _)) hg, ?_, by group⟩⟩
      rw [S.c_mul hHk hHl (H.inv_mem (H.pow_mem ht _)) hg, S.c_inv' hHk hHl (H.pow_mem ht _),
        S.c_pow' hHk hHl ht, ι_cast, div_mul_cancel₀ _ hct]; ring
    · push Not at hc
      exact ⟨1, H.one_mem, fun g hg => ⟨⟨0, (Fact.out : p.Prime).pos⟩, g, hg, hc g hg, by simp⟩⟩
  let Z' := (fun z : GL (Fin 1) (Ql p) => z.val 0 0) '' Z
  let D : Set (GL (Fin p) (Ql p)) := Units.val ⁻¹' (Matrix.diagonal '' Set.univ.pi fun _ => Z')
  have hD : D.Finite := ((Set.Finite.pi fun _ => hZ.image _).image _).preimage Units.val_injective.injOn
  refine (Set.Finite.image2 (· * ·) (Set.finite_range fun n : Fin p => IndRep S.s S.InducingField ψ (t ^ (n : ℕ))) hD).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨n, g', hg', h0, rfl⟩ := hdec g hg
  refine ⟨_, ⟨n, rfl⟩, IndRep S.s S.InducingField ψ g', ?_, (hr.1 _ (hHk _ (H.pow_mem ht _)) _ (hHk _ hg')).symm⟩
  show (IndRep S.s S.InducingField ψ g').val ∈ Matrix.diagonal '' Set.univ.pi fun _ => Z'
  rw [val_indRep_diag hψ S.cos' (hHk _ hg') (fun c => (S.conj_zero (hHk _ hg') (hHl _ hg') h0 c c).2 rfl)]
  exact ⟨_, fun c _ => ⟨_, hz g' hg' h0 c, rfl⟩, rfl⟩

end InductionData
end ArtinGaloisProofs.B3tau

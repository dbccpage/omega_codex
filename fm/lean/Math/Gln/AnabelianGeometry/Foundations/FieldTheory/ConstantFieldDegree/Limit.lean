import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Arithmetic
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupStatement

noncomputable section

namespace PadicSections
namespace G

theorem isClosed_setOf_apply_eq (E : Type) [Field E] (c c' : HE.Cl E) :
    IsClosed {g : HE.GK E | g c = c'} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (MulAction.stabilizer (HE.GK E) c : Set (HE.GK E)), ?_,
    (stabilizer_isOpen_of_isIntegral c).preimage (continuous_const_mul _), ?_⟩
  · intro h hh
    simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hh
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hg ⊢
    intro hc
    apply hg
    have h2 : (g⁻¹ * h) c = c := hh
    rw [AlgEquiv.mul_apply, hc] at h2
    rw [← h2]
    simp
  · simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact Subgroup.one_mem _

theorem profiniteDegreeOfLevels_holds : ProfiniteDegreeOfLevels := by
  intro hK p _ E _ M b hb
  haveI hKE := hK E
  let S : ℕ+ → Set (HE.GK E) := fun n =>
    {g | g ∈ M.fixingSubgroup} ∩ {g | ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c →
      g c = c ^ (p ^ (b.1 n).val)}
  have hcl : ∀ n, IsClosed (S n) := by
    intro n
    apply IsClosed.inter
    · have hfx : {g : HE.GK E | g ∈ M.fixingSubgroup} = ⋂ x : M, {g : HE.GK E | g (x : HE.Cl E) = x} := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h x => h x, fun h x => h x⟩
      rw [hfx]
      exact isClosed_iInter fun x => isClosed_setOf_apply_eq E _ _
    · have : {g : HE.GK E | ∀ c : HE.Cl E, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ (b.1 n).val)} =
          ⋂ c : {c : HE.Cl E // c ^ (p ^ (n : ℕ)) = c}, {g | g c.1 = c.1 ^ (p ^ (b.1 n).val)} := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
      rw [this]
      exact isClosed_iInter fun c => isClosed_setOf_apply_eq E _ _
  have hdir : Directed (· ⊇ ·) S := by
    intro n n'
    refine ⟨n * n', ?_, ?_⟩ <;> rintro g ⟨hgM, hg⟩ <;> refine ⟨hgM, fun c hc => ?_⟩
    · have hN : c ^ (p ^ ((n * n' : ℕ+) : ℕ)) = c := by
        rw [PNat.mul_coe]; exact pow_pow_mul_eq_self₃ hc _
      rw [hg c hN, pow_pow_eq_pow_pow_mod₃ hc]
      congr 2
      have h := b.2 n (n * n') (by rw [PNat.mul_coe]; exact Dvd.intro _ rfl)
      rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
      rw [← h, ZMod.val_natCast]
    · have hN : c ^ (p ^ ((n * n' : ℕ+) : ℕ)) = c := by
        rw [PNat.mul_coe, mul_comm]; exact pow_pow_mul_eq_self₃ hc _
      rw [hg c hN, pow_pow_eq_pow_pow_mod₃ hc]
      congr 2
      have h := b.2 n' (n * n') (by rw [PNat.mul_coe]; exact Dvd.intro_left _ rfl)
      rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
      rw [← h, ZMod.val_natCast]
  have hne : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨g, hg, hg'⟩ := hb n
    exact ⟨g, hg, hg'⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hne
    (fun n => (hcl n).isCompact) hcl
  simp only [Set.mem_iInter] at hg
  exact ⟨g, (hg 1).1, fun n c _ hc => (hg n).2 c hc⟩

end G
end PadicSections

end

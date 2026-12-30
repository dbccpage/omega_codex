import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.RationalGenusZero
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusZeroPicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.AutomorphismsPreserveSubfield
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.KummerPrimaryComponent

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace InvolutionNegatesClasses

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_push_one : HPlace.push (kaA (1 : F ≃ₐ[k] F)) = id := by
  funext V
  apply Subtype.ext
  ext a
  show (kaA (1 : F ≃ₐ[k] F)).σ.symm a ∈ V.1 ↔ a ∈ V.1
  rfl

theorem push_one (y : Pic k F) : Pic.push (kaA (1 : F ≃ₐ[k] F)) y = y := by
  induction y using QuotientAddGroup.induction_on with
  | H D =>
    change QuotientAddGroup.mk (HDiv.push (kaA (1 : F ≃ₐ[k] F)) D) = QuotientAddGroup.mk D
    congr 1
    simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, place_push_one, Finsupp.mapDomain_id]

theorem zpow_two_cases {G : Type} [Group G] (ω : G) (h : ω * ω = 1) (m : ℤ) :
    ω ^ m = 1 ∨ ω ^ m = ω := by
  have hi : ω⁻¹ = ω := inv_eq_of_mul_eq_one_right h
  induction m using Int.induction_on with
  | zero => left; simp
  | succ n ih =>
    rw [zpow_add_one]
    rcases ih with h1 | h1
    · right; rw [h1, one_mul]
    · left; rw [h1, h]
  | pred n ih =>
    rw [zpow_sub_one, hi]
    rcases ih with h1 | h1
    · right; rw [h1, one_mul]
    · left; rw [h1, h]

theorem neg (hP : PuP) (hM : MCa) [IsAlgClosed k] (hF : IsFunField k F) (l : ℕ) [Fact l.Prime]
    {φ : F} (hφ : Transcendental k φ) (ω : F ≃ₐ[k] F) (hω1 : ω ≠ 1) (hω2 : ω * ω = 1)
    (hfix : ∀ x : F, ω x = x ↔ x ∈ IntermediateField.adjoin k {φ}) (y : Pic k F)
    (hy : y ∈ AddCommGroup.primaryComponent (Pic k F) l) : Pic.push (kaA ω) y = -y := by
  set K := IntermediateField.adjoin k {φ}
  have hK := RationalGenusZero.rat_fun hF hφ
  obtain ⟨n, hn⟩ := GenusExistsTwo.genEx k K inferInstance hK
  have hn0 := RationalGenusZero.genus_zero hM hF hφ hn
  have hg0 : IsGenus k K 0 := by rw [← hn0]; exact hn
  let H := Subgroup.zpowers ω
  have hfin : IsOfFinOrder ω := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by rw [pow_two]; exact hω2⟩
  have : Fintype H := @Fintype.ofFinite _ hfin.finite_zpowers
  have hcases : ∀ h : H, (h : F ≃ₐ[k] F) = 1 ∨ (h : F ≃ₐ[k] F) = ω := by
    rintro ⟨h, m, rfl⟩
    exact zpow_two_cases ω hω2 m
  have hfixH : IntermediateField.fixedField H = K.val.fieldRange := by
    rw [IntermediateField.fieldRange_val]
    ext x
    rw [IntermediateField.mem_fixedField_iff, ← hfix]
    constructor
    · intro h; exact h ω (Subgroup.mem_zpowers ω)
    · intro h f hf
      rcases hcases ⟨f, hf⟩ with e | e
      · change f = 1 at e; rw [e]; rfl
      · change f = ω at e; rw [e, h]
  obtain ⟨-, -, -, -, -, hsum, -⟩ := hP k K F F inferInstance hK hF hF K.val (AlgHom.id k F)
  have hs := hsum H hfixH y
  have hph : ph K.val y = 0 := GenusZeroPrimaryTrivial.prim_zero l hK hg0 _ (PrimaryKummerClasses.prim_map l _ y hy)
  rw [hph, map_zero] at hs
  have hne : (1 : H) ≠ ⟨ω, Subgroup.mem_zpowers ω⟩ := by
    intro h
    apply hω1
    have := congrArg Subtype.val h
    exact this.symm
  rw [Finset.sum_eq_add (1 : H) ⟨ω, Subgroup.mem_zpowers ω⟩ hne] at hs
  · change 0 = Pic.push (kaA (1 : F ≃ₐ[k] F)) y + Pic.push (kaA ω) y at hs
    rw [push_one] at hs
    exact eq_neg_of_add_eq_zero_right hs.symm
  · intro c _ hc
    exfalso
    rcases hcases c with e | e
    · exact hc.1 (Subtype.ext e)
    · exact hc.2 (Subtype.ext e)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

end InvolutionNegatesClasses

end PadicSections.G.Mv

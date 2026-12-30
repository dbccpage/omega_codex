import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RankOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RankOneFunctional

open Filter Complex MeasureTheory Matrix
open scoped Topology ContDiff ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterRankOne
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.PeelingRankOne

variable {𝕜 : Type} [RCLike 𝕜]

theorem detUnit_mul_GL1 (g h : GL (Fin 1) 𝕜) : dt (g * h) = dt g * dt h := map_mul _ _ _

theorem det_unit_neg_one : dt (-1 : GL (Fin 1) 𝕜) = -1 := by
  apply Units.ext
  show ((-1 : GL (Fin 1) 𝕜).val).det = _
  simp [Matrix.det_neg]

theorem sign_character_neg_one : ch (1, 0) (-1 : 𝕜ˣ) = -1 := by
  simp [ch, cc]

theorem main : ArchimedeanModels.PartialDerivativeRulesOnGroup → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → St_c1 := by
  intro _ _ hch 𝕜 _ ξ x hmul h1 hA hB
  obtain ⟨a, b, ha, hb, l1, l2⟩ := lie_eigenvalues_rankOne hA hB
  have ha' : a = rA 𝕜 x := (Multiset.singleton_inj.1 ha).symm
  have hb' : b = rB 𝕜 x := (Multiset.singleton_inj.1 hb).symm
  have hrc := (GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.2.2
  have chm : ∀ (z : CharacterEntry) (t u : 𝕜ˣ), ch z (t * u) = ch z t * ch z u := fun z t u => (((hch 𝕜).2.2.2.1 z).2.2 t u).1
  have ch1 : ∀ z : CharacterEntry, ch z (1 : 𝕜ˣ) = 1 := fun z => ((hch 𝕜).2.2.2.1 z).2.1
  have cha : ∀ (z z' : CharacterEntry) (t : 𝕜ˣ), ch (z + z') t = ch z t * ch z' t := (hch 𝕜).2.2.2.2.1
  have hx : ∀ y : 𝕜, I * x.1 * (RCLike.im y : ℝ) + x.2 * dd 𝕜 * (RCLike.re y : ℝ) =
      ((dd 𝕜 : ℂ) * (a + b) / 2) * (RCLike.re y : ℝ) + (I * (dd 𝕜 : ℂ) * (a - b) / 2) * (RCLike.im y : ℝ) := by
    intro y
    rcases hrc with ⟨hd, him⟩ | ⟨hd, -⟩
    · rw [him y, ha', hb']; simp only [rA, rB, hd]; push_cast; ring
    · rw [ha', hb']; simp only [rA, rB, hd]; push_cast; ring
  have K : ∀ g y, ξ (g * eY y) = ch x (dt (eY y)) * ξ g := apply_mul_eq_character_mul hA.2.1 _ _ l1 l2 x hx
  have K1 : ∀ y, ξ (eY y) = ch x (dt (eY y)) := fun y => by
    have := K 1 y; rwa [one_mul, h1, mul_one] at this
  rcases hrc with ⟨hd, him⟩ | ⟨hd, hbij⟩
  · have dec : ∀ t : GL (Fin 1) 𝕜, ∃ y, t = eY y ∨ t = -1 * eY y := fun t => by
      obtain ⟨y, hy | hy⟩ := surj1 him (dt t)
      · exact ⟨y, Or.inl (gl_one_ext_det (by rw [hy, dt_eY_eq_exp]))⟩
      · exact ⟨y, Or.inr (gl_one_ext_det (by rw [hy, detUnit_mul_GL1, det_unit_neg_one, Units.val_mul, dt_eY_eq_exp]; simp))⟩
    have s1 : ξ (-1) * ξ (-1) = 1 := by rw [← hmul]; simpa using h1
    have s2 : ch x (-1 : 𝕜ˣ) * ch x (-1 : 𝕜ˣ) = 1 := by rw [← chm]; simpa using ch1 x
    rcases mul_self_eq_mul_self_iff.1 (s1.trans s2.symm) with e | e
    · left; intro t
      obtain ⟨y, rfl | rfl⟩ := dec t
      · exact K1 y
      · rw [K, e, detUnit_mul_GL1, det_unit_neg_one, chm, mul_comm]
    · right; refine ⟨hd, fun t => ?_⟩
      have p1 : ∀ y : 𝕜, ch (1, 0) (dt (eY y)) = 1 := fun y => by
        rw [character_exp _ _ y (dt_eY_eq_exp y), him y]; simp
      obtain ⟨y, rfl | rfl⟩ := dec t
      · rw [cha, p1, mul_one]; exact K1 y
      · rw [K, e, detUnit_mul_GL1, det_unit_neg_one, cha, chm, chm, p1, sign_character_neg_one]; ring
  · left; intro t
    obtain ⟨y, hy⟩ := exists_eq_exp_of_bijective hbij (dt t)
    have : t = eY y := gl_one_ext_det (by rw [hy, dt_eY_eq_exp])
    rw [this]; exact K1 y

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterRankOne

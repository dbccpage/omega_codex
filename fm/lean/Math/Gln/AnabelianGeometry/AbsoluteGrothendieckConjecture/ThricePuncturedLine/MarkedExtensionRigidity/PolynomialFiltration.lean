import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.Filtration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.JointContinuity

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
open AbsoluteGrothendieck.GenusZeroProLGluing
variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

noncomputable def polyFiltrationGradedCoord (m : ℕ) (i : {f : F → ℤ_[l] // Pol l (m + 2) f} × F) (a : ScalarAutGroup l F) : ℤ_[l] :=
  i.1.1 (a.1.1 i.2) - i.1.1 i.2

theorem filtration_polyFiltrationGradedCoord (hsep : Sep_Cut l) {r : ℕ} {b : Fin r → F} (hF : Fre l b) :
    Filt l (wS l F) (polyFixingSubgroup l F) (fun m => {f : F → ℤ_[l] // Pol l (m + 2) f} × F) polyFiltrationGradedCoord := by
  refine ⟨?_, J_normal, ?_, fun m hm => ⟨?_, ?_, ?_⟩⟩
  ·
    ext a
    refine ⟨fun h => MonoidHom.mem_ker.2 (mem_polyFixingSubgroup.1 h).1, fun h => mem_polyFixingSubgroup.2 ⟨MonoidHom.mem_ker.1 h,
      fun f hf y => ?_⟩⟩
    have h1 : (a.1.2 : ℤ_[l]) = 1 := by
      have : a.1.2 = 1 := MonoidHom.mem_ker.1 h
      rw [this, Units.val_one]
    have := (scalarAut_continuous_and_scalar a).2 _ (isHom_sub_of_pol_two hf) y
    rw [h1, one_mul] at this
    exact sub_left_injective this
  ·
    intro a ha
    have hw : a.1.2 = 1 := (mem_polyFixingSubgroup.1 (ha 1 le_rfl)).1
    have hid : ∀ y : F, a.1.1 y = y := by
      intro y
      by_contra hne
      have hg : a.1.1 y * y⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h)
      obtain ⟨m, f, hf, hfg⟩ := hsep F r b hF _ hg
      have hf' : Pol l (m + 1 + 1) (fun z => f (z * y⁻¹)) :=
        polynomialFun_of_le (by omega) (pol_right_translate y⁻¹ hf)
      have := (mem_polyFixingSubgroup.1 (ha (m + 1) (by omega))).2 _ hf' y
      simp only [mul_inv_cancel] at this
      exact hfg this
    apply Subtype.ext
    apply Prod.ext
    · exact MulEquiv.ext hid
    · exact hw
  ·
    intro a
    refine ⟨fun h => ⟨mem_polyFixingSubgroup.2 ⟨(mem_polyFixingSubgroup.1 h).1, fun f hf y => (mem_polyFixingSubgroup.1 h).2 f (polynomialFun_succ_of hf) y⟩,
      fun i => sub_eq_zero.2 ((mem_polyFixingSubgroup.1 h).2 i.1.1 i.1.2 i.2)⟩, fun h => mem_polyFixingSubgroup.2
      ⟨(mem_polyFixingSubgroup.1 h.1).1, fun f hf y => sub_eq_zero.1 (h.2 ⟨⟨f, hf⟩, y⟩)⟩⟩
  ·
    intro i a ha a' ha'
    obtain ⟨⟨f, hf⟩, y⟩ := i
    have hψ : Pol l (m + 1) (fun y => f (a.1.1 y) - f y) :=
      polynomialFun_of_le (by omega) (hom_pol (isHom_sub_of_mem_polyFixingSubgroup ha hf))
    have := (mem_polyFixingSubgroup.1 ha').2 _ hψ y
    show f (a.1.1 (a'.1.1 y)) - f y = (f (a.1.1 y) - f y) + (f (a'.1.1 y) - f y)
    linear_combination this
  ·
    intro i β a ha
    obtain ⟨⟨f, hf⟩, y⟩ := i
    have hβ := scalarAut_continuous_and_scalar β
    have hg := pol_comp_sub_pow_smul β.1.1 hβ.1 _ hβ.2 hf
    have e1 := (mem_polyFixingSubgroup.1 ha).2 _ hg (β.1.1⁻¹ y)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulAut.apply_inv_self] at e1
    have e2 : f (a.1.1 (β.1.1⁻¹ y)) - f (β.1.1⁻¹ y) =
        ((β.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * (f (a.1.1 y) - f y) := (scalarAut_continuous_and_scalar β⁻¹).2 _ (isHom_sub_of_mem_polyFixingSubgroup ha hf) y
    have hu : (β.1.2 : ℤ_[l]) * ((β.1.2⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = 1 := Units.mul_inv _
    show f (β.1.1 (a.1.1 (β.1.1⁻¹ y))) - f y = (β.1.2 : ℤ_[l]) ^ m * (f (a.1.1 y) - f y)
    linear_combination e1 + (β.1.2 : ℤ_[l]) ^ (m + 1) * e2 +
      (β.1.2 : ℤ_[l]) ^ m * (f (a.1.1 y) - f y) * hu

theorem mem_filtration_two_of_normalised (hsep : Sep_Cut l) {b : Fin 2 → F} (hF : Fre l b) {lam : F → ℤ_[l]} (hl : IsHom l ⊤ lam)
    (hl0 : lam (b 0) = 1) (hl1 : lam (b 1) = 0) (q : ScalarAutGroup l F) (hq : wS l F q = 1) (h0 : q.1.1 (b 0) = b 0)
    {g : F} (hg : lam g = 0) (h1 : q.1.1 (b 1) = g * b 1 * g⁻¹) : q ∈ polyFixingSubgroup l F 2 := by
  have hJ := filtration_polyFiltrationGradedCoord hsep hF
  have k1 : ∀ a : ScalarAutGroup l F, wS l F a = 1 → a ∈ polyFixingSubgroup l F 1 := fun a ha => by rw [hJ.1]; exact ha
  refine mem_polyFixingSubgroup.2 ⟨hq, fun f hf y => ?_⟩
  let c : F → ScalarAutGroup l F := fun u => ⟨(MulAut.conj u, 1), (show Continuous fun y : F => u * y * u⁻¹ by fun_prop),
    fun lam' hl' y => by
      show lam' (u * y * u⁻¹) = _
      rw [isHom_top_map_conj hl', Units.val_one, one_mul]⟩
  have hc : IsHom l ⊤ fun u => f (u * b 1 * u⁻¹) - f (b 1) := by
    refine ⟨(((pol_succ_iff_rightDiff.1 hf).1.comp (by fun_prop)).sub continuous_const).continuousOn, fun u _ v _ => ?_⟩
    have h2 := (hJ.2.2.2 1 le_rfl).2.1 (⟨f, hf⟩, b 1) (c u) (k1 _ rfl) (c v) (k1 _ rfl)
    have e : u * v * b 1 * (u * v)⁻¹ = u * (v * b 1 * v⁻¹) * u⁻¹ := by group
    show f (u * v * b 1 * (u * v)⁻¹) - _ = _
    rw [e]; exact h2
  have hs : IsHom l ⊤ fun u => (f (b 0 * b 1 * (b 0)⁻¹) - f (b 1)) * lam u :=
    ⟨(continuous_const.mul (isHom_top_continuous hl)).continuousOn, fun u _ v _ => by simp only [isHom_top_map_mul hl]; ring⟩
  have h3 := congrFun (isHom_ext_basis hF hc hs fun i => by
    fin_cases i
    · simp [hl0]
    · simp [hl1]) g
  have hz : IsHom l ⊤ fun _ : F => (0 : ℤ_[l]) := ⟨continuousOn_const, fun _ _ _ _ => by simp⟩
  have h4 := congrFun (isHom_ext_basis hF (isHom_sub_of_mem_polyFixingSubgroup (k1 q hq) hf) hz fun i => by
    fin_cases i
    · show f (q.1.1 (b 0)) - f (b 0) = 0
      rw [h0, sub_self]
    · show f (q.1.1 (b 1)) - f (b 1) = 0
      rw [h1, h3, hg, mul_zero]) y
  exact sub_eq_zero.1 h4

end AbsoluteGrothendieck.ThricePuncturedLine

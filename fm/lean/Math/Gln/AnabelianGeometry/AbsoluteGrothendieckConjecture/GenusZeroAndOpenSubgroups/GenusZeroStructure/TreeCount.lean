import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.OrthogonalFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.FillingCusps

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def z0_Cuts : Prop :=
  NoncuspidalNotConjIntoMirror p ∧ MirrorSide p ∧ FlowsByCuspEdges p ∧ TreeCrossingHom p ∧ GenusZeroTreeStatement p ∧ G1Q_Cut p ∧ CuspFilling p

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem z0_cnt_one {χ : F → ZMod p} (hχ : χ ∈ locallyConstantHomsZMod p F) : χ 1 = 0 := by
  have := hχ.2 1 1
  simp only [mul_one] at this
  linear_combination -this

theorem z0_cnt_conj {χ : F → ZMod p} (hχ : χ ∈ locallyConstantHomsZMod p F) (t y : F) : χ (t * y * t⁻¹) = χ y := by
  have h1 := hχ.2 t t⁻¹
  rw [mul_inv_cancel, z0_cnt_one p hχ] at h1
  rw [hχ.2, hχ.2]
  linear_combination -h1

def z0_X {χ : F → ZMod p} (hχ : χ ∈ locallyConstantHomsZMod p F) : F →* Multiplicative (ZMod p) where
  toFun z := Multiplicative.ofAdd (χ z)
  map_one' := by simp [z0_cnt_one p hχ]
  map_mul' y y' := by rw [hχ.2, ofAdd_add]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

theorem z0_cnt_ext (hM : MarkSys p α β x) {χ χ' : F → ZMod p} (hχ : χ ∈ locallyConstantHomsZMod p F)
    (hχ' : χ' ∈ locallyConstantHomsZMod p F) (h : ∀ c, χ (x c) = χ' (x c)) (z : F) : χ z = χ' z := by
  have hPp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have := z0_uniq p hM hPp (t := z0_X p hχ) (t' := z0_X p hχ')
    (show IsLocallyConstant (Multiplicative.ofAdd ∘ χ) from hχ.1.comp _)
    (show IsLocallyConstant (Multiplicative.ofAdd ∘ χ') from hχ'.1.comp _)
    (fun c => congrArg Multiplicative.ofAdd (h c))
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun this z)
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

theorem z0_tree (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) (Q : ℤ → Prop)
    (hQ : ∀ w w', Q w → Q w' → w + w' ≠ 1) {k : ℕ} (f : Fin k → F) (sf : Fin k → Bool)
    (hmax : ∀ j, MaxCyc (f j)) (hnc : ∀ j, f j ∉ Cusp x) (hwt : ∀ j, ∃ w, Q w ∧ WtC p ρ (f j) w)
    (hpw : ∀ j l, j ≠ l → sf j = sf l → ¬ ConjCyc (f j) (f l)) :
    n + k + 3 ≤ 3 * (n - 1) ∧ (∀ j, ∃ χ ∈ locallyConstantHomsZMod p F, χ (f j) ≠ 0) ∧
    (∀ j b μ, ¬ ∀ χ ∈ locallyConstantHomsZMod p F, χ (f j) = μ * χ (x b)) ∧
    ∀ j j' j'' μ μ', j ≠ j' → j ≠ j'' → j' ≠ j'' →
      (∀ χ ∈ locallyConstantHomsZMod p F, χ (f j') = μ * χ (f j) ∧ χ (f j'') = μ' * χ (f j)) →
      ∃ b : Fin 3 → Fin n, Function.Injective b ∧ ∀ a a', a ≠ a' → ∀ χ ∈ locallyConstantHomsZMod p F,
        χ (x (b a)) = 1 → (∀ e, e ≠ b a → e ≠ b a' → χ (x e) = 0) → χ (f j) ≠ 0 := by
  obtain ⟨hNC, hMIR, hGR, hUN, hTR, -, -⟩ := hC
  have hPF : ProP p F := hM.1.2.2.1
  have hn3 : 3 ≤ n := by have := hM.2.1.2.1; omega
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F 0 n α β x hPF hM.2.1
  have hyp := z0_fam p hNC hMIR hM hD (by omega) Q hQ f sf hmax hnc hwt hpw
  have hic : Continuous i := hD.2.2.1
  have hi'c : Continuous i' := hD.2.2.2.1
  have hrc : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hK : ∀ l ∈ locallyConstantHomsZMod p D, ∀ z, l (i' z) = l (i z) := fun l hl z =>
    z0_cnt_ext p hM.2.1 (z0_cnt_comp p hl i' hi'c) (z0_cnt_comp p hl i hic) (fun c => by
      show l (i' (x c)) = l (i (x c))
      rw [hD.2.2.2.2.2.2.2.2.1 c, z0_cnt_conj p hl]) z
  have hnd : ∀ l ∈ locallyConstantHomsZMod p D, ∀ j, l (z0_cs x i i' f sf (Fin.natAdd n j)) = l (i (f j)) := by
    intro l hl j
    simp only [z0_cs, Fin.append_right]
    split_ifs
    · rfl
    · exact hK l hl _
  let ι : Fin n ↪ Fin (n + k) := ⟨Fin.castAdd k, Fin.castAdd_injective n k⟩
  have hnr : ∀ j, Fin.natAdd n j ∉ Set.range ι := by
    rintro j ⟨b, hb⟩
    have := congrArg Fin.val hb
    simp [ι] at this
    omega
  have hne : ∀ j j' : Fin k, j ≠ j' → Fin.natAdd n j ≠ Fin.natAdd n j' :=
    fun j j' h h' => h (Fin.natAdd_injective _ _ h')
  obtain ⟨t1, t2, t3⟩ := hTR hGR hUN F 0 n α β x hPF hM.2.1 D _ A B i i' r t c0 hD rfl (by omega)
    (n + k) (z0_cs x i i' f sf) ι hyp (fun b => by simp [z0_cs, ι])
  refine ⟨by have := orthogonal_procyclic_sharp_count p D _ A B (n + k) _ hyp; omega, fun j => ?_, fun j b μ h => ?_,
    fun j j' j'' μ μ' h1 h2 h3 h => ?_⟩
  · obtain ⟨l, hl, hl0⟩ := t1 (Fin.natAdd n j)
    rw [hnd l hl] at hl0
    exact ⟨_, z0_cnt_comp p hl i hic, hl0⟩
  · refine t2 (Fin.natAdd n j) b μ (hnr j) fun l hl => ?_
    rw [hnd l hl]
    exact h _ (z0_cnt_comp p hl i hic)
  · obtain ⟨b, hb, hb'⟩ := t3 (Fin.natAdd n j) (Fin.natAdd n j') (Fin.natAdd n j'') μ μ' (hne _ _ h1)
      (hne _ _ h2) (hne _ _ h3) (hnr j) (hnr j') (hnr j'') (fun l hl => by
        rw [hnd l hl, hnd l hl, hnd l hl]
        exact h _ (z0_cnt_comp p hl i hic))
    refine ⟨b, hb, fun a a' haa χ hχ hx1 hx0 => ?_⟩
    have hl := z0_cnt_comp p hχ r hrc
    have := hb' a a' haa _ hl (by simp only [hri]; exact hx1) (fun e he he' => by
      simp only [hri]; exact hx0 e he he')
    rw [hnd _ hl] at this
    simpa only [hri] using this
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure

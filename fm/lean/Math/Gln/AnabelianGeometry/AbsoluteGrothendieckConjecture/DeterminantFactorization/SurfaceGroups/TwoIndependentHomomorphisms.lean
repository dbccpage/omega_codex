import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.CharactersModPrime.Determinant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D]

def gr_ker (U : Subgroup D) (m : D → ZMod p) (hm : isLocallyConstantHomOn p U m) : Subgroup D where
  carrier := {x | x ∈ U ∧ m x = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    exact ⟨U.mul_mem ha hb, by rw [hm.2 a ha b hb, ha0, hb0, add_zero]⟩
  one_mem' := ⟨U.one_mem, by
    have := hm.2 1 U.one_mem 1 U.one_mem
    rw [mul_one] at this
    linear_combination -this⟩
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨U.inv_mem ha, ?_⟩
    have h1 := hm.2 a ha a⁻¹ (U.inv_mem ha)
    have h2 := hm.2 1 U.one_mem 1 U.one_mem
    rw [mul_inv_cancel] at h1
    rw [mul_one] at h2
    rw [ha0, zero_add] at h1
    linear_combination -h1 - h2

theorem gr_ker_open {U : Subgroup D} (hUo : IsOpen (U : Set D)) {m : D → ZMod p}
    (hm : isLocallyConstantHomOn p U m) : IsOpen (gr_ker p U m hm : Set D) := by
  have h := hUo.isOpenMap_subtype_val _ (hm.1.isOpen_fiber 0)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hx0⟩
    exact ⟨⟨x, hx⟩, hx0, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

theorem exists_independent_homs_of_pair_not_procyclic (hP : ProP p D) {g : ℕ} {a b : Fin g → (⊤ : Subgroup D)} (hS : SurfSys p ⊤ g a b)
    (y z : D) (hyz : ¬ ∃ c : D, y ∈ Cyc c ∧ z ∈ Cyc c) :
    ∃ (U : Subgroup D) (M M' : D → ℤ_[p]), IsOpen (U : Set D) ∧ y ∈ U ∧ z ∈ U ∧ IsHom p U M ∧
      IsHom p U M' ∧ PadicInt.toZMod (M y * M' z - M z * M' y) ≠ 0 := by
  set N := (Subgroup.closure ({y, z} : Set D)).topologicalClosure with hNdef
  have hNc : IsClosed (N : Set D) := Subgroup.isClosed_topologicalClosure _
  have hyN : y ∈ N := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have hzN : z ∈ N := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have hTwo : hasTwoIndependentHomsZMod p N := by
    by_contra h
    obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion.procyclicOfNoTwoHoms_holds p D hP N hNc h
    exact hyz ⟨c, hc hyN, hc hzN⟩
  obtain ⟨l, l', hl, hl', hind⟩ := hTwo
  obtain ⟨U, hUo, hNU, hext⟩ := AbsoluteGrothendieck.ConfigurationProductFibres.K.exists_open_subgroup_extend_characters p N (fun b : Bool => bif b then l else l')
    (fun b => by cases b <;> assumption)
  obtain ⟨m, hm, hme⟩ := hext true
  obtain ⟨m', hm', hme'⟩ := hext false
  simp only [cond_true, cond_false] at hme hme'
  obtain ⟨gu, au, bu, hSU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p D hP ⟨g, a, b, hS⟩ U hUo
  obtain ⟨M, hM, hMe⟩ := exists_padicHom_lift_of_homP p hSU hm
  obtain ⟨M', hM', hMe'⟩ := exists_padicHom_lift_of_homP p hSU hm'
  have hyU := hNU hyN
  have hzU := hNU hzN
  refine ⟨U, M, M', hUo, hyU, hzU, hM, hM', ?_⟩
  rw [map_sub, map_mul, map_mul, hMe y hyU, hMe z hzU, hMe' y hyU, hMe' z hzU]
  intro hdet
  obtain ⟨s, s', hss, hy0, hz0⟩ : ∃ s s' : ZMod p, ¬ (s = 0 ∧ s' = 0) ∧
      s * m y + s' * m' y = 0 ∧ s * m z + s' * m' z = 0 := by
    by_cases h1 : m y = 0 ∧ m' y = 0
    · by_cases h2 : m z = 0 ∧ m' z = 0
      · exact ⟨1, 0, by simp, by simp [h1.1], by simp [h2.1]⟩
      · refine ⟨m' z, -m z, ?_, ?_, ?_⟩
        · rintro ⟨h3, h4⟩
          exact h2 ⟨neg_eq_zero.1 h4, h3⟩
        · rw [h1.1, h1.2]
          ring
        · ring
    · refine ⟨m' y, -m y, ?_, ?_, ?_⟩
      · rintro ⟨h3, h4⟩
        exact h1 ⟨neg_eq_zero.1 h4, h3⟩
      · ring
      · linear_combination -hdet
  let χ : D → ZMod p := fun x => s * m x + s' * m' x
  have hχ : isLocallyConstantHomOn p U χ := by
    refine ⟨(hm.1.comp (fun v => s * v)).add (hm'.1.comp (fun v => s' * v)), ?_⟩
    intro x hx w hw
    simp only [χ, hm.2 x hx w hw, hm'.2 x hx w hw]
    ring
  have hKc : IsClosed (gr_ker p U χ hχ : Set D) :=
    Subgroup.isClosed_of_isOpen _ (gr_ker_open p hUo hχ)
  have hcl : Subgroup.closure ({y, z} : Set D) ≤ gr_ker p U χ hχ := by
    rw [Subgroup.closure_le]
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨hyU, hy0⟩
    · exact ⟨hzU, hz0⟩
  have hNK : N ≤ gr_ker p U χ hχ := Subgroup.topologicalClosure_minimal _ hcl hKc
  apply hss
  apply hind s s'
  intro x hx
  have := (hNK hx).2
  simp only [χ, hme x hx, hme' x hx] at this
  exact this

theorem exists_independent_homs_of_subgroup_not_procyclic (hP : ProP p D) {g : ℕ} {a b : Fin g → (⊤ : Subgroup D)} (hS : SurfSys p ⊤ g a b)
    (N : Subgroup D) (hN : IsClosed (N : Set D)) (hnc : ¬ ∃ c : D, N ≤ Cyc c) :
    ∃ (U : Subgroup D) (M M' : D → ℤ_[p]) (x w : D), IsOpen (U : Set D) ∧ N ≤ U ∧ IsHom p U M ∧
      IsHom p U M' ∧ x ∈ N ∧ w ∈ N ∧ PadicInt.toZMod (M x * M' w - M w * M' x) ≠ 0 := by
  have hTwo : hasTwoIndependentHomsZMod p N := by
    by_contra h
    exact hnc (AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion.procyclicOfNoTwoHoms_holds p D hP N hN h)
  obtain ⟨l, l', hl, hl', hind⟩ := hTwo
  obtain ⟨U, hUo, hNU, hext⟩ := AbsoluteGrothendieck.ConfigurationProductFibres.K.exists_open_subgroup_extend_characters p N (fun b : Bool => bif b then l else l')
    (fun b => by cases b <;> assumption)
  obtain ⟨m, hm, hme⟩ := hext true
  obtain ⟨m', hm', hme'⟩ := hext false
  simp only [cond_true, cond_false] at hme hme'
  obtain ⟨gu, au, bu, hSU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p D hP ⟨g, a, b, hS⟩ U hUo
  obtain ⟨M, hM, hMe⟩ := exists_padicHom_lift_of_homP p hSU hm
  obtain ⟨M', hM', hMe'⟩ := exists_padicHom_lift_of_homP p hSU hm'
  obtain ⟨x, hx, w, hw, hxw⟩ := AbsoluteGrothendieck.ConfigurationProductFibres.K.exists_det_ne_zero_of_independent_characters p hind
  refine ⟨U, M, M', x, w, hUo, hNU, hM, hM', hx, hw, ?_⟩
  rw [map_sub, map_mul, map_mul, hMe x (hNU hx), hMe w (hNU hw), hMe' x (hNU hx),
    hMe' w (hNU hw), hme x hx, hme w hw, hme' x hx, hme' w hw]
  exact sub_ne_zero.2 hxw
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.PrescribedValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
variable {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (V : Subgroup F) [Finite (F ⧸ V)]

theorem exists_isHom_subgroupCuspGenerator_eq_of_sum_zero_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) (hFr : IsFreeProP p (⊤ : Subgroup F)) (hM : MarkSys p α β x)
    (hV : IsOpen (V : Set F)) (r : subgroupCusps V x → ℤ_[p]) (hr : ∑ i, r i = 0) :
    ∃ l, IsHom p V l ∧ ∀ i, l (subgroupCuspGenerator V x i) = r i := by
  classical
  obtain ⟨g', m, α', β', y', hM', hCO, -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hP hM V hV ⟨0, hM.1⟩
  have hL : ∀ e, ∃ i : subgroupCusps V x, ∃ v ∈ V, Cyc (y' e : F) = Cyc (v * subgroupCuspGenerator V x i * v⁻¹) := by
    intro e
    obtain ⟨c, t, ht⟩ := hCO.1 e
    exact exists_cyc_eq_cyc_conj_subgroupCuspGenerator V hV _ c t ht
  choose φ v hv hφ using hL
  have hab : ∀ e, ∃ a b : ℤ_[p], ∀ l, IsHom p V l → l (y' e) = a * l (subgroupCuspGenerator V x (φ e)) ∧
      l (subgroupCuspGenerator V x (φ e)) = b * l (y' e) :=
    fun e => exists_isHom_apply_eq_mul_and_of_cyc_eq_conj p hP V hV (subgroupCuspGenerator_mem x V hV _) (hv e) (hφ e)
  choose a b hab using hab
  have hsurj : Function.Surjective φ := by
    intro i
    obtain ⟨e, w, hw, he⟩ := hCO.2 i.1 (subgroupCuspConjugator V x i)
    refine ⟨e, ?_⟩
    have h1 : Cyc (subgroupCuspGenerator V x i) = Cyc ((w * v e) * subgroupCuspGenerator V x (φ e) * (w * v e)⁻¹) := by
      rw [cyc_y x V hV, he, cyc_conj_eq w (hφ e)]
      congr 1; group
    exact (subgroupCusp_eq_of_cyc_generator_conj_atEveryPrime p x V hp hP hFr hM hV i (φ e) _ (V.mul_mem hw (hv e)) h1).symm
  haveI : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let S : Set ((subgroupCusps V x → ℤ_[p]) × (Fin (m + 1) → ℤ_[p])) :=
    {s | ∃ l, IsHom p V l ∧ s.1 = (fun i => l (subgroupCuspGenerator V x i)) ∧ s.2 = (fun e => l (y' e))}
  have h1 : ∀ u w, (u, w) ∈ S → ∑ i, u i = 0 := by
    rintro u w ⟨l, hl, hu, -⟩
    simp only at hu
    rw [hu]; exact sum_isHom_subgroupCuspGenerator_eq_zero p V x hV hM hl
  have h2 : ∀ u w, (u, w) ∈ S → ∀ e, w e = a e * u (φ e) ∧ u (φ e) = b e * w e := by
    rintro u w ⟨l, hl, hu, hw⟩ e
    simp only at hu hw
    rw [hu, hw]; exact hab e l hl
  have h3 : ∀ w : Fin (m + 1) → ℤ_[p], ∑ e, w e = 0 → ∃ u, (u, w) ∈ S := by
    intro w hw
    obtain ⟨T, hT, hTy⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions.fin0_hom p hM' w hw
    let l : F → ℤ_[p] := fun z => if h : z ∈ V then Multiplicative.toAdd (T ⟨z, h⟩) else 0
    have hl : IsHom p V l := by
      refine ⟨?_, ?_⟩
      · rw [continuousOn_iff_continuous_restrict]
        have : (V : Set F).domRestrict l = fun z : V => Multiplicative.toAdd (T z) := by
          funext z; simp [l, Set.domRestrict, z.2]
        rw [this]
        exact continuous_toAdd.comp hT
      · intro z hz z' hz'
        simp only [l, dif_pos hz, dif_pos hz', dif_pos (V.mul_mem hz hz')]
        rw [← toAdd_mul, ← map_mul]; rfl
    refine ⟨fun i => l (subgroupCuspGenerator V x i), l, hl, rfl, ?_⟩
    funext e
    simp only [l, dif_pos (y' e).2]
    rw [hTy e]; rfl
  obtain ⟨w, l, hl, hu, -⟩ := exists_pair_mem_of_sum_eq_zero p φ hsurj S a b h1 h2 h3 r hr
  refine ⟨l, hl, fun i => ?_⟩
  exact (congrFun hu i).symm

end

end

end AbsoluteGrothendieck.CrossedProductTowers.CP

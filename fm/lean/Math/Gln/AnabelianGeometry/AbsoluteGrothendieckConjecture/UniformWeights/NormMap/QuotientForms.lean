import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.ConjugationCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.StandardAlternatingForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def nr_top (G : Type) [Group G] : G →* (⊤ : Subgroup G) where
  toFun g := ⟨g, trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem nr_rel_map {H K : Type} [Group H] [Group K] (φ : H →* K) {g : ℕ} (A B : Fin g → H) :
    (List.ofFn fun i => φ (A i) * φ (B i) * (φ (A i))⁻¹ * (φ (B i))⁻¹).prod =
      φ (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv]

theorem om_congr_of_generators {F G : Type} [Group F] [Group G] {V : Subgroup F} {U : Subgroup G} {g : ℕ}
    {A B : Fin g → V} {a b : Fin g → U} {l l' : F → ℤ_[p]} {m m' : G → ℤ_[p]}
    (h1 : ∀ i, l (A i) = m (a i)) (h2 : ∀ i, l (B i) = m (b i))
    (h3 : ∀ i, l' (A i) = m' (a i)) (h4 : ∀ i, l' (B i) = m' (b i)) :
    om p A B l l' = om p a b m m' := by
  unfold om
  exact Finset.sum_congr rfl fun i _ => by rw [h1, h2, h3, h4]

theorem om_coordinates_eq_om {F : Type} [Group F] {W : Subgroup F} {g : ℕ} (E : Fin (g + g) → W)
    (l l' : F → ℤ_[p]) :
    stdAlternatingForm p g (fun j => l (E j)) (fun j => l' (E j)) =
      om p (fun i => E (Fin.castAdd g i)) (fun i => E (Fin.natAdd g i)) l l' := rfl

theorem om_eq_stdAlternatingForm {G : Type} [Group G] {g : ℕ} (a b : Fin g → (⊤ : Subgroup G)) (m m' : G → ℤ_[p]) :
    om p a b m m' = stdAlternatingForm p g (fun j => m (nr_ab a b j)) (fun j => m' (nr_ab a b j)) := by
  rw [stdAlternatingForm_apply, stdAlternatingFun, om]
  simp only [nr_ab_left, nr_ab_right]

variable {F Γ : Type} [Group F] [TopologicalSpace F] [Group Γ] [TopologicalSpace Γ]
  {W N : Subgroup F} {π : W →* Γ} {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} {E : Fin (g + g) → W}

theorem prod_commutators_lift_mem (hQ : Quo W N π) (hS : SurfSys p ⊤ g a b) (hE : nr_Lift π a b E) :
    (((List.ofFn fun i => E (Fin.castAdd g i) * E (Fin.natAdd g i) * (E (Fin.castAdd g i))⁻¹ *
      (E (Fin.natAdd g i))⁻¹).prod : W) : F) ∈ N := by
  have ha : ∀ i, a i = (nr_top Γ).comp π (E (Fin.castAdd g i)) := fun i =>
    Subtype.ext ((nr_ab_left a b i).symm.trans (hE _).symm)
  have hb : ∀ i, b i = (nr_top Γ).comp π (E (Fin.natAdd g i)) := fun i =>
    Subtype.ext ((nr_ab_right a b i).symm.trans (hE _).symm)
  have h := hS.2.1
  simp only [ha, hb] at h
  rw [nr_rel_map] at h
  apply (hQ.2.2 _).mp
  exact congrArg Subtype.val h

theorem om_conjPullback_eq_mul [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
    [CompactSpace W] (hQ : Quo W N π) (hS : SurfSys p ⊤ g a b) (hE : nr_Lift π a b E) {x : F}
    (hW1 : ∀ y ∈ W, x * y * x⁻¹ ∈ W) (hN1 : ∀ y ∈ N, x * y * x⁻¹ ∈ N) :
    ∃ y : ℤ_[p], ∀ l l' : F → ℤ_[p], IsContinuousHomKilling p W N l → IsContinuousHomKilling p W N l' →
      om p (fun i => E (Fin.castAdd g i)) (fun i => E (Fin.natAdd g i)) (conjPullback p x l) (conjPullback p x l') =
        y * om p (fun i => E (Fin.castAdd g i)) (fun i => E (Fin.natAdd g i)) l l' := by
  let cW : W →* W :=
    { toFun := fun w => ⟨x * w * x⁻¹, hW1 w w.2⟩
      map_one' := by ext; simp
      map_mul' := fun u v => by ext; simp only [Subgroup.coe_mul]; group }
  let φ := (nr_top Γ).comp (π.comp cW)
  have hP := prod_commutators_lift_mem p hQ hS hE
  have hrel : (List.ofFn fun i => φ (E (Fin.castAdd g i)) * φ (E (Fin.natAdd g i)) *
      (φ (E (Fin.castAdd g i)))⁻¹ * (φ (E (Fin.natAdd g i)))⁻¹).prod = 1 := by
    rw [nr_rel_map]
    apply Subtype.ext
    exact (hQ.2.2 _).mpr (hN1 _ hP)
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p Γ ⊤ g g a b (fun i => φ (E (Fin.castAdd g i)))
    (fun i => φ (E (Fin.natAdd g i))) hS hrel
  refine ⟨y, fun l l' hl hl' => ?_⟩
  obtain ⟨m, hm, hk⟩ := nr_down p hQ hl
  obtain ⟨m', hm', hk'⟩ := nr_down p hQ hl'
  have ha : ∀ i, ((a i : Γ)) = π (E (Fin.castAdd g i)) := fun i =>
    (nr_ab_left a b i).symm.trans (hE _).symm
  have hb : ∀ i, ((b i : Γ)) = π (E (Fin.natAdd g i)) := fun i =>
    (nr_ab_right a b i).symm.trans (hE _).symm
  rw [om_congr_of_generators p (m := m) (m' := m') (a := fun i => φ (E (Fin.castAdd g i)))
      (b := fun i => φ (E (Fin.natAdd g i))) (A := fun i => E (Fin.castAdd g i))
      (B := fun i => E (Fin.natAdd g i)) (l := conjPullback p x l) (l' := conjPullback p x l')
      (fun i => hk (cW (E (Fin.castAdd g i)))) (fun i => hk (cW (E (Fin.natAdd g i))))
      (fun i => hk' (cW (E (Fin.castAdd g i)))) (fun i => hk' (cW (E (Fin.natAdd g i)))),
    hy m m' hm hm',
    om_congr_of_generators p (m := m) (m' := m') (a := a) (b := b) (A := fun i => E (Fin.castAdd g i))
      (B := fun i => E (Fin.natAdd g i)) (l := l) (l' := l') (fun i => by rw [ha]; exact hk _) (fun i => by rw [hb]; exact hk _)
      (fun i => by rw [ha]; exact hk' _) (fun i => by rw [hb]; exact hk' _)]

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂

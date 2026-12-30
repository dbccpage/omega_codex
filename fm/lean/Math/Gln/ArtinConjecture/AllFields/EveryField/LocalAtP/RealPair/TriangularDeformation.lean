import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.LocalSecondCohomology
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.OffDiagonalEntries
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}

theorem Real.ext_blocks {E : Scal O} {R : ArtinLocalAlgebra E.κ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (y : G →* Mat n E.Λ)
    (tri : ∀ g i k, k < i → y g i k = 0) (cont : ∀ i k, IsCont E.Λ (y · i k)) {β : Fin (n + 1) → ℤ} (mono : Monotone β)
    (no : ∀ i k, i < k → LocTwo.NoExt E.Λ (fun g => algebraMap _ E.κ (y g i i)) fun g => algebraMap _ E.κ (y g k k))
    (Z : G → Fin (n + 1) → Fin (n + 1) → R) (cZ : ∀ i k, IsCont E.Λ (Z · i k)) (mZ : ∀ a b i k, Z (a * b) i k = ∑ m, Z a i m * Z b m k)
    (tZ : ∀ g i k, β k < β i → Z g i k = 0) (rZ : ∀ g i k, β k ≤ β i → R.r (Z g i k) = algebraMap _ _ (y g i k)) :
    ∃ Y : G → Fin (n + 1) → Fin (n + 1) → R, (∀ i k, IsCont E.Λ (Y · i k)) ∧ (∀ g i k, R.r (Y g i k) = algebraMap _ _ (y g i k)) ∧
      (∀ g i k, β k ≤ β i → Y g i k = Z g i k) ∧ ∀ a b i k, Y (a * b) i k = ∑ m, Y a i m * Y b m k := by
  induction hm : Module.finrank E.κ R using Nat.strong_induction_on generalizing R with | _ m ih
  by_cases inj : Function.Injective R.r
  · exact ⟨fun g i k => algebraMap _ _ (y g i k), fun i k => (cont i k).algebraMap R, fun _ _ _ => Lat.r_const _,
      fun g i k l => inj ((Lat.r_const _).trans (rZ g i k l).symm), fun a b i k => by simp only [map_mul, Matrix.mul_apply, map_sum]⟩
  obtain ⟨R₁, a, _, ε, -, lt, sm⟩ := Smo.exists_small ((Algebra.ofId E.κ R).comp R.r) fun h => inj (.of_comp (f := algebraMap E.κ R) h)
  obtain ⟨X, cX, rX, eX, mX⟩ := ih _ (hm ▸ lt) (fun g i k => a (Z g i k)) (fun i k => (cZ i k).map (a.restrictScalars E.Λ).toLinearMap)
    (by simp [mZ]) (fun g i k l => by simp [tZ g i k l]) (fun g i k l => (Lat.r_map a _).trans (rZ g i k l)) rfl
  have rX' : ∀ g i k, R₁.r.toRingHom (X g i k) = algebraMap _ _ (y g i k) := rX
  obtain ⟨Y, cY, fY, eY, mY⟩ := LocTwo.lift_blocks sm (w := fun _ _ _ => 1) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (h := fun i : Fin (n + 1) => i.1) (β := β)
    (Nat.cast_injective.comp Fin.val_injective) (fun i k l => mono (by omega)) cX cZ (by simpa using mX) (by simpa using mZ)
    (fun g i k l => by rw [rX', tri g i k (by omega), map_zero]) tZ (fun g i k l => (eX g i k l).symm) fun i k l => by simpa only [rX'] using no i k (mono.reflect_lt l)
  exact ⟨Y, cY, fun g i k => by rw [← rX, ← fY]; exact (Lat.r_map a _).symm, eY, by simpa using mY⟩

theorem Real.exists_ext {E : Scal O} {R : ArtinLocalAlgebra E.κ} {v : WildPrime D.K} {b m : ℕ} (le : b + m ≤ n) (y : Dec v.1 →* Mat n E.Λ) (tri : ∀ g i k, k < i → y g i k = 0)
    (cont : ∀ i k, IsCont E.Λ (y · i k)) (small : ∀ g i k, (y g - 1) i k ∈ maximalIdeal E.Λ) (av : ∀ i k, i < k → ∃ g, y g i i ≠ epow O g.1 1 * y g k k)
    (B : Dec v.1 →* Mat m R) (cB : ∀ i k, IsCont E.Λ (B · i k)) (res : ∀ g i k, R.r (B g i k) = algebraMap _ _ (y g (sh b i) (sh b k))) :
    ∃ Y : Dec v.1 →* Mat n R, (∀ i k, IsCont E.Λ (Y · i k)) ∧ (∀ g i k, R.r (Y g i k) = algebraMap _ _ (y g i k)) ∧
      (∀ g i k, Y g (sh b i) (sh b k) = B g i k) ∧ ∀ g i k, k ≤ i → k.1 < b ∨ b + m < i.1 → Y g i k = algebraMap _ _ (y g i k) := by
  have val (i : Fin (m + 1)) : (sh b i : Fin (n + 1)).1 = b + i := Nat.mod_eq_of_lt (by omega)
  generalize (sh b : Fin (m + 1) → Fin (n + 1)) = e at *
  have inj : Function.Injective e := fun i k h => by have := val i; rw [h, val] at this; omega
  have mem (i : Fin (n + 1)) : i ∈ Set.range e ↔ b ≤ i.1 ∧ i.1 ≤ b + m :=
    ⟨by rintro ⟨i, rfl⟩; rw [val]; omega, fun h => ⟨⟨i - b, by omega⟩, Fin.ext ((val _).trans (Nat.add_sub_cancel' h.1))⟩⟩
  have dg (g h : Dec v.1) (i : Fin (n + 1)) : y (g * h) i i = y g i i * y h i i := by
    rw [map_mul, Matrix.mul_apply]
    exact Fintype.sum_eq_single i fun j ne => by obtain l | l := ne.lt_or_gt <;> simp [tri _ _ _ l]
  have chr (i : Fin (n + 1)) : LocTwo.Chr ⟨⟨(y · i i), by simp⟩, (dg · · i)⟩ := ⟨cont i i, fun g => by simpa using small g i i⟩
  obtain ⟨Z, zi, zo⟩ : ∃ Z : Dec v.1 → Fin (n + 1) → Fin (n + 1) → R, (∀ g i k, Z g (e i) (e k) = B g i k) ∧
      ∀ {i k}, i ∉ Set.range e ∨ k ∉ Set.range e → ∀ g, Z g i k = if i = k then algebraMap _ _ (y g i k) else 0 :=
    ⟨fun g i k => if i ∉ Set.range e ∨ k ∉ Set.range e then if i = k then algebraMap _ _ (y g i k) else 0 else B g (e.invFun i) (e.invFun k),
      by simp [Function.leftInverse_invFun inj _], fun h _ => if_pos h⟩
  have cs (i k : Fin (n + 1)) : (i ∈ Set.range e ∧ k ∈ Set.range e) ∨ i ∉ Set.range e ∨ k ∉ Set.range e := (em _).imp_right not_and_or.1
  obtain ⟨β, eβ⟩ : ∃ β : Fin (n + 1) → ℤ, ∀ i k, β k ≤ β i ↔ k ≤ i ∨ i ∈ Set.range e ∧ k ∈ Set.range e :=
    ⟨fun i => if b ≤ i.1 ∧ i.1 ≤ b + m then b else i.1, fun i k => by simp only [mem]; split_ifs <;> omega⟩
  have low {i k : Fin (n + 1)} (o : i ∉ Set.range e ∨ k ∉ Set.range e) (l : k ≤ i) (g : Dec v.1) : Z g i k = algebraMap _ _ (y g i k) := by
    rw [zo o, ite_eq_left_iff]; intro h; rw [tri g i k (by omega), map_zero]
  obtain ⟨Y, cY, rY, eY, mY⟩ := Real.ext_blocks y tri cont (β := β) (fun k i l => (eβ i k).2 (.inl l))
    (fun i k l => LocTwo.noExt (by simpa using map_nonunit (algebraMap O E.Λ) _ IsScal.p_mem) ((algebraMap O E.Λ).comp (padicIntHom p O)) (chr i) (chr k) D.f1 v.2
      (FaithfulSMul.algebraMap_injective E.Λ E.κ) ((av i k l).imp fun g h => by rw [epow, zpow_one] at h; exact h)) Z
    (fun i k => by
      obtain ⟨⟨i, rfl⟩, k, rfl⟩ | o := cs i k
      · simpa only [zi] using cB i k
      by_cases h : i = k
      · simp only [zo o, if_pos h]; exact (cont i k).algebraMap R
      · simp only [zo o, if_neg h]; exact .const 0)
    (fun g h i k => by
      obtain ⟨⟨i, rfl⟩, k, rfl⟩ | o | o := cs i k
      · rw [zi, map_mul, Matrix.mul_apply]
        exact Fintype.sum_of_injective e inj _ _ (fun j o => by rw [zo (.inr o) g, if_neg fun h => o ⟨i, h⟩, zero_mul]) fun j => by rw [zi, zi]
      · simp only [zo (.inl o), ite_mul, zero_mul, Fintype.sum_ite_eq]
        split_ifs with x
        exacts [by rw [x, dg, map_mul], (mul_zero _).symm]
      · simp only [zo (.inr o), mul_ite, mul_zero, Fintype.sum_ite_eq']
        split_ifs with x
        exacts [by rw [x, dg, map_mul], (zero_mul _).symm])
    (fun g i k l => by rw [← not_le, eβ, not_or, not_and_or] at l; rw [zo l.2.symm, if_neg (mt le_of_eq l.1)])
    fun g i k l => by
      obtain ⟨⟨i, rfl⟩, k, rfl⟩ | o := cs i k
      exacts [by rw [zi, res], by rw [low o (((eβ i k).1 l).resolve_right (not_and_or.2 o)), Lat.r_const]]
  have mul (g h : Dec v.1) : Matrix.of (Y (g * h)) = Matrix.of (Y g) * Matrix.of (Y h) := Matrix.ext (mY g h)
  have u : IsUnit (Matrix.of (Y 1)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Lat.unit_iff_r, AlgHom.map_det, show R.r.mapMatrix (.of (Y 1)) = (algebraMap E.Λ E.κ).mapMatrix (y 1) from Matrix.ext (rY 1),
      map_one, map_one, Matrix.det_one]
    exact one_ne_zero
  exact ⟨⟨⟨fun g => .of (Y g), u.mul_left_cancel (by rw [← mul, mul_one, mul_one])⟩, mul⟩, cY, rY,
    fun g i k => (eY g _ _ ((eβ _ _).2 (.inr ⟨⟨i, rfl⟩, k, rfl⟩))).trans (zi g i k),
    fun g i k l o => (eY g i k ((eβ _ _).2 (.inl l))).trans (low (by simp only [mem]; omega) l g)⟩

end ArtinAllFields.EF.LocalAtP

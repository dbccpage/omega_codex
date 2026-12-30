import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.PointsInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
namespace ConstantExtensionPoints
section P
variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L]

theorem constPoint_zero {K L : Type} [Field K] [Field L] [Algebra K L] (a : K) : ct a (0 : Pt a) = (0 : PtL a L) :=
  point_image_zero _ _

theorem constPoint_some {K L : Type} [Field K] [Field L] [Algebra K L] {a x y : K} (h : (LegendreAffineCurve a).Nonsingular x y) :
    ∃ h', ct (L := L) a (.some x y h) = .some (algebraMap K L x) (algebraMap K L y) h' :=
  LtL_existsEquivariantCorrespondence_im_some (algebraMap K L) rfl h

variable (hx : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
include hx

theorem image_constPoint (a : κ) (P : Pt a) :
    im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') (ct a P : PtL a F) =
      ct (algebraMap κ K a) (ct a P : PtL a K) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [show (Point.zero : Pt a) = 0 from rfl, constPoint_zero, constPoint_zero, constPoint_zero, point_image_zero]
  · obtain ⟨h1, e1⟩ := constPoint_some (L := F) h
    obtain ⟨h2, e2⟩ := constPoint_some (L := K) h
    rw [e1, e2]
    obtain ⟨h3, e3⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hx a) h1
    obtain ⟨h4, e4⟩ := constPoint_some (L := L) h2
    rw [e3, e4]; simp only [Point.some.injEq]; exact ⟨hx x, hx y⟩

omit hx in
theorem linearIndependent_one_of_nonconstant {z : F} (hn : ∀ c0 : κ, z ≠ algebraMap κ F c0) :
    LinearIndependent κ (fun x : ({1, z} : Finset F) => (x : F)) := by
  have h1 : (1 : F) ≠ z := fun e => hn 1 (by rw [← e, map_one])
  have := (linearIndepOn_pair_iff (K := κ) (v := id) h1 one_ne_zero).mpr (by
    intro c e; apply hn c; simp only [id, Algebra.smul_def, mul_one] at e; exact e.symm)
  have h2 : LinearIndepOn κ id ((({1, z} : Finset F)) : Set F) := by
    rw [Finset.coe_insert, Finset.coe_singleton]; exact this
  exact h2

omit hx in
theorem exists_const_of_algebraMap_eq (hE : PadicSections.V.IsConstantFieldExtension κ F K L) {z : F} {c : K} (h : algebraMap F L z = algebraMap K L c) :
    ∃ c0, z = algebraMap κ F c0 := by
  by_contra hn; push Not at hn
  have h1 : (1 : F) ≠ z := fun e => hn 1 (by rw [← e, map_one])
  have hli := hE.2 {1, z} (linearIndependent_one_of_nonconstant hn)
  let g : Fin 2 → ({1, z} : Finset F) := ![⟨1, by simp⟩, ⟨z, by simp⟩]
  have hg : Function.Injective g := by
    intro i j e; fin_cases i <;> fin_cases j <;> simp_all [g, Subtype.ext_iff]
  have h3 := hli.comp g hg
  have hfun : (fun x : ({1, z} : Finset F) => algebraMap F L (x : F)) ∘ g = ![algebraMap F L 1, algebraMap F L z] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at h3
  have h4 := (LinearIndependent.pair_iff' (by simp)).mp h3 c
  apply h4; rw [h, map_one, Algebra.smul_def, mul_one]


theorem isNonconstantPoint_image (hE : PadicSections.V.IsConstantFieldExtension κ F K L) (a : κ) (v0 : PtL a F) (hv : IsNonconstantPoint a v0) :
    IsNonconstantPoint (algebraMap κ K a) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v0 : PtL (algebraMap κ K a) L) := by
  rintro ⟨c, hc⟩
  rcases v0 with _ | ⟨x, y, h⟩
  · exact hv ⟨0, constPoint_zero a⟩
  · obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hx a) h
    rw [e1] at hc
    rcases c with _ | ⟨cx, cy, hc'⟩
    · rw [show (Point.zero : Pt (algebraMap κ K a)) = 0 from rfl, constPoint_zero] at hc; cases hc
    · obtain ⟨h2, e2⟩ := constPoint_some (L := L) hc'
      rw [e2] at hc; simp only [Point.some.injEq] at hc
      obtain ⟨x0, rfl⟩ := exists_const_of_algebraMap_eq hE hc.1.symm
      obtain ⟨y0, rfl⟩ := exists_const_of_algebraMap_eq hE hc.2.symm
      have h0 := (legendre_nonsingular_map_iff₂ (algebraMap κ F) a x0 y0).mp h
      obtain ⟨h3, e3⟩ := constPoint_some (L := F) h0
      exact hv ⟨_, e3⟩

omit hx in
theorem legendre_nonsingular_of_y_ne_zero {a x y : κ} (h2 : (2 : κ) ≠ 0) (hy : y ≠ 0) (he : y * y = x * (x - 1) * (x - a)) : (LegendreAffineCurve a).Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp only [LegendreAffineCurve]
  refine ⟨by linear_combination he, Or.inr ?_⟩
  intro e; apply hy
  have : (2 : κ) * y = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left h2

omit hx in
theorem infinite_range_constPoint [IsAlgClosed κ] (a : κ) (ha : IsLegendreParameter a) : (Set.range (fun P : Pt a => (ct a P : PtL a K))).Infinite := by
  let S : Set κ := ({0, 1, a} : Set κ)ᶜ
  have hS : S.Infinite := (Set.toFinite _).infinite_compl
  let yy : κ → κ := fun x => (IsAlgClosed.exists_eq_mul_self (x * (x - 1) * (x - a))).choose
  have hyy : ∀ x, x * (x - 1) * (x - a) = yy x * yy x := fun x => (IsAlgClosed.exists_eq_mul_self _).choose_spec
  have hns : ∀ x ∈ S, (LegendreAffineCurve a).Nonsingular x (yy x) := by
    intro x hx
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    refine legendre_nonsingular_of_y_ne_zero ha.1 ?_ (hyy x).symm
    intro e; have := hyy x; rw [e, mul_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hx.1 h
      · exact hx.2.1 (sub_eq_zero.mp h)
    · exact hx.2.2 (sub_eq_zero.mp h)
  let G : κ → PtL a K := fun x => if h : (LegendreAffineCurve a).Nonsingular x (yy x) then ct a (.some x (yy x) h) else 0
  have hinj : Set.InjOn G S := by
    intro x hx x' hx' e
    simp only [G, dif_pos (hns x hx), dif_pos (hns x' hx')] at e
    obtain ⟨k1, e1⟩ := constPoint_some (L := K) (hns x hx)
    obtain ⟨k2, e2⟩ := constPoint_some (L := K) (hns x' hx')
    rw [e1, e2] at e; simp only [Point.some.injEq] at e
    exact (algebraMap κ K).injective e.1
  refine (hS.image hinj).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨.some x (yy x) (hns x hx), by simp only [G, dif_pos (hns x hx)]⟩

omit hx in
theorem ok_algebraMap_of_ok₂ (a : κ) (ha : IsLegendreParameter a) : IsLegendreParameter (algebraMap κ K a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_ofNat (algebraMap κ K) 2]; exact (map_ne_zero _).mpr ha.1
  · exact (map_ne_zero _).mpr ha.2.1
  · intro e; apply ha.2.2; apply (algebraMap κ K).injective; rw [e, map_one]

omit hx in
theorem isRationalEndomorphism_sub_mul_surjective (hT0 : T0) [IsAlgClosed K] (a : κ) (ha : IsLegendreParameter (algebraMap κ K a)) :
    IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) 1 ∧ ∀ δ δ' : AddMonoid.End (Pt (algebraMap κ K a)), IsRationalEndomorphism _ (Set.range (algebraMap κ K)) δ →
      IsRationalEndomorphism _ (Set.range (algebraMap κ K)) δ' → IsRationalEndomorphism _ (Set.range (algebraMap κ K)) (δ - δ') ∧
        IsRationalEndomorphism _ (Set.range (algebraMap κ K)) (δ * δ') ∧ (δ ≠ 0 → Function.Surjective δ ∧ {P | δ P = 0}.Finite) := by
  have := hT0 K (algebraMap κ K a) (algebraMap κ K).fieldRange ha (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩)
  rwa [RingHom.coe_fieldRange] at this

omit hx in
theorem isRationalEndomorphism_nsmul_one₂ (hT0 : T0) [IsAlgClosed K] (a : κ) (ha : IsLegendreParameter (algebraMap κ K a)) (n : ℕ) :
    IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) (n • (1 : AddMonoid.End (Pt (algebraMap κ K a)))) := by
  obtain ⟨h1, h2⟩ := isRationalEndomorphism_sub_mul_surjective hT0 a ha
  have h0 : IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) 0 := by simpa using (h2 1 1 h1 h1).1
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have := (h2 _ _ ih (h2 0 1 h0 h1).1).1
    rw [succ_nsmul]; convert this using 1; abel

omit hx in
theorem eq_zero_of_apply_constPoint_eq_zero (hT0 : T0) [IsAlgClosed κ] [IsAlgClosed K] (a : κ) (ha : IsLegendreParameter a) (δ : AddMonoid.End (Pt (algebraMap κ K a)))
    (hδ : IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ) (h0 : ∀ P : Pt a, δ (ct a P) = 0) : δ = 0 := by
  by_contra hne
  have := (((isRationalEndomorphism_sub_mul_surjective hT0 a (ok_algebraMap_of_ok₂ a ha)).2 δ δ hδ hδ).2.2 hne).2
  exact (infinite_range_constPoint (K := K) a ha) (this.subset (by rintro _ ⟨P, rfl⟩; exact h0 P))

omit hx in
theorem pow_smul_injective_of_supersingular {l : ℕ} {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (r : ℕ) (P Q : Pt (algebraMap κ K a))
    (h : (l ^ r) • P = (l ^ r) • Q) : P = Q := by
  have h1 : ∀ R : Pt (algebraMap κ K a), l • R = 0 → R = 0 := by
    rintro (_ | ⟨x, y, hR⟩) e
    · rfl
    · exfalso
      have := hS.2.2 K (.some x y hR) x y ⟨hR, rfl⟩
      rw [mul_zsmul, natCast_zsmul, e, zsmul_zero] at this
      exact ne_zero_of_coords₃ this rfl
  have h2 : ∀ r (R : Pt (algebraMap κ K a)), (l ^ r) • R = 0 → R = 0 := by
    intro r; induction r with
    | zero => intro R e; simpa using e
    | succ r ih => intro R e; rw [pow_succ, mul_nsmul] at e; exact ih R (h1 _ e)
  rw [← sub_eq_zero]; apply h2 r; rw [nsmul_sub, h, sub_self]

end P
end ConstantExtensionPoints
end PadicSections.G.LocalCurveModels

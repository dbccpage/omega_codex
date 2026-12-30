import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.KummerCharacters

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {k F Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F]
variable [Group Q] [TopologicalSpace Q] [Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {u : F} {x : k} {h : Ge k⟮u⟯ →* Q} (H : kgH S x h)
include H
omit [CharZero k] [IsAlgClosed k] [Pf Q] in
theorem kgH.tab {m} {y : Fin 4 → F} {κ : Fin 4 → Q →* kˣ} (e : ∀ i, y i ^ p ^ m = cu u (algebraMap k F x) i) (a : ∀ i s, s.1 (y i) = algebraMap k F (κ i (h s)) * y i) :
    (κ 0 (S.c 1 (ofAdd 1)) = 1 ∧ κ 0 (S.c 3 (ofAdd 1)) = 1 ∧ κ 1 (S.c 0 (ofAdd 1)) = 1 ∧ κ 1 (S.c 3 (ofAdd 1)) = 1 ∧ κ 3 (S.c 0 (ofAdd 1)) = 1 ∧ κ 3 (S.c 1 (ofAdd 1)) = 1) ∧
      ∃ ζ, κ 0 (S.c 0 (ofAdd 1)) = ζ ∧ κ 1 (S.c 1 (ofAdd 1)) = ζ ∧ κ 3 (S.c 3 (ofAdd 1)) = ζ := by
  choose W s w l n o using fun i => H.up i (ofAdd 1) 1
  simp only [one_mul, inv_one, mul_one] at o
  have rt : ∀ i z, (W i).valuation (z ^ p ^ m) = 1 → (W i).valuation z = 1 := fun i z b => (pow_eq_one_iff_left (NeZero.ne (p ^ m))).1 (by rw [← map_pow, b])
  have un : ∀ i z (c : kˣ), (W i).valuation (z ^ p ^ m) = 1 → (s i).1 z = algebraMap k F c * z → c = 1 := fun i z c b d =>
    Units.ext ((algebraMap k F).injective ((eq_one_of_inertia_apply_eq_mul (w i) (n i) (rt i z b) (isAlgebraic_algebraMap _) d).trans (map_one _).symm))
  let ca : Fin 4 → k := ![0, 1, 0, x]
  have f : ∀ i ≠ 2, cu u (algebraMap k F x) i = u - algebraMap k F (ca i) := fun i b => by fin_cases i <;> simp_all [cu, ca]
  have u0 : u ≠ 0 := G.cuspCoordinate_ne_zero (x := x) (H.tr (mem_adjoin_simple_self k u)) 0
  have A : ∀ i ≠ 2, ∀ j ≠ 2, ca j ≠ ca i → κ i (S.c j (ofAdd 1)) = 1 := fun i b j c d => un j (y i) _ (by
    rw [e, f i b]
    exact (HasValueAtPlace₄.sub (show HasValueAtPlace₄ (W j) u (ca j) by rw [HasValueAtPlace₄, ← f j c]; exact l j) (hasValueAtPlace_algebraMap_const (ca i))).one (w j) (sub_ne_zero.2 d)) (by rw [a, o])
  have B : ∀ i ≠ 2, κ i (S.c 2 (ofAdd 1)) = (κ 2 (S.c 2 (ofAdd 1)))⁻¹ := fun i b => eq_inv_of_mul_eq_one_left (un 2 (y i * y 2) _ (by
    rw [mul_pow, e, e, f i b, show (u - algebraMap k F (ca i)) * cu u (algebraMap k F x) 2 = algebraMap k F 1 - algebraMap k F (ca i) * u⁻¹ by simp [cu, sub_mul, u0]]
    exact ((hasValueAtPlace_algebraMap_const 1).sub (HasValueAtPlace₄.mul (w 2) (hasValueAtPlace_algebraMap_const (ca i)) (show HasValueAtPlace₄ (W 2) u⁻¹ (0 : k) by simpa [HasValueAtPlace₄, cu] using l 2))).one (w 2) (by simp)) (by
    rw [map_mul, a, a, o, Units.val_mul, map_mul, mul_mul_mul_comm]))
  have R := fun i => congrArg (κ i) ((p0_rel S.a S.b fun i => S.c i (ofAdd 1)).symm.trans S.one)
  simp only [map_mul, map_one] at R
  generalize κ 2 (S.c 2 (ofAdd 1)) = ζ at B
  have x0 := H.x0
  have x1 := H.x1
  have a01 := A 0 (by decide) 1 (by decide) (by simp [ca])
  have a03 := A 0 (by decide) 3 (by decide) (by simpa [ca])
  have a10 := A 1 (by decide) 0 (by decide) (by simp [ca])
  have a13 := A 1 (by decide) 3 (by decide) (by simpa [ca])
  have a30 := A 3 (by decide) 0 (by decide) (by simpa [ca] using x0.symm)
  have a31 := A 3 (by decide) 1 (by decide) (by simpa [ca] using x1.symm)
  have a00 : κ 0 (S.c 0 (ofAdd 1)) = ζ := by simpa [a01, a03, B 0 (by decide), mul_inv_eq_one] using R 0
  have a11 : κ 1 (S.c 1 (ofAdd 1)) = ζ := by simpa [a10, a13, B 1 (by decide), mul_inv_eq_one] using R 1
  have a33 : κ 3 (S.c 3 (ofAdd 1)) = ζ := Eq.symm (by simpa [a30, a31, B 3 (by decide), inv_mul_eq_one] using R 3)
  exact ⟨⟨a01, a03, a10, a13, a30, a31⟩, ζ, a00, a11, a33⟩
theorem kgH.chr (m β) : ∃ (ζ : kˣ) (y : F) (K : Q →* kˣ), IsPrimitiveRoot ζ (p ^ m) ∧ y ≠ 0 ∧ y ^ p ^ m * (u - 1) = u ^ β * (u - algebraMap k F x) ∧ IsLocallyConstant K ∧
    (∀ s, s.1 y = algebraMap k F (K (h s)) * y) ∧ K (S.c 3 (ofAdd 1)) = ζ ∧ K (S.c 1 (ofAdd 1)) = ζ⁻¹ ∧ K (S.c 0 (ofAdd 1)) = ζ ^ β := by
  have := H.cv.2.2.2.1
  choose y κ e y0 lc pw a using H.exists_root_and_kummer_character m
  obtain ⟨⟨a01, a03, a10, a13, a30, a31⟩, ζ, a00, a11, a33⟩ := H.tab e a
  refine ⟨ζ, y 0 ^ β * y 3 / y 1, κ 0 ^ β * κ 3 / κ 1, ⟨a00 ▸ pw 0 _, fun b c => ?_⟩, by simp [y0], ?_, (((lc 0).comp (· ^ β)).mul (lc 3)).div (lc 1), fun s => ?_,
    by simp [a03, a13, a33], by simp [a01, a11, a31], by simp [a00, a10, a30]⟩
  · obtain ⟨ξ, d⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ m)
    have t : ∀ z : F, z ^ p ^ m = u → Transcendental k z := fun z b => H.tr (b ▸ pow_mem (mem_adjoin_simple_self k z) _)
    have r : (algebraMap k F ξ * y 0) ^ p ^ m = u := by rw [mul_pow, ← map_pow, d.1, map_one, one_mul]; exact e 0
    obtain ⟨g, g1, g2⟩ := exists_ringEquiv_map_transcendental H.d (t _ (e 0)) (t _ r)
    obtain ⟨v, g3⟩ := AbsoluteGenusZero.N.ge_fix (C := k⟮u⟯) g (AbsoluteGenusZero.ringAut_eq_of_mem_adjoin g 1 {u} (fun _ b => b ▸ (congrArg g (e 0).symm).trans (by rw [map_pow, g2]; exact r)) g1)
    have := p0_dn S (κ 0 ^ b).ker (Subgroup.isClosed_of_isOpen _ (((lc 0).comp (· ^ b)).isOpen_fiber 1)) (by simpa [a00]) (by simp [a01]) (by simp [a03]) (h v)
    rw [g3, a] at g2
    refine d.2 b ?_
    rw [← (algebraMap k F).injective (mul_right_cancel₀ (y0 0) g2)]
    exact congrArg Units.val this
  · rw [div_pow, mul_pow, pow_right_comm, e, e, e]
    exact div_mul_cancel₀ _ (G.cuspCoordinate_ne_zero (x := x) (H.tr (mem_adjoin_simple_self k u)) 1)
  · simp only [map_div₀, map_mul, map_pow, a, MonoidHom.div_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
end ProPGrothendieck.FourPuncturedLine.K

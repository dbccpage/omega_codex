import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.NearbyVarieties.ThetaForms
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionCriterion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby
open Matrix ProP.Family
open ProP.Count (Mat)
open Reduction.Fock (toReal toReal_apply)

variable {ι : ℂ ≃+* ℂ_[2]} {g N : ℕ} {Ω Ω' : Mat g ℂ} {ε δ : ℝ} {t : Transport ι ε Ω Ω'}
  {v : Fin g → Fin (g + g) → ℂ}

theorem isUnit_label (h : t.IsRegular) (hN : Odd N) : IsUnit ((t.label N).map (Int.cast : ℤ → ZMod N)) := by
  have eq := (Matrix.map_mul (f := Int.castRingHom (ZMod N))).symm.trans (h.label_symplectic N hN)
  exact isUnit_of_mul_isUnit_right <| (congrArg IsUnit eq).mpr <| isUnit_of_mul_isUnit_right
    (Reduction.Rosati.riemannForm_mul_riemannForm (g := g) (ZMod N) ▸ isUnit_neg_one)

theorem exists_label_eq (h : t.IsRegular) (hN : Odd N) (m' : Fin (g + g) → ℤ) :
    ∃ m, ∀ i, (m' i : ZMod N) = (t.label N *ᵥ m) i := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 (isUnit_label h hN) fun i => m' i
  exact ⟨fun i => (x i).cast, fun i => by simp [← congrFun hx i, mulVec, dotProduct]⟩

theorem isUnit_det_tate (h : t.IsRegular) {l : ℕ} [hp : Fact l.Prime] (hl : l ≠ 2) : IsUnit (t.tate l).det := by
  have : Fact (1 < l ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  have := IsLocalHom.of_surjective (PadicInt.toZModPow (p := l) 1) (ZMod.ringHom_surjective _)
  refine .of_map (PadicInt.toZModPow 1) _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h.map_tate_of_ne_two l hl, ← isUnit_iff_isUnit_det]
  exact isUnit_label h (hp.out.odd_of_ne_two hl).pow

theorem coeff_zero_thetaJet (T N m β) : (thetaJet Ω T N m β).coeff 0 = torsionPoint Ω N m β := by
  refine (MumfordTateTateForms.taylorCoeff_zero₄ _).trans ?_
  rw [torsionPoint, ← thetaGerm_ofReal]
  simp [thetaGerm, complexWeyl, ← Pi.zero_def]

theorem tangent_mulVec (hΩ : IsPeriodMatrix Ω) (T : Mat (g + g) ℂ) (v β) :
    tangent Ω (T *ᵥ v) β = v ⬝ᵥ fun k => (thetaJet Ω T 1 0 β).coeff (Finsupp.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (v k * ·) (coeff_single_comp ((thetaGerm_mem hΩ β).1 0) T.mulVecLin k).symm

theorem dotProduct_near {κ : Type} [Fintype κ] {s q q' : κ → ℂ} {c : ℂ} {B : ℝ} (nonneg : 0 ≤ B * δ)
    (hs : ∀ i, ‖ι (s i)‖ ≤ B) (h : ∀ i, ‖ι (c * q' i - q i)‖ ≤ δ) : ‖ι (c * s ⬝ᵥ q' - s ⬝ᵥ q)‖ ≤ B * δ := by
  simpa using norm_dotProduct_le (v := c • q' - q) nonneg hs h

variable (t v δ) in
structure IsNear : Prop where
  regular : t.IsRegular
  value : ∀ N, Odd N → ∀ m β, ‖ι (t.scalar * torsionPoint Ω' N (t.label N *ᵥ m) β - torsionPoint Ω N m β)‖ ≤ δ
  deriv : ∀ k β, ‖ι (t.scalar * tangent Ω' (t.deRham *ᵥ v k) β - tangent Ω (v k) β)‖ ≤ δ

variable (v) in
theorem exists_isNear (near : TransportsAreNear ι) (regular : TransportsAreRegular ι) (hg : 0 < g)
    (hΩ : IsPeriodMatrix Ω) (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀, ∀ Ω' (t : Transport ι ε Ω Ω'), IsNear δ t v := by
  obtain ⟨C, hC⟩ := near g Ω hg hΩ
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : _ × _ => ‖ι (v p.1 p.2)‖
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hδ (max 1 (|B| * |C|))
  rw [max_mul_of_nonneg _ _ hη.le, max_lt_iff] at small
  obtain ⟨ε₁, pos₁, h₁⟩ := hC η hη
  obtain ⟨ε₂, pos₂, h₂⟩ := regular g Ω hg hΩ
  refine ⟨min ε₁ ε₂, lt_min pos₁ pos₂, fun ε le Ω' t => ?_⟩
  have H := h₁ Ω' (t.mono (le_min_iff.1 le).1)
  simp only [Transport.mono] at H
  refine ⟨h₂ ε (le_min_iff.1 le).2 Ω' t, fun N hN m β => .trans ?_ small.1.le, fun k β => ?_⟩
  · simpa only [coeff_zero_thetaJet, map_zero, pow_zero, mul_comm η] using H N hN m β 0
  · rw [tangent_mulVec t.isPeriodMatrix, ← congrArg (tangent Ω) (one_mulVec (v k)), tangent_mulVec hΩ]
    refine (dotProduct_near (B := |B|) (δ := η * |C|) (by positivity) (fun i => (hB (k, i)).trans (le_abs_self B))
      fun i => .trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self C) hη.le)).trans (by linarith [small.2])
    simpa using H 1 odd_one 0 β (Finsupp.single i 1)

theorem thetaAbs_ninth {x m : Fin (g + g) → ℤ} (h : ∀ i, (x i : ZMod 9) = m i) :
    thetaAbs (ι : ℂ →+* ℂ_[2]) Ω ((9⁻¹ : ℚ) • (Int.cast ∘ x)) = ‖ι (torsionPoint Ω 9 m 0)‖ := by
  choose n hn using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (h i)
  rw [← Tropical.thetaAbs_neg, (Tropical.isPeriodic_thetaAbs _ Ω).eq (y := torsionPointOfLabel 9 m) (n - m) fun i => by
    simp [torsionPointOfLabel, eq_add_of_sub_eq (hn i)]; ring, ← coord_torsionPointOfLabel]
  simp [thetaAbs, coord, ← Pi.zero_def]

theorem goodReductionIsOpenAtTwo_of_transportsAreNear_of_regular (near : TransportsAreNear ι) (regular : TransportsAreRegular ι) :
    GoodReductionIsOpenAtTwo ι := by
  intro g Ω hg hΩ good
  obtain ⟨pos, le, _, peak⟩ := thetaIsBounded (ι : ℂ →+* ℂ_[2]) norm_three_eq_one g Ω hΩ
  obtain ⟨ε, hε, H⟩ := exists_isNear 0 near regular hg hΩ (half_pos pos)
  refine ⟨ε, hε, fun Ω' t => goodReductionTestOnNineTorsion _ norm_three_eq_one g Ω' t.isPeriodMatrix fun x' y' => ?_⟩
  have h := H ε le_rfl Ω' t
  have close (m) := (h.value 9 (by decide) m 0).trans_lt (half_lt_self pos)
  have third (x n : Fin (g + g) → ℤ) : (9⁻¹ : ℚ) • (Int.cast ∘ x) + (3⁻¹ : ℚ) • (Int.cast ∘ n) =
      (9⁻¹ : ℚ) • ((Int.cast : ℤ → ℚ) ∘ (x + (3 : ℤ) • n)) := by ext; simp; ring
  obtain ⟨x, hx⟩ := exists_label_eq (N := 9) h.regular (by decide) x'
  obtain ⟨y, hy⟩ := exists_label_eq (N := 9) h.regular (by decide) y'
  obtain ⟨n, hn⟩ := peak ▸ good ((9⁻¹ : ℚ) • (Int.cast ∘ x)) _
  rw [third, thetaAbs_ninth fun _ => rfl] at hn
  refine ⟨t.label 9 *ᵥ n, le_of_mul_le_mul_left (a := ‖ι t.scalar‖) ?_ (by simpa using h.regular.scalar_ne_zero)⟩
  rw [third, thetaAbs_ninth hy, thetaAbs_ninth (m := t.label 9 *ᵥ (x + (3 : ℤ) • n)) fun i => by
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Int.cast_add, hx]]
  simp only [← norm_mul, ← map_mul]
  rw [norm_eq_of_near ((close _).trans_le hn)]
  exact ((norm_le_iff_of_near (close y).le).2 ((thetaAbs_ninth fun _ => rfl).ge.trans (le _))).trans hn

theorem IsNear.integral_iff (h : IsNear δ t v) (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω)
    (H' : HasCoordinates ι Ω') {C : ℝ} (hC : ∀ s B, SupLE ι B (thetaForm Ω s) → ∀ β, ‖ι (s β)‖ ≤ B * C)
    (hδ : 0 < δ) (small : C * δ < 1) (s) :
    SupLE ι 1 (thetaForm Ω' (t.scalar • s)) ↔ SupLE ι 1 (thetaForm Ω s) := by
  obtain ⟨β, largest⟩ := Finite.exists_max fun β => ‖ι (s β)‖
  have close {B} (hB : ‖ι (s β)‖ * δ ≤ B) (N hN m) :=
    norm_le_iff_of_near ((dotProduct_near (by positivity) largest (h.value N hN m)).trans hB)
  have lt {B} (hB : 0 < B) (k : SupLE ι B (thetaForm Ω s)) : ‖ι (s β)‖ * δ < B := by
    nlinarith [mul_le_mul_of_nonneg_right (hC s B k β) hδ.le]
  rw [supLE_iff_forall_torsionPoint t.isPeriodMatrix H']
  refine ⟨fun k => ?_, fun k N hN m' => ?_⟩
  · have bound : SupLE ι (max 1 (‖ι (s β)‖ * δ)) (thetaForm Ω s) := (supLE_iff_forall_torsionPoint hΩ H).2 fun N hN m =>
      (close (le_max_right ..) N hN m).1 (le_max_of_le_left (by simpa only [smul_dotProduct] using! k N hN _))
    exact bound.mono (max_le le_rfl (le_of_lt (by simpa using lt (by positivity) bound)))
  · obtain ⟨m, hm⟩ := exists_label_eq h.regular hN m'
    obtain ⟨c, hc, eq⟩ := exists_unit_of_congr ι t.isPeriodMatrix hN hm
    rw [eq, map_mul, norm_mul, hc, one_mul, smul_dotProduct]
    exact (close (lt one_pos k).le N hN m).2 ((supLE_iff_forall_torsionPoint hΩ H).1 k N hN m)

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Nearby

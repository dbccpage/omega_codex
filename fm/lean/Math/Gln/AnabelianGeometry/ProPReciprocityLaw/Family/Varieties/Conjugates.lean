import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix
open Forms.Siegel.Galois (ofInt ofInt_map ofInt_mul residue cyclotomic toPadic countable_closure
  exists_common_denominator)

variable {g a b : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {A A' : Matrix (Fin a) (Fin a) ℂ}
  {B B' : Matrix (Fin b) (Fin b) ℂ} {σ : ℂ ≃+* ℂ} {l : ℕ} [Fact l.Prime]

theorem exists_isConjugate (h : IsPeriodMatrix Ω) (hσ : ∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ) :
    ∃ Ω', IsPeriodMatrix Ω' ∧ IsConjugate σ Ω Ω' :=
  let ⟨Ω', _, k, hu⟩ := Profinite.exists_congr_one h hσ
  ⟨Ω', k.target, hσ, Motives.Adelic.map_null k hu⟩

theorem exists_matrix_level (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω') :
    ∃ c : ℂ, ∀ N : ℕ, N ≠ 0 → ∃ U : Matrix (Fin (g + g)) (Fin (g + g)) ℤ,
      (∀ m : Fin (g + g) → ℤ,
        σ ∘ coord Ω (fun i => m i / N) = c • coord Ω' fun i => (U *ᵥ m) i / N) ∧
      ∀ ζ : ℂ, ζ ^ N = 1 → ∀ m m',
        σ ζ ^ (m ⬝ᵥ riemannForm ℤ g *ᵥ m') = ζ ^ (U *ᵥ m ⬝ᵥ riemannForm ℤ g *ᵥ U *ᵥ m') := by
  obtain ⟨u, hu⟩ := Profinite.exists_isMatrix h h' k
  obtain ⟨c, hc⟩ := k.2
  refine ⟨c, fun N hN => ?_⟩
  obtain ⟨U, hU, κ, hκ⟩ := hu.level N hN
  obtain rfl : c = κ := smul_left_injective ℂ (null_ne_zero h') <| hc.symm.trans <| by
    simpa [null, ← Pi.zero_def] using hκ 0
  refine ⟨U, hκ, fun ζ hζ m m' => ?_⟩
  lift N to ℕ+ using Nat.pos_of_ne_zero hN
  have cast (x y : Fin (g + g) → ℤ) : ((x ⬝ᵥ riemannForm ℤ g *ᵥ y : ℤ) : ZMod N) =
      (fun i => (x i : ZMod N)) ⬝ᵥ riemannForm (ZMod N) g *ᵥ fun i => (y i : ZMod N) := by
    simp [Profinite.riemannForm_eq_pairing, Motives.Adelic.toForms_intCast, Forms.Siegel.pairing]
  obtain ⟨t, ht⟩ : (N : ℤ) ∣ U *ᵥ m ⬝ᵥ riemannForm ℤ g *ᵥ U *ᵥ m' -
      (residue N (cyclotomic σ)).val * (m ⬝ᵥ riemannForm ℤ g *ᵥ m') := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_mul, cast, cast, Profinite.cast_mulVec,
      Profinite.cast_mulVec, ← Motives.Adelic.map_eq_of_congr hU (residue N),
      ← vecMul_transpose (u.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hu.multiplier]
    simp [smul_mulVec]
  rw [sub_eq_iff_eq_add.1 ht, zpow_add₀ (IsUnit.of_pow_eq_one hζ hN).ne_zero, _root_.zpow_mul,
    _root_.zpow_mul, zpow_natCast, zpow_natCast, hζ, _root_.one_zpow, one_mul,
    Profinite.map_eq_pow hN (residue N) σ hζ]

theorem exists_isTateMatrix (l : ℕ) [Fact l.Prime] (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsConjugate σ Ω Ω') : ∃ γ, IsTateMatrix (l := l) σ Ω Ω' γ :=
  let ⟨_, hu⟩ := Profinite.exists_isMatrix h h' k
  ⟨_, hu.isTateMatrix l⟩

theorem multiplier_of_isTateMatrix (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsConjugate σ Ω Ω') {γ} (hγ : IsTateMatrix (l := l) σ Ω Ω' γ) :
    γᵀ * riemannForm ℤ_[l] g * γ = (cyclotomicCharacter ℂ l σ : ℤ_[l]) • riemannForm ℤ_[l] g := by
  obtain ⟨u, hu⟩ := Profinite.exists_isMatrix h h' k
  rw [isTateMatrix_unique hl h h' hγ (hu.isTateMatrix l), hu.multiplier, Profinite.toPadic_cyclotomic]

def IsConjugateHom (σ : ℂ ≃+* ℂ) (A A' : Matrix (Fin a) (Fin a) ℂ) (B B' : Matrix (Fin b) (Fin b) ℂ)
    (φ φ' : Matrix (Fin (b + b)) (Fin (a + a)) ℤ) : Prop :=
  IsHom A' B' φ' ∧ ∀ (x : Fin (a + a) → ℚ) x', Carries σ A A' (fun i => x i) x' →
    Carries σ B B' (φ.map (Int.cast : ℤ → ℝ) *ᵥ fun i => x i) (φ'.map (Int.cast : ℤ → ℝ) *ᵥ x')

variable {φ φ' : Matrix (Fin (b + b)) (Fin (a + a)) ℤ}

namespace Profinite

theorem exists_lift {N : ℕ} (x : Fin a → ZMod N) : ∃ m : Fin a → ℤ, (fun i => (m i : ZMod N)) = x :=
  ZMod.intCast_surjective.comp_left x

theorem mulVec_eq_of_carries (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') {γ}
    (hγ : IsTateMatrix (l := l) σ Ω Ω' γ) {n m m'}
    (k : ∃ c : ℂ, σ ∘ torsionPoint Ω (l ^ n) m = c • torsionPoint Ω' (l ^ n) m') :
    (γ.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n))) = fun i => (m' i : ZMod (l ^ n)) := by
  obtain ⟨w, hw⟩ := exists_lift (γ.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n)))
  exact hw.symm.trans <| funext <| (torsionPoint_eq_smul_iff h'
    ((Fact.out : l.Prime).odd_of_ne_two hl).pow w m').1 (proportional_of_carries h (hγ n m w hw) k)

theorem IsMatrix.isConjugateHom {v u} (hv : IsMatrix σ A A' v) (hu : IsMatrix σ B B' u)
    (hφ' : IsHom A' B' φ') (H : u * ofInt AbelianUniformBounds.ProfiniteIntegerRing φ = ofInt AbelianUniformBounds.ProfiniteIntegerRing φ' * v) :
    IsConjugateHom σ A A' B B' φ φ' := by
  refine ⟨hφ', fun x x' => ?_⟩
  obtain ⟨N, m, hx⟩ : ∃ (N : ℕ+) (m : _), (fun i => (x i : ℝ)) = point N m := by
    obtain ⟨N, m, hN, rfl⟩ := exists_common_denominator x
    exact ⟨⟨4 * N, by omega⟩, m, funext fun i => show _ = m i / (((4 * N : ℕ) : ℝ) / 4) by simp⟩
  rw [hx, map_mulVec_point, hv.carries_iff N.ne_zero (residue N), hu.carries_iff N.ne_zero (residue N)]
  rintro ⟨m', rfl, hm⟩
  refine ⟨_, map_mulVec_point .., ?_⟩
  rw [cast_mulVec, cast_mulVec, hm, mulVec_mulVec, mulVec_mulVec, ← ofInt_map (residue N),
    ← Matrix.map_mul, ← H, Matrix.map_mul, ofInt_map]

theorem IsMatrix.rosati_mul_self {u} (hu : IsMatrix σ Ω Ω' u) : rosati u * u = cyclotomic σ • 1 := by
  have H : uᵀ * riemannForm _ g * u = cyclotomic σ • riemannForm AbelianUniformBounds.ProfiniteIntegerRing g := hu.multiplier (.id _)
  rw [← rosati_one, rosati, rosati, neg_mul, mul_assoc, mul_assoc, ← mul_assoc uᵀ, H, transpose_one,
    mul_one, Matrix.mul_smul, smul_neg]

theorem IsMatrix.trace_rosati {v u} {ψ ψ' : Matrix (Fin (b + b)) (Fin (a + a)) ℤ}
    (hv : IsMatrix σ A A' v) (hu : IsMatrix σ B B' u) (hφ : u * ofInt AbelianUniformBounds.ProfiniteIntegerRing φ = ofInt AbelianUniformBounds.ProfiniteIntegerRing φ' * v)
    (hψ : u * ofInt AbelianUniformBounds.ProfiniteIntegerRing ψ = ofInt AbelianUniformBounds.ProfiniteIntegerRing ψ' * v) : (rosati φ * ψ).trace = (rosati φ' * ψ').trace := by
  have inv : cyclotomic σ⁻¹ * cyclotomic σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hv' : v * cyclotomic σ⁻¹ • rosati v = 1 := mul_eq_one_comm.1 <| by
    rw [Matrix.smul_mul, hv.rosati_mul_self, smul_smul, inv, one_smul]
  have cast (φ ψ : Matrix (Fin (b + b)) (Fin (a + a)) ℤ) :
      (rosati (ofInt AbelianUniformBounds.ProfiniteIntegerRing φ) * ofInt AbelianUniformBounds.ProfiniteIntegerRing ψ).trace = ((rosati φ * ψ).trace : ℤ) := by
    rw [ofInt, ← rosati_map, ← ofInt, ← ofInt_mul]
    exact (Int.cast_sum ..).symm
  have H := congrArg₂ (fun X Y => (cyclotomic σ⁻¹ • (rosati X * Y)).trace) hφ hψ
  simp only [rosati_mul, Matrix.mul_assoc] at H
  rw [← Matrix.mul_assoc _ u, hu.rosati_mul_self, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    smul_smul, inv, one_smul, cast, ← Matrix.smul_mul, trace_mul_comm (_ • _), Matrix.mul_assoc,
    Matrix.mul_assoc, hv', Matrix.mul_one, cast] at H
  simpa only [map_intCast, Int.cast_inj] using congrArg (toPadic 2) H

end Profinite

theorem exists_isConjugateHom (hA : IsPeriodMatrix A) (hA' : IsPeriodMatrix A') (hB : IsPeriodMatrix B)
    (hB' : IsPeriodMatrix B') (kA : IsConjugate σ A A') (kB : IsConjugate σ B B') (hφ : IsHom A B φ) :
    ∃ φ', IsConjugateHom σ A A' B B' φ φ' := by
  obtain ⟨v, hv⟩ := Profinite.exists_isMatrix hA hA' kA
  obtain ⟨u, hu⟩ := Profinite.exists_isMatrix hB hB' kB
  obtain ⟨φ', hφ', H⟩ := hv.exists_hom hu hφ
  exact ⟨φ', hv.isConjugateHom hu hφ' H⟩

theorem IsConjugateHom.tate (k : IsConjugateHom σ A A' B B' φ φ') (hl : l ≠ 2) (hB : IsPeriodMatrix B)
    (hB' : IsPeriodMatrix B') {γ δ} (hγ : IsTateMatrix (l := l) σ A A' γ)
    (hδ : IsTateMatrix (l := l) σ B B' δ) :
    δ * φ.map (Int.cast : ℤ → ℤ_[l]) = φ'.map (Int.cast : ℤ → ℤ_[l]) * γ := by
  suffices H : ∀ n, (δ * ofInt ℤ_[l] φ).map (PadicInt.toZModPow n) =
      (ofInt ℤ_[l] φ' * γ).map (PadicInt.toZModPow n) from
    Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun n => congrFun₂ (H n) i j
  refine fun n => Matrix.ext_iff_mulVec.2 fun x => ?_
  obtain ⟨m, rfl⟩ := Profinite.exists_lift x
  obtain ⟨m', hm'⟩ := Profinite.exists_lift (γ.map (PadicInt.toZModPow n) *ᵥ fun i => (m i : ZMod (l ^ n)))
  rw [Matrix.map_mul, Matrix.map_mul, ofInt_map, ofInt_map, ← mulVec_mulVec, ← mulVec_mulVec, ← hm',
    ← Profinite.cast_mulVec, ← Profinite.cast_mulVec]
  refine Profinite.mulVec_eq_of_carries hl hB hB' hδ ?_
  have H := k.2 (fun i => 8 * m i / (l ^ n : ℕ)) fun i => 8 * m' i / (l ^ n : ℕ)
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] at H
  replace H := H (hγ n m m' hm')
  rwa [← Profinite.point_two_smul, ← Profinite.point_two_smul, Profinite.map_mulVec_point,
    Profinite.map_mulVec_point, mulVec_smul, mulVec_smul, Profinite.point_two_smul,
    Profinite.point_two_smul] at H

theorem isConjugateHom_self (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (kA : IsConjugate σ A A)
    (kB : IsConjugate σ B B) (hφ : IsHom A B φ) : IsConjugateHom σ A A B B φ φ := by
  obtain ⟨v, hv⟩ := Profinite.exists_isMatrix hA hA kA
  obtain ⟨u, hu⟩ := Profinite.exists_isMatrix hB hB kB
  refine hv.isConjugateHom hu hφ ?_
  induction hn : (rosati φ * φ).trace.toNat using Nat.strong_induction_on generalizing φ with | _ n ih
  obtain ⟨φ', hφ', H⟩ := hv.exists_hom hu hφ
  obtain ⟨ψ, rfl⟩ : ∃ ψ, φ' = φ + (4 : ℤ) • ψ := by
    obtain ⟨f⟩ : Nonempty (AbelianUniformBounds.ProfiniteIntegerRing →+* ZMod 4) := ⟨residue 4⟩
    have H := congrArg (Matrix.map · f) H
    simp only [Matrix.map_mul, hu.map_four kB, hv.map_four kA, ofInt_map, Matrix.one_mul,
      Matrix.mul_one] at H
    choose ψ hψ using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).1 (congrFun₂ H i j)
    exact ⟨.of ψ, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (hψ i j)⟩
  obtain rfl | h0 := eq_or_ne ψ 0
  · rwa [smul_zero, add_zero] at H
  have hψ : IsHom A B ψ :=
    isHom_of_smul four_ne_zero (by simpa only [add_sub_cancel_left] using isHom_sub hφ' hφ)
  have pos := trace_rosati_mul_pos hA hB hψ h0
  have nonneg (χ) (h : IsHom A B χ) : 0 ≤ (rosati χ * χ).trace :=
    (eq_or_ne χ 0).elim (fun h => by simp [h]) fun h0 => (trace_rosati_mul_pos hA hB h h0).le
  have h₁ := nonneg _ (isHom_add hφ hψ)
  have h₂ := hv.trace_rosati hu H H
  have h₃ (lt) := hv.trace_rosati hu H (ih _ lt hψ rfl)
  simp only [rosati_add, rosati_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    trace_add, trace_smul, smul_eq_mul] at h₁ h₂ h₃
  omega

theorem isAlgebraic_coord (h : IsPeriodMatrix Ω) (x y : Fin (g + g) → ℚ) (β β' : Quarter g) :
    IsAlgebraic (moduliField Ω) (coord Ω (fun i => x i) β / coord Ω (fun i => y i) β') := by
  have hK : Countable (moduliField Ω).toSubfield := by
    obtain ⟨T, hT⟩ := moduliField_fg Ω
    rw [← hT]
    exact countable_closure ((Set.countable_range _).union T.countable_toSet)
  refine (SiegelZilberPink.F.complexAutOfAlgIndependent_of SiegelZilberPink.F.complexAutExtension_holds _ hK).2.1 _ ((Set.countable_range
    fun z : (Fin (g + g) → ℚ) × (Fin (g + g) → ℚ) =>
      coord Ω (fun i => z.1 i) β / coord Ω (fun i => z.2 i) β').mono ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨c, hc⟩ := exists_matrix_level h h ((isConjugate_self_iff h).2 hσ)
  have H (x : Fin (g + g) → ℚ) :
      ∃ x' : Fin (g + g) → ℚ, σ ∘ coord Ω (fun i => x i) = c • coord Ω fun i => x' i := by
    obtain ⟨N, m, hN, rfl⟩ := exists_common_denominator x
    obtain ⟨U, hU, -⟩ := hc N hN.ne'
    exact ⟨fun i => (U *ᵥ m) i / N, by simpa using hU m⟩
  choose f hf using H
  refine ⟨(f x, f y), Eq.symm ?_⟩
  rw [map_div₀]
  exact (congrArg₂ _ (congrFun (hf x) β) (congrFun (hf y) β')).trans
    (mul_div_mul_left _ _ (Profinite.factor_ne_zero h (hf x)))

theorem isAlgebraic_theta (h : IsPeriodMatrix Ω) (x y : Fin (g + g) → ℚ) :
    IsAlgebraic (moduliField Ω) (theta Ω (fun i => x i) / theta Ω fun i => y i) := by
  simpa only [Profinite.coord_apply_zero] using isAlgebraic_coord h x y 0 0

theorem isAlgebraic_torsionPoint (h : IsPeriodMatrix Ω) (N : ℕ) (m : Fin (g + g) → ℤ) (β β' : Quarter g) :
    IsAlgebraic (moduliField Ω) (torsionPoint Ω N m β / torsionPoint Ω N m β') := by
  simpa [torsionPoint] using isAlgebraic_coord h (fun i => 8 * m i / N) (fun i => 8 * m i / N) β β'

theorem Profinite.carries_congr (h : IsPeriodMatrix Ω) {σ' : ℂ ≃+* ℂ} {x x'} (k : Carries σ Ω Ω' x x')
    (H : ∀ β β', σ' (coord Ω x β / coord Ω x β') = σ (coord Ω x β / coord Ω x β')) :
    Carries σ' Ω Ω' x x' := by
  obtain ⟨c, hc⟩ := k
  obtain ⟨β', h0⟩ := Function.ne_iff.1 (coord_ne_zero h x)
  refine ⟨σ' (coord Ω x β') / σ (coord Ω x β') * c, funext fun β => ?_⟩
  specialize H β β'
  rw [map_div₀, map_div₀, div_eq_iff ((map_ne_zero σ').2 h0)] at H
  rw [mul_smul, ← hc]
  exact H.trans (div_mul_comm ..)

theorem isTateMatrix_congr (h : IsPeriodMatrix Ω) {σ' : ℂ ≃+* ℂ}
    (hσ : ∀ z, IsAlgebraic (moduliField Ω) z → σ' z = σ z) {γ} (k : IsTateMatrix (l := l) σ Ω Ω' γ) :
    IsTateMatrix σ' Ω Ω' γ := fun n m m' hm =>
  Profinite.carries_congr h (k n m m' hm) fun β β' => hσ _ (isAlgebraic_torsionPoint h _ m β β')

theorem exists_finset_tate (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (n : ℕ) :
    ∃ T : Finset ℂ, (∀ z ∈ T, IsAlgebraic (moduliField Ω) z) ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ T, σ z = z) →
      IsConjugate σ Ω Ω ∧ ∀ γ, IsTateMatrix (l := l) σ Ω Ω γ → γ.map (PadicInt.toZModPow n) = 1 := by
  classical
  obtain ⟨T, hT⟩ := moduliField_fg Ω
  choose m hm using Profinite.exists_lift (a := g + g) (N := l ^ n)
  refine ⟨T ∪ Finset.univ.image fun s : (Fin (g + g) → ZMod (l ^ n)) × Quarter g × Quarter g =>
    torsionPoint Ω (l ^ n) (m s.1) s.2.1 / torsionPoint Ω (l ^ n) (m s.1) s.2.2, ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ, true_implies]
  refine ⟨⟨fun z hz => isAlgebraic_algebraMap (⟨z, hT ▸ IntermediateField.subset_adjoin ℚ _ hz⟩ :
    moduliField Ω), fun _ => isAlgebraic_torsionPoint h ..⟩, fun σ hσ => ⟨?_, fun γ hγ => ?_⟩⟩
  · rw [isConjugate_self_iff h, ← hT]
    refine fun z hz => RingHom.eqOn_field_closure (f := σ.toRingHom) (g := .id ℂ) ?_ hz
    rintro z (⟨q, rfl⟩ | hz)
    exacts [by simp, hσ.1 z hz]
  · refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [one_mulVec, ← hm x]
    exact Profinite.mulVec_eq_of_carries hl h h hγ <|
      Profinite.carries_congr (σ := 1) h ⟨1, (one_smul ..).symm⟩ fun β β' => @hσ.2 (x, β, β')

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties

import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.AdditionFormula
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.RiemannProductFormula
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.Support
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.Sheets
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.Torus
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.LinearParameters
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalPropertiesProofs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix
open Motives.Subvarieties (complexStructure complexStructure_injOn isHom_iff riemannForm_mul_self)

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

section imported
open MumfordTateTateForms.LG.LevelRing

private theorem x0_eq_coord (β : Quarter g) (x : Fin (g + g) → ℝ) : MumfordTateTateForms.X0 Ω β x = coord Ω x β := by
  refine congrArg (Complex.exp · * theta Ω (x + MumfordTateTateForms.ch β)) ?_
  change _ = _ * (MumfordTateTateForms.RealAlternatingForm (MumfordTateTateForms.ch β) x : ℂ)
  push_cast
  ring

private theorem thetaCoordinate_eq_coord : Xv Ω = coord Ω := funext₂ fun x β => x0_eq_coord β x

private theorem thetaNull_eq_null : nul Ω = null Ω := by
  ext β
  simp only [null, coord, mulVec_zero, dotProduct_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, zero_add]
  rfl

private theorem supRow : SupRow := supRow_of stk rieRow_of

private theorem thetaNull_determines_torus : TorStmt := torStmt_of stk rieRow_of supRow
  (torusRow_of stk rieRow_of supRow (halfRow_of stk supRow) parRow_of (shtRow_of parRow_of))

end imported

theorem coord_ne_zero (h : IsPeriodMatrix Ω) (x : Fin (g + g) → ℝ) : coord Ω x ≠ 0 := fun h0 => by
  obtain ⟨δ, hδ⟩ := (supRow g Ω h x).1 0
  exact hδ (by rw [thetaCoordinate_eq_coord, h0]; rfl)

theorem null_ne_zero (h : IsPeriodMatrix Ω) : null Ω ≠ 0 := coord_ne_zero h 0

theorem coord_eq_smul_iff (h : IsPeriodMatrix Ω) (x y : Fin (g + g) → ℝ) :
    (∃ c : ℂ, coord Ω x = c • coord Ω y) ↔ ∃ m : Fin (g + g) → ℤ, ∀ i, x i - y i = 4 * m i := by
  rw [← thetaCoordinate_eq_coord, (supRow g Ω h x).2 y]
  simp [funext_iff, MumfordTateTateForms.zr]

theorem torsionPoint_congr (h : IsPeriodMatrix Ω) {N : ℕ} {m m' : Fin (g + g) → ℤ}
    (e : ∀ i, (m i : ZMod N) = m' i) : ∃ c : ℂ, torsionPoint Ω N m = c • torsionPoint Ω N m' := by
  obtain rfl | h0 := eq_or_ne N 0
  · exact ⟨1, by simp [torsionPoint]⟩
  choose k hk using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (e i).symm
  refine (coord_eq_smul_iff h _ _).2 ⟨fun i => 2 * k i, fun i => ?_⟩
  rw [sub_eq_iff_eq_add.1 (hk i)]
  push_cast
  field_simp
  ring

theorem torsionPoint_eq_smul_iff (h : IsPeriodMatrix Ω) {N : ℕ} (hN : Odd N) (m m' : Fin (g + g) → ℤ) :
    (∃ c : ℂ, torsionPoint Ω N m = c • torsionPoint Ω N m') ↔ ∀ i, (m i : ZMod N) = m' i := by
  refine ⟨fun H i => ?_, torsionPoint_congr h⟩
  obtain ⟨k, hk⟩ := (coord_eq_smul_iff h _ _).1 H
  have h0 : (N : ℝ) ≠ 0 := mod_cast hN.pos.ne'
  have e : (2 * (m i - m' i) : ℝ) = N * k i := by
    have := hk i
    field_simp at this
    linarith
  refine ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_).symm
  exact (Nat.isCoprime_iff_coprime.2 hN.coprime_two_right).dvd_of_dvd_mul_left ⟨k i, mod_cast e⟩

theorem exists_of_null_eq (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') {c : ℂ}
    (hc : null Ω' = c • null Ω) : ∃ U : Matrix (Fin (g + g)) (Fin (g + g)) ℤ,
      Uᵀ * riemannForm ℤ g * U = riemannForm ℤ g ∧ IsHom Ω' Ω U ∧
        ∀ x, coord Ω' x = c • coord Ω (U.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  obtain ⟨U, A, hU, hA, hx⟩ := thetaNull_determines_torus g Ω Ω' c h h' (by rwa [thetaNull_eq_null, thetaNull_eq_null])
  have : MumfordTateTateForms.qr (MumfordTateTateForms.zq U) = U.map Int.cast := by ext; simp [MumfordTateTateForms.qr, MumfordTateTateForms.zq]
  exact ⟨U, hU, ⟨A, hA⟩, fun x => funext fun β => by simpa [x0_eq_coord, this] using hx β x⟩

theorem rosati_mul_self_of_symplectic {R : Type} [CommRing R] {U : Matrix (Fin (g + g)) (Fin (g + g)) R}
    (hU : Uᵀ * riemannForm R g * U = riemannForm R g) : rosati U * U = 1 := by
  rw [rosati, neg_mul, mul_assoc _ Uᵀ, mul_assoc, hU, riemannForm_mul_self, neg_neg]

theorem countable_null_eq (h : IsPeriodMatrix Ω) :
    {Ω' | IsPeriodMatrix Ω' ∧ ∃ c : ℂ, null Ω' = c • null Ω}.Countable := by
  have : Countable (Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine Set.MapsTo.countable_of_injOn ?_ (complexStructure_injOn.mono fun _ k => k.1)
    (Set.countable_range fun U : Matrix (Fin (g + g)) (Fin (g + g)) ℤ =>
      (rosati U).map (Int.cast : ℤ → ℝ) * (complexStructure Ω * U.map (Int.cast : ℤ → ℝ)))
  rintro Ω' ⟨h', c, hc⟩
  obtain ⟨U, hU, hom, -⟩ := exists_of_null_eq h h' hc
  refine ⟨U, ?_⟩
  dsimp only
  rw [← (isHom_iff h' h).1 hom, ← mul_assoc, ← Motives.Subvarieties.intCast_mul,
    rosati_mul_self_of_symplectic hU]
  simp

variable {σ σ' : ℂ ≃+* ℂ} {Ω'' : Matrix (Fin g) (Fin g) ℂ}

section projective
variable {κ : Type} {u v w : κ → ℂ}

theorem ne_zero_of_comp_eq_smul (hu : u ≠ 0) {c : ℂ} (h : σ ∘ u = c • v) : c ≠ 0 := fun h0 =>
  hu (funext fun i => by simpa [h0] using congrFun h i)

theorem proportional_mul (h' : ∃ c : ℂ, σ' ∘ v = c • w) (h : ∃ c : ℂ, σ ∘ u = c • v) :
    ∃ c : ℂ, ⇑(σ' * σ) ∘ u = c • w := by
  simp only [funext_iff, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at *
  obtain ⟨⟨c, hc⟩, d, hd⟩ := And.intro h h'
  exact ⟨σ' c * d, fun i => show σ' (σ _) = _ by rw [hc, map_mul, hd, mul_assoc]⟩

theorem proportional_inv (hu : u ≠ 0) (h : ∃ c : ℂ, σ ∘ u = c • v) : ∃ c : ℂ, ⇑σ⁻¹ ∘ v = c • u := by
  obtain ⟨c, hc⟩ := h
  refine ⟨σ.symm c⁻¹, funext fun i => σ.symm_apply_eq.2 ?_⟩
  simp [show σ (u i) = c * v i from congrFun hc i, ne_zero_of_comp_eq_smul hu hc]

theorem map_ratio (hu : u ≠ 0) (h : ∃ c : ℂ, σ ∘ u = c • v) (i j : κ) : σ (u i / u j) = v i / v j := by
  obtain ⟨c, hc⟩ := h
  have e (i) : σ (u i) = c * v i := congrFun hc i
  rw [map_div₀, e, e, mul_div_mul_left _ _ (ne_zero_of_comp_eq_smul hu hc)]

theorem proportional_of_map_ratio (hu : u ≠ 0) (h : ∀ i j, σ (u i / u j) = v i / v j) :
    ∃ c : ℂ, σ ∘ u = c • v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  refine ⟨σ (u j) / v j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h, ← map_mul, div_mul_cancel₀ _ hj]
  rfl

end projective

theorem ratio_mem_moduliField (Ω : Matrix (Fin g) (Fin g) ℂ) (β β' : Quarter g) :
    null Ω β / null Ω β' ∈ moduliField Ω := IntermediateField.subset_adjoin _ _ (.inr ⟨β, β', rfl⟩)

def Carries (σ : ℂ ≃+* ℂ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ) (x x' : Fin (g + g) → ℝ) : Prop :=
  ∃ c : ℂ, σ ∘ coord Ω x = c • coord Ω' x'

theorem isConjugate_one (Ω : Matrix (Fin g) (Fin g) ℂ) : IsConjugate 1 Ω Ω :=
  ⟨fun _ _ => rfl, 1, (one_smul _ _).symm⟩

theorem isConjugate_mul (k' : IsConjugate σ' Ω' Ω'') (k : IsConjugate σ Ω Ω') :
    IsConjugate (σ' * σ) Ω Ω'' :=
  ⟨fun ζ hζ => (congrArg σ' (k.1 ζ hζ)).trans (k'.1 ζ hζ), proportional_mul k'.2 k.2⟩

theorem isConjugate_inv (h : IsPeriodMatrix Ω) (k : IsConjugate σ Ω Ω') : IsConjugate σ⁻¹ Ω' Ω :=
  ⟨fun ζ hζ => σ.symm_apply_eq.2 (k.1 ζ hζ).symm, proportional_inv (null_ne_zero h) k.2⟩

theorem isConjugate_self_iff (h : IsPeriodMatrix Ω) :
    IsConjugate σ Ω Ω ↔ ∀ z ∈ moduliField Ω, σ z = z := by
  constructor
  · refine fun k z hz => RingHom.eqOn_field_closure (f := (σ : ℂ →+* ℂ)) (g := .id ℂ) ?_ hz
    rintro x (⟨q, rfl⟩ | hx | ⟨β, β', rfl⟩)
    exacts [by simp, k.1 x hx, map_ratio (null_ne_zero h) k.2 β β']
  · exact fun H => ⟨fun ζ hζ => H ζ (IntermediateField.subset_adjoin _ _ (.inl hζ)),
      proportional_of_map_ratio (null_ne_zero h) fun β β' => H _ (ratio_mem_moduliField Ω β β')⟩

theorem image_moduliField (h : IsPeriodMatrix Ω) (k : IsConjugate σ Ω Ω') :
    σ '' moduliField Ω = moduliField Ω' := by
  refine (congrArg SetLike.coe (IntermediateField.adjoin_map ℚ _ (σ : ℂ →+* ℂ).toRatAlgHom)).trans ?_
  rw [Set.image_union, moduliField]
  congr 3
  · exact Set.EqOn.image_eq_self k.1
  · ext x
    constructor
    · rintro ⟨_, ⟨β, β', rfl⟩, rfl⟩
      exact ⟨β, β', map_ratio (null_ne_zero h) k.2 β β'⟩
    · rintro ⟨β, β', rfl⟩
      exact ⟨_, ⟨β, β', rfl⟩, map_ratio (null_ne_zero h) k.2 β β'⟩

theorem moduliField_fg (Ω : Matrix (Fin g) (Fin g) ℂ) : (moduliField Ω).FG := by
  refine IntermediateField.fg_adjoin_of_finite (.union ?_ ?_)
  · exact (Polynomial.nthRootsFinset 32 (1 : ℂ)).finite_toSet.subset fun ζ hζ =>
      (Polynomial.mem_nthRootsFinset (by norm_num) _).2 hζ
  · exact (Set.finite_range fun s : Quarter g × Quarter g => null Ω s.1 / null Ω s.2).subset
      fun _ ⟨β, β', e⟩ => ⟨(β, β'), e.symm⟩

variable {l : ℕ} [Fact l.Prime] {γ γ' : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[l]}

theorem exists_intCast_eq {κ : Type} {N : ℕ} (v : κ → ZMod N) :
    ∃ m : κ → ℤ, (fun i => (m i : ZMod N)) = v := ZMod.intCast_surjective.comp_left v

theorem map_torsionPoint_iff (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsTateMatrix σ Ω Ω' γ) (a : ℕ) (m m' : Fin (g + g) → ℤ) :
    (∃ c : ℂ, σ ∘ torsionPoint Ω (l ^ a) m = c • torsionPoint Ω' (l ^ a) m') ↔
      (fun i => (m' i : ZMod (l ^ a))) =
        γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)) := by
  refine ⟨fun H => ?_, k a m m'⟩
  obtain ⟨n, e⟩ := exists_intCast_eq (γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)))
  have := proportional_mul (k a m n e) (proportional_inv (coord_ne_zero h _) H)
  rw [mul_inv_cancel] at this
  exact e ▸ funext ((torsionPoint_eq_smul_iff h' ((Fact.out : l.Prime).odd_of_ne_two hl).pow _ _).1 this)

theorem isTateMatrix_unique (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsTateMatrix σ Ω Ω' γ) (k' : IsTateMatrix σ Ω Ω' γ') : γ = γ' := by
  suffices ∀ a, γ.map (PadicInt.toZModPow a) = γ'.map (PadicInt.toZModPow a) from
    Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun a => congrFun₂ (this a) i j
  refine fun a => mulVec_injective (funext fun v => ?_)
  obtain ⟨m, rfl⟩ := exists_intCast_eq v
  obtain ⟨m', e⟩ := exists_intCast_eq (γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)))
  exact e.symm.trans ((map_torsionPoint_iff hl h h' k' a m m').1 (k a m m' e))

theorem isTateMatrix_one (h : IsPeriodMatrix Ω) : IsTateMatrix (l := l) 1 Ω Ω 1 := fun a m m' e => by
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at e
  exact torsionPoint_congr h (congrFun e.symm)

theorem isTateMatrix_mul (k' : IsTateMatrix σ' Ω' Ω'' γ') (k : IsTateMatrix σ Ω Ω' γ) :
    IsTateMatrix (σ' * σ) Ω Ω'' (γ' * γ) := fun a m m'' e => by
  obtain ⟨m', e'⟩ := exists_intCast_eq (γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)))
  rw [Matrix.map_mul, ← mulVec_mulVec, ← e'] at e
  exact proportional_mul (k' a m' m'' e) (k a m m' e')

theorem isUnit_of_isTateMatrix (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsTateMatrix σ Ω Ω' γ) : IsUnit γ := by
  have hp : l.Prime := Fact.out
  have : Fact (l ^ 1).Prime := ⟨by rwa [pow_one]⟩
  have : IsUnit (γ.map (PadicInt.toZModPow 1)) := by
    refine mulVec_injective_iff_isUnit.1 fun v w e => ?_
    obtain ⟨m, rfl⟩ := exists_intCast_eq v
    obtain ⟨n, rfl⟩ := exists_intCast_eq w
    obtain ⟨m', e'⟩ := exists_intCast_eq (γ.map (PadicInt.toZModPow 1) *ᵥ fun i => (m i : ZMod (l ^ 1)))
    have := proportional_mul (proportional_inv (coord_ne_zero h _) (k 1 n m' (e'.trans e))) (k 1 m m' e')
    rw [inv_mul_cancel] at this
    exact funext ((torsionPoint_eq_smul_iff h (hp.odd_of_ne_two hl).pow m n).1 this)
  rw [isUnit_iff_isUnit_det] at this ⊢
  have local_hom := IsLocalHom.of_surjective (PadicInt.toZModPow (p := l) 1) (ZMod.ringHom_surjective _)
  exact local_hom.map_nonunit _ (by rwa [RingHom.map_det])

theorem isTateMatrix_inv (hl : l ≠ 2) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsTateMatrix σ Ω Ω' γ) : IsTateMatrix σ⁻¹ Ω' Ω γ⁻¹ := fun a m' m e => by
  refine proportional_inv (coord_ne_zero h _) (k a m m' ?_)
  rw [e, mulVec_mulVec, ← Matrix.map_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_of_isTateMatrix hl h h' k)),
    Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties

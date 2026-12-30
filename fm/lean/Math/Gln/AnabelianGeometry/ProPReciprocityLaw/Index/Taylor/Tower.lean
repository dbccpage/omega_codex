import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Arcs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor

variable {𝔉 : MumfordTateTateForms.LG.Families}
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Bound.Nearby

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p N : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {io : ℂ →+* ℂ_[p]} {z : Fin n → ℂ} {x x' : Fin n → ℂ_[p]} {X : Tow Φ K N}

def generators (Φ : Raw K₀ n g) : Set (BaseFunction Φ) :=
  insert (fun τ : Φ.T => Φ.a τ) (insert (bd Φ)⁻¹ (Set.range (yy Φ)))

theorem finite_generators (Φ : Raw K₀ n g) : (generators Φ).Finite :=
  ((Set.finite_range _).insert _).insert _

theorem generators_subset : generators Φ ⊆ RegK Φ K := by
  rintro _ (rfl | rfl | ⟨i, rfl⟩)
  exacts [a_mem, inv_mem_regularFunctions, pol_le (coordinate_mem_polynomialSubring i)]

theorem mem_of_generators (B : Subring X.S) (hc : ∀ c hc, ⟨cst Φ c, hc⟩ ∈ B)
    (hg : ∀ f : X.S, f.1 ∈ generators Φ → f ∈ B) {f : X.S} (hf : f.1 ∈ RegK Φ K) : f ∈ B := by
  have hc {c} (h : cst Φ c ∈ RegK Φ K) : cst Φ c ∈ B.map X.S.subtype := ⟨_, hc c (X.le h), rfl⟩
  have hg {f} (h : f ∈ generators Φ) : f ∈ B.map X.S.subtype :=
    ⟨⟨f, X.le (generators_subset h)⟩, hg _ h, rfl⟩
  exact (mem_map_sub f).1 (reg_le (pol_ind (fun _ h => hc (pol_le (cst_pol h)))
    fun i => hg (.inr (.inr ⟨i, rfl⟩))) (hg (.inl rfl)) (hg (.inr (.inl rfl))) (hc bi_mem) hf)

theorem isIntegral_map (φ : X.S →+* ℂ) (B : Subring ℂ) (hB : ∀ f : X.S, f.1 ∈ RegK Φ K → φ f ∈ B)
    (f : X.S) : IsIntegral B (φ f) := by
  let := (Subring.inclusion X.le).toAlgebra
  have hf : IsIntegral (RegK Φ K) f :=
    RingHom.IsIntegralElem.of_map (g := X.S.subtype) Subtype.val_injective (X.int _ f.2)
  exact hf.map_of_comp_eq ((φ.comp (Subring.inclusion X.le)).codRestrict B fun f => hB _ f.2) φ rfl

theorem isAlgebraic_map (h : Std Φ K l) (φ : X.S →+* ℂ) (E : IntermediateField ℚ ℂ)
    (hE : ∀ i, φ (X.y i) ∈ E) (f : X.S) : IsAlgebraic E (φ f) := by
  have hS : Pol Φ K ≤ X.S := pol_le.trans X.le
  let := (MvPolynomial.eval₂Hom (Int.castRingHom X.S) (coordinates hS)).toAlgebra
  have key (f : X.S) (hf : IsIntegral (Pol Φ K) f.1) : IsAlgebraic E (φ f) :=
    (IsIntegral.map_of_comp_eq (MvPolynomial.eval₂Hom (Int.castRingHom E) fun i => ⟨_, hE i⟩) φ
      (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by
        simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, MvPolynomial.eval₂Hom_X']; rfl)
      (isIntegralElem_coordinates hS hf)).isAlgebraic
  obtain ⟨s, hs⟩ := int_clear h (X.int _ f.2)
  refine .of_mul (((isUnit_discriminant h X).map φ).pow s).mem_nonZeroDivisors
    ((key _ (isIntegral_algebraMap (x := (⟨_, bd_mem h⟩ : Pol Φ K)))).pow s) ?_
  rw [← map_pow, ← map_mul]
  exact key _ hs

theorem isAlgebraic_of_cst_mem (h : Std Φ K l) (hz : z ∈ Φ.T) [FiniteDimensional ℚ (Φ.fld z)] {c : ℂ}
    (hc : cst Φ c ∈ X.S) : IsAlgebraic ℚ c :=
  (isAlgebraic_map h ((Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩).comp X.S.subtype) (Φ.fld z)
    (fun i => le_sup_right (α := IntermediateField ℚ ℂ)
      (IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩))) ⟨_, hc⟩).restrictScalars ℚ

theorem value_val (h : Std Φ K l) (hz : z ∈ Φ.T) [FiniteDimensional ℚ (Φ.fld z)] (hg : Φ.Good io z)
    (sheet : Φ.OnEtaleSheet io z)
    (hx : Φ.Near io z x) (hx' : ∀ i, ‖x' i - x i‖ < 1) (T : Arc p) (hT : ∀ i, T.value (x i) = x' i)
    (hint : ∀ f ∈ generators Φ, T.series (Φ.val io z x (MumfordTateTateForms.LG.ext Φ f)) ∈ IntS p 1) (f : X.S) :
    T.value (Φ.val io z x (MumfordTateTateForms.LG.ext Φ f)) = Φ.val io z x' (MumfordTateTateForms.LG.ext Φ f) := by
  have hnear : Φ.Near io z x' := fun i => near_trans (hx' i) (hx i)
  obtain ⟨φ, hφ⟩ := val_hom h X io hz hg hx
  obtain ⟨φ', hφ'⟩ := val_hom h X io hz hg hnear
  have free {x} (hx : Φ.Near io z x) {φ : X.S →+* ℂ_[p]}
      (hφ : ∀ f, φ f = Φ.val io z x (MumfordTateTateForms.LG.ext Φ f) ∧ ‖φ f‖ ≤ 1) :=
    X.sep_sheet φ (fun f => (hφ f).2) (sheet.imp_right fun small => by
      have near := ev_near hx (reg_ser h io ⟨z, hz⟩ hg a_mem)
      rw [MvPowerSeries.constantCoeff_map, MumfordTateTateForms.LG.ser_const h.fam] at near
      rw [(hφ _).1, ← sub_zero (Φ.val _ _ _ _)]
      exact near_trans near (by rwa [sub_zero]))
  have halg c (hc : cst Φ c ∈ X.S) : IsAlgebraic ℚ (φ ⟨_, hc⟩) := by
    rw [(hφ _).1, val_cst h.fam io hz]
    exact (isAlgebraic_of_cst_mem h hz hc).algHom io.toRatAlgHom
  have h0 f : MvPowerSeries.constantCoeff (T.series.comp φ f) = φ f := T.constantCoeff_series _
  have hI : ∀ f, T.series.comp φ f ∈ IntS p 1 := by
    refine gal_int X.G _ (fun f => (h0 f).symm ▸ (hφ f).2) (fun f hf => ?_)
      (by simpa only [h0] using free hx hφ)
    refine mem_of_generators ((IntS p 1).comap (T.series.comp φ)) (fun c hc => ?_) (fun f hf => ?_)
      ((X.fixed f).1 hf) <;> rw [Subring.mem_comap, RingHom.comp_apply]
    · rw [T.series_of_isAlgebraic (halg c hc)]
      exact C_mem_integralSeries (hφ _).2
    · rw [(hφ f).1]
      exact hint f hf
  let ψ := (evHom norm_endpoint_lt).comp ((T.series.comp φ).codRestrict _ hI)
  have hψ f : T.value (φ f) = ψ f := T.value_eq (polynomialGrowth_of_mem_integralSeries (hI f))
  rw [← (hφ f).1, ← (hφ' f).1, hψ]
  refine RingHom.congr_fun (X.hom_uniq_of φ' h (fun f => (hφ' f).2) (free hnear hφ') ψ (fun f => ?_) (fun c hc => ?_)
    fun i => ?_) f
  · refine near_trans (ev_near norm_endpoint_lt (hI f)) ?_
    rw [RingHom.codRestrict_apply, h0, norm_sub_rev, (hφ f).1, (hφ' f).1]
    exact (norm_val_sub_le h hz hg hx hnear (norm_nonneg _) (norm_le_pi_norm (x' - x)) f).trans_lt
      ((pi_norm_lt_iff one_pos).2 hx')
  · rw [← hψ, T.value_of_isAlgebraic (halg c hc), (hφ _).1, (hφ' _).1, val_cst h.fam io hz,
      val_cst h.fam io hz]
  · rw [← hψ, (hφ _).1, (hφ' _).1, Tow.y, value_extendZero_coordinate h.fam io hz, value_extendZero_coordinate h.fam io hz, hT]

end MainClauses.AnabelianReciprocity.ProP.Index.Taylor

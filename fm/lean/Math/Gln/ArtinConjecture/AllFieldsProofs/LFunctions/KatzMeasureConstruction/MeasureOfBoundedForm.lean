import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.MeasureOfBoundedForm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.MeasureOfBoundedForm
open ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem norm_char_le (χ : G →* ℂ_[p]ˣ) (hχ : Cont χ) (g : G) : ‖(χ g : ℂ_[p])‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_norm.comp hχ)).bddAbove
  refine le_of_not_gt fun h => ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C h
  have h1 := hC ⟨g ^ k, rfl⟩
  simp only [Function.comp_apply, map_pow, Units.val_pow_eq_pow_val, norm_pow] at h1
  linarith

omit [CompactSpace G] in
theorem cont_factor (U : OpenSubgroup G) (h : G ⧸ U.toSubgroup → ℂ_[p]) : Continuous fun g : G => h g := by
  haveI : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  exact (continuous_of_discreteTopology (f := h)).comp continuous_quot_mk

variable (m : (G → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])

def coef (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) : ℂ_[p] := m fun g => if (g : G ⧸ U.toSubgroup) = q then 1 else 0

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem apply_factor (U : OpenSubgroup G) [Fintype (G ⧸ U.toSubgroup)] (h : G ⧸ U.toSubgroup → ℂ_[p]) :
    m (fun g => h g) = ∑ q, coef m U q * h q := by
  have e : (fun g : G => h g) = ∑ q, h q • fun g : G => if (g : G ⧸ U.toSubgroup) = q then (1 : ℂ_[p]) else 0 := by
    funext g
    simp [Finset.sum_apply, eq_comm]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

theorem coef_mem (hW : ∀ f : G → ℂ_[p], Continuous f → (∀ x, f x ∈ ArtinSoluble.Z.K.Witt p) → m f ∈ ArtinSoluble.Z.K.Witt p)
    (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) : coef m U q ∈ ArtinSoluble.Z.K.Witt p := by
  refine hW _ (cont_factor U fun x => if x = q then 1 else 0) fun x => ?_
  split
  · exact one_mem _
  · exact zero_mem _

variable (hW : ∀ f : G → ℂ_[p], Continuous f → (∀ x, f x ∈ ArtinSoluble.Z.K.Witt p) → m f ∈ ArtinSoluble.Z.K.Witt p)

instance finQuot (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) :=
  haveI := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  Fintype.ofFinite _

def level (U : OpenSubgroup G) : ArtinSoluble.Iwasawa.Level (ArtinSoluble.Z.K.Witt p) U :=
  ∑ q, MonoidAlgebra.single q ⟨coef m U q, coef_mem m hW U q⟩

theorem coeff_level (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) :
    (((level m hW U).coeff q : ArtinSoluble.Z.K.Witt p) : ℂ_[p]) = coef m U q := by
  simp [level, Finsupp.single_apply]

theorem transition_level (U V : OpenSubgroup G) (h : U ≤ V) :
    ArtinSoluble.Iwasawa.transition (ArtinSoluble.Z.K.Witt p) h (level m hW U) = level m hW V := by
  ext r
  rw [coeff_level]
  simp only [level, map_sum]
  simp only [ArtinSoluble.Iwasawa.transition, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  have e : coef m V r = ∑ q, coef m U q *
      (if QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h q = r then (1 : ℂ_[p]) else 0) := by
    rw [← apply_factor m U]
    exact congrArg m (funext fun g => rfl)
  rw [e]
  simp [Finsupp.single_apply, mul_ite, apply_ite Subtype.val]

def theta : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G := ArtinSoluble.Iwasawa.mk (level m hW) (transition_level m hW)

theorem sum_theta (U : OpenSubgroup G) (h : G ⧸ U.toSubgroup → ℂ_[p]) :
    ((ArtinSoluble.Iwasawa.proj U (theta m hW)).coeff.sum fun q a => (a : ℂ_[p]) * h q) = m fun g => h g := by
  rw [apply_factor m U, Finsupp.sum_fintype _ _ (fun q => by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [theta, ArtinSoluble.Iwasawa.proj_mk, coeff_level]

theorem hasVal_theta (hb : ∀ f : G → ℂ_[p], Continuous f → ∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖m f‖ ≤ r)
    (χ : G →* ℂ_[p]ˣ) (hχ : Cont χ) : HasVal (theta m hW) χ (m fun g => (χ g : ℂ_[p])) := by
  intro n U hU
  rw [sum_theta m hW U fun q => (χ q.out : ℂ_[p]), ← map_sub]
  refine hb _ ((cont_factor U fun q => (χ q.out : ℂ_[p])).sub hχ) _ fun x => ?_
  simp only [Pi.sub_apply]
  have hu : ((x : G ⧸ U.toSubgroup).out)⁻¹ * x ∈ U :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : G ⧸ U.toSubgroup))
  set y := (x : G ⧸ U.toSubgroup).out
  have e : (χ x : ℂ_[p]) = (χ y : ℂ_[p]) * (χ (y⁻¹ * x) : ℂ_[p]) := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  rw [norm_sub_rev, e, show (χ y : ℂ_[p]) * (χ (y⁻¹ * x) : ℂ_[p]) - χ y = χ y * (χ (y⁻¹ * x) - 1) by ring, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_char_le χ hχ y)).trans (hU _ hu)

variable [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_small (χ : G →* ℂ_[p]ˣ) (hχ : Cont χ) (n : ℕ) :
    ∃ U : OpenSubgroup G, ∀ g ∈ U, ‖(χ g : ℂ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have hp : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out (p := p.Prime)).pos)) n
  have ho : IsOpen {g : G | ‖(χ g : ℂ_[p]) - 1‖ < (p : ℝ)⁻¹ ^ n} :=
    isOpen_lt (continuous_norm.comp (hχ.sub continuous_const)) continuous_const
  have h1 : (1 : G) ∈ {g : G | ‖(χ g : ℂ_[p]) - 1‖ < (p : ℝ)⁻¹ ^ n} := by simpa using hp
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨N.toOpenSubgroup, fun g hg => le_of_lt (hN hg)⟩

omit hW in
theorem hasVal_unique (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (χ : G →* ℂ_[p]ˣ) (hχ : Cont χ) {v w : ℂ_[p]}
    (hv : HasVal θ χ v) (hw : HasVal θ χ w) : v = w := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have ht : Tendsto (fun n : ℕ => 2 * (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hp)).const_mul 2
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ht fun n => ?_))
  obtain ⟨U, hU⟩ := exists_small χ hχ n
  rw [two_mul, ← dist_eq_norm]
  have a := hv n U hU
  have b := hw n U hU
  rw [← dist_eq_norm] at a b
  exact (dist_triangle_left v w _).trans (add_le_add a b)

end ArtinAllFieldsLemmas.MeasureOfBoundedForm

open ArtinAllFieldsProofs.Z in
theorem ArtinAllFieldsProofs.Z.X.headMeasOf_holds : ArtinAllFieldsProofs.Z.X.HeadMeasOf := by
  unfold ArtinAllFieldsProofs.Z.X.HeadMeasOf
  intro p _ G _ _ _ _ _ _ m hb hW
  refine ⟨ArtinAllFieldsLemmas.MeasureOfBoundedForm.theta m hW, fun χ hχ => ?_⟩
  have h := ArtinAllFieldsLemmas.MeasureOfBoundedForm.hasVal_theta m hW hb χ hχ
  exact ArtinAllFieldsLemmas.MeasureOfBoundedForm.hasVal_unique _ χ hχ (Classical.epsilon_spec ⟨_, h⟩) h

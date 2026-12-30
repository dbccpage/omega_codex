import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.FinitePlace
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem mem_sIntegers_iff₂ {x : F} : x ∈ SIntegerRing F S0 ↔ ∀ v : Pf F S0, ‖toV v.1 x‖ ≤ 1 := by
  refine (CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one (S := S0) x).trans ?_
  simp only [norm_toCompletion_eq_finitePlaceAbs, Subtype.forall]
theorem ae_T {ι : Type} {p : ι → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ T : Finset ι, ∀ v ∉ T, p v :=
  ⟨(Filter.eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩
theorem ae_int (x : F) : ∀ᶠ v : Pf F S0 in cofinite, ‖toV v.1 x‖ ≤ 1 := eventually_norm_finiteAdeleEval_le_one (toFiniteAdelesAway F S0 x)
theorem ae_unit {x : F} (hx : x ≠ 0) : ∀ᶠ v : Pf F S0 in cofinite, ‖toV v.1 x‖ = 1 :=
  eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 x hx))
theorem ae_vec (y : Fin n → F) : ∀ᶠ v : Pf F S0 in cofinite, ‖fun i => toV v.1 (y i)‖ ≤ 1 :=
  (eventually_all.2 fun i => ae_int (y i)).mono fun _ h => (pi_norm_le_iff_of_nonneg zero_le_one).2 h
theorem approx (T : Finset (Pf F S0)) (x : ∀ v : Pf F S0, Fv F v.1) {η : ℝ} (hη : 0 < η) :
    ∃ ζ : F, (∀ v ∈ T, ‖toV v.1 ζ - x v‖ ≤ η) ∧ (∀ v ∉ T, ‖toV v.1 ζ‖ ≤ 1) ∧
      ∀ v ∈ S0, ‖toV v ζ‖ ≤ 1 := by
  classical
  obtain ⟨ζ, h1, h2⟩ := CellEstimates.exists_sInteger_div_approx_completions (S := S0 ∪ T.image Subtype.val) CellEstimates.primeTo_one
    (fun v => if h : v.1 ∈ S0 then 0 else x ⟨v.1, h⟩) (lt_min hη one_pos)
  simp only [map_one, div_one, ← toCompletion_eq_finitePlace_embedding] at h2
  refine ⟨ζ, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have := h2 ⟨v.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
    rw [dif_neg v.2] at this
    exact this.trans (min_le_left _ _)
  · rw [norm_toCompletion_eq_finitePlaceAbs]
    refine (CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one _).1 h1 _ fun h => (Finset.mem_union.1 h).elim v.2 fun h => ?_
    obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
    exact hv (Subtype.ext e ▸ hu)
  · have := h2 ⟨v, Finset.mem_union_left _ hv⟩
    rw [dif_pos hv, sub_zero] at this
    exact this.trans (min_le_right _ _)
theorem approx_int (T : Finset (Pf F S0)) (x : ∀ v : Pf F S0, Fv F v.1) (hx : ∀ v ∈ T, ‖x v‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) : ∃ a : 𝓞 F, ∀ v ∈ T, ‖toV v.1 (a : F) - x v‖ ≤ η := by
  obtain ⟨ζ, h1, h2, h3⟩ := approx T x (lt_min hη one_pos)
  obtain ⟨a, rfl⟩ := CellEstimates.exists_integer_of_absValue_le_one (x := ζ) fun v => by
    rw [← norm_toCompletion_eq_finitePlaceAbs]
    by_cases h : v ∈ S0
    · exact h3 v h
    by_cases h' : (⟨v, h⟩ : Pf F S0) ∈ T
    · have := norm_add_le_of_le_local ((h1 _ h').trans (min_le_right _ _)) (hx _ h')
      rwa [sub_add_cancel] at this
    · exact h2 ⟨v, h⟩ h'
  exact ⟨a, fun v hv => (h1 v hv).trans (min_le_left _ _)⟩
theorem exists_e (B : Pf F S0 → ℝ) (hB : ∀ᶠ v in cofinite, B v ≤ 1) :
    ∃ e : 𝓞 F, PrimeTo S0 e ∧ ∀ v : Pf F S0, ‖toV v.1 (e : F)‖ * B v ≤ 1 := by
  classical
  choose d hd0 hd using fun v : Pf F S0 => exists_small v.1 (B v)
  obtain ⟨T, hT⟩ := ae_T hB
  have D0 : ((∏ v ∈ T, d v : 𝓞 F) : F) ≠ 0 := by
    have : ∏ v ∈ T, d v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hd0 v
    exact_mod_cast this
  obtain ⟨e, he, h⟩ := CellEstimates.exists_primeTo_den S0 ((∏ v ∈ T, d v : 𝓞 F) : F)⁻¹
  refine ⟨e, he, fun v => ?_⟩
  by_cases hB0 : B v ≤ 1
  · exact (mul_le_mul_of_nonneg_left hB0 (norm_nonneg _)).trans (by simpa using norm_toCompletion_integer_le_one e)
  have hv : v ∈ T := by_contra fun e => hB0 (hT v e)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) (hd v)
  have e1 : (e : F) = (e * ((∏ v ∈ T, d v : 𝓞 F) : F)⁻¹) * ((∏ u ∈ T.erase v, d u : 𝓞 F) : F) * d v := by
    rw [mul_assoc, ← map_mul (algebraMap (𝓞 F) F), Finset.prod_erase_mul _ _ hv, inv_mul_cancel_right₀ D0]
  rw [e1, map_mul, map_mul, norm_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (mem_sIntegers_iff₂.1 h v) (norm_nonneg _) (norm_toCompletion_integer_le_one _))
theorem exists_annihilator_norm_bound (ψ : GlobalAddCharacter F S0) : ∃ B : Pf F S0 → ℝ, (∀ᶠ v in cofinite, B v ≤ 1) ∧
    ∀ v x, (∀ z, ‖z‖ ≤ 1 → ψ.loc v (x * z) = 1) → ‖x‖ ≤ B v := by
  choose B h1 h2 using fun v => exists_ann (ψ.ne v)
  exact ⟨B, ψ.unram.mono h1, h2⟩
theorem conductor (ψ : GlobalAddCharacter F S0) : ∃ f0 : SIntegerRing F S0, f0 ≠ 0 ∧
    ∀ y : F, (∀ z ∈ SIntegerRing F S0, ψ.toPsi.f (y * z) = 1) → (f0 : F) * y ∈ SIntegerRing F S0 := by
  classical
  obtain ⟨B, hB, h⟩ := exists_annihilator_norm_bound ψ
  obtain ⟨e, he, he'⟩ := exists_e B hB
  refine ⟨⟨e, CellEstimates.coe_ringOfIntegers_mem_sIntegerRing e⟩, fun h0 => CellEstimates.PrimeTo.coe_ne_zero he (congrArg Subtype.val h0),
    fun y hy => mem_sIntegers_iff₂.2 fun v => ?_⟩
  rw [map_mul, norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (h v _ fun z hz => ?_) (norm_nonneg _)) (he' v)
  obtain ⟨T0, hT0⟩ := ae_T (ae_int (S0 := S0) y)
  set T := insert v T0
  obtain ⟨C, hC⟩ := (T.finite_toSet.image fun w => ‖toV w.1 y‖).bddAbove
  obtain ⟨a, ha⟩ := approx_int T (Pi.single v z) (fun w _ => by
    by_cases e : w = v
    · subst e; rwa [Pi.single_eq_same]
    · simp [e]) (η := (max C 1)⁻¹) (by positivity)
  have key : ∀ w, ψ.loc w (toV w.1 (y * a)) = ψ.loc w (toV w.1 y * Pi.single (M := fun w : Pf F S0 => Fv F w.1) v z w) := fun w => by
    by_cases hw : w ∈ T
    · have e : toV w.1 (y * a) = toV w.1 y * Pi.single (M := fun w : Pf F S0 => Fv F w.1) v z w +
          toV w.1 y * (toV w.1 a - Pi.single (M := fun w : Pf F S0 => Fv F w.1) v z w) := by
        rw [map_mul]; ring
      rw [e, AddChar.map_add_eq_mul, ψ.loc_triv w (_ * (_ - _)), mul_one]
      rw [norm_mul]
      refine (mul_le_mul ((hC ⟨w, hw, rfl⟩).trans (le_max_left C 1)) (ha w hw) (norm_nonneg _)
        (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    · simp only [T, Finset.mem_insert, not_or] at hw
      rw [Pi.single_eq_of_ne hw.1, mul_zero, AddChar.map_zero_eq_one, ψ.loc_triv]
      rw [map_mul, norm_mul]
      exact mul_le_one₀ (hT0 w hw.2) (norm_nonneg _) (norm_toCompletion_integer_le_one a)
  have := hy a (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing a)
  rw [ψ.prod, finprod_eq_single _ v fun w hw => by
    rw [key, Pi.single_eq_of_ne hw, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one], key,
    Pi.single_eq_same] at this
  exact Circle.ext this
theorem int_avg {V : Type} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V] (μ : Measure V)
    [μ.IsAddRightInvariant] (K : AddSubgroup V) (hK : MeasurableSet (K : Set V)) (h1 : μ K = 1)
    {f : V → ℂ} (hf : Integrable f μ) (hs : ∀ x, f x ≠ 0 → x ∈ K) (ι : (Fin n → 𝓞 F) →+ V)
    (hι : ∀ z, ι z ∈ K) {M : 𝓞 F} (hM : M ≠ 0) (hP : CellEstimates.Per M fun z => f (ι z))
    (hd : ∀ x ∈ K, ∃ z, ∀ y, f (y + x) = f (y + ι z)) : ∫ x, f x ∂μ = CellEstimates.avgMod M fun z => f (ι z) := by
  have := CellEstimates.finite_quot hM
  have := Fintype.ofFinite (Fin n → 𝓞 F ⧸ Ideal.span {M})
  have hA : (fun x => CellEstimates.avgMod M fun z => f (x + ι z)) =
      (K : Set V).indicator fun _ => CellEstimates.avgMod M fun z => f (ι z) := by
    funext x
    by_cases hx : x ∈ K
    · obtain ⟨z, hz⟩ := hd x hx
      rw [Set.indicator_of_mem hx, ← CellEstimates.avgMod_add hM hP z]
      simp only [add_comm x, hz, map_add]
    · have : ∀ z, f (x + ι z) = 0 := fun z => by
        by_contra e; exact hx (by simpa using sub_mem (hs _ e) (hι z))
      rw [Set.indicator_of_notMem hx]; simp [CellEstimates.avgMod, this]
  have h2 := congrArg (fun g => ∫ x, g x ∂μ) hA
  simp only [integral_indicator_const _ hK, Measure.real, h1, ENNReal.toReal_one, one_smul] at h2
  rw [← h2]
  simp only [CellEstimates.avgMod, finsum_eq_sum_of_fintype]
  rw [integral_div, integral_finsetSum _ fun q _ => hf.comp_add_right _]
  simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
end SymplecticTransfer.GlobalWeilRepresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev tv (v : Pf F S0) (y : Fin n → F) : Fin n → Fv F v.1 := fun i => toV v.1 (y i)
def evS (H : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (y : Fin n → F) : ℂ := ∏ᶠ v, (H v).1 (tv v y)
theorem eventually_pureTensor_apply_eq_one {H : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1} (h : IsPureSchwartzTensor H) (y : Fin n → F) :
    ∀ᶠ v in cofinite, (H v).1 (tv v y) = 1 := by
  filter_upwards [h, ae_vec y] with v h1 h2
  rw [h1]; exact if_pos h2
theorem fp_eq {ι : Type} {f : ι → ℂ} (T : Finset ι) (h : ∀ v ∉ T, f v = 1) :
    ∏ᶠ v, f v = ∏ v : T, f v := by
  rw [Finset.prod_coe_sort T f]
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun e => hv (h v e)
theorem pure_integral (H : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (hp : IsPureSchwartzTensor H)
    (hs : ∀ y, evS H y ≠ 0 → ∀ i, y i ∈ SIntegerRing F S0) :
    ∏ᶠ v, ∫ x, (H v).1 x ∂integralVectorHaar n v.1 = hatInt fun z : Fin n → SIntegerRing F S0 => evS H fun i => z i := by
  classical
  obtain ⟨T, hT⟩ := ae_T hp
  choose η0 hη0 hper using fun v : T => schwartzBruhat_exists_period (H v)
  obtain ⟨η, hη, hη1, hle⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ v, η ≤ η0 v := by
    by_cases hS : Nonempty T
    · obtain ⟨v, hv⟩ := Finite.exists_min η0
      exact ⟨min (η0 v) 1, lt_min (hη0 v) one_pos, min_le_right _ _,
        fun w => (min_le_left _ _).trans (hv w)⟩
    · exact ⟨1, one_pos, le_rfl, fun v => absurd ⟨v⟩ hS⟩
  let f : ((v : T) → Fin n → Fv F v.1.1) → ℂ := fun x => ∏ v : T, (H v.1).1 (x v)
  have hf : ∀ x x', (∀ v i, ‖x' v i - x v i‖ ≤ η) → f x' = f x := fun x x' h =>
    Finset.prod_congr rfl fun v _ => by
      have := hper v (x v) (x' v - x v) (((pi_norm_le_iff_of_nonneg hη.le).2 (h v)).trans (hle v))
      rwa [add_sub_cancel] at this
  have hev : ∀ y : Fin n → F, (∀ i, ∀ v ∉ T, ‖toV v.1 (y i)‖ ≤ 1) → evS H y = f fun v => tv v.1 y :=
    fun y hy => fp_eq T fun v hv => by
      rw [hT v hv]; exact if_pos ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hy i v hv)
  let K : AddSubgroup ((v : T) → Fin n → Fv F v.1.1) :=
    { carrier := Set.univ.pi fun v => {x | ‖x‖ ≤ 1}
      add_mem' := fun a b v hv => vadd_le (a v hv) (b v hv)
      zero_mem' := fun v _ => by simp
      neg_mem' := fun a v hv => (norm_neg _).trans_le (a v hv) }
  have hK : ∀ x, x ∈ K ↔ ∀ v i, ‖x v i‖ ≤ 1 := fun x =>
    ⟨fun h v => (pi_norm_le_iff_of_nonneg zero_le_one).1 (h v trivial),
      fun h v _ => (pi_norm_le_iff_of_nonneg zero_le_one).2 (h v)⟩
  let ext : ((v : T) → Fin n → Fv F v.1.1) → Fin n → ∀ v : Pf F S0, Fv F v.1 := fun x i v =>
    if h : v ∈ T then x ⟨v, h⟩ i else 0
  have hext : ∀ x i (v : T), ext x i v = x v i := fun x i v => dif_pos v.2
  let ι : (Fin n → 𝓞 F) →+ ((v : T) → Fin n → Fv F v.1.1) :=
    { toFun := fun z v => tv v.1 fun i => (z i : F)
      map_zero' := by funext v i; simp
      map_add' := fun a b => by funext v i; simp }
  obtain ⟨M, hM, hM'⟩ := exists_e (fun v : Pf F S0 => if v ∈ T then η⁻¹ else 1)
    (T.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  have hMη : ∀ v : T, ‖toV v.1.1 (M : F)‖ ≤ η := fun v => by
    have := hM' v
    rwa [if_pos v.2, ← div_eq_mul_inv, div_le_one hη] at this
  have hper2 : ∀ z w : Fin n → SIntegerRing F S0, (evS H fun i => (z + algebraMap (𝓞 F) (SIntegerRing F S0) M • w) i) =
      evS H fun i => z i := fun z w => by
    rw [hev _ fun i v _ => mem_sIntegers_iff₂.1 (Subtype.property _) v, hev _ fun i v _ => mem_sIntegers_iff₂.1 (z i).2 v]
    refine hf _ _ fun v i => ?_
    change ‖toV v.1.1 (z i + M * w i) - toV v.1.1 (z i)‖ ≤ η
    rw [map_add, add_sub_cancel_left, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_sIntegers_iff₂.1 (w i).2 v)).trans (hMη v)
  have e3 : (fun z => evS H fun i => (CellEstimates.toSIntegers S0 z i : F)) = fun z => f (ι z) :=
    funext fun z => hev _ fun i v _ => norm_toCompletion_integer_le_one _
  have hP : CellEstimates.Per M fun z => f (ι z) := by
    rw [← e3]; exact fun z w => hper2 (CellEstimates.toSIntegers S0 z) (CellEstimates.toSIntegers S0 w)
  rw [hatInt_eq (fun z : Fin n → SIntegerRing F S0 => evS H fun i => z i) hM.1 hper2, e3, CellEstimates.mean_eq hM.1 hP, fp_eq T fun v hv => by rw [hT v hv, integral_indicator_integers],
    ← integral_fintype_prod_eq_prod]
  refine int_avg _ K (MeasurableSet.univ_pi fun v => meas_ball 1)
    ((Measure.pi_pi _ _).trans (by simp [vectorVolume_unitBall])) (Integrable.fintype_prod_dep fun v => schwartzBruhat_integrable _)
    (fun x hx => (hK x).2 fun v i => ?_) ι (fun z => (hK _).2 fun v i => norm_toCompletion_integer_le_one _) hM.1 hP
    fun x hx => ?_
  · choose y h1 h2 _ using fun i => approx T (ext x i) hη
    have h3 : ∀ (v : T) i, ‖tv v.1 y i - x v i‖ ≤ η := fun v i => hext x i v ▸ h1 i v v.2
    have h4 := mem_sIntegers_iff₂.1 (hs y (by rw [hev y h2, hf _ _ h3]; exact hx) i) v
    have := norm_sub_le_of_le_local h4 ((h3 v i).trans hη1)
    rwa [sub_sub_cancel] at this
  · choose a ha using fun i => approx_int T (ext x i)
      (fun v hv => (hext x i ⟨v, hv⟩).symm ▸ (hK x).1 hx ⟨v, hv⟩ i) hη
    refine ⟨a, fun y => (hf _ _ fun v i => ?_).symm⟩
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, ← hext x i v]
    exact ha i v v.2
end SymplecticTransfer.GlobalWeilRepresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} (M : Mps ψ n)
theorem ae_good (ψ : GlobalAddCharacter F S0) : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) := by
  filter_upwards [ψ.unram, ae_unit (S0 := S0) (two_ne_zero (α := F))] with v h1 h2
  exact ⟨by rwa [map_ofNat] at h2, h1⟩
theorem eventually_integral_matrix {ι κ : Type} [Finite ι] [Finite κ] (g : Matrix ι κ F) :
    ∀ᶠ v : Pf F S0 in cofinite, IsIntegralMatrix₃ v.1 (g.map (toV v.1)) :=
  eventually_all.2 fun i => eventually_all.2 fun j => ae_int (g i j)
theorem ae_integralGLSubgroup (a : GL (Fin n) F) :
    ∀ᶠ v : Pf F S0 in cofinite, GeneralLinearGroup.map (toV v.1) a ∈ IntegralGLSubgroup v.1 (Fin n) := by
  filter_upwards [eventually_integral_matrix a.val, eventually_integral_matrix (a⁻¹).val] with v h1 h2 using mem_integralGLSubgroup.2 ⟨h1, h2⟩
theorem fp_ind (p : ℂ → Prop) (h1 : p 1) (hm : ∀ a b, p a → p b → p (a * b)) {ι : Type} {f : ι → ℂ}
    (h : ∀ i, p (f i)) : p (∏ᶠ i, f i) := finprod_induction p h1 hm h
def RationalCoverSubgroup : Subgroup (Sp n F × ∀ v, (M v).G) where
  carrier := {g | (∀ v, (M v).pr (g.2 v) = spMap (toV v.1) g.1) ∧
    ∀ᶠ v in cofinite, ∃ k, g.2 v = (M v).s k}
  one_mem' := ⟨fun v => by simp, .of_forall fun v => ⟨1, by simp⟩⟩
  mul_mem' := fun a b => ⟨fun v => by simp [a.1, b.1, spMap_mul],
    (a.2.and b.2).mono fun v ⟨⟨k, h⟩, k', h'⟩ => ⟨k * k', by simp [h, h']⟩⟩
  inv_mem' := fun a => ⟨fun v => by simp [a.1, spMap_inv],
    a.2.mono fun v ⟨k, h⟩ => ⟨k⁻¹, by simp [h]⟩⟩
def leviLiftGlobal (a : GL (Fin n) F) : RationalCoverSubgroup M := ⟨(mS a, fun v => (M v).mt (GeneralLinearGroup.map (toV v.1) a)),
  fun v => by rw [Mp.proj_auxMap_eq, spMap_siegelLevi],
  ((ae_good ψ).and (ae_integralGLSubgroup a)).mono fun v h => exists_eq_of_mem_integralGL_of_oddUnramified (M v) h.1 h.2⟩
def ntG (b : Sym n F) : RationalCoverSubgroup M := ⟨(nS b, fun v => (M v).nt (symMap (toV v.1) b)),
  fun v => by rw [Mp.proj_unipotentLift, spMap_siegelUnipotent],
  ((ae_good ψ).and (eventually_integral_matrix b.1)).mono fun v h => exists_nt_eq_s_of_intM (M v) h.1 h.2⟩
def wtG : RationalCoverSubgroup M := ⟨(wSp n F, fun v => (M v).wt), fun v => by rw [Mp.proj_weylLift, spMap_wSp],
  (ae_good ψ).mono fun v h => wt_s (M v) h⟩
theorem CG_surj (γ : Sp n F) : ∃ g : RationalCoverSubgroup M, g.1.1 = γ := by
  classical
  refine ⟨⟨(γ, fun v => if h : spMap (toV v.1) γ ∈ (M v).K' then (M v).s ⟨_, h⟩ else
    (M v).lift (spMap (toV v.1) γ)), fun v => ?_, ?_⟩, rfl⟩
  · dsimp only
    split_ifs
    · rw [Mp.projSection]
    · rw [Mp.proj_lift₂]
  · filter_upwards [ae_good ψ, eventually_integral_matrix γ.val] with v h1 h2
    have : spMap (toV v.1) γ ∈ (M v).K' := by rw [((M v).good h1).1]; exact mem_integralSp_iff.2 h2
    exact ⟨_, dif_pos this⟩
theorem ae_γψ {a : F} (ha : a ≠ 0) : ∀ᶠ v in cofinite, (M v).γψ (toV v.1 a) = 1 := by
  filter_upwards [ae_good ψ, ae_unit ha] with v h1 h2 using ((M v).good h1).2.2.1 _ h2
open Classical in
def cov : Cover F n where
  G := RationalCoverSubgroup M
  grp := inferInstance
  pr g := g.1.1.val
  projMapMul _ _ := rfl
  proj_mem₂ g := g.1.1.2
  ε g := ∏ᶠ v, if g.1.2 v = 1 then (1 : ℂ) else -1
  ε_sign z _ := fp_ind (fun c => c = 1 ∨ c = -1) (.inl rfl)
    (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp) fun v => by split_ifs <;> simp
  mt := leviLiftGlobal M
  proj_auxMap_eq _ := rfl
  nt b := if h : b.IsSymm then ntG M ⟨b, h⟩ else 1
  proj_unipotentLift b h := by rw [dif_pos h]; rfl
  wt := wtG M
  proj_weylLift := rfl
  γψ a := ∏ᶠ v, (M v).γψ (toV v.1 a)
  γψ_norm a ha := fp_ind (‖·‖ = 1) norm_one (fun _ _ h h' => by rw [norm_mul, h, h', one_mul])
    fun v => (M v).γψ_norm _ ((map_ne_zero _).2 ha)
variable {M}
theorem proj_eq_one_of_val_eq_one {z : RationalCoverSubgroup M} (hz : z.1.1.val = 1) (v) : (M v).pr (z.1.2 v) = 1 := by
  rw [z.2.1, show z.1.1 = 1 from Subtype.ext hz, spMap_one]
theorem ker_ae {z : RationalCoverSubgroup M} (hz : z.1.1.val = 1) : ∀ᶠ v in cofinite, z.1.2 v = 1 :=
  z.2.2.mono fun v ⟨k, h⟩ => by
    have := proj_eq_one_of_val_eq_one hz v
    rw [h, Mp.projSection] at this
    rw [h, show k = 1 from Subtype.ext this, map_one]
abbrev PS (S0 : Finset (Pl F)) (n : ℕ) := {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1 // IsPureSchwartzTensor Φ}
def rationalCoverAction (g : RationalCoverSubgroup M) (Φ : PS S0 n) : PS S0 n := ⟨fun v => (M v).ω (g.1.2 v) (Φ.1 v), by
  filter_upwards [ae_good ψ, g.2.2, Φ.2] with v h1 ⟨k, h2⟩ h3
  rw [h2, ((M v).good h1).2.2.2 k _ h3, h3]⟩
theorem fp_mul {ι : Type} {f g : ι → ℂ} (hf : ∀ᶠ i in cofinite, f i = 1) (hg : ∀ᶠ i in cofinite, g i = 1) :
    ∏ᶠ i, f i * g i = (∏ᶠ i, f i) * ∏ᶠ i, g i := finprod_mul_distrib hf hg
theorem f_ae (ψ : GlobalAddCharacter F S0) (q : F) : ∀ᶠ v in cofinite, (ψ.loc v (toV v.1 q) : ℂ) = 1 :=
  (ae_int q).mono fun v h => by rw [ψ.loc_triv v _ h]; rfl
theorem fp_eqR {ι : Type} {f : ι → ℝ} (T : Finset ι) (h : ∀ v ∉ T, f v = 1) :
    ∏ᶠ v, f v = ∏ v ∈ T, f v :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun e => hv (h v e)
theorem finprod_norm_rpow {x : F} (hx : x ≠ 0) (r : ℝ) :
    ∏ᶠ v : Pf F S0, ‖toV v.1 x‖ ^ r = finiteAbsAway S0 x ^ r := by
  obtain ⟨T, hT⟩ := ae_T (ae_unit (S0 := S0) hx)
  rw [fp_eqR T fun v hv => by simp [hT v hv], Real.finsetProd_rpow _ _ fun _ _ => norm_nonneg _,
    ← fp_eqR T hT]
  rfl
theorem fp_rpow {x : F} (hx : x ≠ 0) (r : ℝ) :
    ∏ᶠ v : Pf F S0, ((‖toV v.1 x‖ ^ r : ℝ) : ℂ) = (finiteAbsAway S0 x ^ r : ℝ) := by
  obtain ⟨T, hT⟩ := ae_T (ae_unit (S0 := S0) hx)
  rw [← finprod_norm_rpow hx, fp_eq T fun v hv => by simp [hT v hv], fp_eqR T fun v hv => by simp [hT v hv],
    ← Finset.prod_coe_sort T]
  push_cast; rfl
theorem fp_le {ι : Type} {f : ι → ℂ} {g : ι → ℝ} (hf : ∀ᶠ i in cofinite, f i = 1)
    (hg : ∀ᶠ i in cofinite, g i = 1) (h : ∀ i, ‖f i‖ ≤ g i) : ‖∏ᶠ i, f i‖ ≤ ∏ᶠ i, g i := by
  obtain ⟨T, hT⟩ := ae_T (hf.and hg)
  rw [fp_eq T fun v hv => (hT v hv).1, fp_eqR T fun v hv => (hT v hv).2, Finset.prod_coe_sort T f,
    norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h i
open Classical in
theorem act_gen {z : RationalCoverSubgroup M} (hz : z.1.1.val = 1) (Φ : PS S0 n) (y) :
    evS (rationalCoverAction z Φ).1 y = (∏ᶠ v, if z.1.2 v = 1 then (1 : ℂ) else -1) * evS Φ.1 y := by
  rw [evS, evS, ← fp_mul ((ker_ae hz).mono fun v h => if_pos h) (eventually_pureTensor_apply_eq_one Φ.2 y)]
  refine finprod_congr fun v => ?_
  change ((M v).ω (z.1.2 v) (Φ.1 v)).1 _ = _
  split_ifs with h
  · simp [h]
  · rw [(((M v).ker _).1 (proj_eq_one_of_val_eq_one hz v)).resolve_left h, Mp.weilRep_central_eq_neg]; simp
theorem act_n (b : Sym n F) (Φ : PS S0 n) (x) :
    evS (rationalCoverAction (ntG M b) Φ).1 x = ψ.toPsi.f (qf b.1 x) * evS Φ.1 x := by
  rw [evS, evS, ψ.prod, ← fp_mul (f_ae ψ _) (eventually_pureTensor_apply_eq_one Φ.2 x)]
  refine finprod_congr fun v => ?_
  change ((M v).ω ((M v).nt _) (Φ.1 v)).1 _ = _
  rw [Mp.ω_n]
  congr 3
  simp [qf, dotProduct, vecMul, map_ofNat]
theorem act_m (a : GL (Fin n) F) (Φ : PS S0 n) (x) :
    evS (rationalCoverAction (leviLiftGlobal M a) Φ).1 x = (∏ᶠ v, (M v).γψ (toV v.1 a.val.det))⁻¹ *
      (finiteAbsAway S0 a.val.det ^ (1 / 2 : ℝ) : ℝ) * evS Φ.1 (x ᵥ* a.val) := by
  have h1 := ae_γψ M a.det_ne_zero
  have h2 : ∀ᶠ v : Pf F S0 in cofinite, ((‖toV v.1 a.val.det‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 :=
    (ae_unit a.det_ne_zero).mono fun v h => by simp [h]
  have h3 := h1.mono fun v h => show ((M v).γψ (toV v.1 a.val.det))⁻¹ = 1 by rw [h, inv_one]
  rw [evS, evS, ← fp_rpow a.det_ne_zero, ← finprod_inv_distrib, ← fp_mul h3 h2,
    ← fp_mul ((h3.and h2).mono fun v h => by rw [h.1, h.2, one_mul]) (eventually_pureTensor_apply_eq_one Φ.2 _)]
  refine finprod_congr fun v => ?_
  change ((M v).ω ((M v).mt _) (Φ.1 v)).1 _ = _
  rw [Mp.ω_m, RingHom.map_det]
  refine congrArg₂ _ rfl (congrArg _ (funext fun i => ?_))
  simp [tv, dotProduct, vecMul]
end SymplecticTransfer.GlobalWeilRepresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n}
theorem toCompletion_ne_zero (v : Pl F) {N : 𝓞 F} (hN : N ≠ 0) : toV v (N : F) ≠ 0 :=
  (map_ne_zero _).2 (by exact_mod_cast hN)
theorem finiteAbs_eq_inv {x : F} (hx : x ≠ 0) : finiteAbsAway S0 x = (absR S0 x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (semilocalAbs_mul_finiteAbs_eq_one hx)
theorem absR_mul (x y : F) : absR S0 (x * y) = absR S0 x * absR S0 y := by
  simp only [absR, finitePlaceNormalisedAbs, map_mul, norm_mul, Finset.prod_mul_distrib]; ring
theorem cont_aff {v : Pl F} (r y : Fin n → Fv F v) (N : Fv F v) :
    Continuous fun z : Fin n → Fv F v => (r + N • z) ⬝ᵥ y := by
  have h : Continuous fun z : Fin n → Fv F v => r + N • z := by fun_prop
  exact h.dotProduct continuous_const
def TwistedLocalSchwartzFunction (ψ : GlobalAddCharacter F S0) (Φ : PS S0 n) (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) (y : Fin n → F)
    (v : Pf F S0) : SchwartzBruhatSpace n v.1 :=
  twS (ψ.loc_cont v) (fun z => (tv v r' + toV v.1 (N : F) • z) ⬝ᵥ tv v y)
    (cont_aff _ _ _) (tv v r') (toCompletion_ne_zero v.1 hN) (Φ.1 v)
theorem hw_shift_apply (Φ : PS S0 n) (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) (y : Fin n → F) (v z) :
    (TwistedLocalSchwartzFunction ψ Φ r' hN y v).1 z = (Φ.1 v).1 (tv v r' + toV v.1 (N : F) • z) *
      (ψ.loc v ((tv v r' + toV v.1 (N : F) • z) ⬝ᵥ tv v y) : ℂ) := rfl
theorem pureS_hw_shift (Φ : PS S0 n) (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) (y : Fin n → F) :
    IsPureSchwartzTensor (TwistedLocalSchwartzFunction ψ Φ r' hN y) := by
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN
  filter_upwards [Φ.2, ae_vec r', ae_vec y, ae_unit hN'] with v h1 h2 h3 h4
  funext z
  have e : ‖tv v r' + toV v.1 (N : F) • z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := ⟨fun h => by
    have := vadd_le ((norm_neg (tv v r')).trans_le h2) h
    rwa [neg_add_cancel_left, norm_smul, h4, one_mul] at this,
    fun h => vadd_le h2 (by rwa [norm_smul, h4, one_mul])⟩
  rw [hw_shift_apply, h1, integralVectorIndicator, integralVectorIndicator]
  by_cases hz : ‖z‖ ≤ 1
  · rw [if_pos hz, if_pos (e.2 hz), ψ.loc_triv, one_mul, Circle.coe_one]
    refine norm_sum_le_of_le_local _ _ zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ ((norm_le_pi_norm _ i).trans (e.2 hz)) (norm_nonneg _)
      ((norm_le_pi_norm (tv v y) i).trans h3)
  · rw [if_neg hz, if_neg (hz ∘ e.1), zero_mul]
theorem evS_hw_shift (Φ : PS S0 n) (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) (y z : Fin n → F) :
    evS (TwistedLocalSchwartzFunction ψ Φ r' hN y) z = evS Φ.1 (fun i => r' i + (N : F) * z i) *
      ψ.toPsi.f ((fun i => r' i + (N : F) * z i) ⬝ᵥ y) := by
  rw [evS, evS, ψ.prod, ← fp_mul (eventually_pureTensor_apply_eq_one Φ.2 _) (f_ae ψ _)]
  refine finprod_congr fun v => ?_
  have e : tv v r' + toV v.1 (N : F) • tv v z = tv v fun i => r' i + (N : F) * z i := by
    funext i; simp [tv]
  rw [hw_shift_apply, e]
  congr 3
  simp [dotProduct, tv]
theorem act_w (Φ : PS S0 n) (r' : Fin n → F) (N : 𝓞 F) (y : Fin n → F) (hN : N ≠ 0)
    (hs : ∀ x, evS Φ.1 x ≠ 0 → ∀ i, (x i - r' i) / (N : F) ∈ SIntegerRing F S0) :
    evS (rationalCoverAction (wtG M) Φ).1 y = (∏ᶠ v, (M v).γ0) * (((absR S0 (N : F) ^ n)⁻¹ : ℝ) *
      hatInt fun z : Fin n → SIntegerRing F S0 => evS Φ.1 (fun i => r' i + (N : F) * z i) *
        ψ.toPsi.f ((fun i => r' i + (N : F) * z i) ⬝ᵥ y)) := by
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN
  have hH := pureS_hw_shift (ψ := ψ) Φ r' hN y
  have key := pure_integral _ hH fun z hz i => by
    rw [evS_hw_shift] at hz
    have := hs _ (left_ne_zero_of_mul hz) i
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hN'] at this
  simp only [evS_hw_shift] at key
  have h1 : ∀ᶠ v in cofinite, (M v).γ0 = 1 := (ae_good ψ).mono fun v h => ((M v).good h).2.1
  have h2 : ∀ᶠ v : Pf F S0 in cofinite, ((‖toV v.1 (N : F)‖ ^ (n : ℝ) : ℝ) : ℂ) = 1 :=
    (ae_unit hN').mono fun v h => by simp [h]
  have h3 : ∀ᶠ v in cofinite, ∫ x, (TwistedLocalSchwartzFunction ψ Φ r' hN y v).1 x ∂integralVectorHaar n v.1 = 1 :=
    hH.mono fun v h => by rw [h, integral_indicator_integers]
  rw [← key, ← inv_pow, ← finiteAbs_eq_inv hN', ← Real.rpow_natCast, ← fp_rpow hN', ← fp_mul h2 h3,
    ← fp_mul h1 ((h2.and h3).mono fun v h => by rw [h.1, h.2, one_mul]), evS]
  refine finprod_congr fun v => ?_
  change ((M v).ω (M v).wt (Φ.1 v)).1 _ = _
  rw [Mp.ω_w, int_affine _ (tv v r') (toCompletion_ne_zero v.1 hN), Real.rpow_natCast]
  simp only [hw_shift_apply]
def indP (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) : PS S0 n :=
  ⟨fun v => cosetIndicator₃ (tv v r') (toCompletion_ne_zero v.1 hN), by
    filter_upwards [eventually_all.2 fun i => ae_int (r' i),
      ae_unit (S0 := S0) (x := (N : F)) (by exact_mod_cast hN)] with v h1 h2
    funext x
    rw [cosetIndicator_apply, integralVectorIndicator]
    refine if_congr ?_ rfl rfl
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    refine forall_congr' fun i => ?_
    rw [norm_div, h2, div_one]
    exact ⟨fun h => by simpa only [sub_add_cancel] using norm_add_le_of_le_local h (h1 i), fun h => norm_sub_le_of_le_local h (h1 i)⟩⟩
open Classical in
theorem ev_indP (r' : Fin n → F) {N : 𝓞 F} (hN : N ≠ 0) (y : Fin n → F) :
    evS (indP (S0 := S0) r' hN).1 y = if ∀ i, (y i - r' i) / (N : F) ∈ SIntegerRing F S0 then 1 else 0 := by
  have e : ∀ v : Pf F S0, ((indP (S0 := S0) r' hN).1 v).1 (tv v y) =
      if ∀ i, ‖toV v.1 ((y i - r' i) / N)‖ ≤ 1 then 1 else 0 := fun v => by
    simp only [map_div₀, map_sub]; exact cosetIndicator_apply _ (toCompletion_ne_zero v.1 hN) _
  split_ifs with h
  · exact finprod_eq_one_of_forall_eq_one fun v => by rw [e, if_pos fun i => mem_sIntegers_iff₂.1 (h i) v]
  · simp only [mem_sIntegers_iff₂, not_forall] at h
    obtain ⟨i, v, h⟩ := h
    exact finprod_eq_zero _ v (by rw [e, if_neg fun h' => h (h' i)]) (eventually_pureTensor_apply_eq_one (indP r' hN).2 y)
variable (M) in
open Classical in
def weil : Weil ψ.toPsi (cov M) (∏ᶠ v, (M v).γ0) where
  𝒮 := PS S0 n
  act := rationalCoverAction
  act_one Φ := Subtype.ext (funext fun v => show (M v).ω 1 (Φ.1 v) = _ by simp)
  act_mul x y Φ := Subtype.ext (funext fun v =>
    show (M v).ω (x.1.2 v * y.1.2 v) (Φ.1 v) = (M v).ω (x.1.2 v) ((M v).ω (y.1.2 v) (Φ.1 v)) by simp)
  ev Φ := evS Φ.1
  gen z Φ y hz := act_gen hz Φ y
  ev_n b Φ x h := by
    rw [show (cov M).nt b = ntG M ⟨b, h⟩ from dif_pos h]; exact act_n _ Φ x
  ev_m a Φ x := act_m a Φ x
  ev_w Φ r' N y hN hs := act_w Φ r' N y hN.1 hs
  ind r' N := if h : N ≠ 0 then indP r' h else indP r' (N := 1) one_ne_zero
  ev_ind r' N y hN := by rw [dif_pos hN.1]; exact ev_indP r' hN.1 y
theorem l43 (hH : InHeis ψ n) (𝓕 : Frames F S0 n) (lift : 𝓕.Lag → RationalCoverSubgroup M)
    (hl : ∀ L, (lift L).1.1.val = 𝓕.g L) :
    WeilRepIndicatorProperties 𝓕 fun L r' N => (weil M).ev ((weil M).act (lift L) ((weil M).ind r' N)) := by
  have := 𝓕.fin
  obtain ⟨B, hB, hB'⟩ := exists_annihilator_norm_bound ψ
  let c : 𝓕.ι → ∀ v : Pf F S0, GL (Fin n) (Fv F v.1) := fun i v =>
    GeneralLinearGroup.map (toV v.1) (𝓕.cls i v.1)
  have hc : ∀ i, ∀ᶠ v in cofinite, c i v = 1 := fun i =>
    (Subtype.val_injective.tendsto_cofinite.eventually (𝓕.cls_fin i).compl_mem_cofinite).mono
      fun v h => by simp only [c]; rw [not_not.1 h, map_one]
  obtain ⟨e0, he0, he⟩ := exists_e (fun v => ⨆ i, ‖(2 : Fv F v.1)‖⁻¹ * B v * matrixEntrySupNorm ((c i v)⁻¹).val) (by
    filter_upwards [hB, ae_good ψ, eventually_all.2 hc] with v h1 h2 h3
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [h2.1, inv_one, one_mul, h3, inv_one]
    exact mul_le_one₀ h1 (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun a =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => IsIntegralMatrix₃.one a b))
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∏ᶠ v, ‖(c i v).val.det‖ ^ (1 / 2 : ℝ)).bddAbove
  refine ⟨e0, C * absR S0 (2 : F) ^ (n / 2 : ℝ), he0, ?_⟩
  rintro N _ hN' ⟨t, rfl⟩ r' hr L y
  have hN : N ≠ 0 := left_ne_zero_of_mul hN'.1
  have ht : t ≠ 0 := right_ne_zero_of_mul hN'.1
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN
  have h2t : (2 * t : F) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast ht)
  have eNt : ((N * t : 𝓞 F) : F) = N * t := map_mul (algebraMap (𝓞 F) F) N t
  choose b k hb hk e using fun v : Pf F S0 => 𝓕.frame L v.1
  have loc := fun v : Pf F S0 => weil_cosetIndicator_iwasawa_support_and_norm_le (M v) (ψ.loc_cont v) (ψ.loc_triv v) (hH M v)
      (g := (lift L).1.2 v) (b := symMap (toV v.1) ⟨b v, hb v⟩) (c := c (𝓕.cl L) v) (k := ⟨_, (hk v).1⟩)
      (inLocalMaxCompactSp_iff.1 (hk v)) (Subtype.ext (by
        rw [(lift L).2.1, spMap_val, hl, e v, Matrix.map_mul, Matrix.map_mul, siegelUnipotentMatrix_map, mM_map_ringHom]; rfl))
      (tv v r') (toCompletion_ne_zero v.1 hN) (toCompletion_ne_zero v.1 ht) (norm_toCompletion_integer_le_one N) (norm_toCompletion_integer_le_one t)
      (fun i => by simpa only [eNt, map_mul] using mem_sIntegers_iff₂.1 (hr i) v) (tv v y) (hB' v)
  have e : (weil M).ev ((weil M).act (lift L) ((weil M).ind r' N)) y =
      evS (rationalCoverAction (lift L) (indP r' hN)).1 y := by
    rw [show (weil M).ind r' N = indP r' hN from dif_pos hN]; rfl
  have hae := eventually_pureTensor_apply_eq_one (rationalCoverAction (lift L) (indP r' hN)).2 y
  dsimp only
  rw [e]
  refine ⟨fun h i => mem_sIntegers_iff₂.2 fun v => ?_, ?_⟩
  · have h1 := (loc v).1 (fun h0 => h (finprod_eq_zero _ v h0 hae)) i
    rw [mul_assoc, eNt, map_mul, map_mul, map_mul, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)) (he v)
    exact le_ciSup (f := fun i => ‖(2 : Fv F v.1)‖⁻¹ * B v * matrixEntrySupNorm ((c i v)⁻¹).val)
      (Finite.bddAbove_range _) _
  · have h1 : ∀ᶠ v in cofinite, ‖(c (𝓕.cl L) v).val.det‖ ^ (1 / 2 : ℝ) = 1 :=
      (hc (𝓕.cl L)).mono fun v h => by simp [h]
    have h2 : ∀ᶠ v : Pf F S0 in cofinite, ‖toV v.1 (2 * t : F)⁻¹‖ ^ (n / 2 : ℝ) = 1 :=
      (ae_unit (inv_ne_zero h2t)).mono fun v h => by rw [h, Real.one_rpow]
    refine (fp_le (g := fun v => ‖(c (𝓕.cl L) v).val.det‖ ^ (1 / 2 : ℝ) *
      ‖toV v.1 (2 * t : F)⁻¹‖ ^ (n / 2 : ℝ)) hae ((h1.and h2).mono fun v h => by rw [h.1, h.2, one_mul]) fun v => by
      rw [map_inv₀, norm_inv, map_mul, map_ofNat]; exact (loc v).2).trans ?_
    have e2 : finiteAbsAway S0 (2 * t : F)⁻¹ = absR S0 (2 : F) * absR S0 (t : F) := by
      rw [← absR_mul, finiteAbs_eq_inv (inv_ne_zero h2t)]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← absR_mul, mul_inv_cancel₀ h2t]; simp [absR, finitePlaceNormalisedAbs]
    have p2 := absR_pos (S0 := S0) (two_ne_zero (α := F))
    have pt := absR_pos (S0 := S0) (right_ne_zero_of_mul h2t)
    rw [finprod_mul_distrib h1 h2, finprod_norm_rpow (inv_ne_zero h2t), e2, eNt, absR_mul,
      mul_div_cancel_left₀ _ (absR_pos hNF).ne', Real.mul_rpow p2.le pt.le, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC ⟨_, rfl⟩) (by positivity)
def globalMetaplecticCover (hH : InHeis ψ n) (M : Mps ψ n) : GCover ψ M where
  C := cov M
  x v := (Pi.evalMonoidHom _ v).comp ((MonoidHom.snd _ _).comp (RationalCoverSubgroup M).subtype)
  projLocalComponent v g := congrArg Subtype.val (g.2.1 v)
  ae g := g.2.2
  surj γ h := let ⟨g, e⟩ := CG_surj M ⟨γ, h⟩; ⟨g, congrArg Subtype.val e⟩
  projMapOne := rfl
  localComponent_leviLift _ _ := rfl
  localComponent_unipotentLift v b h := ⟨symMap (toV v.1) ⟨b, h⟩, rfl, by
    rw [show (cov M).nt b = ntG M ⟨b, h⟩ from dif_pos h]; rfl⟩
  γψ_eq _ ha := ⟨ae_γψ M ha, rfl⟩
  ε_eq _ hz := ⟨ker_ae hz, rfl⟩
  γ0 := _
  ω := weil M
  Φ s := s.1
  pure s := s.2
  ev_act _ _ _ := rfl
  l43 := l43 hH
end SymplecticTransfer.GlobalWeilRepresentation
namespace SymplecticTransfer
theorem tWeil : SymplecticTransfer.WeilRepresentationObligation := fun _ _ _ _ _ _ _ ψ _ _ _ I M =>
  ⟨⟨GlobalWeilRepresentation.globalMetaplecticCover I.heis M⟩, GlobalWeilRepresentation.conductor ψ⟩
end SymplecticTransfer
end
end

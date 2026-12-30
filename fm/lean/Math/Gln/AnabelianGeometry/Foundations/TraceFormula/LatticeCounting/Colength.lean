import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.DeepCommutantLattices
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

def IsIntegralMatrixAtPlace (V : P ka K) (g : GL (Fin k) K) : Prop := ∀ a b, g.val a b ∈ V.1

def ColumnLattice (V : P ka K) (g : GL (Fin k) K) : Submodule V.1 (Fin k → K) where
  carrier := {v | ∀ i, (g⁻¹.val *ᵥ v) i ∈ V.1}
  add_mem' := fun hy hz i => by rw [mulVec_add]; exact add_mem (hy i) (hz i)
  zero_mem' := fun i => by simp
  smul_mem' := fun o v hv i => by
    have : (o • v : Fin k → K) = o.1 • v := rfl
    rw [this, mulVec_smul]; exact mul_mem o.2 (hv i)

variable {V : P ka K} {g h : GL (Fin k) K}

theorem isIntegralAtPlace_mul (hg : IsIntegralMatrixAtPlace V g) (hh : IsIntegralMatrixAtPlace V h) : IsIntegralMatrixAtPlace V (g * h) := fun a b => by
  rw [Units.val_mul, Matrix.mul_apply]; exact sum_mem fun i _ => mul_mem (hg _ _) (hh _ _)

theorem mem_kx_iff_isIntegralAtPlace : g ∈ Kx k V ↔ IsIntegralMatrixAtPlace V g ∧ IsIntegralMatrixAtPlace V g⁻¹ :=
  ⟨fun h => ⟨fun a b => (V.1.valuation_le_one_iff _).1 (mem_boundedValuationMatrices_one_of_mem_Kx h a b),
    fun a b => (V.1.valuation_le_one_iff _).1 (mem_boundedValuationMatrices_one_of_mem_Kx (inv_mem h) a b)⟩,
  fun h => mem_kx_of_mem_boundedValuationMatrices (fun a b => (V.1.valuation_le_one_iff _).2 (h.1 a b)) fun a b => (V.1.valuation_le_one_iff _).2 (h.2 a b)⟩

theorem mem_columnLattice_iff {v} : v ∈ ColumnLattice V g ↔ ∀ i, (g⁻¹.val *ᵥ v) i ∈ V.1 := Iff.rfl

theorem mulVec_mem_columnLattice_mul_iff {v} : h.val *ᵥ v ∈ ColumnLattice V (h * g) ↔ v ∈ ColumnLattice V g := by
  rw [mem_columnLattice_iff, mem_columnLattice_iff, mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

theorem columnLattice_le_iff_isIntegralAtPlace : ColumnLattice V h ≤ ColumnLattice V g ↔ IsIntegralMatrixAtPlace V (g⁻¹ * h) := by
  refine ⟨fun H a b => ?_, fun H v hv i => ?_⟩
  · have : h.val *ᵥ Pi.single b 1 ∈ ColumnLattice V h := fun i => by
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have := H this a
    rw [mulVec_mulVec] at this
    simpa using this
  · have : g⁻¹.val *ᵥ v = (g⁻¹ * h).val *ᵥ (h⁻¹.val *ᵥ v) := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
    rw [this]; exact sum_mem (t := Finset.univ) fun j _ => mul_mem (H i j) (hv j)

theorem mulVec_mem_columnLattice_iff_isIntegralAtPlace {u : GL (Fin k) K} : (∀ v ∈ ColumnLattice V h, u.val *ᵥ v ∈ ColumnLattice V g) ↔ IsIntegralMatrixAtPlace V (g⁻¹ * u * h) := by
  rw [mul_assoc, ← columnLattice_le_iff_isIntegralAtPlace]
  refine ⟨fun H v hv => ?_, fun H v hv => H (mulVec_mem_columnLattice_mul_iff.2 hv)⟩
  have e : u.val *ᵥ (u⁻¹.val *ᵥ v) = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [← e] at hv ⊢
  exact H _ (mulVec_mem_columnLattice_mul_iff.1 hv)

theorem columnLattice_eq_of_inv_mul_mem (H : g⁻¹ * h ∈ Kx k V) : ColumnLattice V g = ColumnLattice V h :=
  le_antisymm (columnLattice_le_iff_isIntegralAtPlace.2 (by simpa using (mem_kx_iff_isIntegralAtPlace.1 H).2)) (columnLattice_le_iff_isIntegralAtPlace.2 (mem_kx_iff_isIntegralAtPlace.1 H).1)

def ColumnLatticeEquiv (V : P ka K) (g : GL (Fin k) K) : ColumnLattice V g ≃ₗ[V.1] (Fin k → V.1) where
  toFun v i := ⟨_, v.2 i⟩
  invFun w := ⟨g.val *ᵥ fun i => w i, fun i => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]; exact (w i).2⟩
  map_add' a b := by ext i; simp [mulVec_add]
  map_smul' o a := by
    ext i
    exact congrFun (mulVec_smul g⁻¹.val o.1 a.1) i
  left_inv v := Subtype.ext (by
    show g.val *ᵥ (g⁻¹.val *ᵥ v.1) = _
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec])
  right_inv w := by
    ext i
    show (g⁻¹.val *ᵥ (g.val *ᵥ _)) i = _
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem columnLattice_fg : (ColumnLattice V g).FG := Module.Finite.iff_fg.1 (Module.Finite.equiv (ColumnLatticeEquiv V g).symm)

theorem span_columnLattice_eq_top : Submodule.span K (ColumnLattice V g : Set (Fin k → K)) = ⊤ := eq_top_iff.2 fun v _ => by
  have e : g.val *ᵥ (g⁻¹.val *ᵥ v) = v := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [← e, ← Finset.univ_sum_single (g⁻¹.val *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => ?_
  rw [← mul_one ((g⁻¹.val *ᵥ v) b), ← smul_eq_mul, Pi.single_smul, mulVec_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span fun i => ?_)
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem exists_eq_columnLattice_of_fg_of_span_eq_top (hF : B.IsFunField ka K) (M : Submodule V.1 (Fin k → K)) (h1 : M.FG)
    (h2 : Submodule.span K (M : Set (Fin k → K)) = ⊤) : ∃ g, M = ColumnLattice V g := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  have : Submodule.IsLattice K M := ⟨h1, h2⟩
  let b := Module.finBasisOfFinrankEq V.1 M ((Submodule.IsLattice.finrank_of_pi K M).trans (Fintype.card_fin k))
  obtain ⟨g, hg⟩ : IsUnit (Matrix.of fun i j => (b j).1 i) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have : (Matrix.of fun i j => (b j).1 i).col = b.extendOfIsLattice K := by
      ext j i; simp [Matrix.col]
    rw [this]; exact (b.extendOfIsLattice K).linearIndependent
  have key : ∀ w : Fin k → V.1, (g.val *ᵥ fun i => w i) = (∑ j, w j • b j : M) := fun w => by
    ext i
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rw [hg]
    exact Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => mul_comm ((b j).1 i) (w j : K)
  refine ⟨g, le_antisymm (fun v hv => ?_) fun v hv => ?_⟩
  · have := key (b.repr ⟨v, hv⟩)
    rw [b.sum_repr] at this
    have h3 := ((ColumnLatticeEquiv V g).symm (b.repr ⟨v, hv⟩)).2
    exact (show _ = v from this) ▸ h3
  · obtain ⟨w, hw⟩ := (ColumnLatticeEquiv V g).symm.surjective ⟨v, hv⟩
    have : (g.val *ᵥ fun i => w i) = v := congrArg Subtype.val hw
    rw [← this, key]; exact Subtype.property _

theorem length_quotient_range_eq_ord_det {O M ι : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M] [Fintype ι]
    (b : Module.Basis ι O M) (f : M →ₗ[O] M) (hf : Function.Injective f) :
    Module.length O (M ⧸ LinearMap.range f) = Ring.ord O (LinearMap.det f) := by
  have hr : Module.finrank O (LinearMap.range f) = Module.finrank O M := (LinearEquiv.ofInjective f hf).finrank_eq.symm
  rw [(Submodule.quotientEquivPiSpan _ b hr).length_eq, Module.length_pi_of_fintype]
  have ha : Associated (LinearMap.det f) (∏ i, Submodule.smithNormalFormCoeffs b hr i) := by
    let b' := Submodule.smithNormalFormTopBasis b hr
    rw [← Matrix.det_diagonal, ← LinearMap.det_toLin b']
    let e := (b'.equiv (Submodule.smithNormalFormBotBasis b hr) <| Equiv.refl _).trans (LinearEquiv.ofInjective f hf).symm
    refine (LinearMap.associated_det_of_eq_comp e _ _ ?_).symm
    simp_rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, ← LinearMap.ext_iff]
    refine b'.ext fun i => ?_
    simp [e, b', Matrix.diagonal_apply]
  rw [Ring.ord_eq_of_associated ha]
  have h0 := Submodule.smithNormalFormCoeffs_ne_zero b hr
  generalize Submodule.smithNormalFormCoeffs b hr = a at h0
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Ring.ord_mul' _ (mem_nonZeroDivisors_of_ne_zero (h0 i)), ih]; rfl

theorem toNat_ord_eq_of_valuation_eq_zpow (hF : B.IsFunField ka K) {t : K} (ht : B.IsUnif V t) (a : V.1) (r : ℤ)
    (h : V.1.valuation a = V.1.valuation t ^ r) : ((Ring.ord V.1 a).toNat : ℤ) = r := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  have h0 := valuation_unif_pos₃ ht
  have hr : 0 ≤ r := by
    have := V.1.valuation_le_one a
    rw [h] at this
    exact (zpow_le_one_iff_right_of_lt_one₀ h0 ht.1).1 this
  lift r to ℕ using hr
  let s : V.1 := ⟨t, (V.1.valuation_le_one_iff _).1 ht.1.le⟩
  have hs0 : s ≠ 0 := fun e => ne_zero_of_isUnif₁₂ ht (congrArg Subtype.val e)
  have hs : Irreducible s := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    ext y
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro hy
      obtain ⟨c, hc⟩ := (V.1.valuation_le_iff _ _).1 (ht.2 _ hy)
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, rfl⟩
      rw [MulMemClass.coe_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (V.1.valuation_le_one c) zero_le ht.1
  rw [zpow_natCast, ← map_pow] at h
  obtain ⟨u, hu⟩ := (V.1.valuation_eq_iff _ _).1 h
  have : a = u * s ^ r := Subtype.ext hu.symm
  rw [this, Ring.ord_mul_of_isUnit_left u.isUnit, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hs0), Ring.ord_of_irreducible hs]
  simp

theorem length_columnLattice_quotient_eq (hF : B.IsFunField ka K) {t : K} (ht : B.IsUnif V t) (H : IsIntegralMatrixAtPlace V (g⁻¹ * h)) (r : ℤ)
    (hr : V.1.valuation (g⁻¹ * h).val.det = V.1.valuation t ^ r) :
    ((Module.length V.1 (ColumnLattice V g ⧸ (ColumnLattice V h).submoduleOf (ColumnLattice V g))).toNat : ℤ) = r := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  let U : Matrix (Fin k) (Fin k) V.1 := fun a b => ⟨_, H a b⟩
  have hU : ∀ w, (fun i => ((U *ᵥ w) i : K)) = (g⁻¹ * h).val *ᵥ fun i => w i := fun w => by
    ext i; simp [mulVec, dotProduct, U]
  have hd : (U.det : K) = (g⁻¹ * h).val.det := V.1.subtype.map_det U
  rw [(Submodule.Quotient.equiv _ (LinearMap.range U.toLin') (ColumnLatticeEquiv V g) ?_).length_eq,
    length_quotient_range_eq_ord_det (Pi.basisFun _ _), LinearMap.det_toLin', toNat_ord_eq_of_valuation_eq_zpow hF ht _ r (hd ▸ hr)]
  · refine Matrix.mulVec_injective_of_det_ne_zero fun e => ?_
    rw [e] at hd
    exact (Matrix.isUnits_det_units _).ne_zero hd.symm
  · ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨ColumnLatticeEquiv V h ⟨v, hv⟩, funext fun i => Subtype.ext ((congrFun (hU _) i).trans ?_)⟩
      show ((g⁻¹ * h).val *ᵥ (h⁻¹.val *ᵥ v.1)) i = (g⁻¹.val *ᵥ v.1) i
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
    · rintro ⟨w, rfl⟩
      refine ⟨(ColumnLatticeEquiv V g).symm _, fun i => ?_, (ColumnLatticeEquiv V g).apply_symm_apply _⟩
      show (h⁻¹.val *ᵥ (g.val *ᵥ fun i => ((U *ᵥ w) i : K))) i ∈ _
      rw [hU, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      simp [mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part16
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
variable {l : ℕ} (E : Dat l)
def PlaceOrbitSet : Finset (IdelicClassFields.Pl E.K) := Finset.univ.image fun x : E.T × E.Γ => x.2 • E.y x.1
abbrev PlaceOrbitElement : Type := {w // w ∈ PlaceOrbitSet E}
theorem mem_placeOrbitSet_iff {w : IdelicClassFields.Pl E.K} : w ∈ PlaceOrbitSet E ↔ ∃ P, ∃ γ : E.Γ, γ • E.y P = w := by
  simp [PlaceOrbitSet]
theorem smul_mem_placeOrbitSet (σ : E.Γ) {w : IdelicClassFields.Pl E.K} (h : w ∈ PlaceOrbitSet E) : σ • w ∈ PlaceOrbitSet E := by
  obtain ⟨P, γ, rfl⟩ := (mem_placeOrbitSet_iff E).1 h
  exact (mem_placeOrbitSet_iff E).2 ⟨P, σ * γ, mul_smul _ _ _⟩
local instance instMulActionPlaceOrbitSet : MulAction E.Γ (PlaceOrbitElement E) where
  smul σ w := ⟨σ • w.1, smul_mem_placeOrbitSet E σ w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul σ τ w := Subtype.ext (mul_smul σ τ w.1)
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instMulActionPlaceOrbitSet
theorem ord_galois_smul_unit (g : E.Γ) (w : IdelicClassFields.Pl E.K) (u : E.Kˣ) : IdelicClassFields.I.og w (E.aK g u) = IdelicClassFields.I.og (g⁻¹ • w) u := by
  have h1 := IdelicClassFields.I.valuation_eq_exp_neg_globalOrd w (E.aK g u)
  have h2 := IdelicClassFields.I.valuation_eq_exp_neg_globalOrd (g⁻¹ • w) u
  rw [E.val_smul, inv_inv] at h2
  have : ((E.aK g u : E.Kˣ) : E.K) = g.1 (u : E.K) := rfl
  rw [this, h2] at h1
  exact neg_injective (WithZero.exp_injective h1).symm
variable (O : Obj E)
theorem mem_sUnits_iff (a : ActionModule E.aK) : a ∈ O.U.comap O.κ ↔ ∀ w, w ∉ PlaceOrbitSet E → IdelicClassFields.I.og w a.val = 0 := by
  rw [Submodule.mem_comap, O.hU]
  refine forall_congr' fun w => ?_
  have : (∀ P (γ : E.Γ), γ • E.y P ≠ w) ↔ w ∉ PlaceOrbitSet E := by
    rw [mem_placeOrbitSet_iff]; push Not; rfl
  rw [this, O.hκ]
  rfl
def ψ : O.U.comap O.κ →ₗ[IntGroupRing E.Γ] Fn (Γ := E.Γ) (PlaceOrbitElement E) :=
  mkLin (AddMonoidHom.mk' (fun a => RepresentationModule.mk _ fun w => IdelicClassFields.I.og w.1 a.1.val)
    fun a b => RepresentationModule.ext (funext fun w => IdelicClassFields.I.globalOrd_mul w.1 a.1.val b.1.val)) fun g a =>
      RepresentationModule.ext (funext fun w => by
        rw [Fn.smul]
        change IdelicClassFields.I.og w.1 (o g • a.1).val = IdelicClassFields.I.og (g⁻¹ • w.1) a.1.val
        rw [ActionModule.val_smul, ord_galois_smul_unit])
theorem ψ_val (a : O.U.comap O.κ) (w : PlaceOrbitElement E) : (ψ E O a).val w = IdelicClassFields.I.og w.1 a.1.val := rfl
theorem mem_ker (a : O.U.comap O.κ) : a ∈ LinearMap.ker (ψ E O) ↔ ∀ w, IdelicClassFields.I.og w a.1.val = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h w => ?_, fun h => RepresentationModule.ext (funext fun w => h w.1)⟩
  by_cases hw : w ∈ PlaceOrbitSet E
  · exact congrFun (congrArg RepresentationModule.val h) ⟨w, hw⟩
  · exact (mem_sUnits_iff E O a.1).1 a.2 w hw
def integerUnitsToSUnits : Additive (𝓞 E.K)ˣ →ₗ[ℤ] O.U.comap O.κ := (AddMonoidHom.mk'
  (fun u => ⟨ActionModule.mk _ (Units.map (algebraMap (𝓞 E.K) E.K).toMonoidHom u.toMul),
    (mem_sUnits_iff E O _).2 fun w _ => IdelicClassFields.I.val_O _ w⟩)
  fun u v => Subtype.ext (ActionModule.ext (by simp [ActionModule.val_add, ActionModule.val_mk]))).toIntLinearMap
theorem integerUnitsInclusion_val (u : Additive (𝓞 E.K)ˣ) :
    (integerUnitsToSUnits E O u).1.val = Units.map (algebraMap (𝓞 E.K) E.K).toMonoidHom u.toMul := rfl
theorem integerUnitsInclusion_injective : Function.Injective (integerUnitsToSUnits E O) := fun u v e => by
  have := congrArg (fun x : O.U.comap O.κ => (x.1.val : E.K)) e
  exact IdelicClassFields.I.unitInclusion_injective (T := (∅ : Set (IdelicClassFields.Pl E.K))) (IdelicClassFields.I.sUnitValue_injective this)
theorem mem_ker_iff_exists_integerUnitsInclusion (a : O.U.comap O.κ) : a ∈ LinearMap.ker (ψ E O) ↔ ∃ u, integerUnitsToSUnits E O u = a := by
  rw [mem_ker]
  refine ⟨fun h => ?_, ?_⟩
  · let x : Additive ((∅ : Set (IdelicClassFields.Pl E.K)).unit E.K) :=
      Additive.ofMul ⟨a.1.val, IdelicClassFields.I.mem_unit.2 fun w _ => h w⟩
    have hx : x ∈ LinearMap.range (IdelicClassFields.I.iO (∅ : Set (IdelicClassFields.Pl E.K))) := by
      rw [IdelicClassFields.I.range_unitInclusion_eq_ker_sUnitOrd]; exact funext fun w => absurd w.2 (Set.notMem_empty _)
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, Subtype.ext (ActionModule.ext (Units.ext (congrArg IdelicClassFields.I.vv hu)))⟩
  · rintro ⟨u, rfl⟩ w
    exact IdelicClassFields.I.val_O _ w
theorem fgE : Module.Finite (IntGroupRing E.Γ) (O.U.comap O.κ) := by
  have : Module.Finite ℤ (O.U.comap O.κ) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker ((ψ E O).restrictScalars ℤ) (IsNoetherian.noetherian _) ?_
    have : (⊤ : Submodule ℤ (O.U.comap O.κ)) ⊓ LinearMap.ker ((ψ E O).restrictScalars ℤ) =
        LinearMap.range (integerUnitsToSUnits E O) := by
      ext a
      rw [top_inf_eq, LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.mem_ker, mem_ker_iff_exists_integerUnitsInclusion]
      rfl
    rw [this, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  exact Module.Finite.of_restrictScalars_finite ℤ _ _
theorem quotFin : Finite (Fn (Γ := E.Γ) (PlaceOrbitElement E) ⧸ LinearMap.range (ψ E O)) := by
  obtain ⟨c, c0, hc⟩ := IdelicClassFields.I.exists_globalOrd_eq_ite (L := E.K)
  choose u hu using hc
  have hmem : ∀ w : PlaceOrbitElement E, (c : ℤ) • dl w ∈ LinearMap.range (ψ E O) := fun w =>
    ⟨⟨ActionModule.mk _ (u w.1), (mem_sUnits_iff E O _).2 fun v hv => by
      rw [ActionModule.val_mk, hu, if_neg]; rintro rfl; exact hv w.2⟩, RepresentationModule.ext (funext fun v => by
        rw [ψ_val, RepresentationModule.val_zsmul, Pi.smul_apply, delta_val₂]
        change IdelicClassFields.I.og v.1 (u w.1) = _
        rw [hu]
        by_cases e : v = w
        · subst e; simp
        · rw [if_neg (fun h => e (Subtype.ext h)), if_neg e, smul_zero])⟩
  have hc : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero c0
  refine Finite.of_surjective (fun r : PlaceOrbitElement E → Fin c =>
    (Submodule.Quotient.mk (∑ w, ((r w : ℕ) : ℤ) • dl w) :
      Fn (Γ := E.Γ) (PlaceOrbitElement E) ⧸ LinearMap.range (ψ E O))) fun x => ?_
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨fun w => ⟨(f.val w % c).toNat, by
    have := Int.emod_nonneg (f.val w) hc.ne'
    have := Int.emod_lt_of_pos (f.val w) hc
    omega⟩, ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
  have e : ∑ w, (((f.val w % c).toNat : ℕ) : ℤ) • dl w - ∑ w, f.val w • dl w =
      ∑ w, (-(f.val w / c)) • ((c : ℤ) • dl (Γ := E.Γ) w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hc.ne'), smul_smul, ← sub_smul]
    congr 1
    rw [Int.emod_def]; ring
  rw [← fn_eq f] at e
  rw [e]
  exact Submodule.sum_mem _ fun w _ => zsmul_mem (hmem w) _
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
theorem lat {M W : Type} [AddCommGroup M] [Module.Finite ℤ M] [Fintype W] (l : M →ₗ[ℤ] W → ℝ)
    (y : W → M) (h0 : ∀ x, ∑ w, l x w = 0) (hneg : ∀ w w', w' ≠ w → l (y w) w' < 0)
    (hr : Module.finrank ℤ M + 1 = Fintype.card W) :
    Function.Injective (Fintype.linearCombination ℤ fun w => ((y w, 1) : M × (Unit → ℤ))) ∧
      Finite ((M × (Unit → ℤ)) ⧸ LinearMap.range
        (Fintype.linearCombination ℤ fun w => ((y w, 1) : M × (Unit → ℤ)))) := by
  set φ : (W → ℤ) →ₗ[ℤ] M × (Unit → ℤ) := Fintype.linearCombination ℤ fun w => (y w, 1) with hφd
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
    have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
      simp only [Filter.eventually_all]
      intro w w' h
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [Iio_mem_nhds (neg_pos.2 (hneg w w' h))] with ε hε
      linarith [Set.mem_Iio.1 hε]
    obtain ⟨ε, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, b, a⟩
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have c1 : ∑ w, c w • y w = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Prod.fst_sum] using congrArg Prod.fst hc
    have c2 : ∑ w, c w = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Prod.snd_sum] using congrFun (congrArg Prod.snd hc) ()
    let A : Matrix W W ℝ := Matrix.of fun w' w => l (y w) w' + ε
    have hA : A.det ≠ 0 := Matrix.det_ne_zero_of_sum_col_pos (fun i j h => he j i h) fun j => by
      simp only [A, Matrix.of_apply, Finset.sum_add_distrib, h0, zero_add]
      exact Finset.sum_pos (fun _ _ => e0) ⟨j, Finset.mem_univ _⟩
    have : A.mulVec (fun w => (c w : ℝ)) = 0 := funext fun w' => by
      have d1 := congrFun (congrArg l c1) w'
      have d2 := congrArg (Int.cast : ℤ → ℝ) c2
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply] at d1
      simp only [zsmul_eq_mul, map_zero, Pi.zero_apply] at d1
      push_cast at d2
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, d2, mul_zero, add_zero, Pi.zero_apply]
      simpa only [mul_comm] using d1
    funext w
    simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA this) w
  refine ⟨hφ, ?_⟩
  refine Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.1 ?_)
  have a := (LinearMap.range φ).finrank_quotient_add_finrank
  have b := (LinearMap.range (LinearMap.inl ℤ M (Unit → ℤ))).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card] at a
  rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, LinearMap.range_inl,
    (LinearMap.quotKerEquivOfSurjective _ LinearMap.snd_surjective).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_unit] at b
  omega
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Classical
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
variable {l : ℕ} (E : Dat l)
@[instance_reducible]
def iAct : MulAction E.Γ (InfinitePlace E.K) where
  smul σ w := w.comap (σ⁻¹).1.toRingHom
  one_smul w := InfinitePlace.ext _ _ fun x => rfl
  mul_smul σ τ w := InfinitePlace.ext _ _ fun x => by
    show w (((σ * τ)⁻¹).1 x) = w ((τ⁻¹).1 ((σ⁻¹).1 x))
    rw [mul_inv_rev]; rfl
attribute [local instance] iAct
theorem iAct_apply (σ : E.Γ) (w : InfinitePlace E.K) (x : E.K) : (σ • w) x = w ((σ⁻¹).1 x) := rfl
def aO (σ : E.Γ) : (𝓞 E.K)ˣ →* (𝓞 E.K)ˣ := Units.map (RingOfIntegers.mapRingHom σ.1.toRingHom).toMonoidHom
theorem coe_integerUnitsAction (σ : E.Γ) (u : (𝓞 E.K)ˣ) : (((aO E σ u : (𝓞 E.K)ˣ) : 𝓞 E.K) : E.K) = σ.1 ((u : 𝓞 E.K) : E.K) :=
  rfl
theorem integerUnitsAction_mul (σ τ : E.Γ) (u : (𝓞 E.K)ˣ) : aO E (σ * τ) u = aO E σ (aO E τ u) :=
  Units.ext (RingOfIntegers.ext rfl)
theorem ex_u' (w : InfinitePlace E.K) : ∃ u : (𝓞 E.K)ˣ, ∀ w', w' ≠ w → Real.log (w' ((u : 𝓞 E.K) : E.K)) < 0 :=
  Units.dirichletUnitTheorem.exists_unit E.K w
def u' (w : InfinitePlace E.K) : (𝓞 E.K)ˣ := (ex_u' E w).choose
def uu (w : InfinitePlace E.K) : (𝓞 E.K)ˣ := ∏ σ : E.Γ, aO E σ (u' E (σ⁻¹ • w))
theorem integerUnitsAction_minkowskiUnit (τ : E.Γ) (w : InfinitePlace E.K) : aO E τ (uu E w) = uu E (τ • w) := by
  simp only [uu, map_prod, ← integerUnitsAction_mul]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => by
    simp [mul_inv_rev, mul_smul]
theorem log_minkowskiUnit_neg_of_ne (w w' : InfinitePlace E.K) (h : w' ≠ w) : Real.log (w' ((uu E w : 𝓞 E.K) : E.K)) < 0 := by
  have e : ((uu E w : 𝓞 E.K) : E.K) = ∏ σ : E.Γ, σ.1 ((u' E (σ⁻¹ • w) : 𝓞 E.K) : E.K) := by
    simp only [uu, Units.coe_prod, map_prod, coe_integerUnitsAction]
  rw [e, map_prod, Real.log_prod]
  · refine Finset.sum_neg (fun σ _ => ?_) Finset.univ_nonempty
    have := (ex_u' E (σ⁻¹ • w)).choose_spec (σ⁻¹ • w') fun e => h (by simpa using congrArg (σ • ·) e)
    rwa [iAct_apply, inv_inv] at this
  · intro σ _
    refine (InfinitePlace.pos_iff.2 ?_).ne'
    simp
def aOh : E.Γ →* MulAut (𝓞 E.K)ˣ where
  toFun σ := { toFun := aO E σ, invFun := aO E σ⁻¹
               left_inv := fun u => by rw [← integerUnitsAction_mul, inv_mul_cancel]; exact Units.ext (RingOfIntegers.ext rfl)
               right_inv := fun u => by rw [← integerUnitsAction_mul, mul_inv_cancel]; exact Units.ext (RingOfIntegers.ext rfl)
               map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun u => Units.ext (RingOfIntegers.ext rfl)
  map_mul' σ τ := MulEquiv.ext fun u => integerUnitsAction_mul E σ τ u
abbrev GlobalUnitsModule : Type := ActionModule (aOh E)
local instance instModuleFiniteIntGlobalUnitsModule : Module.Finite ℤ (GlobalUnitsModule E) := inferInstanceAs (Module.Finite ℤ (Additive (𝓞 E.K)ˣ))
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instModuleFiniteIntGlobalUnitsModule
local instance instModuleFiniteGroupRingGlobalUnitsModule : Module.Finite (IntGroupRing E.Γ) (GlobalUnitsModule E) := Module.Finite.of_restrictScalars_finite ℤ _ _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingRepresentationModule.instModuleFiniteGroupRingGlobalUnitsModule
abbrev T0 : Type := GlobalUnitsModule E × PermutationModule (⊤ : Subgroup E.Γ)
def vv (w : InfinitePlace E.K) : T0 E := (ActionModule.mk _ (uu E w), Submodule.Quotient.mk 1)
theorem smul_minkowskiUnitVector (g : E.Γ) (w : InfinitePlace E.K) : o g • vv E w = vv E (g • w) := by
  refine Prod.ext ?_ ?_
  · change o g • ActionModule.mk _ (uu E w) = ActionModule.mk _ (uu E (g • w))
    exact ActionModule.ext (by rw [ActionModule.val_smul, ActionModule.val_mk, ActionModule.val_mk, ← integerUnitsAction_minkowskiUnit]; rfl)
  · change o g • (Submodule.Quotient.mk 1 : PermutationModule (⊤ : Subgroup E.Γ)) = Submodule.Quotient.mk 1
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, show (1 : IntGroupRing E.Γ) = o 1 from (map_one o).symm]
    exact permutationModule_mk_eq_of_mem (Subgroup.mem_top _)
def Θ : Fn (Γ := E.Γ) (InfinitePlace E.K) →ₗ[IntGroupRing E.Γ] T0 E :=
  mkLin (AddMonoidHom.mk' (fun f => ∑ w, f.val w • vv E w) fun a b => by
    simp only [RepresentationModule.val_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]) fun g f => by
    change ∑ w, (o g • f).val w • vv E w = o g • ∑ w, f.val w • vv E w
    simp only [Fn.smul, Finset.smul_sum, smul_comm (o g) (f.val _), smul_minkowskiUnitVector]
    exact (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun w => by simp).symm
variable (O : Obj E)
def kO : GlobalUnitsModule E →ₗ[IntGroupRing E.Γ] O.U.comap O.κ :=
  mkLin (AddMonoidHom.mk' (fun x : GlobalUnitsModule E => integerUnitsToSUnits E O (Additive.ofMul x.val)) fun a b => by
    rw [ActionModule.val_add, ofMul_mul, map_add]) fun g x => by
    change integerUnitsToSUnits E O (Additive.ofMul (o g • x).val) = o g • integerUnitsToSUnits E O (Additive.ofMul x.val)
    refine Subtype.ext (ActionModule.ext (Units.ext ?_))
    simp only [Submodule.coe_smul, ActionModule.val_smul, integerUnitsInclusion_val]
    rfl
theorem globalUnitsModuleInclusion_injective : Function.Injective (kO E O) := fun a b e =>
  ActionModule.ext (Additive.ofMul.injective (integerUnitsInclusion_injective E O e))
theorem mem_ker_iff_exists_globalUnitsInclusion (a : O.U.comap O.κ) : a ∈ LinearMap.ker (ψ E O) ↔ ∃ x, kO E O x = a := by
  rw [mem_ker_iff_exists_integerUnitsInclusion]
  exact ⟨fun ⟨u, hu⟩ => ⟨ActionModule.mk _ u.toMul, hu⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
theorem euler_additiveInvariant_sUnits_eq_add {h : ModuleCat.{0} (IntGroupRing E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (O.U.comap O.κ)) = h (ModuleCat.of _ (GlobalUnitsModule E)) +
      h (ModuleCat.of _ (Fn (Γ := E.Γ) (PlaceOrbitElement E))) := by
  have := fgE E O
  have h1 := hh.1 (ModuleCat.of _ (GlobalUnitsModule E)) (ModuleCat.of _ (O.U.comap O.κ))
    (ModuleCat.of _ (LinearMap.range (ψ E O))) (kO E O) (ψ E O).rangeRestrict
    this (globalUnitsModuleInclusion_injective E O) (fun y =>
      ⟨fun e => (mem_ker_iff_exists_globalUnitsInclusion E O y).1 (LinearMap.mem_ker.2 (congrArg Subtype.val e)),
        fun hy => Subtype.ext (LinearMap.mem_ker.1 ((mem_ker_iff_exists_globalUnitsInclusion E O y).2 hy))⟩) (ψ E O).surjective_rangeRestrict
  have h2 := add_inj hh (LinearMap.range (ψ E O)).subtype Subtype.val_injective (by
    rw [Submodule.range_subtype]; exact quotFin E O)
  exact h1.trans (congrArg _ h2.symm)
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Classical
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
attribute [local instance] iAct
variable {l : ℕ} (E : Dat l)
def lK : Additive (𝓞 E.K)ˣ →ₗ[ℤ] InfinitePlace E.K → ℝ := (AddMonoidHom.mk'
  (fun x w => w.mult * Real.log (w (x.toMul : E.K))) fun a b => funext fun w => by
    simp [Real.log_mul (Units.pos_at_place _ _).ne' (Units.pos_at_place _ _).ne', mul_add]).toIntLinearMap
def φK : (InfinitePlace E.K → ℤ) →ₗ[ℤ] Additive (𝓞 E.K)ˣ × (Unit → ℤ) :=
  Fintype.linearCombination ℤ fun w => (Additive.ofMul (uu E w), 1)
theorem unitLatticeMap_injective_finite_coker : Function.Injective (φK E) ∧
    Finite ((Additive (𝓞 E.K)ˣ × (Unit → ℤ)) ⧸ LinearMap.range (φK E)) := lat (lK E) (fun w => Additive.ofMul (uu E w)) (fun x => Units.sum_mult_mul_log x.toMul)
  (fun w w' h => mul_neg_of_pos_of_neg (Nat.cast_pos.2 InfinitePlace.mult_pos) (log_minkowskiUnit_neg_of_ne E w w' h))
  (by rw [Units.finrank_eq, Units.rank, Nat.sub_add_cancel Fintype.card_pos])
def J : Additive (𝓞 E.K)ˣ × (Unit → ℤ) →+ T0 E :=
  AddMonoidHom.prodMap (AddMonoidHom.mk' (fun m => ActionModule.mk (aOh E) m.toMul) fun _ _ => rfl)
    (AddMonoidHom.mk' (fun n => n () • Submodule.Quotient.mk 1) fun _ _ => add_smul _ _ _)
theorem J_inj : Function.Injective (J E) := by
  intro x y hxy
  have h1 : (J E x).1 = (J E y).1 := congrArg Prod.fst hxy
  have h2 : (J E x).2 = (J E y).2 := congrArg Prod.snd hxy
  exact Prod.ext (Additive.toMul.injective h1) (funext fun u => (top_bij (Γ := E.Γ)).1 h2)
theorem J_surj : Function.Surjective (J E) := fun t => by
  obtain ⟨n, hn⟩ := (top_bij (Γ := E.Γ)).2 t.2
  exact ⟨(Additive.ofMul t.1.val, fun _ => n), Prod.ext rfl hn⟩
theorem Θ_eq (f : Fn (Γ := E.Γ) (InfinitePlace E.K)) :
    Θ E f = J E (φK E f.val) := by
  have e : φK E f.val = ∑ w, f.val w • ((Additive.ofMul (uu E w), 1) : Additive (𝓞 E.K)ˣ × (Unit → ℤ)) :=
    Fintype.linearCombination_apply _ _ _
  rw [e, map_sum]
  show ∑ w, f.val w • vv E w = _
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul]
  congr 1
  exact Prod.ext rfl (by simp [J, vv])
theorem Θ_inj : Function.Injective (Θ E) := by
  intro a b e
  rw [Θ_eq, Θ_eq] at e
  exact RepresentationModule.ext ((unitLatticeMap_injective_finite_coker E).1 ((J_inj E) e))
theorem Θ_fin : Finite (T0 E ⧸ LinearMap.range (Θ E)) := by
  have hQ := (unitLatticeMap_injective_finite_coker E).2
  let rep : (Additive (𝓞 E.K)ˣ × (Unit → ℤ)) ⧸ LinearMap.range (φK E) → Additive (𝓞 E.K)ˣ × (Unit → ℤ) :=
    fun q => (Submodule.Quotient.mk_surjective _ q).choose
  refine Finite.of_surjective (fun q => (Submodule.Quotient.mk (J E (rep q)) :
    T0 E ⧸ LinearMap.range (Θ E))) fun x => ?_
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := J_surj E t
  refine ⟨Submodule.Quotient.mk z, ?_⟩
  have hz := (Submodule.Quotient.mk_surjective (LinearMap.range (φK E)) (Submodule.Quotient.mk z)).choose_spec
  obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _).1 hz
  show Submodule.Quotient.mk (J E (rep _)) = _
  rw [Submodule.Quotient.eq]
  refine ⟨RepresentationModule.mk _ c, ?_⟩
  rw [Θ_eq, RepresentationModule.val_mk, hc, map_sub]
theorem eulB {h : ModuleCat.{0} (IntGroupRing E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (Fn (Γ := E.Γ) (InfinitePlace E.K))) =
      h (ModuleCat.of _ (GlobalUnitsModule E)) + h (ModuleCat.of _ (PermutationModule (⊤ : Subgroup E.Γ))) :=
  (add_inj hh (Θ E) (Θ_inj E) (Θ_fin E)).symm.trans (add_prod hh)
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Classical ComplexConjugate
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
attribute [local instance] iAct
variable {l : ℕ} (E : Dat l)
def φj (j : InfinitePlace E.F) : Qb →+* ℂ := (E.hc j).choose
theorem φj_F (j : InfinitePlace E.F) : InfinitePlace.mk ((φj E j).comp (algebraMap E.F Qb)) = j :=
  (E.hc j).choose_spec.1
theorem φj_c (j : InfinitePlace E.F) (z : Qb) : φj E j ((E.c j : G) z) = conj (φj E j z) :=
  (E.hc j).choose_spec.2 z
def wj (j : InfinitePlace E.F) : InfinitePlace E.K := InfinitePlace.mk ((φj E j).comp (algebraMap E.K Qb))
theorem smul_infinitePlaceAbove_apply (g : Gal E.F) (j : InfinitePlace E.F) (x : E.K) :
    (E.p g • wj E j) x = ‖φj E j (((g : G)⁻¹ : G) (x : Qb))‖ := by
  rw [iAct_apply, ← map_inv]
  show ‖φj E j (((E.p g⁻¹).1 x : E.K) : Qb)‖ = _
  rw [E.p_val]; rfl
theorem ex_aut (φ Φ : Qb →+* ℂ) : ∃ g : G, ∀ z, φ (g z) = Φ z := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ : Qb →ₐ[ℚ] ℂ := Φ.toRatAlgHom
  exact ⟨ψ.restrictNormal' Qb, fun x => ψ.restrictNormal_commutes Qb x⟩
theorem eq_of_smul_infinitePlaceAbove_eq (i i' : InfinitePlace E.F) (γ : E.Γ) (h : γ • wj E i = wj E i') : i = i' := by
  obtain ⟨g, rfl⟩ := E.p_surj γ
  rw [← φj_F E i, ← φj_F E i']
  refine InfinitePlace.ext _ _ fun x => ?_
  have := congrArg (fun w : InfinitePlace E.K => w ⟨x, E.gal.1 x.2⟩) h
  simp only [smul_infinitePlaceAbove_apply] at this
  rw [show ((g : G)⁻¹ : G) (x : Qb) = x from mem_Gal.1 (inv_mem g.2) x x.2] at this
  exact this
theorem stabilizer_infinitePlaceAbove (j : InfinitePlace E.F) :
    MulAction.stabilizer E.Γ (wj E j) = Subgroup.zpowers (E.p (E.c j)) := by
  have c2 : (E.c j : G) * E.c j = 1 := WeilGroupLocal.F.conj_sq (E.hc j)
  have ci : ((E.c j : G)⁻¹ : G) = E.c j := inv_eq_of_mul_eq_one_right c2
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ?_)
  · intro σ hσ
    obtain ⟨g, rfl⟩ := E.p_surj σ
    have h : InfinitePlace.mk (((φj E j).comp (algebraMap E.K Qb)).comp ((E.p g)⁻¹).1.toRingHom) =
        InfinitePlace.mk ((φj E j).comp (algebraMap E.K Qb)) := hσ
    rcases InfinitePlace.mk_eq_iff.1 h with e | e
    · have : (E.p g)⁻¹ = 1 := Subtype.ext (RingEquiv.ext fun x =>
        ((φj E j).comp (algebraMap E.K Qb)).injective (RingHom.congr_fun e x))
      rw [inv_eq_one.1 this]; exact one_mem _
    · have : (E.p g)⁻¹ = E.p (E.c j) := Subtype.ext (RingEquiv.ext fun x => by
        refine ((φj E j).comp (algebraMap E.K Qb)).injective ?_
        have e1 := RingHom.congr_fun e x
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at e1
        rw [RingHom.comp_apply, RingHom.comp_apply]
        change φj E j (((E.p g)⁻¹).1 x : Qb) = φj E j (((E.p (E.c j)).1 x : E.K) : Qb)
        rw [E.p_val, φj_c]
        have e2 := congrArg conj e1
        rw [RCLike.conj_conj] at e2
        exact e2)
      rw [← inv_inv (E.p g), this]
      exact inv_mem (Subgroup.mem_zpowers _)
  · refine InfinitePlace.ext _ _ fun x => ?_
    rw [smul_infinitePlaceAbove_apply, ci, φj_c, Complex.norm_conj]
    exact (InfinitePlace.apply ((φj E j).comp (algebraMap E.K Qb)) x).symm
theorem exists_smul_infinitePlaceAbove_eq (w : InfinitePlace E.K) : ∃ j, ∃ σ : E.Γ, σ • wj E j = w := by
  let incl : E.F →+* E.K := (IntermediateField.inclusion E.gal.1).toRingHom
  obtain ⟨Φ, hΦ⟩ := TB9.exists_ext E.K w.embedding
  have hj : InfinitePlace.mk (Φ.comp (algebraMap E.F Qb)) = w.comap incl := by
    conv_rhs => rw [← InfinitePlace.mk_embedding w]
    rw [InfinitePlace.comap_mk]
    congr 1
    exact RingHom.ext fun x => hΦ (incl x)
  obtain ⟨Φ0, h0F, h0w⟩ : ∃ Φ0 : Qb →+* ℂ, (∀ x : E.F, Φ0 x = φj E (w.comap incl) x) ∧
      ∀ x : E.K, ‖Φ0 x‖ = w x := by
    rcases InfinitePlace.mk_eq_iff.1 (hj.trans (φj_F E _).symm) with e | e
    · exact ⟨Φ, fun x => RingHom.congr_fun e x, fun x => by
        rw [hΦ]; exact InfinitePlace.norm_embedding_eq w x⟩
    · exact ⟨(starRingEnd ℂ).comp Φ, fun x => RingHom.congr_fun e x, fun x => by
        rw [RingHom.comp_apply, Complex.norm_conj, hΦ]; exact InfinitePlace.norm_embedding_eq w x⟩
  obtain ⟨g, hg⟩ := ex_aut (φj E (w.comap incl)) Φ0
  have hgF : g ∈ Gal E.F := mem_Gal.2 fun x hx =>
    (φj E (w.comap incl)).injective ((hg x).trans (h0F ⟨x, hx⟩))
  refine ⟨w.comap incl, (E.p ⟨g, hgF⟩)⁻¹, InfinitePlace.ext _ _ fun x => ?_⟩
  rw [iAct_apply, inv_inv]
  show ‖φj E (w.comap incl) (((E.p ⟨g, hgF⟩).1 x : E.K) : Qb)‖ = w x
  rw [E.p_val]
  exact (congrArg norm (hg x)).trans (h0w x)
end GroupRingRepresentationModule
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Classical
open TB9 TC9 WeilGroupLocal NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingRepresentationModule
attribute [local instance] iAct
variable {l : ℕ} (E : Dat l)
def yS (i : E.T) : PlaceOrbitElement E := ⟨E.y i, (mem_placeOrbitSet_iff E).2 ⟨i, 1, one_smul _ _⟩⟩
theorem stabilizer_orbitRepresentative_eq (i : E.T) : MulAction.stabilizer E.Γ (yS E i) = MulAction.stabilizer E.Γ (E.y i) := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
theorem euler_additiveInvariant_functions_finitePlaces {h : ModuleCat.{0} (IntGroupRing E.Γ) → ℤ} (hh : Add h)
    (hy : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i') :
    h (ModuleCat.of _ (Fn (Γ := E.Γ) (PlaceOrbitElement E))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule (MulAction.stabilizer E.Γ (E.y i)))) := by
  have e := LinearEquiv.ofBijective (Ψ (Γ := E.Γ) (yS E))
    (Ψ_bij _ (fun i i' γ h => hy i i' γ (congrArg Subtype.val h)) fun u => by
      obtain ⟨i, γ, hu⟩ := (mem_placeOrbitSet_iff E).1 u.2
      exact ⟨i, γ, Subtype.ext hu⟩)
  rw [← add_iso hh e, add_pi hh]
  exact Finset.sum_congr rfl fun i _ => by rw [stabilizer_orbitRepresentative_eq]
theorem euler_additiveInvariant_functions_infinitePlaces {h : ModuleCat.{0} (IntGroupRing E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (Fn (Γ := E.Γ) (InfinitePlace E.K))) =
      ∑ j, h (ModuleCat.of _ (PermutationModule (Subgroup.zpowers (E.p (E.c j))))) := by
  have e := LinearEquiv.ofBijective (Ψ (Γ := E.Γ) (wj E)) (Ψ_bij _ (eq_of_smul_infinitePlaceAbove_eq E) (exists_smul_infinitePlaceAbove_eq E))
  rw [← add_iso hh e, add_pi hh]
  exact Finset.sum_congr rfl fun j _ => by rw [stabilizer_infinitePlaceAbove]
end GroupRingRepresentationModule
theorem moduleFinite_sUnits_intGroupRing {l : ℕ} (E : Dat l) (O : Obj E) : Module.Finite (IntGroupRing E.Γ) (O.U.comap O.κ) := GroupRingRepresentationModule.fgE E O
theorem f_euler {l : ℕ} (E : Dat l) (O : Obj E)
    (hstab : ∀ i, MulAction.stabilizer E.Γ (E.y i) = (E.D i).map E.p)
    (hy : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i') :
    ∀ h, Add (Γ := E.Γ) h → h (ModuleCat.of _ (O.U.comap O.κ)) +
      h (ModuleCat.of _ (PermutationModule (⊤ : Subgroup E.Γ))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule ((E.D i).map E.p))) +
        ∑ j, h (ModuleCat.of _ (PermutationModule (Subgroup.zpowers (E.p (E.c j))))) := by
  intro h hh
  have a := GroupRingRepresentationModule.euler_additiveInvariant_sUnits_eq_add E O hh
  have b := GroupRingRepresentationModule.eulB E hh
  have c := GroupRingRepresentationModule.euler_additiveInvariant_functions_infinitePlaces E hh
  have d := GroupRingRepresentationModule.euler_additiveInvariant_functions_finitePlaces E hh hy
  have d' : ∑ i, h (ModuleCat.of _ (PermutationModule (MulAction.stabilizer E.Γ (E.y i)))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule ((E.D i).map E.p))) := Finset.sum_congr rfl fun i _ => by rw [hstab]
  omega
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l}
theorem loc_key {w : IdelicClassFields.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (S : Subgroup E.Γ)
    (hS : S ≤ MulAction.stabilizer E.Γ w) :
    ∃ au : E.Γ → AdicCompletionAt w →+* AdicCompletionAt w, (∀ σ ∈ S, IsCompletionExtension σ.1.toRingHom (au σ)) ∧
    (∀ c ∈ LocalUnitGroup w, (∀ σ ∈ S, un (au σ) c = c) →
      ∃ b ∈ LocalUnitGroup w, c = ∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) b) ∧
    (∀ c ∈ LocalUnitGroup w, ∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) c = 1 →
      c ∈ Subgroup.closure {z | ∃ σ ∈ S, ∃ b ∈ LocalUnitGroup w, z = un (au σ) b / b}) := by
  let x := xs S w
  let y := ptV E.K w
  have le := fixedFieldPoint_le S w
  obtain ⟨f, hf⟩ := (WeilGroupLocal.F.ext x y le).exists
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := IdelicClassFields.locGal x y le (fixedFieldPoint_conj_mem_decomposition S w) f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  let au : E.Γ → AdicCompletionAt w →+* AdicCompletionAt w := fun σ =>
    if h : σ • w = w then (placeLiesOver_self_of_smul_eq h).ex.choose else RingHom.id _
  have auxiliaryRing_ex : ∀ σ ∈ S, IsCompletionExtension σ.1.toRingHom (au σ) := fun σ hσ => by
    have h : σ • w = w := hS hσ
    simp only [au, dif_pos h]; exact (placeLiesOver_self_of_smul_eq h).ex.choose_spec
  have dF : ∀ d : x.D, (d : G) ∈ Gal E.F := fun d => ((mem_fixedFieldPoint_decomposition_iff S w).1 d.2).2.1
  have dS : ∀ d : x.D, E.p ⟨d, dF d⟩ ∈ S := fun d => coe_mem_galoisPreimage_iff.1 ((mem_fixedFieldPoint_decomposition_iff S w).1 d.2).2
  have L6 : ∀ d : x.D, (r d).toAlgHom.toRingHom = au (E.p ⟨d, dF d⟩) := fun d =>
    IsCompletionExtension.uniq ⟨cont_iso (E := E) _ (rv d), fun a => rc d a _ (E.p_val ⟨d, dF d⟩ a)⟩ (auxiliaryRing_ex _ (dS d))
  have exd : ∀ σ : S, ∃ d : x.D, E.p ⟨d, dF d⟩ = σ := fun σ => by
    obtain ⟨d, hd, e⟩ := exists_decomposition_lift_of_le_stabilizer S hS σ.2
    exact ⟨⟨d, hd⟩, e⟩
  let φ : S → (y.K ≃ₐ[x.K] y.K) := fun σ => r (exd σ).choose
  have φau : ∀ σ : S, (φ σ).toAlgHom.toRingHom = au σ := fun σ =>
    (L6 _).trans (congrArg au (exd σ).choose_spec)
  have au_inj : ∀ σ τ : S, au σ = au τ → σ = τ := fun σ τ h => Subtype.ext (Subtype.ext
    (RingEquiv.ext fun a => (algebraMap E.K (AdicCompletionAt w)).injective (by
      have h1 := (auxiliaryRing_ex σ σ.2).2 a
      have h2 := (auxiliaryRing_ex τ τ.2).2 a
      rw [h] at h1
      exact h1.symm.trans h2)))
  have φ_bij : Function.Bijective φ := ⟨fun σ τ h => au_inj σ τ ((φau σ).symm.trans
    ((congrArg (fun t : y.K ≃ₐ[x.K] y.K => t.toAlgHom.toRingHom) h).trans (φau τ))), fun τ => by
      obtain ⟨d, rfl⟩ := rs τ
      refine ⟨⟨_, dS d⟩, AlgEquiv.ext fun b => ?_⟩
      exact DFunLike.congr_fun ((φau ⟨_, dS d⟩).trans (L6 d).symm) b⟩
  have hprod : ∀ b : (AdicCompletionAt w)ˣ, ∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) b =
      ∏ τ : (y.K ≃ₐ[x.K] y.K), un τ.toAlgHom.toRingHom b := fun b => by
    rw [Finset.prod_subtype (Finset.univ.filter (· ∈ S)) (p := (· ∈ S)) (by simp)]
    rw [← φ_bij.prod_comp (fun τ : (y.K ≃ₐ[x.K] y.K) => un τ.toAlgHom.toRingHom b)]
    exact Finset.prod_congr rfl fun σ _ => (congrArg (fun q => un q b) (φau σ)).symm
  have iso : ∀ (τ : y.K ≃ₐ[x.K] y.K) b, Valued.v (τ b) = Valued.v b := fun τ b => by
    obtain ⟨d, rfl⟩ := rs τ; exact rv d b
  have ov : Ov (inc le.1) x.v y.v := liesOver_of_smul_prime (inc le.1) 1 (fun a => rfl) (by rw [one_smul]; rfl)
  have A' : ∀ c ∈ LocalUnitGroup w, (∀ τ : (y.K ≃ₐ[x.K] y.K), τ c.val = c.val) →
      ∃ b ∈ LocalUnitGroup w, c = ∏ τ : (y.K ≃ₐ[x.K] y.K), un τ.toAlgHom.toRingHom b := fun c hc hfix => by
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := x.K) (E := y.K) c.val).2 hfix
    have z0 : z ≠ 0 := by
      rintro rfl; rw [map_zero] at hz; exact c.ne_zero hz.symm
    obtain ⟨e0, he0, hv⟩ := e.val ov
    have hzv : Units.mk0 z z0 ∈ LocalUnitGroup x.v := mem_localUnitGroup_iff_valued.2 (eq_one_of_valuation_pow_eq_one he0 (by
      rw [Units.val_mk0, ← hv]; change Valued.v (algebraMap x.K y.K z) = 1; rw [hz]; exact mem_localUnitGroup_iff_valued.1 hc))
    obtain ⟨b, hb⟩ := IdelicClassFields.locUnr IdelicClassFields.herbrand_holds x y le (fixedFieldPoint_inertia_le_decomposition S hw) _ hzv
    rw [localNorm_eq_of_isCompletionExtension le.1 e, Units.val_mk0] at hb
    have hc' : c.val = ∏ τ : (y.K ≃ₐ[x.K] y.K), τ (b : y.K) := by
      rw [← hz, hb, Algebra.norm_eq_prod_automorphisms]
    have hbv : Valued.v b.val ^ Fintype.card (y.K ≃ₐ[x.K] y.K) = 1 := by
      have h2 : Valued.v (∏ τ : (y.K ≃ₐ[x.K] y.K), τ b.val) =
          ∏ τ : (y.K ≃ₐ[x.K] y.K), Valued.v (τ b.val) := map_prod _ _ _
      simp only [iso, Finset.prod_const, Finset.card_univ] at h2
      have h3 : Valued.v (∏ τ : (y.K ≃ₐ[x.K] y.K), τ b.val) = 1 := by
        rw [← hc']; exact mem_localUnitGroup_iff_valued.1 hc
      exact h2.symm.trans h3
    refine ⟨b, mem_localUnitGroup_iff_valued.2 (eq_one_of_valuation_pow_eq_one Fintype.card_ne_zero hbv), Units.ext ?_⟩
    rw [hc', Units.coe_prod]
    rfl
  refine ⟨au, auxiliaryRing_ex, fun c hc hfix => ?_, fun c hc hn => ?_⟩
  · obtain ⟨b, hb, e1⟩ := A' c hc fun τ => by
      obtain ⟨σ, rfl⟩ := φ_bij.2 τ
      have := congrArg Units.val (hfix σ σ.2)
      rw [← φau σ] at this
      exact this
    exact ⟨b, hb, e1.trans (hprod b).symm⟩
  · obtain ⟨s, hs, hcy⟩ := IdelicClassFields.Loc.unr_cyc le (fixedFieldPoint_inertia_le_decomposition S hw)
    let σ0 := r ⟨s, hs⟩
    have hσ0 : ∀ τ, τ ∈ Subgroup.zpowers σ0 := fun τ => by
      obtain ⟨g, rfl⟩ := rs τ
      obtain ⟨n, hn⟩ := hcy g g.2
      have := (rk (((⟨s, hs⟩ : x.D) ^ n)⁻¹ * g)).2 (by simpa using hn)
      rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at this
      exact ⟨n, this⟩
    have h1 := IdelicClassFields.Loc.herbrandQuotient_localUnits_eq_one (v := x.v) (w := y.v) IdelicClassFields.herbrand_holds iso hσ0
    have h0 : (IdelicClassFields.Loc.ff (IdelicClassFields.Loc.aO iso) σ0).ker ≤ (IdelicClassFields.Loc.gg (IdelicClassFields.Loc.aO iso)).range := fun c hc => by
      change IdelicClassFields.Loc.ff (IdelicClassFields.Loc.aO iso) σ0 c = 1 at hc
      rw [IdelicClassFields.Loc.differenceHom_apply, div_eq_one] at hc
      have fx : σ0 c.1.val = c.1.val := congrArg (fun t : LocalUnitGroup y.v => t.1.val) hc
      let St : Subgroup (y.K ≃ₐ[x.K] y.K) := MulAction.stabilizer _ (c.1.val : y.K)
      have hst : σ0 ∈ St := fx
      obtain ⟨b, hb, e1⟩ := A' c.1 c.2 fun τ => (Subgroup.zpowers_le.2 hst) (hσ0 τ)
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      rw [IdelicClassFields.Loc.groupNormHom_apply, SubmonoidClass.coe_finsetProd]
      exact e1.symm
    rw [IdelicClassFields.Loc.hq, Subgroup.relIndex_eq_one.2 h0, Nat.cast_one, one_div, inv_eq_one, Nat.cast_eq_one,
      Subgroup.relIndex_eq_one] at h1
    have hk : (⟨c, hc⟩ : LocalUnitGroup w) ∈ (IdelicClassFields.Loc.gg (IdelicClassFields.Loc.aO iso)).ker := by
      change IdelicClassFields.Loc.gg (IdelicClassFields.Loc.aO iso) ⟨c, hc⟩ = 1
      rw [IdelicClassFields.Loc.groupNormHom_apply]
      refine Subtype.ext ?_
      rw [SubmonoidClass.coe_finsetProd, OneMemClass.coe_one]
      exact (hprod c).symm.trans hn
    obtain ⟨b, hb⟩ := h1 hk
    rw [IdelicClassFields.Loc.differenceHom_apply] at hb
    refine Subgroup.subset_closure ⟨_, dS ⟨s, hs⟩, b.1, b.2, ?_⟩
    rw [← L6]
    exact (congrArg Subtype.val hb).symm
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l} (O : Obj E)
def atPlace₃ (w : IdelicClassFields.Pl E.K) (c : (AdicCompletionAt w)ˣ) : ActionModule O.aJ := ActionModule.mk _ (atI w c).2
theorem finiteComponent_singleAt_self (w : IdelicClassFields.Pl E.K) (c : (AdicCompletionAt w)ˣ) : evI w (1, (atPlace₃ O w c).val) = c := by
  rw [atPlace₃, ActionModule.val_mk, one_at]; exact (isLocalIdeleAt_localIdele _ _).self
theorem finiteComponent_singleAt_of_ne {w u : IdelicClassFields.Pl E.K} (h : u ≠ w) (c : (AdicCompletionAt w)ˣ) : evI u (1, (atPlace₃ O w c).val) = 1 := by
  rw [atPlace₃, ActionModule.val_mk, one_at]; exact (isLocalIdeleAt_localIdele _ _).ne h
theorem singleAtPlace_mul (w : IdelicClassFields.Pl E.K) (c d : (AdicCompletionAt w)ˣ) : atPlace₃ O w (c * d) = atPlace₃ O w c + atPlace₃ O w d :=
  ActionModule.ext (by rw [atPlace₃, atPlace₃, atPlace₃, ActionModule.val_add, ActionModule.val_mk, ActionModule.val_mk, ActionModule.val_mk, map_mul]; rfl)
theorem atPlace_one (w : IdelicClassFields.Pl E.K) : atPlace₃ O w 1 = 0 :=
  ActionModule.ext (by rw [atPlace₃, ActionModule.val_mk, map_one]; rfl)
theorem singleAtPlace_inv (w : IdelicClassFields.Pl E.K) (c : (AdicCompletionAt w)ˣ) : atPlace₃ O w c⁻¹ = -atPlace₃ O w c :=
  ActionModule.ext (by rw [atPlace₃, atPlace₃, ActionModule.val_neg, ActionModule.val_mk, ActionModule.val_mk, map_inv]; rfl)
theorem singleAtPlace_div (w : IdelicClassFields.Pl E.K) (c d : (AdicCompletionAt w)ˣ) : atPlace₃ O w (c / d) = atPlace₃ O w c - atPlace₃ O w d := by
  rw [div_eq_mul_inv, singleAtPlace_mul, singleAtPlace_inv, sub_eq_add_neg]
theorem singleAtPlace_injective (w : IdelicClassFields.Pl E.K) {c d : (AdicCompletionAt w)ˣ} (h : atPlace₃ O w c = atPlace₃ O w d) : c = d := by
  rw [← finiteComponent_singleAt_self O w c, ← finiteComponent_singleAt_self O w d, h]
theorem singleAtPlace_prod (w : IdelicClassFields.Pl E.K) (s : Finset E.Γ) (f : E.Γ → (AdicCompletionAt w)ˣ) :
    atPlace₃ O w (∏ i ∈ s, f i) = ∑ i ∈ s, atPlace₃ O w (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, atPlace_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, singleAtPlace_mul, ih]
theorem placeProjection_singlePlaceElement (w : IdelicClassFields.Pl E.K) (c : (AdicCompletionAt w)ˣ) : O.pr w (atPlace₃ O w c) = atPlace₃ O w c :=
  idele_ext₄ O fun u => by
    by_cases h : u = w
    · subst h; rw [finiteComponent_placeProjection_self]
    · rw [finiteComponent_placeProjection_of_ne O h, finiteComponent_singleAt_of_ne O h]
theorem atPlace_mem_U {w : IdelicClassFields.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) {c : (AdicCompletionAt w)ˣ} (hc : c ∈ LocalUnitGroup w) :
    atPlace₃ O w c ∈ O.U := (O.hU _).2 fun u _ => by
  by_cases h : u = w
  · subst h; rw [finiteComponent_singleAt_self]; exact hc
  · rw [finiteComponent_singleAt_of_ne O h]; exact one_mem _
theorem eq_singlePlaceElement_of_placeProjection_eq {w : IdelicClassFields.Pl E.K} {a : ActionModule O.aJ} (h : O.pr w a = a) : a = atPlace₃ O w (evI w (1, a.val)) :=
  h.symm.trans (ActionModule.ext (O.hpr w a))
theorem smul_singlePlaceElement_of_fixes_place {w : IdelicClassFields.Pl E.K} {σ : E.Γ} (hσ : σ • w = w) {f : AdicCompletionAt w →+* AdicCompletionAt w}
    (hf : IsCompletionExtension σ.1.toRingHom f) (c : (AdicCompletionAt w)ˣ) : o σ • atPlace₃ O w c = atPlace₃ O w (un f c) :=
  ActionModule.ext (by rw [atPlace₃, atPlace₃, ActionModule.val_smul, ActionModule.val_mk, ActionModule.val_mk]; exact finiteIdeleAction_singleIdele O σ (placeLiesOver_self_of_smul_eq hσ) hf c)
end ProjectiveDimensionLeOneAt
open ProjectiveDimensionLeOneAt
variable {l : ℕ}
theorem f_unr (E : Dat l) (O : Obj E) : ∀ w, (∀ i (γ : E.Γ), γ • E.y i ≠ w) →
    ∀ S ≤ MulAction.stabilizer E.Γ w,
    (∀ a ∈ O.U, O.pr w a = a → (∀ g ∈ S, o g • a = a) → ∃ b ∈ O.U, O.pr w b = b ∧ a = SubgroupNormElement S • b) ∧
    ∀ a ∈ O.U, O.pr w a = a → SubgroupNormElement S • a = 0 →
      a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ O.U, O.pr w b = b ∧ x = o g • b - b} := by
  intro w hw S hS
  obtain ⟨au, hau, hA, hB⟩ := loc_key hw S hS
  have hcU : ∀ a ∈ O.U, evI w (1, a.val) ∈ LocalUnitGroup w := fun a ha => (O.hU a).1 ha w hw
  have nm : ∀ c : (AdicCompletionAt w)ˣ, SubgroupNormElement S • atPlace₃ O w c = atPlace₃ O w (∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) c) :=
    fun c => by
      rw [singleAtPlace_prod, SubgroupNormElement, Finset.sum_smul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ' : σ ∈ S := (Finset.mem_filter.1 hσ).2
      exact smul_singlePlaceElement_of_fixes_place O (hS hσ') (hau σ hσ') c
  refine ⟨fun a ha hp hinv => ?_, fun a ha hp hn => ?_⟩
  · set c := evI w (1, a.val)
    have ea := eq_singlePlaceElement_of_placeProjection_eq O hp
    obtain ⟨b, hb, e1⟩ := hA c (hcU a ha) fun σ hσ => by
      have := hinv σ hσ
      rw [ea, smul_singlePlaceElement_of_fixes_place O (hS hσ) (hau σ hσ)] at this
      exact singleAtPlace_injective O w this
    refine ⟨atPlace₃ O w b, atPlace_mem_U O hw hb, placeProjection_singlePlaceElement O w b, ?_⟩
    rw [nm, ← e1]; exact ea
  · set c := evI w (1, a.val)
    have ea := eq_singlePlaceElement_of_placeProjection_eq O hp
    rw [ea, nm, ← atPlace_one O w] at hn
    have hc := hB c (hcU a ha) (singleAtPlace_injective O w hn)
    rw [ea]
    refine Subgroup.closure_induction (p := fun z _ => atPlace₃ O w z ∈ AddSubgroup.closure
      {x | ∃ g ∈ S, ∃ b ∈ O.U, O.pr w b = b ∧ x = o g • b - b}) ?_ ?_ ?_ ?_ hc
    · rintro z ⟨σ, hσ, b, hb, rfl⟩
      refine AddSubgroup.subset_closure ⟨σ, hσ, atPlace₃ O w b, atPlace_mem_U O hw hb, placeProjection_singlePlaceElement O w b, ?_⟩
      rw [singleAtPlace_div, smul_singlePlaceElement_of_fixes_place O (hS hσ) (hau σ hσ)]
    · rw [atPlace_one]; exact zero_mem _
    · intro x y _ _ hx hy
      rw [singleAtPlace_mul]; exact add_mem hx hy
    · intro x _ hx
      rw [singleAtPlace_inv]; exact neg_mem hx
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
section tr
variable {G₁ G₂ A : Type} [Group G₁] [Group G₂] [CommGroup A]
def ext1 {H : Subgroup G₁} (χ : H →* A) (x : G₁) : A := if h : x ∈ H then χ ⟨x, h⟩ else 1
theorem ext1_of {H : Subgroup G₁} (χ : H →* A) {x : G₁} (h : x ∈ H) : ext1 χ x = χ ⟨x, h⟩ := dif_pos h
theorem tr_formula {H : Subgroup G₁} [H.FiniteIndex] (χ : H →* A) (f : G₁ ⧸ H → G₁)
    (hf : ∀ q, (f q : G₁ ⧸ H) = q) (g : G₁) :
    χ.transfer g = (let _ := H.fintypeQuotientOfFiniteIndex;
      ∏ q : G₁ ⧸ H, ext1 χ ((f q)⁻¹ * (g * f (g⁻¹ • q)))) := by
  let Tr : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have key : ∀ q, (Tr.2.leftQuotientEquiv q : G₁) = f q := fun q =>
    Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  rw [MonoidHom.transfer_def χ Tr g]
  simp only [Subgroup.leftTransversals.diff]
  refine Finset.prod_congr rfl fun q _ => ?_
  have e : ((Tr.2.leftQuotientEquiv q : G₁)⁻¹ * ((g • Tr).2.leftQuotientEquiv q : G₁)) =
      (f q)⁻¹ * (g * f (g⁻¹ • q)) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, key, key]; rfl
  have : ∀ (x y : G₁) (hx : x ∈ H), x = y → χ ⟨x, hx⟩ = ext1 χ y := by
    rintro x y hx rfl; exact (ext1_of χ hx).symm
  exact this _ _ _ e
theorem transfer_iso (e : G₁ ≃* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} [H₁.FiniteIndex]
    [H₂.FiniteIndex] (hH : ∀ g, g ∈ H₁ ↔ e g ∈ H₂) (χ₁ : H₁ →* A) (χ₂ : H₂ →* A)
    (hχ : ∀ (h : H₁) (h' : H₂), (h' : G₂) = e h → χ₁ h = χ₂ h') (g : G₁) :
    χ₂.transfer (e g) = χ₁.transfer g := by
  have hr : ∀ a b : G₁, (QuotientGroup.leftRel H₁) a b ↔ (QuotientGroup.leftRel H₂) (e a) (e b) :=
    fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hH, map_mul, map_inv]
  let qe : G₁ ⧸ H₁ ≃ G₂ ⧸ H₂ := Quotient.congr e.toEquiv hr
  have qe_mk : ∀ a : G₁, qe (a : G₁ ⧸ H₁) = (e a : G₂ ⧸ H₂) := fun a => rfl
  have qe_smul_eq_map_smul : ∀ (a : G₁) q, qe (a • q) = e a • qe q := fun a q => by
    induction q using QuotientGroup.induction_on with
    | H b =>
      show qe ((a * b : G₁) : G₁ ⧸ H₁) = _
      rw [qe_mk, qe_mk, map_mul]; rfl
  let f₁ : G₁ ⧸ H₁ → G₁ := fun q => q.out
  have hf₁ : ∀ q, (f₁ q : G₁ ⧸ H₁) = q := fun q => q.out_eq'
  let f₂ : G₂ ⧸ H₂ → G₂ := fun q => e (f₁ (qe.symm q))
  have hf₂ : ∀ q, (f₂ q : G₂ ⧸ H₂) = q := fun q => by
    rw [← qe_mk, hf₁, Equiv.apply_symm_apply]
  have hext : ∀ x : G₁, ext1 χ₂ (e x) = ext1 χ₁ x := fun x => by
    by_cases hx : x ∈ H₁
    · rw [ext1_of χ₁ hx, ext1_of χ₂ ((hH x).1 hx)]
      exact (hχ _ _ rfl).symm
    · rw [ext1, ext1, dif_neg hx, dif_neg fun h => hx ((hH x).2 h)]
  rw [tr_formula χ₂ f₂ hf₂, tr_formula χ₁ f₁ hf₁]
  let _ := H₁.fintypeQuotientOfFiniteIndex
  let _ := H₂.fintypeQuotientOfFiniteIndex
  simp only []
  refine Fintype.prod_equiv qe.symm _ _ fun q => ?_
  obtain ⟨q₁, rfl⟩ := qe.surjective q
  have h1 : (e g)⁻¹ • qe q₁ = qe (g⁻¹ • q₁) := by rw [qe_smul_eq_map_smul, map_inv]
  simp only [f₂, h1, Equiv.symm_apply_apply]
  rw [← map_inv, ← map_mul, ← map_mul, hext]
theorem transfer_map {B : Type} [CommGroup B] {H : Subgroup G₁} [H.FiniteIndex] (χ : H →* A)
    (ψ : A →* B) (g : G₁) : (ψ.comp χ).transfer g = ψ (χ.transfer g) := by
  have hf : ∀ q : G₁ ⧸ H, ((q.out : G₁) : G₁ ⧸ H) = q := fun q => q.out_eq'
  rw [tr_formula _ _ hf, tr_formula _ _ hf]
  simp only []
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold ext1
  split_ifs
  · rfl
  · exact (map_one ψ).symm
end tr
theorem eq_one_of_forall_continuous_character {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : (AdicCompletionAt v)ˣ}
    (h : ∀ χ : (AdicCompletionAt v)ˣ →* ℂˣ, Continuous χ → χ a = 1) : a = 1 := by
  by_contra ha
  by_cases hod : od a = 0
  · have hv : Valued.v ((a : AdicCompletionAt v) - 1) ≠ 0 := by
      rw [Valuation.ne_zero_iff, sub_ne_zero]; exact fun e => ha (Units.ext e)
    obtain ⟨π, hπ⟩ := ex_pi v
    obtain ⟨L, hL⟩ : ∃ L : ℤ, Valued.v ((a : AdicCompletionAt v) - 1) = WithZero.exp L := ⟨_, (WithZero.exp_log hv).symm⟩
    let V : Subgroup (AdicCompletionAt v)ˣ := HigherUnitGroup v (L - 1) ⊔ Subgroup.zpowers π
    have hV : IsOpen (V : Set (AdicCompletionAt v)ˣ) := Subgroup.isOpen_mono le_sup_left (isOpen_higherUnitGroup v _)
    have hπV : π ∈ V := (le_sup_right : Subgroup.zpowers π ≤ V) (Subgroup.mem_zpowers π)
    have := finiteIndex_of_isOpen_of_uniformizer_mem hV hπ hπV
    have aV : a ∉ V := fun m => by
      obtain ⟨u, hu, z, hz, e⟩ := Subgroup.mem_sup.1 m
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have hu0 : od u = 0 := localOrd_eq_iff.2 (by rw [neg_zero, WithZero.exp_zero]; exact hu.1)
      have hk : k = 0 := by
        have h3 := congrArg od e
        rw [localOrd_mul, hu0, localOrd_zpow, hπ, hod] at h3
        linarith
      subst hk
      rw [zpow_zero, mul_one] at e
      subst e
      have h2 := hu.2
      rw [hL, WithZero.exp_le_exp] at h2
      omega
    have : Finite ((AdicCompletionAt v)ˣ ⧸ V) := Subgroup.finite_quotient_of_finiteIndex
    obtain ⟨c, hc⟩ := IdelicClassFields.R.sep (a := (QuotientGroup.mk a : (AdicCompletionAt v)ˣ ⧸ V))
      (fun e => aV ((QuotientGroup.eq_one_iff a).1 e))
    refine hc (h (c.comp (QuotientGroup.mk' V)) (cont_of_ker _ (hV.mem_nhds V.one_mem) fun z hz => ?_))
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz, map_one]
  · let χ : (AdicCompletionAt v)ˣ →* ℂˣ := (zpowersHom ℂˣ (Units.mk0 (2 : ℂ) two_ne_zero)).comp (IdelicClassFields.Loc.odH v)
    have hχ : ∀ z, (χ z : ℂ) = 2 ^ od z := fun z => by
      show ((Units.mk0 (2 : ℂ) two_ne_zero ^ od z : ℂˣ) : ℂ) = _
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    have := h χ (cont_of_ker _ ((isOpen_localUnitGroup v).mem_nhds (one_mem _)) fun z hz => Units.ext (by
      rw [hχ, mem_localUnitGroup_iff_ord.1 hz, zpow_zero, Units.val_one]))
    have e := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) this
    simp only [hχ, Units.val_one, NormOneClass.norm_one, norm_zpow, Complex.norm_two] at e
    exact hod (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (e.trans (zpow_zero (2 : ℝ)).symm))
theorem isTransferImage_ex {Γ H J : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup J] (p : H →* Γ)
    (r : H → J) (S : Subgroup H) (g : H) : ∃ x, IsTransferImage p r S g x := by
  let t : Γ → H := fun γ => if h : γ ∈ S.map p then (Subgroup.mem_map.1 h).choose else 1
  refine ⟨_, t, fun γ hγ => ?_, rfl⟩
  simp only [t, dif_pos hγ]
  exact (Subgroup.mem_map.1 hγ).choose_spec
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
theorem transfer_one {G₁ A : Type} [Group G₁] [CommGroup A] {H : Subgroup G₁} [H.FiniteIndex]
    (g : G₁) : (1 : H →* A).transfer g = 1 := by
  have := transfer_map (1 : H →* A) (1 : A →* A) g
  rw [MonoidHom.one_apply] at this
  rw [← this]; rfl
theorem hV : IdelicClassFields.T.GlobalTransferIdeles := IdelicClassFields.globVer IdelicClassFields.classFieldTheoryStatements_holds IdelicClassFields.wa IdelicClassFields.openSub
theorem loc_tr (x y : Pt) (le : x.FieldWithPlaceLe y) (hle : y.W ≤ x.W) (g : x.W) {f : x.K →+* y.K}
    (hf : x.IsExt y f) :
    haveI := IdelicClassFields.D.finiteIndex_weilGroup_subgroupOf le
    ((localWeilReciprocity y).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom).transfer g = un f (localWeilReciprocity x g) := by
  haveI := IdelicClassFields.D.finiteIndex_weilGroup_subgroupOf le
  let recY : y.W.subgroupOf x.W →* y.Kˣ := (localWeilReciprocity y).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
  let b : y.Kˣ := un f (localWeilReciprocity x g)
  have hUp : IdelicClassFields.Up x y (localWeilReciprocity x g) b := fun f' hf' => by
    rw [(WeilGroupLocal.F.ext x y le).unique hf' hf]; rfl
  obtain ⟨c, c0, Hc⟩ := IdelicClassFields.D.exists_eigen_inducedCharacter_local IdelicClassFields.classFieldTheoryStatements_holds hV le g
  obtain ⟨c', c0', Hc'⟩ := IdelicClassFields.D.eig_ind x.W y.W g
  have comp : ∀ χ : y.Kˣ →* ℂˣ, ∀ (h : y.W.subgroupOf x.W) (h' : y.W), ((h : x.W) : G) = h' →
      (χ.comp recY) h = (χ.comp (localWeilReciprocity y)) h' := fun χ h h' e => by
    simp only [MonoidHom.comp_apply, recY]
    congr 2
    exact Subtype.ext e
  have cc : c = c' := by
    have e1 := Hc 1 (continuous_const : Continuous fun _ : y.Kˣ => (1 : ℂˣ)) b hUp
    have e2 := Hc' ((1 : y.Kˣ →* ℂˣ).comp (localWeilReciprocity y)) ((1 : y.Kˣ →* ℂˣ).comp recY) (comp 1)
    have := IdelicClassFields.D.Eig.uniq e1 (e2.congr fun n => rfl)
    rw [MonoidHom.one_comp, transfer_one] at this
    simpa using this
  refine mul_inv_eq_one.1 (eq_one_of_forall_continuous_character fun χ hχ => ?_)
  rw [map_mul, map_inv, mul_inv_eq_one, ← transfer_map]
  have e3 := Hc χ hχ b hUp
  have e4 := Hc' (χ.comp (localWeilReciprocity y)) (χ.comp recY) (comp χ)
  have := IdelicClassFields.D.Eig.uniq e3 (e4.congr fun n => rfl)
  rw [← cc] at this
  exact Units.ext (mul_right_cancel₀ c0 this).symm
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l}
theorem base_le_subgroupFixedField (S : Subgroup E.Γ) : E.F ≤ SubgroupFixedField₂ S := fun a ha =>
  (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 hg.1 a ha
def xS (P : E.T) (S : Subgroup (Gal E.F)) : Pt :=
  ptP (SubgroupFixedField₂ (S.map E.p)) (finiteDimensional_subgroupFixedField _) P.1 (E.reps.1 P.1 P.2)
theorem fixedFieldPoint_le_topPoint (P : E.T) (S : Subgroup (Gal E.F)) : (xS P S).FieldWithPlaceLe (E.x P) := ⟨subgroupFixedField_le _, rfl⟩
theorem basePoint_le_fixedFieldPoint (P : E.T) (S : Subgroup (Gal E.F)) : (xF E P).FieldWithPlaceLe (xS P S) := ⟨base_le_subgroupFixedField _, rfl⟩
variable {P : E.T} {S : Subgroup (Gal E.F)} (hS1 : S ≤ E.D P) (hS2 : E.D P ⊓ E.p.ker ≤ S)
include hS1 hS2
theorem memW (g : Gal E.F) : (g : G) ∈ (xS P S).W ↔ g ∈ S := by
  rw [(weil.sub _ _ (basePoint_le_fixedFieldPoint P S)).1]
  change (g : G) ∈ WW E.F P.1 ⊓ Gal (SubgroupFixedField₂ (S.map E.p)) ↔ _
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, e⟩ := Subgroup.mem_map.1 (coe_mem_galoisPreimage_iff.1 (gal_subgroupFixedField (S.map E.p) ▸ h2))
    have : s⁻¹ * g ∈ S := hS2 (Subgroup.mem_inf.2 ⟨(E.D P).mul_mem ((E.D P).inv_mem (hS1 hs)) (memD.2 h1),
      MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, e, inv_mul_cancel])⟩)
    simpa using mul_mem hs this
  · intro h
    exact ⟨memD.1 (hS1 h), (gal_subgroupFixedField (S.map E.p)).symm ▸ coe_mem_galoisPreimage_iff.2 ⟨g, h, rfl⟩⟩
omit hS1 hS2 in
theorem WxF (w : (xS P S).W) : (w : G) ∈ Gal E.F :=
  Gal_anti (base_le_subgroupFixedField _) (((weil.le _).2.trans loc_le) w.2)
theorem memWy (g : Gal E.F) : (g : G) ∈ (E.x P).W ↔ g ∈ S ∧ E.p g = 1 := by
  rw [(weil.sub _ _ (fixedFieldPoint_le_topPoint P S)).1, Subgroup.mem_inf, memW hS1 hS2, E.p_one]; rfl
omit hS1 hS2 in
theorem psi_mul (O : Obj E) (w : IdelicClassFields.Pl E.K) (a b : (AdicCompletionAt w)ˣ) :
    Multiplicative.ofAdd (ActionModule.mk O.aJ (atI w (a * b)⁻¹).2) =
      Multiplicative.ofAdd (ActionModule.mk O.aJ (atI w a⁻¹).2) * Multiplicative.ofAdd (ActionModule.mk O.aJ (atI w b⁻¹).2) := by
  rw [mul_inv, map_mul]; rfl
def eS : S ≃* (xS P S).W where
  toFun s := ⟨s.1.1, (memW hS1 hS2 s.1).2 s.2⟩
  invFun w := ⟨⟨w.1, WxF w⟩, (memW hS1 hS2 _).1 w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem key_verlagerung_eq_reciprocity (O : Obj E) {g : Gal E.F} (hg : g ∈ S) {x : ActionModule O.aJ} (hx : IsTransferImage E.p (O.ρ P) S g x)
    {f : (xS P S).K →+* (E.x P).K} (hf : (xS P S).IsExt (E.x P) f) :
    x = ActionModule.mk _ (atI (E.y P) (un f (localWeilReciprocity (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩))⁻¹).2 := by
  have hle : (E.x P).W ≤ (xS P S).W := by
    rw [(weil.sub _ _ (fixedFieldPoint_le_topPoint P S)).1]; exact inf_le_left
  haveI : (E.p.ker.subgroupOf S).FiniteIndex := by
    have : E.p.ker.subgroupOf S = (E.p.comp S.subtype).ker := by
      ext; simp [Subgroup.mem_subgroupOf]
    rw [this]; infer_instance
  haveI := IdelicClassFields.D.finiteIndex_weilGroup_subgroupOf (fixedFieldPoint_le_topPoint P S)
  let χ' : E.p.ker.subgroupOf S →* Multiplicative (ActionModule O.aJ) :=
    MonoidHom.mk' (fun n => Multiplicative.ofAdd (O.ρ P n.1.1)) fun a b => by
      show Multiplicative.ofAdd (O.ρ P (a.1.1 * b.1.1)) = _
      rw [(f_ρ_eqv E O P).1 _ (hS1 a.1.2) _ (hS1 b.1.2) a.2 b.2]; rfl
  have h1 := GaloisLiftingCohomology.GaloisCohomology.verLem E.Γ (Gal E.F) E.p (ActionModule O.aJ) (Multiplicative (ActionModule O.aJ)) (O.ρ P) S
    (MonoidHom.id _) χ' (fun _ => rfl) ⟨g, hg⟩ x hx
  let ψ : (E.x P).Kˣ →* Multiplicative (ActionModule O.aJ) :=
    MonoidHom.mk' (fun c => Multiplicative.ofAdd (ActionModule.mk O.aJ (atI (E.y P) c⁻¹).2)) fun a b =>
      psi_mul O (E.y P) a b
  let recY := (localWeilReciprocity (E.x P)).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
  have h2 := transfer_iso (eS hS1 hS2) (H₁ := E.p.ker.subgroupOf S) (H₂ := (E.x P).W.subgroupOf (xS P S).W)
    (fun s => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
      exact ⟨fun h => (memWy hS1 hS2 s.1).2 ⟨s.2, h⟩, fun h => ((memWy hS1 hS2 s.1).1 h).2⟩)
    χ' (ψ.comp recY) (fun h h' e => by
      have m := mem_weil_of_mem_decomposition (hS1 h.1.2) h.2
      show Multiplicative.ofAdd (O.ρ P h.1.1) = _
      rw [ρ_of O P _ m]
      have : (⟨(h.1.1 : G), m⟩ : (E.x P).W) = (Subgroup.subgroupOfEquivOfLe hle) h' :=
        Subtype.ext (congrArg Subtype.val e).symm
      rw [this]; rfl) ⟨g, hg⟩
  rw [transfer_map, loc_tr _ _ (fixedFieldPoint_le_topPoint P S) hle _ hf] at h2
  have h3 : Multiplicative.ofAdd x = ψ (un f (localWeilReciprocity (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩)) :=
    h1.trans h2.symm
  exact Multiplicative.ofAdd.injective h3
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {l : ℕ} {E : Dat l}
theorem fixedFieldPoint_conj_mem_decomposition₂ (P : E.T) (S : Subgroup (Gal E.F)) :
    ∀ g ∈ (xS P S).D, ∀ h ∈ (E.x P).D, g * h * g⁻¹ ∈ (E.x P).D := fun g hg h hh => by
  have gF : g ∈ Gal E.F := Gal_anti (base_le_subgroupFixedField _) hg.2
  exact ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 hh.1) ((Dec _).inv_mem hg.1), E.gal.2 g gF h hh.2⟩
theorem stab_D {P : E.T} {d : Gal E.F} (hd : (d : G) ∈ Dec P.1) : E.p d • E.y P = E.y P := by
  rw [y_eq, smul_pt]
  exact pt_congr E _ _ hd
theorem rec_one (O : Obj E) {P : E.T} {S : Subgroup (Gal E.F)} (hS1 : S ≤ E.D P)
    (hS2 : E.D P ⊓ E.p.ker ≤ S) {g : Gal E.F} (hg : g ∈ S) (hx : IsTransferImage E.p (O.ρ P) S g 0) :
    localWeilReciprocity (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩ = 1 := by
  obtain ⟨f, hf⟩ := (WeilGroupLocal.F.ext (xS P S) (E.x P) (fixedFieldPoint_le_topPoint P S)).exists
  have h := key_verlagerung_eq_reciprocity hS1 hS2 O hg hx hf
  have h2 : atPlace₃ O (E.y P) (un f (localWeilReciprocity (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩))⁻¹ = atPlace₃ O (E.y P) 1 := by
    rw [atPlace_one]; exact h.symm
  have h3 := inv_eq_one.1 (singleAtPlace_injective O _ h2)
  refine Units.ext (f.injective ((congrArg Units.val h3).trans ?_))
  show (1 : (E.x P).K) = f 1
  exact (map_one f).symm
end ProjectiveDimensionLeOneAt
open ProjectiveDimensionLeOneAt
variable {l : ℕ}
theorem exists_isTransferImage_of_local_invariant (E : Dat l) (O : Obj E) : ∀ i, ∀ S ≤ E.D i, E.D i ⊓ E.p.ker ≤ S → ∀ a, O.pr (E.y i) a = a →
    (∀ s ∈ S, o (E.p s) • a = a) → ∃ g ∈ S, IsTransferImage E.p (O.ρ i) S g a := by
  intro P S hS1 hS2 a hp hinv
  let X := xS P S
  let Y := E.x P
  have le := fixedFieldPoint_le_topPoint P S
  obtain ⟨f, hf⟩ := (WeilGroupLocal.F.ext X Y le).exists
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := IdelicClassFields.locGal X Y le (fixedFieldPoint_conj_mem_decomposition₂ P S) f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  set c := evI (E.y P) (1, a.val)
  have ea := eq_singlePlaceElement_of_placeProjection_eq O hp
  have dF : ∀ d : X.D, (d : G) ∈ Gal E.F := fun d => Gal_anti (base_le_subgroupFixedField _) d.2.2
  have hfix : ∀ τ : (Y.K ≃ₐ[X.K] Y.K), τ c.val = c.val := fun τ => by
    obtain ⟨d, rfl⟩ := rs τ
    let d' : Gal E.F := ⟨d, dF d⟩
    have hd : (d' : G) ∈ GaloisPreimage (S.map E.p) := gal_subgroupFixedField (S.map E.p) ▸ d.2.2
    obtain ⟨s, hs, es⟩ := Subgroup.mem_map.1 (coe_mem_galoisPreimage_iff.1 hd)
    have hst : E.p d' • E.y P = E.y P := stab_D d.2.1
    obtain ⟨g0, hg0⟩ := (placeLiesOver_self_of_smul_eq hst).ex
    have h1 := hinv s hs
    rw [es, ea, smul_singlePlaceElement_of_fixes_place O hst hg0] at h1
    have h2 := congrArg Units.val (singleAtPlace_injective O _ h1)
    have h3 : (r d).toAlgHom.toRingHom = g0 :=
      IsCompletionExtension.uniq ⟨cont_iso (E := E) _ (rv d), fun a => rc d a _ (E.p_val d' a)⟩ hg0
    have := DFunLike.congr_fun h3 c.val
    exact this.trans h2
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := X.K) (E := Y.K) c.val).2 hfix
  have z0 : z ≠ 0 := by
    rintro rfl; rw [map_zero] at hz; exact c.ne_zero hz.symm
  obtain ⟨g', hg'⟩ := rec_surj IdelicClassFields.classFieldTheoryStatements_holds X (Units.mk0 z z0)⁻¹
  let g : Gal E.F := ⟨g', WxF g'⟩
  have hg : g ∈ S := (memW hS1 hS2 g).1 g'.2
  obtain ⟨x, hx⟩ := isTransferImage_ex E.p (O.ρ P) S g
  refine ⟨g, hg, ?_⟩
  have hk := key_verlagerung_eq_reciprocity hS1 hS2 O hg hx hf
  have : (⟨(g : G), (memW hS1 hS2 g).2 hg⟩ : X.W) = g' := rfl
  rw [this, hg'] at hk
  have hb : (un f (Units.mk0 z z0)⁻¹)⁻¹ = c := by
    rw [map_inv, inv_inv]
    exact Units.ext hz
  have h5 : ActionModule.mk O.aJ ((atI (E.y P)) ((un f) (Units.mk0 z z0)⁻¹)⁻¹).2 = atPlace₃ O (E.y P) c :=
    congrArg (fun t => ActionModule.mk O.aJ (atI (E.y P) t).2) hb
  have hxa : x = a := hk.trans (h5.trans ea.symm)
  exact hxa ▸ hx
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
def ball (N : ℤ) : AddSubgroup (AdicCompletionAt v) where
  carrier := {x | Valued.v x ≤ WithZero.exp N}
  add_mem' {a b} ha hb := by
    show Valued.v (a + b) ≤ _
    exact (Valuation.map_add _ a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, Valuation.map_neg] using ha
theorem mem_ball {N : ℤ} {x : AdicCompletionAt v} : x ∈ ball v N ↔ Valued.v x ≤ WithZero.exp N := Iff.rfl
theorem mu_exp : ∃ μ : ℕ, 0 < μ ∧ ∀ ζ : (AdicCompletionAt v)ˣ, ∀ k : ℕ, 0 < k → ζ ^ k = 1 → ζ ^ μ = 1 := by
  have : CharZero (AdicCompletionAt v) := algebraRat.charZero _
  obtain ⟨N, E, -, h⟩ := IdelicClassFields.Loc.exp_lat v
  obtain ⟨i, hi, hf, -⟩ := h (Multiplicative (ball v N)) (fun a => ((Multiplicative.toAdd a : ball v N) : AdicCompletionAt v))
    (fun _ _ => rfl) (fun a b e => Multiplicative.toAdd.injective (Subtype.ext e)) (fun a => (mem_ball v).1 (Multiplicative.toAdd a).2)
    (by
      refine Filter.mem_of_superset ((open_le v N).mem_nhds (by simp)) fun x hx => ?_
      exact ⟨Multiplicative.ofAdd ⟨x, (mem_ball v).2 hx⟩, rfl⟩)
  refine ⟨i.range.index, Nat.pos_of_ne_zero hf.1, fun ζ k hk e => ?_⟩
  have hζ : ζ ∈ LocalUnitGroup v := by
    have h1 := congrArg od e
    rw [← zpow_natCast, localOrd_zpow, show od (1 : (AdicCompletionAt v)ˣ) = 0 by simp [od]] at h1
    exact mem_localUnitGroup_iff_ord.2 ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hk.ne'))
  obtain ⟨a, ha⟩ := Subgroup.pow_index_mem i.range (⟨ζ, hζ⟩ : LocalUnitGroup v)
  have h2 : i (a ^ k) = 1 := by
    rw [map_pow, ha, ← pow_mul, mul_comm, pow_mul]
    exact Subtype.ext (by simp [e])
  have h3 : a ^ k = 1 := hi (h2.trans (map_one i).symm)
  have h4 : (k : AdicCompletionAt v) * ((Multiplicative.toAdd a : ball v N) : AdicCompletionAt v) = 0 := by
    have := congrArg (fun t : Multiplicative (ball v N) => ((Multiplicative.toAdd t : ball v N) : AdicCompletionAt v)) h3
    simpa [toAdd_pow, nsmul_eq_mul] using this
  have h5 : a = 1 := by
    rcases mul_eq_zero.1 h4 with h6 | h6
    · exact absurd h6 (by exact_mod_cast hk.ne')
    · exact Multiplicative.toAdd.injective (Subtype.ext h6)
  have := congrArg (fun t : LocalUnitGroup v => ((t : (AdicCompletionAt v)ˣ))) ha
  simp only [h5, map_one, OneMemClass.coe_one, SubmonoidClass.coe_pow] at this
  exact this.symm
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
theorem pow_open {m : ℕ} (hm : 0 < m) :
    IsOpen (((powMonoidHom m : (AdicCompletionAt v)ˣ →* (AdicCompletionAt v)ˣ).range : Subgroup (AdicCompletionAt v)ˣ) : Set (AdicCompletionAt v)ˣ) := by
  let _ : NontriviallyNormedField (AdicCompletionAt v) := Valued.toNontriviallyNormedField _ _
  have : CharZero (AdicCompletionAt v) := algebraRat.charZero _
  obtain ⟨E, h1, s, hs, -, add, -⟩ := IdelicClassFields.Loc.exp_loc (F := AdicCompletionAt v)
  have h2 : {x : AdicCompletionAt v | Valued.v (x - 1) ≤ exp (-1)} ∈ 𝓝 1 :=
    ((open_le v (-1)).preimage (continuous_sub_right 1)).mem_nhds (by simp)
  rw [← h1] at h2
  obtain ⟨N, hN⟩ := small v (inter_mem hs h2)
  have u : ∀ x, Valued.v x ≤ exp N → Valued.v (E x) = 1 := fun x hx => by
    rw [← add_sub_cancel 1 (E x)]
    exact Valuation.map_one_add_of_lt _ (lt_of_le_of_lt (hN _ hx).2 (by rw [← exp_zero, exp_lt_exp]; omega))
  have ne : ∀ x, Valued.v x ≤ exp N → E x ≠ 0 := fun x hx e => by
    have := u x hx; rw [e, map_zero] at this; exact zero_ne_one this
  have h0 : Valued.v (0 : AdicCompletionAt v) ≤ exp N := by simp
  have E0 : E 0 = 1 := by
    have := add 0 (hN 0 h0).1 0 (hN 0 h0).1
    rw [add_zero] at this
    have h := ne 0 h0
    field_simp at this
    exact this.symm
  have hm0 : (m : AdicCompletionAt v) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Valued.v (m : AdicCompletionAt v) = exp d :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hm0)).symm⟩
  have key : ∀ x, Valued.v x ≤ exp (N + d) → ∃ z : (AdicCompletionAt v)ˣ, (z : AdicCompletionAt v) ^ m = E x := fun x hx => by
    let y := x / m
    have hy : Valued.v y ≤ exp N := by
      simp only [y, map_div₀, hd]
      rw [div_le_iff₀ (by simp), ← exp_add]
      exact hx
    have ind : ∀ k : ℕ, E ((k : AdicCompletionAt v) * y) = E y ^ k ∧ Valued.v ((k : AdicCompletionAt v) * y) ≤ exp N := by
      intro k
      induction k with
      | zero => simp [E0]
      | succ k ih =>
        have hk : Valued.v ((k : AdicCompletionAt v) * y + y) ≤ exp N :=
          (Valuation.map_add _ _ _).trans (max_le ih.2 hy)
        refine ⟨?_, ?_⟩
        · rw [Nat.cast_succ, add_mul, one_mul, add _ (hN _ ih.2).1 _ (hN _ hy).1, ih.1, pow_succ]
        · rw [Nat.cast_succ, add_mul, one_mul]; exact hk
    refine ⟨Units.mk0 (E y) (ne y hy), ?_⟩
    rw [Units.val_mk0, ← (ind m).1]
    congr 1
    simp only [y]
    field_simp
  have h3 : E '' {x | Valued.v x ≤ exp (N + d)} ∈ 𝓝 (1 : AdicCompletionAt v) :=
    h1 ▸ image_mem_map ((open_le v _).mem_nhds (by simp))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds (x := 1) h3) ?_)
  rintro w ⟨x, hx, e⟩
  obtain ⟨z, hz⟩ := key x hx
  exact ⟨z, Units.ext (by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, hz, e])⟩
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace ProjectiveDimensionLeOneAt
variable {H : Type} [Group H] (S : Subgroup H) (Z : Set H)
def NN : Subgroup H := Subgroup.closure (CommutatorSet₂ S ∪ Z)
variable {S Z}
theorem Cm_le : CommutatorSet₂ S ⊆ S := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
theorem commutatorClosure_le_of_subset (hZS : Z ⊆ S) : NN S Z ≤ S :=
  (Subgroup.closure_le _).2 (Set.union_subset Cm_le hZS)
theorem Cm_conj {s : H} (hs : s ∈ S) {c : H} (hc : c ∈ CommutatorSet₂ S) : s * c * s⁻¹ ∈ CommutatorSet₂ S := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  refine ⟨s * a * s⁻¹, mul_mem (mul_mem hs ha) (inv_mem hs), s * b * s⁻¹,
    mul_mem (mul_mem hs hb) (inv_mem hs), ?_⟩
  group
theorem conj_mem_commutatorClosure (hZc : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) {s : H} (hs : s ∈ S) {x : H}
    (hx : x ∈ NN S Z) : s * x * s⁻¹ ∈ NN S Z := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact Subgroup.subset_closure (Or.inl (Cm_conj hs hy))
    · exact Subgroup.subset_closure (Or.inr (hZc s hs y hy))
  | one => simp
  | mul a b _ _ ha hb =>
    have : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
    rw [this]; exact mul_mem ha hb
  | inv a _ ha =>
    have : s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem ha
theorem commutatorClosure_subgroupOf_normal (hZc : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) : ((NN S Z).subgroupOf S).Normal :=
  ⟨fun x hx s => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    simpa using conj_mem_commutatorClosure hZc s.2 hx⟩
theorem commutator_mem_commutatorClosure (a b : S) : a * b * a⁻¹ * b⁻¹ ∈ (NN S Z).subgroupOf S := by
  rw [Subgroup.mem_subgroupOf]
  exact Subgroup.subset_closure (Or.inl ⟨a, a.2, b, b.2, rfl⟩)
@[reducible] def qComm (hZc : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) : CommGroup (S ⧸ (NN S Z).subgroupOf S) :=
  haveI := commutatorClosure_subgroupOf_normal hZc
  { (QuotientGroup.Quotient.group _ : Group (S ⧸ (NN S Z).subgroupOf S)) with
    mul_comm := fun x y => by
      induction x using QuotientGroup.induction_on with
      | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      convert commutator_mem_commutatorClosure (S := S) (Z := Z) b⁻¹ a⁻¹ using 1
      group }
end ProjectiveDimensionLeOneAt
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory

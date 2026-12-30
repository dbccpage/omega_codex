import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.CoverOfField
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FixedPlaces₂
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01 CurveOverIntermediateField
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem kill (hB : IsFunctionFieldCharPrimeToEll l p ka K) (E : IntermediateField K (Cl K)) [FiniteDimensional K E] (hR : IsEllAdicRepUnramifiedOff E.fixingSubgroup Z f)
    (h1 : ∀ g ∈ E.fixingSubgroup, ∀ i j, ‖f g i j‖ ≤ 1) (h2 : ∀ g ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup, ∀ i j, ‖(f g - 1) i j‖ < 1) {z : GK K → Fin d → PadicAlgClosure₃ l}
    (hz : z ∈ GeometricCocycles₂ p E.fixingSubgroup Z f) (hg : g ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup) (hn : g ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (cv E Z)) : z g = 0 := by
  obtain ⟨z1, -, z3, z4⟩ := mem_geometricCocycles.1 hz
  have m : ∀ (a : GeometricGaloisSubgroup₇ p E.fixingSubgroup) v, ‖du f a *ᵥ v‖ ≤ ‖v‖ := fun a v =>
    (mv zero_le_one (fun i j => h1 _ (inv_mem a.2.1) j i) v).trans_eq (one_mul _)
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε hε => ?_)
  obtain ⟨e, he⟩ := small E.fixingSubgroup_isOpen hR h2 hz hε
  refine nn hB E ⟨⟨⟨{a | ‖z a‖ < ε}, fun {a b} ha hb => ?_⟩, by simpa [z_one hR.1 hz] using hε⟩, fun {a} ha => ?_⟩
    (isOpen_lt (z1.comp_continuous continuous_subtype_val fun g => g.2).norm continuous_const)
    (fun a ha => show ‖z a‖ < ε by rwa [z3 _ ha, norm_zero]) e (fun a => he _ a.2) ⟨g, hg⟩ hn
  · show ‖z (a.1 * b.1)‖ < ε
    rw [z4 _ a.2 _ b.2]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha ((m a _).trans_lt hb))
  · have := z4 _ a⁻¹.2 _ a.2
    rw [Subgroup.coe_inv, inv_mul_cancel, z_one hR.1 hz, eq_comm, add_eq_zero_iff_eq_neg] at this
    show ‖z a.1⁻¹‖ < ε
    rw [this, norm_neg]
    exact (m a⁻¹ _).trans_lt ha
theorem lefschetzFormula_of_geometric_eq (e : GeometricGaloisSubgroup₇ p H₁ = GeometricGaloisSubgroup₇ p H) (h : LefschetzTraceFormula p H₁ Z f F n) : LefschetzTraceFormula p H Z f F n := by
  have e' : GeometricCocycles₂ p H₁ Z f = GeometricCocycles₂ p H Z f := Submodule.ext fun z => by rw [mem_geometricCocycles, mem_geometricCocycles, e]
  have e2 : fs p H₁ Z f F = fs p H Z f F := by unfold fs Kf; rw [e]
  let Φ : PadicAlgClosure₃ l → Submodule (PadicAlgClosure₃ l) (GK K → Fin d → PadicAlgClosure₃ l) → Prop := fun x M => Module.Finite (PadicAlgClosure₃ l) M ∧ ∀ T : M →ₗ[PadicAlgClosure₃ l] M,
    (∀ z g, (T z).1 g = (du f F).mulVec (z.1 (F⁻¹ * g * F))) → x = (p : PadicAlgClosure₃ l) ^ n * ((du f F).trace - LinearMap.trace _ _ T)
  have k : Φ (fs p H₁ Z f F) (GeometricCocycles₂ p H₁ Z f) := h
  rw [e', e2] at k
  exact k
variable [Fact p.Prime] [CharP K p] {E : IntermediateField K (Cl K)} {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (Cl K)]
  {S : Set (B.HPlace (kF (K := K) p) L)} {rs : (cv E Z).G →* RingAut (twT (kF (K := K) p) L (Cl K) l S)}
theorem dic (hB : IsFunctionFieldCharPrimeToEll l p ka K) [FiniteDimensional K E] (hC : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (hR : IsEllAdicRepUnramifiedOff E.fixingSubgroup Z f)
    (h1 : ∀ g ∈ E.fixingSubgroup, ∀ i j, ‖f g i j‖ ≤ 1) (h2 : ∀ g ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup, ∀ i j, ‖(f g - 1) i j‖ < 1) :
    ∃ W : (cv E Z).G →* GL (Fin d) (PadicAlgClosure₃ l), (∀ g, (W g).val = du f g) ∧ AffineCurveCorrespondences.Rp p l (cv E Z) W ∧
      ∃ e : GeometricCocycles₂ p E.fixingSubgroup Z f ≃ₗ[PadicAlgClosure₃ l] AffineCurveCorrespondences.GeometricCocycles p l (cv E Z) W, ∀ z g, (e z).1 g = z.1 g := by
  let W₀ : (cv E Z).G →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) := ⟨⟨fun g => du f g, dualRep_map_one hR.1⟩, fun a b => dualRep_map_mul₂ hR.1 a.2 b.2⟩
  refine ⟨W₀.toHomUnits, fun _ => rfl, ⟨fun i k => ((dualRep_continuousOn hR).comp_continuous continuous_subtype_val fun g => g.2).matrix_elem i k,
    hR.2.2.1.imp fun M h => ⟨h.1, fun g i k => h.2 _ (inv_mem g.2) k i⟩, fun g hg => Units.ext ?_⟩, ?_⟩
  · obtain ⟨D, hD⟩ := cob (p := p) hR
    refine toLin'.injective (LinearMap.ext fun v => ?_)
    have := kill hB E hR h1 h2 (D v).2 (nn_ge hC g hg) hg
    rw [hD v ⟨g, nn_ge hC g hg⟩, sub_eq_zero] at this
    exact this.trans (one_mulVec v).symm
  let ρ : (GK K → Fin d → PadicAlgClosure₃ l) →ₗ[PadicAlgClosure₃ l] ((cv E Z).G → Fin d → PadicAlgClosure₃ l) := LinearMap.funLeft _ _ fun g => g.1
  have k : ∀ z ∈ GeometricCocycles₂ p E.fixingSubgroup Z f, ρ z ∈ AffineCurveCorrespondences.GeometricCocycles p l (cv E Z) W₀.toHomUnits := fun z hz =>
    let ⟨z1, z2, _, z4⟩ := mem_geometricCocycles.1 hz
    ⟨fun g hg => z2 _ (mt mem_ge.1 hg), fun g hg => kill hB E hR h1 h2 hz (nn_ge hC g hg) hg, fun g h a b => z4 _ (mem_ge.2 a) _ (mem_ge.2 b),
      z1.comp continuous_subtype_val.continuousOn fun g hg => mem_ge.2 hg⟩
  refine ⟨LinearEquiv.ofBijective (ρ.restrict k) ⟨fun z z' e => geometricCocycle_ext fun g => congrFun (congrArg Subtype.val e) ⟨g.1, g.2.1⟩, fun y => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨y1, y2, y3, y4⟩ := y.2
  refine ⟨⟨_, extend_zero_mem_geometricCocycles (fun g => y.1 ⟨g.1, g.2.1⟩) (y4.comp_continuous (continuous_subtype_val.subtype_mk _) fun g => mem_ge.1 g.2)
    (fun g hg => y2 _ (mem_nn_of_mem_fixingSubgroup_of_mem_iz g.2.1 hg)) fun g h => y3 ⟨g.1, g.2.1⟩ ⟨h.1, h.2.1⟩ (mem_ge.1 g.2) (mem_ge.1 h.2)⟩, Subtype.ext (funext fun g => ?_)⟩
  by_cases hg : g.1 ∈ GeometricGaloisSubgroup₇ p E.fixingSubgroup
  exacts [dif_pos hg, (dif_neg hg).trans (y1 g (mt mem_ge.2 hg)).symm]
theorem place_of_cover_frobenius_power (hC : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (F : (cv E Z).G) (hn : 1 ≤ n) (hp : IsFrobeniusPowerOnConstants p F.1 n) (x : B.HPlace (kF (K := K) p) L)
    (e : s.comap (algebraMap L (Cl K)) = x.1) (h : CurveTraceFormula.phFix (rs F) x) : ∃ g, Kf p E.fixingSubgroup F.1 s g := by
  obtain ⟨g, a, b⟩ := (cjL hC (act F.1 s) s).1 (by
    ext y
    obtain ⟨y', k⟩ := (hC.2.2.2.2.2.2.2.2.2.1 F n hn hp).2.2.1 y
    have k' := ((rs F).symm_apply_eq.1 k).symm
    have k2 : F.1 (algebraMap L (Cl K) y') = algebraMap L (Cl K) y := (hC.2.2.2.2.2.2.1 F _).symm.trans (congrArg Subtype.val k')
    rw [e, ← h y' y k', ← e, ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_act, ← k2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
  exact ⟨g, a, by rw [act_mul, b]⟩
theorem keeps_towerPlaceUnderClosure (hC : AffineCurveCorrespondences.GeometricFunctionFieldClauses p l (cv E Z) L S rs) (F g : (cv E Z).G) (hg) (hv) (h : act (g.1 * F.1) s = s) :
    CurveTraceFormula.keeps (rs F) (AffineCurveCorrespondences.towerElementOfGeometric hC g hg) (AffineCurveCorrespondences.towerPlaceUnderClosure hC s hv) := fun t => by
  show ((rs g (rs F t) : twT _ L (Cl K) l S) : Cl K) ∈ s ↔ (t : Cl K) ∈ s
  rw [hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.1]
  exact act_iff.1 h _
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FixedPlaces₂

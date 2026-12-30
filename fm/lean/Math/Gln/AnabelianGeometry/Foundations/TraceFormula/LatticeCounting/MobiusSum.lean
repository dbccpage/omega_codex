import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Colength
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics IsLocalRing
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {V : P ka K}

theorem coe_mulVec_eq_map_subtype_mulVec (M : Matrix (Fin k) (Fin k) V.1) (w : Fin k → V.1) :
    (fun i => ((M *ᵥ w) i : K)) = M.map V.1.subtype *ᵥ fun i => w i := by
  ext i; simp [mulVec, dotProduct]

theorem contains_iff_residue_mem_range {π : K} (hπ : B.IsUnif V π) (g m : GL (Fin k) K) (M : Matrix (Fin k) (Fin k) V.1) (hM : M.map V.1.subtype = m.val)
    (N : Submodule V.1 (Fin k → K)) :
    (ColumnLattice V (g * m) ≤ N ∧ ∀ x ∈ ColumnLattice V g, π • x ∈ N) ↔
      ∀ x : ColumnLattice V g, (fun i => residue V.1 (ColumnLatticeEquiv V g x i)) ∈ LinearMap.range (M.map (residue V.1)).mulVecLin → x.1 ∈ N := by
  let s : V.1 := ⟨π, (V.1.valuation_le_one_iff _).1 hπ.1.le⟩
  have e1 : ∀ z, ((ColumnLatticeEquiv V g).symm (M *ᵥ z)).1 = ((ColumnLatticeEquiv V (g * m)).symm z).1 := fun z => by
    show g.val *ᵥ (fun i => ((M *ᵥ z) i : K)) = (g * m).val *ᵥ _
    rw [coe_mulVec_eq_map_subtype_mulVec, hM, mulVec_mulVec]; rfl
  have e2 : ∀ z i, residue V.1 ((M *ᵥ z) i) = (M.map (residue V.1) *ᵥ fun i => residue V.1 (z i)) i := fun z i =>
    RingHom.map_mulVec _ _ _ _
  constructor
  · rintro ⟨h1, h2⟩ x ⟨z, hz⟩
    choose z' hz' using fun i => residue_surjective (z i)
    obtain rfl : z = fun i => residue V.1 (z' i) := (funext hz').symm
    have : ∀ i, ∃ y : V.1, ColumnLatticeEquiv V g x i = (M *ᵥ z') i + s * y := fun i => by
      have : residue V.1 (ColumnLatticeEquiv V g x i - (M *ᵥ z') i) = 0 := by
        rw [map_sub, e2, sub_eq_zero]; exact (congrFun hz i).symm
      rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at this
      obtain ⟨c, hc⟩ := (V.1.valuation_le_iff _ _).1 (hπ.2 _ this)
      have : c * s = _ := Subtype.ext hc
      exact ⟨c, by rw [mul_comm, this]; ring⟩
    choose y hy using this
    have : x = (ColumnLatticeEquiv V g).symm (M *ᵥ z') + s • (ColumnLatticeEquiv V g).symm y := by
      rw [← map_smul, ← map_add, LinearEquiv.eq_symm_apply]; exact funext hy
    rw [this, Submodule.coe_add, e1]
    exact add_mem (h1 (Subtype.property _)) (h2 _ (Subtype.property _))
  · refine fun h => ⟨fun v hv => ?_, fun v hv => h (s • ⟨v, hv⟩) ?_⟩
    · have := h ((ColumnLatticeEquiv V g).symm (M *ᵥ ColumnLatticeEquiv V (g * m) ⟨v, hv⟩)) ⟨_, by
        rw [LinearEquiv.apply_symm_apply]; exact (funext (e2 _)).symm⟩
      rwa [e1, LinearEquiv.symm_apply_apply] at this
    · have : residue V.1 s = 0 := (residue_eq_zero_iff _).2 ((ValuationSubring.valuation_lt_one_iff _ _).2 hπ.1)
      refine ⟨0, funext fun i => ?_⟩
      rw [map_smul]; simp [this]

theorem mobius_sum_eq_residueField_subspace_sum (hF : B.IsFunField ka K) (π : Kˣ) (φ : (Fin k → K) ≃+ (Fin k → K)) (L : Lo.Lat V.1 φ)
    {Q : Type} [AddCommGroup Q] [Module (ResidueField V.1) Q] [Module V.1 Q] [IsScalarTower V.1 (ResidueField V.1) Q]
    [Module.Finite (ResidueField V.1) Q] (p : L.1 →ₗ[V.1] Q) (hp : Function.Surjective p)
    (hk : ∀ N : Submodule V.1 (Fin k → K), (∀ x ∈ L.1, φ x ∈ N ∧ (π : K) • x ∈ N) ↔ ∀ x, p x = 0 → x.1 ∈ N) :
    ∑ᶠ L', Lo.mu V.1 π φ L' L * (Module.length V.1 (L.1 ⧸ L'.1.submoduleOf L.1)).toNat =
    ∑ᶠ W : Submodule (ResidueField V.1) Q, (-1 : ℤ) ^ Module.finrank (ResidueField V.1) (Q ⧸ W) *
      (Nat.card (ResidueField V.1) : ℤ) ^ (Module.finrank (ResidueField V.1) (Q ⧸ W)).choose 2 * Module.finrank (ResidueField V.1) (Q ⧸ W) := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  let N : Submodule (ResidueField V.1) Q → Submodule V.1 (Fin k → K) := fun W => ((W.restrictScalars V.1).comap p).map L.1.subtype
  have h1 : ∀ W, N W ≤ L.1 := fun W => Submodule.map_subtype_le _ _
  have h2 : ∀ W, ∀ x ∈ L.1, φ x ∈ N W ∧ (π : K) • x ∈ N W := fun W => (hk _).2 fun x hx => ⟨x, by simp [hx], rfl⟩
  have h3 : ∀ W, (N W).submoduleOf L.1 = (W.restrictScalars V.1).comap p := fun W =>
    Submodule.comap_map_eq_of_injective Subtype.val_injective _
  let F : Submodule (ResidueField V.1) Q → Lo.Lat V.1 φ := fun W => ⟨N W, L.2.1.of_le (h1 W), by
    rw [eq_top_iff, ← L.2.2.1, Submodule.span_le]
    intro x hx
    have := Submodule.smul_mem _ (π : K)⁻¹ (Submodule.subset_span (R := K) (h2 W x hx).2)
    rwa [inv_smul_smul₀ π.ne_zero] at this, fun x hx => (h2 W x (h1 W hx)).1⟩
  have hF : Function.Injective F := fun W W' e => by
    have := h3 W
    rw [show N W = N W' from congrArg Subtype.val e, h3] at this
    exact (Submodule.restrictScalars_injective _ _ _ (Submodule.comap_injective_of_surjective hp this)).symm
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ _ (Set.range F), finsum_mem_range hF]
  · refine finsum_congr fun W => ?_
    have : (Module.length V.1 (L.1 ⧸ (F W).1.submoduleOf L.1)).toNat = Module.finrank (ResidueField V.1) (Q ⧸ W) := by
      let f : L.1 →ₗ[V.1] Q ⧸ W := W.mkQ.restrictScalars V.1 ∘ₗ p
      have e : (F W).1.submoduleOf L.1 = LinearMap.ker f := by
        refine (h3 W).trans ?_
        ext x; simp [f]
      rw [((Submodule.quotEquivOfEq _ _ e).trans (f.quotKerEquivOfSurjective (W.mkQ_surjective.comp hp))).length_eq,
        Module.length_eq_of_surjective (R := ResidueField V.1) residue_surjective, Module.length_eq_finrank]
      rfl
    rw [Lo.mu, if_pos ⟨h1 W, h2 W⟩, this]
  · ext L'
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨trivial, h.2⟩⟩
    have h := left_ne_zero_of_mul h.2
    rw [Lo.mu, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨h4, h5⟩, -⟩ := h
    let W : Submodule (ResidueField V.1) Q :=
      { ((L'.1.submoduleOf L.1).map p).toAddSubmonoid with
        smul_mem' := fun c x hx => by
          obtain ⟨c, rfl⟩ := residue_surjective c
          exact (algebraMap_smul (ResidueField V.1) c x).symm ▸ ((L'.1.submoduleOf L.1).map p).smul_mem c hx }
    refine ⟨W, Subtype.ext (le_antisymm ?_ fun x hx => ⟨⟨x, h4 hx⟩, ⟨_, hx, rfl⟩, rfl⟩)⟩
    rintro _ ⟨x, ⟨y, hy, e⟩, rfl⟩
    have := add_mem ((hk _).1 h5 (x - y) (by rw [map_sub, e, sub_self])) hy
    simpa using this

theorem moebius_sum_lattices_eq_prod (hQ : SubspaceSumOverFiniteField) (hF : B.IsFunField ka K) [Finite (ResidueField V.1)] (π : Kˣ) (hπ : B.IsUnif V (π : K))
    (φ : (Fin k → K) ≃+ (Fin k → K)) (L : Lo.Lat V.1 φ) (g m : GL (Fin k) K) (hL : L.1 = ColumnLattice V g)
    (M : Matrix (Fin k) (Fin k) V.1) (hM : M.map V.1.subtype = m.val) (hd : V.1.valuation m.val.det < 1)
    (hφ : ∀ N : Submodule V.1 (Fin k → K), (∀ x ∈ ColumnLattice V g, φ x ∈ N) ↔ ColumnLattice V (g * m) ≤ N) :
    -∑ᶠ L', Lo.mu V.1 π φ L' L * (Module.length V.1 (L.1 ⧸ L'.1.submoduleOf L.1)).toNat =
      ∏ i ∈ Finset.Ico 1 (k - (M.map (residue V.1)).rank), (1 - (Nat.card (ResidueField V.1) : ℤ) ^ i) := by
  obtain ⟨L, hL'⟩ := L
  obtain rfl : L = _ := hL
  let R := LinearMap.range (M.map (residue V.1)).mulVecLin
  have : Nontrivial ((Fin k → ResidueField V.1) ⧸ R) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun e => ?_
    have := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 e))
    refine this.ne_zero (((residue V.1).map_det M).symm.trans ?_)
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    rw [← hM] at hd
    exact (congrArg V.1.valuation (V.1.subtype.map_det M)).trans_lt hd
  refine (congrArg Neg.neg (mobius_sum_eq_residueField_subspace_sum hF π φ ⟨_, hL'⟩ (Q := (Fin k → ResidueField V.1) ⧸ R)
    (R.mkQ.restrictScalars V.1 ∘ₗ (Algebra.linearMap V.1 _).compLeft (Fin k) ∘ₗ (ColumnLatticeEquiv V g).toLinearMap) ?_ ?_)).trans ((hQ _ _).trans ?_)
  rotate_right
  · have := R.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at this
    rw [Nat.eq_sub_of_add_eq this]; rfl
  · exact R.mkQ_surjective.comp ((residue_surjective.comp_left).comp (ColumnLatticeEquiv V g).surjective)
  · intro N
    refine Iff.trans ?_ ((contains_iff_residue_mem_range hπ g m M hM N).trans (forall_congr' fun x => imp_congr_left (Submodule.Quotient.mk_eq_zero R).symm))
    rw [← hφ]
    exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

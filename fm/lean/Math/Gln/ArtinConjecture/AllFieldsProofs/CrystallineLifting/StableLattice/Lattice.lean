import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.FrobeniusOccurrence
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinAllFieldsProofs.CompactStableLattice
open ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

def integerValuationSubring (E : PField p) : ValuationSubring E where
  carrier := {x | ‖(x : PadicAlgCl p)‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖((a * b : E) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_mul, norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    show ‖((a + b : E) : PadicAlgCl p)‖ ≤ 1
    rw [IntermediateField.coe_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    rcases le_or_gt ‖(x : PadicAlgCl p)‖ 1 with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      show ‖((x⁻¹ : E) : PadicAlgCl p)‖ ≤ 1
      rw [IntermediateField.coe_inv, norm_inv]
      exact inv_le_one_of_one_le₀ h.le

set_option maxHeartbeats 800000 in
theorem lattice {E : PField p} {H : Type} [Group H] (σ : H →* Matrix (Fin N) (Fin N) E) (T : Finset H)
    (hT : ∀ h, ∃ t ∈ T, ∀ i j, σ (t⁻¹ * h) i j ∈ integerValuationSubring E) :
    ∃ G : GL (Fin N) E, ∀ h i j, ((G⁻¹ : GL (Fin N) E).val * σ h * G.val) i j ∈ integerValuationSubring E := by
  classical
  set O := integerValuationSubring E with hO
  let L : Submodule O (Fin N → E) := Submodule.span O (Set.range fun x : T × Fin N => fun i => σ x.1 i x.2)
  have col : ∀ h j, (fun i => σ h i j) ∈ L := fun h j => by
    obtain ⟨t, ht, hx⟩ := hT h
    have e : (fun i => σ h i j) = ∑ k, (⟨σ (t⁻¹ * h) k j, hx k j⟩ : O) • fun i => σ t i k := by
      funext i
      have : σ h = σ t * σ (t⁻¹ * h) := by rw [← map_mul, mul_inv_cancel_left]
      rw [this, Matrix.mul_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply]
      change _ = (σ (t⁻¹ * h) k j) * _
      ring
    rw [e]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨t, ht⟩, k), rfl⟩)
  have stab : ∀ h, ∀ v ∈ L, σ h *ᵥ v ∈ L := fun h => by
    have : L ≤ L.comap ((σ h).mulVecLin.restrictScalars O) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      change σ h *ᵥ (fun i => σ x.1 i x.2) ∈ L
      have e : σ h *ᵥ (fun i => σ x.1 i x.2) = fun i => σ (h * x.1) i x.2 := by
        funext i; rw [map_mul, Matrix.mul_apply]; rfl
      rw [e]
      exact col _ _
    exact fun v hv => this hv
  have : Module.Finite O L := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Flat O L := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    have h0 : ((a : O) : E) ≠ 0 := fun h => nonZeroDivisors.ne_zero a.2 (Subtype.ext h)
    have h1 : ((a : O) : E) • (x : Fin N → E) = 0 := by
      exact congrArg Subtype.val ha
    rw [Submodule.mem_bot]
    exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h0))
  have : Module.Free O L := Module.free_of_flat_of_isLocalRing
  let b0 := Module.Free.chooseBasis O L
  have li : LinearIndependent E fun i => (b0 i : Fin N → E) :=
    (LinearIndependent.iff_fractionRing O E).1
      (b0.linearIndependent.map' L.subtype (Submodule.ker_subtype _))
  have sp : Submodule.span E (Set.range fun i => (b0 i : Fin N → E)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hc : ∀ x : L, (x : Fin N → E) ∈ Submodule.span E (Set.range fun i => (b0 i : Fin N → E)) := fun x => by
      have hx := congrArg Subtype.val (b0.sum_repr x)
      rw [Submodule.coe_sum] at hx
      rw [← hx]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Submodule.coe_smul]
      change ((b0.repr x i : O) : E) • (b0 i : Fin N → E) ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hy : y = ∑ j, y j • (fun i => σ 1 i j) := by
      funext i; simp [Finset.sum_apply, Matrix.one_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hc ⟨_, col 1 j⟩)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex O L) = Fintype.card (Fin N) := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk li sp.ge)
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let b := b0.reindex (Fintype.equivOfCardEq hcard)
  let G₀ : Matrix (Fin N) (Fin N) E := Matrix.of fun i k => (b k : Fin N → E) i
  have hb : LinearIndependent E fun i => (b i : Fin N → E) := by
    have := li.comp _ (Fintype.equivOfCardEq hcard).symm.injective
    simpa [b, Function.comp_def] using this
  have hG : IsUnit G₀ := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hb
  refine ⟨hG.unit, fun h i j => ?_⟩
  let x : L := ⟨σ h *ᵥ (b j : Fin N → E), stab h _ (b j).2⟩
  have hx := congrArg Subtype.val (b.sum_repr x)
  rw [Submodule.coe_sum] at hx
  have e1 : σ h *ᵥ (b j : Fin N → E) = G₀ *ᵥ fun k => ((b.repr x k : O) : E) := by
    rw [← show (x : Fin N → E) = σ h *ᵥ (b j : Fin N → E) from rfl, ← hx]
    funext i'
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, G₀, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul]
    change ((b.repr x k : O) : E) * _ = _
    ring
  have e2 : ((hG.unit⁻¹ : GL (Fin N) E).val * σ h * hG.unit.val) i j =
      ((hG.unit⁻¹ : GL (Fin N) E).val *ᵥ (σ h *ᵥ (b j : Fin N → E))) i := by
    rw [Matrix.mul_assoc]
    rfl
  rw [e2, e1, Matrix.mulVec_mulVec,
    show (hG.unit⁻¹ : GL (Fin N) E).val * G₀ = 1 from hG.val_inv_mul, Matrix.one_mulVec]
  exact (b.repr x i).2

theorem exists_basis {E : PField p} {S : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p N} (hV : PadicHodge.IsRepL S V)
    (hE : ∀ g ∈ S, ∀ i j, (V g).val i j ∈ E) :
    ∃ X : GL (Fin N) (PadicAlgCl p), ∀ g ∈ S, ∀ i j,
      (X⁻¹ * V g * X).val i j ∈ E ∧ ‖(X⁻¹ * V g * X).val i j‖ ≤ 1 := by
  classical
  obtain ⟨hS, hmul, hc⟩ := hV
  have : CompactSpace (PadicHodge.Γ p) := inferInstance
  have : CompactSpace S := isCompact_iff_compactSpace.1 (S.isClosed_of_isOpen hS).isCompact
  let ρ : S →* GL (Fin N) (PadicAlgCl p) := MonoidHom.mk' (fun g => V g) fun a b => hmul _ a.2 _ b.2
  let σ : S →* Matrix (Fin N) (Fin N) E :=
    { toFun := fun g => Matrix.of fun i j => (⟨(V g).val i j, hE _ g.2 i j⟩ : E)
      map_one' := by
        ext i j
        have h1 : V (1 : S) = 1 := map_one ρ
        simp only [Matrix.of_apply, h1, Units.val_one]
        rcases eq_or_ne i j with rfl | h <;> simp [*]
      map_mul' := fun a b => by
        ext i j
        simp [hmul _ a.2 _ b.2, Matrix.mul_apply] }
  have hσ : Continuous fun g : S => (V g).val := hc.domRestrict
  let U₀ : Set S := {g | ∀ i j, ‖(V g).val i j‖ ≤ 1}
  have hU₀ : IsOpen U₀ := by
    simp only [U₀, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have := (IsUltrametricDist.isOpen_closedBall (0 : PadicAlgCl p) one_ne_zero).preimage (hσ.matrix_elem i j)
    simpa [Set.preimage, Metric.closedBall, dist_eq_norm] using this
  have hint : ∀ g : S, g ∈ U₀ ↔ ∀ i j, σ g i j ∈ integerValuationSubring E := fun g => Iff.rfl
  let U : Subgroup S :=
    { carrier := U₀ ∩ (fun g => g⁻¹) ⁻¹' U₀
      one_mem' := by
        have h : (1 : S) ∈ U₀ := (hint 1).2 fun i j => by
          rw [map_one]
          rcases eq_or_ne i j with rfl | h <;> simp [*, one_mem, zero_mem]
        exact ⟨h, by simpa using h⟩
      mul_mem' := by
        have h : ∀ a b : S, a ∈ U₀ → b ∈ U₀ → a * b ∈ U₀ := fun a b ha hb => (hint _).2 fun i j => by
          rw [map_mul, Matrix.mul_apply]
          exact sum_mem fun k _ => mul_mem ((hint a).1 ha i k) ((hint b).1 hb k j)
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨h a b ha hb, by simpa using h _ _ hb' ha'⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨ha', by simpa using ha⟩ }
  have : Finite (S ⧸ U) := U.quotient_finite_of_isOpen (hU₀.inter (hU₀.preimage continuous_inv))
  obtain ⟨G, hG⟩ := lattice σ (Set.finite_range (Quotient.out : S ⧸ U → S)).toFinset fun h =>
    ⟨(QuotientGroup.mk h : S ⧸ U).out, by simp,
      (hint _).1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk h : S ⧸ U))).1⟩
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap E (PadicAlgCl p)) G, fun g hg i j => ?_⟩
  have e : ((Matrix.GeneralLinearGroup.map (algebraMap E (PadicAlgCl p)) G)⁻¹ * V g *
      Matrix.GeneralLinearGroup.map (algebraMap E (PadicAlgCl p)) G).val i j =
      algebraMap E (PadicAlgCl p) (((G⁻¹ : GL (Fin N) E).val * σ ⟨g, hg⟩ * G.val) i j) := by
    rw [← map_inv]
    have : (V g).val = (σ ⟨g, hg⟩).map (algebraMap E (PadicAlgCl p)) := by ext i j; rfl
    rw [Units.val_mul, Units.val_mul, this]
    have hmap : ∀ Y : GL (Fin N) E, (Matrix.GeneralLinearGroup.map (algebraMap E (PadicAlgCl p)) Y).val =
        Y.val.map (algebraMap E (PadicAlgCl p)) := fun Y => rfl
    rw [hmap, hmap, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  rw [e]
  exact ⟨(((G⁻¹ : GL (Fin N) E).val * σ ⟨g, hg⟩ * G.val) i j).2, hG ⟨g, hg⟩ i j⟩

end ArtinAllFieldsProofs.CompactStableLattice

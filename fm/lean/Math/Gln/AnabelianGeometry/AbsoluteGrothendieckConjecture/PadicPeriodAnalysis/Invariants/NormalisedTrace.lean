import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FixedFieldFinite
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.TraceNormsKey

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def restrictedBaseAut (S : W4Base p Cp G) (σ : G) : S.F' ≃+* S.F' where
  toFun y := ⟨σ • (y : Cp), S.F'_stable σ y y.2⟩
  invFun y := ⟨σ⁻¹ • (y : Cp), S.F'_stable σ⁻¹ y y.2⟩
  left_inv y := Subtype.ext (inv_smul_smul σ (y : Cp))
  right_inv y := Subtype.ext (smul_inv_smul σ (y : Cp))
  map_mul' a b := Subtype.ext (smul_mul' σ (a : Cp) (b : Cp))
  map_add' a b := Subtype.ext (smul_add σ (a : Cp) (b : Cp))

theorem restrictedBaseAut_comp (S : W4Base p Cp G) (σ : G) :
    (algebraMap S.F' Cp).comp (restrictedBaseAut S σ : S.F' →+* S.F') =
      (MulSemiringAction.toRingHom G Cp σ).comp (algebraMap S.F' Cp) := by
  ext y
  rfl

theorem minpoly_smul_eq_map_restrictedBaseAut (S : W4Base p Cp G) (σ : G) (x : Cp) (hx : IsIntegral S.F' x) :
    minpoly S.F' (σ • x) = (minpoly S.F' x).map (restrictedBaseAut S σ : S.F' →+* S.F') := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · have h := (minpoly.irreducible hx).map (Polynomial.mapEquiv (restrictedBaseAut S σ))
    simpa [Polynomial.mapEquiv_apply] using h
  · rw [aeval_def, eval₂_map, restrictedBaseAut_comp]
    have h1 : σ • x = MulSemiringAction.toRingHom G Cp σ x := rfl
    rw [h1, ← Polynomial.hom_eval₂]
    have : eval₂ (algebraMap S.F' Cp) x (minpoly S.F' x) = 0 := minpoly.aeval _ _
    rw [this, map_zero]
  · exact (minpoly.monic hx).map _

theorem aroots_map_restrictedBaseAut (S : W4Base p Cp G) (σ : G) (P : S.F'[X]) :
    (P.map (restrictedBaseAut S σ : S.F' →+* S.F')).aroots Cp = (P.aroots Cp).map fun z => σ • z := by
  rw [aroots_def, aroots_def, Polynomial.map_map, restrictedBaseAut_comp, ← Polynomial.map_map]
  have hinj : Function.Injective (MulSemiringAction.toRingHom G Cp σ) :=
    fun a b h => smul_left_cancel σ h
  rw [← roots_map_of_injective_of_card_eq_natDegree hinj IsAlgClosed.card_roots_eq_natDegree]
  rfl

theorem smul_multiset_sum_eq_sum_map (σ : G) (s : Multiset Cp) :
    σ • s.sum = (s.map fun z => σ • z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [smul_add, ih]

theorem smul_mem_fix (S : W4Base p Cp G) (H : Subgroup G) (σ : G) (hσ : σ ∈ H) (x : Cp)
    (hx : x ∈ S.fix H) : σ • x ∈ S.fix H := by
  intro τ hτ
  obtain ⟨hτH, hτD⟩ := Subgroup.mem_inf.mp hτ
  have hc : σ⁻¹ * τ * σ ∈ H ⊓ S.De := by
    refine Subgroup.mem_inf.mpr ⟨H.mul_mem (H.mul_mem (H.inv_mem hσ) hτH) hσ, ?_⟩
    intro y hy
    rw [mul_smul, mul_smul, hτD _ (S.F'_stable σ y hy), inv_smul_smul]
  have := hx _ hc
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
  exact this

open Classical in
def fixedFieldTrace (S : W4Base p Cp G) (H : Subgroup G) (x : Cp) : Cp :=
  if h : x ∈ S.fix H then
    algebraMap S.F' Cp (Algebra.trace S.F' (fixedIntermediateField S H) ⟨x, h⟩) else 0

theorem fixedFieldTrace_mem (S : W4Base p Cp G) (H : Subgroup G) (x : Cp) :
    fixedFieldTrace S H x ∈ S.F' := by
  unfold fixedFieldTrace
  split_ifs
  · exact (Algebra.trace S.F' (fixedIntermediateField S H) _).2
  · exact zero_mem _

theorem fixedFieldTrace_add (S : W4Base p Cp G) (H : Subgroup G) (x z : Cp) (hx : x ∈ S.fix H)
    (hz : z ∈ S.fix H) : fixedFieldTrace S H (x + z) = fixedFieldTrace S H x + fixedFieldTrace S H z := by
  have hxz : x + z ∈ S.fix H := add_mem hx hz
  unfold fixedFieldTrace
  rw [dif_pos hxz, dif_pos hx, dif_pos hz]
  have : (⟨x + z, hxz⟩ : fixedIntermediateField S H) = ⟨x, hx⟩ + ⟨z, hz⟩ := rfl
  rw [this, map_add, map_add]

theorem fixedFieldTrace_smul (S : W4Base p Cp G) (H : Subgroup G) (c x : Cp) (hc : c ∈ S.F')
    (hx : x ∈ S.fix H) : fixedFieldTrace S H (c * x) = c * fixedFieldTrace S H x := by
  have hcx : c * x ∈ S.fix H := mul_mem (F'_le_fix S H hc) hx
  unfold fixedFieldTrace
  rw [dif_pos hcx, dif_pos hx]
  have : (⟨c * x, hcx⟩ : fixedIntermediateField S H) = (⟨c, hc⟩ : S.F') • (⟨x, hx⟩ : fixedIntermediateField S H) := by
    apply Subtype.ext
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    rfl
  rw [this, LinearMap.map_smul, smul_eq_mul, map_mul]
  rfl

theorem fixedFieldTrace_base (S : W4Base p Cp G) (H : Subgroup G) (y : Cp) (hy : y ∈ S.F') :
    fixedFieldTrace S H y = (Module.finrank S.F' (fixedIntermediateField S H) : Cp) * y := by
  have hyK : y ∈ S.fix H := F'_le_fix S H hy
  unfold fixedFieldTrace
  rw [dif_pos hyK]
  have : (⟨y, hyK⟩ : fixedIntermediateField S H) = algebraMap S.F' (fixedIntermediateField S H) ⟨y, hy⟩ := rfl
  rw [this, Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fixedFieldTrace_roots (S : W4Base p Cp G) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (x : Cp) (hx : x ∈ S.fix H) : ∃ r : ℕ,
      r * (minpoly S.F' x).natDegree = Module.finrank S.F' (fixedIntermediateField S H) ∧
      fixedFieldTrace S H x = r • ((minpoly S.F' x).aroots Cp).sum := by
  haveI := finiteDimensional_fixedIntermediateField S H hH
  set K := fixedIntermediateField S H
  set x' : K := ⟨x, hx⟩
  have hint : IsIntegral S.F' x' := IsIntegral.of_finite S.F' x'
  have hsplit : ((minpoly S.F' x').map (algebraMap S.F' Cp)).Splits := IsAlgClosed.splits _
  have htr := trace_eq_sum_roots (K := S.F') (L := K) (F := Cp) hsplit
  rw [IntermediateField.minpoly_eq] at htr
  refine ⟨Module.finrank (IntermediateField.adjoin S.F' {x'}) K, ?_, ?_⟩
  · have hm : minpoly S.F' x = minpoly S.F' x' := (IntermediateField.minpoly_eq x').symm
    rw [mul_comm, hm, ← IntermediateField.adjoin.finrank hint]
    exact Module.finrank_mul_finrank S.F' _ K
  · unfold fixedFieldTrace
    rw [dif_pos hx]
    exact htr

theorem fixedFieldTrace_le (S : W4Base p Cp G) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (x : Cp) (hx : x ∈ S.fix H) : ‖fixedFieldTrace S H x‖ ≤ ‖x‖ := by
  obtain ⟨r, -, e⟩ := fixedFieldTrace_roots S H hH x hx
  rw [e]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases.multiset_sum_le _ _ (norm_nonneg _) (fun ρ hρ => ?_)
  have hxa : IsAlgebraic S.F' x := (isIntegral_and_natDegree_minpoly_le_index S H hH x hx).1.isAlgebraic
  rw [mem_aroots'] at hρ
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases.norm_eq_of_aeval_minpoly_eq_zero S.F' S.F'_closed (exists_mem_baseField_one_lt_norm S) x ρ hxa hρ.2).le

theorem fixedFieldTrace_equiv (S : W4Base p Cp G) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (σ : G) (hσ : σ ∈ H) (x : Cp) (hx : x ∈ S.fix H) :
    fixedFieldTrace S H (σ • x) = σ • fixedFieldTrace S H x := by
  have hσx := smul_mem_fix S H σ hσ x hx
  have hint : IsIntegral S.F' x := (isIntegral_and_natDegree_minpoly_le_index S H hH x hx).1
  obtain ⟨r1, hr1, e1⟩ := fixedFieldTrace_roots S H hH x hx
  obtain ⟨r2, hr2, e2⟩ := fixedFieldTrace_roots S H hH (σ • x) hσx
  rw [minpoly_smul_eq_map_restrictedBaseAut S σ x hint] at hr2 e2
  rw [natDegree_map_eq_of_injective (restrictedBaseAut S σ : S.F' →+* S.F').injective] at hr2
  have hdeg : 0 < (minpoly S.F' x).natDegree := minpoly.natDegree_pos hint
  have hr : r2 = r1 := Nat.eq_of_mul_eq_mul_right hdeg (hr2.trans hr1.symm)
  rw [e1, e2, hr, aroots_map_restrictedBaseAut, smul_comm σ r1, smul_multiset_sum_eq_sum_map]

theorem traceFunctionalsExtendToFixed_thm (S : W4Base p Cp G) : traceFunctionalsExtendToFixed S := by
  intro H hH k th A l hth hl
  haveI := finiteDimensional_fixedIntermediateField S H hH
  set d := Module.finrank S.F' (fixedIntermediateField S H) with hd
  have hd0 : (d : Cp) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hdinv : ((d : Cp))⁻¹ ∈ S.F' := inv_mem (natCast_mem _ d)
  set ntr : Cp → Cp := fun x => (d : Cp)⁻¹ * fixedFieldTrace S H x with hntr
  have hmem : ∀ x, ntr x ∈ S.F' := fun x => mul_mem hdinv (fixedFieldTrace_mem S H x)
  refine ⟨max A 0 * ‖(d : Cp)⁻¹‖, fun j x => l j (ntr x), fun j => ?_⟩
  obtain ⟨hC, hadd, hlin, hbd, hdual, heq⟩ := hl j
  refine ⟨fun x _ => hC _ (hmem x), fun x hx z hz => ?_, fun c hc x hx => ?_, fun x hx => ?_,
    fun i => ?_, fun σ hσ x hx => ?_⟩
  · show l j (ntr (x + z)) = l j (ntr x) + l j (ntr z)
    have : ntr (x + z) = ntr x + ntr z := by
      simp only [hntr]
      rw [fixedFieldTrace_add S H x z hx hz, mul_add]
    rw [this]
    exact hadd _ (hmem x) _ (hmem z)
  · show l j (ntr (c * x)) = c * l j (ntr x)
    have hcF : c ∈ S.F' := S.C_le_F' hc
    have : ntr (c * x) = c * ntr x := by
      simp only [hntr]
      rw [fixedFieldTrace_smul S H c x hcF hx]
      ring
    rw [this]
    exact hlin c hc _ (hmem x)
  · show ‖l j (ntr x)‖ ≤ max A 0 * ‖(d : Cp)⁻¹‖ * ‖x‖
    calc ‖l j (ntr x)‖ ≤ A * ‖ntr x‖ := hbd _ (hmem x)
      _ ≤ max A 0 * ‖ntr x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max A 0 * (‖(d : Cp)⁻¹‖ * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          simp only [hntr]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (fixedFieldTrace_le S H hH x hx) (norm_nonneg _)
      _ = _ := by ring
  · show l j (ntr (th i)) = _
    have : ntr (th i) = th i := by
      simp only [hntr]
      rw [fixedFieldTrace_base S H _ (hth i), ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    rw [this]
    exact hdual i
  · show l j (ntr (σ • x)) = σ • l j (ntr x)
    have hσd : σ • ((d : Cp))⁻¹ = (d : Cp)⁻¹ := by
      rw [smul_inv'']
      congr 1
      exact map_natCast (MulSemiringAction.toRingHom G Cp σ) d
    have : ntr (σ • x) = σ • ntr x := by
      simp only [hntr]
      rw [fixedFieldTrace_equiv S H hH σ hσ x hx, smul_mul', hσd]
    rw [this]
    exact heq σ hσ _ (hmem x)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

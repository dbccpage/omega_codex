import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.DerivationOfPowers

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem linearMap_coe_eq_self_of_map_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    (π : Ω →ₗ[L] L) (hπ : π 1 = 1) (l : L) : π (l : Ω) = l := by
  calc π (l : Ω) = π (l • (1 : Ω)) := by
        congr 1
        rw [Algebra.smul_def, mul_one]
        rfl
    _ = l • π 1 := π.map_smul l 1
    _ = l := by rw [hπ, smul_eq_mul, mul_one]

theorem sum_derivation_mul_pow_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (L : IntermediateField K Ω) {D : Ω → Ω} (hD : DerOn L.toSubfield D)
    {ι : Type} (I : Finset ι) (a : ι → Ω) (e : ι → C.F) (ha : ∀ i ∈ I, a i ∈ L)
    (he : ∀ i ∈ I, e i ∈ C.FunctionSubfieldOver L) (h0 : ∑ i ∈ I, algebraMap Ω C.F (a i) * e i ^ p = 0) :
    ∑ i ∈ I, algebraMap Ω C.F (D (a i)) * e i ^ p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq (a i) hp.pos
  have hrel : ∑ i ∈ I, θ i • e i = 0 := by
    have h1 : (∑ i ∈ I, θ i • e i) ^ p = 0 := by
      rw [sum_pow_char, ← h0]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Algebra.smul_def, mul_pow, ← map_pow, hθ]
    exact (pow_eq_zero_iff hp.ne_zero).1 h1
  set W : Submodule L Ω := Submodule.span L ((I.image θ : Finset Ω) : Set Ω)
  have : FiniteDimensional L W := FiniteDimensional.span_finset L _
  have : Module.Free L W := Module.Free.of_divisionRing L W
  set b := Module.finBasis L W
  have hg : ∀ s, ∃ g : Ω →ₗ[L] L, g.comp W.subtype = b.coord s :=
    fun s => LinearMap.exists_extend (b.coord s)
  choose g hg using hg
  have hθW : ∀ i ∈ I, θ i ∈ W := fun i hi =>
    Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨i, hi, rfl⟩)
  have hexp : ∀ i ∈ I, θ i = ∑ s, ((g s (θ i) : L) : Ω) * (b s : Ω) := by
    intro i hi
    have h1 := b.sum_repr ⟨θ i, hθW i hi⟩
    have h2 : ∀ s, g s (θ i) = b.repr ⟨θ i, hθW i hi⟩ s := fun s => by
      have := LinearMap.congr_fun (hg s) ⟨θ i, hθW i hi⟩
      simpa using this
    have h3 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h3
    calc θ i = ((⟨θ i, hθW i hi⟩ : W) : Ω) := rfl
      _ = _ := h3.symm
      _ = _ := ?_
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Submodule.coe_smul, h2 s, Algebra.smul_def]
    rfl
  have hLD : ∀ s, ∑ i ∈ I, ((g s (θ i) : L) : Ω) • e i = 0 := by
    intro s
    have := sum_projection_smul_eq_zero placeDivisorFirstStatement_holds hp hU C hC L (g s) (ι := I) (fun i => θ i) (fun i => e i)
      (fun i => he i i.2) (by rw [Finset.sum_coe_sort I (fun i => θ i • e i)]; exact hrel)
    rwa [Finset.sum_coe_sort I (fun i => ((g s (θ i) : L) : Ω) • e i)] at this
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_one_eq_one L
  set γ : Fin (Module.finrank L W) → Ω := fun s => ((π ((b s : Ω) ^ p) : L) : Ω)
  have hγL : ∀ s, γ s ∈ L := fun s => (π _).2
  have ha' : ∀ i ∈ I, a i = ∑ s, ((g s (θ i) : L) : Ω) ^ p * γ s := by
    intro i hi
    have e1 : a i = ∑ s, (((g s (θ i) ^ p : L)) : Ω) * (b s : Ω) ^ p := by
      conv_lhs => rw [← hθ i, hexp i hi, sum_pow_char]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [mul_pow]; rfl
    have e2 := linearMap_coe_eq_self_of_map_one L π hπ ⟨a i, ha i hi⟩
    have e3 : ((π (a i) : L) : Ω) = a i := congrArg Subtype.val e2
    rw [← e3, e1, map_sum]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have e4 : (((g s (θ i) ^ p : L)) : Ω) * (b s : Ω) ^ p = (g s (θ i) ^ p) • ((b s : Ω) ^ p) := by
      rw [Algebra.smul_def]; rfl
    rw [e4, map_smul, smul_eq_mul, IntermediateField.coe_mul]
    push_cast
    rfl
  have hDa : ∀ i ∈ I, D (a i) = ∑ s, ((g s (θ i) : L) : Ω) ^ p * D (γ s) := by
    intro i hi
    have hx : ∀ s ∈ (Finset.univ : Finset (Fin (Module.finrank L W))),
        ((g s (θ i) : L) : Ω) ^ p * γ s ∈ L.toSubfield := fun s _ =>
      L.toSubfield.mul_mem (L.toSubfield.pow_mem (g s (θ i)).2 _) (hγL s)
    rw [ha' i hi, (derOn_finset_sum hD Finset.univ _ hx).2]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hcp : ((g s (θ i) : L) : Ω) ^ p ∈ L.toSubfield := L.toSubfield.pow_mem (g s (θ i)).2 _
    rw [(hD _ hcp _ (hγL s)).2.2, derOn_pow_char_eq_zero hp hD (g s (θ i)).2, mul_zero, add_zero]
  calc ∑ i ∈ I, algebraMap Ω C.F (D (a i)) * e i ^ p
      = ∑ i ∈ I, ∑ s, algebraMap Ω C.F (D (γ s)) * (((g s (θ i) : L) : Ω) • e i) ^ p := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hDa i hi, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Algebra.smul_def, mul_pow, map_mul, map_pow]; ring
    _ = ∑ s, algebraMap Ω C.F (D (γ s)) * (∑ i ∈ I, ((g s (θ i) : L) : Ω) • e i) ^ p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [sum_pow_char, Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero (fun s _ => ?_)
        rw [hLD s, zero_pow hp.ne_zero, mul_zero]

end PadicSections.G.Mv

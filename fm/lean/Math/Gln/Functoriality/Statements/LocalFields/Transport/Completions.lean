import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.Statements.LocalFields.Transport.PadicEmbedding
open NumberField ValuativeRel
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace CompletionIsLocalField
open scoped WithZero

theorem second (x : LF) : ∃ _ : ValuativeRel x.K, IsNonarchimedeanLocalField x.K ∧ ∀ a b : x.K, a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖ := by
  let : ValuativeRel x.K := .ofValuation (Valued.v : Valuation x.K ℤᵐ⁰)
  have hc : (Valued.v : Valuation x.K ℤᵐ⁰).Compatible := .ofValuation _
  have hle : ∀ a b : x.K, a ≤ᵥ b ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    rw [Valued.toNormedField.norm_le_iff]; exact (hc.vle_iff_le a b)
  refine ⟨this, ?_, hle⟩
  have hT : IsValuativeTopology x.K := by
    constructor
    intro s y
    simp only [Set.image_add_left, Set.preimage_ofPred_eq, Valued.mem_nhds]
    let e := ValuativeRel.ValueGroupWithZero.orderMonoidIso (Valued.v : Valuation x.K ℤᵐ⁰)
    apply e.unitsCongr.symm.exists_congr fun a ↦ ?_
    simp [-OrderMonoidIso.val_unitsCongr_symm_apply, OrderMonoidIso.unitsCongr_symm_apply,
      e.lt_symm_apply, e, ← Valuation.restrict_def, sub_eq_neg_add]
  have hN : ValuativeRel.IsNontrivial x.K := by
    obtain ⟨u, hu⟩ := NontriviallyNormedField.non_trivial (α := x.K)
    have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
    refine ⟨⟨valuation x.K u, by simpa using hu0, fun h => ?_⟩⟩
    have h1 : (Valued.v : Valuation x.K ℤᵐ⁰) u = 1 :=
      (isEquiv (valuation x.K) (Valued.v : Valuation x.K ℤᵐ⁰)).eq_one_iff_eq_one.1 h
    have h2 : ‖u‖ ≤ ‖(1 : x.K)‖ := Valued.toNormedField.norm_le_iff.2 (by rw [h1, map_one])
    rw [norm_one] at h2
    exact absurd hu (not_lt.2 h2)
  exact { toIsValuativeTopology := hT, toLocallyCompactSpace := inferInstance, toIsNontrivial := hN }

theorem first (h : All) (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharZero K] : ∃ (x : LF) (c : x.K ≃+* K), Continuous c ∧ Continuous c.symm := by
  obtain ⟨p, hF, j, hj, hjf⟩ := PadicEmbeddingLocalField.padic_emb K
  obtain ⟨x0, c, hc⟩ := h.1 p
  let g : x0.K →+* K := j.comp c.toRingHom
  have hg : Continuous g := hj.comp hc
  have hgf : g.Finite := hjf.comp (RingHom.Finite.of_surjective _ c.surjective)
  let : Algebra x0.K K := g.toAlgebra
  have : Module.Finite x0.K K := hgf
  have : Algebra.IsAlgebraic x0.K K := inferInstance
  let σ : K →ₐ[x0.K] x0.Kb := IsAlgClosed.lift
  have hL : FiniteDimensional x0.K σ.fieldRange :=
    (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finiteDimensional
  obtain ⟨y, e, he⟩ := h.2 x0 σ.fieldRange hL
  have hψ : ∀ a : y.K, ∃ k : K, σ k = e.b.symm (algebraMap y.K y.Kb a) := fun a => by
    have : e.b.symm (algebraMap _ _ a) ∈ σ.fieldRange := (he _).2 ⟨a, by simp⟩
    exact this
  choose φ hφ using hψ
  have hinj : Function.Injective σ := σ.toRingHom.injective
  let φr : y.K →+* K :=
    { toFun := φ
      map_one' := hinj (by rw [hφ, map_one, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hφ, map_mul, map_mul, map_mul, hφ, hφ])
      map_zero' := hinj (by rw [hφ, map_zero, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ]) }
  have hφr : ∀ a, σ (φr a) = e.b.symm (algebraMap y.K y.Kb a) := hφ
  have hbij : Function.Bijective φr := by
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · have := congrArg σ hab
      rw [hφr, hφr] at this
      exact (algebraMap y.K y.Kb).injective (e.b.symm.injective this)
    · obtain ⟨a, ha⟩ := (he (σ k)).1 ⟨k, rfl⟩
      refine ⟨a, hinj ?_⟩
      rw [hφr, ← ha, RingEquiv.symm_apply_apply]
  have hlin : ∀ r : x0.K, φr (e.f r) = g r := fun r => hinj (by
    rw [hφr, ← e.comm, RingEquiv.symm_apply_apply]
    exact (σ.commutes r).symm)
  let cφ := RingEquiv.ofBijective φr hbij
  let : Algebra x0.K y.K := e.f.toAlgebra
  let lφ : y.K →ₗ[x0.K] K :=
    { toFun := φr
      map_add' := φr.map_add
      map_smul' := fun r a => by
        change φr (e.f r * a) = g r * φr a
        rw [map_mul, hlin] }
  let le := LinearEquiv.ofBijective lφ hbij
  have : FiniteDimensional x0.K y.K := le.symm.finiteDimensional
  have : ContinuousSMul x0.K y.K := ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
  have : ContinuousSMul x0.K K := ⟨(hg.comp continuous_fst).mul continuous_snd⟩
  have : T2Space K := by
    let := IsTopologicalAddGroup.rightUniformSpace K
    have := isUniformAddGroup_of_addCommGroup (G := K)
    infer_instance
  have h1 : Continuous le := LinearMap.continuous_of_finiteDimensional (le : y.K →ₗ[x0.K] K)
  have h2 : Continuous le.symm := LinearMap.continuous_of_finiteDimensional (le.symm : K →ₗ[x0.K] y.K)
  refine ⟨y, cφ, h1, ?_⟩
  have : (cφ.symm : K → y.K) = le.symm := funext fun k => cφ.injective (by
    rw [RingEquiv.apply_symm_apply]
    exact (le.apply_symm_apply k).symm)
  rw [this]; exact h2
end CompletionIsLocalField

theorem fields (h : All) (h1 : TPe) : Fields := ⟨fun K _ _ _ _ _ => CompletionIsLocalField.first h K, fun x =>
  ⟨charZero_of_injective_algebraMap (algebraMap x.F x.K).injective, CompletionIsLocalField.second x⟩⟩
end LocalCorrespondence
end

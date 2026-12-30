import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.CompletionDecomposition
open Polynomial

section res
variable {K k E Ω : Type} [Field K] [Field k] [Field E] [Field Ω] [Algebra K k] [Algebra K E] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem exists_res [Normal K E] (j : E →ₐ[K] Ω) :
    ∃ res : (Ω ≃ₐ[k] Ω) →ₜ* (E ≃ₐ[K] E), ∀ σ a, j (res σ a) = σ (j a) := by
  let : Algebra E Ω := j.toRingHom.toAlgebra
  have : IsScalarTower K E Ω := .of_algebraMap_eq fun a => (j.commutes a).symm
  have h (σ : Ω ≃ₐ[k] Ω) (a : E) : j ((σ.restrictScalars K).restrictNormal E a) = σ (j a) :=
    (σ.restrictScalars K).restrictNormal_commutes E a
  let r : (Ω ≃ₐ[k] Ω) →* (E ≃ₐ[K] E) :=
    { toFun σ := (σ.restrictScalars K).restrictNormal E
      map_one' := AlgEquiv.ext fun a => j.injective (h 1 a)
      map_mul' σ τ := AlgEquiv.ext fun a => j.injective (by
        change j _ = j ((σ.restrictScalars K).restrictNormal E ((τ.restrictScalars K).restrictNormal E a))
        rw [h, h, h]; rfl) }
  refine ⟨⟨r, continuous_of_continuousAt_one r ?_⟩, h⟩
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff K E s).1 hs
  let b := Module.finBasis K L
  have hb (i) : IsIntegral k (j (b i)) := ((Algebra.IsIntegral.isIntegral (R := K) (b i : E)).map j).tower_top
  refine (krullTopology_mem_nhds_one_iff k Ω _).2 ⟨.adjoin k (Set.range fun i => j (b i)),
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hb i), fun σ hσ => hs ?_⟩
  have hσ' (i) : r σ (b i) = b i := j.injective ((h σ _).trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)))
  have : (r σ).toLinearMap ∘ₗ L.val.toLinearMap = L.val.toLinearMap := b.ext hσ'
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => LinearMap.congr_fun this ⟨x, hx⟩

end res

section dense
variable {K k E Ω : Type} [Field K] [NormedField k] [Field E] [NormedField Ω] [Algebra K k] [Algebra K E] [NormedAlgebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]

theorem denseRange_of_dense [IsAlgClosed E] (hd : DenseRange (algebraMap K k)) (j : E →ₐ[K] Ω) : DenseRange j := by
  refine Metric.denseRange_iff.2 fun a δ hδ => ?_
  have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
  set f := minpoly k a
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos ha).ne'
  have hM : 0 < max ‖a‖ 1 := lt_max_of_lt_right one_pos
  have hε : 0 < (δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
  obtain ⟨g, hg, hdeg, hc⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd (minpoly.monic ha) hε
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval k a) (minpoly.monic ha) (hg.map (algebraMap K k))
    (by rw [natDegree_map, ← hdeg]) hc (IsAlgClosed.splits _)
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) hn, div_mul_cancel₀ _ hM.ne'] at hab
  have h1 : (g.map (algebraMap K k)).map (algebraMap k Ω) = (g.map (algebraMap K E)).map j.toRingHom := by
    rw [map_map, map_map, ← IsScalarTower.algebraMap_eq]
    congr 1
    exact RingHom.ext fun x => (j.commutes x).symm
  rw [aroots_def, h1, (IsAlgClosed.splits (g.map (algebraMap K E))).roots_map j.toRingHom] at hb
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
  exact ⟨c, by rwa [dist_eq_norm]⟩

theorem exists_aut_of_norm_eq (hd : DenseRange (algebraMap K k)) (j₁ j₂ : E →ₐ[K] Ω) (h : ∀ a, ‖j₁ a‖ = ‖j₂ a‖) :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ a, τ (j₁ a) = j₂ a := by
  let S₀ : Subring (Ω × Ω) := (j₁.toRingHom.prod j₂.toRingHom).range.topologicalClosure
  have hS (x : Ω × Ω) (hx : x ∈ S₀) : ‖x.1‖ = ‖x.2‖ :=
    closure_minimal (s := Set.range (j₁.toRingHom.prod j₂.toRingHom)) (t := {x : Ω × Ω | ‖x.1‖ = ‖x.2‖})
      (by rintro _ ⟨a, rfl⟩; exact h a) (isClosed_eq (by fun_prop) (by fun_prop)) hx
  have hk (c : k) : algebraMap k (Ω × Ω) c ∈ S₀ := by
    refine hd.induction_on (p := fun c => algebraMap k (Ω × Ω) c ∈ S₀) c
      ((Subring.isClosed_topologicalClosure _).preimage (continuous_algebraMap k (Ω × Ω))) fun a => ?_
    refine Subring.le_topologicalClosure _ ⟨algebraMap K E a, ?_⟩
    ext <;> simp [← IsScalarTower.algebraMap_apply]
  let S : Subalgebra k (Ω × Ω) := { S₀ with algebraMap_mem' := hk }
  let f : S →ₐ[k] Ω := (AlgHom.fst k Ω Ω).comp S.val
  let g : S →ₐ[k] Ω := (AlgHom.snd k Ω Ω).comp S.val
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    have h1 : x.1.1 = 0 := hx
    have h2 := hS x.1 x.2
    rw [h1, norm_zero, eq_comm, norm_eq_zero] at h2
    exact Subtype.ext (Prod.ext h1 h2)
  let A : IntermediateField k Ω := f.range.toIntermediateField' (Subalgebra.isField_of_algebraic _)
  let ψ : A →ₐ[k] Ω := g.comp (AlgEquiv.ofInjective f hf).symm.toAlgHom
  obtain ⟨τ, hτ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := k) (L := A) (E := Ω) (M := Ω) ψ
  refine ⟨.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ), fun a => ?_⟩
  let x : S := ⟨(j₁ a, j₂ a), Subring.le_topologicalClosure _ ⟨a, rfl⟩⟩
  have h1 := AlgHom.congr_fun hτ (AlgEquiv.ofInjective f hf x)
  have h2 : ψ (AlgEquiv.ofInjective f hf x) = g x := congrArg g ((AlgEquiv.ofInjective f hf).symm_apply_apply x)
  exact h1.trans h2

end dense

section ball
variable (Ω : Type) [NormedField Ω] [IsUltrametricDist Ω]

def ball : ValuationSubring Ω := (NormedField.valuation (K := Ω)).valuationSubring

variable {Ω}
theorem mem_ball {x : Ω} : x ∈ ball Ω ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem mem_nonunits_ball {x : Ω} : x ∈ (ball Ω).nonunits ↔ ‖x‖ < 1 := by
  rw [ValuationSubring.mem_nonunits_iff, ball, ← (NormedField.valuation (K := Ω)).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
  rfl

theorem arch_ball : Arch (ball Ω) := fun a ha b hb => by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hb) (mem_nonunits_ball.1 ha)
  exact ⟨M, mem_ball.2 (by rw [norm_div, norm_pow]; exact (div_le_one (norm_pos_iff.2 hb)).2 hM.le)⟩

end ball

theorem mem_nonunits_comap {E Ω : Type} [Field E] [Field Ω] (j : E →+* Ω) (O : ValuationSubring Ω) (x : E) :
    x ∈ (O.comap j).nonunits ↔ j x ∈ O.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

section inertia
variable {K k E Ω : Type} [Field K] [NormedField k] [Field E] [NormedField Ω] [Algebra K k] [Algebra K E] [NormedAlgebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [IsAlgClosed E]

theorem res_injective (hd : DenseRange (algebraMap K k)) (iso : ∀ (τ : Ω ≃ₐ[k] Ω) (x), ‖τ x‖ = ‖x‖) (j : E →ₐ[K] Ω)
    (σ τ : Ω ≃ₐ[k] Ω) (h : ∀ a, σ (j a) = τ (j a)) : σ = τ :=
  AlgEquiv.ext fun x => (denseRange_of_dense hd j).induction_on (p := fun x => σ x = τ x) x
    (isClosed_eq (AddMonoidHomClass.isometry_of_norm σ (iso σ)).continuous (AddMonoidHomClass.isometry_of_norm τ (iso τ)).continuous) h

theorem exists_inertial [IsUltrametricDist Ω] (hd : DenseRange (algebraMap K k)) (iso : ∀ (τ : Ω ≃ₐ[k] Ω) (x), ‖τ x‖ = ‖x‖)
    (π : K) (hπ : π ≠ 0) (hπ' : ‖algebraMap K Ω π‖ < 1) (j : E →ₐ[K] Ω) (σ : E ≃ₐ[K] E) (hσ : Inertial ((ball Ω).comap j.toRingHom) σ) :
    ∃ τ : Ω ≃ₐ[k] Ω, Inertial (ball Ω) τ ∧ ∀ a, j (σ a) = τ (j a) := by
  let j₂ : E →ₐ[K] Ω := j.comp σ.toAlgHom
  let u : AbsoluteValue E ℝ := (NormedField.toAbsoluteValue Ω).comp j.toRingHom.injective
  let u₂ : AbsoluteValue E ℝ := (NormedField.toAbsoluteValue Ω).comp j₂.toRingHom.injective
  have he : u.IsEquiv u₂ := AbsoluteValue.isEquiv_iff_lt_one_iff.2 fun x => by
    change ‖j.toRingHom x‖ < 1 ↔ ‖j.toRingHom (σ x)‖ < 1
    rw [← mem_nonunits_ball, ← mem_nonunits_ball, ← mem_nonunits_comap, ← mem_nonunits_comap, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, hσ.1, map_eq_zero]
  obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 he
  have hc' (a) : ‖j a‖ ^ c = ‖j₂ a‖ := congrFun hc a
  have h1 : c = 1 := by
    have := hc' (algebraMap K E π)
    rw [j.commutes, j₂.commutes] at this
    exact (Real.rpow_right_inj (norm_pos_iff.2 (by simpa using hπ)) hπ'.ne).1 (this.trans (Real.rpow_one _).symm)
  obtain ⟨τ, hτ⟩ := exists_aut_of_norm_eq hd j j₂ fun a => by rw [← hc', h1, Real.rpow_one]
  refine ⟨τ, ⟨fun x => by rw [mem_ball, mem_ball, iso], fun x hx => ?_⟩, fun a => (hτ a).symm⟩
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (denseRange_of_dense hd j) x 1 one_pos
  rw [dist_eq_norm] at ha
  have h2 : j a ∈ ball Ω := by
    have := sub_mem hx (mem_ball.2 ha.le)
    rwa [sub_sub_cancel] at this
  have h3 : j (σ a - a) ∈ (ball Ω).nonunits := (mem_nonunits_comap j.toRingHom _ _).1 (hσ.2 a h2)
  have h4 : τ x - x = τ (x - j a) + j (σ a - a) + -(x - j a) := by
    rw [map_sub, map_sub, hτ]; simp [j₂]
  rw [mem_nonunits_ball] at h3 ⊢
  rw [h4]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h3)) ?_)
  · rwa [iso]
  · rwa [norm_neg]

end inertia

end SectionsAndComplements.FunctionField₂.CompletionDecomposition

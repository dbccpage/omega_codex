import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.TensorRepresentation
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
import Mathlib.RingTheory.SimpleModule.Basic
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
section abs
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
theorem dens (π : Representation ℂ H V) (hn : Nontrivial V)
    (hi : ∀ W : Submodule ℂ V, (∀ h, ∀ ξ ∈ W, π h ξ ∈ W) → W = ⊥ ∨ W = ⊤)
    (hs : ∀ T : Module.End ℂ V, (∀ h x, T (π h x) = π h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x)
    (A : Module.End ℂ V) (S : Finset V) :
    ∃ r ∈ Submodule.span ℂ (Set.range π), ∀ x ∈ S, A x = r x := by
  let R : Subalgebra ℂ (Module.End ℂ V) := (Submodule.span ℂ (Set.range π)).toSubalgebra
    (Submodule.subset_span ⟨1, map_one _⟩) fun a b ha hb => by
      have := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
      exact ⟨g * h, map_mul _ _ _⟩
  have hπ : ∀ h, π h ∈ R := fun h => Submodule.subset_span ⟨h, rfl⟩
  have : IsSimpleModule R V := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    have := hi (W.restrictScalars ℂ) fun h ξ hξ => W.smul_mem ⟨_, hπ h⟩ hξ
    simpa using this
  let f : Module.End (Module.End R V) V :=
    { toFun := A
      map_add' := map_add A
      map_smul' := fun T x => by
        obtain ⟨c, hc⟩ := hs (T.restrictScalars ℂ) fun h x => T.map_smul ⟨_, hπ h⟩ x
        have hc' : ∀ x, T x = c • x := hc
        change A (T x) = T (A x)
        rw [hc', hc', map_smul] }
  obtain ⟨r, hr⟩ := jacobson_density f S
  exact ⟨r.1, r.2, hr⟩
theorem frame (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (pos : ∀ x, x ≠ 0 → 0 < (ip x x).re)
    (sy : ∀ x y, ip y x = starRingEnd ℂ (ip x y)) (S : Finset V) :
    ∃ (m : ℕ) (e : Fin m → V), ∀ x ∈ S, ∑ a, ip (e a) x • e a = x := by
  let W := Submodule.span ℂ (S : Set V)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ S.finite_toSet
  let c : InnerProductSpace.Core ℂ W :=
    { inner := fun x y => ip x.1 y.1
      conj_inner_symm := fun x y => (sy _ _).symm
      re_inner_nonneg := fun x => by
        by_cases h : x.1 = 0
        · simp [h]
        · exact (pos _ h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x h => by
        by_contra z
        have := pos x.1 fun e => z (Subtype.ext e)
        rw [show ip x.1 x.1 = 0 from h] at this; simp at this }
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ W
  refine ⟨_, fun a => (b a).1, fun x hx => ?_⟩
  have := congrArg Subtype.val (b.sum_repr' ⟨x, Submodule.subset_span hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  exact this
theorem compl {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (π : Representation ℂ H V) (s : K →* H) (sm : Smooth (π.comp s : Representation ℂ K V))
    (ad : ∀ f, ∃ J : Subgroup K, IsCompact (J : Set K) ∧ f ∈ LB.fx (π.comp s) J ∧
      FiniteDimensional ℂ (LB.fx (π.comp s) J))
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (pos : ∀ x, x ≠ 0 → 0 < (B x x).re) (inv : ∀ g x y, B (π g x) (π g y) = B x y)
    (hs : ∀ T : Module.End ℂ V, (∀ h x, T (π h x) = π h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x)
    (W : Submodule ℂ V) (hW : ∀ h, ∀ ξ ∈ W, π h ξ ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let W' : Submodule ℂ V :=
    { carrier := {a | ∀ w ∈ W, B a w = 0}
      zero_mem' := fun w _ => by simp
      add_mem' := fun ha hb w hw => by simp [ha w hw, hb w hw]
      smul_mem' := fun c a ha w hw => by simp [ha w hw] }
  have ii : ∀ g x, π g (π g⁻¹ x) = x := fun g x => by rw [← LB.pi_mul]; simp
  have hW' : ∀ h, ∀ ξ ∈ W', π h ξ ∈ W' := fun h ξ hξ w hw => by
    rw [← ii h w, inv]; exact hξ _ (hW _ _ hw)
  have hc : IsCompl W W' := by
    refine ⟨Submodule.disjoint_def.2 fun x h h' => ?_, codisjoint_iff.2 (eq_top_iff.2 fun f _ => ?_)⟩
    · by_contra z
      have := pos x z
      rw [h' x h] at this; simp at this
    obtain ⟨J, hJ, hf, fd⟩ := ad f
    let U := W ⊓ LB.fx (π.comp s) J
    have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le inf_le_right
    obtain ⟨S, hS⟩ := (Module.finite_def.1 this)
    obtain ⟨p, hp⟩ := exists_inner_eq_on_finite_set (B.domRestrict₁₂ U U) (fun x hx => pos x.1 fun e => hx (Subtype.ext e)) S
      S.finite_toSet ((B f).domRestrict U)
    have hp' : (B.domRestrict₁₂ U U) p = (B f).domRestrict U := LinearMap.ext_on hS hp
    refine Submodule.mem_sup.2 ⟨p, p.2.1, f - p, fun w hw => ?_, by simp⟩
    let ρ : Representation ℂ K W :=
      { toFun := fun k => (π (s k)).restrict (hW _)
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp }
    have hρ : Smooth ρ := fun x => by
      convert sm x.1 using 2; ext k; exact Subtype.ext_iff
    obtain ⟨e, he, he'⟩ := LB.mean hρ hJ ⟨w, hw⟩ fun j hj => ⟨j, hj, rfl⟩
    have h1 : B (f - p) e = 0 := by
      have := congrArg (fun φ => φ ⟨e.1, e.2, fun j hj => congrArg Subtype.val (he j hj)⟩) hp'
      have h3 : B p e = B f e := this
      simp [h3]
    have h2 := LB.coinvariantsKer_le₂ (S := LinearMap.ker (B (f - p) ∘ₗ W.subtype)) (fun j hj ξ => by
      have : π (s j) (f - p) = f - p := sub_mem hf p.2.2 j hj
      change B (f - p) (π (s j) ξ - ξ) = 0
      rw [map_sub, ← inv (s j) _ ξ, this, sub_self]) he'
    change B (f - p) (e - w) = 0 at h2
    rwa [map_sub, h1, zero_sub, neg_eq_zero] at h2
  obtain ⟨c, h⟩ := hs (W.subtype ∘ₗ W.projectionOnto W' hc) fun g x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ W')
    have e1 := Submodule.projectionOnto_apply_left hc ⟨a, ha⟩
    have e2 := Submodule.projectionOnto_apply_left hc ⟨_, hW g a ha⟩
    have e3 := Submodule.projectionOnto_apply_right hc ⟨b, hb⟩
    have e4 := Submodule.projectionOnto_apply_right hc ⟨_, hW' g b hb⟩
    simp only [] at e1 e2 e3 e4
    simp [e1, e2, e3, e4]
  by_cases z : c = 0
  · refine .inl (eq_bot_iff.2 fun x hx => ?_)
    have := h x
    have e := Submodule.projectionOnto_apply_left hc ⟨x, hx⟩
    simp only [] at e
    rw [LinearMap.comp_apply, e, z] at this
    simpa using this
  · refine .inr (eq_top_iff.2 fun x _ => ?_)
    rw [← W.smul_mem_iff z, ← h]; exact Subtype.property _
end abs
end SymplecticTransfer.GenericIrreducibility

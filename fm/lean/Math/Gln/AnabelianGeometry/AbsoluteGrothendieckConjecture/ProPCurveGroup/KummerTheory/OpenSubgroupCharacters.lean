import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.Basic

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions Topology
noncomputable section

theorem exists_monoidHom_of_isLocallyConstantCharacter {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} {l : F → ZMod m} (h : IsLocallyConstantCharacter m ⊤ l) :
    ∃ t : F →* Multiplicative (ZMod m), IsLocallyConstant t ∧ ∀ y : F, t y = Multiplicative.ofAdd (l y) := by
  refine ⟨MonoidHom.mk' (fun y => Multiplicative.ofAdd (l y)) fun a b => by
    rw [h.2 a trivial b trivial, ofAdd_add], ?_, fun _ => rfl⟩
  have hc : Continuous fun y : F => (⟨y, trivial⟩ : (⊤ : Subgroup F)) := continuous_id.subtype_mk _
  exact (h.1.comp_continuous hc).comp Multiplicative.ofAdd

theorem character_of_isLocallyConstant {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} (t : F →* Multiplicative (ZMod m))
    (ht : IsLocallyConstant t) : IsLocallyConstantCharacter m ⊤ fun y : F => Multiplicative.toAdd (t y) :=
  ⟨(ht.comp_continuous continuous_subtype_val).comp Multiplicative.toAdd, fun u _ v _ => by simp⟩

theorem exists_character_descend_image {G G' F : Type} [Group G] [TopologicalSpace G] [Group G'] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {m : ℕ} (ρ : G' →* G) (hρ : Function.Injective ρ) (π : G →* F) (hπ : IsQuotientMap π)
    (χ : G' →* Multiplicative (ZMod m)) (hK : IsOpen (χ.ker.map ρ : Set G)) (hk : π.ker ≤ χ.ker.map ρ)
    (U : Subgroup F) (hU : ∀ u ∈ U, ∃ δ : G', π (ρ δ) = u) :
    ∃ l : F → ZMod m, IsLocallyConstantCharacter m U l ∧ ∀ δ : G', l (π (ρ δ)) = Multiplicative.toAdd (χ δ) := by
  classical
  let l : F → ZMod m := fun y => if h : ∃ δ : G', π (ρ δ) = y then Multiplicative.toAdd (χ h.choose) else 0
  have key : ∀ δ : G', l (π (ρ δ)) = Multiplicative.toAdd (χ δ) := fun δ => by
    have h : ∃ δ' : G', π (ρ δ') = π (ρ δ) := ⟨δ, rfl⟩
    have h1 : ρ (δ⁻¹ * h.choose) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, h.choose_spec, map_inv, map_inv, inv_mul_cancel]
    obtain ⟨η, h2, h3⟩ := hk h1
    rw [hρ h3, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h2
    show dite _ _ _ = _
    rw [dif_pos h, ← h2]
  have hadd : ∀ u ∈ U, ∀ v ∈ U, l (u * v) = l u + l v := fun u hu v hv => by
    obtain ⟨a, rfl⟩ := hU u hu
    obtain ⟨b, rfl⟩ := hU v hv
    rw [← map_mul, ← map_mul, key, key, key, map_mul, toAdd_mul]
  refine ⟨l, ⟨?_, hadd⟩, key⟩
  let t : U →* Multiplicative (ZMod m) := MonoidHom.mk' (fun y => Multiplicative.ofAdd (l y)) fun a b => by
    rw [Subgroup.coe_mul, hadd a a.2 b b.2, ofAdd_add]
  have ho : IsOpen ((χ.ker.map ρ).map π : Set F) := by
    rw [← hπ.isOpen_preimage, ← Subgroup.coe_comap, Subgroup.comap_map_eq_self hk]
    exact hK
  have h4 := isLocallyConstant_of_eq_one_on_open t (Subtype.val ⁻¹' ((χ.ker.map ρ).map π : Set F)) (ho.preimage continuous_subtype_val)
    (Subgroup.one_mem _) (by
      rintro u ⟨_, ⟨δ, h1, rfl⟩, h2⟩
      show Multiplicative.ofAdd (l u) = 1
      rw [← h2, key, show χ δ = 1 from h1]
      rfl)
  exact h4.comp Multiplicative.toAdd

variable (p : ℕ) [Fact p.Prime]
variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {Ω : Type} [Field Ω] [Algebra M Ω]

def valuationSubringImage₃ (g : Ω ≃ₐ[M] Ω) (O : ValuationSubring Ω) : ValuationSubring Ω := O.comap (g.symm : Ω →+* Ω)

theorem mem_valuationSubringImage (g : Ω ≃ₐ[M] Ω) (O : ValuationSubring Ω) (z : Ω) : z ∈ valuationSubringImage₃ g O ↔ g.symm z ∈ O := Iff.rfl

theorem comap_valuationSubringImage (g : Ω ≃ₐ[M] Ω) (O : ValuationSubring Ω) :
    (valuationSubringImage₃ g O).comap (algebraMap M Ω) = O.comap (algebraMap M Ω) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_valuationSubringImage, AlgEquiv.commutes]

theorem place_inertia_conj {V : Place k M} {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω} (h : Ine V O δ) (g : Ω ≃ₐ[M] Ω) :
    Ine V (valuationSubringImage₃ g O) (g * δ * g⁻¹) := by
  refine ⟨(comap_valuationSubringImage g O).trans h.1, fun z => ?_⟩
  show g.symm z ∈ O ↔ g.symm (g (δ (g.symm z))) ∈ O
  rw [AlgEquiv.symm_apply_apply]
  exact h.2 _

theorem canonicalGenerator_conj_valuationSubringImage {ε : ℕ → k} {V : Place k M} {O : ValuationSubring Ω} {γ : Ω ≃ₐ[M] Ω} (h : NuO p ε V O γ)
    (g : Ω ≃ₐ[M] Ω) : NuO p ε V (valuationSubringImage₃ g O) (g * γ * g⁻¹) := by
  refine ⟨place_inertia_conj h.1 g, fun t e r ht hr => ?_⟩
  show g (γ (g.symm r)) = _
  rw [h.2 t e (g.symm r) ht (by rw [← map_pow, hr, AlgEquiv.commutes]), map_mul, AlgEquiv.commutes,
    AlgEquiv.apply_symm_apply]

theorem inG_of_inertia_of_not_mem {S : Finset (Place k M)} {V : Place k M} {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω}
    (hV : V ∉ S) (h : Ine V O δ) : FixesMaxProPUnramifiedExtension p S δ := fun _ _ _ _ d => d V O δ hV h

theorem mem_of_inertia_mem_of_fixesMaxProP [IsGalois M Ω] {S : Finset (Place k M)} (K : Subgroup (Ω ≃ₐ[M] Ω))
    (hK : IsOpen (K : Set (Ω ≃ₐ[M] Ω))) {e : ℕ} (he : ∀ g : Ω ≃ₐ[M] Ω, g ^ p ^ e ∈ K)
    (h : ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → Ine V O δ → δ ∈ K)
    {γ : Ω ≃ₐ[M] Ω} (hγ : FixesMaxProPUnramifiedExtension p S γ) : γ ∈ K := by
  have : Finite ((Ω ≃ₐ[M] Ω) ⧸ K) := K.quotient_finite_of_isOpen hK
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have ho : IsOpen (K.normalCore : Set (Ω ≃ₐ[M] Ω)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (K.normalCore_isClosed (K.isClosed_of_isOpen hK))
  refine K.normalCore_le (hγ K.normalCore inferInstance ho ?_ fun V O δ h1 h2 g => h V _ _ h1 (place_inertia_conj h2 g))
  refine IsPGroup.iff_card.1 fun q => ⟨e, ?_⟩
  induction q using QuotientGroup.induction_on with | _ a => ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  intro g
  rw [← conj_pow]
  exact he _

end
end AbsoluteGrothendieck.CurveSurfaceGroup

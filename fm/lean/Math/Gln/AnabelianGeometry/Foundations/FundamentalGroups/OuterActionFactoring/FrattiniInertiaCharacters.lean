import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FrattiniInertiaGeneration
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.FrobeniusOnCanonicalGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.StabilizerTrivialOnTower

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem eqOn_topologicalClosure_of_isOpen_ker {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {l : ℕ} (φ ψ : G →* Multiplicative (ZMod l)) (hφ : IsOpen (φ.ker : Set G))
    (hψ : IsOpen (ψ.ker : Set G)) (s : Set G) (hs : ∀ x ∈ s, φ x = ψ x) :
    ∀ x ∈ (Subgroup.closure s).topologicalClosure, φ x = ψ x := by
  let E : Subgroup G := MonoidHom.eqLocus φ ψ
  have hker : φ.ker ⊓ ψ.ker ≤ E := by
    intro g hg
    change φ g = ψ g
    rw [(MonoidHom.mem_ker).mp (Subgroup.mem_inf.mp hg).1,
      (MonoidHom.mem_ker).mp (Subgroup.mem_inf.mp hg).2]
  have hEo : IsOpen (E : Set G) :=
    Subgroup.isOpen_mono hker (by rw [Subgroup.coe_inf]; exact hφ.inter hψ)
  have hle : (Subgroup.closure s).topologicalClosure ≤ E :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le E).mpr hs)
      (Subgroup.isClosed_of_isOpen E hEo)
  exact fun x hx => hle hx

theorem comap_symm_valuation_lt_one_iff_of_fixed {M : Type} [Field M] (W : ValuationSubring M) (τ : M ≃+* M) (x : M)
    (hx : τ.symm x = x) :
    (W.comap τ.symm.toRingHom).valuation x < 1 ↔ W.valuation x < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_not_mem, valuation_lt_one_iff_mem_and_inv_not_mem]
  have hx' : τ.symm x⁻¹ = x⁻¹ := by rw [map_inv₀, hx]
  change (τ.symm x ∈ W ∧ (x = 0 ∨ τ.symm x⁻¹ ∉ W)) ↔ _
  rw [hx, hx']

theorem towerLift_conj_preserves_char_inertia (hEta : GenericPointPlaceUnique) (hFun : BaseChangeCurveIsFunctionField)
    {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ) (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA)
    (hl : l.Prime) (hlk : (l : k) ≠ 0) (S : Set (HPlace k L))
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (si : A ≃ₐ[L] A) (τ : RingAut (ExtendedTower k L A F AA l S)) (hτ : IsTowerLift io si τ)
    (hk : KeepsBaseField (K := F) τ)
    (χ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) →* Multiplicative (ZMod l))
    (hχ : IsOpen (χ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))))
    (W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S))
    (hW : ∃ V ∈ ConstantAndGenericPlaces k L A F S \ ConstantPlacesOver k L A F S, W.1.comap (algebraMap F _) = V.1)
    (x : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hx : x ∈ twStab W) :
    χ (GaloisConjMulEquiv τ hk x) = χ x := by
  have := isIntegral_extendedTower k L A F AA l S
  have hbase := towerBase_of_isBaseChangeFunctionField hFun l hB hAA hAlg hl hlk
  let c := GaloisConjMulEquiv τ hk
  have hc : Continuous c := galoisConjMulEquiv_cont τ hk
  obtain ⟨zk, hz⟩ := exists_twRoots_of_isAlgClosed (A := A) l hl hB.1 hlk
  obtain ⟨⟨can, hcan, -⟩, hgenc⟩ := canonical_inertia_generators A F AA l (ConstantAndGenericPlaces k L A F S) hbase _ hz W
  have hfixA : ∀ b : A, τ.symm (algebraMap F _ (algebraMap A F b)) =
      algebraMap F _ (algebraMap A F (si.symm b)) := fun b => by
    rw [RingEquiv.symm_apply_eq, hτ.2]; simp
  have hfixL : ∀ a : L, τ.symm (algebraMap F (ExtendedTower k L A F AA l S) (algebraMap L F a)) =
      algebraMap F _ (algebraMap L F a) := fun a => by
    rw [RingEquiv.symm_apply_eq, isTowerLift_fixes_base io hio si τ hτ a]
  let W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S) := ⟨W.1.comap τ.symm.toRingHom, by
      intro h; apply W.2.1; ext y
      have : τ y ∈ W.1.comap τ.symm.toRingHom := by rw [h]; trivial
      simpa using this,
    fun b => by
      change τ.symm (algebraMap F _ (algebraMap A F b)) ∈ W.1
      rw [hfixA]; exact W.2.2 _⟩
  obtain ⟨V, ⟨hVS, hVS0⟩, hWV⟩ := hW
  have hVeta : ∀ a : L, V.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1 := by
    rcases hVS with h | h
    · exact absurd h hVS0
    · exact h
  have hmemW : ∀ f : F, algebraMap F (ExtendedTower k L A F AA l S) f ∈ W.1 ↔ f ∈ V.1 := fun f => by
    rw [← hWV]; exact Iff.rfl
  obtain ⟨f0, hf0⟩ : ∃ f0 : F, f0 ∉ V.1 := by
    by_contra h; exact V.2.2 (eq_top_iff.mpr fun f _ => by by_contra h'; exact h ⟨f, h'⟩)
  obtain ⟨f0', hf0'⟩ := hk.1 f0
  have hP'top : W'.1.comap (algebraMap F (ExtendedTower k L A F AA l S)) ≠ ⊤ := by
    intro h
    have : f0' ∈ W'.1.comap (algebraMap F (ExtendedTower k L A F AA l S)) := by rw [h]; trivial
    change τ.symm (algebraMap F _ f0') ∈ W.1 at this
    rw [← hf0', RingEquiv.symm_apply_apply, hmemW] at this
    exact hf0 this
  let P' : HPlace A F := ⟨W'.1.comap (algebraMap F _), fun b => W'.2.2 b, hP'top⟩
  have hfixmem : ∀ f : F, τ.symm (algebraMap F (ExtendedTower k L A F AA l S) f) = algebraMap F _ f →
      (f ∈ P'.1 ↔ f ∈ V.1) := fun f hf => by
    change τ.symm (algebraMap F _ f) ∈ W.1 ↔ _
    rw [hf, hmemW]
  have hP'eta : ∀ a : L,
      P'.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1 := by
    intro a
    set d := algebraMap L F a - algebraMap A F (algebraMap L A a)
    have hd : τ.symm (algebraMap F (ExtendedTower k L A F AA l S) d) = algebraMap F _ d := by
      simp only [d, map_sub, hfixL, hfixA, AlgEquiv.commutes]
    have hd' : τ.symm (algebraMap F (ExtendedTower k L A F AA l S) d⁻¹) = algebraMap F _ d⁻¹ := by
      rw [map_inv₀, map_inv₀, hd]
    have := hVeta a
    rw [valuation_lt_one_iff_mem_and_inv_not_mem] at this ⊢
    rw [hfixmem d hd, hfixmem d⁻¹ hd']
    exact this
  have hVP : V = P' := hEta k L A F hB V P' hVeta hP'eta
  have hcom : W.1.comap (algebraMap F _) = W'.1.comap (algebraMap F _) := by
    rw [hWV, hVP]
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds A F AA l (ConstantAndGenericPlaces k L A F S) hbase W W' hcom
  let ph : RingAut (ExtendedTower k L A F AA l S) := τ.trans (g.symm : _ ≃ₐ[F] _).toRingEquiv
  have hph : ∀ m, ph m = g.symm (τ m) := fun m => rfl
  have hphs : ∀ m, ph.symm m = τ.symm (g m) := fun m => rfl
  have hkeep : ∀ y : F, ∃ y' : F, ph (algebraMap F _ y) = algebraMap F _ y' := fun y => by
    obtain ⟨y', hy'⟩ := hk.1 y; exact ⟨y', by rw [hph, hy', AlgEquiv.commutes]⟩
  have hkeep' : ∀ y : F, ∃ y' : F, ph.symm (algebraMap F _ y) = algebraMap F _ y' := fun y => by
    obtain ⟨y', hy'⟩ := hk.2 y; exact ⟨y', by rw [hphs, AlgEquiv.commutes, hy']⟩
  have hroots : ∀ a : ℕ, ph (algebraMap F _ (algebraMap A F (algebraMap k A (zk a)))) =
      algebraMap F _ (algebraMap A F (algebraMap k A (zk a))) ^ 1 := fun a => by
    rw [pow_one, hph, hτ.2, AlgEquiv.commutes]
    congr 2
    rw [IsScalarTower.algebraMap_apply k L A, si.commutes]
  have hWfix : W.1.comap ph.toRingHom = W.1 := by
    ext m
    change g.symm (τ m) ∈ W.1 ↔ m ∈ W.1
    rw [← hg]
    change τ.symm (τ m) ∈ W.1 ↔ _
    rw [RingEquiv.symm_apply_apply]
  have hconj : twIsConj ph can (g⁻¹ * c can * g) := fun m => by
    rw [hphs, hph]; rfl
  have hfc := twFrobCan canonical_inertia_generators A F AA l (ConstantAndGenericPlaces k L A F S) hbase _ hz 1 ph hkeep hkeep' hroots W
    hWfix can _ hcan hconj
  have hccan : c can = g * can * g⁻¹ := by
    rw [pow_one] at hfc
    calc c can = g * (g⁻¹ * c can * g) * g⁻¹ := by group
      _ = g * can * g⁻¹ := by rw [hfc]
  have hcan' : χ (c can) = χ can := by
    rw [hccan, map_mul, map_mul, map_inv]
    rw [mul_comm (χ g), mul_assoc, mul_inv_cancel, mul_one]
  have hcχ : IsOpen ((χ.comp c.toMonoidHom).ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
    have : ((χ.comp c.toMonoidHom).ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) =
        c ⁻¹' (χ.ker : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by ext; exact Iff.rfl
    rw [this]; exact hχ.preimage hc
  rw [hgenc can hcan] at hx
  have hx' : x ∈ (Subgroup.closure ({can} : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))).topologicalClosure := by
    rwa [← Subgroup.zpowers_eq_closure]
  exact eqOn_topologicalClosure_of_isOpen_ker (χ.comp c.toMonoidHom) χ hcχ hχ {can}
    (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hcan') x hx'

end G
end PadicSections

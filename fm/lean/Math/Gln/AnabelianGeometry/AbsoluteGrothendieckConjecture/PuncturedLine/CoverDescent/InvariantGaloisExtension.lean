import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.SemilinearConjugation

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra (RatFunc K) Ω] [Algebra K Ω]

theorem dn_fin {m : ℕ} (y : Fin m → K) (T : Finset (Geo K Ω))
    (hT : ∀ V : Subgroup (Geo K Ω), Adm K y V → Subgroup.closure (T : Set (Geo K Ω)) ⊔ V = ⊤)
    (Q : Type) [Group Q] [Finite Q] : Finite {f : Geo K Ω →* Q // Adm K y f.ker} := by
  refine Finite.of_injective (fun f => fun x : T => f.1 x) fun f g h => ?_
  have h1 : Adm K y (f.1.ker ⊓ g.1.ker) := ⟨inferInstance, f.2.2.1.inter g.2.2.1,
    fun δ hδ => ⟨f.2.2.2 δ hδ, g.2.2.2 δ hδ⟩⟩
  have h2 : ⊤ ≤ f.1.eqLocus g.1 := by
    rw [← hT _ h1, sup_le_iff, Subgroup.closure_le]
    exact ⟨fun x hx => congrFun h ⟨x, hx⟩, fun x hx => (MonoidHom.mem_ker.1 hx.1).trans (MonoidHom.mem_ker.1 hx.2).symm⟩
  exact Subtype.ext (MonoidHom.ext fun x => h2 (Subgroup.mem_top x))

variable [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] [IsAlgClosed K] [CharZero K]

theorem dn_fld {m : ℕ} (y : Fin m → K) (T : Finset (Geo K Ω))
    (hT : ∀ V : Subgroup (Geo K Ω), Adm K y V → Subgroup.closure (T : Set (Geo K Ω)) ⊔ V = ⊤)
    (V : Subgroup (Geo K Ω)) (hV : Adm K y V) : ∃ L : IntermediateField (RatFunc K) Ω,
    FiniteDimensional (RatFunc K) L ∧ IsGalois (RatFunc K) L ∧
    (∀ γ : Geo K Ω, (∀ z ∈ L, (γ : Ω ≃ₐ[RatFunc K] Ω) z = z) → γ ∈ V) ∧
    ∀ (S : Ω ≃+* Ω) (τ : RatFunc K ≃+* RatFunc K) (σ : K ≃+* K),
      (∀ f : RatFunc K, S (algebraMap _ Ω f) = algebraMap _ Ω (τ f)) →
      (∀ c : K, S (algebraMap K Ω c) = algebraMap K Ω (σ c)) → τ RatFunc.X = RatFunc.X →
      (∀ c : Fin m, σ (y c) = y c) → ∀ z ∈ L, S.symm z ∈ L := by
  have hc0 : CharZero (RatFunc K) := charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  have hG : IsGalois (RatFunc K) Ω := IsAlgClosure.isGalois _ _
  have hs : Function.Surjective (dnE K Ω) := fun g => ⟨g.1, rfl⟩
  have hcp : CompactSpace (Geo K Ω) := ⟨by rw [← hs.range_eq]; exact isCompact_range coverDescent_extensionContinuous⟩
  have hn := hV.1
  have hq : Finite (Geo K Ω ⧸ V) := V.quotient_finite_of_isOpen hV.2.1
  have hf := dn_fin y T hT (Geo K Ω ⧸ V)
  let H : Subgroup (Ω ≃ₐ[RatFunc K] Ω) :=
    ⨅ f : {f : Geo K Ω →* Geo K Ω ⧸ V // Adm K y f.ker}, f.1.ker.comap (dnE K Ω)
  have hH : ∀ g : Ω ≃ₐ[RatFunc K] Ω, g ∈ H ↔
      ∀ f : {f : Geo K Ω →* Geo K Ω ⧸ V // Adm K y f.ker}, f.1 (dnE K Ω g) = 1 := fun g => Subgroup.mem_iInf
  have ho : IsOpen (H : Set (Ω ≃ₐ[RatFunc K] Ω)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => f.2.2.1.preimage coverDescent_extensionContinuous
  have hN : H.Normal := ⟨fun a ha g => (hH _).2 fun f => by
    rw [map_mul, map_mul, map_mul, map_mul, (hH a).1 ha f, mul_one, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
      map_one]⟩
  have hfx : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  obtain ⟨h1, h2⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField H)).1
    (by rw [hfx]; exact ⟨ho, hN⟩)
  refine ⟨_, h1, h2, fun γ hγ => ?_, fun S τ σ h hK ht hy z hz => ?_⟩
  · have h3 : (γ : Ω ≃ₐ[RatFunc K] Ω) ∈ H := by
      rw [← hfx, IntermediateField.mem_fixingSubgroup_iff]
      exact hγ
    have h4 := (hH _).1 h3 ⟨QuotientGroup.mk' V, by rw [QuotientGroup.ker_mk']; exact hV⟩
    exact (QuotientGroup.eq_one_iff _).1 h4
  · rw [IntermediateField.mem_fixedField_iff] at hz ⊢
    intro g hg
    have h3 : dnC S τ h g ∈ H := (hH _).2 fun f => (hH g).1 hg
      ⟨f.1.comp ((dnE K Ω).comp ((dnC S τ h).comp (Geo K Ω).subtype)), dn_adm S τ h σ hK ht y hy _ f.2⟩
    have h4 := hz _ h3
    rw [dn_C] at h4
    exact S.eq_symm_apply.2 h4

end
end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂

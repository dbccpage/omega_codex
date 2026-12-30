import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace TranscendenceDegreePoints

theorem exists_ringHom {R S : Type} [CommRing R] [CommRing S] (a : Sp S ⟶ Sp R) : ∃ φ : R →+* S, specMapOfRingHom₂ φ = a :=
  ⟨(Spec.preimage a).hom, by simp [specMapOfRingHom₂]⟩

theorem specMap_injective₅ {R S : Type} [CommRing R] [CommRing S] {φ ψ : R →+* S} (h : specMapOfRingHom₂ φ = specMapOfRingHom₂ ψ) : φ = ψ := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

theorem specMap_comp₁₁ {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) :
    specMapOfRingHom₂ (ψ.comp φ) = specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ φ := by
  simp only [specMapOfRingHom₂, CommRingCat.ofHom_comp, Spec.map_comp]

theorem surjective_of_surjectiveOnStalks {E F : Type} [Field E] [Field F] (φ : E →+* F) (h : SurjectiveOnStalks (specMapOfRingHom₂ φ)) :
    Function.Surjective φ := by
  have h2 : φ.SurjectiveOnStalks := (HasRingHomProperty.Spec_iff (P := @SurjectiveOnStalks)).1 h
  intro s
  obtain ⟨x, r, c, hc, hr, e⟩ := (RingHom.surjectiveOnStalks_iff_forall_ideal.1 h2) ⊥ bot_ne_top s
  have hc0 : c ≠ 0 := by simpa using hc
  have hr0 : φ r ≠ 0 := by simpa using hr
  have e1 : φ r * s = φ x := by
    apply mul_left_cancel₀ hc0
    rw [← mul_assoc, e]
  refine ⟨x / (r : E), ?_⟩
  rw [map_div₀, ← e1]
  field_simp

theorem fact {X : SmallScheme₂} {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) :
    ∃ (K : Type) (_ : Field K) (w : Sp K ⟶ X) (_ : IsPreimmersion w) (θ : K →+* Ω), specMapOfRingHom₂ θ ≫ w = x :=
  ⟨X.residueField (x (IsLocalRing.closedPoint Ω)), inferInstance, X.fromSpecResidueField _, inferInstance,
    (X.descResidueField (Scheme.stalkClosedPointTo x)).hom,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X x⟩

theorem trdeg_le_of_isPreimmersion {κ K : Type} [Field κ] [Field K] {X : SmallScheme₂} {f : X ⟶ Sp κ} {d : ℕ} (h : TDu f d) (w : Sp K ⟶ X)
    [IsPreimmersion w] (ψ : κ →+* K) (hψ : w ≫ f = specMapOfRingHom₂ ψ) : @Algebra.trdeg κ K _ _ ψ.toAlgebra ≤ d := by
  let _ := ψ.toAlgebra
  exact h K w hψ inferInstance

end TranscendenceDegreePoints

open TranscendenceDegreePoints in
theorem etaleTrdegBound_holds : EtaleTrdegBound := by
  intro κ _ X V f e _ d h Ω _ _ x hx hp
  obtain ⟨K, _, w, _, θ, hθ⟩ := fact (x ≫ e)
  obtain ⟨ψ, hψ⟩ := exists_ringHom (w ≫ f)
  have htr := trdeg_le_of_isPreimmersion h w ψ hψ.symm
  have hc : θ.comp ψ = algebraMap κ Ω := by
    apply specMap_injective₅
    rw [specMap_comp₁₁, hψ, ← Category.assoc, hθ, Category.assoc, hx]
  have hq : LocallyQuasiFinite (x ≫ e) := inferInstance
  rw [← hθ] at hq
  have hq' : LocallyQuasiFinite (specMapOfRingHom₂ θ) := LocallyQuasiFinite.of_comp _ w
  have hq2 : θ.QuasiFinite := (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).1 hq'
  let _ := ψ.toAlgebra
  let _ := θ.toAlgebra
  have : IsScalarTower κ K Ω := .of_algebraMap_eq' hc.symm
  have : Algebra.QuasiFinite K Ω := hq2
  have : Module.Finite K Ω := .of_quasiFinite
  have h0 : Algebra.trdeg K Ω = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq κ K (A := Ω), h0, add_zero]
  exact htr

end EtaleCohomologyTheory
end
end
section
open Polynomial Cardinal
noncomputable section
namespace EtaleCohomologyTheory
namespace TranscendenceDegreePoints

theorem card_sub_one {a : Cardinal.{0}} {c : ℕ} (h : 1 + a ≤ (c : Cardinal) + 1) : a ≤ c := by
  have ha : a < ℵ₀ := lt_of_le_of_lt (le_add_self) (lt_of_le_of_lt h (by exact_mod_cast natCast_lt_aleph0 (n := c + 1)))
  obtain ⟨n, rfl⟩ := lt_aleph0.1 ha
  have h' : 1 + n ≤ c + 1 := by exact_mod_cast h
  exact_mod_cast (by omega : n ≤ c)

theorem fib_core {κ K Ω Ω' : Type} [Field κ] [Field K] [Field Ω] [Field Ω'] [Algebra Ω Ω'] (c : ℕ)
    (u : κ[X] →+* K) (γ : κ[X] →+* Ω) (hγ : Function.Injective γ) (σ : K →+* Ω')
    (comm : σ.comp u = (algebraMap Ω Ω').comp γ)
    (hgen : IntermediateField.adjoin Ω (Set.range σ) = ⊤)
    (htr : @Algebra.trdeg κ K _ _ (u.comp (algebraMap κ κ[X])).toAlgebra ≤ (c + 1 : ℕ)) :
    Algebra.trdeg Ω Ω' ≤ c := by
  have hu : Function.Injective u := by
    have : Function.Injective (σ.comp u) := by
      rw [comm]; exact (algebraMap Ω Ω').injective.comp hγ
    exact Function.Injective.of_comp (f := σ) this
  let _ : Algebra κ[X] K := u.toAlgebra
  let _ : Algebra κ K := (u.comp (algebraMap κ κ[X])).toAlgebra
  have : IsScalarTower κ κ[X] K := .of_algebraMap_eq' rfl
  have : FaithfulSMul κ[X] K := (faithfulSMul_iff_algebraMap_injective _ _).2 hu
  have h2 : Algebra.trdeg κ[X] K ≤ c := by
    apply card_sub_one
    have e : 1 + Algebra.trdeg κ[X] K = Algebra.trdeg κ K := by
      rw [← Polynomial.trdeg_of_isDomain (R := κ), trdeg_add_eq]
    rw [e]
    exact_mod_cast htr
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ[X] K
  have hrange : Set.range ((↑) : s → K) = s := Subtype.range_coe
  have halg := hs.isAlgebraic
  rw [hrange] at halg
  let A := Algebra.adjoin Ω (σ '' s)
  have hA : ∀ z ∈ Algebra.adjoin κ[X] s, σ z ∈ A := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      have : σ (algebraMap κ[X] K r) = algebraMap Ω Ω' (γ r) := congrArg (fun φ => φ r) comm
      rw [this]
      exact A.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
  let ρ : Algebra.adjoin κ[X] s →+* A :=
    (σ.comp (algebraMap (Algebra.adjoin κ[X] s) K)).codRestrict A.toSubsemiring (fun z => hA z z.2)
  have hρ : Function.Injective ρ := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (σ.injective this)
  have hK : ∀ k, IsAlgebraic A (σ k) := fun k =>
    (halg.isAlgebraic k).ringHom_of_comp_eq ρ σ hρ rfl
  let C : IntermediateField Ω Ω' := ((Subalgebra.algebraicClosure A Ω').restrictScalars Ω).toIntermediateField
    (fun x hx => IsAlgebraic.inv hx)
  have hC : IntermediateField.adjoin Ω (Set.range σ) ≤ C := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact hK k
  rw [hgen] at hC
  have : Algebra.IsAlgebraic A Ω' := ⟨fun z => hC (IntermediateField.mem_top (x := z))⟩
  calc Algebra.trdeg Ω Ω' ≤ #(σ '' s) := Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω (σ '' s)
    _ ≤ #s := mk_image_le
    _ = Algebra.trdeg κ[X] K := hs.cardinalMk_eq_trdeg
    _ ≤ c := h2

end TranscendenceDegreePoints
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace TranscendenceDegreePoints

theorem gen_of_preim {R K Ω Ω' : Type} [CommRing R] [Field K] [Field Ω] [Field Ω'] [Algebra Ω Ω'] {V : SmallScheme₂}
    (h : V ⟶ Sp R) (γ : R →+* Ω) (w : Sp K ⟶ V) (u : R →+* K) (hu : w ≫ h = specMapOfRingHom₂ u) (σ : K →+* Ω')
    (comm : σ.comp u = (algebraMap Ω Ω').comp γ) (x : Sp Ω' ⟶ pullback h (specMapOfRingHom₂ γ)) [IsPreimmersion x]
    (h₁ : x ≫ pullback.fst h (specMapOfRingHom₂ γ) = specMapOfRingHom₂ σ ≫ w) (h₂ : x ≫ pullback.snd h (specMapOfRingHom₂ γ) = specMapOfRingHom₂ (algebraMap Ω Ω')) :
    IntermediateField.adjoin Ω (Set.range σ) = ⊤ := by
  let E := IntermediateField.adjoin Ω (Set.range σ)
  let σE : K →+* E := σ.codRestrict E.toSubfield.toSubring.toSubsemiring
    (fun k => IntermediateField.subset_adjoin Ω _ ⟨k, rfl⟩)
  have e1 : (algebraMap E Ω').comp σE = σ := rfl
  have e2 : σE.comp u = (algebraMap Ω E).comp γ := by
    refine RingHom.ext fun r => (algebraMap E Ω').injective ?_
    exact congrArg (fun φ => φ r) comm
  let b : Sp E ⟶ pullback h (specMapOfRingHom₂ γ) := pullback.lift (specMapOfRingHom₂ σE ≫ w) (specMapOfRingHom₂ (algebraMap Ω E))
    (by rw [Category.assoc, hu, ← specMap_comp₁₁, ← specMap_comp₁₁, e2])
  have hb : specMapOfRingHom₂ (algebraMap E Ω') ≫ b = x := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← specMap_comp₁₁, e1, h₁]
    · rw [Category.assoc, pullback.lift_snd, ← specMap_comp₁₁, h₂]
      rfl
  have h3 : SurjectiveOnStalks (specMapOfRingHom₂ (algebraMap E Ω') ≫ b) := by rw [hb]; infer_instance
  have h4 : SurjectiveOnStalks (specMapOfRingHom₂ (algebraMap E Ω')) := SurjectiveOnStalks.of_comp _ b
  have h5 := surjective_of_surjectiveOnStalks _ h4
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨e, rfl⟩ := h5 z
  exact e.2

theorem fib_aux {κ Ω Ω' : Type} [Field κ] [Field Ω] [Field Ω'] [Algebra Ω Ω'] (c : ℕ) {V : SmallScheme₂} (f : V ⟶ Sp κ)
    (h : V ⟶ Sp κ[X]) (hf : h ≫ specMapOfRingHom₂ (algebraMap κ κ[X]) = f) (hT : TDu f (c + 1)) (γ : κ[X] →+* Ω)
    (hγ : Function.Injective γ) (x : Sp Ω' ⟶ pullback h (specMapOfRingHom₂ γ))
    (hx : x ≫ pullback.snd h (specMapOfRingHom₂ γ) = specMapOfRingHom₂ (algebraMap Ω Ω')) [IsPreimmersion x] : Algebra.trdeg Ω Ω' ≤ c := by
  obtain ⟨K, _, w, _, σ, hσ⟩ := fact (x ≫ pullback.fst h (specMapOfRingHom₂ γ))
  obtain ⟨u, hu⟩ := exists_ringHom (w ≫ h)
  have hψ : w ≫ f = specMapOfRingHom₂ (u.comp (algebraMap κ κ[X])) := by
    rw [specMap_comp₁₁, hu, ← hf, Category.assoc]
  have htr := trdeg_le_of_isPreimmersion hT w _ hψ
  have comm : σ.comp u = (algebraMap Ω Ω').comp γ := by
    apply specMap_injective₅
    rw [specMap_comp₁₁, specMap_comp₁₁, hu, ← Category.assoc, hσ, Category.assoc, pullback.condition, ← Category.assoc, hx]
  exact fib_core c u γ hγ σ comm (gen_of_preim h γ w u hu.symm σ comm x hσ.symm hx) (by exact_mod_cast htr)

end TranscendenceDegreePoints

open TranscendenceDegreePoints in
theorem genericFibreTrdegBound_holds : GenericFibreTrdegBound := by
  intro κ _ c V f h hf hT Ω _ _ Ω' _ _ x hx hp
  exact fib_aux c f h hf hT _ ((algebraMap (RatFunc κ) Ω).injective.comp (IsFractionRing.injective _ _)) x hx

end EtaleCohomologyTheory
end
end

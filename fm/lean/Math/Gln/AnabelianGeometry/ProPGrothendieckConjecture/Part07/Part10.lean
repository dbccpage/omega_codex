import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open scoped NumberField Pointwise

theorem mk_lift {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    [Algebra.IsInvariant A B G] (Q : Ideal B) [Q.IsPrime] (φ : B ≃+* B)
    (hφ : ∀ a : A, φ (algebraMap A B a) - algebraMap A B a ∈ Q) :
    ∃ h : G, ∀ b, φ (h • b) - b ∈ Q := by
  have hfix : ∀ (h : G) (a : A), h • algebraMap A B a = algebraMap A B a := fun h a => smul_algebraMap h a
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := G) Q (Q.comap φ) (by
    ext a
    simp only [Ideal.mem_comap]
    exact ⟨fun h => (Q.sub_mem_iff_left h).1 (hφ a), fun h => (Q.sub_mem_iff_right h).1 (hφ a)⟩)
  let ψ : B ≃+* B := (MulSemiringAction.toRingEquiv G B h).trans φ
  have hψ : ∀ b, ψ b = φ (h • b) := fun _ => rfl
  have hQ : Q = Q.map (ψ : B →+* B) := by
    have : Q.comap ψ = Q := by
      ext b
      rw [Ideal.mem_comap, hψ, ← Ideal.mem_comap, hh, Ideal.smul_mem_pointwise_smul_iff]
    conv_rhs => rw [← this]
    exact (Ideal.map_comap_of_surjective (ψ : B →+* B) ψ.surjective Q).symm
  let σ : (B ⧸ Q) ≃ₐ[A ⧸ Q.under A] B ⧸ Q :=
    { Ideal.quotientEquiv Q Q ψ hQ with
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk Q (ψ (algebraMap A B a)) = Ideal.Quotient.mk Q (algebraMap A B a)
        rw [Ideal.Quotient.eq, hψ, hfix]
        exact hφ a }
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q σ
  refine ⟨h * k.1⁻¹, fun b => ?_⟩
  have e := DFunLike.congr_fun hk (Ideal.Quotient.mk Q (k.1⁻¹ • b))
  change Ideal.Quotient.mk Q (k.1 • k.1⁻¹ • b) = Ideal.Quotient.mk Q (ψ (k.1⁻¹ • b)) at e
  rw [smul_inv_smul, hψ] at e
  rw [mul_smul, ← Ideal.Quotient.eq, ← e]

theorem mk_frac {Ω : Type} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] (Q : Ideal (𝓞 Ω)) [Q.IsMaximal] (x : Ω) :
    ∃ n d : 𝓞 Ω, d ∉ Q ∧ (x * d = n ∨ x * n = d) := by
  let K := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField K := {}
  have : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ Q
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨Q.under (𝓞 K), inferInstance, Ideal.IsMaximal.ne_bot_of_isIntegral_int _⟩
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := K) ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  refine ⟨algebraMap _ _ n, algebraMap _ _ d.1, d.2, ?_⟩
  rcases h with h | h
  · exact Or.inl (congrArg (algebraMap K Ω) h)
  · exact Or.inr (congrArg (algebraMap K Ω) h)

theorem mk_place {Ω : Type} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] (Q : Ideal (𝓞 Ω)) [hQ : Q.IsMaximal]
    (g : Ω ≃ₐ[ℚ] Ω) (hg : ∀ b : 𝓞 Ω, g • b - b ∈ Q) : ∃ V : ValuationSubring Ω, In V g := by
  obtain ⟨V, hV, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ Ω).toSubring) Q hQ.ne_top
  have h1 : ∀ b : 𝓞 Ω, V.valuation (b : Ω) ≤ 1 := fun b => (V.valuation_le_one_iff _).2 (hV b.2)
  have h2 : ∀ b : 𝓞 Ω, b ∈ Q → V.valuation (b : Ω) < 1 := fun b hb => hI ⟨b, hb, rfl⟩
  have h3 : ∀ b : 𝓞 Ω, b ∉ Q → V.valuation (b : Ω) = 1 := by
    intro b hb
    obtain ⟨c, q, hq, e⟩ := hQ.exists_inv hb
    refine le_antisymm (h1 b) (not_lt.1 fun hlt => ?_)
    have e' : (c : Ω) * b + q = 1 := by exact_mod_cast congrArg (fun z : 𝓞 Ω => (z : Ω)) e
    have : V.valuation ((c : Ω) * b + q) < 1 := by
      refine V.valuation.map_add_lt ?_ (h2 q hq)
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (h1 c) zero_le hlt
    rw [e', map_one] at this
    exact lt_irrefl _ this
  refine ⟨V, fun x hx => ?_⟩
  have hx1 := (V.valuation_le_one_iff _).2 hx
  obtain ⟨b, s, hs, e⟩ : ∃ b s : 𝓞 Ω, s ∉ Q ∧ x * s = b := by
    obtain ⟨n, d, hd, h | h⟩ := mk_frac Q x
    · exact ⟨n, d, hd, h⟩
    · refine ⟨d, n, fun hn => ?_, h⟩
      have := h3 d hd
      rw [← h, map_mul] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_right hx1 zero_le (h2 n hn)).ne this
  have hgs : g • s ∉ Q := fun h => hs ((Q.sub_mem_iff_right h).1 (hg s))
  have hm : (g • b - b) * s - b * (g • s - s) ∈ Q := Q.sub_mem (Q.mul_mem_right _ (hg b)) (Q.mul_mem_left _ (hg s))
  have k := h2 _ hm
  have e2 : (((g • b - b) * s - b * (g • s - s) : 𝓞 Ω) : Ω) = (g x - x) * ((g • s : 𝓞 Ω) : Ω) * s := by
    change (g (b : Ω) - b) * s - b * (g (s : Ω) - s) = (g x - x) * g (s : Ω) * s
    rw [← e, map_mul]
    ring
  rwa [e2, map_mul, map_mul, h3 _ hgs, h3 _ hs, mul_one, mul_one] at k

theorem mk_ram {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (H : Module.finrank ℚ E ≠ 1) :
    ∃ (P : Ideal (𝓞 E)) (_ : P.IsMaximal) (τ : E ≃ₐ[ℚ] E), τ ≠ 1 ∧ ∀ a : 𝓞 E, τ • a - a ∈ P := by
  obtain ⟨P, _, hP⟩ := NumberField.exists_not_isUnramifiedAt_int (K := E) (𝒪 := 𝓞 E) H
  refine ⟨P, inferInstance, ?_⟩
  by_contra! hc
  apply hP
  have : (P.under ℤ).IsMaximal := Ideal.IsMaximal.under _ P
  have hb : P.inertia (E ≃ₐ[ℚ] E) = ⊥ := by
    rw [eq_bot_iff]
    intro τ hτ
    by_contra h
    obtain ⟨a, ha⟩ := hc τ h
    exact ha (hτ a)
  rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx (P.under ℤ) _ (E ≃ₐ[ℚ] E),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := E ≃ₐ[ℚ] E) (P.under ℤ) P, hb, Subgroup.card_bot]

theorem mk_top (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω))
    (hU : ∀ (V : ValuationSubring Ω) (g : Ω ≃ₐ[ℚ] Ω), In V g → g ∈ U) (g : Ω ≃ₐ[ℚ] Ω) : g ∈ U := by
  have : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField ℚ Ω, E.fixingSubgroup = U.toSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩⟩
  obtain ⟨_, hG⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).1
    (by rw [hE]; exact ⟨U.isOpen', U.isNormal'⟩)
  have : NumberField E := {}
  change g ∈ U.toSubgroup
  by_cases H : Module.finrank ℚ E = 1
  · rw [← hE, IntermediateField.finrank_eq_one_iff.1 H, IntermediateField.fixingSubgroup_bot]
    trivial
  exfalso
  have : @IsGalois ℚ _ E _ DivisionRing.toRatAlgebra := hG
  obtain ⟨P, _, τ, hτ, hP⟩ := mk_ram H
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) P
  let t : Ω ≃ₐ[ℚ] Ω := τ.liftNormal Ω
  have ht : ∀ x : E, t x = τ x := fun x => τ.liftNormal_commutes Ω x
  have : IsGalois E Ω := IsGalois.tower_top_of_isGalois ℚ E Ω
  let : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : SMulCommClass (Ω ≃ₐ[E] Ω) (𝓞 E) (𝓞 Ω) := ⟨fun h a b => by
    apply Subtype.ext
    change h (algebraMap E Ω a * b) = algebraMap E Ω a * h b
    rw [map_mul, h.commutes]⟩
  have : ContinuousSMul (Ω ≃ₐ[E] Ω) (𝓞 Ω) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    convert stabilizer_isOpen_of_isIntegral (K := E) (b : Ω) using 2
    ext h
    exact Subtype.ext_iff
  have : Algebra.IsInvariant (𝓞 E) (𝓞 Ω) (Ω ≃ₐ[E] Ω) := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (b : Ω)).2
      fun h => congrArg Subtype.val (hb h)
    have hi : IsIntegral ℤ a := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap E Ω).injective).1 (ha ▸ b.2)
    exact ⟨⟨a, hi⟩, Subtype.ext ha⟩⟩
  obtain ⟨h, hh⟩ := mk_lift (A := 𝓞 E) (G := Ω ≃ₐ[E] Ω) Q (MulSemiringAction.toRingEquiv _ _ t) fun a => by
    have e : MulSemiringAction.toRingEquiv _ _ t (algebraMap (𝓞 E) (𝓞 Ω) a) = algebraMap (𝓞 E) (𝓞 Ω) (τ • a) :=
      Subtype.ext (ht a)
    rw [e, ← map_sub]
    exact (Ideal.mem_of_liesOver Q P _).1 (hP a)
  obtain ⟨V, hV⟩ := mk_place Q (t * h.restrictScalars ℚ) hh
  have hm : t * h.restrictScalars ℚ ∈ E.fixingSubgroup := hE ▸ hU V _ hV
  apply hτ
  ext x
  have e := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hm x x.2
  have e1 : h x = x := h.commutes x
  change t (h x) = x at e
  rw [e1, ht] at e
  exact e

def MK' : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (U : Subgroup (Ω ≃ₐ[ℚ] Ω)),
  IsOpen (U : Set (Ω ≃ₐ[ℚ] Ω)) → U.Normal →
  (∀ g : Ω ≃ₐ[ℚ] Ω, (∃ V : ValuationSubring Ω, ∀ x ∈ V, V.valuation (g x - x) < 1) → g ∈ U) → U = ⊤

example : MK' ↔ RatNoUnramifiedExtension₂ := by
  constructor
  · intro H Ω _ _ _ U hU g
    change g ∈ U.toSubgroup
    rw [H Ω U.toSubgroup U.isOpen' U.isNormal' fun g ⟨V, hV⟩ => hU V g hV]
    trivial
  · intro H Ω _ _ _ U ho hn hU
    exact eq_top_iff.2 fun g _ => H Ω ⟨⟨U, ho⟩, hn⟩ (fun V g hV => hU g ⟨V, hV⟩) g

theorem mk : PlaceExtensionsConjugate → RatNoUnramifiedExtension₂ := fun _ => mk_top

theorem mk_member : ∃ U : OpenNormalSubgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    IsAlgClosure ℚ (AlgebraicClosure ℚ) ∧
      ∀ (V : ValuationSubring (AlgebraicClosure ℚ)) (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), In V g → g ∈ U :=
  ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩, AlgebraicClosure.instIsAlgClosure ℚ, fun _ _ _ => trivial⟩

end FinitelyGeneratedFields
end ProPGrothendieck

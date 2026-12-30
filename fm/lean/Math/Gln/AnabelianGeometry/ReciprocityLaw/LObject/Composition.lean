import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.GroupRing
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open NumberField Filter Matrix Polynomial CompletedGroupRing
open scoped PowerSeries Pointwise

namespace Join

section complexes
variable {A B ι : Type} [Ring A] [Ring B] [Fintype ι] {π : A →+* B} {x D : ι → A}

theorem nonempty_lift (h : IsExact π x D) (a : A) : Nonempty (Lift x D a) := by
  classical
  have hx (j) : π (x j) = 0 := (h.exact₀ _).2 ⟨Pi.single j 1, by simp⟩
  choose u hu using fun j => (h.exact₀ (a * x j)).1 (by simp [hx])
  have h₁ : x ᵥ* (Matrix.of u)ᵀ = a • x := funext hu
  obtain ⟨t, ht⟩ := (h.exact₁ ((Matrix.of u)ᵀ *ᵥ D)).1 (by
    rw [dotProduct_mulVec, h₁, smul_dotProduct, (h.exact₁ D).2 ⟨1, by simp⟩, smul_zero])
  exact ⟨_, t, h₁, (funext ht).symm⟩

theorem constantCoeff_charpolyRev {S k : Type} [Fintype S] [DecidableEq S] [Field k]
    (M : Matrix S S k) : (M.charpolyRev : k⟦X⟧).constantCoeff = 1 := by
  rw [constantCoeff_coe, coeff_zero_eq_eval_zero, eval_charpolyRev]

theorem constantCoeff_value {a : A} (F : Lift x D a) {S k : Type} [Finite S] [Field k]
    (r : A → Matrix S S k) : (F.value r).constantCoeff = 1 := by
  simp only [Lift.value, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_charpolyRev, mul_one,
    inv_one]

end complexes

theorem coe_eq_aeval {k : Type} [Field k] (Q : k[X]) :
    (Q : k⟦X⟧) = aeval (PowerSeries.X : k⟦X⟧) Q :=
  Polynomial.eval₂_C_X_eq_coe.symm

theorem eq_prod_of_identities {k ι : Type} [Field k] [Fintype ι] {f : ι → ℕ} (hf : ∀ i, f i ≠ 0)
    {Z M : k[X]} {Q : ι → k[X]} {v : k⟦X⟧} {z : ι → k⟦X⟧} {q : k} {n : ℕ}
    (hM : (M : k⟦X⟧).constantCoeff = 1)
    (h : Z * ∏ i, (1 - .X ^ f i) = M * ∏ i, (Q i).comp (.X ^ f i))
    (hv : v * (M : k⟦X⟧) * (if n = 0 then
      aeval (q • (PowerSeries.X : k⟦X⟧)) (∏ i, (1 - .X ^ f i) : k[X]) else 1) = (Z : k⟦X⟧))
    (hz : ∀ i, z i * (1 - PowerSeries.X ^ f i) *
      (if n = 0 then 1 - q ^ f i • PowerSeries.X ^ f i else 1) =
        aeval (PowerSeries.X ^ f i : k⟦X⟧) (Q i)) : v = ∏ i, z i := by
  replace hz := Fintype.prod_congr _ _ hz
  replace h := congrArg (aeval (PowerSeries.X : k⟦X⟧)) h
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, aeval_comp, aeval_X,
    _root_.smul_pow] at h hv
  rw [← coe_eq_aeval, ← coe_eq_aeval] at h
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_irrel, Finset.prod_const_one] at hz
  refine mul_right_cancel₀ (b := (M : k⟦X⟧) * (∏ i, (1 - PowerSeries.X ^ f i)) *
    if n = 0 then ∏ i, (1 - q ^ f i • PowerSeries.X ^ f i) else 1)
    (ne_zero_of_map (f := PowerSeries.constantCoeff) ?_) ?_
  · rw [map_mul, map_mul, hM]
    split_ifs <;> simp [hf]
  · linear_combination (∏ i, (1 - PowerSeries.X ^ f i : k⟦X⟧)) * hv + h - (M : k⟦X⟧) * hz

variable {K : Type} [Field K] [NumberField K] {X : Extension K} (p : Presentation X) {ℓ : ℕ}
  [Fact ℓ.Prime] (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ) {Y : X.Level} (V : Y.Layer ℓ)

omit [NumberField K] in
theorem onCohomology_layer (h : X.cuspGroups = ∅) (r : Y.R) :
    OnCohomology ℓ Y r (V.ρ (Y.proj r)).val.charpolyRev := by
  refine ⟨V.N, (Y.H1 ℓ).subtype ∘ V.basis, (V.ρ (Y.proj r)).valᵀ,
    V.basis.linearIndependent.map' _ (Submodule.ker_subtype _), ?_, fun j => ?_, ?_⟩
  · rw [Set.range_comp, ← Submodule.map_span, V.basis.span_eq, Submodule.map_subtype_top]
    ext f
    simp [Extension.Level.H1, Extension.cuspidal, h]
  · ext x
    simpa [mulVec, dotProduct] using congrFun (V.conj r x) j
  · rw [← reverse_charpoly, charpoly_transpose, reverse_charpoly]

theorem zetaFactor_mul (cusps : CuspSequence) (hX : X.IsHyperbolic)
    (hε : p.n ≠ 0 → p.ActsOnCusps ℓ ε) (r : Y.R) :
    ∃ Q, OnCohomology ℓ Y r Q ∧ ∀ T : ℚ_[ℓ]⟦X⟧, T.constantCoeff = 0 →
      V.zetaFactor ε r T * (1 - T) *
        (if p.n = 0 then 1 - ((ε (X.proj r)).val : ℚ_[ℓ]) • T else 1) = aeval T Q := by
  have inv (q : ℚ_[ℓ]) (T : ℚ_[ℓ]⟦X⟧) (hT : T.constantCoeff = 0) :
      ((1 - T) * (1 - q • T))⁻¹ * ((1 - T) * (1 - q • T)) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [hT])
  by_cases hn : p.n = 0
  · have : IsEmpty (Fin p.n) := hn ▸ inferInstance
    have h : X.cuspGroups = ∅ := by simp [p.cuspGroups]
    refine ⟨_, onCohomology_layer V h r, fun T hT => ?_⟩
    simp only [Extension.Level.Layer.zetaFactor, Extension.Level.cuspFactor, Extension.Level.cusps,
      h, Set.image_empty, finprod_mem_empty, hn, ↓reduceIte, mul_assoc, inv _ T hT, mul_one]
  · obtain ⟨fin, Q, hQ, h⟩ := cusps K X hX p ℓ ε hn (hε hn) Y V r
    refine ⟨Q, hQ, fun T hT => ?_⟩
    have hc (U : ℚ_[ℓ][X]) : aeval T (Y.cuspFactor r U) = Y.cuspFactor r (aeval T U) := by
      simp only [Extension.Level.cuspFactor, finprod_mem_eq_finite_toFinset_prod _ (fin.image _),
        map_prod, map_sub, map_one, map_pow]
    have h := congrArg (aeval T) h
    simp only [map_mul, hc, map_sub, map_one, map_smul, aeval_X] at h
    simp only [Extension.Level.Layer.zetaFactor, hn, ↓reduceIte, ← h]
    linear_combination aeval T Q * inv (ε (X.proj r)).val T hT

theorem value_eq_prod (values : ValueOnCocycles) (shapiro : Shapiro) (cusps : CuspSequence)
    (hX : X.IsHyperbolic) (h₀ : p.n = 0 → p.ActsOnTop ℓ ε) (h₁ : p.n ≠ 0 → p.ActsOnCusps ℓ ε)
    {e : X.E} (F : p.Lift ℓ e) {ι : Type} [Fintype ι] {f : ι → ℕ} {r : ι → Y.R}
    (hc : AreCycles Y (X.proj e) f r) :
    F.value (permutation ℓ Y.R) = ∏ i, V.zetaFactor ε (r i) (.X ^ f i) := by
  choose Q hQ hz using fun i => zetaFactor_mul p ε V cusps hX h₁ (r i)
  obtain ⟨Z, M, hZ, hM, hI, h⟩ := shapiro K X hX ℓ Y e ι f r Q hc hQ
  have hv := values K X p ℓ ε h₀ Y e F Z M _ hZ hM hI
  obtain ⟨t, ht, -⟩ := hc
  have hf (i) : f i ≠ 0 := (ht i).1.ne'
  have hε (i) : ((ε (X.proj (r i))).val : ℚ_[ℓ]) = ((ε (X.proj e)).val : ℚ_[ℓ]) ^ f i := by
    rw [(ht i).2, map_mul, map_mul, map_inv, inv_mul_cancel_comm, map_pow,
      Units.val_pow_eq_pow_val, PadicInt.coe_pow]
  have hM : (M : ℚ_[ℓ]⟦X⟧).constantCoeff = 1 := by
    obtain ⟨_, _, _, -, -, -, rfl⟩ := hM
    exact constantCoeff_charpolyRev _
  refine eq_prod_of_identities hf hM h hv fun i => ?_
  rw [← hε]
  exact hz i _ (by simp [hf])

end Join

theorem lObjectTheorem_of (unique : TransferUnique) (product : TransferOfProduct)
    (resolution : FoxResolution) (values : ValueOnCocycles) (shapiro : Shapiro)
    (cusps : CuspSequence) (cycles : FrobeniusCycles) (top : TopCharacter) (loops : CuspCharacter)
    (model : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsCurve →
      Nonempty (X.Model K))
    (topCyclotomic : TopCyclotomic) (cuspCyclotomic : CuspCyclotomic) : LObjectTheorem := by
  intro K _ _ X hX ℓ _
  obtain ⟨p⟩ : Nonempty (Presentation X) :=
    have ⟨g, n, h, a, b, c, hp, hc⟩ := hX.type
    ⟨g, n, a, b, c, h, hp, hc⟩
  obtain ⟨ε, h₀, h₁⟩ : ∃ ε, (p.n = 0 → p.ActsOnTop ℓ ε) ∧ (p.n ≠ 0 → p.ActsOnCusps ℓ ε) := by
    by_cases hn : p.n = 0
    · simpa [hn] using top K X p ℓ hn
    · simpa [hn] using loops K X hX p ℓ hn
  choose e he using X.surjective
  have F (σ) : p.Lift ℓ (e σ) := (Join.nonempty_lift (resolution K X p ℓ) _).some
  have object [LinearOrder (Place K)] (φ : Place K → GaloisGroup K) : ∃ x, X.IsLObject φ x ∧
      ∀ R : OpenSubgroup X.E, HasValue x (permutation ℓ R)
        (eulerProduct fun v => (F (φ v)).value (permutation ℓ R)) := by
    classical
    obtain ⟨x, hx, h⟩ := product _ _ _ (Place K) _ _ _ (resolution K X p ℓ) _ fun v => F (φ v)
    simp only [CompletedGroupRing.map_of, he] at hx
    refine ⟨x, hx, fun R => ?_⟩
    let _ := Fintype.ofFinite (X.E ⧸ R.toSubgroup)
    rw [← coe_permutationHom]
    exact h _ _ (permutationHom ℓ R).toRingHom
  refine ⟨ε, Galois.exists_isFrobenius, fun φ => ?_, fun φ hφ x hx Y V => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, -⟩ := object φ
    exact ⟨x, hx, fun y hy => unique _ _ _ _ _ _ hy hx⟩
  · obtain ⟨y, hy, h⟩ := object φ
    obtain rfl := unique _ _ _ _ _ _ hy hx
    refine ⟨_, h Y.R, _, rfl, fun v => Join.constantCoeff_value _ _, ?_⟩
    filter_upwards [cycles K X Y] with v ⟨fin, hv⟩
    obtain ⟨r, hr, hc⟩ := hv _ (hφ v)
    let _ := @Fintype.ofFinite _ fin
    refine ⟨r, hr, ?_⟩
    rw [finprod_eq_prod_of_fintype]
    exact Join.value_eq_prod p ε V values shapiro cusps hX h₀ h₁ _ (by rwa [he])
  · obtain ⟨M⟩ := model K X h
    by_cases hn : p.n = 0
    · exact topCyclotomic K X hX M p ℓ ε hn (h₀ hn)
    · exact cuspCyclotomic K X hX M p ℓ ε hn (h₁ hn)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise nonZeroDivisors

private theorem exists_factor_through_padicInt_pi_injective {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (ψ : G →* Multiplicative ℂ_[p])
    (h : IsFiniteRankAdditiveMap ⊤ (fun g => (ψ g).toAdd)) : ∃ (n : ℕ) (Φ : G →* Multiplicative (Fin n → ℤ_[p])) (Λ : (Fin n → ℤ_[p]) →+ ℂ_[p]),
      Continuous (fun g => (Φ g).toAdd) ∧ Continuous Λ ∧ Function.Injective Λ ∧ ∀ g, Λ (Φ g).toAdd = (ψ g).toAdd := by
  obtain ⟨-, h2, -, S, h4, h5⟩ := h
  let e := (Module.finBasis ℚ_[p] S).equivFun
  let s : G → S := fun g => ⟨(ψ g).toAdd, h5 g trivial⟩
  have hs : Continuous s := (continuousOn_univ.1 h2).subtype_mk _
  have hm : ∀ g k, s (g * k) = s g + s k := fun g k => Subtype.ext (by simp [s])
  have hF : Continuous fun g => e (s g) := e.toLinearMap.continuous_of_finiteDimensional.comp hs
  obtain ⟨C, hC0, hC⟩ := (isCompact_range hF).isBounded.exists_pos_norm_le
  obtain ⟨t, t1, t2⟩ := NormedField.exists_norm_lt ℚ_[p] (inv_pos.2 hC0)
  have t0 : t ≠ 0 := norm_pos_iff.1 t1
  have hb : ∀ g i, ‖t * e (s g) i‖ ≤ 1 := fun g i => by
    rw [norm_mul, ← inv_mul_cancel₀ hC0.ne']
    exact mul_le_mul t2.le ((norm_le_pi_norm _ i).trans (hC _ ⟨g, rfl⟩)) (norm_nonneg _) (inv_pos.2 hC0).le
  refine ⟨_, MonoidHom.mk' (fun g => ofAdd fun i => (⟨t * e (s g) i, hb g i⟩ : ℤ_[p])) fun g k => ?_,
    AddMonoidHom.mk' (fun v => (e.symm (fun i => t⁻¹ * (v i : ℚ_[p])) : S)) fun v w => ?_, ?_, ?_, fun v w hv => ?_, fun g => ?_⟩
  · refine toAdd.injective (funext fun i => Subtype.ext ?_)
    change t * e (s (g * k)) i = t * e (s g) i + t * e (s k) i
    rw [hm, map_add, Pi.add_apply, mul_add]
  · rw [← Submodule.coe_add, ← map_add]
    congr 2
    funext i
    simp [mul_add]
  · exact continuous_pi fun i => (continuous_const.mul ((continuous_apply i).comp hF)).subtype_mk _
  · exact continuous_subtype_val.comp (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_pi fun i => continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))))
  · have := e.symm.injective (Subtype.ext hv)
    funext i
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero t0) (congrFun this i))
  · change (e.symm (fun i => t⁻¹ * (t * e (s g) i)) : ℂ_[p]) = _
    simp only [inv_mul_cancel_left₀ t0]
    exact congrArg Subtype.val (e.symm_apply_apply (s g))

private theorem agreesOnFrobenius_comp {K Ω A B : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [CommGroup A] [CommGroup B] {m : ℕ}
    {ψ : (Ω ≃ₐ[K] Ω) →* A} {d : Ideal (𝓞 K) → A} (f : A →* B) (h : Fd m ψ d) : Fd m (f.comp ψ) (fun q => f (d q)) :=
  fun g q h1 h2 h3 => congrArg f (h g q h1 h2 h3)

private theorem eq_one_of_om_span_eq_one {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (d : Ideal (𝓞 K) → Multiplicative ℂ_[p])
    (h : ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → om d (Ideal.span {x}) = 1) {v : Ideal (𝓞 K)} (hv : v.IsMaximal) (hp : (p : 𝓞 K) ∉ v) : d v = 1 := by
  have hc : IsNonzeroCoprimeIdeal p v := (idealCoprime_iff_notMem_of_isMaximal hv).2 hp
  have v0 : v ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hc.1
  obtain ⟨N, hN, h1⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨v, v0⟩)).exists_pow_eq_one
  rw [← map_pow] at h1
  obtain ⟨x, hx⟩ : (v ^ N).IsPrincipal := (ClassGroup.mk0_eq_one_iff (pow_mem v0 N)).1 h1
  have hx' : v ^ N = Ideal.span {x} := hx
  have h3 := h x (by rw [← hx']; exact idealCoprime_pow hc N)
  rw [← hx', idealExtension_pow, om_of_isMaximal _ hv] at h3
  have h5 := congrArg toAdd h3
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h5
  exact toAdd.injective ((mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hN.ne'))

theorem reciprocity_lemma_two_of_lemmas : ReciprocityWithLocalComponents → FrobeniusElementProperties → FrobeniusGeneration → TotallyComplexFieldPadicLemma := by
  intro hRC hFE hON p _ K Ω _ _ _ _ _ _ ψ hψ
  obtain ⟨n, Φ, Λ, c1, c2, hi, he⟩ := exists_factor_through_padicInt_pi_injective ψ hψ
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have e : (AddMonoidHom.toMultiplicative Λ).comp Φ = ψ := MonoidHom.ext fun g => toAdd.injective (he g)
  have hk : ∀ g, ψ g = 1 → Φ g = 1 := fun g h => toAdd.injective (hi (by rw [he, h]; simp))
  let π : ∀ (r : ℕ) (_ : Fin n), Multiplicative (Fin n → ℤ_[p]) →* Multiplicative (ZMod (p ^ r)) := fun r i =>
    AddMonoidHom.toMultiplicative ((PadicInt.toZModPow (p := p) r).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i))
  have ho : ∀ r i, IsOpen (((π r i).comp Φ).ker : Set (Ω ≃ₐ[K] Ω)) := fun r i =>
    ((isLocallyConstant_toZModPow₉ (p := p) r).comp_continuous ((continuous_apply i).comp c1)) {0}
  obtain ⟨D, hD⟩ := ((hFE K Ω).2 _ p Φ).2 fun q h1 h2 g hg => by
    refine toAdd.injective (funext fun i => ?_)
    exact congrArg toAdd (places_lemma_seven_holds p K Ω ⊤ (((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i)).comp Φ).comp (Subgroup.subtype _)) q
      (continuous_ofAdd.comp (((continuous_apply i).comp c1).comp continuous_subtype_val)) h1 h2 ⟨g, trivial⟩ hg)
  have hd := agreesOnFrobenius_comp (AddMonoidHom.toMultiplicative Λ) hD
  rw [e] at hd
  refine ⟨_, hd, fun h => ?_, fun ε hε => ?_⟩
  · have h1 : ∀ r i, ((π r i).comp Φ).ker = ⊤ := fun r i => hON K Ω _ p hp (ho r i) fun g q q1 q2 q3 => by
      have hv : (q.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
      have h4 : ψ g = 1 := (hd g q q1 q2 q3).symm.trans (eq_one_of_om_span_eq_one _ h hv (by rw [Ideal.mem_comap, map_natCast]; exact q2))
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hk g h4, map_one]
    ext g
    have h2 : (Φ g).toAdd = 0 := funext fun i => PadicInt.ext_of_toZModPow.1 fun r => by
      have : g ∈ ((π r i).comp Φ).ker := (h1 r i).symm ▸ Subgroup.mem_top g
      exact (congrArg toAdd this).trans (map_zero _).symm
    rw [← he, h2]; simp
  · obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 (c2.continuousAt (x := 0)) ε hε
    obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hδ
    choose M hM using fun i => hRC p K Ω r _ _ (ho r i) (agreesOnFrobenius_comp (π r i) hD)
    refine ⟨Finset.univ.sup M, fun x hx h => ?_⟩
    rw [idealExtension_map]
    have := @H (om D (Ideal.span {x})).toAdd (by
      rw [dist_zero_right, pi_norm_lt_iff hδ]
      intro i
      have h1 := hM i x hx fun w w1 w2 => (h w w1 w2).imp (fun a g hg => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hk g (a hg), map_one])
        fun a => Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)) a
      rw [idealExtension_map] at h1
      have h2 := (toZModPow_eq_iff_norm_sub_le₃ r ((om D (Ideal.span {x})).toAdd i) 0).1 ((congrArg toAdd h1).trans (map_zero _).symm)
      rw [sub_zero] at h2
      exact h2.trans_lt hr)
    rwa [map_zero, dist_zero_right] at this
end ProPGrothendieck.MeasureValuedCocycles

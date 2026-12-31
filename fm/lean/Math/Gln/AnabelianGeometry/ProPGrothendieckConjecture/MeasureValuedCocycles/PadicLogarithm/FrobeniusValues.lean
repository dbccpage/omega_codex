import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.FrobeniusValuesUniqueness
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
  {lg : ℂ_[p] → ℂ_[p]} {f : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]} {U : Subgroup (Ω ≃ₐ[ℚ] Ω)}

private theorem ap_ex (hRV : TotallyComplexFieldPadicLemma) (hLA : LA) (hlg : IsPadicLogOnNormOne lg) [IsTotallyComplex K]
    (hU : ∀ g : Ω ≃ₐ[ℚ] Ω, (∀ x, g (algebraMap K Ω x) = algebraMap K Ω x) → g ∈ U)
    (hc : Continuous fun g : Ω ≃ₐ[K] Ω => g.restrictScalars ℚ) (hf : IsFiniteRankAdditiveMap U f) :
    ∃ (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℂ_[p]) (b : (K →+* ℂ_[p]) → ℂ_[p]), (∀ g, (ψ g).toAdd = f (g.restrictScalars ℚ)) ∧
      ap_R lg (algebraMap K Ω) f (fun τ => b (τ.comp (algebraMap K Ω))) ∧ (b = 0 → ψ = 1) ∧
      (∀ e : (𝓞 K)ˣ, ∑ σ, b σ * lg (σ ((e : 𝓞 K) : K)) = 0) ∧ ∀ ε > 0, ∃ M : ℕ, ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) →
        (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker ∨
          x - 1 ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M) → ‖∑ σ, b σ * lg (σ x)‖ < ε := by
  have := ap_cl Ω K
  obtain ⟨-, f2, f3, S, f4, f5⟩ := hf
  have h1 := fun g h hg hh => f3 g (hU g hg) h (hU h hh)
  obtain ⟨ψ, hψ⟩ := ap_psi h1
  obtain ⟨d, r1, r2, r3⟩ := hRV p K Ω ψ ⟨isOpen_univ, by
    simp only [hψ]
    exact (f2.comp_continuous hc fun g => hU _ g.commutes).continuousOn, fun g _ h _ => by simp, S, f4,
    fun g _ => by simp only [hψ]; exact f5 _ (hU _ g.commutes)⟩
  obtain ⟨b, hb, -⟩ := hLA p K lg (fun x => (om d (Ideal.span {x})).toAdd) hlg (fun x y hx hy => by
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [idealExtension_mul _ _ _ hx.1 hy.1, toAdd_mul]) (fun ε hε => by
      obtain ⟨M, hM⟩ := r3 ε hε
      refine ⟨M + 1, fun x ⟨y, hy⟩ => hM x ((coprime_span_singleton_iff_norm_embedding_eq_one x).2 fun σ => ap_one σ x (-((p : 𝓞 K) ^ M * y)) (by linear_combination hy))
        fun w _ hw => Or.inr ?_⟩
      rw [hy, pow_succ, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by simpa using hw) M))
  refine ⟨ψ, b, hψ, ⟨h1, d, b, (ap_fd ψ hψ d).1 r1, hb, fun _ => rfl⟩, fun h0 => r2 fun x hx => toAdd.injective ?_, fun e => ?_,
    fun ε hε => ?_⟩
  · rw [hb x hx, h0]; simp
  · have he : Ideal.span {(e : 𝓞 K)} = ⊤ := Ideal.span_singleton_eq_top.2 e.isUnit
    rw [← hb e (by rw [he]; exact ⟨top_ne_bot, top_sup_eq _⟩), he, idealExtension_top, toAdd_one]
  · obtain ⟨M, hM⟩ := r3 ε hε
    exact ⟨M, fun x hx h => by rw [← hb x hx]; exact hM x hx h⟩

omit [IsAlgClosure ℚ Ω] in
private theorem eq_zero_of_map_pow_eq_zero_of_isFiniteRankAdditiveMap (hf : IsFiniteRankAdditiveMap U f) (g : Ω ≃ₐ[ℚ] Ω) (hg : g ∈ U) (n : ℕ) (hn : 0 < n) (h : f (g ^ n) = 0) : f g = 0 := by
  have key : ∀ m : ℕ, f (g ^ m) = m * f g := fun m => by
    induction m with
    | zero =>
      have := hf.2.2.1 1 U.one_mem 1 U.one_mem
      simpa using this
    | succ m ih => rw [pow_succ, hf.2.2.1 _ (U.pow_mem hg m) g hg, ih]; push_cast; ring
  rw [key] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn.ne')

variable (Ω) in
private theorem ap_ext (σ : K →+* ℂ_[p]) : ∃ τ : Ω →+* ℂ_[p], τ.comp (algebraMap K Ω) = σ := by
  have := ap_cl Ω K
  let := σ.toAlgebra
  let τ : Ω →ₐ[K] ℂ_[p] := IsAlgClosed.lift
  exact ⟨τ.toRingHom, RingHom.ext τ.commutes⟩
end

private theorem ap_main (hRV : TotallyComplexFieldPadicLemma) (hLA : LA) (hLL : LL) (hPU : UnitTypePurity) (hNF : NormFrobeniusCompatibility) (hLG : PadicLogExistenceAndContinuity) (hPL : PlacesOfPadicEmbeddings) (hFE : FrobeniusElementProperties) (p : ℕ) [Fact p.Prime]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] : ∃ a : ((Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) → (Ω →+* ℂ_[p]) → ℂ_[p], IsAdditiveCharacterType a := by
  classical
  obtain ⟨⟨lg, hlg⟩, hL⟩ := hLG p
  have ha : ∀ f : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p], ∃ β, ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* Ω) α, ap_R lg ι f α → β = α := fun f => by
    by_cases h : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* Ω) (α : (Ω →+* ℂ_[p]) → ℂ_[p]), ap_R lg ι f α
    · obtain ⟨K, _, _, ι, α, h⟩ := h
      exact ⟨α, fun K' _ _ ι' α' h' => ap_uniq hLA hFE hNF hlg ι ι' h h'⟩
    · exact ⟨0, fun K _ _ ι α h' => (h ⟨K, _, _, ι, α, h'⟩).elim⟩
  choose a ha using ha
  refine ⟨a, fun U f hf => ?_⟩
  obtain ⟨K, _, _, _, hG, hC, hU, hc⟩ := ap_fld Ω U hf.1
  have := ap_cl Ω K
  obtain ⟨ψ, b, hψ, hR, h0, h1, h2⟩ := ap_ex hRV hLA hlg hU hc hf
  have e := ha f K _ _ hR
  refine ⟨fun c f' hf' => ?_, fun hz g hg => ?_, fun g τ => ?_, fun τ w J hw hJ hJ0 => ?_, fun n hn => ?_⟩
  · obtain ⟨-, b', -, hR', -⟩ := ap_ex hRV hLA hlg hU hc hf'
    rw [ha _ K _ _ (ap_lin _ c hR hR'), e, ha f' K _ _ hR']
  · have hb : b = 0 := funext fun σ => by
      obtain ⟨τ, rfl⟩ := ap_ext Ω σ
      exact congrFun (e.symm.trans hz) τ
    let m := orderOf (AlgEquiv.restrictNormalHom K g)
    have hm : ∀ x, (g ^ m) (algebraMap K Ω x) = algebraMap K Ω x := fun x => by
      have h3 : (g ^ m).restrictNormal K = 1 := (map_pow (AlgEquiv.restrictNormalHom K) g m).trans (pow_orderOf_eq_one _)
      rw [← AlgEquiv.restrictNormal_commutes, h3]; rfl
    let g' : Ω ≃ₐ[K] Ω := { (g ^ m).toRingEquiv with commutes' := hm }
    refine eq_zero_of_map_pow_eq_zero_of_isFiniteRankAdditiveMap hf g hg m (orderOf_pos _) ((hψ g').symm.trans ?_)
    rw [h0 hb]; rfl
  · rw [ha _ K _ _ (ap_conj _ g hR), e]
  · obtain ⟨w0, w1, w2, w3⟩ := (hPL p Ω).1 τ
    obtain rfl : w0 = w := Ideal.ext fun z => (w3 z).trans (hw z).symm
    have hs : MulAction.stabilizer (Ω ≃ₐ[K] Ω) w0 ≤ ψ.ker := fun g hg => by
      have hg' : g.restrictScalars ℚ ∈ MulAction.stabilizer (Ω ≃ₐ[ℚ] Ω) w0 := hg
      obtain ⟨m, m1, -, m2⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hJ hg'
      have hu := hU (g.restrictScalars ℚ) g.commutes
      exact toAdd.injective ((hψ g).trans (eq_zero_of_map_pow_eq_zero_of_isFiniteRankAdditiveMap hf _ hu m m1 (hJ0 _ m2.1 (U.pow_mem hu m))))
    rw [e]
    refine hLL p K lg b _ (w0.comap (algebraMap (𝓞 K) (𝓞 Ω))) hlg (fun z => hw (algebraMap (𝓞 K) (𝓞 Ω) z)) fun ε hε => ?_
    obtain ⟨M, hM⟩ := h2 ε hε
    refine ⟨M, fun x hx hv => hM x hx fun w' v1 v2 => ?_⟩
    refine (hv _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w') (by simpa using v2)).imp (fun h => ?_) id
    obtain ⟨k, rfl⟩ := gal_trans K Ω w0 w' h.symm
    intro g hg
    have h3 : k⁻¹ * g * k ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) w0 := by
      rw [MulAction.mem_stabilizer_iff] at hg ⊢
      rw [mul_smul, mul_smul, hg, inv_smul_smul]
    have h4 := hs h3
    rw [MonoidHom.mem_ker] at h4 ⊢
    simpa using h4
  · choose t ht using fun σ : K →+* ℂ_[p] => ap_ext Ω σ
    have hb : ∀ σ, b σ = n (t σ) := fun σ => by rw [← hn, e]; simp only [ht]
    have hn' : ∀ τ, n τ = n (t (τ.comp (algebraMap K Ω))) := fun τ => by
      have := (hn τ).symm.trans ((congrFun e τ).trans (hb _))
      exact_mod_cast this
    obtain ⟨k, hk⟩ := hPU K ℂ_[p] (fun σ => n (t σ)) fun u => by
      have hu : ∀ σ : K →+* ℂ_[p], ‖σ ((u : 𝓞 K) : K)‖ = 1 := (coprime_span_singleton_iff_norm_embedding_eq_one _).1 (by
        rw [Ideal.span_singleton_eq_top.2 u.isUnit]; exact ⟨top_ne_bot, top_sup_eq _⟩)
      refine ((hL lg hlg).2.1 _ (by simp [norm_prod, norm_zpow, hu])).1 ?_
      rw [padicLog_prod hlg _ _ (fun σ => by simp [norm_zpow, hu]), ← h1 u]
      exact Finset.sum_congr rfl fun σ _ => by rw [padicLog_zpow hlg _ (hu σ), hb]
    refine ⟨k, fun τ c ⟨φ, hφ⟩ => ?_⟩
    rw [← hk (τ.comp (algebraMap K Ω)) (c.restrictNormal K) ⟨φ.comp (algebraMap K Ω), fun z => by
      simp only [RingHom.comp_apply, AlgEquiv.restrictNormal_commutes, hφ]⟩, hn' τ, hn' (τ.comp c)]
    congr 3
    ext z
    simp

theorem thAP : TotallyComplexFieldPadicLemma → LA → LL → UnitTypePurity → NormFrobeniusCompatibility → PadicLogExistenceAndContinuity → PlacesOfPadicEmbeddings → ExistsGaloisFunctionEmbeddingMap := by
  intro hRV hLA hLL hPU hNF hLG hPL p _ Ω _ inst hcl
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact ap_main hRV hLA hLL hPU hNF hLG hPL frobeniusExistence_holds p Ω
end ProPGrothendieck.MeasureValuedCocycles

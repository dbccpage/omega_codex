import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.LocalUnitLogarithm
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField PhiModuleTheory.PadicCompletionRank
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

def padicCharacterValue (z : Multiplicative ℤ_[p]) : ℚ_[p] := ((z.toAdd : ℤ_[p]) : ℚ_[p])

lemma vq_pow_eq_mul (z : Multiplicative ℤ_[p]) (n : ℕ) : padicCharacterValue (z ^ n) = n * padicCharacterValue z := by
  unfold padicCharacterValue
  rw [toAdd_pow, nsmul_eq_mul]
  push_cast
  rfl

lemma padicValue_mul (z z' : Multiplicative ℤ_[p]) : padicCharacterValue (z * z') = padicCharacterValue z + padicCharacterValue z' := by
  unfold padicCharacterValue
  rw [toAdd_mul]
  push_cast
  rfl

lemma continuous_padicValue : Continuous (padicCharacterValue (p := p)) :=
  continuous_subtype_val.comp continuous_toAdd

theorem exists_theta {σ τ : K ≃+* K} {c c' : G} (hc : Acts c σ) (hc' : Acts c' τ) (h4 : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ)
    (hU : ArtinGalois.AutomorphyLiftingGlobalData.LamUnit) :
    ∃ θ : Gal K →* Multiplicative ℤ_[p], Continuous θ ∧ ∃ (g : Gal K) (A : ℚ_[p]), A ≠ 0 ∧ padicCharacterValue (θ g) = A ∧
      (∀ g' : Gal K, g'.1 = c * g.1 * c⁻¹ → padicCharacterValue (θ g') = -A) ∧
      (∀ g' : Gal K, g'.1 = c' * g.1 * c'⁻¹ → padicCharacterValue (θ g') = A) ∧
      (∀ g' : Gal K, g'.1 = (c * c') * g.1 * (c * c')⁻¹ → padicCharacterValue (θ g') = -A) := by
  obtain ⟨m, u, hm, hu⟩ := hU K σ τ h4
  obtain ⟨M, M0, hM⟩ := exists_M (p := p) (K := K)
  obtain ⟨φ, h1, h2, h3, h0, hφ⟩ := exists_phi (p := p) hc hc' h4 hm (fun i => (LvU hM (u i)).toAdd)
  obtain ⟨w0, b0, hb0⟩ := find_b φ hφ M0 hM
  have : ∀ w : TT p K, CompactSpace (CompletionUnits w.1) := fun w => isCompact_iff_compactSpace.1 (isCompact_completionUnits w.1)
  let f : (∀ w : TT p K, CompletionUnits w.1) → ℚ_[p] := fun a => (padicCompletionEquiv p).symm (φ (fun w => lv hM w (a w)))
  have add_pow_frobenius : ∀ a b, f (a * b) = f a + f b := fun a b => by
    have e : (fun w => lv hM w ((a * b) w)) = (fun w => lv hM w (a w)) + (fun w => lv hM w (b w)) :=
      funext fun w => localUnitLog_mul hM w (a w) (b w)
    simp only [f]
    rw [e, map_add, map_add]
  have cq : Continuous (padicCompletionEquiv p).symm := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous
  have fc : Continuous f :=
    cq.comp ((cont_lin φ).comp (continuous_pi fun w => (continuous_localUnitLog hM w).comp (continuous_apply w)))
  obtain ⟨c0, gi, c00, gic, hgi⟩ := ArtinSoluble.CFT.exists_integral f fc add_pow_frobenius
  let l : ∀ w : TT p K, CompletionUnits w.1 →* Multiplicative ℤ_[p] :=
    fun w => gi.comp (MonoidHom.mulSingle (fun w : TT p K => CompletionUnits w.1) w)
  have hl : ∀ w, Continuous (l w) := fun w => by
    have h := gic.comp (continuous_mulSingle (A := fun w : TT p K => CompletionUnits w.1) w)
    exact h
  have lval : ∀ w b, padicCharacterValue (l w b) = (padicCompletionEquiv p).symm (φ (Pi.single w (lv hM w b))) / c0 := fun w b => by
    show ((gi (Pi.mulSingle w b)).toAdd : ℚ_[p]) = _
    rw [hgi]
    have e : (fun v => lv hM v ((Pi.mulSingle w b : ∀ w : TT p K, CompletionUnits w.1) v)) = (Pi.single w (lv hM w b) : CompletionsAboveP p K) := by
      funext v
      by_cases h : v = w
      · subst h; simp
      · rw [Pi.mulSingle_eq_of_ne h, Pi.single_eq_of_ne h, localUnitLog_one]
    simp only [f]
    rw [e]
  obtain ⟨θ, hθc, hθi, -⟩ := ArtinSoluble.CFT.exists_char (k := K) (Z := Multiplicative ℤ_[p]) (v := fun w : TT p K => w.1)
    Subtype.val_injective l hl (fun x a hx hx' ha => by
      have ep : ∏ i, l i (a i) = gi a := by
        simp only [l, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, ← map_prod, Finset.univ_prod_mulSingle]
      rw [ep]
      have hxx : (⟨x.1, hx⟩ : 𝓞 K) * ⟨x⁻¹.1, hx'⟩ = 1 := by
        apply RingOfIntegers.ext
        show x.1 * x⁻¹.1 = (1 : K)
        exact x.mul_inv
      let x' : (𝓞 K)ˣ := Units.mkOfMulEqOne _ _ hxx
      have ha' : (fun w => lv hM w (a w)) = (LvU hM x').toAdd := funext fun w => by
        have hu' : ((a w : (FinitePlaceCompletion w.1)ˣ)) = globalUnitToLocal w.1 x' := Units.ext ((ha w).trans (coe_uloc_eq_algebraMap w.1 x').symm)
        unfold lv
        rw [globalUnitLog_apply, hu']
      have hk := kill_units hc hc' h4 hM u hu φ h1 h2 h3 h0 x'
      apply Multiplicative.toAdd.injective
      rw [toAdd_one, ← PadicInt.coe_eq_zero, hgi]
      simp only [f]
      rw [ha', hk, map_zero, zero_div])
  obtain ⟨g, hg, hgb⟩ := ArtinSoluble.CFT.inertiaReciprocity_surjective w0.1 (ChosenPrimeOver w0.1) (isMaximal_Pv _) (under_Pv_eq_asIdeal _) b0
  have key : ∀ {a : G} {s : K ≃+* K} (ha : Acts a s) (g' : Gal K), g'.1 = a * g.1 * a⁻¹ →
      padicCharacterValue (θ g') = (ArtinSoluble.CFT.classNo K : ℚ_[p]) * ((padicCompletionEquiv p).symm (φ (CompletionsTransport ha (Pi.single w0 (lv hM w0 b0) : CompletionsAboveP p K))) / c0) := by
    intro a s ha g' e
    obtain ⟨g'', hg'', e1, e2⟩ := tr_rec ha w0.1 g hg
    obtain rfl : g' = g'' := Subtype.ext (e.trans e1.symm)
    rw [hθi (mvT ha w0) (a • ChosenPrimeOver w0.1) (max_smul (isMaximal_Pv _) a) (under_smul_chosenPrimeOver a w0.1) g' hg'', vq_pow_eq_mul, lval,
      l_eq hM ha w0 b0 _ (by rw [← hgb]; exact e2)]
  refine ⟨θ, hθc, g, (ArtinSoluble.CFT.classNo K : ℚ_[p]) * ((padicCompletionEquiv p).symm (φ (Pi.single w0 (lv hM w0 b0))) / c0), ?_, ?_,
    fun g' e => ?_, fun g' e => ?_, fun g' e => ?_⟩
  · refine mul_ne_zero (Nat.cast_ne_zero.2 ArtinSoluble.CFT.classNo_ne) (div_ne_zero ?_ c00)
    exact (map_ne_zero _).2 hb0
  · rw [hθi w0 (ChosenPrimeOver w0.1) (isMaximal_Pv _) (under_Pv_eq_asIdeal _) g hg, hgb, vq_pow_eq_mul, lval]
  · rw [key hc g' e, h1, map_neg, neg_div, mul_neg]
  · rw [key hc' g' e, h2]
  · rw [key (hc.mul hc') g' e, h3, map_neg, neg_div, mul_neg]

end ArtinGaloisProofs.PadicHomomorphismExistence

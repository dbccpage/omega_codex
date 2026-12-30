import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.Statements.AdmissibleFields.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.FiniteFieldGeneratorConjugates
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup
namespace AlmostAllUnramified
theorem nss {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {a : A} (h : ∀ k : ℕ, ‖a ^ k - 1‖ ≤ 1 / 2) : a = 1 := by
  have key : ∀ m k : ℕ, ‖a ^ k - 1‖ ≤ (2 / 3) ^ m := fun m => by
    induction m with
    | zero => exact fun k => (h k).trans (by norm_num)
    | succ m ih =>
      intro k
      have e : (2 : ℂ) • (a ^ k - 1) = (a ^ (k + k) - 1) - (a ^ k - 1) * (a ^ k - 1) := by
        rw [pow_add, two_smul]; noncomm_ring
      have h1 := norm_sub_le (a ^ (k + k) - 1) ((a ^ k - 1) * (a ^ k - 1))
      rw [← e, norm_smul] at h1
      have h2 := (norm_mul_le (a ^ k - 1) (a ^ k - 1)).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
      have := ih (k + k)
      simp only [Complex.norm_ofNat] at h1
      rw [pow_succ]; linarith
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num))
    fun m => key m 1
  rwa [pow_one, norm_le_zero_iff, sub_eq_zero] at this

variable {F : Type} [Field F] [NumberField F]

open scoped Matrix.Norms.Operator in
theorem ker_fix {N : ℕ} {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (h : Continuous r) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ ∀ s ∈ E.fixingSubgroup, r s = 1 := by
  have hc : Continuous fun g => ‖(r g).val - 1‖ := by
    have : Continuous fun g => (r g).val := Units.continuous_val.comp h
    fun_prop
  have o : IsOpen {g : Gal(AlgebraicClosure F/F) | ‖(r g).val - 1‖ < 1 / 2} := isOpen_lt hc continuous_const
  have m1 : (1 : Gal(AlgebraicClosure F/F)) ∈ {g : Gal(AlgebraicClosure F/F) | ‖(r g).val - 1‖ < 1 / 2} := by simp
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff F _ _).1 (o.mem_nhds m1)
  refine ⟨E, hE, fun s hs' => Units.ext (nss fun k => ?_)⟩
  have := hs (E.fixingSubgroup.pow_mem hs' k)
  simp only [Set.mem_ofPred_eq, map_pow, Units.val_pow_eq_pow_val] at this
  exact this.le

theorem fin_mem {e : 𝓞 (AlgebraicClosure F)} (he : e ≠ 0) :
    {v : RamanujanSelberg.Pl F | ∃ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧ e ∈ P}.Finite := by
  have hi : IsIntegral (𝓞 F) e := IsIntegral.tower_top (R := ℤ) (RingOfIntegers.isIntegral e)
  have hb := Ideal.comap_ne_bot_of_integral_mem (R := 𝓞 F) he (Ideal.mem_span_singleton_self e) hi
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have fin := Ideal.finite_factors (R := 𝓞 F) (I := Ideal.span {c}) (by simpa using c0)
  refine fin.subset ?_
  rintro v ⟨P, hP, hu, hm⟩
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton, ← hu]
  have : algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) c ∈ P := (Ideal.span_singleton_le_iff_mem _).2 hm hc
  exact this
end AlmostAllUnramified
open AlmostAllUnramified

theorem unr_ext {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)

theorem unr_gal {F : Type} [Field F] [NumberField F] {N : ℕ} {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ}
    (h : Continuous r) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
      P.under (𝓞 F) = v.asIdeal → ∀ s : Gal(AlgebraicClosure F/F), (∀ x, s • x - x ∈ P) → r s = 1 := by
  obtain ⟨E, hE, hk⟩ := ker_fix h
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hE' : E = IntermediateField.adjoin F {(α : AlgebraicClosure F)} := by
    have := congrArg (IntermediateField.map E.val) hα
    rw [IntermediateField.adjoin_map] at this
    have e : IntermediateField.map E.val ⊤ = E := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact y.2
      · intro h
        exact ⟨⟨x, h⟩, trivial, rfl⟩
    simpa [e] using this.symm
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  have alg : IsAlgebraic ℤ (α : AlgebraicClosure F) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨y, y0, hy⟩ := alg.exists_integral_multiple
  let β : 𝓞 (AlgebraicClosure F) := ⟨y • (α : AlgebraicClosure F), hy⟩
  have hβ : ∀ s : Gal(AlgebraicClosure F/F), s • β = β → r s = 1 := fun s hs => by
    have h1 : s (y • (α : AlgebraicClosure F)) = y • (α : AlgebraicClosure F) := congrArg Subtype.val hs
    rw [map_zsmul] at h1
    have h2 : s (α : AlgebraicClosure F) = α := smul_right_injective _ y0 h1
    have h3 : ((s : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp E.val) = E.val :=
      IntermediateField.algHom_ext_of_eq_adjoin _ hE' fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact h2
    refine hk s ((IntermediateField.mem_fixingSubgroup_iff E s).2 fun x hx => ?_)
    exact DFunLike.congr_fun h3 ⟨x, hx⟩
  have ft : (Set.range fun s : Gal(AlgebraicClosure F/F) => s • β).Finite := by
    have ib : IsIntegral F (β : AlgebraicClosure F) := (Algebra.IsIntegral.isIntegral _)
    refine Set.Finite.of_injOn (f := fun x : 𝓞 (AlgebraicClosure F) => (x : AlgebraicClosure F)) ?_
      (fun a _ b _ e => RingOfIntegers.ext e) (Polynomial.rootSet_finite (minpoly F (β : AlgebraicClosure F)) (AlgebraicClosure F))
    rintro _ ⟨s, rfl⟩
    refine Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero ib, ?_⟩
    have : ((s • β : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) =
      (s : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (β : AlgebraicClosure F) := rfl
    change Polynomial.aeval ((s • β : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) _ = 0
    rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have fin := ft.biUnion (t := fun t => if t = β then ∅ else
    {v : RamanujanSelberg.Pl F | ∃ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧ t - β ∈ P}) fun t _ => by
    split_ifs with e
    · exact Set.finite_empty
    · exact fin_mem (sub_ne_zero.2 e)
  filter_upwards [fin.compl_mem_cofinite] with v hv P hP hu s hs
  refine hβ s ?_
  by_contra hne
  refine hv (Set.mem_biUnion (Set.mem_range_self s) ?_)
  simp only [if_neg hne]
  exact ⟨P, hP, hu, hs β⟩
end ArchimedeanWeilGroup
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup
namespace ArtinTransferCorollaries
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem x2 (hx : ArchimedeanLanglandsParameter.Exact) (hw : ArchimedeanLanglandsParameter.WellDef) (h2 : RamanujanSelberg.C2 F) (h3 : RamanujanSelberg.TemperednessOfUnitarySupport F) : ArchimedeanLanglandsParameter.PairTransfersAtInfinity F := by
  intro f f' hu ht
  obtain ⟨S, -, hs, hc⟩ := h2 f f'
  obtain ⟨hU, -⟩ := hc (Or.inl ht)
  have hW : ArchimedeanLanglandsParameter.IsWeakTensorProduct f f' S := by
    filter_upwards [ht, hu] with v h1 h2
    obtain ⟨a, ha, -⟩ := h1
    obtain ⟨a', ha'⟩ := h2
    exact ⟨a, a', ha, ha', hs v a a' ha ha'⟩
  have hf : f.Tempered := by
    have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, a, ha, hn⟩ := ht.exists
    exact h3 f (Or.inl ⟨v, a, ha, hn⟩)
  have hua : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := ht.mono fun v h => h.imp fun a h => h.1
  exact ⟨S, hU, hW, fun τ => (hx F).1 f f' S τ hU hW (Or.inl (((hw F f τ).1 hua).2 hf))⟩

theorem x4 (hx : ArchimedeanLanglandsParameter.Exact) (hw : ArchimedeanLanglandsParameter.WellDef) (h4 : RamanujanSelberg.SymmetricPowerLifts F) (ht : ∀ f : RamanujanSelberg.Form F, f.n = 2 → f.Tempered) :
    ArchimedeanLanglandsParameter.SymPowerTransfersAtInfinity F := by
  intro f k hn hu
  obtain ⟨S, -, hU, hs, -⟩ := h4 f hn k
  have hW : ArchimedeanLanglandsParameter.IsWeakSymPowerOfForm k f S := by
    filter_upwards [hu] with v h
    obtain ⟨a, ha⟩ := h
    obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 (ha.1.trans hn)
    exact ⟨α, β, ha, hs v α β ha⟩
  exact ⟨S, hU, hW, (hx F).2.2.1 h4 k f S hn (fun τ => ((hw F f τ).1 hu).2 (ht f hn)) hU hW⟩

theorem x16 (hx : ArchimedeanLanglandsParameter.Exact) (h1 : RamanujanSelberg.C1 F K) (h6 : RamanujanSelberg.BaseChangeExists F K) : ArchimedeanLanglandsParameter.InductionBaseChangeTransfersAtInfinity F K := by
  refine ⟨fun f hu => ?_, fun f hu => ?_⟩
  · obtain ⟨S, -, hU, hs, -⟩ := h1 f
    let b : RamanujanSelberg.Pl K → Multiset ℂ := fun w => if h : ∃ a, RamanujanSelberg.Sat w f.φ a then h.choose else 0
    have hb : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w f.φ (b w) := hu.mono fun w h => by
      simp only [b, dif_pos h]
      exact h.choose_spec
    have hW : ArchimedeanLanglandsParameter.IsWeakInductionOfForm f S := by
      refine ⟨b, hb, ?_⟩
      filter_upwards [NonSolubleDescent.BaseChangeCharacterTensor.ev_over (hb.and (unr_ext (F := F)))] with v hv
      exact hs v b fun w hw => ⟨(hv w hw).2, (hv w hw).1⟩
    exact ⟨S, hU, hW, ((hx F).2.2.2 K).1 f S hU hW⟩
  · obtain ⟨S, -, hU, hs, -⟩ := h6 f
    have hW : ArchimedeanLanglandsParameter.IsWeakBaseChangeOfForm f S := by
      filter_upwards [NonSolubleDescent.BaseChangeCharacterTensor.ev_under hu] with w h
      obtain ⟨a, ha⟩ := h
      exact ⟨a, ha, hs w a ha⟩
    exact ⟨S, hU, hW, ((hx F).2.2.2 K).2 h1 f S hU hW⟩

theorem art (hx : ArchimedeanLanglandsParameter.Exact) {N : ℕ} {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (h : Continuous r) {f : RamanujanSelberg.Form F}
    (hs : ∀ (v : RamanujanSelberg.Pl F) (P : Ideal (𝓞 (AlgebraicClosure F))) σ, P.IsPrime → P.under (𝓞 F) = v.asIdeal →
      (∀ s, (∀ x, s • x - x ∈ P) → r s = 1) → (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) →
      RamanujanSelberg.Sat v f.φ (r σ).val.charpoly.roots) : ArchimedeanLanglandsParameter.IsWeakArtinLift r f ∧ ArchimedeanLanglandsParameter.ArtinMatchesAtInfinity r f := by
  have hW : ArchimedeanLanglandsParameter.IsWeakArtinLift r f := by
    filter_upwards [unr_gal h] with v hv P σ hP hu hf
    exact hs v P σ hP hu (hv P hP hu) hf
  exact ⟨hW, (hx F).2.1 N r f h hW⟩

theorem pos_irr {N : ℕ} {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (hI : (ArtinSatoTate.rep r).IsIrreducible) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · obtain ⟨a, b, hab⟩ := hI.toNontrivial
    exact (hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))).elim
  · exact h

theorem sub_irr {N : ℕ} {r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} (hI : (ArtinSatoTate.rep r).IsIrreducible)
    (W : Submodule ℂ (Fin N → ℂ)) (hW : ∀ σ, ∀ y ∈ W, (r σ).val *ᵥ y ∈ W) : W = ⊥ ∨ W = ⊤ := by
  rcases hI.eq_bot_or_eq_top ⟨W, fun g y hy => hW g y hy⟩ with e | e
  · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule e)

theorem ramanujan_tempered_of_rank_two (h3 : RamanujanSelberg.TemperednessRankLeFive F F) (f : RamanujanSelberg.Form F) (hn : f.n = 2) : f.Tempered := by
  have : Subsingleton (F ≃ₐ[F] F) := ⟨fun a b => AlgEquiv.ext fun x => (a.commutes x).trans (b.commutes x).symm⟩
  exact h3 F inferInstance f (by omega)
end ArtinTransferCorollaries
open ArtinTransferCorollaries

theorem theoremCInf (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (hx : ArchimedeanLanglandsParameter.Exact) (hw : ArchimedeanLanglandsParameter.WellDef) : ArchimedeanLanglandsParameter.TotallyRealTransfersAtInfinity := by
  intro F _ _ _
  obtain ⟨c2, c3, c4, c5, cK⟩ := hC F
  refine ⟨x2 hx hw c2 c3, x4 hx hw c4 (ramanujan_tempered_of_rank_two (cK F).1), fun N r h hI hc => ?_, fun K _ _ _ hK => ?_⟩
  · obtain ⟨f, fn, hs, -⟩ := c5 N r h (pos_irr hI) (sub_irr hI) hc
    exact ⟨f, fn, art hx h hs⟩
  · obtain ⟨h1, h6⟩ := (cK K).2 hK
    exact x16 hx h1 h6

theorem adm (hD : AdmissibleField.TransfersOverAdmissibleFields) (hx : ArchimedeanLanglandsParameter.Exact) (hw : ArchimedeanLanglandsParameter.WellDef) : ArchimedeanLanglandsParameter.Adm := by
  intro K _ _ hK
  obtain ⟨c2, tr, ram, c3, -, c4, ar⟩ := hD K hK
  refine ⟨x2 hx hw c2 c3, x4 hx hw c4 fun f hn => ram f (Or.inl (by omega)), fun N r h hI hk => ?_, fun K' _ _ _ hK' => ?_⟩
  · obtain ⟨f, fn, hs, -⟩ := (ar N r h hI hk).1
    exact ⟨f, fn, art hx h hs⟩
  · obtain ⟨h1, h6⟩ := tr K' hK'
    exact x16 hx h1 h6
end ArchimedeanWeilGroup
end
end

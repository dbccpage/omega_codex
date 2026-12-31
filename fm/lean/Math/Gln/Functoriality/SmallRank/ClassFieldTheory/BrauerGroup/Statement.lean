import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNorm
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
section
open scoped NumberField TensorProduct IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain
open AdelicSymplecticBasics (Fv)
namespace SimpleTraceFormula.Aux
def CyclotomicEmbedsDivisionAlgebra : Prop := ∀ (E L K D : Type) [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [CharZero E] [Field K]
  [Algebra E K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (n m : ℕ) (ζ : L) (z : D), 0 < m →
  Module.finrank E L = n → IsPrimitiveRoot ζ m → E⟮ζ⟯ = ⊤ → z ^ m = 1 → (∀ i : ℕ, z ^ i = 1 → m ∣ i) →
  (minpoly K z).natDegree = n → ∃ j : L →+* D, (∀ e, j (algebraMap E L e) = algebraMap K D (algebraMap E K e)) ∧
    (minpoly K (j ζ)).natDegree = n
def GaloisAlongInclusion : Prop := ∀ (E M : Fld) (h : GalOver E M), FiniteDimensional ℚ M →
  letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra; IsGalois E M
def LocalNormFromTensor : Prop := ∀ (E M : Fld) [NumberField E] (h : GalOver E M) (fd : FiniteDimensional ℚ M) (v : HeightOneSpectrum (𝓞 E)) (P : Ideal Zb)
  (hP : P.IsMaximal) (ho : P.under (𝓞 E) = v.asIdeal) (b : (ptP M fd P hP).K),
  letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
  ∃ t : Fv E v ⊗[E] M, Algebra.norm (Fv E v) t = Pt.nm ⟨E, inferInstance, v, P, hP, ho⟩ (ptP M fd P hP) b
def CompletionIsoOfDecompositionEq : Prop := ∀ x y : Pt, x.IsLocalExtension y → y.D = x.D → x.q = y.q ∧ ∃ e : x.K ≃+* y.K, (∀ a, ‖e a‖ = ‖a‖) ∧
  SymplecticTransfer.qv y.v = SymplecticTransfer.qv x.v ∧ x.IsExt y e
def CompletionIsPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ (x : Pt) (e : Fv F v ≃+* x.K),
  (∀ a, ‖e a‖ = ‖a‖) ∧ SymplecticTransfer.qv x.v = SymplecticTransfer.qv v
end SimpleTraceFormula.Aux
end
section
open Polynomial IntermediateField
namespace SimpleTraceFormula.Aux
namespace BrauerFieldCase

theorem exists_lift {E L S : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [Field S]
    [Algebra E S] (m : ℕ) (ζ : L) (θ : S) (hm : 0 < m) (hζ : ζ ^ m = 1) (htop : E⟮ζ⟯ = ⊤)
    (hθ : IsPrimitiveRoot θ m) : Nonempty (L →ₐ[E] S) := by
  have hint : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
  have hadj : Algebra.adjoin E {ζ} = ⊤ := by
    have h := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
    rw [← h, htop, IntermediateField.top_toSubalgebra]
  have hsp : (X ^ m - C (1 : S)).Splits := X_pow_sub_C_splits_of_isPrimitiveRoot hθ (one_pow m)
  have hdvd : minpoly E ζ ∣ X ^ m - 1 := minpoly.dvd _ _ (by simp [hζ])
  have hdvd' : (minpoly E ζ).map (algebraMap E S) ∣ X ^ m - C (1 : S) := by
    simpa using Polynomial.map_dvd (algebraMap E S) hdvd
  have hsp' := hsp.of_dvd (X_pow_sub_C_ne_zero hm 1) hdvd'
  have hdeg : ((minpoly E ζ).map (algebraMap E S)).degree ≠ 0 := by
    rw [degree_map]
    exact (minpoly.degree_pos hint).ne'
  obtain ⟨r, hr⟩ := hsp'.exists_eval_eq_zero hdeg
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hg : pb.gen = ζ := PowerBasis.ofAdjoinEqTop_gen hint hadj
  refine ⟨pb.lift r ?_⟩
  rw [hg, aeval_def, eval₂_eq_eval_map]
  exact hr

theorem field_case {K S : Type} [Field K] [Field S] [Algebra K S] [FiniteDimensional K S]
    (m : ℕ) (θ r : S) (htop : K⟮θ⟯ = ⊤) (hθ : IsPrimitiveRoot θ m) (hr : IsPrimitiveRoot r m) (hm : 0 < m) :
    (minpoly K r).natDegree = (minpoly K θ).natDegree := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨k, -, hk⟩ := hr.eq_pow_of_pow_eq_one hθ.pow_eq_one
  have htop' : K⟮r⟯ = ⊤ := by
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_simple_le_iff, ← hk]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self K r) k
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r),
    ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), htop, htop']

end BrauerFieldCase

theorem cyclotomicEmbedsDivisionAlgebra_holds : CyclotomicEmbedsDivisionAlgebra := by
  intro E L K D _ _ _ _ _ _ _ _ _ _ n m ζ z hm hn hζ htop hz hord hdeg
  have hzint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  set p := minpoly K z with hp
  have : Fact (Irreducible p) := ⟨minpoly.irreducible hzint⟩
  let φ : AdjoinRoot p →ₐ[K] D := Ideal.Quotient.liftₐ _ (aeval z) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hp, minpoly.aeval])
  have hφθ : φ (AdjoinRoot.root p) = z := by
    change aeval z X = z
    exact aeval_X z
  have hinj : Function.Injective φ := φ.toRingHom.injective
  set θ := AdjoinRoot.root p with hθdef
  have hθ : IsPrimitiveRoot θ m :=
    { pow_eq_one := hinj (by simp [hφθ, hz])
      dvd_of_pow_eq_one := fun l hl => hord l (by rw [← hφθ, ← map_pow, hl, map_one]) }
  let _ : Algebra E (AdjoinRoot p) := ((algebraMap K (AdjoinRoot p)).comp (algebraMap E K)).toAlgebra
  obtain ⟨f⟩ := BrauerFieldCase.exists_lift (E := E) m ζ θ hm hζ.pow_eq_one htop hθ
  have hr : IsPrimitiveRoot (f ζ) m := hζ.map_of_injective f.toRingHom.injective
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis (minpoly.ne_zero hzint)).finite
  refine ⟨φ.toRingHom.comp f.toRingHom, fun e => ?_, ?_⟩
  · have : f (algebraMap E L e) = algebraMap K (AdjoinRoot p) (algebraMap E K e) := f.commutes e
    change φ (f (algebraMap E L e)) = _
    rw [this]
    exact φ.commutes _
  · have h1 : (minpoly K θ).natDegree = n := by
      rw [hθdef, AdjoinRoot.minpoly_root (minpoly.ne_zero hzint), (minpoly.monic hzint).leadingCoeff]
      simpa using hdeg
    rw [← h1, ← BrauerFieldCase.field_case m θ (f ζ) (IntermediateField.adjoin_root_eq_top p) hθ hr hm,
      ← minpoly.algHom_eq φ hinj (f ζ)]
    rfl

end SimpleTraceFormula.Aux
end
section
open scoped NumberField TensorProduct IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain
open AdelicSymplecticBasics (Fv)
noncomputable section
namespace SimpleTraceFormula.Aux

theorem completionIsPoint_holds : CompletionIsPoint := by
  intro F _ _ v
  let φ : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let σ := AlgEquiv.ofInjectiveField φ
  let k : Fld := φ.fieldRange
  have : FiniteDimensional ℚ k := σ.toLinearEquiv.finiteDimensional
  have : NumberField k := { to_finiteDimensional := inferInstance }
  let s : k ≃+* F := σ.symm.toRingEquiv
  have h := (AutomorphicRepresentationsGL.over_placeTransport s v).symm
  obtain ⟨c, hc, -⟩ := h.equiv
  exact ⟨ptV k (AutomorphicRepresentationsGL.plE s v), c, fun a => hc.norm_map_of_map_zero (map_zero _) a, h.residue_card_eq_of_over⟩

theorem iso : CompletionIsoOfDecompositionEq := by
  intro x y h hD
  have := x.max
  obtain ⟨f, hf⟩ := (F.liesOver_inclusion_of_le h).ex
  have hx : x.IsExt y f := (F.isExt_iff h.1).2 hf
  have hdeg := locDeg h hx
  obtain ⟨q, q0, hq⟩ := exists_residueCard_eq_pow₃ h.1 x.P
  have hef := L.relIndex_eq_inertia_relIndex_mul h q0 hq
  rw [hD, Subgroup.relIndex_self] at hdeg hef
  have he1 : (LocalInertiaGroup y.k x.P).relIndex (LocalInertiaGroup x.k x.P) = 1 := Nat.eq_one_of_mul_eq_one_right hef.symm
  have hq1 : q = 1 := Nat.eq_one_of_mul_eq_one_left hef.symm
  subst hq1
  rw [pow_one] at hq
  have hqq : x.q = y.q := by
    change GaloisComparison.qq x.k x.P = GaloisComparison.qq y.k y.P
    rw [← h.2, hq]
  have hval : ∀ a, Valued.v (f a) = Valued.v a := fun a => by
    have := L.ex_val hf (e := 1) (fun a => by simpa [he1] using L.val_e h a) a
    simpa using this
  have hqv : SymplecticTransfer.qv y.v = SymplecticTransfer.qv x.v := by
    rw [SymplecticTransfer.residueCard_eq_card_quotient₂, SymplecticTransfer.residueCard_eq_card_quotient₂]
    have a1 : Nat.card (𝓞 x.k ⧸ x.v.asIdeal) = x.q := by
      change _ = Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)); rw [x.ov]
    have a2 : Nat.card (𝓞 y.k ⧸ y.v.asIdeal) = y.q := by
      change _ = Nat.card (𝓞 y.k ⧸ y.P.under (𝓞 y.k)); rw [y.ov]
    rw [a1, a2, hqq]
  have hsurj : Function.Surjective f := by
    let _ := f.toAlgebra
    have hb := Subalgebra.bot_eq_top_of_finrank_eq_one (F := x.K) (E := y.K) hdeg
    intro b
    have : b ∈ (⊥ : Subalgebra x.K y.K) := hb ▸ Algebra.mem_top
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
    exact ⟨a, ha⟩
  refine ⟨hqq, RingEquiv.ofBijective f ⟨f.injective, hsurj⟩, fun a => ?_, hqv, ?_⟩
  · change ‖f a‖ = ‖a‖
    by_cases z : a = 0
    · simp [z]
    have e1 : Valued.v a = WithZero.exp (WithZero.log (Valued.v a)) :=
      (WithZero.exp_log ((Valuation.ne_zero_iff _).2 z)).symm
    have e2 : Valued.v (f a) = WithZero.exp (WithZero.log (Valued.v a)) := (hval a).trans e1
    rw [SymplecticTransfer.norm_of_val _ e2, SymplecticTransfer.norm_of_val _ e1, hqv]
  · exact hx

end SimpleTraceFormula.Aux
end
end

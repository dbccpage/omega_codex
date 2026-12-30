import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Reduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Degree
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.OrdinaryPlaces
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.F

lemma sq_of_ker (W : WeierstrassCurve Qb) (hW : W.Δ ≠ 0) (C : Finset (Pt W)) (n : ℤ)
    (hC : ∀ P, P ∈ C ↔ n • P = 0) : IsSquare C.card := by
  by_cases hn : n = 0
  · exfalso
    subst hn
    obtain ⟨-, hf, hc⟩ := L.n1 Qb W (C.card + 1) hW (by omega)
    have hc' := hc (Nat.cast_ne_zero.2 (by omega))
    have hi : Function.Injective (fun x : {P : Pt W // (C.card + 1) • P = 0} =>
        (⟨x.1, (hC _).2 (by simp)⟩ : C)) := fun a b h => Subtype.ext (congrArg (fun z : C => z.1) h)
    have := Nat.card_le_card_of_injective _ hi
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    nlinarith
  · have hm : n.natAbs ≠ 0 := by simpa using hn
    have key : ∀ P : Pt W, n.natAbs • P = 0 ↔ P ∈ C := fun P => by
      rw [hC]
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
    obtain ⟨-, hf, hc⟩ := L.n1 Qb W n.natAbs hW hm
    have hc' := hc (Nat.cast_ne_zero.2 hm)
    refine ⟨n.natAbs, ?_⟩
    rw [← pow_two, ← hc', Nat.card_congr (Equiv.subtypeEquivRight key)]
    simp

theorem cmCriterionAlgClosureOfInputs_holds₂ : CMCriterionAlgClosureOfInputs := by
  intro hR hL hT k W hO hD
  obtain ⟨N, hodd, hsq, hr⟩ := hR k W hO hD
  obtain ⟨f, C, Q, κ, r, e, hc, hk, hx⟩ := hL W N hO.ne hodd hr
  refine ⟨f, hT Qb W f C Q κ r e two_ne_zero hk hx, fun n => ?_⟩
  by_contra! h
  exact hsq (hc ▸ sq_of_ker W hO.ne C n fun P => by rw [hk, h])

variable {K L : Type} [Field K] [Field L]

lemma pointMap_some (τ : K →+* L) (E : WeierstrassCurve K) (E' : WeierstrassCurve L) (hE : E' = E.map τ)
    (x y : K) (h : E.toAffine.Nonsingular x y) :
    ∃ h', pm E E' τ (.some x y h) = .some (τ x) (τ y) h' := by
  subst hE
  have h' : (E.map τ).toAffine.Nonsingular (τ x) (τ y) :=
    (Affine.map_nonsingular E.toAffine τ.injective x y).2 h
  exact ⟨h', by simp [pm, h']⟩

lemma exE (τ : K ≃+* L) (E : WeierstrassCurve K) : ∃ e : Pt E ≃+ Pt (E.map (τ : K →+* L)),
    ∀ x y h, ∃ h', e.symm (.some x y h) = .some (τ.symm x) (τ.symm y) h' := by
  have b1 : E.map (τ : K →+* L) = E.map (τ : K →+* L) := rfl
  have b2 : E = (E.map (τ : K →+* L)).map (τ.symm : L →+* K) := by
    rw [WeierstrassCurve.map_map]
    ext <;> simp
  have hb := (pointMap_additivity_holds K L E).1 (τ : K →+* L) _ b1
  let a := pm E (E.map (τ : K →+* L)) (τ : K →+* L)
  let b := pm (E.map (τ : K →+* L)) E (τ.symm : L →+* K)
  have l : ∀ P, b (a P) = P := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e1⟩ := pointMap_some (τ : K →+* L) E _ b1 x y h
      obtain ⟨h'', e2⟩ := pointMap_some (τ.symm : L →+* K) _ E b2 _ _ h'
      simp only [a, b, e1, e2]
      simp
  have r : ∀ P, a (b P) = P := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e1⟩ := pointMap_some (τ.symm : L →+* K) _ E b2 x y h
      obtain ⟨h'', e2⟩ := pointMap_some (τ : K →+* L) E _ b1 _ _ h'
      simp only [a, b, e1, e2]
      simp
  refine ⟨{ toFun := a, invFun := b, left_inv := l, right_inv := r, map_add' := hb.2.1 }, fun x y h => ?_⟩
  obtain ⟨h', e1⟩ := pointMap_some (τ.symm : L →+* K) _ E b2 x y h
  exact ⟨h', e1⟩

lemma transport (τ : K ≃+* L) (E : WeierstrassCurve K) (E' : WeierstrassCurve L)
    (hE : E' = E.map (τ : K →+* L)) (f : Pt E' →+ Pt E') (hr : IsRational E' f)
    (hn : ∀ n : ℤ, ∃ P, f P ≠ n • P) :
    ∃ g : Pt E →+ Pt E, RatEnd E g ∧ ∀ n : ℤ, ∃ P, g P ≠ n • P := by
  subst hE
  obtain ⟨e, he'⟩ := exE τ E
  obtain ⟨p₁, p₂, d, hfin⟩ := hr
  let ρ : L →+* K := (τ.symm : L →+* K)
  let g : Pt E →+ Pt E := e.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  refine ⟨g, ⟨MvPolynomial.map ρ p₁, MvPolynomial.map ρ d, MvPolynomial.map ρ p₂, MvPolynomial.map ρ d, ?_⟩,
    fun n => ?_⟩
  · refine (hfin.preimage e.injective.injOn).subset fun P hP hgood => ?_
    obtain ⟨x, y, h, h', hPe, hd, hf⟩ := hgood
    apply hP
    obtain ⟨h2, h3⟩ := he' x y h
    have hP' : P = .some (τ.symm x) (τ.symm y) h2 := by rw [← h3, ← hPe]; simp
    have ev : ∀ p : MvPolynomial (Fin 2) L,
        (MvPolynomial.map ρ p).eval ![τ.symm x, τ.symm y] = τ.symm (p.eval ![x, y]) := fun p => by
      have e2 : ![τ.symm x, τ.symm y] = ρ ∘ ![x, y] := by
        ext i; fin_cases i <;> rfl
      rw [e2, MvPolynomial.eval_map]
      have := MvPolynomial.eval₂_comp_left ρ (RingHom.id L) ![x, y] p
      rw [RingHom.comp_id, MvPolynomial.eval₂_id] at this
      exact this.symm
    obtain ⟨h4, h5⟩ := he' _ _ h'
    have hg : g P = .some _ _ h4 := by
      show e.symm (f (e P)) = _
      rw [hf, h5]
    refine ⟨_, _, h2, hP', by rw [ev]; simpa using hd, by rw [ev]; simpa using hd, ?_⟩
    simp only [ev, ← map_div₀]
    exact ⟨h4, hg⟩
  · obtain ⟨Q, hQ⟩ := hn n
    refine ⟨e.symm Q, fun h => hQ ?_⟩
    have := congrArg e h
    simpa [g] using this

theorem cmCrit : CMCritOf := by
  intro hT hQ F _ _ W _ hC
  let Ω := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ F Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  let τ : Ω ≃+* Qb := (IsAlgClosure.equiv ℚ Ω Qb).toRingEquiv
  let σ : F →+* Qb := (τ : Ω →+* Qb).comp (algebraMap F Ω)
  let k : Fld := (σ.toRatAlgHom).fieldRange
  obtain ⟨hO, hD⟩ := hT F σ k W (fun x => by simp [k, AlgHom.mem_fieldRange]) hC
  obtain ⟨f, hr, hn⟩ := hQ k _ hO hD
  obtain ⟨g, hg, hgn⟩ := transport τ (W.baseChange Ω) (W.map σ)
    (by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]) f hr hn
  exact ⟨g, hg, hgn⟩

end TotallyRealModularity.X.F
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity.X.F

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma quad (h2 : Module.finrank F K = 2) : IsGalois F K := by
  have : Algebra.IsQuadraticExtension F K := ⟨h2⟩
  infer_instance

lemma only (h2 : Module.finrank F K = 2) (c : K ≃ₐ[F] K) (hc : c ≠ 1) (g : K ≃ₐ[F] K) : g = 1 ∨ g = c := by
  have := quad h2
  have hf : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have h : Nat.card (K ≃ₐ[F] K) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).1 h
  by_cases hg : g = 1
  · exact .inl hg
  · exact .inr ((hy g hg).trans (hy c hc).symm)

lemma uniq (h2 : Module.finrank F K = 2) (Q Q' : Ideal (𝓞 K)) [Q.IsPrime] [Q'.IsPrime]
    (hQ : Q.under (𝓞 F) = Q'.under (𝓞 F)) (c : K ≃ₐ[F] K) (hc : c ≠ 1)
    (hs : ∀ x : 𝓞 K, x ∈ Q ↔ c • x ∈ Q) : Q' = Q := by
  have := quad h2
  have hf : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 K) (K ≃ₐ[F] K) Q Q' hQ
  rcases only h2 c hc g with rfl | rfl
  · simpa using hg
  · rw [hg]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hs, smul_inv_smul]

lemma inert (h2 : Module.finrank F K = 2) (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 K)) [hP : Q.IsPrime]
    (hQ : Q.under (𝓞 F) = v.asIdeal) (c : K ≃ₐ[F] K) (hc : c ≠ 1)
    (hs : ∀ x : 𝓞 K, x ∈ Q ↔ c • x ∈ Q) (hd : ¬ Q ∣ differentIdeal (𝓞 F) (𝓞 K)) :
    (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime := by
  have hf : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have := v.isMaximal
  set I := v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) with hI
  have hle : I ≤ Q := Ideal.map_le_of_le_comap hQ.ge
  have hM : ∀ M : Ideal (𝓞 K), M.IsMaximal → I ≤ M → M = Q := fun M hM hIM => by
    have e : M.under (𝓞 F) = v.asIdeal := (this.eq_of_le (Ideal.IsPrime.under _ _).ne_top
      (Ideal.map_le_iff_le_comap.1 hIM)).symm
    exact uniq h2 Q M (hQ.trans e.symm) c hc hs
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  by_cases hT : J = ⊤
  · rw [hJ, hT, Ideal.mul_top]
    exact hP
  · exfalso
    obtain ⟨M, hMm, hJM⟩ := Ideal.exists_le_maximal J hT
    have hIJ : I ≤ J := hJ ▸ Ideal.mul_le_right
    have := hM M hMm (hIJ.trans hJM)
    subst this
    have h3 : M ^ 2 ∣ I := by
      rw [hJ, pow_two]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hJM)
    exact hd (by simpa using pow_sub_one_dvd_differentIdeal (𝓞 F) M 2 v.ne_bot h3)
end

lemma off_nat (P : Ideal Zb) [hP : P.IsPrime] (n : ℕ) (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, (p : Zb) ∉ P) :
    (n : Zb) ∉ P := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simpa using (Ideal.ne_top_iff_one P).1 hP.ne_top
  | prime p hp => exact h p (by simp [hp.prime.nat_prime])
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hn
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.cast_mul]
    intro hm
    rcases hP.mem_or_mem hm with h1 | h1
    · exact ha ha0 (fun p hp => h p (Nat.primeFactors_mono (dvd_mul_right a b) hn hp)) h1
    · exact hb hb0 (fun p hp => h p (Nat.primeFactors_mono (dvd_mul_left b a) hn hp)) h1

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma exC [Normal F K] (σ' : K →+* Qb) (g : G)
    (h : ∀ x : F, g (σ' (algebraMap F K x)) = σ' (algebraMap F K x)) :
    ∃ c : K ≃ₐ[F] K, ∀ x, σ' (c x) = g (σ' x) := by
  let _ : Algebra K Qb := σ'.toAlgebra
  let _ : Algebra F Qb := (σ'.comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : Qb ≃ₐ[F] Qb := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) h
  exact ⟨χ.restrictNormal K, fun x => AlgEquiv.restrictNormal_commutes χ K x⟩

lemma exV (σ : F →+* Qb) (P : Ideal Zb) [hP : P.IsMaximal] :
    ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal = P.comap (RingOfIntegers.mapRingHom σ) := by
  have h1 : (P.comap (algebraMap ℤ Zb)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have h2 : P.comap (algebraMap ℤ Zb) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h1 Int.not_isField
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  refine ⟨⟨_, Ideal.comap_isPrime _ _, fun e => hm0 ?_⟩, rfl⟩
  have : (m : 𝓞 F) ∈ P.comap (RingOfIntegers.mapRingHom σ) := by
    simpa [Ideal.mem_comap] using hm
  rw [e, Ideal.mem_bot] at this
  exact_mod_cast this

lemma rel (σ : F →+* Qb) (σ' : K →+* Qb) (hσ : ∀ x, σ' (algebraMap F K x) = σ x) (k K' : Fld)
    (hk : ∀ x, x ∈ k ↔ ∃ y, σ y = x) (hK : ∀ x, x ∈ K' ↔ ∃ y, σ' y = x) (h2 : Module.finrank F K = 2) :
    k ≤ K' ∧ k.relfinrank K' = 2 := by
  have hle : k ≤ K' := fun x hx => by
    obtain ⟨y, rfl⟩ := (hk x).1 hx
    exact (hK _).2 ⟨_, hσ y⟩
  refine ⟨hle, ?_⟩
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle, ← h2]
  let i : F ≃+* k := RingEquiv.ofBijective (σ.codRestrict k fun x => (hk _).2 ⟨x, rfl⟩)
    ⟨fun a b h => σ.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := (hk x).1 hx
      exact ⟨y, rfl⟩⟩
  let j : K ≃+* IntermediateField.extendScalars hle := RingEquiv.ofBijective
    (σ'.codRestrict (IntermediateField.extendScalars hle) fun x =>
      (IntermediateField.mem_extendScalars hle).2 ((hK _).2 ⟨x, rfl⟩))
    ⟨fun a b h => σ'.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := (hK x).1 ((IntermediateField.mem_extendScalars hle).1 hx)
      exact ⟨y, rfl⟩⟩
  exact (Algebra.finrank_eq_of_equiv_equiv i j (RingHom.ext fun x => Subtype.ext (hσ x).symm)).symm

lemma inertP (σ : F →+* Qb) (σ' : K →+* Qb) (hσ : ∀ x, σ' (algebraMap F K x) = σ x)
    (h2 : Module.finrank F K = 2) (P : Ideal Zb) [P.IsMaximal] (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal = P.comap (RingOfIntegers.mapRingHom σ))
    (hd : ((Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) : ℕ) : Zb) ∉ P) (g : G) (hg : g ∈ Dec P)
    (hgF : ∀ x, g (σ x) = σ x) (hgK : ∃ x, g (σ' x) ≠ σ' x) :
    (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime := by
  have := quad h2
  obtain ⟨c, hc⟩ := exC (F := F) σ' g (by simp [hσ, hgF])
  let φ := RingOfIntegers.mapRingHom σ'
  have hQ : (P.comap φ).IsPrime := Ideal.comap_isPrime _ _
  refine inert h2 v (P.comap φ) ?_ c ?_ ?_ ?_
  · rw [hv]
    ext x
    show φ (algebraMap (𝓞 F) (𝓞 K) x) ∈ P ↔ RingOfIntegers.mapRingHom σ x ∈ P
    rw [show φ (algebraMap (𝓞 F) (𝓞 K) x) = RingOfIntegers.mapRingHom σ x from Subtype.ext (hσ x)]
  · rintro rfl
    obtain ⟨x, hx⟩ := hgK
    exact hx (by simpa using (hc x).symm)
  · intro x
    have e : φ (c • x) = g • φ x := Subtype.ext (hc x)
    show φ x ∈ P ↔ φ (c • x) ∈ P
    rw [e]
    have hs : g • P = P := MulAction.mem_stabilizer_iff.1 hg
    conv_rhs => rw [← hs]
    exact (Ideal.smul_mem_pointwise_smul_iff).symm
  · intro h
    have h3 := Ideal.dvd_iff_le.1 h (Ideal.absNorm_mem (differentIdeal (𝓞 F) (𝓞 K)))
    exact hd (by simpa [Ideal.mem_comap, φ] using h3)

lemma dih (σ : F →+* Qb) (σ' : K →+* Qb) (hσ : ∀ x, σ' (algebraMap F K x) = σ x) (k : Fld)
    (hk : ∀ x, x ∈ k ↔ ∃ y, σ y = x) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hO : IsEllipticCurveOver k (W.map σ))
    (h2 : Module.finrank F K = 2)
    (hS : {v : HeightOneSpectrum (𝓞 F) | (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime ∧ a W v ≠ 0}.Finite) :
    EllipticTateModule.IsDihedralCurve k (W.map σ) := by
  have hf : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let K' : Fld := (σ'.toRatAlgHom).fieldRange
  have hK : ∀ x, x ∈ K' ↔ ∃ y, σ' y = x := fun x => by simp [K', AlgHom.mem_fieldRange]
  obtain ⟨hle, hr⟩ := rel σ σ' hσ k K' hk hK h2
  refine ⟨K', hle, hr, ?_⟩
  obtain ⟨B₀, hB₀⟩ := (L.goodReductionBasics₂ k _ hO).1
  let n := Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K))
  let m := ∏ v ∈ hS.toFinset, Ideal.absNorm v.asIdeal
  have hn : n ≠ 0 := fun e => differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K) (Ideal.absNorm_eq_zero_iff.1 e)
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ e => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  refine ⟨B₀ ∪ (n * m).primeFactors, fun P hP hOff hL => ?_⟩
  have hnm : ((n * m : ℕ) : Zb) ∉ P := off_nat P _ (mul_ne_zero hn hm) fun p hp =>
    hOff p (Finset.mem_union_right _ hp) (Nat.prime_of_mem_primeFactors hp)
  obtain ⟨v, hv⟩ := exV σ P
  obtain ⟨-, -, hG, hG'⟩ := br F σ k W v P hk hΔ hP (fun x z hz => by
    rw [hv, Ideal.mem_comap, show RingOfIntegers.mapRingHom σ x = z from Subtype.ext hz.symm])
  obtain ⟨a', ha'⟩ := hB₀ P hP fun p hp => hOff p (Finset.mem_union_left _ hp)
  have hgood := hG' a' ha'
  obtain ⟨g, ⟨hg, hgk⟩, hgK⟩ := SetLike.not_le_iff_exists.1 hL
  have hgF : ∀ x, g (σ x) = σ x := fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgk _ ((hk _).2 ⟨x, rfl⟩)
  have hgK' : ∃ x, g (σ' x) ≠ σ' x := by
    by_contra! h
    exact hgK ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      obtain ⟨y, rfl⟩ := (hK x).1 hx
      exact h y)
  have hI := inertP σ σ' hσ h2 P v hv
    (fun e => hnm (by rw [Nat.cast_mul]; exact P.mul_mem_right _ e)) g hg hgF hgK'
  have ha : a W v = 0 := by
    by_contra ha
    have hm' : Ideal.absNorm v.asIdeal ∣ m := Finset.dvd_prod_of_mem _ (hS.mem_toFinset.2 ⟨hI, ha⟩)
    have h3 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem _
    have h4 := Ideal.mem_comap.1 (hv.le h3)
    obtain ⟨t, ht⟩ := hm'
    refine hnm ?_
    rw [Nat.cast_mul, ht, Nat.cast_mul]
    refine P.mul_mem_left _ (P.mul_mem_right _ ?_)
    simpa using h4
  exact ha ▸ hG hgood
end

theorem cmTypeViaPrimes_holds : CMTypeViaPrimes := by
  intro F _ _ σ k W _ hk ⟨K, _, _, _, h2, hS⟩
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  obtain ⟨v, hv⟩ := exV σ P
  have hO : IsEllipticCurveOver k (W.map σ) := (br F σ k W v P hk hΔ hP (fun x z hz => by
    rw [hv, Ideal.mem_comap, show RingOfIntegers.mapRingHom σ x = z from Subtype.ext hz.symm])).1
  have hf : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  let _ : Algebra F Qb := σ.toAlgebra
  let σ' : K →ₐ[F] Qb := IsAlgClosed.lift
  exact ⟨hO, dih σ (σ' : K →+* Qb) (fun x => σ'.commutes x) k hk W hΔ hO h2 hS⟩

end TotallyRealModularity.X.F
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
noncomputable section
namespace TotallyRealModularity.X

theorem typ : CMTypeViaPrimes := F.cmTypeViaPrimes_holds
theorem cmCriterionAlgClosureOfInputs_holds : CMCriterionAlgClosureOfInputs := F.cmCriterionAlgClosureOfInputs_holds₂
theorem cmCritOf : CMCritOf := F.cmCrit
theorem satoTateNonCMOfCMCriterion_of_modularity (hM : ModularityTotallyRealFields) : SatoTateNonCMOfCMCriterion := fun hC hS F _ _ _ W _ hn =>
  hS F W (hM F W) fun h => hn (hC F W h)

end TotallyRealModularity.X
end
end
section
open WeierstrassCurve EllipticTateModule
noncomputable section
namespace TotallyRealModularity.X

theorem ker : KernelDivisorComparison := by
  intro K _ _ W D φ γ m C hΔ h2 hm hC ho hev hdg
  have hG := EllipticTateModule.fg
  have hP := EllipticTateModule.pointMap_additivity_holds
  have hL := EllipticTateModule.loc
  have hR := EllipticTateModule.t_red hG
  have hD := EllipticTateModule.deg hP hL hR
  have h1 := EllipticTateModule.n1 hP hG hR EllipticTateModule.kernelBound_places_statement_holds hD
  exact ⟨hC, fun Q hQ => TotallyRealModularity.X.K.kx D hP hL hG hR hD h1 hΔ φ γ m hm C hC hev hdg Q hQ,
    TotallyRealModularity.X.K.ky D hP hL hG hR hD h1 hΔ φ γ m hm C hC hev hdg h2 ho⟩

end TotallyRealModularity.X
end
end
section
open WeierstrassCurve EllipticTateModule
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X
namespace E

lemma quot {A : Type*} [AddCommGroup A] (f : A →+ A) (s N : ℕ) (h0 : s ≠ 0)
    (hs : ∀ Q : A, ∃ P, s • P = Q) (hk : ∀ P, s • P = 0 → f P = 0)
    (hf : Finite {P // f P = 0}) (hc : Nat.card {P // f P = 0} = s ^ 2 * N)
    (hc' : Nat.card {P : A // s • P = 0} = s ^ 2) :
    ∃ (γ : A →+ A) (C : Finset A), (∀ P, γ (s • P) = f P) ∧ (∀ P, P ∈ C ↔ γ P = 0) ∧ C.card = N := by
  choose t ht using hs
  have key : ∀ P, f (t (s • P)) = f P := fun P => by
    have : f (t (s • P) - P) = 0 := hk _ (by rw [smul_sub, ht, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let γ : A →+ A := AddMonoidHom.mk' (fun Q => f (t Q)) (fun Q R => by
    have : f (t (Q + R) - t Q - t R) = 0 := hk _ (by
      rw [smul_sub, smul_sub, ht, ht, ht]
      abel)
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at this
    exact this)
  have hγ : ∀ P, γ (s • P) = f P := key
  have fin : Finite {Q // γ Q = 0} :=
    Finite.of_surjective (fun x : {P // f P = 0} => (⟨s • x.1, by rw [hγ]; exact x.2⟩ : {Q // γ Q = 0}))
      (fun ⟨Q, hQ⟩ => ⟨⟨t Q, by rw [← hγ, ht]; exact hQ⟩, Subtype.ext (ht Q)⟩)
  have hfin : {Q | γ Q = 0}.Finite := Set.finite_coe_iff.1 fin
  refine ⟨γ, hfin.toFinset, hγ, fun P => by simp, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
  let S : A →+ A := s • AddMonoidHom.id A
  have hS : Function.Surjective S := fun Q => ⟨t Q, by simpa [S] using ht Q⟩
  have kk := ParallelogramDegreeForm.card_comp γ S hS
  have e1 : Nat.card {P // γ (S P) = 0} = s ^ 2 * N := by
    rw [← hc]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun P => by
      have : S P = s • P := by simp [S]
      rw [this, hγ]))
  have e3 : Nat.card {P // S P = 0} = s ^ 2 := by
    rw [← hc']
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun P => by simp [S]))
  rw [e1, e3, mul_comm] at kk
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero h0) 2) kk).symm

theorem frob' {K : Type} [Field K] (p f q : ℕ) [CharP K p] (W : WeierstrassCurve K)
    (F : K →+* K) (D : CurveFunctionField W) (hp : p.Prime) (hf : 0 < f) (hq : q = p ^ f) (hF : ∀ x, F x = x ^ q)
    (hW : W.map F = W) (hΔ : W.Δ ≠ 0) :
    ∃ G₀ : Pt W →+ Pt W, (∀ P, G₀ P = pm W W F P) ∧ ∀ m n : ℤ, ∃ φ : Pt (W.map D.j),
      (∀ i, D.ev i φ = m • D.ev i D.g + n • G₀ (D.ev i D.g)) ∧
      D.dg φ = 2 * (m ^ 2 + T.trF W q * m * n + q * n ^ 2) ∧
      ((m : K) ≠ 0 → D.dg φ = 2 * Nat.card {P // m • P + n • G₀ P = 0} ∧
        Finite {P // m • P + n • G₀ P = 0} ∧ Function.Surjective (fun P => m • P + n • G₀ P)) := by
  have H := ParallelogramDegreeForm.hy EllipticTateModule.pointMap_additivity_holds (EllipticTateModule.t_red EllipticTateModule.fg) (EllipticTateModule.deg EllipticTateModule.pointMap_additivity_holds EllipticTateModule.loc (EllipticTateModule.t_red EllipticTateModule.fg)) D hΔ
  have : Fact p.Prime := ⟨hp⟩
  have : CharP D.L p := charP_of_injective_ringHom D.j.injective p
  let σ : D.L →+* D.L := iterateFrobenius D.L p f
  have hσ : ∀ x, σ x = x ^ q := fun x => by rw [hq]; exact iterateFrobenius_def _ _ _
  have h1 : 1 < q := by
    rw [hq]
    exact Nat.one_lt_pow hf.ne' hp.one_lt
  obtain ⟨G, G₀, e, hc, ht, hi, hd⟩ := ParallelogramDegreeForm.frob EllipticTateModule.pointMap_additivity_holds H σ F q hσ hF h1 hW
  have hFf : (⇑F : K → K) = (· ^ q) := funext hF
  have ha' : T.trF W q = q + 1 - Nat.card {P // G₀ P = P} := by
    rw [T.trF, ← hFf]
    simp only [e]
  obtain ⟨-, r2⟩ := ParallelogramDegreeForm.frobenius_charEq_and_degree_eq H EllipticTateModule.fg hc ht hi q hd _ ha'
  refine ⟨G₀, e, fun m n => ⟨m • D.g + n • G D.g, fun i => ?_, r2 m n, fun hm => ?_⟩⟩
  · have := (((ParallelogramDegreeForm.InducedConstantPointHom.id (D := D)).smul H m).add H (hc.smul H n)).ev i D.g
    simpa using this
  · obtain ⟨a, b, -, c⟩ := H.finite_ker_and_surjective_smul_add EllipticTateModule.fg hc ht hm n (H.contractsInvX_zsmul EllipticTateModule.fg ht _)
    exact ⟨a, b, c⟩

end E

theorem frobeniusCombinationGenericPoint_holds : FrobeniusCombinationFunctionFieldPoint := by
  intro K _ _ p f q _ W F D m n hp hf hq hF hW hΔ
  obtain ⟨G₀, e, h⟩ := E.frob' p f q W F D hp hf hq hF hW hΔ
  obtain ⟨φ, h1, h2, -⟩ := h m n
  exact ⟨φ, fun i => by rw [h1, e], h2⟩

theorem endOf (hK : KernelDivisorComparison) : FrobeniusQuotientEndomorphism := by
  intro K _ _ p _ W F m n s N hp hp2 hF hW hΔ hps hN hk hq
  obtain ⟨D⟩ := EllipticTateModule.kernelBound_places_statement_holds K W hΔ
  obtain ⟨G₀, e, h⟩ := E.frob' p 1 p W F D hp one_pos (pow_one p).symm hF hW hΔ
  obtain ⟨φ, h1, h2, h3⟩ := h m n
  have hs : s ≠ 0 := fun h => hps (by simp [h])
  have hsK : (s : K) ≠ 0 := fun h => hps (((CharP.cast_eq_zero_iff K p s).1 h).mul_right N)
  have h2K : (2 : K) ≠ 0 := fun h => hp2 (by
    have : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hm : (m : K) ≠ 0 := fun h => hps (by
    obtain ⟨c, rfl⟩ := (CharP.intCast_eq_zero_iff K p m).1 h
    have : (p : ℤ) ∣ ((s ^ 2 * N : ℕ) : ℤ) :=
      ⟨p * c ^ 2 + T.trF W p * c * n + n ^ 2, by push_cast; rw [← hk]; ring⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Int.natCast_dvd_natCast.1 this) with h | h
    · exact (hp.dvd_of_dvd_pow h).mul_right N
    · exact h.mul_left s)
  obtain ⟨c1, c2, c3⟩ := h3 hm
  let f₀ : Pt W →+ Pt W := m • AddMonoidHom.id _ + n • G₀
  have hf₀ : ∀ P, f₀ P = m • P + n • G₀ P := fun P => by simp [f₀]
  have hcard : Nat.card {P // f₀ P = 0} = s ^ 2 * N := by
    have e1 : Nat.card {P // f₀ P = 0} = Nat.card {P // m • P + n • G₀ P = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun P => by rw [hf₀]))
    rw [e1]
    have : (Nat.card {P // m • P + n • G₀ P = 0} : ℤ) = s ^ 2 * N := by
      rw [← hk]
      linarith
    exact_mod_cast this
  have hfin : Finite {P // f₀ P = 0} :=
    Finite.of_equiv _ (Equiv.subtypeEquivRight (fun P => by rw [hf₀]))
  obtain ⟨ns, -, nc⟩ := EllipticTateModule.n1 EllipticTateModule.pointMap_additivity_holds EllipticTateModule.fg (EllipticTateModule.t_red EllipticTateModule.fg) EllipticTateModule.kernelBound_places_statement_holds
    (EllipticTateModule.deg EllipticTateModule.pointMap_additivity_holds EllipticTateModule.loc (EllipticTateModule.t_red EllipticTateModule.fg)) K W s hΔ hs
  obtain ⟨γ, C, hγ, hC, hcC⟩ := E.quot f₀ s N hs ns
    (fun P hP => by rw [hf₀, e]; exact hq P hP) hfin hcard (nc hsK)
  refine ⟨γ, C, hcC, hK K W D φ γ s C hΔ h2K hsK hC (hcC ▸ hN) (fun i => ?_) ?_⟩
  · rw [h1, hγ, hf₀]
  · rw [h2, hk, hcC]

end TotallyRealModularity.X
end
end
section
namespace TotallyRealModularity
theorem cmCrit : SerreCMCriterion :=
  X.cmCritOf X.typ (X.cmCriterionAlgClosureOfInputs_holds (X.reductionEndomorphismsOfInputs_holds X.ker (X.endOf X.ker) X.gal) X.lif X.rat)
theorem satoTateCM_of (hM : ModularityTotallyRealFields) (hS : ForAllTotallyRealCurves fun _ _ _ W => IsModularRepresentationForm W → ¬ IsOfCMType W → SatoTate W) : SatoTateNonCMTotallyReal :=
  X.satoTateNonCMOfCMCriterion_of_modularity hM cmCrit hS
end TotallyRealModularity
end

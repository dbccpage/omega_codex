import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.CrystallineHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField
noncomputable section
namespace ArtinSoluble.L.Construct
variable {p : ℕ} [hp : Fact p.Prime] {k : Fld} [NumberField k] {ψ : CharactersWithLocalConditions.G → GL (Fin 1) (Ql p)}
  {K : PField p}

def extend (σ : L.Emb p K) : L.PadicAbsoluteGaloisGroup₂ p := .ofBijective (σ.liftNormal (PadicAlgCl p)) (Algebra.IsAlgebraic.algHom_bijective _)

theorem extend_apply (σ : L.Emb p K) (x : K) : extend σ x = σ x := σ.liftNormal_commutes (PadicAlgCl p) x

theorem exists_aut {A C : Type} [Field A] [Field C] [IsAlgClosed C] (j : A →+* C) (g : A ≃+* A) :
    ∃ γ : C ≃+* C, ∀ x, γ (j x) = j (g x) := by
  let _ := j.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A C
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := hs.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv C C (e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv _ g).trans e.toRingEquiv)), fun x => ?_⟩
  have k (x) : j x = algebraMap _ C (e (.C x)) := (congrArg Subtype.val (e.commutes x)).symm
  rw [k, k, IsAlgClosure.equivOfEquiv_algebraMap]; simp

variable [FiniteDimensional ℚ_[p] K]

theorem prod_lAt {v : HeightOneSpectrum (𝓞 k)} (E : FinitePlaceCompletion v ≃+* K) (c : Continuous E) (c' : Continuous E.symm)
    (R : L.Emb p K → k →+* Ql p) (hR : ∀ σ a, σ (E (algebraMap k _ a)) = R σ a) (b : (FinitePlaceCompletion v)ˣ) (F : (k →+* Ql p) → ℤ) :
    ∏ τ, (lAt τ (atF v b) : Ql p) ^ F τ = ∏ σ : L.Emb p K, σ (E b) ^ F (R σ) := by
  have val (σ : L.Emb p K) (b) : (lAt (R σ) (atF v b) : Ql p) = σ (E b) := by
    rw [ExtendsEmbeddingToCompletion.lAt (τ := σ.toRingHom.comp E.toRingHom)
      ⟨σ.toLinearMap.continuous_of_finiteDimensional.comp c, RingHom.ext (hR σ)⟩, (localIdele_spec v b).self]; rfl
  refine (Fintype.prod_of_injective R (fun σ τ e => AlgHom.ext (E.surjective.forall.2 fun x => ?_)) _ _ (fun τ n => ?_)
    fun σ => by rw [val]).symm
  · by_cases h : x = 0
    · simp [h]
    · exact (val σ (.mk0 x h)).symm.trans (e ▸ val τ _)
  obtain ⟨v', t, h⟩ := exists_ellAdicCharacterLocal τ
  rw [h.lAt, show (evI v' (atF v b) : FinitePlaceCompletion v') = 1 from (localIdele_spec v b).2.2 v' ?_, map_one, one_zpow]
  rintro rfl
  refine n ⟨⟨t.comp E.symm.toRingHom, congrFun ((Padic.denseRange_ratCast p).equalizer
    ((h.1.comp c').comp (continuous_algebraMap _ K)) (continuous_algebraMap _ _) (by ext; simp))⟩, RingHom.ext fun a => ?_⟩
  rw [← hR]
  exact (congrArg t (E.symm_apply_apply _)).trans (RingHom.congr_fun h.2 a)

attribute [local irreducible] PadicHodge.res weilReciprocityMap lAt atF

theorem exists_idele_prod_lAt_zpow {j : CharactersWithLocalConditions.Qb →+* Ql p} {P : Ideal CharactersWithLocalConditions.Zb} (hP : P.IsMaximal) {v : HeightOneSpectrum (𝓞 k)} (ho : P.under (𝓞 k) = v.asIdeal) (hj : PadicHodge.Ind j P)
    (eq : PadicHodge.localGaloisComap j k P = K.fixingSubgroup) (u : Kˣ) : ∃ y : WW k P, y.1 = PadicHodge.res j (L.art K u) ∧
    ∀ F : (k →+* Ql p) → ℤ, ∏ τ, (lAt τ (weilElementIdele hP ho y) : Ql p) ^ F τ =
      ∏ σ : L.Emb p K, σ u ^ F (((extend σ : Ql p →+* Ql p).comp j).comp (algebraMap k _)) := by
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := pt v P hP ho) hj
  let X : ClassFieldTheory₃.Model K j := ⟨_, e, he, eq⟩
  obtain ⟨y, h1, h2⟩ := X.rel_artinMap u
  refine ⟨y, h1, fun F => ?_⟩
  rw [← h2]
  exact prod_lAt (v := v) X.E X.continuous_E X.continuous_E_symm
    (fun σ => ((extend σ : Ql p →+* Ql p).comp j).comp (algebraMap k _))
    (fun σ a => (extend_apply σ _).symm.trans (congrArg (extend σ) (he.2.2 a))) (weilReciprocityMap (pt v P hP ho) y) F

theorem AllCrys.exists_wt (h : AllCrys k ψ) (ι : Ql p ≃+* ℂ) (j) : ∃ n : ℤ, wtOf ψ j = n := by
  obtain ⟨a, μ, -, e, -⟩ := h.core ι
  exact ⟨_, (e j).trans (Int.cast_neg _).symm⟩

theorem AllCrys.satake (h : AllCrys k ψ) (ι : Ql p ≃+* ℂ) {w : (CharactersWithLocalConditions.Qb →+* Ql p) → ℤ} (hw : ∀ j, wtOf ψ j = w j)
    (j : CharactersWithLocalConditions.Qb →+* Ql p) (hK : ∀ s ∈ K.fixingSubgroup, PadicHodge.res j s ∈ Gal k) (u : Kˣ) {m : Ql p}
    (hm : m = (ψ (PadicHodge.res j (L.art K u))).val 0 0 / ∏ σ : L.Emb p K, σ u ^ w ((extend σ : Ql p →+* Ql p).comp j)) :
    (‖(u : K)‖ = 1 → m = 1) ∧ ∀ γ : Ql p ≃+* Ql p,
      ‖γ.symm m‖ = ‖(u : K)‖ ^ (-∑ σ : L.Emb p K, w (γ.toRingHom.comp ((extend σ : Ql p →+* Ql p).comp j))) ∧
      ((∀ j, w (γ.toRingHom.comp j) = -w j) → IsOfFinOrder (m * γ.symm m)) := by
  obtain ⟨P, hP, -, hj⟩ := (PadicHodge.trans p).ind j
  obtain ⟨M, le, fd, eq⟩ := (PadicHodge.trans p).exact P j k hj inferInstance K.fixingSubgroup
    (fun s hs => ⟨LarsenPink.res_dec hj s, hK s hs⟩) K.fixingSubgroup_isOpen
  have : NumberField M := { to_finiteDimensional := fd }
  obtain ⟨a, μ, glob, cr, loc⟩ := (h.mono (k' := M) (IntermediateField.fixingSubgroup_le le)).core ι
  have ha (j) : a (RingHom.comp j (algebraMap M _)) = -w j := by
    exact Int.cast_injective (α := Ql p) (by rw [Int.cast_neg, ← hw, cr, neg_neg])
  obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 M), P.under (𝓞 M) = v.asIdeal := ⟨(AutomorphicRepresentationsGL.ptk M P hP).v, rfl⟩
  obtain ⟨y, hy, pr⟩ := exists_idele_prod_lAt_zpow hP ho hj eq u
  obtain ⟨loc, unr⟩ := loc v P hP ho j hj y
  have em : (μ (weilElementIdele hP ho y) : Ql p) = m := by
    rw [loc, pr, hy, hm]; simp only [ha, zpow_neg, Finset.prod_inv_distrib, div_eq_mul_inv]
  refine ⟨fun hu => ?_, fun γ => ?_⟩
  · rw [← em, unr]
    rw [hy, (PadicHodge.trans p).ine P j _ hj]
    exact fun x hx => by simpa using hasDeg_artinMap (u := u) (n := 0) (by rw [hu]; simp) x hx
  obtain ⟨n, n0, α, e, nm⟩ := glob (weilElementIdele hP ho y)
  rw [em] at e
  generalize weilElementIdele hP ho y = x at nm pr
  have e' : γ.symm m ^ n = ∏ σ : M →+* Ql p, σ α ^ a (γ.toRingHom.comp σ) := by
    rw [← map_pow, e, map_prod]
    exact (Fintype.prod_bijective γ.toRingHom.comp (Finite.injective_iff_bijective.1
      fun _ _ => (RingHom.cancel_left γ.injective).1) _ _ fun σ => by simp).symm
  refine ⟨(pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) n0.ne').1 ?_, fun an => isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, ?_⟩⟩
  · trans ‖∏ τ : M →+* Ql p, (lAt τ x : Ql p) ^ a (γ.toRingHom.comp τ)‖ ^ n
    · rw [← norm_pow, e', _root_.norm_prod, _root_.norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun σ _ => by rw [norm_zpow, norm_zpow, nm, ← zpow_natCast, zpow_comm, zpow_natCast]
    rw [pr, _root_.norm_prod, ← Finset.sum_neg_distrib, ← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos (norm_pos_iff.2 u.ne_zero)]
    refine congrArg (· ^ n) (Finset.prod_congr rfl fun σ _ => ?_)
    rw [Real.rpow_intCast, norm_zpow, ← ha, ← extend_apply]
    exact congrArg (· ^ (_ : ℤ)) (spectralNorm_eq_of_equiv (extend σ) _).symm
  · rw [mul_pow, e, e', ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    obtain ⟨j, hj⟩ : ∃ j : CharactersWithLocalConditions.Qb →+* Ql p, j.comp (algebraMap M _) = σ :=
      let _ := σ.toAlgebra; ⟨_, (IsAlgClosed.lift (R := M) (S := CharactersWithLocalConditions.Qb) (M := Ql p)).comp_algebraMap⟩
    rw [← zpow_add₀ ((map_ne_zero σ).2 α.ne_zero), ← hj, ← RingHom.comp_assoc, ha, ha, an, add_neg_cancel, zpow_zero]

end ArtinSoluble.L.Construct

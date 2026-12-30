import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.ComplexParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isobaricInfChar_eq_pPart {K : Fld} [NumberField K] (A : Isob K) (φ : K →+* ℂ) : isobaricInfinitesimalCharacter A φ = pz (pE A φ) := by
  unfold isobaricInfinitesimalCharacter pE; rw [pz, Multiset.map_bind]; simp only [infChar_eq_pPart_param]; rfl
theorem pPart_negWeight (X : Multiset (ℤ × ℂ)) : pz (negateWeights₃ X) = antiholomorphicExponents X := by
  simp [pz, antiholomorphicExponents, negateWeights₃, Multiset.map_map, sub_eq_add_neg, neg_div]
theorem qPart_negWeight (X : Multiset (ℤ × ℂ)) : antiholomorphicExponents (negateWeights₃ X) = pz X := by
  simp [pz, antiholomorphicExponents, negateWeights₃, Multiset.map_map, sub_eq_add_neg, neg_div]
theorem negMultiset_negMultiset (X : Multiset (ℤ × ℂ)) : negateWeights₃ (negateWeights₃ X) = X := by simp [negateWeights₃, Multiset.map_map]
theorem embeddingParam_eq_ite₂ {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (φ : K →+* ℂ) (w : CP K)
    (hw : InfinitePlace.mk φ = w.1) : π.parameterAtEmbedding φ = if φ = w.1.embedding then π.parC w else negateWeights₃ (π.parC w) := by
  obtain ⟨w0, hw0⟩ := w
  simp only at hw
  subst hw
  unfold Cusp.parameterAtEmbedding
  rw [dif_neg (not_isReal_iff_isComplex.2 hw0)]; rfl
def wOf {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (φ : K →+* ℂ) : CP K :=
  ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩
theorem conj_ne {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (φ : K →+* ℂ) : conjugate φ ≠ φ := fun e =>
  not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk φ))
    (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
theorem embeddingParam_conjugate₂ {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} (π : Cusp K (Fin n))
    (φ : K →+* ℂ) : π.parameterAtEmbedding (conjugate φ) = negateWeights₃ (π.parameterAtEmbedding φ) := by
  rw [embeddingParam_eq_ite₂ π φ (wOf φ) rfl, embeddingParam_eq_ite₂ π (conjugate φ) (wOf φ) (mk_conjugate_eq φ)]
  have c := conj_ne φ
  rcases embedding_mk_eq φ with e | e
  · have e' : (wOf φ).1.embedding = φ := e
    rw [if_pos (show φ = (wOf φ).1.embedding from e'.symm),
      if_neg (show ¬ conjugate φ = (wOf φ).1.embedding by rw [e']; exact c)]
  · have e' : (wOf φ).1.embedding = conjugate φ := e
    rw [if_pos (show conjugate φ = (wOf φ).1.embedding from e'.symm),
      if_neg (show ¬ φ = (wOf φ).1.embedding by rw [e']; exact fun h => c h.symm), negMultiset_negMultiset]
theorem isobaricEmbeddingParam_conjugate {K : Fld} [NumberField K] [IsTotallyComplex K] (A : Isob K) (φ : K →+* ℂ) :
    pE A (conjugate φ) = negateWeights₃ (pE A φ) := by
  unfold pE; simp only [embeddingParam_conjugate₂]; rw [negateWeights₃, Multiset.map_bind]; rfl
theorem conj_comp (φ : k' →+* ℂ) (f : k →+* k') : (conjugate φ).comp f = conjugate (φ.comp f) := rfl
variable [IsTotallyComplex k] [IsTotallyComplex k'] (h : k ≤ k')
def ψe (w' : CP k') : k' →+* ℂ := if Pos h w' then w'.1.embedding else conjugate w'.1.embedding
theorem isobaricEmbeddingParam_of_extends (A' : Isob k') (φ' : k' →+* ℂ) (w : CP k) (hφ : φ'.comp (incl h) = w.1.embedding) :
    wb h (wOf φ') = w ∧ ψe h (wOf φ') = φ' ∧ pE A' φ' = oP h A' (wOf φ') := by
  have mw : InfinitePlace.mk w.1.embedding = w.1 := mk_embedding _
  rcases embedding_mk_eq φ' with e | e
  · have e' : (wOf φ').1.embedding = φ' := e
    have hb : φb h (wOf φ') = w.1.embedding := by rw [φb, e', hφ]
    have p : Pos h (wOf φ') := by rw [Pos, hb, mw]
    refine ⟨Subtype.ext (by simp only [wb, hb, mw]), by rw [ψe, if_pos p, e'], ?_⟩
    unfold pE oP compatibleEmbeddingParameter
    refine Multiset.bind_congr fun a _ => ?_
    rw [if_pos p, embeddingParam_eq_ite₂ _ φ' (wOf φ') rfl, if_pos e'.symm]
  · have e' : (wOf φ').1.embedding = conjugate φ' := e
    have hb : φb h (wOf φ') = conjugate w.1.embedding := by rw [φb, e', conj_comp, hφ]
    have p : ¬ Pos h (wOf φ') := by
      rw [Pos, hb, mk_conjugate_eq, mw]; exact conj_ne _
    refine ⟨Subtype.ext (by simp only [wb, hb, mk_conjugate_eq, mw]), by
      rw [ψe, if_neg p, e']; exact ComplexEmbedding.involutive_conjugate k' φ', ?_⟩
    unfold pE oP compatibleEmbeddingParameter
    refine Multiset.bind_congr fun a _ => ?_
    rw [if_neg p, embeddingParam_eq_ite₂ _ φ' (wOf φ') rfl, if_neg (by rw [e']; exact fun h => conj_ne φ' h.symm)]
theorem ψe_comp (w' : CP k') : (ψe h w').comp (incl h) = (wb h w').1.embedding := by
  unfold ψe
  split_ifs with p
  · exact p
  · rw [conj_comp]
    show conjugate (φb h w') = (InfinitePlace.mk (φb h w')).embedding
    rcases embedding_mk_eq (φb h w') with e | e
    · exact absurd e.symm p
    · exact e.symm
theorem wOf_ψe (w' : CP k') : wOf (ψe h w') = w' := by
  unfold ψe; apply Subtype.ext
  split_ifs
  · exact mk_embedding _
  · simp only [wOf, mk_conjugate_eq, mk_embedding]
theorem sum_ext {M : Type} [AddCommMonoid M] (F : Multiset (ℤ × ℂ) → M) (A' : Isob k') (w : CP k) :
    ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = w.1.embedding), F (pE A' φ') =
      ∑ w' ∈ Finset.univ.filter (fun w' => wb h w' = w), F (oP h A' w') := by
  refine Finset.sum_nbij' wOf (ψe h) (fun φ' hφ' => ?_) (fun w' hw' => ?_) (fun φ' hφ' => ?_) (fun w' _ => wOf_ψe h w')
    (fun φ' hφ' => ?_)
  · simpa using (isobaricEmbeddingParam_of_extends h A' φ' w (Finset.mem_filter.1 hφ').2).1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    rw [ψe_comp, hw']
  · exact (isobaricEmbeddingParam_of_extends h A' φ' w (Finset.mem_filter.1 hφ').2).2.1
  · rw [(isobaricEmbeddingParam_of_extends h A' φ' w (Finset.mem_filter.1 hφ').2).2.2]
theorem pPart_sum₂ {ι : Type} (s : Finset ι) (X : ι → Multiset (ℤ × ℂ)) : pz (∑ i ∈ s, X i) = ∑ i ∈ s, pz (X i) := by
  unfold pz; rw [← Multiset.coe_mapAddMonoidHom, map_sum]
theorem qPart_sum₂ {ι : Type} (s : Finset ι) (X : ι → Multiset (ℤ × ℂ)) : antiholomorphicExponents (∑ i ∈ s, X i) = ∑ i ∈ s, antiholomorphicExponents (X i) := by
  unfold antiholomorphicExponents; rw [← Multiset.coe_mapAddMonoidHom, map_sum]
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open ComplexEmbedding (conjugate)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem conj_ne_id : starRingEnd ℂ ≠ RingHom.id ℂ := fun h => by
  have := congrArg (fun f : ℂ →+* ℂ => (f Complex.I).im) h; norm_num at this
theorem complexParam_transport_of_surjective {H H' : Type} [Group H] [Group H'] {V : Submodule ℂ (H → ℂ)} {V' : Submodule ℂ (H' → ℂ)}
    {j : GL (Fin n) ℂ →* H} {j' : GL (Fin n) ℂ →* H'} {φ} (Θ : H' →* H) (hΘ : Function.Surjective Θ)
    (hj : ∀ g, Θ (j' g) = j g) (hV : ∀ f ∈ V, f ∘ Θ ∈ V') (h : HasComplexParameter j V φ) : HasComplexParameter j' V' φ := by
  obtain ⟨a, a1, rfl, h⟩ := h
  exact ⟨a, a1, rfl, Loc.maps_aut (MonoidHom.id _) (fun _ => rfl) (fun _ hk => hk) (fun X => ⟨X, fun _ => rfl⟩)
    Θ hΘ hj hV (fun _ hf => hf) (fun _ hf => hf) h⟩
theorem galoisConj_complexPlaceIncl (σ : K ≃+* K) (w : CP K) (g : GL (Fin n) ℂ) :
    cjG σ (jC (cpE σ w) g) = jC w (Matrix.GeneralLinearGroup.map (tau σ w) g) := by
  refine Prod.ext (Prod.ext (funext fun _ => ?_) (funext fun w' => ?_)) ?_
  · simp [cjG, jC]
  · by_cases e : w' = w
    · subst e; simp [cjG, jC]
    · have e' : cpE σ w' ≠ cpE σ w := fun h => e ((cpE σ).injective h)
      simp [cjG, jC, e, e']
  · simp [cjG, jC]
theorem complexParam_galoisConj (I : T.LocInf) (π : Cusp K (Fin n)) (σ : K ≃+* K) (w : CP K) :
    (π.cj σ).parC (cpE σ w) = if tau σ w = RingHom.id ℂ then π.parC w else negateWeights₃ (π.parC w) := by
  have hc := (isConj_iff σ).1 (Cusp.isConj_cusp_conj π σ)
  have hV : ∀ f ∈ π.1, f ∘ (cjG σ : GA K (Fin n) → GA K (Fin n)) ∈ (π.cj σ).1 := fun f hf => by
    rw [hc]; exact ⟨f, hf, rfl⟩
  let Θ : GA K (Fin n) →* GA K (Fin n) := (cjE σ : GA K (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hΘ : Function.Surjective Θ := (cjE σ : GA K (Fin n) ≃ₜ* GA K (Fin n)).surjective
  have h0 := (((I K n π).2 w).1 (π.parC w)).2 rfl
  have U := ((I K n (π.cj σ)).2 (cpE σ w)).1
  rcases tau_or σ w with t | t
  · rw [if_pos t]
    refine ((U _).1 (complexParam_transport_of_surjective Θ hΘ (fun g => ?_) hV h0)).symm
    show cjG σ (jC (cpE σ w) g) = _
    rw [galoisConj_complexPlaceIncl, t]; congr 1
  · rw [if_neg (by rw [t]; exact conj_ne_id)]
    refine ((U _).1 (Loc.complexParameter_conj Θ hΘ (fun g => ?_) hV h0)).symm
    show cjG σ (jC (cpE σ w) g) = _
    rw [galoisConj_complexPlaceIncl, t]; rfl
variable [IsTotallyComplex K]
theorem embeddingParam_galoisConj_embedding (I : T.LocInf) (π : Cusp K (Fin n)) (σ : K ≃+* K) (w : CP K) :
    (π.cj σ).parameterAtEmbedding (w.1.embedding.comp σ.toRingHom) = π.parameterAtEmbedding w.1.embedding := by
  have tc : ∀ a, tau σ w (coE (cpE σ w) a) = coE w (σ a) := (exists_tau σ w).choose_spec.2
  rw [embeddingParam_embedding₂ π w]
  rcases tau_or σ w with t | t
  · have e : w.1.embedding.comp σ.toRingHom = (cpE σ w).1.embedding := by
      ext a; have := tc a; rw [t] at this; exact this.symm
    rw [e, embeddingParam_embedding₂, complexParam_galoisConj I π σ w, if_pos t]
  · have e : w.1.embedding.comp σ.toRingHom = conjugate (cpE σ w).1.embedding := by
      ext a; have := tc a; rw [t] at this; exact this.symm
    rw [e, embeddingParam_conjugate₂, embeddingParam_embedding₂, complexParam_galoisConj I π σ w, if_neg (by rw [t]; exact conj_ne_id), negMultiset_negMultiset]
theorem embeddingParam_galoisConj (I : T.LocInf) (π : Cusp K (Fin n)) (σ : K ≃+* K) (ψ : K →+* ℂ) :
    (π.cj σ).parameterAtEmbedding (ψ.comp σ.toRingHom) = π.parameterAtEmbedding ψ := by
  rcases embedding_mk_eq ψ with e | e
  · have := embeddingParam_galoisConj_embedding I π σ (wOf ψ)
    rwa [show (wOf ψ).1.embedding = ψ from e] at this
  · have := embeddingParam_galoisConj_embedding I π σ (wOf ψ)
    rw [show (wOf ψ).1.embedding = conjugate ψ from e,
      show (conjugate ψ).comp σ.toRingHom = conjugate (ψ.comp σ.toRingHom) from rfl, embeddingParam_conjugate₂, embeddingParam_conjugate₂] at this
    rw [← negMultiset_negMultiset ((π.cj σ).parameterAtEmbedding _), this, negMultiset_negMultiset]
end BaseChangeAndInduction.Ar
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {K : Fld} [NumberField K] [IsTotallyComplex K]
theorem pE_comp_eq_of_cjI_eq (I : T.LocInf) (A : Isob K) (σ : K ≃+* K) (hA : cjI σ A = A) (ψ : K →+* ℂ) :
    pE A (ψ.comp σ.toRingHom) = pE A ψ := by
  conv_lhs => rw [← hA]
  unfold pE cjI
  rw [Multiset.bind_map]
  exact Multiset.bind_congr fun π _ => embeddingParam_galoisConj I π.f σ ψ
theorem pE_comp_pow_eq_of_cjI_eq (I : T.LocInf) (A : Isob K) (σ : K ≃+* K) (hA : cjI σ A = A) (ψ : K →+* ℂ) (j : ℕ) :
    pE A (ψ.comp (σ ^ j).toRingHom) = pE A ψ := by
  induction j with
  | zero => congr 1
  | succ j ih =>
    rw [show ψ.comp (σ ^ (j + 1)).toRingHom = (ψ.comp (σ ^ j).toRingHom).comp σ.toRingHom from
      RingHom.ext fun x => by simp [pow_succ], pE_comp_eq_of_cjI_eq I A σ hA, ih]
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem pow_res (C : CycExt k k' d s σ η) (m : ℕ) (a : k') : (((σ ^ m) a : k') : Qb) = (s ^ m) (a : Qb) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((σ ^ m) (σ a) : k') : Qb) = (s ^ m * s) (a : Qb)
    rw [ih, AlgEquiv.mul_apply, C.res]
theorem dvd_of_pow (C : CycExt k k' d s σ η) (m : ℕ) (h : σ ^ m = 1) : d ∣ m := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  have h1 : ξ (⟨s, C.mem⟩ ^ m) = 1 := (hξ _).2 (by
    show s ^ m ∈ k'.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := pow_res C m ⟨x, hx⟩
    rw [h] at this; exact this.symm)
  rw [map_pow, hs, ← ofAdd_nsmul, ofAdd_eq_one, nsmul_one] at h1
  exact (ZMod.natCast_eq_zero_iff m d).1 (by exact_mod_cast h1)
theorem eta_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (x) : η.χ x ^ d = 1 := by
  have : NeZero d := ⟨hd.ne_zero⟩
  obtain ⟨χ, hχ, ha⟩ := C.eta
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hχ g).2 hg
  refine IsArt.pow hc ha d (fun g => ?_) x
  rw [← map_pow]
  refine (hχ _).2 ((hξ _).1 ?_)
  rw [map_pow]
  have := pow_card_eq_one (x := ξ g)
  rwa [show Fintype.card (Multiplicative (ZMod d)) = d by simp] at this
theorem co_eta (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) (w : CP k) (y : ℂˣ) : ((η.pow j).co w y : ℂ) = 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) hd.pos
  have u0 : u ≠ 0 := fun h => y.ne_zero (by rw [← hu, h, zero_pow hd.ne_zero])
  have e1 : η.co w y = 1 := by
    rw [show y = Units.mk0 u u0 ^ d from Units.ext (by simp [hu]), map_pow]
    exact eta_pow C hd _
  have e2 : (η.pow j).co w y = η.co w y ^ (j : ℤ) := by simp [Hecke.co, Hecke.pow]
  rw [e2, e1, one_zpow]; rfl
theorem unitary_cyclicChar_pow (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) : (η.pow j).cusp.Unitary := by
  refine (Hecke.unitary_iff _).2 fun x => ?_
  have h1 : ‖(η.χ x : ℂ)‖ = 1 := by
    have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (eta_pow C hd x)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne_zero).1 this
  show ‖((η.χ ^ (j : ℤ)) x : ℂ)‖ = 1
  simp [h1]
theorem pC_map_add (A B : Isob k) (w : CP k) : complexPlaceParameters (A + B) w = complexPlaceParameters A w + complexPlaceParameters B w := by simp [complexPlaceParameters, Multiset.add_bind]
theorem pC_twI_pow_eq (I : T.LocInf) (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) (A : Isob k) (w : CP k) :
    complexPlaceParameters (twI (η.pow j) A) w = complexPlaceParameters A w := by
  unfold complexPlaceParameters twI
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun π _ => ?_
  show (π.f.tw (η.pow j)).parC w = π.f.parC w
  rw [((I k _ π.f).2 w).2.2.1 (η.pow j) 0 0 fun y => by rw [hecke_det_complexInclusion, co_eta C hd]; simp [chC]]
  simp
theorem pC_orbT_eq_nsmul (I : T.LocInf) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k) (w : CP k) :
    complexPlaceParameters (twistOrbitSum η d A) w = d • complexPlaceParameters A w := by
  unfold twistOrbitSum
  have key : ∀ m, complexPlaceParameters (∑ j ∈ Finset.range m, twI (η.pow j) A) w = m • complexPlaceParameters A w := fun m => by
    induction m with
    | zero => simp [complexPlaceParameters]
    | succ m ih => rw [Finset.sum_range_succ, pC_map_add, ih, pC_twI_pow_eq I C hd m A w, succ_nsmul]
  exact key d
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem inf_ind (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField k] (h : k ≤ k')
    {A' : Isob k'} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (hW : IsWeakAutomorphicInduction h A' A) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter A' φ' := by
  let _ := (incl h).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have hw := pPart_qPart_eq_of_isWeakInduction₂ h LG gl FE G MS uA' uA hW (wOf φ)
  simp only [isobaricInfChar_eq_pPart]
  rw [← isobaricInfChar_eq_pPart, isobaricInfChar_eq_ite A φ]
  split_ifs with e
  · have e' : φ = (wOf φ).1.embedding := e
    rw [show (⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩ : CP k) = wOf φ from rfl, ← hw.1, ParameterSumOverPlace, pPart_sum₂]
    conv_rhs => rw [e']
    exact (sum_ext h (fun X => pz X) A' (wOf φ)).symm
  · have e' : φ = conjugate (wOf φ).1.embedding := by
      rcases embedding_mk_eq φ with e1 | e1
      · exact absurd e1.symm e
      · rw [show (wOf φ).1.embedding = conjugate φ from e1]; exact (ComplexEmbedding.involutive_conjugate k φ).symm
    rw [show (⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩ : CP k) = wOf φ from rfl, ← hw.2, ParameterSumOverPlace, qPart_sum₂,
      ← sum_ext h (fun X => antiholomorphicExponents X) A' (wOf φ)]
    refine Finset.sum_nbij' conjugate conjugate (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ => ComplexEmbedding.involutive_conjugate k' a) (fun a _ => ComplexEmbedding.involutive_conjugate k' a)
      (fun a _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; exact e'.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; nth_rewrite 1 [e']; exact ComplexEmbedding.involutive_conjugate k _
    · simp only [isobaricEmbeddingParam_conjugate, pPart_negWeight]
end BaseChangeAndInduction.Ar
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct Ar
theorem infChar_eq_sum_of_isWeakInduction (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : Cyc fun k k' _ _ _ _ _ _ C =>
    IsCMField k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → IsWeakAutomorphicInduction C.le A' A → ∀ φ,
      isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ), isobaricInfinitesimalCharacter A' φ' :=
  fun _ _ _ _ _ _ _ _ C _ _ _ _ uA uA' hW φ => inf_ind LG gl FE G MS C.le uA' uA hW φ
end BaseChangeAndInduction
end
end

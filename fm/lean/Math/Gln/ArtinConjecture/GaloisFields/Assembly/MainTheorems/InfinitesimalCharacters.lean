import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.ArchimedeanWeilWeights
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.CapelliOperators

set_option autoImplicit false
open NumberField NumberField.InfinitePlace Matrix AutomorphicRepresentation
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.InducedSatakeParameters

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ex_e (τ : K →+* ℂ) : Nonempty ((InfinitePlace.mk τ).Completion ≃+* ℝ) ∨
    ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : K, e (algebraMap K _ y) = τ y := by
  by_cases h : (InfinitePlace.mk τ).IsReal
  · exact .inl ⟨Completion.ringEquivRealOfIsReal h⟩
  · obtain ⟨e0, he0⟩ := RamanujanSelberg.exists_adelicModelComparison K 1
    obtain ⟨E, cE, hE, -⟩ := ArchimedeanWeilGroup.ArchStandardModuleDictionary.ex_co he0 τ h
    exact .inr ⟨E, cE, hE⟩

theorem not_real {τ : K →+* ℂ} (h : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) : False := by
  have h' : (InfinitePlace.mk τ).IsComplex := not_isReal_iff_isComplex.1 fun r => h (isReal_mk_iff.1 r)
  exact RamanujanSelberg.AdelicModelIsomorphism.no_real_complex e (Completion.ringEquivComplexOfIsComplex h')

def InfAll (π : AutomorphicRepresentation.Rep K n) (τ : K →+* ℂ) (L : Multiset ℂ) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, π.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ e) L) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ y : K, e (algebraMap K _ y) = τ y) →
    π.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ e) L

theorem multiset_eq {L L' : Multiset ℂ} (h : ∀ u : ℂ, (L.map (u + ·)).prod = (L'.map (u + ·)).prod) : L = L' := by
  have e : ∀ M : Multiset ℂ, ∀ u : ℂ,
      (((M.map (- ·)).map fun a => Polynomial.X - Polynomial.C a).prod).eval u = (M.map (u + ·)).prod := fun M u => by
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have p : ((L.map (- ·)).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((L'.map (- ·)).map fun a => Polynomial.X - Polynomial.C a).prod := Polynomial.funext fun u => by
    rw [e, e, h]
  have r := congrArg Polynomial.roots p
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at r
  exact Multiset.map_injective neg_injective r

theorem infAll_unique {π : AutomorphicRepresentation.Rep K n} (hW : π.W = ⊥) {f : AutomorphicRepresentation.AdelicFunction K n} (hf : f ∈ π.V) (h0 : f ≠ 0) {τ : K →+* ℂ}
    {L L' : Multiset ℂ} (h : InfAll π τ L) (h' : InfAll π τ L') : L = L' := by
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G K n), π.InfAt j L → π.InfAt j L' → L = L' := by
    intro 𝕜 _ j a a'
    refine multiset_eq fun u => ?_
    have x := a u f hf
    have y := a' u f hf
    rw [hW, Submodule.mem_bot, sub_eq_zero] at x y
    exact smul_left_injective ℂ h0 (x.symm.trans y)
  rcases ex_e τ with ⟨⟨e⟩⟩ | ⟨e, ce, he⟩
  · exact key _ (h.1 e) (h'.1 e)
  · exact key _ (h.2 e ce he) (h'.2 e ce he)

theorem aut_smooth {φ : AutomorphicRepresentation.AdelicFunction K n} (hφ : AutomorphicRepresentation.IsAut φ) (w : InfinitePlace K) :
    (∀ e : w.Completion ≃+* ℝ, RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ) ∧
    ∀ e : w.Completion ≃+* ℂ, Continuous e → RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ := by
  obtain ⟨e0, he0⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA⟩ := AutomorphicRepComparison.e0 K n e0 he0
  let φ' : AutomorphicRepComparison.Fa K n := fun x => φ (e0.symm x)
  have e' : φ' ∘ e0 = φ := funext fun g => congrArg φ (e0.symm_apply_apply g)
  have sm : RankinSelbergTheory.Sm φ' := ((AutomorphicRepComparison.e1 AutomorphicRepComparison.e0 K n e0 he0 φ').2.1.1 (by rw [e']; exact hφ)).1.sm
  have gd := (hA fun _ _ j => AutomorphicRepComparison.CapelliOperators.Good j).2 AutomorphicRepComparison.CapelliOperators.good w
  have hs : Function.Surjective e0.toMulEquiv.toMonoidHom := e0.surjective
  refine ⟨fun e => ?_, fun e ce => ?_⟩
  · have := (RamanujanSelberg.AdelicModelIsomorphism.smooth_nat (ε := e0.toMulEquiv.toMonoidHom) (j := RamanujanSelberg.infinitePlaceEmbedding w e) hs φ').2 ((gd.1 e).sa φ' sm)
    exact e' ▸ this
  · have := (RamanujanSelberg.AdelicModelIsomorphism.smooth_nat (ε := e0.toMulEquiv.toMonoidHom) (j := RamanujanSelberg.infinitePlaceEmbedding w e) hs φ').2 ((gd.2 e ce).sa φ' sm)
    exact e' ▸ this

theorem infAll_form {π : AutomorphicRepresentation.Rep K n} (hW : π.W = ⊥) {f : AutomorphicRepresentation.AdelicFunction K n} (hf : f ∈ π.V) {τ : K →+* ℂ} {L : Multiset ℂ}
    (hL : L.card = n) (h : InfAll π τ L) : RamanujanSelberg.HasInfinitesimalCharacter τ f L := by
  have s := aut_smooth (π.aut f hf) (InfinitePlace.mk τ)
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G K n), π.InfAt j L →
      ∀ u g, RamanujanSelberg.capelli j u f g = (L.map (u + ·)).prod * f g := by
    intro 𝕜 _ j a u g
    have x := a u f hf
    rw [hW, Submodule.mem_bot, sub_eq_zero] at x
    exact congrFun x g
  exact ⟨fun e => ⟨hL, s.1 e, key _ (h.1 e)⟩, fun e ce he => ⟨hL, s.2 e ce, key _ (h.2 e ce he)⟩⟩

theorem wts_map_eq_map_add_half (l : Fin n → ℤ) (u : Fin n → ℂ) :
    archimedeanWeights (Finset.univ.val.map fun a => (l a, u a)) = Finset.univ.val.map fun i => u i + (l i : ℂ) / 2 := by
  simp [archimedeanWeights, Multiset.map_map, Function.comp_def]

theorem rec_has (hI : AutomorphicRepresentation.InfLink) {π : AutomorphicRepresentation.Rep K n} {τ : K →+* ℂ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
    (h : π.RecAt τ a) : ∃ P, Has a P ∧ (archimedeanWeights P).card = n ∧ InfAll π τ (archimedeanWeights P) := by
  have key : ∀ {b l u}, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u → ∃ P, Has a P ∧ (archimedeanWeights P).card = n ∧ InfAll π τ (archimedeanWeights P) := by
    intro b l u hW
    refine ⟨_, has_of_wt hW, by simp [archimedeanWeights], ?_⟩
    rw [wts_map_eq_map_add_half]
    exact hI K n π τ a b l u h hW
  rcases ex_e τ with ⟨⟨e⟩⟩ | ⟨e, ce, he⟩
  · obtain ⟨b, l, u, -, -, -, hW, -⟩ := h.1 e
    exact key hW
  · obtain ⟨b, l, u, hW, -⟩ := h.2 e ce he
    exact key hW

theorem complexCharacter_conj₄ (l : ℤ) (u : ℂ) {x : ℂ} (h : x ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (starRingEnd ℂ x) = ArchimedeanLanglandsParameter.complexQuasiCharacter (-l) u x := by
  have : (‖x‖ : ℂ) ≠ 0 := by simpa using h
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Complex.norm_conj, _root_.zpow_neg, ← _root_.inv_zpow]
  congr 2
  rw [inv_div, div_eq_div_iff this h, mul_comm, Complex.mul_conj', _root_.sq]

theorem comp_cj_mem_prin_neg {l : Fin n → ℤ} {u : Fin n → ℂ} {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a)) :
    (fun g => f (RamanujanSelberg.cj n g)) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (-l a) (u a) :=
  AutomorphicRepresentationsGL.Loc.mem_prin_congr (fun i x hx => complexCharacter_conj₄ _ _ hx) (AutomorphicRepresentationsGL.Loc.comp_cjG_mem_prin hf)

theorem receives_conj (π : AutomorphicRepresentation.Rep K n) (v : InfinitePlace K) (E : v.Completion ≃+* ℂ) (l : Fin n → ℤ) (u : Fin n → ℂ)
    (h : π.Receives (RamanujanSelberg.infinitePlaceEmbedding v E) (ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a))) :
    π.Receives (RamanujanSelberg.infinitePlaceEmbedding v (E.trans starRingAut)) (ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (-l a) (u a)) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨hU, H2⟩ := AutomorphicRepComparison.e2 AutomorphicRepComparison.e0 K n e he
  obtain ⟨W, hw⟩ := hU π.W
  obtain ⟨V, hv⟩ := hU π.V
  have rc := (H2 W V).2.2 π hw hv
  refine (rc.2.1 ℂ _ _).2 ?_
  have h' := (rc.2.1 ℂ _ _).1 h
  have ej : e.toMulEquiv.toMonoidHom.comp (RamanujanSelberg.infinitePlaceEmbedding v (E.trans starRingAut)) =
      (e.toMulEquiv.toMonoidHom.comp (RamanujanSelberg.infinitePlaceEmbedding v E)).comp (RamanujanSelberg.cj n) :=
    MonoidHom.ext fun g => congrArg e (RamanujanSelberg.AdelicModelIsomorphism.jInf_conj v E g)
  rw [ej]
  rw [(ArchimedeanWeilGroup.local_dictionary.1 ℂ n _).1] at h' ⊢
  refine ArchimedeanWeilGroup.ArchStandardModuleDictionary.receives_comp_conj _ (fun f hf => ?_) (fun f hf => ?_) h'
  · have := comp_cj_mem_prin_neg (l := fun a => -l a) (u := u) hf
    simp only [neg_neg] at this
    exact this
  · exact comp_cj_mem_prin_neg (l := l) (u := u) hf

theorem infinitesimalCharacter_conjugate (hI : AutomorphicRepresentation.InfLink) {π : AutomorphicRepresentation.Rep K n} {t : K →+* ℂ} (ht : ¬ ArchimedeanWeilGroup.IsRealEmbedding t)
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W t) (Fin n → ℂ)} (h : π.RecAt t a) {P : Multiset (ℤ × ℂ)} (hP : Has a P) :
    InfAll π (ComplexEmbedding.conjugate t) (archimedeanWeights (cjP P)) := by
  have ht' : ¬ ArchimedeanWeilGroup.IsRealEmbedding (ComplexEmbedding.conjugate t) := fun r => ht (ComplexEmbedding.isReal_conjugate_iff.1 r)
  have q : InfinitePlace.mk (ComplexEmbedding.conjugate t) = InfinitePlace.mk t := mk_conjugate_eq t
  rcases ex_e t with ⟨⟨e⟩⟩ | ⟨e, ce, he⟩
  · exact (not_real ht e).elim
  obtain ⟨b, l, u, hW, hR⟩ := h.2 e ce he
  obtain rfl := has_unique hP (has_of_wt hW)
  have mem : ∀ x : ArchimedeanLanglandsParameter.W (ComplexEmbedding.conjugate t), ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit * x.1 * ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit⁻¹ ∈ ArchimedeanLanglandsParameter.W t := fun x => by
    obtain ⟨z, hz, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC (ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding ht' x)
    rw [hz, ArchimedeanWeilGroup.WeilGroupStructure.j_mul, mul_inv_cancel_right]
    exact ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup t _
  let c : ArchimedeanLanglandsParameter.W (ComplexEmbedding.conjugate t) →* ArchimedeanLanglandsParameter.W t :=
    { toFun := fun x => ⟨_, mem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hW' : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (a.comp c) b (fun i => -l i) u := by
    refine ⟨fun x z i hx => ?_, hW.2⟩
    obtain ⟨w, hw, -⟩ := ArchimedeanWeilGroup.WeilGroupStructure.exists_eq_complexUnitToQuat_of_inC (ArchimedeanWeilGroup.WeilGroupStructure.inC_of_not_isRealEmbedding ht' x)
    have hwz : (w : ℂ) = z := by
      have := (congrArg (fun q : (Quaternion ℝ)ˣ => q.val) hw).symm.trans hx
      exact Complex.ext (congrArg QuaternionAlgebra.re this) (congrArg QuaternionAlgebra.imI this)
    have e1 : (c x).1 = ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (star w) := by
      show ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit * x.1 * ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit⁻¹ = _
      rw [hw, ArchimedeanWeilGroup.WeilGroupStructure.j_mul, mul_inv_cancel_right]
    show a (c x) (b i) = _
    rw [hW.1 (c x) (starRingEnd ℂ (w : ℂ)) i (by rw [e1]; rfl), complexCharacter_conj₄ _ _ w.ne_zero, hwz]
  have key : ∀ v (_ : v = InfinitePlace.mk t) (E : v.Completion ≃+* ℂ), Continuous E →
      (∀ y : K, E (algebraMap K _ y) = starRingEnd ℂ (t y)) →
      π.Receives (RamanujanSelberg.infinitePlaceEmbedding v E) (ArchimedeanLanglandsParameter.principalSeries fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter (-l i) (u i)) := by
    rintro v rfl E cE hE
    have : E = e.trans starRingAut := RamanujanSelberg.AdelicModelIsomorphism.complex_unique _ _ _ cE (Complex.continuous_conj.comp ce) fun y => by
      rw [hE]; exact congrArg (starRingEnd ℂ) (he y).symm
    rw [this]
    exact receives_conj π _ e l u hR
  have hRec : π.RecAt (ComplexEmbedding.conjugate t) (a.comp c) :=
    ⟨fun e' => (not_real ht' e').elim, fun e' ce' he' => ⟨b, _, u, hW', key _ q e' ce' fun y => he' y⟩⟩
  have e2 : cjP (Finset.univ.val.map fun i => (l i, u i)) = Finset.univ.val.map fun i => (-l i, u i) := by
    simp [cjP, Multiset.map_map, Function.comp_def]
  rw [e2, wts_map_eq_map_add_half]
  exact hI K n π _ _ b _ u hRec hW'

end ArtinGaloisProofs.InducedSatakeParameters

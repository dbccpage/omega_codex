import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.ComplexWeilWeights
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Complex ArtinSoluble ArtinSoluble.Z ArtinGalois ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂

def emb (π : Form) (g : GQ) : π.K →+* ℂ := Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π.K Qb))

variable {π : Form}

theorem emb_apply (g : GQ) (x : π.K) : emb π g x = Qb.toC (g (x : Qb)) := rfl

theorem emb_conj (g : GQ) : emb π (Qb.conj * g) = ComplexEmbedding.conjugate (emb π g) := by
  ext x; exact Qb.toComplex_conj _

theorem emb_eq {g h : GQ} : emb π g = emb π h ↔ g⁻¹ * h ∈ π.G := by
  rw [Form.G, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro e x hx
    have h1 : g x = h x := Qb.toC.injective (RingHom.congr_fun e ⟨x, hx⟩)
    show g⁻¹ (h x) = x
    rw [← h1]; exact g.symm_apply_apply x
  · intro e
    ext x
    have h1 : g⁻¹ (h (x : Qb)) = x := e x x.2
    rw [emb_apply, emb_apply]
    congr 1
    conv_lhs => rw [← h1]
    exact g.apply_symm_apply _

set_option synthInstance.maxHeartbeats 200000 in
theorem emb_surj (τ : π.K →+* ℂ) : ∃ g, emb π g = τ := by
  let : Algebra π.K ℂ := τ.toAlgebra
  let f : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[π.K] ℂ).toRingHom
  have hf : ∀ x : π.K, f (x : Qb) = τ x := fun x => (IsAlgClosed.lift : Qb →ₐ[π.K] ℂ).commutes x
  let : Algebra Qb ℂ := Qb.toC.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (eq_ratCast _ q).trans (map_ratCast Qb.toC q).symm
  let e := Normal.algHomEquivAut (F := ℚ) (E := Qb) (K₁ := ℂ)
  refine ⟨e f.toRatAlgHom, RingHom.ext fun x => ?_⟩
  rw [← hf]
  exact AlgHom.congr_fun (e.symm_apply_apply f.toRatAlgHom) (x : Qb)

theorem not_real (hT : ArtinGalois.ZZ.IsOverTotallyComplexField π) (g : GQ) : ¬ ComplexEmbedding.IsReal (emb π g) := by
  intro h
  have := emb_eq.1 ((emb_conj g).trans (ComplexEmbedding.isReal_iff.1 h)).symm
  exact hT g⁻¹ (by simpa [mul_assoc] using this)

def epsilonOfWeights (P Q : Finset ℤ) : ℂ := (∏ k ∈ P, I ^ k) * ∏ k ∈ Q, I ^ (-k)
def invGammaFactorProd (P : Finset ℤ) (s : ℂ) : ℂ := ∏ k ∈ P, (Gammaℂ (s + k))⁻¹
def invDualGammaFactorProd (Q : Finset ℤ) (s : ℂ) : ℂ := ∏ k ∈ Q, (Gammaℂ (1 - s - k))⁻¹

theorem prod_of_map {α β : Type} [Fintype α] [CommMonoid β] {k : α → ℤ} {P : Finset ℤ}
    (h : Finset.univ.val.map k = P.val) (f : ℤ → β) : ∏ i, f (k i) = ∏ i ∈ P, f i := by
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod, ← h, Multiset.map_map]; rfl

theorem core {F : Type} [Field F] [NumberField F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
    {a' : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ}
    {u : Fin n → ℂ} (hd : Diag a b l u) (e : a'.Equiv a.dual) (x : ℂ) {P Q : Finset ℤ} {k k' : Fin n → ℤ}
    (hk : Finset.univ.val.map k = P.val) (hk' : Finset.univ.val.map k' = Q.val)
    (hl : ∀ i, |l i| = k i - k' i) (hu : ∀ i, u i = ((k i : ℂ) + k' i) / 2 - x) :
    CompletedLFunctionResults.archimedeanEpsilon a False 1 0 = epsilonOfWeights P Q ∧ (∀ s, CompletedLFunctionResults.archimedeanEpsilon a False 1 s = epsilonOfWeights P Q) ∧
    (∀ s, CompletedLFunctionResults.ArchLocalLFactorInv a False (s + x) = invGammaFactorProd P s) ∧ ∀ s, CompletedLFunctionResults.ArchLocalLFactorInv a' False (1 - (s + x)) = invDualGammaFactorProd Q s := by
  have he : ∀ s, CompletedLFunctionResults.archimedeanEpsilon a False 1 s = epsilonOfWeights P Q := fun s => by
    rw [archimedean_epsilon_one hd, epsilonOfWeights, ← prod_of_map hk, ← prod_of_map hk', ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hl, ← zpow_add₀ I_ne_zero]; rfl
  refine ⟨he 0, he, fun s => ?_, fun s => ?_⟩
  · rw [archLocalLFactorInv_eq_prod_inv_GammaComplex hd, invGammaFactorProd, ← prod_of_map hk]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    rw [hl, hu]; push_cast; ring
  · rw [archLocalLFactorInv_eq_prod_inv_GammaComplex (dual_diag hd e), invDualGammaFactorProd, ← prod_of_map hk']
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    rw [abs_neg, hl, hu]; push_cast; ring

theorem exists_lift {n : ℕ} {x : ℂ} {P : Finset ℤ} {p : Fin n → ℂ}
    (h : Finset.univ.val.map p = P.val.map fun k : ℤ => (k : ℂ) - x) :
    ∃ k : Fin n → ℤ, (∀ i, p i = k i - x) ∧ (∀ i, k i ∈ P) ∧ Finset.univ.val.map k = P.val := by
  have : ∀ i, ∃ k ∈ P, p i = (k : ℂ) - x := fun i => by
    have hi : p i ∈ Finset.univ.val.map p := Multiset.mem_map_of_mem p (Finset.mem_univ i)
    rw [h] at hi
    obtain ⟨k, hk, e⟩ := Multiset.mem_map.1 hi
    exact ⟨k, hk, e.symm⟩
  choose k hk hp using this
  refine ⟨k, hp, hk, Multiset.map_injective (f := fun k : ℤ => (k : ℂ) - x)
    (fun a b hab => by exact_mod_cast sub_left_injective hab) ?_⟩
  rw [Multiset.map_map, ← h]
  exact Multiset.map_congr rfl fun i _ => (hp i).symm

theorem same_pairs {F : Type} [Field F] [NumberField F] {τ : F →+* ℂ} {n : ℕ}
    {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)} {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l₀ : Fin n → ℤ}
    {u₀ : Fin n → ℂ} (hd : Diag a b l₀ u₀) {l : Fin n → ℤ} {u : Fin n → ℂ}
    (h : ∀ l' u', Module.finrank ℂ (CompletedLFunctionResults.wt a l' u') = {i | l i = l' ∧ u i = u'}.ncard) :
    Finset.univ.val.map (fun i => (l₀ i, u₀ i)) = Finset.univ.val.map fun i => (l i, u i) := by
  refine Multiset.ext.2 fun p => ?_
  have := (finrank_wt hd p.1 p.2).symm.trans (h p.1 p.2)
  simp only [Set.ncard_eq_toFinset_card'] at this
  rw [Multiset.count_map, Multiset.count_map]
  refine Eq.trans ?_ (this.trans ?_) <;>
  · rw [← Finset.filter_val, ← Finset.card_def]
    congr 1
    ext i
    simp [Prod.ext_iff, eq_comm]

theorem map_pair {n : ℕ} {β : Type} {l₀ l : Fin n → ℤ} {u₀ u : Fin n → ℂ}
    (h : Finset.univ.val.map (fun i => (l₀ i, u₀ i)) = Finset.univ.val.map fun i => (l i, u i)) (f : ℤ → ℂ → β) :
    Finset.univ.val.map (fun i => f (l₀ i) (u₀ i)) = Finset.univ.val.map fun i => f (l i) (u i) := by
  simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map fun p => f p.1 p.2) h

theorem exists_equiv {F : Type} [Field F] [NumberField F] {τ : F →+* ℂ} (hτ : ¬ ComplexEmbedding.IsReal τ) :
    ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y := by
  have hw : (InfinitePlace.mk τ).IsComplex := InfinitePlace.isComplex_mk_iff.2 hτ
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  have hc : Continuous e := (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous
  have he : ∀ y : F, e (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y := fun y =>
    (InfinitePlace.Completion.extensionEmbedding_coe _ _).trans (congrArg _ rfl)
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · exact ⟨e, hc, fun y => by rw [he, h]⟩
  · refine ⟨e.trans (starRingAut : ℂ ≃+* ℂ), continuous_star.comp hc, fun y => ?_⟩
    show star (e _) = τ y
    rw [he, h, ComplexEmbedding.conjugate_coe_eq]; exact star_star _

variable {r : LocalCorrespondence.Rec} {ρ : AutomorphicRepresentation.Rep π.K π.f.n} {φ χ : AutomorphicRepresentation.Fam π.K π.f.n}

theorem place_factors (hR : ArtinGalois.ZZ.IsRepOf r π ρ φ) (hχ : ∀ τ, Nonempty ((χ.inf τ).Equiv (φ.inf τ).dual))
    {Φ : Set GQ} (hΦ : π.Critical Φ) (hty : IsType π.G Φ) (hT : ArtinGalois.ZZ.IsOverTotallyComplexField π) (g : GQ) (hg : g ∈ Φ)
    (τ : π.K →+* ℂ) (hτ : τ = emb π g ∨ τ = ComplexEmbedding.conjugate (emb π g)) :
    (∀ s, CompletedLFunctionResults.archimedeanEpsilon (φ.inf τ) False 1 s = epsilonOfWeights (π.wt g) (π.wt (Qb.conj * g))) ∧
    (∀ s, CompletedLFunctionResults.ArchLocalLFactorInv (φ.inf τ) False (s + π.x) = invGammaFactorProd (π.wt g) s) ∧
    ∀ s, CompletedLFunctionResults.ArchLocalLFactorInv (χ.inf τ) False (1 - (s + π.x)) = invDualGammaFactorProd (π.wt (Qb.conj * g)) s := by
  have hc : Qb.conj * g ∉ Φ := (hty.1 g).1 hg
  have hpos : ∀ k ∈ π.wt g, 1 ≤ k := fun k hk => (hΦ g k hk).2 hg
  have hneg : ∀ k ∈ π.wt (Qb.conj * g), k ≤ 0 := fun k hk => by
    by_contra h; exact hc ((hΦ _ k hk).1 (by omega))
  have hτr : ¬ ComplexEmbedding.IsReal τ := by
    rcases hτ with rfl | rfl
    · exact not_real hT g
    · rw [← emb_conj]; exact not_real hT _
  obtain ⟨e₀, hec, hey⟩ := exists_equiv hτr
  obtain ⟨b, l₀, u₀, hW, -⟩ := (hR.par.2 τ).2 e₀ hec hey
  have hd : Diag (φ.inf τ) b l₀ u₀ := hW.1
  obtain ⟨e⟩ := hχ τ
  obtain ⟨l, u, hcnt, hp, hq⟩ := hR.inf τ
  have hm := same_pairs hd hcnt
  rw [← map_pair hm (fun l u => u + (l : ℂ) / 2)] at hp
  rw [← map_pair hm (fun l u => u - (l : ℂ) / 2)] at hq
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_lift hp
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_lift hq
  have hu : ∀ i, u₀ i = ((p i : ℂ) + q i) / 2 - π.x := fun i => by linear_combination (hp1 i + hq1 i) / 2
  have hl : ∀ i, l₀ i = p i - q i := fun i => by
    have : (l₀ i : ℂ) = ((p i - q i : ℤ) : ℂ) := by push_cast; linear_combination hp1 i - hq1 i
    exact_mod_cast this
  have w1 : π.weights (emb π g) = π.wt g := rfl
  have w2 : π.weights (ComplexEmbedding.conjugate (emb π g)) = π.wt (Qb.conj * g) := by rw [← emb_conj]; rfl
  have cc : ∀ σ : π.K →+* ℂ, (starRingEnd ℂ).comp σ = ComplexEmbedding.conjugate σ := fun σ => RingHom.ext fun _ => rfl
  simp only [cc] at hq2 hq3
  rcases hτ with rfl | rfl
  · rw [w1] at hp2 hp3; rw [w2] at hq2 hq3
    exact (core hd e π.x hp3 hq3 (fun i => by
      have := hpos _ (hp2 i); have := hneg _ (hq2 i); rw [hl, abs_of_nonneg (by omega)]) hu).2
  · rw [w2] at hp2 hp3
    rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (emb π g)) = emb π g from
      star_star (emb π g), w1] at hq2 hq3
    exact (core hd e π.x hq3 hp3 (fun i => by
      have := hpos _ (hq2 i); have := hneg _ (hp2 i); rw [hl, abs_of_nonpos (by omega), neg_sub])
      fun i => by rw [hu]; ring).2

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂

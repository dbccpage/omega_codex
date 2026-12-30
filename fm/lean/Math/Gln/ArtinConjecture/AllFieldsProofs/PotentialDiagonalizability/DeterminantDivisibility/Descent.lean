import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantDivisibilityDescent
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_lies {𝒦 E : PadicCoeffField p} (hs : Splits 𝒦 E) (σ : Sg E) : ∃ τ : SgK 𝒦 E, Lies σ τ := by
  let s : Qp p →ₐ[ℚ_[p]] Qp p := σ.liftNormal (Qp p)
  let e : Qp p ≃ₐ[ℚ_[p]] Qp p := AlgEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s)
  let t : 𝒦 →ₐ[ℚ_[p]] Qp p := (e.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp 𝒦.val
  have ht : ∀ b : 𝒦, t b ∈ E := hs t
  let τ : SgK 𝒦 E := t.codRestrict E.toSubalgebra ht
  refine ⟨τ, fun b => ?_⟩
  have h1 : s ((τ b : E) : Qp p) = σ (τ b) := by
    have := σ.liftNormal_commutes (Qp p) (τ b)
    simpa using this
  rw [← h1]
  change e (e.symm (b : Qp p)) = (b : Qp p)
  exact e.apply_symm_apply _

theorem unit_of_th {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X' : PadicHodge.XiGeneratorFamily E) (r : IntegersTensorAinf E) (K : ℕ)
    (hd : r ∣ ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) ^ K) (h : ∀ σ : Sg E, PadicHodge.O.thS σ r ≠ 0) : IsUnit r :=
  PadicHodge.unit_of_dvd_prod X'.ξ _ (PadicHodge.one_tmul_xi_mem_nonZeroDivisors PadicHodge.fl1) X'.prod r K hd fun σ c hc => by
    have h1 := (PadicHodge.O.X_ker X' σ _).2 hc
    rw [map_mul] at h1
    exact (PadicHodge.O.X_ker X' σ c).1 ((mul_eq_zero.1 h1).resolve_left (h σ))

theorem prod_dvd_pow {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X' : PadicHodge.XiGeneratorFamily E) (L : List (Sg E)) :
    (L.map X'.ξ).prod ∣ ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) ^ L.length := by
  induction L with
  | nil => simp
  | cons σ L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_dvd_mul ((Finset.dvd_prod_of_mem X'.ξ (Finset.mem_univ σ)).trans X'.prod.dvd) ih

theorem div_list {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData 𝒦 E)
    (X' : PadicHodge.XiGeneratorFamily E) (hs : Splits 𝒦 E) (Sa : Subalgebra (OE E) (IntegersTensorAinf E))
    (hSa : ∀ r, r ∈ Sa ↔ r ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) :
    ∀ (k : ℕ) (L : List (Sg E)), L.length = k → ∀ r ∈ Sa, r ∣ (L.map X'.ξ).prod →
      ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ Sa ∧ r * c = (∏ τ, X.ξ τ) ^ M := by
  have unitCase : ∀ r ∈ Sa, IsUnit r → ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ Sa ∧ r * c = (∏ τ, X.ξ τ) ^ M := by
    intro r hr hu
    obtain ⟨r', hr', e⟩ := X.unitS r ((hSa r).1 hr) fun ψ => hu.map (PadicHodge.red ψ)
    exact ⟨0, r', (hSa r').2 hr', by rw [e, pow_zero]⟩
  intro k
  induction k with
  | zero =>
    intro L hL r hr hd
    rw [List.length_eq_zero_iff.1 hL] at hd
    exact unitCase r hr (isUnit_of_dvd_one (by simpa using hd))
  | succ k ih =>
    intro L hL r hr hd
    by_cases h : ∀ σ : Sg E, PadicHodge.O.thS σ r ≠ 0
    · exact unitCase r hr (unit_of_th X' r L.length (hd.trans (prod_dvd_pow X' L)) h)
    push Not at h
    obtain ⟨σ, hσ⟩ := h
    obtain ⟨τ, hτ⟩ := exists_lies hs σ
    obtain ⟨h0, hk⟩ := X.ker σ τ (PadicHodge.O.thS σ) hτ (PadicHodge.O.isTheta_thetaEmbedding σ)
    obtain ⟨s, hs', rfl⟩ := hk r ((hSa r).1 hr) hσ
    have hmem : σ ∈ L := by
      have h2 : PadicHodge.O.thS σ (L.map X'.ξ).prod = 0 := (PadicHodge.O.X_ker X' σ _).2 (((PadicHodge.O.X_ker X' σ _).1 hσ).trans hd)
      rw [map_list_prod, List.prod_eq_zero_iff, List.map_map] at h2
      obtain ⟨σ'', hm, e⟩ := List.mem_map.1 h2
      rwa [PadicHodge.O.ker_sep (PadicHodge.O.X_ker X') σ σ'' e]
    obtain ⟨t, ht⟩ := (PadicHodge.O.X_ker X' σ _).1 h0
    have hperm : (L.map X'.ξ).prod = X'.ξ σ * ((L.erase σ).map X'.ξ).prod := by
      rw [((List.perm_cons_erase hmem).map X'.ξ).prod_eq, List.map_cons, List.prod_cons]
    have hd' : s ∣ ((L.erase σ).map X'.ξ).prod := by
      obtain ⟨c, hc⟩ := hd
      rw [hperm, ht] at hc
      have e2 : ((L.erase σ).map X'.ξ).prod = t * (s * c) :=
        sub_eq_zero.1 (PadicHodge.O.eq_zero_of_xi_mul_eq_zero X' σ _ (by rw [mul_sub, hc]; ring))
      exact ⟨t * c, by rw [e2]; ring⟩
    obtain ⟨M, c, hc, e⟩ := ih (L.erase σ) (by rw [List.length_erase_of_mem hmem, hL]; rfl) s
      ((hSa s).2 hs') hd'
    refine ⟨M + 1, c * ∏ τ' ∈ Finset.univ.erase τ, X.ξ τ', Sa.mul_mem hc
      (prod_mem fun τ' _ => (hSa _).2 (X.ξS τ')), ?_⟩
    rw [pow_succ, ← e, ← Finset.mul_prod_erase Finset.univ X.ξ (Finset.mem_univ τ)]
    ring

theorem exists_det_mul_eq_prod_xi_pow (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (hS : ∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) (ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hh : ℕ)
    (hB : 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ hh)) • (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))) :
    ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M := by
  obtain ⟨X'⟩ := (PadicHodge.coeffAinfFacts_holds p).step E
  have hUn : BreuilKisin.Un B.𝒦 X.u := ⟨inferInstance, B.π,
    ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩, by rw [hX]; exact B.h5.untilt⟩
  obtain ⟨S0, hS0⟩ := (BreuilKisin.sf' p B.𝒦 X.u hUn).ring 1 one_pos
  rw [pow_one] at hS0
  have hSa : ∀ r, r ∈ BreuilKisin.E.SO E S0 ↔ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun r => by
    rw [← BreuilKisin.E.SO_eq S0 hS0]; rfl
  rw [← hX] at hS ⊢
  have hdet : 𝒜.det ∈ BreuilKisin.E.SO E S0 := by
    let 𝒜' : Matrix (Fin n) (Fin n) (BreuilKisin.E.SO E S0) := fun i j => ⟨𝒜 i j, (hSa _).2 (hS i j)⟩
    have e : (BreuilKisin.E.SO E S0).val 𝒜'.det = 𝒜.det := by rw [AlgHom.map_det]; rfl
    rw [← e]
    exact 𝒜'.det.2
  have hd : 𝒜.det ∣ ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) ^ (hh * n) :=
    ⟨ℬ.det, by rw [← Matrix.det_mul, hB]; simp [pow_mul]⟩
  let L : List (Sg E) := (List.replicate (hh * n) (Finset.univ : Finset (Sg E)).toList).flatten
  have hL : 𝒜.det ∣ (L.map X'.ξ).prod :=
    hd.trans (by simpa [L, List.prod_flatten] using pow_dvd_pow_of_dvd X'.prod.symm.dvd (hh * n))
  obtain ⟨M, c, hc, e⟩ := div_list X X' hE.split _ hSa _ L rfl _ hdet hL
  exact ⟨M, c, (hSa c).1 hc, e⟩

end ArtinAllFieldsProofs.DeterminantDivisibilityDescent

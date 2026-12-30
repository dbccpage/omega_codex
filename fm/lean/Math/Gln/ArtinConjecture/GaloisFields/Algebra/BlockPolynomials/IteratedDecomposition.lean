import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AlgebraicLemmas
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Classical
open MvPolynomial ArtinGalois.BlockPermutationLemmas
noncomputable section
namespace ArtinGaloisProofs.PolynomialDecompositionMap

variable {B : Type} [CommRing B] {N : ℕ}

theorem phi_inv (m : ℕ) (σ τ : Equiv.Perm (Fin N)) (hσ : σ ∈ BlockPermutationGroup N m) (hτ : τ ∈ BlockPermutationGroup N m) :
    rename (Sum.map σ τ) (Phi (B := B) (N := N) m) = Phi m := by
  have h1 : ∀ a, ((σ a : ℕ) < m) ↔ ((a : ℕ) < m) := hσ
  have h2 : ∀ a, ((τ a : ℕ) < m) ↔ ((a : ℕ) < m) := hτ
  unfold Phi
  simp only [map_prod, apply_ite (rename (Sum.map σ τ)), map_sub, rename_X, map_one,
    Sum.map_inl, Sum.map_inr]
  refine Fintype.prod_equiv σ _ _ fun a => Fintype.prod_equiv τ _ _ fun a' => ?_
  simp only [h1 a, h2 a']

def E : MvPolynomial (Fin N ⊕ Fin N) B →+* MvPolynomial (Fin N) (MvPolynomial (Fin N) B) :=
  eval₂Hom (C.comp C) (Sum.elim (fun a => C (X a)) X)

def F : MvPolynomial (Fin N) (MvPolynomial (Fin N) B) →+* MvPolynomial (Fin N ⊕ Fin N) B :=
  eval₂Hom (rename Sum.inl : MvPolynomial (Fin N) B →ₐ[B] _).toRingHom (fun a => X (Sum.inr a))

theorem blockDecomposition_leftInverse (P : MvPolynomial (Fin N ⊕ Fin N) B) : F (E P) = P := by
  have : (F (B := B) (N := N)).comp E = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro b; simp [E, F]
    · rintro (a | a) <;> simp [E, F]
  exact RingHom.congr_fun this P

theorem E_left (σ : Equiv.Perm (Fin N)) (P : MvPolynomial (Fin N ⊕ Fin N) B) :
    E (rename (Sum.map σ id) P) =
      MvPolynomial.map (rename σ : MvPolynomial (Fin N) B →ₐ[B] _).toRingHom (E P) := by
  induction P using MvPolynomial.induction_on with
  | C b => simp [E]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, rename_X]
    rcases i with a | a <;> simp [E]

theorem E_right (σ : Equiv.Perm (Fin N)) (P : MvPolynomial (Fin N ⊕ Fin N) B) :
    E (rename (Sum.map id σ) P) = rename σ (E P) := by
  induction P using MvPolynomial.induction_on with
  | C b => simp [E]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, rename_X]
    rcases i with a | a <;> simp [E]

def key (m : ℕ) (d : Fin N →₀ ℕ) : Finset (Fin N →₀ ℕ) :=
  Finset.image (fun σ : ↥(BlockPermutationGroup N m) => Finsupp.mapDomain (σ : Equiv.Perm (Fin N)) d) Finset.univ

theorem mem_key (m : ℕ) (d : Fin N →₀ ℕ) : d ∈ key m d :=
  Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp [Finsupp.mapDomain_id]⟩

theorem key_map (m : ℕ) (d : Fin N →₀ ℕ) (τ : BlockPermutationGroup N m) :
    key m (Finsupp.mapDomain (τ : Equiv.Perm (Fin N)) d) = key m d := by
  ext e
  simp only [key, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ * τ, by rw [← Finsupp.mapDomain_comp]; rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * τ⁻¹, ?_⟩
    rw [← Finsupp.mapDomain_comp]
    congr 1
    ext a
    simp

theorem holds_aux (m : ℕ) (P : MvPolynomial (Fin N ⊕ Fin N) B)
    (hP : ∀ σ τ, σ ∈ BlockPermutationGroup N m → τ ∈ BlockPermutationGroup N m → rename (Sum.map σ τ) P = P) :
    ∃ (k : ℕ) (f g : Fin k → MvPolynomial (Fin N) B),
      (∀ j, ∀ σ ∈ BlockPermutationGroup N m, rename σ (f j) = f j ∧ rename σ (g j) = g j) ∧
      (∑ j, rename Sum.inl (f j) * rename Sum.inr (g j)) = P := by
  have hx : ∀ σ ∈ BlockPermutationGroup N m, ∀ d, rename σ (coeff d (E P)) = coeff d (E P) := by
    intro σ hσ d
    have h := E_left σ P
    rw [show (id : Fin N → Fin N) = ⇑(1 : Equiv.Perm (Fin N)) from rfl,
      hP σ 1 hσ (one_mem _)] at h
    exact ((congrArg (coeff d) h).trans (CompatibilityTheory.MvPolynomial.coeff_map _ _ _)).symm
  have hy : ∀ σ ∈ BlockPermutationGroup N m, ∀ d, coeff (Finsupp.mapDomain σ d) (E P) = coeff d (E P) := by
    intro σ hσ d
    have h := E_right σ P
    rw [show (id : Fin N → Fin N) = ⇑(1 : Equiv.Perm (Fin N)) from rfl,
      hP 1 σ (one_mem _) hσ] at h
    exact (congrArg (coeff (Finsupp.mapDomain σ d)) h).trans
      (CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ σ.injective _ _)
  let K := (E P).support.image (key m)
  let c : Finset (Fin N →₀ ℕ) → MvPolynomial (Fin N) B := fun O =>
    if h : O.Nonempty then coeff h.choose (E P) else 0
  let g : Finset (Fin N →₀ ℕ) → MvPolynomial (Fin N) B := fun O => ∑ d ∈ O, monomial d 1
  have exists_place_above₆ : ∀ O ∈ K, (E P).support.filter (fun d => key m d = O) = O := by
    intro O hO
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hO
    ext e
    rw [Finset.mem_filter]
    constructor
    · exact fun h => h.2 ▸ mem_key m e
    · intro he
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 he
      refine ⟨?_, key_map m d σ⟩
      rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hy _ σ.2]
      exact CompatibilityTheory.MvPolynomial.mem_support_iff.1 hd
  have hc : ∀ d, c (key m d) = coeff d (E P) := by
    intro d
    have hn : (key m d).Nonempty := ⟨d, mem_key m d⟩
    obtain ⟨σ, -, h⟩ := Finset.mem_image.1 hn.choose_spec
    simp only [c, dif_pos hn]
    rw [← h, hy _ σ.2]
  let e := K.equivFin
  refine ⟨K.card, fun j => c (e.symm j).1, fun j => g (e.symm j).1, fun j σ hσ => ?_, ?_⟩
  · obtain ⟨d, hd, hO⟩ := Finset.mem_image.1 (e.symm j).2
    simp only [← hO]
    refine ⟨by rw [hc]; exact hx σ hσ d, ?_⟩
    simp only [g, map_sum, rename_monomial]
    have hinj : Function.Injective (Finsupp.mapDomain σ : (Fin N →₀ ℕ) → _) :=
      Finsupp.mapDomain_injective σ.injective
    rw [← Finset.sum_image (g := Finsupp.mapDomain σ) (f := fun d => monomial d (1 : B))
      hinj.injOn]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hinj])
    intro x hx'
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hy'
    exact Finset.mem_image.2 ⟨⟨σ, hσ⟩ * τ, Finset.mem_univ _,
      by rw [← Finsupp.mapDomain_comp]; rfl⟩
  · rw [Equiv.sum_comp e.symm (fun O => rename Sum.inl (c O.1) * rename Sum.inr (g O.1)),
      Finset.sum_coe_sort K (fun O => rename Sum.inl (c O) * rename Sum.inr (g O))]
    conv_rhs => rw [← blockDecomposition_leftInverse P, CompatibilityTheory.MvPolynomial.as_sum (E P), map_sum,
      ← Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem (key m) hd)]
    refine Finset.sum_congr rfl fun O hO => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.1 hO
    rw [exists_place_above₆ _ hO]
    simp only [g, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hd
    rw [hc, hy _ σ.2, rename_monomial]
    simp only [F, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_mapDomain_index_inj Sum.inr_injective]

end ArtinGaloisProofs.PolynomialDecompositionMap

theorem ArtinGalois.BlockPermutationLemmas.existsInvariantDecomposition_holds : ArtinGalois.BlockPermutationLemmas.ExistsInvariantDecomposition := fun _ _ _ m =>
  ArtinGaloisProofs.PolynomialDecompositionMap.holds_aux m _ (ArtinGaloisProofs.PolynomialDecompositionMap.phi_inv m)

import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PolynomialCharacter

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset UniqueFactorizationMonoid

variable {F R : Type} [Field F] [CommRing R]

abbrev MonicIrreducible (F : Type) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

def Phi (D : MonicIrreducible F →₀ ℕ) : F[X] := D.prod fun x k => x.1 ^ k

theorem Phi_eq (D : MonicIrreducible F →₀ ℕ) : Phi D = ((Finsupp.toMultiset D).map Subtype.val).prod := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Phi,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem Phi_monic (D : MonicIrreducible F →₀ ℕ) : (Phi D).Monic :=
  monic_prod_of_monic _ _ (fun x _ => x.2.1.pow _)

theorem natDegree_Phi (D : MonicIrreducible F →₀ ℕ) :
    (Phi D).natDegree = D.sum (fun x e => e * x.1.natDegree) := by
  unfold Phi Finsupp.prod Finsupp.sum
  rw [natDegree_prod_of_monic _ _ (fun x _ => x.2.1.pow _)]
  exact Finset.sum_congr rfl (fun x _ => x.2.1.natDegree_pow _)

theorem lam_prod {ι : Type} (χ : MulChar F R) (ψ : AddChar F R) (s : Finset ι) (f : ι → F[X])
    (hf : ∀ i ∈ s, (f i).Monic) : lam χ ψ (∏ i ∈ s, f i) = ∏ i ∈ s, lam χ ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lam_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      lam_mul χ ψ (hf a (mem_insert_self a s)) (monic_prod_of_monic _ _
        (fun i hi => hf i (mem_insert_of_mem hi))),
      ih (fun i hi => hf i (mem_insert_of_mem hi))]

theorem lam_Phi (χ : MulChar F R) (ψ : AddChar F R) (D : MonicIrreducible F →₀ ℕ) :
    lam χ ψ (Phi D) = D.prod fun x e => lam χ ψ x.1 ^ e := by
  unfold Phi Finsupp.prod
  rw [lam_prod χ ψ _ _ (fun x _ => x.2.1.pow _)]
  exact Finset.prod_congr rfl (fun x _ => lam_pow χ ψ x.2.1 _)

theorem Phi_injective : Function.Injective (Phi (F := F)) := by
  classical
  intro D E h
  rw [Phi_eq, Phi_eq] at h
  have key : ∀ G : MonicIrreducible F →₀ ℕ, normalizedFactors (((Finsupp.toMultiset G).map Subtype.val).prod)
      = (Finsupp.toMultiset G).map Subtype.val := by
    intro G
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq]
    · conv_rhs => rw [← Multiset.map_id ((Finsupp.toMultiset G).map Subtype.val)]
      refine Multiset.map_congr rfl (fun p hp => ?_)
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact x.2.1.normalize_eq_self
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      exact x.2.2
  have h2 := congrArg normalizedFactors h
  rw [key, key] at h2
  have h3 := congrArg Multiset.toFinsupp (Multiset.map_injective Subtype.val_injective h2)
  simpa [Finsupp.toMultiset_toFinsupp] using h3

theorem Phi_surjective {f : F[X]} (hf : f.Monic) : ∃ D : MonicIrreducible F →₀ ℕ, Phi D = f := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  let M := normalizedFactors f
  have hM : ∀ p ∈ M, p.Monic ∧ Irreducible p := fun p hp => by
    have := (Polynomial.mem_normalizedFactors_iff hf0).mp hp
    exact ⟨this.2.1, this.1⟩
  let M' : Multiset (MonicIrreducible F) := M.attach.map (fun p => ⟨p.1, hM p.1 p.2⟩)
  refine ⟨Multiset.toFinsupp M', ?_⟩
  rw [Phi_eq, Multiset.toFinsupp_toMultiset]
  have hmap : M'.map Subtype.val = M := by
    simp only [M', Multiset.map_map, Function.comp_def]
    exact Multiset.attach_map_val M
  rw [hmap]
  have hMm : (M.map id).prod.Monic := monic_multiset_prod_of_monic M id (fun p hp => (hM p hp).1)
  rw [Multiset.map_id] at hMm
  exact eq_of_monic_of_associated hMm hf (UniqueFactorizationMonoid.prod_normalizedFactors hf0)

end HasseDavenportLift
end G
end PadicSections

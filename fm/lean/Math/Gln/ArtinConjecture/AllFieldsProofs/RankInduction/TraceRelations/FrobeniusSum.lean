import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FrobeniusSumTorsion
open ArtinAllFields.EF.RankInduction₂
open scoped Classical

theorem frobSum_congr {G R : Type} [Mul G] [CommRing R] {T T' : G → R} (M : Set G)
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) (h : ∀ x ∈ M, T x = T' x) :
    ∀ m (g : Fin m → G), (∀ i, g i ∈ M) → frobSum T m g = frobSum T' m g
  | 0, _, _ => rfl
  | m + 1, g, hg => by
    have t : ∀ i, Fin.tail g i ∈ M := fun i => hg i.succ
    simp only [frobSum]
    rw [h _ (hg 0), frobSum_congr M hmul h m _ t]
    congr 1
    refine Finset.sum_congr rfl fun i _ => frobSum_congr M hmul h m _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact hmul _ (hg 0) _ (hg _)
    · rw [Function.update_of_ne hj]; exact t j

theorem frobSum_ringHom {G R R' : Type} [Mul G] [CommRing R] [CommRing R'] (f : R →+* R') (T : G → R) :
    ∀ m (g : Fin m → G), f (frobSum T m g) = frobSum (fun x => f (T x)) m g
  | 0, _ => map_one f
  | m + 1, g => by
    simp only [frobSum, map_sub, map_mul, map_sum]
    simp only [frobSum_ringHom f T m]

theorem frobSum_mulHom {G H R : Type} [Mul G] [Mul H] [CommRing R] (T : G → R) (f : H → G)
    (hf : ∀ x y, f (x * y) = f x * f y) :
    ∀ m (g : Fin m → H), frobSum (fun x => T (f x)) m g = frobSum T m fun i => f (g i)
  | 0, _ => rfl
  | m + 1, g => by
    simp only [frobSum]
    rw [frobSum_mulHom T f hf m]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobSum_mulHom T f hf m]
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hf]
    · simp [Function.update_of_ne hj, Fin.tail]

theorem frobSum_chars {H R ι : Type} [Mul H] [CommRing R] [Fintype ι] [DecidableEq ι] (χ : ι → H → R)
    (hχ : ∀ i x y, χ i (x * y) = χ i x * χ i y) :
    ∀ m (g : Fin m → H), frobSum (fun y => ∑ i, χ i y) m g = ∑ a : Fin m ↪ ι, ∏ i, χ (a i) (g i)
  | 0, g => by simp [frobSum]
  | m + 1, g => by
    simp only [frobSum]
    simp only [frobSum_chars χ hχ m]
    rw [← (Equiv.embeddingFinSucc m ι).symm.sum_comp, Fintype.sum_sigma, Finset.mul_sum, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have up : ∀ i, ∏ k, χ (b k) (Function.update (Fin.tail g) i (g 0 * g i.succ) k) =
        χ (b i) (g 0) * ∏ k, χ (b k) (g k.succ) := fun i => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Function.update_self, hχ, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl
    simp only [up]
    have e : ∑ i, χ i (g 0) - ∑ i, χ (b i) (g 0) = ∑ j : {j // j ∉ Set.range b}, χ j.1 (g 0) := by
      rw [sub_eq_iff_eq_add, ← Finset.sum_subtype (Finset.univ.map b)ᶜ (by simp) fun j => χ j (g 0),
        ← Finset.sum_map Finset.univ b fun j => χ j (g 0), Finset.sum_compl_add_sum]
    rw [← Finset.sum_mul]
    show (∑ i, χ i (g 0)) * ∏ k, χ (b k) (g k.succ) - _ = _
    rw [← sub_mul]
    rw [e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Equiv.embeddingFinSucc]

theorem torsion_step {G H R : Type} [Mul G] [Group H] [CommRing R] {n : ℕ} (T : G → R) (f : H → G)
    (hf : ∀ x y, f (x * y) = f x * f y) (δ : Fin (n + 1) → H → R)
    (hδ : ∀ i x y, δ i (x * y) = δ i x * δ i y) (M : Set H) (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M)
    (hT : ∀ y ∈ M, T (f y) = ∑ i, δ i y) (g h : H) (hh : h ∈ M) (hgh : g * h ∈ M) (hg : ∀ i, δ i g = 1)
    (hu : ∀ i, IsUnit (δ i h)) (H0 : ∀ a, frobSum T (n + 2) a = 0) :
    ((n + 1).factorial : R) * (T (f g) - ((n : R) + 1)) = 0 := by
  have chars : frobSum (fun y => ∑ i, δ i y) (n + 2) (Fin.cons g fun _ => h) = 0 := by
    have : IsEmpty (Fin (n + 2) ↪ Fin (n + 1)) := ⟨fun a => absurd (Fintype.card_le_of_embedding a) (by simp)⟩
    rw [frobSum_chars δ hδ, Fintype.sum_empty]
  have rc : ∀ (S : H → R), frobSum S (n + 2) (Fin.cons g fun _ => h) = S g * frobSum S (n + 1) (fun _ => h) -
      ∑ i, frobSum S (n + 1) (Function.update (fun _ => h) i (g * h)) := fun S => by
    rw [frobSum]; simp
  have h0 : frobSum (fun y => T (f y)) (n + 2) (Fin.cons g fun _ => h) = 0 := by
    rw [frobSum_mulHom T f hf]; exact H0 _
  rw [rc] at chars h0
  have c1 : frobSum (fun y => T (f y)) (n + 1) (fun _ => h) = frobSum (fun y => ∑ i, δ i y) (n + 1) fun _ => h :=
    frobSum_congr M hmul hT _ _ fun _ => hh
  have c2 : ∀ i, frobSum (fun y => T (f y)) (n + 1) (Function.update (fun _ => h) i (g * h)) =
      frobSum (fun y => ∑ i, δ i y) (n + 1) (Function.update (fun _ => h) i (g * h)) := fun i =>
    frobSum_congr M hmul hT _ _ fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rwa [Function.update_of_ne hj]
  rw [c1, Finset.sum_congr rfl fun i _ => c2 i] at h0
  have val : frobSum (fun y => ∑ i, δ i y) (n + 1) (fun _ => h) = ((n + 1).factorial : R) * ∏ i, δ i h := by
    rw [frobSum_chars δ hδ,
      Finset.sum_congr rfl fun a _ => (Finite.injective_iff_bijective.1 a.injective).prod_comp fun i => δ i h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self, nsmul_eq_mul]
  have tg : ∑ i, δ i g = (n : R) + 1 := by simp [hg]
  rw [tg, val] at chars
  rw [val] at h0
  have u : IsUnit (∏ i, δ i h) := IsUnit.prod_univ_iff.2 hu
  refine u.mul_left_eq_zero.1 ?_
  linear_combination h0 - chars

end ArtinAllFieldsProofs.FrobeniusSumTorsion

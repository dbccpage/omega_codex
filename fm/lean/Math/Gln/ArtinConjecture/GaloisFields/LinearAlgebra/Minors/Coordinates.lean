import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ExponentialChart
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinGaloisProofs.linalgp
open Matrix Finset

variable {ι : Type} [LinearOrder ι] [Fintype ι] {k : ℕ}

def minor (P : Finset ι) (hP : P.card = k) : (ι → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating (n := Fin k) (R := ℂ)).compLinearMap
    (LinearMap.funLeft ℂ ℂ (fun a : Fin k => P.orderEmbOfFin hP a))

omit [Fintype ι] in
theorem minor_apply (P : Finset ι) (hP : P.card = k) (v : Fin k → ι → ℂ) :
    minor P hP v = (Matrix.of fun a m : Fin k => v m (P.orderEmbOfFin hP a)).det := by
  rw [← Matrix.det_transpose (Matrix.of fun a m : Fin k => v m (P.orderEmbOfFin hP a))]
  rfl

def bv (i : ι) : ι → ℂ := Pi.single i 1

theorem minor_basisVector (P : Finset ι) (hP : P.card = k) (Q : Finset ι) (hQ : Q.card = k) :
    minor P hP (fun m => bv (Q.orderEmbOfFin hQ m)) = if P = Q then 1 else 0 := by
  rw [minor_apply]
  split_ifs with h
  · subst h
    have : (Matrix.of fun a m : Fin k => bv (P.orderEmbOfFin hQ m) (P.orderEmbOfFin hP a)) = 1 := by
      ext a m
      simp [bv, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
  · obtain ⟨q, hqQ, hqP⟩ := Finset.not_subset.1 (fun hs => h (Finset.eq_of_subset_of_card_le hs (by omega)).symm)
    have hm : q ∈ Set.range (Q.orderEmbOfFin hQ) := by rw [Finset.range_orderEmbOfFin]; exact hqQ
    obtain ⟨m, hm⟩ := hm
    refine Matrix.det_eq_zero_of_column_eq_zero m fun a => ?_
    have hne : P.orderEmbOfFin hP a ≠ q := fun e => hqP (e ▸ Finset.orderEmbOfFin_mem P hP a)
    simp [bv, hm, Pi.single_apply, hne]

theorem alternatingMap_finset_sum_apply₂ {W V J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (s : Finset J) (φ : J → V [⋀^Fin k]→ₗ[ℂ] W) (v : Fin k → V) : (∑ x ∈ s, φ x) v = ∑ x ∈ s, φ x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem exp_sorted {W : Type} [AddCommGroup W] [Module ℂ W] (φ : (ι → ℂ) [⋀^Fin k]→ₗ[ℂ] W) :
    φ = ∑ P : {P : Finset ι // P.card = k},
      (LinearMap.toSpanSingleton ℂ W (φ fun m => bv (P.1.orderEmbOfFin P.2 m))).compAlternatingMap (minor P.1 P.2) := by
  classical
  refine Module.Basis.ext_alternating (Pi.basisFun ℂ ι) fun f hf => ?_
  have hfb : (fun i => Pi.basisFun ℂ ι (f i)) = fun i => bv (f i) := by
    funext i; simp [bv, Pi.basisFun_apply]
  rw [hfb]
  have hc : (Finset.univ.image f).card = k := by rw [Finset.card_image_of_injective _ hf]; simp
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), ∀ i, f i = (Finset.univ.image f).orderEmbOfFin hc (σ i) := by
    have hm : ∀ i, ∃ t, (Finset.univ.image f).orderEmbOfFin hc t = f i := fun i => by
      have : f i ∈ Set.range ((Finset.univ.image f).orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]; simp
      exact this
    choose s hs using hm
    have hinj : Function.Injective s := fun a b e => hf (by rw [← hs a, ← hs b, e])
    exact ⟨Equiv.ofBijective s ⟨hinj, (Finite.injective_iff_surjective).1 hinj⟩, fun i => (hs i).symm⟩
  have e : (fun i => bv (f i)) = (fun t => bv ((Finset.univ.image f).orderEmbOfFin hc t)) ∘ σ := by
    funext i; simp [Function.comp, ← hσ]
  simp only [e, AlternatingMap.map_perm]
  congr 1
  simp only [alternatingMap_finset_sum_apply₂, LinearMap.compAlternatingMap_apply,
    LinearMap.toSpanSingleton_apply, minor_basisVector]
  rw [Finset.sum_eq_single (⟨Finset.univ.image f, hc⟩ : {P : Finset ι // P.card = k})]
  · simp
  · intro P _ hP
    rw [if_neg (fun h => hP (Subtype.ext h)), zero_smul]
  · simp

theorem exp_apply {W : Type} [AddCommGroup W] [Module ℂ W] (φ : (ι → ℂ) [⋀^Fin k]→ₗ[ℂ] W) (v : Fin k → ι → ℂ) :
    φ v = ∑ P : {P : Finset ι // P.card = k}, minor P.1 P.2 v • φ (fun m => bv (P.1.orderEmbOfFin P.2 m)) := by
  conv_lhs => rw [exp_sorted φ]
  simp [alternatingMap_finset_sum_apply₂]

theorem minor_mulVec (M : Matrix ι ι ℂ) (P : Finset ι) (hP : P.card = k) (v : Fin k → ι → ℂ) :
    minor P hP (fun m => M *ᵥ v m) = ∑ Q : {Q : Finset ι // Q.card = k}, UnitaryBaseChange.Lam M P Q.1 * minor Q.1 Q.2 v := by
  have h := exp_apply ((minor P hP).compLinearMap M.mulVecLin) v
  simp only [AlternatingMap.compLinearMap_apply, Matrix.mulVecLin_apply, smul_eq_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [mul_comm, minor_apply]
  congr 1
  subst hP
  rw [UnitaryBaseChange.Lam, Matrix.of_apply, dif_pos Q.2]
  congr 1
  ext a m
  simp [bv]

theorem Lam_cast (a : Matrix ι ι ℝ) (S T : Finset ι) :
    ((UnitaryBaseChange.Lam a S T : ℝ) : ℂ) = UnitaryBaseChange.Lam (a.map Complex.ofReal) S T :=
  congrFun (congrFun (UnitaryBaseChange.Lam_map Complex.ofRealHom a) S) T

omit [Fintype ι] in
theorem card_lt (Q : Finset ι) (hQ : Q.card = k) (m : Fin k) :
    {x ∈ Q.erase (Q.orderEmbOfFin hQ m) | x < Q.orderEmbOfFin hQ m}.card = (m : ℕ) := by
  classical
  have : {x ∈ Q.erase (Q.orderEmbOfFin hQ m) | x < Q.orderEmbOfFin hQ m} =
      (Finset.Iio m).image (Q.orderEmbOfFin hQ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨_, hx⟩, hlt⟩
      have : x ∈ Set.range (Q.orderEmbOfFin hQ) := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨t, rfl⟩ := this
      exact ⟨t, (Q.orderEmbOfFin hQ).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have := (Q.orderEmbOfFin hQ).lt_iff_lt.2 ht
      exact ⟨⟨ne_of_lt this, Finset.orderEmbOfFin_mem Q hQ t⟩, this⟩
  rw [this, Finset.card_image_of_injective _ (Q.orderEmbOfFin hQ).injective, Fin.card_Iio]

theorem eps_sum (v : ι → Finset ι → ℂ) (Q : Finset ι) (hQ : Q.card = k) :
    (∑ i, UnitaryBaseChange.eps ℂ i *ᵥ v i) Q =
      ∑ m : Fin k, (-1 : ℂ) ^ (m : ℕ) * v (Q.orderEmbOfFin hQ m) (Q.erase (Q.orderEmbOfFin hQ m)) := by
  classical
  have hi : ∀ i, (UnitaryBaseChange.eps ℂ i *ᵥ v i) Q =
      if i ∈ Q then (-1 : ℂ) ^ {x ∈ Q.erase i | x < i}.card * v i (Q.erase i) else 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    split_ifs with h
    · rw [Finset.sum_eq_single (Q.erase i)]
      · simp [UnitaryBaseChange.eps, h]
      · intro T _ hT
        simp only [UnitaryBaseChange.eps, Matrix.of_apply]
        rw [if_neg, zero_mul]
        rintro ⟨h1, h2⟩
        exact hT (by rw [h2, Finset.erase_insert h1])
      · simp
    · refine Finset.sum_eq_zero fun T _ => ?_
      simp only [UnitaryBaseChange.eps, Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨_, h2⟩
      exact h (by rw [h2]; exact Finset.mem_insert_self i T)
  rw [Finset.sum_apply]
  simp only [hi]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ Q hQ, Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.map_orderEmbOfFin_univ, card_lt Q hQ]

end ArtinGaloisProofs.linalgp

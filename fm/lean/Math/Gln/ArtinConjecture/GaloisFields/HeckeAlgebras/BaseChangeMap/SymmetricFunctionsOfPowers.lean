import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_T
open ArtinGalois.Fam

def es {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) (i : ℕ) : R :=
  ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard i, ∏ j ∈ t, α j

theorem map_tupleEsymm {N : ℕ} {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (α : Fin N → R) (i : ℕ) :
    g (es α i) = es (fun j => g (α j)) i := by
  simp [es, map_sum, map_prod]

theorem tupleEsymm_comp_perm {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) (e : Equiv.Perm (Fin N)) (i : ℕ) :
    es (α ∘ e) i = es α i := by
  refine Finset.sum_equiv (Equiv.finsetCongr e) (fun t => ?_) (fun t _ => ?_)
  · simp [Finset.mem_powersetCard]
  · simp [Finset.prod_map]

theorem tupleEsymm_card_eq_prod {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) : es α N = ∏ j, α j := by
  have h : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
    conv_lhs => arg 1; rw [← Fintype.card_fin N, ← Finset.card_univ]
    rw [Finset.powersetCard_self]
  rw [es, h, Finset.sum_singleton]

theorem tupleEsymm_zero {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) : es α 0 = 1 := by simp [es]

theorem tupleEsymm_eq_multiset_esymm {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) (i : ℕ) :
    es α i = (Multiset.map α (Finset.univ : Finset (Fin N)).val).esymm i :=
  (Finset.esymm_map_val α Finset.univ i).symm

theorem exists_aeval_esymm_eq_esymm_pow (N e i : ℕ) : ∃ Q : MvPolynomial (Fin N) ℤ, ∀ (R : Type) [CommRing R] (α : Fin N → R),
    MvPolynomial.aeval (fun j : Fin N => es α (j.val + 1)) Q = es (fun j => α j ^ e) i := by
  let P : MvPolynomial (Fin N) ℤ := es (fun j => MvPolynomial.X j ^ e) i
  have hP : MvPolynomial.IsSymmetric P := fun σ => by
    show (MvPolynomial.rename σ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ).toRingHom P = P
    simp only [P, map_tupleEsymm, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    exact tupleEsymm_comp_perm (fun j => (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ e) σ i
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℤ) (n := N) (by simp) ⟨P, hP⟩
  refine ⟨q, fun R _ α => ?_⟩
  have hv := congrArg (fun x : MvPolynomial.symmetricSubalgebra (Fin N) ℤ => MvPolynomial.aeval α x.val) hq
  simp only [MvPolynomial.esymmAlgHom_apply] at hv
  rw [MvPolynomial.comp_aeval_apply] at hv
  have hr : MvPolynomial.aeval α P = es (fun j => α j ^ e) i := by
    show (MvPolynomial.aeval α : MvPolynomial (Fin N) ℤ →ₐ[ℤ] R).toRingHom P = _
    simp [P, map_tupleEsymm]
  rw [← hr, ← hv]
  congr 2
  funext j
  simp [es, MvPolynomial.esymm]

def pr (N e i : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : i = N ∧ 0 < N then MvPolynomial.X (⟨N - 1, by omega⟩ : Fin N) ^ e else (exists_aeval_esymm_eq_esymm_pow N e i).choose

theorem aeval_esymm_powerPolynomial (N e i : ℕ) (R : Type) [CommRing R] (α : Fin N → R) :
    MvPolynomial.aeval (fun j : Fin N => es α (j.val + 1)) (pr N e i) = es (fun j => α j ^ e) i := by
  unfold pr
  split_ifs with h
  · obtain ⟨rfl, hN⟩ := h
    rw [map_pow, MvPolynomial.aeval_X]
    show es α (i - 1 + 1) ^ e = _
    rw [show i - 1 + 1 = i by omega, tupleEsymm_card_eq_prod, tupleEsymm_card_eq_prod, Finset.prod_pow]
  · exact (exists_aeval_esymm_eq_esymm_pow N e i).choose_spec R α

theorem map_aeval_int {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (v : σ → R) (Q : MvPolynomial σ ℤ) :
    g (MvPolynomial.aeval v Q) = MvPolynomial.aeval (fun j => g (v j)) Q :=
  MvPolynomial.comp_aeval_apply v g.toIntAlgHom Q

theorem roots_ex {N : ℕ} {L : Type} [Field L] [IsAlgClosed L] (t : ℕ → L) :
    ∃ α : Fin N → L, ∀ i, 0 < i → i ≤ N → es α i = t i := by
  let Q : L[X] := X ^ N + ∑ k : Fin N, C ((-1) ^ (N - k.val) * t (N - k.val)) * X ^ k.val
  have hdeg : (∑ k : Fin N, C ((-1) ^ (N - k.val) * t (N - k.val)) * X ^ k.val).degree < (N : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).2 fun k _ => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 k.isLt)
  have hm : Q.Monic := Polynomial.monic_X_pow_add hdeg
  have hnd : Q.natDegree = N := Polynomial.natDegree_eq_of_degree_eq_some
    (by rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow])
  have hc : Q.roots.card = N := hnd ▸ (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  have hl : Q.roots.toList.length = N := by rw [Multiset.length_toList, hc]
  refine ⟨fun j => Q.roots.toList.get (j.cast hl.symm), fun i hi hiN => ?_⟩
  have hroots : Multiset.map (fun j : Fin N => Q.roots.toList.get (j.cast hl.symm)) (Finset.univ : Finset (Fin N)).val =
      Q.roots := by
    rw [Fin.univ_val_map, List.ofFn_congr hl.symm]
    simp only [Fin.cast_cast, Fin.cast_eq_self, List.get_eq_getElem]
    rw [List.ofFn_getElem]
    exact Multiset.coe_toList _
  rw [tupleEsymm_eq_multiset_esymm, hroots]
  have h1 := Polynomial.coeff_eq_esymm_roots_of_card (p := Q) (by rw [hc, hnd]) (k := N - i) (by rw [hnd]; omega)
  have h2 : Q.coeff (N - i) = (-1) ^ i * t i := by
    simp only [Q, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
    rw [if_neg (by omega), zero_add, Finset.sum_eq_single (⟨N - i, by omega⟩ : Fin N)]
    · simp [show N - (N - i) = i by omega]
    · intro b _ hb
      rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
    · simp
  rw [h2, hm.leadingCoeff, one_mul, hnd, show N - (N - i) = i by omega] at h1
  exact (mul_left_cancel₀ (pow_ne_zero i (by norm_num : (-1 : L) ≠ 0)) h1).symm

theorem coeff_prod' {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) (k : ℕ) :
    (∏ j, (1 - C (α j) * X) : R[X]).coeff k = (-1) ^ k * es α k :=
  ArtinGaloisProofs.F8E_pol.coeff_prod α k

theorem es_eq_zero_of_lt {N : ℕ} {R : Type} [CommRing R] (α : Fin N → R) {k : ℕ} (h : N < k) : es α k = 0 := by
  rw [es, Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]

theorem powRoots_of {N e : ℕ} {R : Type} [CommRing R] (P Q : R[X]) (E E' : ℕ → R)
    (hP : ∀ k, P.coeff k = if k ≤ N then (-1) ^ k * E k else 0)
    (hQ : ∀ k, Q.coeff k = if k ≤ N then (-1) ^ k * E' k else 0)
    (h0 : E 0 = 1) (h0' : E' 0 = 1)
    (hE : ∀ i, 0 < i → i ≤ N → E' i = MvPolynomial.aeval (fun j : Fin N => E (j.val + 1)) (pr N e i)) :
    PowRoots N e P Q := by
  intro L _ _ y
  obtain ⟨α, hα⟩ := roots_ex (N := N) (fun k => y (E k))
  have ha : ∀ k, k ≤ N → es α k = y (E k) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [tupleEsymm_zero, h0, map_one]
    · exact hα k hk0 hk
  refine ⟨α, Polynomial.ext fun k => ?_, Polynomial.ext fun k => ?_⟩
  · rw [coeff_map, hP, coeff_prod']
    split_ifs with h
    · rw [ha k h]; simp
    · rw [es_eq_zero_of_lt α (not_le.1 h), mul_zero, map_zero]
  · rw [coeff_map, hQ, coeff_prod']
    split_ifs with h
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [h0', tupleEsymm_zero]
      · rw [map_mul, hE k hk0 h, map_aeval_int, ← aeval_esymm_powerPolynomial N e k L α]
        rw [show (fun j : Fin N => y (E (j.val + 1))) = fun j : Fin N => es α (j.val + 1) from
          funext fun j => (ha _ j.isLt).symm]
        simp
    · rw [es_eq_zero_of_lt _ (not_le.1 h), mul_zero, map_zero]

theorem multiset_fin {R : Type} {N : ℕ} (a : Multiset R) (h : a.card = N) :
    ∃ α : Fin N → R, Multiset.map α (Finset.univ : Finset (Fin N)).val = a := by
  have hl : a.toList.length = N := by rw [Multiset.length_toList, h]
  refine ⟨fun j => a.toList.get (j.cast hl.symm), ?_⟩
  rw [Fin.univ_val_map, List.ofFn_congr hl.symm]
  simp only [Fin.cast_cast, Fin.cast_eq_self, List.get_eq_getElem]
  rw [List.ofFn_getElem]
  exact Multiset.coe_toList _

theorem esymm_pow {R : Type} [CommRing R] {N : ℕ} (a : Multiset R) (h : a.card = N) (e i : ℕ) :
    (a.map (· ^ e)).esymm i = MvPolynomial.aeval (fun j : Fin N => a.esymm (j.val + 1)) (pr N e i) := by
  obtain ⟨α, rfl⟩ := multiset_fin a h
  rw [Multiset.map_map]
  simp only [← tupleEsymm_eq_multiset_esymm]
  exact (aeval_esymm_powerPolynomial N e i R α).symm

end ArtinGaloisProofs.F8R_T

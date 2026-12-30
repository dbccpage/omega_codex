import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.NormalFaces.Faces
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YNice
open ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal

theorem regular_quot_localisation {R : Type} [CommRing R] (F : Ideal R) (q : Ideal (R ⧸ F)) [q.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (q.comap (Ideal.Quotient.mk F)) ⧸
      F.map (algebraMap R (Localization.AtPrime (q.comap (Ideal.Quotient.mk F)))))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let Q := q.comap (Ideal.Quotient.mk F)
  let g : Localization.AtPrime Q →+* Localization.AtPrime q :=
    Localization.localRingHom Q q (Ideal.Quotient.mk F) rfl
  have gs : Function.Surjective g := fun y => by
    obtain ⟨b, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨IsLocalization.mk' _ a (⟨u, hs⟩ : Q.primeCompl), by simp [g, Localization.localRingHom_mk']⟩
  have gk : RingHom.ker g = F.map (algebraMap R (Localization.AtPrime Q)) := by
    refine le_antisymm (fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    · obtain ⟨a, ⟨u, hu⟩, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl y
      simp only [RingHom.mem_ker, g, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hy
      obtain ⟨⟨w, hw⟩, hwa⟩ := hy
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hwa
      exact (IsLocalization.mk'_mem_map_algebraMap_iff Q.primeCompl _ _ _ _).2 ⟨v, hw, hwa⟩
    · simp [g, Ideal.mem_comap, Localization.localRingHom_to_map, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq gk.symm).trans (RingHom.quotientKerEquivOfSurjective gs))

theorem regular_congr {R : Type} [CommRing R] (F : Ideal R) {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (hPQ : P = Q)
    (h : IsRegularLocalRing (Localization.AtPrime P ⧸ F.map (algebraMap R (Localization.AtPrime P)))) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸ F.map (algebraMap R (Localization.AtPrime Q))) := by
  subst hPQ; exact h

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R} {n e : ℕ} {t : Fin n → R}

theorem normal_fibre (h : IsNice p I t e) :
    IsDomain (R ⧸ I ⊔ fc p t Finset.univ) ∧ IsIntegrallyClosed (R ⧸ I ⊔ fc p t Finset.univ) := by
  classical
  have := isCompleteNoetherianLocal₄ h
  have := nontrivial h
  have := resFin_of_cut h.cut
  obtain ⟨-, hl, hCM⟩ := isCM_quotient_face h Finset.univ
  refine IsCM.normal fun q hq hht => ?_
  let K := I ⊔ fc p t Finset.univ
  let Q := q.comap (Ideal.Quotient.mk K)
  let z := Point.ofPrime Q
  have hzk : z.ker = Q := Point.ker_ofPrime Q
  have hKQ : K ≤ Q := fun x hx => by
    simp [Q, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have hd := IsCM.height_add_dim (I := q) (Ideal.IsPrime.ne_top')
  have e1 : ringKrullDim ((R ⧸ K) ⧸ q) = z.dim := by
    rw [← Point.coe_dim z, hzk]
    have hq' : q = Q.map (Ideal.Quotient.mk K) := (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q).symm
    exact ((Ideal.quotEquivOfEq hq').trans ((DoubleQuot.quotQuotEquivQuotSup _ _).trans
      (Ideal.quotEquivOfEq (sup_eq_right.2 hKQ)))).ringKrullDim
  obtain ⟨M, hM, -⟩ := Ideal.exists_minimalPrimes_le hKQ
  have := hM.1.1
  have h0 := low h (c := Finset.univ) (z := Point.ofPrime M) (by rwa [Point.ker_ofPrime])
  simp at h0
  have h1 : ((e : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ K) := by
    refine le_trans ?_ (dim_quot_anti (hM.1.2.trans Ideal.le_radical))
    rw [← Point.ker_ofPrime M, Point.coe_dim]
    exact_mod_cast (by omega : e ≤ (Point.ofPrime M).dim)
  rw [e1] at hd
  change _ = ringKrullDim (R ⧸ K) at hd
  rw [← hd] at h1
  have h1 : ((e : ℕ) : ℕ∞) ≤ q.height + (z.dim : ℕ) := by exact_mod_cast h1
  have h2 : e ≤ 1 + z.dim := by
    have : ((e : ℕ) : ℕ∞) ≤ ((1 + z.dim : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one]; exact h1.trans (add_le_add hht le_rfl)
    exact Nat.cast_le.1 this
  have hzf : I ⊔ fibre p t ≤ z.ker := by rw [hzk, ← faceIdeal_univ]; exact hKQ
  have hs : z.tangentDim ((I : Set R) ∪ Set.range t) ≤ e := by
    rcases h.smooth z hzf with h3 | h3
    · exact h3
    · omega
  have hpz : (p : R) ∈ z.ker := hzf (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
  let S : Finset R := Finset.univ.image t
  have hS : (S : Set R) = Set.range t := by simp [S]
  have hcut : IsCut p (I ⊔ Ideal.span (S : Set R)) e :=
    IsCut.sup S (isCut_mono h.cut (by have : S.card ≤ n := Finset.card_image_le.trans (by simp); omega))
  have hK : (I ⊔ Ideal.span (S : Set R)) ⊔ Ideal.span {(p : R)} = K := by
    rw [show K = I ⊔ fibre p t by simp only [K, faceIdeal_univ], hS, fibre, Ideal.span_insert, sup_assoc, sup_comm (Ideal.span _)]
  have hJ : I ⊔ Ideal.span (S : Set R) ≤ z.ker := le_sup_left.trans ((hK.trans_le hKQ).trans_eq hzk.symm)
  have ht : z.tangentDim ((I ⊔ Ideal.span (S : Set R) : Ideal R) : Set R) ≤ e := by
    refine le_trans (Point.tangentDim_anti hpz ?_) hs
    rintro x (hx | hx)
    · exact Ideal.mem_sup_left hx
    · exact Ideal.mem_sup_right (Ideal.subset_span (hS.symm ▸ hx))
  have hreg := IsCut.regular hcut hJ hpz ht
  rw [hK] at hreg
  refine regular_quot_localisation K q ?_
  exact regular_congr K hzk hreg

theorem normal (h : IsNice p I t e) (c : Finset (Option (Fin n))) :
    IsDomain (R ⧸ I ⊔ fc p t c) ∧ IsIntegrallyClosed (R ⧸ I ⊔ fc p t c) := by
  classical
  induction hk : (Finset.univ \ c).card generalizing c with
  | zero =>
    obtain rfl : c = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.univ_subset_iff.1 hk
    exact normal_fibre h
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ \ c).card)
    have hac : a ∉ c := (Finset.mem_sdiff.1 ha).2
    obtain ⟨hd, hn⟩ := ih (insert a c) (by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem ha, hk]; omega)
    have := isCompleteNoetherianLocal₄ h
    obtain ⟨-, hl, hCM⟩ := isCM_quotient_face h c
    let u := Ideal.Quotient.mk (I ⊔ fc p t c) (a.elim (p : R) t)
    let E : (R ⧸ I ⊔ fc p t c) ⧸ Ideal.span {u} ≃+* R ⧸ I ⊔ fc p t (insert a c) :=
      (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton])).trans
        ((DoubleQuot.quotQuotEquivQuotSup _ (Ideal.span {a.elim (p : R) t})).trans
          (Ideal.quotEquivOfEq (by rw [faceIdeal_insert, sup_assoc])))
    have := E.toMulEquiv.isDomain _
    have := IsIntegrallyClosed.of_equiv E.symm
    have hu : u ∈ nonZeroDivisors (R ⧸ I ⊔ fc p t c) := by
      refine IsCM.mem_nonZeroDivisors fun P hP hm => ?_
      have := hP.1.1
      let M := P.comap (Ideal.Quotient.mk (I ⊔ fc p t c))
      have hM : M ∈ (I ⊔ fc p t c).minimalPrimes := by
        rw [← Ideal.mk_ker (I := I ⊔ fc p t c), RingHom.ker, Ideal.comap_minimalPrimes_eq_of_surjective Ideal.Quotient.mk_surjective]
        exact ⟨P, hP, rfl⟩
      exact notMem_minimal h hac (z := Point.ofPrime M) (by rwa [Point.ker_ofPrime]) (by simpa [M, u] using hm)
    have := isDomain_of_quotient hu
    exact ⟨this, isIntegrallyClosed_of_quotient u⟩

end ArtinAllFieldsProofs.YNice

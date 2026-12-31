import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
open Polynomial

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

structure EtaleNhd (t : A →ₐ[k] k) where
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra k B]
  hom : A →ₐ[k] B
  point : B →ₐ[k] k
  etale : (hom : A →+* B).Etale
  point_hom : ∀ a, point (hom a) = t a

attribute [instance] EtaleNhd.commRing EtaleNhd.algebra
attribute [simp] EtaleNhd.point_hom

namespace EtaleNhd
variable {t : A →ₐ[k] k} (N : EtaleNhd t)

variable (t) in
abbrev refl : EtaleNhd t where
  B := A
  hom := .id k A
  point := t
  etale := .of_bijective Function.bijective_id
  point_hom _ := rfl

abbrev trans (M : EtaleNhd N.point) : EtaleNhd t where
  B := M.B
  hom := M.hom.comp N.hom
  point := M.point
  etale := RingHom.Etale.stableUnderComposition _ _ N.etale M.etale
  point_hom a := by simp

abbrev ofAlgebra {S : Type} [CommRing S] [Algebra A S] [Algebra.Etale A S] (s : S →+* k)
    (h : ∀ a, s (algebraMap A S a) = t a) : EtaleNhd t :=
  letI := ((algebraMap A S).comp (algebraMap k A)).toAlgebra
  { B := S
    hom := ⟨algebraMap A S, fun _ => rfl⟩
    point := ⟨s, fun c => (h _).trans (t.commutes c)⟩
    etale := RingHom.etale_algebraMap.2 ‹_›
    point_hom := h }

abbrev away {a : A} (h : t a ≠ 0) : EtaleNhd t where
  B := Localization.Away a
  hom := IsScalarTower.toAlgHom k A _
  point := IsLocalization.liftAlgHom (M := .powers a) (f := t) (by rintro ⟨_, m, rfl⟩; simp [h])
  etale := RingHom.etale_algebraMap.2 (.of_isLocalizationAway a)
  point_hom a := by simp

theorem point_comp : (N.point : N.B →+* k).comp (N.hom : A →+* N.B) = t := RingHom.ext N.point_hom

instance instFiniteTypeB [Algebra.FiniteType k A] : Algebra.FiniteType k N.B := by
  algebraize [N.hom.toRingHom]
  have : Algebra.Etale A N.B := N.etale
  exact .trans (S := A) ‹_› inferInstance

theorem exists_isPrime {p : Ideal A} (hp : p.IsPrime) (h : p ≤ RingHom.ker t) :
    ∃ q : Ideal N.B, q.IsPrime ∧ q ≤ RingHom.ker N.point ∧ ∀ a, N.hom a ∈ q ↔ a ∈ p := by
  algebraize [N.hom.toRingHom]
  have : Algebra.Etale A N.B := N.etale
  have := RingHom.ker_isPrime t
  have := RingHom.ker_isPrime N.point
  have : (RingHom.ker N.point).LiesOver (RingHom.ker t) :=
    ⟨Ideal.ext fun a => by simp [RingHom.algebraMap_toAlgebra]⟩
  obtain ⟨q, h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (RingHom.ker N.point) h
  exact ⟨q, h2, h1, fun a => (Ideal.mem_of_liesOver q p a).symm⟩

theorem exists_root [IsAlgClosed k] [CharZero k] {a u : A} (ha : t a ≠ 0) (hu : t u ≠ 0) {m : ℕ}
    (hm : 0 < m) : ∃ (N : EtaleNhd t) (r : N.B), IsUnit (N.hom a) ∧ N.hom a * r ^ m = N.hom u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let f : A[X] := X ^ (m + 1) - C (a ^ m * u)
  let P : StandardEtalePair A := ⟨f, monic_X_pow_sub_C _ hm.ne', f.derivative * C a, C a, 0, 1, by simp⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t (a ^ m * u)) hm
  have hz0 : z ≠ 0 := by rintro rfl; simp [ha, hu] at hz
  let _ := t.toRingHom.toAlgebra
  have hP : P.HasMap z := by
    simp only [StandardEtalePair.HasMap, P, f, derivative_sub, derivative_C]
    simp [hz, RingHom.algebraMap_toAlgebra, hz0, ha, Nat.cast_add_one_ne_zero]
  have h1 : P.X ^ (m + 1) = algebraMap A _ a ^ m * algebraMap A _ u := by
    simpa [f, sub_eq_zero] using show aeval P.X f = 0 from P.hasMap_X.1
  have h2 : IsUnit (algebraMap A P.Ring a) := by
    have : IsUnit (aeval P.X (f.derivative * C a)) := P.hasMap_X.2
    rw [map_mul, aeval_C] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨r, hr⟩ := h2.dvd (a := P.X)
  refine ⟨ofAlgebra (P.lift z hP).toRingHom (P.lift z hP).commutes, r, h2, (h2.pow m).mul_left_cancel ?_⟩
  change _ * (algebraMap A P.Ring a * r ^ (m + 1)) = _ * algebraMap A P.Ring u
  rw [← h1, hr]; ring

theorem exists_roots [IsAlgClosed k] [CharZero k] {ι : Type} {a u : ι → A} (ha : ∀ i, t (a i) ≠ 0)
    (hu : ∀ i, t (u i) ≠ 0) {m : ι → ℕ} (hm : ∀ i, 0 < m i) (s : Finset ι) :
    ∃ N : EtaleNhd t, ∀ i ∈ s, ∃ r : N.B, IsUnit (N.hom (a i)) ∧ N.hom (a i) * r ^ m i = N.hom (u i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨refl t, by simp⟩
  | insert i s _ ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := exists_root (t := N.point) (a := N.hom (a i)) (u := N.hom (u i)) (by simp [ha])
      (by simp [hu]) (hm i)
    refine ⟨N.trans M, (Finset.forall_mem_insert ..).2 ⟨hM, fun j hj => ?_⟩⟩
    obtain ⟨r, h1, h2⟩ := hN j hj
    exact ⟨M.hom r, h1.map M.hom, by simpa using congrArg M.hom h2⟩

open UniversalCoprimeFactorizationRing in
theorem exists_mul_eq {p : A[X]} (hp : p.Monic) {f h : k[X]} (hf : f.Monic) (hh : h.Monic)
    (e : p.map (t : A →+* k) = f * h) (c : IsCoprime f h) :
    ∃ (N : EtaleNhd t) (F H : N.B[X]), F.Monic ∧ H.Monic ∧ IsCoprime F H ∧ p.map (N.hom : A →+* N.B) = F * H ∧
      F.map (N.point : N.B →+* k) = f ∧ H.map (N.point : N.B →+* k) = h := by
  have hn : p.natDegree = f.natDegree + h.natDegree := by
    rw [← hf.natDegree_mul hh, ← e, hp.natDegree_map]
  let p' : MonicDegreeEq A p.natDegree := .mk p hp rfl
  let _ := t.toRingHom.toAlgebra
  obtain ⟨s, hs⟩ := (homEquiv k _ _ hn p').surjective ⟨(.mk f hf rfl, .mk h hh rfl), e.symm, c⟩
  let q := homEquiv _ _ _ hn p' (.id _ _)
  have h1 := homEquiv_comp_fst _ _ _ hn p' (.id _ _) s
  have h2 := homEquiv_comp_snd _ _ _ hn p' (.id _ _) s
  rw [AlgHom.comp_id, hs] at h1 h2
  exact ⟨ofAlgebra s.toRingHom s.commutes, q.1.1.1, q.1.2.1, q.1.1.monic, q.1.2.monic, q.2.2, q.2.1.symm,
    congrArg Subtype.val h1.symm, congrArg Subtype.val h2.symm⟩

theorem exists_prod_eq {ι : Type} {f : ι → k[X]} (hf : ∀ i, (f i).Monic)
    (c : Pairwise (Function.onFun IsCoprime f)) (s : Finset ι) {p : A[X]} (hp : p.Monic)
    (e : p.map (t : A →+* k) = ∏ i ∈ s, f i) :
    ∃ (N : EtaleNhd t) (F : ι → N.B[X]), (∀ i ∈ s, (F i).Monic ∧ (F i).map (N.point : N.B →+* k) = f i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (F i) (F j)) ∧ p.map (N.hom : A →+* N.B) = ∏ i ∈ s, F i := by
  classical
  induction s using Finset.induction generalizing A with
  | empty => exact ⟨refl t, 1, by simp, by simp, by simp [hp.eq_one_of_map_eq_one _ e]⟩
  | insert i s hi ih =>
    have hne {j} (hj : j ∈ s) : j ≠ i := fun h => hi (h ▸ hj)
    rw [Finset.prod_insert hi] at e
    obtain ⟨N, F, H, hF, hH, hc, h1, h2, h3⟩ := exists_mul_eq hp (hf i) (monic_prod_of_monic _ _ fun i _ => hf i) e
      (.prod_right fun j hj => c (hne hj).symm)
    obtain ⟨M, E, h4, h5, h6⟩ := ih hH h3
    have hc' : ∀ j ∈ s, IsCoprime (F.map (M.hom : N.B →+* M.B)) (E j) :=
      IsCoprime.prod_right_iff.1 (h6 ▸ hc.map (mapRingHom (M.hom : N.B →+* M.B)))
    refine ⟨N.trans M, Function.update E i (F.map (M.hom : N.B →+* M.B)), ?_, ?_, ?_⟩
    · simp +contextual [hne, h4, hF.map, Polynomial.map_map, point_comp, h2]
    · simp +contextual [hne, h5, hc', fun j hj => (hc' j hj).symm]
    · rw [Finset.prod_insert hi, Finset.prod_update_of_notMem hi, ← h6, Function.update_self,
        ← Polynomial.map_mul, ← h1, Polynomial.map_map]
      rfl

end EtaleNhd

theorem exists_section {O : Type} (K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K]
    [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] [Algebra k O] {t : O →ₐ[k] k}
    [IsLocalHom (t : O →+* k)] (N : EtaleNhd t) :
    ∃ σ : N.B →ₐ[k] O, σ.comp N.hom = .id k O ∧ t.comp σ = N.point := by
  algebraize [N.hom.toRingHom]
  have : Algebra.Etale O N.B := N.etale
  have := RingHom.ker_isPrime N.point
  obtain ⟨f, hf, ⟨⟨P⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := O) (RingHom.ker N.point)
  let _ := t.toRingHom.toAlgebra
  let M := EtaleNhd.away (t := N.point) hf
  let s : Localization.Away f →ₐ[O] k := ⟨M.point, (N.trans M).point_hom⟩
  have hs : P.f.Splits := .of_splits_map_of_injective (IsFractionRing.injective O K) (IsAlgClosed.splits _)
    fun a ha => IsIntegrallyClosed.isIntegral_iff.1 ⟨P.f, P.monic_f, (mem_aroots'.1 ha).2⟩
  have hx := P.hasMap.map s
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ P.f.roots, s P.x = algebraMap O k a := by
    have := hx.1
    rw [hs.eq_prod_roots_of_monic P.monic_f] at this
    simpa only [map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map,
      Function.comp, map_sub, aeval_X, aeval_C, sub_eq_zero] using this
  have hP : P.HasMap a := ⟨(mem_roots'.1 ha).2, .of_map (t : O →+* k) _ (by
    have := hx.2
    rwa [ha', aeval_algebraMap_apply] at this)⟩
  let σ := (P.lift a hP).comp P.equivRing.toAlgHom
  have : (Algebra.ofId O k).comp σ = s := P.hom_ext (by simp [σ, ha'])
  exact ⟨(σ.restrictScalars k).comp M.hom, AlgHom.ext σ.commutes,
    AlgHom.ext fun b => (DFunLike.congr_fun this _).trans (M.point_hom b)⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz

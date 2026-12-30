import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields

variable {p : ℕ} [Fact p.Prime]

theorem height_comap_eq {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] (φ : A →+* B)
    (hφ : Function.Surjective φ) (a : A) (ha : a ∈ nonZeroDivisors A) (h0 : φ a = 0)
    (hker : RingHom.ker φ ≤ (Ideal.span {a}).radical) (Q : Ideal B) [Q.IsPrime] :
    (Q.comap φ).height = Q.height + 1 := by
  have haQ : a ∈ Q.comap φ := by simp [h0]
  apply le_antisymm
  · refine (Ideal.height_le_height_add_one_of_mem haQ).trans ?_
    gcongr
    set q := Ideal.Quotient.mk (Ideal.span {a}) with hq
    have hP : ((Q.comap φ).map q).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact haQ)
    set ψ : A ⧸ Ideal.span {a} →+* B := Ideal.Quotient.lift _ φ
      (fun x hx => by
        have : Ideal.span {a} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).2 h0
        exact this hx) with hψ
    have sψ : Function.Surjective ψ := Ideal.Quotient.lift_surjective_of_surjective _ _ hφ
    have kψ : RingHom.ker ψ ≤ nilradical (A ⧸ Ideal.span {a}) := by
      intro y hy
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨m, hm⟩ := hker (show y ∈ RingHom.ker φ from hy)
      exact ⟨m, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hm⟩
    let F : {J : Ideal (A ⧸ Ideal.span {a}) // J.IsPrime} → {J : Ideal B // J.IsPrime} := fun J =>
      ⟨J.1.map ψ, by have := J.2; exact Ideal.map_isPrime_of_surjective sψ (kψ.trans (nilradical_le_prime J.1))⟩
    have back : ∀ J : {J : Ideal (A ⧸ Ideal.span {a}) // J.IsPrime}, (F J).1.comap ψ = J.1 := fun J => by
      have := J.2
      show (J.1.map ψ).comap ψ = J.1
      rw [Ideal.comap_map_of_surjective ψ sψ, sup_eq_left]
      exact kψ.trans (nilradical_le_prime J.1)
    let f : PrimeSpectrum (A ⧸ Ideal.span {a}) → PrimeSpectrum B := fun J => ⟨(F ⟨J.1, J.2⟩).1, (F ⟨J.1, J.2⟩).2⟩
    have mono : StrictMono f := by
      intro J K h
      have h' : J.1 < K.1 := h
      refine lt_of_le_of_ne (show (F ⟨J.1, J.2⟩).1 ≤ (F ⟨K.1, K.2⟩).1 from Ideal.map_mono h'.le) fun e => h'.ne ?_
      have e' : (F ⟨J.1, J.2⟩).1 = (F ⟨K.1, K.2⟩).1 := congrArg PrimeSpectrum.asIdeal e
      exact (back ⟨J.1, J.2⟩).symm.trans ((congrArg (Ideal.comap ψ) e').trans (back ⟨K.1, K.2⟩))
    have := Order.height_le_height_apply_of_strictMono f mono ⟨_, hP⟩
    have e : f ⟨_, hP⟩ = ⟨Q, inferInstance⟩ := PrimeSpectrum.ext (by
      show ((Q.comap φ).map q).map ψ = Q
      rw [Ideal.map_map, show ψ.comp q = φ from RingHom.ext fun x => rfl]
      exact Ideal.map_comap_of_surjective φ hφ Q)
    rw [e] at this
    rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this
    exact this
  · have : IsNoetherianRing B := isNoetherianRing_of_surjective A B φ hφ
    obtain ⟨l, hl, hlen⟩ := Q.exists_ltSeries_length_eq_height
    let g : PrimeSpectrum B → PrimeSpectrum A := fun J => ⟨J.1.comap φ, inferInstance⟩
    have mono : StrictMono g := fun J K h =>
      lt_of_le_of_ne (show J.1.comap φ ≤ K.1.comap φ from Ideal.comap_mono (le_of_lt h)) fun e => h.ne
        (PrimeSpectrum.ext (Ideal.comap_injective_of_surjective φ hφ (congrArg PrimeSpectrum.asIdeal e)))
    let l' := l.map g mono
    have := l'.head.2
    obtain ⟨M, hM, le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := l'.head.1) bot_le
    have haM : a ∉ M := fun k => by
      have := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hM
      exact Set.disjoint_left.1 this k ha
    have lt : (⟨M, hM.1.1⟩ : PrimeSpectrum A) < l'.head := lt_of_le_of_ne le fun e => haM (by
      have e' : M = l'.head.1 := congrArg PrimeSpectrum.asIdeal e
      rw [e']
      show a ∈ l.head.1.comap φ
      simp [h0])
    have h := Order.length_le_height_last (p := l'.cons _ lt)
    rw [RelSeries.last_cons] at h
    have e : l'.last = ⟨Q.comap φ, inferInstance⟩ := PrimeSpectrum.ext (by
      show l.last.1.comap φ = Q.comap φ
      rw [hl])
    rw [e] at h
    simp only [RelSeries.cons_length, l', LTSeries.map_length, Nat.cast_add, Nat.cast_one, hlen] at h
    rw [← PrimeSpectrum.height_eq_orderHeight] at h
    exact h

abbrev Tq (Γ : Type) [CommGroup Γ] : Type := Γ ⧸ CommGroup.torsion Γ

variable {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

instance : IsMulTorsionFree (Tq Γ) := by
  rw [CommGroup.isMulTorsionFree_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at e
  obtain ⟨m, hm, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 e
  exact (QuotientGroup.eq_one_iff g).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n * m, Nat.mul_pos hn hm, by rw [pow_mul, e']⟩)

variable (Γ) in
def tq : Γ →ₜ* Tq Γ := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

theorem torsionQuotient_surjective : Function.Surjective (tq Γ) := QuotientGroup.mk_surjective

theorem torsion_pow (g : Γ) (hg : IsOfFinOrder g) : ∃ n : ℕ, g ^ p ^ n = 1 := by
  have := (IsFiniteZpModule.finite_torsion (p := p) (G := Γ))
  have fin : ((CommGroup.torsion Γ : Set Γ) \ {1}).Finite :=
    (Set.toFinite (CommGroup.torsion Γ : Set Γ)).subset Set.sdiff_subset
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup Γ, (U : Set Γ) ⊆ ((CommGroup.torsion Γ : Set Γ) \ {1})ᶜ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isClosed_compl_iff.1 (by simpa using fin.isClosed)) (by simp)
      |>.elim fun U h => ⟨U.toOpenSubgroup, h⟩
  obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem (p := p) U g
  refine ⟨n, by_contra fun k => hU hn ⟨?_, k⟩⟩
  exact hg.pow

section coefficients
variable {A k : Type} [CommRing A] [Field k] [CharP k p] [PComplete p A] (f : A →+* k)
include p

variable (Γ) in
def redHom : Iwasawa A Γ →+* Iwasawa k (Tq Γ) := (push k (tq Γ)).toRingHom.comp (mapCoeff Γ f)

theorem redHom_surjective (hf : Function.Surjective f) : Function.Surjective (redHom Γ f) :=
  (push_surjective (p := p) (torsionQuotient_surjective (Γ := Γ))).comp (mapCoeff_surjective (p := p) hf)

theorem redHom_natCast : redHom Γ f (p : Iwasawa A Γ) = 0 := by
  rw [map_natCast]; exact CharP.cast_eq_zero _ _

theorem redHom_of (g : Γ) : redHom Γ f (of A g) = of k (tq Γ g) := by
  simp [redHom]

theorem ker_redHom_le (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {(p : A)}) :
    RingHom.ker (redHom Γ f) ≤ (Ideal.span {(p : Iwasawa A Γ)}).radical := by
  intro x hx
  have h1 : mapCoeff Γ f x ∈ RingHom.ker (push k (tq Γ)) := hx
  rw [ker_push] at h1
  have h2 : augIdeal k {g | tq Γ g = 1} ≤ (augIdeal A {g | tq Γ g = 1}).map (mapCoeff Γ f) := by
    refine augIdeal_le.2 fun g hg => ?_
    have := Ideal.mem_map_of_mem (mapCoeff Γ f) (of_sub_one_mem_augIdeal (A := A) hg)
    simpa using this
  obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ (mapCoeff_surjective hf)).1 (h2 h1)
  have hker : RingHom.ker (mapCoeff Γ f) = Ideal.span {(p : Iwasawa A Γ)} := by
    rw [ker_mapCoeff f (by rw [hk]; exact ⟨{(p : A)}, by simp⟩), hk, Ideal.map_span, Set.image_singleton, map_natCast]
  have hxy : x - y ∈ Ideal.span {(p : Iwasawa A Γ)} := by
    rw [← hker, RingHom.mem_ker, map_sub, e, sub_self]
  have hy' : y ∈ (Ideal.span {(p : Iwasawa A Γ)}).radical := by
    refine (augIdeal_le.2 fun g hg => ?_ : augIdeal A {g | tq Γ g = 1} ≤ _) hy
    obtain ⟨n, hn⟩ := torsion_pow (p := p) g ((QuotientGroup.eq_one_iff g).1 hg)
    refine ⟨p ^ n, hker.le ?_⟩
    rw [RingHom.mem_ker, map_pow, map_sub, map_one, mapCoeff_of]
    rw [sub_pow_char_pow, ← map_pow, hn, one_pow, map_one, sub_self]
  simpa using add_mem (Ideal.le_radical hxy) hy'

theorem height_comap_redHom [IsNoetherianRing A] (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {(p : A)})
    (hp : (p : A) ∈ nonZeroDivisors A) (Q : Ideal (Iwasawa k (Tq Γ))) [Q.IsPrime] :
    (Q.comap (redHom Γ f)).height = Q.height + 1 :=
  height_comap_eq _ (redHom_surjective f hf) _ (by simpa using algebraMap_mem_nonZeroDivisors (G := Γ) hp) (redHom_natCast f)
    (ker_redHom_le f hf hk) Q

theorem redHom_comp {B : Type} [CommRing B] [PComplete p B] (g : B →+* A) :
    (redHom Γ f).comp (mapCoeff Γ g) = redHom Γ (f.comp g) := by
  refine RingHom.ext fun x => ?_
  simp [redHom, mapCoeff_mapCoeff]

theorem redHom_map {l : Type} [Field l] [CharP l p] (j : k →+* l) :
    (mapCoeff (Tq Γ) j).comp (redHom Γ f) = redHom Γ (j.comp f) := by
  refine RingHom.ext fun x => ?_
  simp [redHom, push_mapCoeff, mapCoeff_mapCoeff]

end coefficients

section fibre
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
variable {k l : Type} [Field k] [Field l] [CharP k p] [CharP l p]
include p

theorem maximalIdeal_le_map (j : k →+* l) :
    maximalIdeal (Iwasawa l G) ≤ (maximalIdeal (Iwasawa k G)).map (mapCoeff G j) := by
  have h : maximalIdeal (Iwasawa l G) = RingHom.ker (aug l G) := by
    ext x
    rw [maximalIdeal_eq, mem_adicIdeal, RingHom.mem_ker, maximalIdeal_eq_bot, Ideal.mem_bot]
  rw [h, ker_aug]
  refine augIdeal_le.2 fun g _ => ?_
  have : of k g - 1 ∈ maximalIdeal (Iwasawa k G) := by
    rw [maximalIdeal_eq, mem_adicIdeal, maximalIdeal_eq_bot, Ideal.mem_bot]; simp
  simpa using Ideal.mem_map_of_mem (mapCoeff G j) this

theorem height_comap_le (j : k →+* l) (Q : Ideal (Iwasawa l G)) [Q.IsPrime] :
    (Q.comap (mapCoeff G j)).height ≤ Q.height := by
  let _ := (mapCoeff G j).toAlgebra
  have : IsLocalHom (algebraMap (Iwasawa k G) (Iwasawa l G)) := isLocalHom_mapCoeff (p := p) j
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (A := Iwasawa l G)
  obtain ⟨r, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  have hflat : Module.Flat (Iwasawa k G) (Iwasawa l G) := by
    refine RegularLocalRings.flat (A := Iwasawa k G) (B := Iwasawa l G) ?_
    have htop : (maximalIdeal (Iwasawa k G)).map (algebraMap (Iwasawa k G) (Iwasawa l G)) = maximalIdeal (Iwasawa l G) :=
      le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit (algebraMap (Iwasawa k G) (Iwasawa l G)) x hx) (maximalIdeal_le_map (p := p) j)
    rw [htop, ArtinAllFields.BaseChange₃.ringKrullDim_iwasawa k e, ArtinAllFields.BaseChange₃.ringKrullDim_iwasawa l e]
    rw [ringKrullDim_eq_zero_of_field k, ringKrullDim_eq_zero_of_field l,
      ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (maximalIdeal.isMaximal _))]
    simp
  have : (Q).LiesOver (Q.comap (mapCoeff G j)) := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.comap (mapCoeff G j)) Q]
  exact le_self_add

end fibre

section combined
variable {A k : Type} [CommRing A] [Field k] [CharP k p] [PComplete p A] (f : A →+* k)
include p

theorem height_comap_redHom_le (j : ℤ_[p] →+* k) (Q : Ideal (Iwasawa k (Tq Γ))) [Q.IsPrime] :
    (Q.comap (redHom Γ j)).height ≤ Q.height + 1 := by
  have hle : RingHom.ker (PadicInt.toZMod (p := p)) ≤ RingHom.ker j := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  let i : ZMod p →+* k := RingHom.liftOfSurjective (PadicInt.toZMod (p := p)) (ZMod.ringHom_surjective _) ⟨j, hle⟩
  have e : j = i.comp PadicInt.toZMod := (RingHom.liftOfRightInverse_comp _ _ _ ⟨j, hle⟩).symm
  rw [e, ← redHom_map, ← Ideal.comap_comap, height_comap_redHom PadicInt.toZMod
    (ZMod.ringHom_surjective _) (by rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne p)))]
  gcongr
  exact height_comap_le i Q

end combined

end ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness

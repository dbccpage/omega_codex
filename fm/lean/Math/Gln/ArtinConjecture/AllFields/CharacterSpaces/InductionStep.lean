import Gln.ArtinConjecture.AllFields.CharacterSpaces.Hironaka
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinAllFields.Common
open IsLocalRing Ideal RingTheory.Sequence
variable {A B : Type} [CommRing A] [CommRing B]

section flat
open TensorProduct
variable [Algebra A B] [Module.Flat A B]

theorem mem_map_inf {I J : Ideal A} {y : B} (hI : y ∈ I.map (algebraMap A B)) (hJ : y ∈ J.map (algebraMap A B)) :
    y ∈ (I ⊓ J).map (algebraMap A B) := by
  let f := I.mkQ.prod J.mkQ
  have H : ∀ (K : Ideal A) (m : (A ⧸ I) × (A ⧸ J)), (∀ a ∈ K, a • m = 0) → y ∈ K.map (algebraMap A B) → y ⊗ₜ[A] m = 0 := by
    intro K m hm hy
    rw [← Submodule.restrictScalars_mem A, ← smul_top_eq_map] at hy
    exact Submodule.smul_induction_on (p := fun y => y ⊗ₜ[A] m = 0) hy (fun a ha b _ => by rw [smul_tmul, hm a ha, tmul_zero])
      fun a b h h' => by rw [add_tmul, h, h', add_zero]
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact B f.exact_subtype_ker_map (y ⊗ₜ 1)).1 (by
    rw [LinearMap.lTensor_tmul, show f 1 = (1, 0) + (0, 1) by simp [f], tmul_add, H I _ _ hI, H J _ _ hJ, add_zero] <;>
    · intro a ha
      simp only [Prod.smul_mk]
      simpa [Algebra.smul_def, Quotient.eq_zero_iff_mem] using ha)
  rw [show y = TensorProduct.rid A B (y ⊗ₜ 1) by simp, ← hz]
  clear hz
  induction z with
  | zero => simp
  | tmul b a =>
    have : a.1 ∈ I ⊓ J := (by simp [f] : LinearMap.ker f = I ⊓ J).le a.2
    simpa [Algebra.smul_def] using mul_mem_right b _ (mem_map_of_mem (algebraMap A B) this)
  | add a b h h' => simpa using Ideal.add_mem _ h h'

theorem Apart.flat [IsNoetherianRing A] {I K X : Ideal A} (h : Apart I K X) {y : B} (hy : y ∈ X.map (algebraMap A B))
    (hK : ∀ k ∈ K, algebraMap A B k * y ∈ I.map (algebraMap A B)) : y ∈ I.map (algebraMap A B) := by
  classical
  have H : ∀ s : Finset A, (∀ k ∈ s, k ∈ K) → y ∈ (X ⊓ I.colon s).map (algebraMap A B) := fun s hs => by
    induction s using Finset.induction_on with
    | empty => simpa using hy
    | insert k s _ ih =>
      rw [Finset.forall_mem_insert] at hs
      refine map_mono ?_ (mem_map_inf (ih hs.2) (ArtinSoluble.FlatColon.mem (J := I.colon {k}) (by simp [mul_comm]) (hK k hs.1)))
      intro a
      simp +contextual [Submodule.mem_colon]
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian K
  refine map_mono (I := X ⊓ I.colon s) (fun a ha => h a ha.1 fun k hk => ?_) (H s fun k hk => subset_span hk)
  rw [mul_comm]
  exact Submodule.mem_colon.1 (Submodule.colon_span.ge ha.2) k hk
end flat

theorem isPrime_of_regular {X : Ideal A} (h : IsRegularLocalRing (A ⧸ X)) : X.IsPrime :=
  (Quotient.isDomain_iff_prime X).1 (RegularLocalRings.isDomain _)

theorem isLocalRing_quot [IsLocalRing A] {X : Ideal A} (h : X ≠ ⊤) : IsLocalRing (A ⧸ X) :=
  have := Quotient.nontrivial_iff.2 h
  .of_surjective' _ Ideal.Quotient.mk_surjective

theorem regular_cut [IsLocalRing A] {X : Ideal A} (h : IsRegularLocalRing (A ⧸ X)) {a : A} (m : a ∈ maximalIdeal A)
    (n : a ∉ X ⊔ maximalIdeal A ^ 2) : IsRegularLocalRing (A ⧸ X ⊔ span {a}) := by
  have e := map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := X))
  have : RegularLocalRings.Indep fun _ : Unit => Ideal.Quotient.mk X a := ⟨fun _ => e ▸ mem_map_of_mem _ m, fun c hc i u => n (by
    rwa [Fintype.sum_unique, unit_mul_mem_iff_mem _ u, ← e, ← Ideal.map_pow, mem_quotient_iff_mem_sup, sup_comm] at hc)⟩
  have := this.quotient
  exact .of_ringEquiv ((quotEquivOfEq (I := span (Set.range fun _ : Unit => Ideal.Quotient.mk X a)) (by simp [map_span])).trans
    (DoubleQuot.quotQuotEquivQuotSup X (span {a})))

theorem regular_of_cut [IsLocalRing A] [IsNoetherianRing A] {X : Ideal A} {a : A} (h : IsRegularLocalRing (A ⧸ X ⊔ span {a}))
    (n : ∀ r, a * r ∈ X → r ∈ X) : IsRegularLocalRing (A ⧸ X) := by
  have := isLocalRing_quot (ne_top_of_le_ne_top (isPrime_of_regular h).ne_top le_sup_left)
  have : IsRegularLocalRing ((A ⧸ X) ⧸ ofList [Ideal.Quotient.mk X a]) :=
    .of_ringEquiv ((DoubleQuot.quotQuotEquivQuotSup X (span {a})).symm.trans (quotEquivOfEq (by simp [map_span])))
  refine RegularLocalRings.of_quotient (l := [Ideal.Quotient.mk X a]) ((isWeaklyRegular_singleton_iff _ _).2 ?_)
  exact Ideal.Quotient.mk_surjective.forall₂.2 fun r s h => Ideal.Quotient.eq.2 (n _ (by rw [mul_sub]; exact Ideal.Quotient.eq.1 h))

structure IsSheet (I K 𝔟 X : Ideal A) : Prop where
  le : I ≤ X
  regular : IsRegularLocalRing (A ⧸ X)
  agree : ∃ k : ℕ, 𝔟 ^ k * K ≤ I
  off : ¬ 𝔟 ≤ X
  apart : Apart I K X

theorem IsSheet.mem_iff {I K 𝔟 X : Ideal A} (h : IsSheet I K 𝔟 X) {r : A} : r ∈ X ↔ ∃ k : ℕ, ∀ b ∈ 𝔟 ^ k, b * r ∈ I := by
  have P := isPrime_of_regular h.regular
  refine ⟨fun hr => h.agree.imp fun k hk b hb => h.apart _ (X.mul_mem_left b hr) fun c hc => ?_, fun ⟨k, hk⟩ => ?_⟩
  · convert I.mul_mem_right r (hk (mul_mem_mul hb hc)) using 1; ring
  · obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 h.off
    exact (P.mem_or_mem (h.le (hk _ (pow_mem_pow hb k)))).resolve_left fun h => n (P.mem_of_pow_mem k h)

theorem Apart.of_minimalPrimes [IsNoetherianRing A] {I K X : Ideal A} [IsCM (A ⧸ I)]
    (h : ∀ P ∈ I.minimalPrimes, K ≤ P → ∀ a ∈ X, ∃ s ∉ P, s * a ∈ I) : Apart I K X := fun a ha hK =>
  IsCM.mem_of_minimalPrimes I fun P hP => by
    by_cases le : K ≤ P
    · exact h P hP le a ha
    · obtain ⟨k, hk, n⟩ := SetLike.not_le_iff_exists.1 le
      exact ⟨k, n, hK k hk⟩

theorem agree_iSup [IsNoetherianRing A] {ι : Type} {I 𝔟 : Ideal A} {K : ι → Ideal A} (h : ∀ i, ∃ k : ℕ, 𝔟 ^ k * K i ≤ I) :
    ∃ k : ℕ, 𝔟 ^ k * ⨆ i, K i ≤ I := by
  choose k hk using h
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian (⨆ i, K i))) K le_rfl
  refine ⟨s.sup k, (mul_mono_right hs).trans ?_⟩
  simp only [Ideal.mul_iSup]
  exact iSup₂_le fun i hi => (mul_mono_left (pow_le_pow_right (Finset.le_sup hi))).trans (hk i)

variable [IsLocalRing A]

structure Smooth (g : A →+* B) (V : Ideal B) : Prop where
  flat : ((Ideal.Quotient.mk V).comp g).Flat
  fibre : IsRegularLocalRing (B ⧸ V ⊔ (maximalIdeal A).map g)

namespace Smooth
variable {g : A →+* B} {V : Ideal B} {I K X : Ideal A}

omit [IsLocalRing A] in
theorem mk_mem {y : B} : Ideal.Quotient.mk V y ∈ I.map ((Ideal.Quotient.mk V).comp g) ↔ y ∈ V ⊔ I.map g := by
  rw [← map_map, mem_quotient_iff_mem_sup, sup_comm]

theorem mem (h : Smooth g V) {a : A} (ha : ∀ x, a * x ∈ I → x ∈ I) {y : B} (hy : g a * y ∈ V ⊔ I.map g) : y ∈ V ⊔ I.map g := by
  let _ := ((Ideal.Quotient.mk V).comp g).toAlgebra
  have : Module.Flat A (B ⧸ V) := h.flat
  exact mk_mem.1 (ArtinSoluble.FlatColon.mem (C := B ⧸ V) ha (mk_mem.2 hy))

variable [IsNoetherianRing A]

theorem apart (h : Smooth g V) (H : Apart I K X) : Apart (V ⊔ I.map g) (K.map g) (V ⊔ X.map g) := fun y hy hK => by
  let _ := ((Ideal.Quotient.mk V).comp g).toAlgebra
  have : Module.Flat A (B ⧸ V) := h.flat
  exact mk_mem.1 (H.flat (B := B ⧸ V) (mk_mem.2 hy) fun k hk => mk_mem.2 (hK _ (mem_map_of_mem g hk)))

variable [IsLocalRing B] [IsNoetherianRing B]

theorem regular (h : Smooth g V) (hX : IsRegularLocalRing (A ⧸ X)) : IsRegularLocalRing (B ⧸ V ⊔ X.map g) := by
  induction X using IsNoetherian.induction with | _ X ih =>
  have P := isPrime_of_regular hX
  by_cases le : maximalIdeal A ≤ X ⊔ maximalIdeal A ^ 2
  · obtain rfl : X = maximalIdeal A := (le_maximalIdeal P.ne_top).antisymm
      (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) (by rwa [sq] at le))
    exact h.fibre
  obtain ⟨a, m, n⟩ := SetLike.not_le_iff_exists.1 le
  have n' : a ∉ X := fun h => n (mem_sup_left h)
  have := ih (X ⊔ span {a}) (left_lt_sup.2 (by rwa [span_singleton_le_iff_mem])) (regular_cut hX m n)
  rw [Ideal.map_sup, map_span, Set.image_singleton, ← sup_assoc] at this
  exact regular_of_cut this fun r => h.mem fun x hx => (P.mem_or_mem hx).resolve_left n'

theorem cut (h : Smooth g V) {L : B} (m : L ∈ maximalIdeal B) (n : L ∉ V ⊔ (maximalIdeal A).map g ⊔ maximalIdeal B ^ 2) :
    Smooth g (V ⊔ span {L}) ∧ ∀ (I : Ideal A) y, L * y ∈ V ⊔ I.map g → y ∈ V ⊔ I.map g := by
  let _ := ((Ideal.Quotient.mk V).comp g).toAlgebra
  have : Module.Flat A (B ⧸ V) := h.flat
  have P := isPrime_of_regular h.fibre
  have := isLocalRing_quot (ne_top_of_le_ne_top P.ne_top le_sup_left)
  have ne : (maximalIdeal A).map (algebraMap A (B ⧸ V)) ≠ ⊤ := fun e => P.one_notMem (mk_mem.1 ((eq_top_iff_one _).1 e))
  have : IsLocalHom (algebraMap A (B ⧸ V)) := ((local_hom_TFAE _).out 3 1).1 (le_maximalIdeal ne)
  have hc : ∀ y, Ideal.Quotient.mk V L * y ∈ (maximalIdeal A).map (algebraMap A (B ⧸ V)) → y ∈ (maximalIdeal A).map (algebraMap A (B ⧸ V)) :=
    Ideal.Quotient.mk_surjective.forall.2 fun y hy =>
      mk_mem.2 ((P.mem_or_mem ((mk_mem (y := L * y)).1 hy)).resolve_left fun h => n (mem_sup_left h))
  refine ⟨⟨?_, by rw [sup_right_comm]; exact regular_cut h.fibre m n⟩, fun I y hy =>
    mk_mem.1 (ArtinSoluble.FlatColon.regular ne hc (mk_mem.2 hy))⟩
  have := (IsCM.flat_quotient (A := A) (l := [Ideal.Quotient.mk V L])
    ((isWeaklyRegular_singleton_iff _ _).2 ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 hc))).2
  let e : (B ⧸ V) ⧸ ofList [Ideal.Quotient.mk V L] ≃+* B ⧸ V ⊔ span {L} :=
    (quotEquivOfEq (by simp [map_span])).trans (DoubleQuot.quotQuotEquivQuotSup V (span {L}))
  exact (RingHom.flat_algebraMap_iff.2 this).comp (.of_bijective (f := e.toRingHom) e.bijective)
end Smooth

variable [IsLocalRing B]

structure IsPair (W : Ideal B) (L L' : B) : Prop where
  mem : L ∈ maximalIdeal B
  mem' : L' ∈ maximalIdeal B
  indep : ∀ a b, a * L + b * L' ∈ W ⊔ maximalIdeal B ^ 2 → a ∈ maximalIdeal B ∧ b ∈ maximalIdeal B

theorem IsPair.add_mul {W : Ideal B} {L L' : B} (h : IsPair W L L') (c : B) : IsPair W (L + c * L') L' :=
  ⟨Ideal.add_mem _ h.mem (mul_mem_left _ _ h.mem'), h.mem', fun a b e =>
    have := h.indep a (a * c + b) (by convert e using 1; ring)
    ⟨this.1, (Ideal.add_mem_iff_right _ (mul_mem_right _ _ this.1)).1 this.2⟩⟩

theorem IsPair.sup_eq {W W' : Ideal B} {L L' M M' : B} (h : IsPair W' L L') (le : W ≤ W') (m : M ∈ maximalIdeal B)
    (m' : M' ∈ maximalIdeal B) (hL : L ∈ W ⊔ span {M, M'}) (hL' : L' ∈ W ⊔ span {M, M'}) : W ⊔ span {M, M'} = W ⊔ span {L, L'} := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left (span_le.2 (Set.pair_subset hL hL')))
  simp only [Submodule.mem_sup, mem_span_pair] at hL hL'
  obtain ⟨w, hw, _, ⟨a, b, rfl⟩, rfl⟩ := hL
  obtain ⟨w', hw', _, ⟨c, d, rfl⟩, rfl⟩ := hL'
  have hW : ∀ u v, u * w + v * w' ∈ W := fun u v => W.add_mem (W.mul_mem_left u hw) (W.mul_mem_left v hw')
  have H : ∀ u v, u * a + v * c ∈ maximalIdeal B → u * b + v * d ∈ maximalIdeal B → u ∈ maximalIdeal B ∧ v ∈ maximalIdeal B :=
    fun u v h1 h2 => h.indep u v (by
      rw [sq]
      exact Submodule.mem_sup.2 ⟨_, le (hW u v), _, Ideal.add_mem _ (mul_mem_mul h1 m) (mul_mem_mul h2 m'), by ring⟩)
  have u : IsUnit (d * a + -b * c) := by
    by_contra n
    have n : d * a + -b * c ∈ maximalIdeal B := n
    have h1 := H d (-b) n (by convert (maximalIdeal B).zero_mem; ring)
    have h2 := H (-c) a (by convert (maximalIdeal B).zero_mem; ring) (by convert n using 1; ring)
    exact (H 1 0 (by simpa using h2.2) (by simpa using h1.2)).1 isUnit_one
  refine span_le.2 (Set.pair_subset ((unit_mul_mem_iff_mem _ u).1 ?_) ((unit_mul_mem_iff_mem _ u).1 ?_))
  · exact Submodule.mem_sup.2 ⟨_, hW (-d) b, _, mem_span_pair.2 ⟨d, -b, rfl⟩, by ring⟩
  · exact Submodule.mem_sup.2 ⟨_, hW c (-a), _, mem_span_pair.2 ⟨-c, a, rfl⟩, by ring⟩

theorem IsSheet.step [IsNoetherianRing A] [IsNoetherianRing B] {I K 𝔟 X : Ideal A} (H : IsSheet I K 𝔟 X) {g : A →+* B}
    {V J K' 𝔟' : Ideal B} (sm : Smooth g V) {L L' t q : B} (hL : IsPair (V ⊔ (maximalIdeal A).map g) L L')
    (cut : J ⊔ span {t} = V ⊔ span {L} ⊔ I.map g) (ann : J.colon {t} ⊔ span {t} = J ⊔ span {t} ⊔ span {L'})
    (cm : IsCM (B ⧸ J)) (flat : ∀ r, q * r ∈ J → r ∈ J) (hK : K.map g ≤ K' ⊔ span {t}) (hq : q * L' ∈ K' ⊔ span {t})
    (agree : ∃ k : ℕ, 𝔟' ^ k * K' ≤ J)
    (bd : ∀ P Q : Ideal B, P.IsPrime → Q.IsPrime → J ≤ P → P ≤ Q → t ∉ P → t ∈ Q → 𝔟' ≤ P → 𝔟.map g ≤ Q) :
    ∃ X', IsSheet J K' 𝔟' X' ∧ t ∉ X' ∧ X' ⊔ span {t} = V ⊔ X.map g ⊔ span {L, L'} := by
  have s1 := (sm.cut hL.mem fun h => (hL.indep 1 0 (by simpa using h)).1 isUnit_one).1
  obtain ⟨s2, nz⟩ := s1.cut hL.mem' fun h => by
    rw [sup_right_comm V, sup_right_comm, mem_sup_span] at h
    obtain ⟨r, hr⟩ := h
    exact (hL.indep (-r) 1 (by convert hr using 1; ring)).2 isUnit_one
  have hc : ∀ r, r ∈ J.colon {t} ↔ t * r ∈ J := by simp [mul_comm]
  have depth : ∀ r, t * r ∈ J → L' * r ∈ J → r ∈ J := fun r h1 h2 => IsCM.mem_of_minimalPrimes J fun P hP => by
    by_cases ht : t ∈ P
    · refine ⟨L', fun h => ?_, h2⟩
      have : P ∈ (J ⊔ span {t}).minimalPrimes := ⟨⟨hP.1.1, sup_le hP.1.2 ((span_singleton_le_iff_mem _).2 ht)⟩,
        fun Q hQ => hP.2 ⟨hQ.1, le_sup_left.trans hQ.2⟩⟩
      obtain ⟨y, n, hy⟩ := exists_mul_mem_of_mem_minimalPrimes (cut ▸ this) h
      exact n (nz I y hy)
    · exact ⟨t, ht, h1⟩
  have kill : ∀ {N K : Ideal B} {a r : B}, a ∈ K ⊔ span {t} → t * r ∈ N → (∀ k ∈ K, k * r ∈ N) → a * r ∈ N := fun {N K a r} ha h1 h2 => by
    obtain ⟨s, hs⟩ := mem_sup_span.1 ha
    convert N.add_mem (h2 _ hs) (N.mul_mem_left s h1) using 1; ring
  have treg : ∀ r, t * r ∈ J.colon {t} → r ∈ J.colon {t} := fun r h => by
    rw [hc] at h ⊢
    refine depth _ h (kill (ann.ge (mem_sup_right (mem_span_singleton_self _))) h fun k hk => ?_)
    convert J.mul_mem_right r ((hc k).1 hk) using 1; ring
  rw [cut, sup_right_comm _ (I.map g)] at ann
  rw [sup_right_comm V, span_insert, ← sup_assoc]
  generalize V ⊔ span {L} ⊔ span {L'} = W at ann s2
  have reg := s2.regular H.regular
  have pe := isPrime_of_regular reg
  have := RegularLocalRings.ufd (B ⧸ W ⊔ X.map g)
  obtain ⟨le, te⟩ := sup_le_iff.1 (ann.le.trans (sup_le_sup_left (map_mono H.le) W))
  rw [span_singleton_le_iff_mem] at te
  have off : ∀ P : Ideal B, P.IsPrime → J.colon {t} ≤ P → P ≤ W ⊔ X.map g → t ∉ P → ¬ 𝔟' ≤ P := fun P hP h1 h2 h3 h4 => by
    obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 H.off
    refine pe.one_notMem (s2.mem (a := b) (fun x hx => ((isPrime_of_regular H.regular).mem_or_mem hx).resolve_left n) ?_)
    exact mul_mem_right _ _ (bd P _ hP pe (le_colon.trans h1) h2 h3 te h4 (mem_map_of_mem g hb))
  obtain ⟨P, hP, Pe⟩ := exists_minimalPrimes_le le
  obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 <| off P hP.1.1 hP.1.2 Pe fun h => by
    obtain ⟨y, n, hy⟩ := exists_mul_mem_of_mem_minimalPrimes hP h
    exact n (treg y hy)
  obtain ⟨k, hk⟩ := agree
  obtain ⟨X', h1, h2, h3, h4⟩ := hironaka (K := K') le te treg (fun a ha h => ann.ge <| s2.apart H.apart a ha fun c hc =>
      ann.le (kill (hK hc) (mem_sup_right (mem_span_singleton.2 ⟨a, rfl⟩)) h))
    (u := b ^ k) (fun h => n (hP.1.1.mem_of_pow_mem k (hP.1.2 h))) fun c hc => le_colon (hk (mul_mem_mul_rev (pow_mem_pow hb k) hc))
  have reg' := regular_of_cut (h3 ▸ reg) h2
  have p' := isPrime_of_regular reg'
  have tn : t ∉ X' := fun h => p'.one_notMem (h2 1 (by simpa))
  refine ⟨X', ⟨le_colon.trans h1, reg', ⟨k, hk⟩, off X' p' h1 (le_sup_left.trans h3.le) tn, fun a ha h => ?_⟩, tn, h3⟩
  have := (hc a).1 (h4 a ha fun c hc => le_colon (h c hc))
  exact depth a this (flat _ (mul_assoc q L' a ▸ kill hq this h))

end ArtinAllFields.Common

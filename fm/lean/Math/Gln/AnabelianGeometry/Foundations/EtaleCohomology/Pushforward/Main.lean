import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.ConjugatePairs
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.GaloisSurjectivity
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardStratum
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ RealPushforwardRoots RealPushforwardPurity RealPushforwardTrace RealPushforwardConjugate RealPushforwardTranscendenceDegree
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {Λ : Subring (PadicAlgCl l)}
theorem gen (hp : Pts) (hl : Lin) (hn : Nrm) (hre : Real) (hr : Rst) (h0 : PushforwardRelDimZero) (h1 : PushforwardRelDimOne) (hb : Base ka kb l) {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
    [CommRing B] [IsDomain B] [Algebra ka B] [Algebra A B] [IsScalarTower ka A B] {a : A} (ha : Nice ka A a) {t b : B} (ht : Algebra.adjoin A {t} = ⊤)
    {f : ℕ → (B →ₐ[ka] kb) → PadicAlgCl l} (H : IsCombinationOfNormalizedSystems Λ b f) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (u : A →ₐ[ka] kb) => ∑ᶠ z ∈ {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}, f n z := by
  have := ha.2.1
  by_cases hi : Function.Injective (algebraMap A B)
  swap
  · rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨x, hx, hx0⟩ := hi
    refine RealPushforwardPurity.congr (lsum ha ([] : List Unit) (fun _ _ _ => 0) (by simp)) hx0 fun n hn u hu => finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    exact (hu.1 (by rw [← hz.2, hx, map_zero])).elim
  obtain ⟨h, L, h2, h3⟩ := H
  have := h.2.1
  have key : ∀ R : LadicGaloisSystem l B, R.IsNormalizedPureSystem ka kb b → ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (u : A →ₐ[ka] kb) => ∑ᶠ z ∈ {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}, R.tr n z := fun R hR => by
    by_cases h4 : IsAlgebraic A t
    · exact push0 hp hl hn hre h0 hb h hR hi (alg hi ht h4)
    · obtain ⟨e, he⟩ := (hr ka kb A B (IsScalarTower.toAlgHom ka A B) hi).1
      exact push1 hp hl hn hre hr h1 ⟨hb, inferInstance, h, he, trdeg ht h4, onto ht h4 e he, hR.2.2.1⟩ hR hi
  refine RealPushforwardPurity.congr (lsum ha L _ fun s hs => smul (key _ (h2 s hs).2.2) s.1 (h2 s hs).1 (h2 s hs).2.1) one_ne_zero fun n hn u _ => ?_
  have hf : {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, z (algebraMap A B x) = u x}.Finite := (fin hp hb b hn).subset fun z hz => hz.1
  simp only [finsum_mem_eq_finite_toFinset_sum _ hf]
  rw [Finset.sum_congr rfl fun z hz => h3 n hn z (hf.mem_toFinset.1 hz).1]
  clear h2 h3
  induction L with
  | nil => simp
  | cons s L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]
theorem ev {σ : Type} {I : Ideal (MvPolynomial σ ka)} (u : (MvPolynomial σ ka ⧸ I) →ₐ[ka] kb) (x) : aeval (fun i => u (Ideal.Quotient.mk I (X i))) x = u (Ideal.Quotient.mk I x) :=
  DFunLike.congr_fun (aeval_unique (u.comp (Ideal.Quotient.mkₐ ka I))).symm x
theorem rat_of [Finite ka] {σ : Type} {I : Ideal (MvPolynomial σ ka)} {u : (MvPolynomial σ ka ⧸ I) →ₐ[ka] kb} {n : ℕ}
    (h : ∀ i, u (Ideal.Quotient.mk I (X i)) ^ Nat.card ka ^ n = u (Ideal.Quotient.mk I (X i))) : Rat n u := fun x => by
  have := Fintype.ofFinite ka
  have e : ∀ y, (FiniteField.frobeniusAlgHom ka kb ^ n) y = y ^ Nat.card ka ^ n := fun y => by
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]
  have : (FiniteField.frobeniusAlgHom ka kb ^ n).comp u = u := Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => (e _).trans (h i))
  exact (e _).symm.trans (DFunLike.congr_fun this x)
theorem stratum (hp : Pts) (hl : Lin) (hn : Nrm) (hre : Real) (hr : Rst) (h0 : PushforwardRelDimZero) (h1 : PushforwardRelDimOne) (hb : Base ka kb l) {σ : Type} {I : Ideal (MvPolynomial σ ka)} [I.IsPrime]
    {J : Ideal (MvPolynomial (Option σ) ka)} [J.IsPrime] (hI : I ≤ J.comap (rename some)) {a} (ha : Nice ka (MvPolynomial σ ka ⧸ I) a) {b : MvPolynomial (Option σ) ka}
    {h : ℕ → (Option σ → kb) → PadicAlgCl l} (H : IsCombinationOfNormalizedSystems (ka := ka) Λ (Ideal.Quotient.mk J b) fun n z => h n fun i => z (Ideal.Quotient.mk J (X i))) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (u : (MvPolynomial σ ka ⧸ I) →ₐ[ka] kb) => ∑ᶠ t ∈ {t : kb | t ^ Nat.card ka ^ n = t ∧
      aeval (fun i : Option σ => i.elim t fun i => u (Ideal.Quotient.mk I (X i))) b ≠ 0 ∧ ∀ P ∈ J, aeval (fun i : Option σ => i.elim t fun i => u (Ideal.Quotient.mk I (X i))) P = 0},
      h n fun i => i.elim t fun i => u (Ideal.Quotient.mk I (X i)) := by
  have := hb.1
  let φ := Ideal.quotientMapₐ J (rename some) hI
  have hφ : ∀ i, φ (Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mk J (X (some i)) := fun i => by simp [φ]
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower ka (MvPolynomial σ ka ⧸ I) (MvPolynomial (Option σ) ka ⧸ J) := .of_algebraMap_eq fun x => (φ.commutes x).symm
  have ht : Algebra.adjoin (MvPolynomial σ ka ⧸ I) {Ideal.Quotient.mk J (X none)} = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using MvPolynomial.induction_on with
    | C c => exact (φ.commutes c ▸ Subalgebra.algebraMap_mem _ (algebraMap ka _ c) : algebraMap ka _ c ∈ _)
    | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp =>
      rw [map_mul]; refine mul_mem (hp trivial) ?_
      cases i with
      | none => exact Algebra.self_mem_adjoin_singleton _ _
      | some i => rw [← hφ]; exact Subalgebra.algebraMap_mem _ _
  refine RealPushforwardPurity.congr (gen hp hl hn hre hr h0 h1 hb ha ht H) one_ne_zero fun n hn u hu => ?_
  have e : ∀ z : (MvPolynomial (Option σ) ka ⧸ J) →ₐ[ka] kb, (∀ x, z (φ x) = u x) →
      (fun i : Option σ => i.elim (z (Ideal.Quotient.mk J (X none))) fun i => u (Ideal.Quotient.mk I (X i))) = fun i => z (Ideal.Quotient.mk J (X i)) := fun z hz => by
    ext (_ | i)
    · rfl
    · rw [← hφ, hz]; rfl
  refine (finsum_mem_eq_of_bijOn (fun z => z (Ideal.Quotient.mk J (X none))) ⟨fun z hz => ?_, fun z hz z' hz' hzz => ?_, fun t ht => ?_⟩ fun z hz => ?_).symm
  · refine ⟨hz.1.2 _, ?_⟩
    simp only [e z hz.2, ev]
    exact ⟨hz.1.1, fun P hP => by rw [Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]⟩
  · have := (e z hz.2).symm.trans ((congrArg (fun t (i : Option σ) => i.elim t fun i => u (Ideal.Quotient.mk I (X i))) hzz).trans (e z' hz'.2))
    exact Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => congrFun this i)
  · let z := Ideal.Quotient.liftₐ J _ ht.2.2
    have hz : ∀ i, z (Ideal.Quotient.mk J (X i)) = i.elim t fun i => u (Ideal.Quotient.mk I (X i)) := fun i => aeval_X _ i
    refine ⟨z, ⟨⟨ht.2.1, rat_of fun i => ?_⟩, fun x => ?_⟩, hz none⟩
    · rw [hz]; cases i with
      | none => exact ht.1
      | some i => exact hu.2 _
    · have : z.comp φ = u := Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => (congrArg z (hφ i)).trans (hz _))
      exact DFunLike.congr_fun this x
  · rw [e z hz.2]
end RealPushforwardStratum
open FrobeniusElementExistence₄ RealPushforwardPurity RealPushforwardStratum in
theorem rPush_of : Pts → Str → Lin → Rst → PushforwardRelDimZero → PushforwardRelDimOne → Real → Nrm → Det → RPush := by
  intro hp hs hl hr h0 h1 hre hn hd ka kb σ _ _ _ _ l _ Λ hb
  refine ⟨fun h H I _ => ?_, fun h h' c ga H H' g0 g1 => ⟨fun I _ => add (H I) (H' I), fun I _ => RealPushforwardTrace.mul hp hl hd hb (H I) (H' I), fun I _ => smul (H I) c g0 g1⟩⟩
  have := hb.1
  obtain ⟨a, -, ha, -⟩ := (hp ka kb l (MvPolynomial σ ka ⧸ I) hb inferInstance).1 1 one_ne_zero
  have : ∀ J : Ideal (MvPolynomial (Option σ) ka), ∃ p, ∀ _ : J.IsPrime, p ∉ J ∧ ((∃ x ∈ I, p = rename some x) ∨ I ≤ J.comap (rename some) ∧
      IsCombinationOfNormalizedSystems (ka := ka) Λ (Ideal.Quotient.mk J p) fun n z => h n fun i => z (Ideal.Quotient.mk J (X i))) := fun J => by
    by_cases hJ : J.IsPrime
    swap
    · exact ⟨0, fun h => (hJ h).elim⟩
    by_cases hI : I ≤ J.comap (rename some)
    · obtain ⟨p, hp⟩ := H J
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
      exact ⟨p, fun _ => ⟨fun h => hp.1.1 (Ideal.Quotient.eq_zero_iff_mem.2 h), Or.inr ⟨hI, hp⟩⟩⟩
    · obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 hI
      exact ⟨_, fun _ => ⟨hx', Or.inl ⟨x, hx, rfl⟩⟩⟩
  choose p hp' using this
  obtain ⟨S, b, s1, s2⟩ := hs ka kb (Option σ) p fun J hJ => (hp' J hJ).1
  refine RealPushforwardPurity.congr (fsum ha S (fun J n u => ∑ᶠ t ∈ {t : kb | t ^ Nat.card ka ^ n = t ∧
      aeval (fun i : Option σ => i.elim t fun i => u (Ideal.Quotient.mk I (X i))) (b J) ≠ 0 ∧ ∀ P ∈ J, aeval (fun i : Option σ => i.elim t fun i => u (Ideal.Quotient.mk I (X i))) P = 0},
      h n fun i => i.elim t fun i => u (Ideal.Quotient.mk I (X i))) fun J hJ => ?_) one_ne_zero fun n hn u _ => ?_
  · obtain ⟨j1, j2, j3⟩ := s1 J hJ
    rcases (hp' J j1).2 with ⟨x, hx, e⟩ | ⟨hI, H⟩
    · refine RealPushforwardPurity.congr (lsum ha ([] : List Unit) (fun _ _ _ => 0) (by simp)) one_ne_zero fun n hn u hu => finsum_mem_eq_zero_of_forall_eq_zero fun t ht => ?_
      refine (ne_of j3 ht.2.1 ?_).elim
      rw [e, aeval_rename]
      exact (RealPushforwardStratum.ev u x).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero])
    · exact stratum hp hl hn hre hr h0 h1 hb hI ha (Cb_of_dvd (map_dvd _ j3) (fun h => j2 (Ideal.Quotient.eq_zero_iff_mem.1 h)) H)
  have h1 := FiniteField.X_pow_card_sub_X_ne_zero kb (Nat.one_lt_pow (n := n) (by omega) (Finite.one_lt_card (α := ka)))
  have hf : {t : kb | t ^ Nat.card ka ^ n = t}.Finite := (Polynomial.finite_setOf_isRoot h1).subset fun t ht => by
    simpa [sub_eq_zero] using ht
  rw [← finsum_mem_coe_finset, ← finsum_mem_biUnion ?_ S.finite_toSet fun J _ => hf.subset fun t ht => ht.1]
  · refine finsum_mem_congr (s := {t : kb | t ^ Nat.card ka ^ n = t}) (Set.ext fun t => ?_) fun _ _ => rfl
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    obtain ⟨J, hJ, -⟩ := s2 fun i : Option σ => i.elim t fun i => u (Ideal.Quotient.mk I (X i))
    exact ⟨fun h => ⟨J, hJ.1, h, hJ.2⟩, fun ⟨_, _, h, _⟩ => h⟩
  · intro J hJ J' hJ' hne
    exact Set.disjoint_left.2 fun t ht ht' => hne ((s2 _).unique ⟨hJ, ht.2⟩ ⟨hJ', ht'.2⟩)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution

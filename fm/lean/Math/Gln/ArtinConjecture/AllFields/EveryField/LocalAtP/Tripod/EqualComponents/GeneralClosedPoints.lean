import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open Ideal.Quotient (mkₐ mk_surjective eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O A B L σ τ : Type} [CommRing O] [IsScal p O] [CommRing A] [CommRing B] [CommRing L] [Algebra O L]

theorem avoid [IsCNL A] (P : ℕ → Ideal A) (q : ∀ n, (P n).IsPrime) (ne : ∀ n, ¬ maximalIdeal A ≤ P n) : ∃ a ∈ maximalIdeal A, ∀ n, a ∉ P n := by
  have step (n : ℕ) (s : A × ℕ) : ∃ t : A × ℕ, s.2 ≤ t.2 ∧ t.1 - s.1 ∈ maximalIdeal A ^ s.2 ∧ t.1 ∉ maximalIdeal A ^ t.2 ⊔ P n := by
    obtain ⟨x, m, o⟩ : ∃ x, x - s.1 ∈ maximalIdeal A ^ s.2 ∧ x ∉ P n := by
      by_contra! h
      exact ne n (Ideal.IsPrime.le_of_pow_le (n := s.2) fun x m => by simpa using sub_mem (h (x + s.1) (by simpa)) (h s.1 (by simp)))
    contrapose! o
    refine eq_zero_iff_mem.1 (IsHausdorff.haus' (I := maximalIdeal A) _ fun e => ?_)
    rw [SModEq.zero, Ideal.smul_top_eq_map]
    exact Ideal.mem_quotient_iff_mem_sup.2 (sup_le_sup_right (Ideal.pow_le_pow_right (I := maximalIdeal A) (le_max_right s.2 e)) (P n) (o (x, max s.2 e) (le_max_left ..) m))
  choose t le m o using step
  obtain ⟨u, u0, us⟩ : ∃ u : ℕ → A × ℕ, u 0 = (0, 1) ∧ ∀ n, u (n + 1) = t n (u n) := ⟨Nat.rec (0, 1) t, rfl, fun _ => rfl⟩
  have an : Antitone fun n => maximalIdeal A ^ (u n).2 := antitone_nat_of_succ_le fun n => Ideal.pow_le_pow_right (us n ▸ le n _)
  have c (i : ℕ) : ∀ j, i ≤ j → (u j).1 - (u i).1 ∈ maximalIdeal A ^ (u i).2 :=
    Nat.le_induction (by simp) fun j l h => by simpa [us] using add_mem (an l (m j (u j))) h
  obtain ⟨a, -, h⟩ := exists_mem_cosets _ an.directed_ge (fun n => (u n).1) (fun i j => (le_total i j).elim
    (fun l => Ideal.mem_sup_left (by simpa using neg_mem (c i j l))) fun l => Ideal.mem_sup_right (c j i l)) 0 0 (by simp)
  exact ⟨a, by simpa [u0] using h 0, fun n k => o n (u n) (by simpa [us] using Submodule.sub_mem_sup (h (n + 1)) k)⟩

theorem dim_one [IsCNL A] [IsDomain A] {X : Set A} (c : X.Countable) (H : ∀ Q : Ideal A, Q.IsPrime → Q ≠ ⊥ → ∃ x ∈ X, x ∈ Q ∧ x ≠ 0)
    {Q : Ideal A} (q : Q.IsPrime) (ne : Q ≠ ⊥) : maximalIdeal A ≤ Q := by
  by_contra no
  have one {a : A} {P} (h : P ∈ (Ideal.span {a}).minimalPrimes) {Q : Ideal A} (q : Q.IsPrime) (ne : Q ≠ ⊥) (l : Q ≤ P) : P ≤ Q := by_contra fun n => by
    have := h.1.1
    have k := (Ideal.height_le_iff (n := 1)).1 (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h) Q q (lt_of_le_not_ge l n)
    exact ne (le_bot_iff.1 ((Ideal.height_eq_zero_iff.1 (ENat.lt_one_iff_eq_zero.1 k)).2 ⟨Ideal.isPrime_bot, le_rfl⟩ bot_le))
  obtain ⟨P, e⟩ := (((c.biUnion fun x _ => (Ideal.finite_minimalPrimes_of_isNoetherianRing A (.span {x})).countable).mono
    (Set.sep_subset _ fun P => ¬ maximalIdeal A ≤ P)).insert Q).exists_eq_range (Set.insert_nonempty ..)
  have k (n : ℕ) : (P n).IsPrime ∧ ¬ maximalIdeal A ≤ P n := by
    obtain e | ⟨m, h⟩ := e.ge ⟨n, rfl⟩
    · exact e ▸ ⟨q, no⟩
    · obtain ⟨x, -, m⟩ := Set.mem_iUnion₂.1 m; exact ⟨m.1.1, h⟩
  obtain ⟨a, m, o⟩ := avoid P (k · |>.1) (k · |>.2)
  obtain ⟨R, h, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 m)
  have aR := h.1.2 (Ideal.mem_span_singleton_self a)
  obtain ⟨x, hx, xR, x0⟩ := H R h.1.1 fun e => o 0 (bot_le (a := P 0) (e.le aR))
  obtain ⟨n, rfl⟩ := (Set.ext_iff.1 e R).1 (Set.mem_insert_of_mem _ ⟨Set.mem_biUnion hx ⟨⟨h.1.1, (Ideal.span_singleton_le_iff_mem _).2 xR⟩,
    fun Q q => one h q.1 fun e => x0 (e.le (q.2 (Ideal.mem_span_singleton_self x)))⟩, fun l => no (l.trans (one h q ne ((le_maximalIdeal q.ne_top).trans l)))⟩)
  exact o n aR

theorem local_of_finite [IsLocalRing A] [IsLocalRing B] {f : A →+* B} (h : f.Finite) : IsLocalHom f :=
  ⟨fun _ u => notMem_maximalIdeal.1 fun m => (radical_map_maximalIdeal h.to_isIntegral).le (Ideal.le_radical (Ideal.mem_map_of_mem f m)) u⟩

include p in
theorem inj_of_finite [IsDomain A] [Algebra O A] (_ : Module.Finite O A) [IsDomain B] (f : A →+* B) (h : (p : B) ≠ 0) : Injective f := by
  refine (RingHom.injective_iff_ker_eq_bot f).2 (Ideal.eq_bot_of_comap_eq_bot (R := O) (by_contra fun n => h ?_))
  simpa using (eq_maximalIdeal (((RingHom.ker_isPrime f).comap (algebraMap O A)).isMaximal n)).ge (IsScal.p_mem (p := p))

variable [Algebra O A] [IsCNL A] {f : Ser O σ →ₐ[O] A} {C : Type} [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C]

include p in
theorem res_bij (fin : f.Finite) : ∃ _ : IsLocalHom (algebraMap O A), Bijective (ResidueField.map (algebraMap O A)) := by
  have l := local_of_finite fin
  have i : IsLocalHom (algebraMap O A) := ⟨fun a u => (AnalyticLocalRing.loc (B := Ser O σ)).1 a (l.1 _ (by simpa))⟩
  refine ⟨i, IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.Finite.of_comp_finite (f := (residue O).comp (Ser.const O (σ := σ)).toRingHom) ?_).to_isIntegral⟩
  convert (RingHom.Finite.of_surjective _ (residue_surjective (R := A))).comp fin using 1
  have m (r : Ser O σ) : f r - algebraMap O A (Ser.const O r) ∈ maximalIdeal A := by
    rw [← f.commutes, ← map_sub]; exact map_nonunit f.toRingHom _ (Ser.sub_const_mem_max r)
  exact RingHom.ext fun r => (Ideal.Quotient.eq.2 (m r)).symm

theorem exists_finite [IsDomain A] (fin : f.Finite) (hp : (p : A) ≠ 0) {X : Set A} (c : X.Countable) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsNormalCompleteNoetherianLocal V) (_ : Algebra O V) (z : A →ₐ[O] V), Module.Finite O V ∧ ∀ x ∈ insert (p : A) X, z x = 0 → x = 0 := by
  obtain ⟨P, ⟨q, h⟩, mx⟩ := exists_maximal_of_wellFoundedGT (fun P : Ideal A => P.IsPrime ∧ ∀ x ∈ insert (p : A) X, x ∈ P → x = 0) ⟨⊥, Ideal.isPrime_bot, fun _ _ => id⟩
  obtain ⟨V, _, _, _, π, s, rfl⟩ : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : Algebra O V) (π : A →ₐ[O] V), Surjective π ∧ RingHom.ker π = P :=
    ⟨A ⧸ P, inferInstance, inferInstance, inferInstance, mkₐ O P, mk_surjective, Ideal.mk_ker⟩
  have := isCNL_of_surjective_of_nontrivial π.toRingHom s
  obtain ⟨_, b⟩ := res_bij ((AlgHom.Finite.of_surjective π s).comp fin)
  have pm : (p : V) ∈ (maximalIdeal O).map (algebraMap O V) := by simpa using Ideal.mem_map_of_mem (algebraMap O V) (IsScal.p_mem (p := p))
  have fi : (algebraMap O V).Finite := by
    refine finite_of_radical (maximalIdeal O) _ (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le _)) ?_) (b.2.comp residue_surjective)
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q k => dim_one ((c.insert (p : A)).image π) (fun Q q ne => ?_) k.2 fun e => hp (h _ (.inl rfl) (by simpa using e.le (k.1 pm)))
    contrapose! ne
    exact eq_bot_iff.2 (s.forall.2 (mx (y := Q.comap π) ⟨inferInstance, fun x m k => h x m (ne _ ⟨x, m, rfl⟩ k)⟩ (Ideal.ker_le_comap π)))
  have := perfectField_of_equiv (RingEquiv.ofBijective _ b)
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (residue V)]; exact (residue_eq_zero_iff _).2 (map_maximalIdeal_le _ pm))
  obtain ⟨S, _, n, g, inj, fg, -⟩ := exists_normal_splits p V 1 Polynomial.monic_one
  let alg := (g.comp (algebraMap O V)).toAlgebra
  exact ⟨S, _, n, alg, ⟨g.comp π.toRingHom, fun a => congrArg g (π.commutes a)⟩, fg.comp fi, fun x m z => h x m ((map_eq_zero_iff g inj).1 z)⟩

theorem exists_num [IsDomain A] (fin : f.Finite) (hp : (p : A) ≠ 0) (g : L →ₐ[O] A) {v₀ : L →ₐ[O] C} (fv : Module.Finite O v₀.range)
    (le : RingHom.ker v₀ ≤ RingHom.ker g) {X : Set A} (c : X.Countable) :
    ∃ (N : Num O C) (z : A →ₐ[O] N.Λ), IsLocalHom z ∧ (∀ a, z (g a) = v₀ a) ∧ ∀ x ∈ X, z x = 0 → x = 0 := by
  obtain ⟨V, _, _, _, z, fi, h⟩ := exists_finite fin hp c
  obtain ⟨ι, hι⟩ : ∃ ι : V →ₐ[O] C, ∀ a, ι (z (g a)) = v₀ a := by
    obtain ⟨W, _, _, _, fw, π, j, su, inj, rfl⟩ : ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra O W) (_ : Module.Finite O W) (π : L →ₐ[O] W) (j : W →ₐ[O] C),
        Surjective π ∧ Injective j ∧ j.comp π = v₀ :=
      ⟨v₀.range, inferInstance, inferInstance, inferInstance, fv, _, v₀.range.val, v₀.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
    obtain ⟨φ, e⟩ : ∃ φ : W →ₐ[O] V, ∀ a, φ (π a) = z (g a) :=
      ⟨_, AlgHom.liftOfSurjective_apply π su (z.comp g) fun a m => (congrArg z (le ((congrArg j m).trans (map_zero j)))).trans (map_zero z)⟩
    let := φ.toRingHom.toAlgebra
    let := j.toRingHom.toAlgebra
    have : IsScalarTower O W V := .of_algebraMap_eq fun a => (φ.commutes a).symm
    have : IsScalarTower O W C := .of_algebraMap_eq fun a => (j.commutes a).symm
    have := Module.Finite.of_restrictScalars_finite O W V
    have : FaithfulSMul W C := (faithfulSMul_iff_algebraMap_injective ..).2 inj
    have : FaithfulSMul W V := (faithfulSMul_iff_algebraMap_injective ..).2 (inj_of_finite fw _ fun e => hp (h _ (.inl rfl) (by simpa)))
    have ι : V →ₐ[W] C := IsAlgClosed.lift
    exact ⟨ι.restrictScalars O, fun a => by rw [← e]; exact ι.commutes _⟩
  obtain ⟨Λ, e, he⟩ : ∃ (Λ : Subalgebra O C) (e : V ≃ₐ[O] Λ), ∀ x, e x = ι x := ⟨_, .ofInjective ι (inj_of_finite fi ι.toRingHom (NeZero.ne _)), fun _ => rfl⟩
  have fi := Module.Finite.equiv e.toLinearEquiv
  have := isCNL_of_surjective_of_nontrivial e.toAlgHom.toRingHom e.surjective
  have := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have r := RingHom.finite_algebraMap.2 fi
  have := local_of_finite r
  rw [← (e.toAlgHom.comp z).comp_algebraMap] at r
  exact ⟨⟨Λ⟩, e.toAlgHom.comp z, ⟨(local_of_finite r.of_comp_finite).1⟩, fun a => (he _).trans (hι a), fun x m k => h x (.inr m) ((map_eq_zero_iff e e.injective).1 k)⟩

theorem exists_spread {𝔔 𝔯 : Ideal (Ser O σ)} (q : 𝔔.IsPrime) (_ : IsNoetherianRing (_ ⧸ 𝔔)) (hp : (p : Ser O σ) ∉ 𝔔) (g : L →ₐ[O] Ser O σ)
    {v₀ : L →ₐ[O] C} (fv : Module.Finite O v₀.range) (le : RingHom.ker v₀ ≤ 𝔔.comap g) {X : Set (Ser O σ)} (c : X.Countable)
    {F : Polynomial (Ser O σ)} (m : F.Monic) (r : 𝔯.IsPrime) (l : 𝔔 ≤ 𝔯)
    (sp : ∀ (B : Type) [CommRing B] [IsDomain B] (φ : Ser O σ →+* B), RingHom.ker φ = 𝔯 → Spread (F.map φ)) :
    ∃ (N : Num O C) (z : Ser O σ →ₐ[O] N.Λ), IsLocalHom z ∧ 𝔔 ≤ RingHom.ker z ∧ (∀ a, z (g a) = v₀ a) ∧ (∀ x ∈ X, z x = 0 → x ∈ 𝔔) ∧ Spread (F.map z.toRingHom) := by
  obtain ⟨E, f, _, rfl, fin, s⟩ := Lat.exists_scal_ser IsScal.p_mem hp m
  have nd (k : ℕ) (pos : k > 0) : ((F.map f.toRingHom).roots.map (· ^ k)).Nodup := by
    let := f.toRingHom.toAlgebra
    have : Module.Finite (Ser O σ) E.Λ := fin
    obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔯 (⊥ : Ideal E.Λ) l
    have h := (sp _ ((Ideal.Quotient.mk Q).comp f.toRingHom) (by rw [← RingHom.comap_ker, Ideal.mk_ker]; exact e)).2 k pos
    rw [← Polynomial.map_map, s.roots_map_of_ne_zero ((m.map _).map _).ne_zero] at h
    exact .of_map (Ideal.Quotient.mk Q) (by simpa using h)
  have fr := ((F.map f.toRingHom).roots.finite_toSet).countable
  obtain ⟨N, z, _, e, h⟩ := exists_num (p := p) fin (by simpa using hp) (f.comp g) fv le
    ((c.image f).union (Set.countable_iUnion fun k : ℕ => fr.image2 fr fun a b => a ^ k - b ^ k))
  refine ⟨N, z.comp f, ⟨fun a u => .of_map f a (.of_map z _ u)⟩, fun a k => (congrArg z k).trans (map_zero z), e, fun x m => h _ (.inl ⟨x, m, rfl⟩), ?_⟩
  rw [show (z.comp f).toRingHom = z.toRingHom.comp f.toRingHom from rfl, ← Polynomial.map_map]
  refine ⟨s.map _, fun k pos => ?_⟩
  rw [s.roots_map_of_ne_zero ((m.map _).map _).ne_zero]
  simpa using (nd k pos).map_on (f := z) (Multiset.forall_mem_map_iff.2 fun a ha => Multiset.forall_mem_map_iff.2 fun b hb e =>
    sub_eq_zero.1 (h _ (.inr (Set.mem_iUnion.2 ⟨k, a, ha, b, hb, rfl⟩)) (by rw [map_sub, e, sub_self])))

omit [Algebra O A] in
theorem content [Algebra A B] [Module.Flat A B] [IsLocalRing B] [IsNoetherianRing B] (ne : (maximalIdeal A).map (algebraMap A B) ≠ ⊤) {b : B} (h : b ≠ 0) :
    ∃ a : A, (∀ J : Ideal A, b ∈ J.map (algebraMap A B) → a ∈ J) ∧ a ≠ 0 := by
  contrapose! h
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ ne).le (Ideal.mem_iInf.2 fun n => ?_)
  obtain ⟨I, l⟩ := chevalley (fun I : {I : Ideal A // b ∈ I.map (algebraMap A B)} => I.1)
    (fun I J => ⟨⟨_, Common.mem_map_inf I.2 J.2⟩, inf_le_left, inf_le_right⟩) (eq_bot_iff.2 fun a m => h a fun J k => Ideal.mem_iInf.1 m ⟨J, k⟩) n
  exact (Ideal.map_pow ..).le (Ideal.map_mono l I.2)

include p in
theorem general_fibre {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 I 𝔭} (h : SmoothAt f 𝔠 I 𝔭) (m : 𝔭.comap f = maximalIdeal _) {r} (ne : r ∉ sat I 𝔭) :
    ∃ g ∉ 𝔠, ∀ 𝔮, 𝔠 ≤ 𝔮 → r ∈ sat (I ⊔ 𝔮.map f) 𝔭 → g ∈ 𝔮 := by
  have := h.cnl; have := this.isLocalRing; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  obtain ⟨A, _, _, _, _, _⟩ := VerticalConstants.exists_stalk (𝔭.map (Ideal.Quotient.mk I))
  obtain ⟨_, _, q, e⟩ := VerticalConstants.stalk A h m
  rw [← VerticalConstants.ker_stalk A h] at ne
  obtain ⟨g, k, g0⟩ := content q.ne_top ne
  obtain ⟨g, rfl⟩ := mk_surjective g
  refine ⟨g, mt eq_zero_iff_mem.2 g0, fun 𝔮 l s => (Ideal.mem_quotient_iff_mem l).1 (k _ (SetLike.le_def.1 ?_ ((VerticalConstants.mem_stalk A h _ r).2 s)))⟩
  simp only [Ideal.map_le_iff_le_comap]
  intro x m
  simp only [Ideal.mem_comap, ← e]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m)

end ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents

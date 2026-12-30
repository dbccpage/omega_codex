import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.FlatLocalMaps
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.Existence
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.SerreNormality
namespace ArtinAllFields
open IsLocalRing ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {A B S S' K : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing S'] [Field K]

theorem IsStalk.unique [CharP K p] {f : A →+* S} {f' : A →+* S'} {r : S →+* K} {r' : S' →+* K} (h : IsStalk p f r) (h' : IsStalk p f' r')
    (e : r.comp f = r'.comp f') : ∃ g : S ≃+* S', (∀ a, g (f a) = f' a) ∧ ∀ s, r' (g s) = r s :=
  have := h.cnl
  have := h'.cnl
  (Stalk.unique h.etale h'.etale h.surj h'.surj e).imp fun _ k => ⟨RingHom.congr_fun k.1, RingHom.congr_fun k.2⟩

variable [IsNoetherianRing A] [FFinite p A]

variable (p) in
theorem exists_isStalk [CharP K p] [PerfectRing K p] (x : A →+* K) :
    ∃ (S : Type) (_ : CommRing S) (f : A →+* S) (r : S →+* K), IsStalk p f r ∧ r.comp f = x :=
  let ⟨S, _, f, r, h, e, _⟩ := Stalk.good p x
  ⟨S, _, f, r, h, e⟩

theorem PEtale.isStalk [CharP K p] [PerfectRing K p] [CA.IsCNL S] {f : A →+* S} {r : S →+* K} (h : PEtale p f)
    (su : Function.Surjective r) : IsStalk p f r := (Stalk.isStalk h su).1

theorem Stalk.cover [CharP K p] [PerfectRing K p] [IsLocalRing A] [CA.IsCNL S] {f : A →+* S} {r : S →+* K} (h : PEtale p f)
    (su : Function.Surjective r) (l : IsLocalHom (r.comp f)) : Cover f := by
  obtain ⟨s, reg⟩ := isStalk h su
  rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot, maximalIdeal_comap] at reg
  exact ⟨isLocalHom_of_comp f r, s.flat, reg⟩

theorem exists_isStalk_smooth [CharP K p] [PerfectRing K p] [IsLocalRing A] [Algebra A K] [IsLocalHom (algebraMap A K)]
    (reg : (p : A) ∈ nonZeroDivisors A) [IsRegularLocalRing (A ⧸ Ideal.span {(p : A)})] {ι : Type} [Finite ι] (t : ι → A)
    (ht : Function.Bijective fun (D : Derivation ℤ A K) i => D (t i)) :
    ∃ f : A →+* MvPowerSeries ι (WittVector p K), IsStalk p f (WittVector.constantCoeff.comp MvPowerSeries.constantCoeff) ∧
      (∀ a, WittVector.constantCoeff (MvPowerSeries.constantCoeff (f a)) = algebraMap A K a) ∧
      ∀ i, f (t i) = .C (WittVector.teichmuller p (algebraMap A K (t i))) + .X i := by
  have := Fintype.ofFinite ι
  have := PerfectRing.toPerfectField K p
  have := Stalk.wittVector_isCompleteNoetherianLocal p K
  obtain ⟨S, _, f, r, h, e⟩ := exists_isStalk p (algebraMap A K)
  have := h.cnl
  have := Stalk.isFFinite p h.surj
  have : IsRegularLocalRing (S ⧸ Ideal.span {(p : S)}) := by
    have m : (Ideal.span {(p : A)}).map f = .span {(p : S)} := by simp [Ideal.map_span]
    have q := Stalk.quotient h (.span {(p : A)}) (by simp [m])
    have := q.cnl
    rw [← m]
    exact (Stalk.cover q.etale q.surj ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u =>
      (IsUnit.of_map (algebraMap A K) a (by rw [← e]; exact u)).map _⟩).regular_iff.2 ‹_›
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra A S, algebraMap A S = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra S K, algebraMap S K = r := ⟨r.toAlgebra, rfl⟩
  have : IsScalarTower A S K := .of_algebraMap_eq' e.symm
  have := RingHom.flat_algebraMap_iff.1 h.flat
  obtain ⟨w, ⟨-, hw⟩, -⟩ := Stalk.lift (PEtale.wittVector p K) h.surj (Int.castRingHom S) WittVector.constantCoeff (RingHom.ext_int _ _)
  let y (i) := algebraMap A S (t i) - w (WittVector.teichmuller p (algebraMap A K (t i)))
  have y0 (i) : algebraMap S K (y i) = 0 := by
    simp only [y, map_sub, ← RingHom.comp_apply (algebraMap S K), hw, e]
    exact sub_self _
  have bij : Function.Bijective fun (D : Derivation ℤ S K) i => D (y i) := by
    have z (D : Derivation ℤ S K) (k) : D (w (WittVector.teichmuller p k)) = 0 := by
      obtain ⟨k, rfl⟩ := surjective_frobenius K p k
      simp [frobenius_def]
    have b (n) : Ideal.span {(p : S)} ^ (n + 1) • (⊤ : Submodule S K) = ⊥ := eq_bot_iff.2 (Submodule.smul_le.2 fun s m k _ => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.pow_le_self n.succ_ne_zero m)
      simp [Algebra.smul_def])
    have : IsAdicComplete (Ideal.span {(p : S)}) K := {
      haus' := fun k h => SModEq.bot.1 (b 0 ▸ h 1)
      prec' := fun u h => ⟨u 1, fun n => (le_total n 1).elim h fun l => by rw [SModEq.bot.1 ((h l).mono (b 0).le)]⟩ }
    simp only [y, map_sub, z, sub_zero]
    refine ht.comp (f := fun D : Derivation ℤ S K => D.compAlgebraMap A) ((Function.bijective_iff_existsUnique _).2 fun D => ?_)
    exact (existsUnique_congr fun _ => Derivation.ext_iff).2 (h.etale.derivation D)
  obtain ⟨φ, su, hC, hX, hr⟩ := Stalk.exists_surjective w (algebraMap S K) (hw ▸ WittVector.constantCoeff_surjective p) y y0
    (Stalk.maximalIdeal_le p h.surj bij.1 (Ideal.mem_sup_left (map_natCast w p ▸ Ideal.mem_map_of_mem w (WittVector.irreducible p).not_isUnit))
      fun i => Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  have d₁ := Stalk.card_le_dim p h.surj y0 (Ideal.Quotient.mk (.span {(p : S)})) Ideal.Quotient.mk_surjective
    (fun s => (Ideal.Quotient.eq_zero_iff_dvd _ s).1) bij.2
  have d₂ := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (r := (p : S)) (mem_nonZeroDivisors_iff_left.2 fun s => by
    simpa using FlatColon.mem (I := ⊥) (J := ⊥) (a := (p : A)) (y := s) fun x => reg.1 x)
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun z e => by_contra fun n => by
    have d := ringKrullDim_succ_le_of_surjective φ su (mem_nonZeroDivisors_of_ne_zero n) e
    grw [← d₂, ← d₁, CA.ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one (WittVector p K)] at d
    norm_cast at d
    omega
  let E := RingEquiv.ofBijective φ ⟨inj, su⟩
  have hE (s) : φ (E.symm s) = s := E.apply_symm_apply s
  have : CA.IsCNL (MvPowerSeries ι (WittVector p K)) := {}
  rw [hw] at hr
  refine ⟨_, ((PEtale.of_bijective (f := E.symm.toRingHom) E.symm.bijective).comp h.etale).isStalk
    (Stalk.const_surj (WittVector.constantCoeff_surjective p)), fun a => (RingHom.congr_fun hr _).symm.trans ?_, fun i => inj ?_⟩
  · simp [hE, ← e]
  · simp [hE, hC, hX, y]

theorem IsPatch.exists_isStalk [CharP K p] [PerfectRing K p] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {δ : Γ →* A}
    (h : IsPatch p δ) (x : A →+* K) :
    ∃ f : A →+* Iwasawa (WittVector p K) Γ, IsStalk p f (WittVector.constantCoeff.comp (Iwasawa.aug _ Γ).toRingHom) ∧
      (∀ a, WittVector.constantCoeff (Iwasawa.aug _ Γ (f a)) = x a) ∧
      ∀ g, f (δ g) = algebraMap _ _ (WittVector.teichmuller p (x (δ g))) * Iwasawa.of _ g := by
  have := Stalk.wittVector_isCompleteNoetherianLocal p K
  have : PComplete p (WittVector p K) := ⟨inferInstance⟩
  have : CA.IsCNL (Iwasawa (WittVector p K) Γ) := {}
  obtain ⟨χ, pa, hχ⟩ : ∃ χ : Γ →* Iwasawa (WittVector p K) Γ, IsPatch p χ ∧
      ∀ g, χ g = algebraMap _ _ (WittVector.teichmuller p (x (δ g))) * Iwasawa.of _ g :=
    ⟨_, (Stalk.patch_twist (PEtale.wittVector p K) ((WittVector.teichmuller p).comp (x.toMonoidHom.comp δ))).comp
      (PEtale.iwasawa p _ Γ), fun g => by simp [Algebra.smul_def]⟩
  let r := WittVector.constantCoeff.comp (Iwasawa.aug (WittVector p K) Γ).toRingHom
  have su : Function.Surjective r := fun k => ⟨algebraMap _ _ (WittVector.teichmuller p k), by simp [r]⟩
  have := Stalk.complete_ker r
  obtain ⟨f, ⟨a, b⟩, -⟩ := h.lift r su (by simp) χ x (by simp [r, hχ])
  exact ⟨f, (h.etale (g := f) (by rwa [show f.toMonoidHom.comp δ = χ from MonoidHom.ext a])).isStalk su, RingHom.congr_fun b,
    fun g => (a g).trans (hχ g)⟩

variable [IsNoetherianRing B] [FFinite p B] {f : A →+* B}

theorem Stalk.exists_cover [IsLocalRing B] (h : PEtale p f) (hp : (p : B) ∈ maximalIdeal B) :
    ∃ (S : Type) (_ : CommRing S) (_ : CA.IsCNL S) (g : B →+* S), Cover g ∧ (g.comp f).Flat ∧
      ∀ [IsLocalRing A] [IsLocalHom f], Cover (g.comp f) := by
  have : CharP (ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 hp)
  obtain ⟨S, _, g, r, s, e⟩ := exists_isStalk p ((algebraMap _ (AlgebraicClosure (ResidueField B))).comp (residue B))
  have := s.cnl
  have l : IsLocalHom (r.comp g) := by rw [e]; infer_instance
  exact ⟨S, _, this, g, cover s.etale s.surj l, ((s.etale.comp h).isStalk s.surj).flat,
    cover (s.etale.comp h) s.surj (RingHom.isLocalHom_comp (r.comp g) f)⟩

omit [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] [IsNoetherianRing B] [FFinite p B] in
theorem Stalk.etale_local (h : PEtale p f) (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime] (e : P = Q.comap f) :
    PEtale p (Localization.localRingHom P Q f e) := by
  refine PEtale.of_comp ?_ (etale_loc P.primeCompl)
  convert (etale_loc Q.primeCompl).comp h using 1
  ext; simp

theorem PEtale.flat (h : PEtale p f) (hp : (p : B) ∈ Ideal.jacobson ⊥) : f.Flat := by
  algebraize [f]
  refine Module.flat_of_isLocalized_maximal B B (fun P => Localization.AtPrime P) (fun P => Algebra.linearMap B _) fun Q m => ?_
  obtain ⟨S, _, _, g, c, fl, -⟩ := Stalk.exists_cover ((Stalk.etale_loc Q.primeCompl).comp h) (by
    rw [← map_natCast (algebraMap B _), IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    exact Ideal.mem_sInf.1 hp ⟨bot_le, m⟩)
  exact RingHom.flat_algebraMap_iff.1 (c.flat_of_comp fl)

theorem PEtale.regular_iff [IsLocalRing A] [IsLocalRing B] [IsLocalHom f] (h : PEtale p f) (hp : (p : B) ∈ maximalIdeal B) :
    IsRegularLocalRing B ↔ IsRegularLocalRing A := by
  obtain ⟨S, _, _, g, c, -, d⟩ := Stalk.exists_cover h hp
  exact c.regular_iff.symm.trans d.regular_iff

theorem PEtale.isCohenMacaulay_of_pEtale_of_mem_jacobson [IsCM A] (h : PEtale p f) (hp : (p : B) ∈ Ideal.jacobson ⊥) : IsCM B := by
  refine .of_maximal fun Q m => ?_
  obtain ⟨S, _, _, g, c, -, d⟩ := Stalk.exists_cover (Stalk.etale_local h (Q.comap f) Q rfl) (by
    rw [← map_natCast (algebraMap B _), IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
    exact Ideal.mem_sInf.1 hp ⟨bot_le, m⟩)
  exact c.isCohenMacaulay_iff_of_cover.1 (d.isCohenMacaulay_iff_of_cover.2 inferInstance)

theorem Stalk.normalAt [CharP A p] (h : PEtale p f) (Q : Ideal B) [Q.IsPrime] (reg : IsRegularLocalRing (Localization.AtPrime (Q.comap f))) :
    NormalAt Q := by
  have := ((etale_local h (Q.comap f) Q rfl).regular_iff (by
    rw [← map_natCast ((algebraMap B _).comp f), CharP.cast_eq_zero, map_zero]; exact zero_mem _)).2 reg
  have := RegularLocalRings.ufd (Localization.AtPrime Q)
  have := RegularLocalRings.isDomain (Localization.AtPrime Q)
  exact ⟨this, inferInstance⟩

theorem PEtale.isReduced [CharP A p] [IsReduced A] (h : PEtale p f) : IsReduced B :=
  let := f.toAlgebra
  have : Module.Flat A B := h.flat (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]; exact zero_mem _)
  Stalk.isReduced_of_flat (A := A) (Stalk.normalAt h)

theorem PEtale.normal [CharP A p] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing B] (h : PEtale p f) :
    IsDomain B ∧ IsIntegrallyClosed B :=
  let := f.toAlgebra
  have : Module.Flat A B := h.flat (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]; exact zero_mem _)
  Stalk.normal_of_flat (A := A) (Stalk.normalAt h)

theorem PEtale.primeClosureDim_eq (h : PEtale p f) {P : Ideal A} [P.IsPrime] (hp : (p : A) ∈ P) {Q : Ideal B} [Q.IsPrime]
    (hQ : Q ∈ (P.map f).minimalPrimes) : primeClosureDim Q = primeClosureDim P := by
  have : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hp)
  have q := ((Stalk.etale_loc Q.primeCompl).comp h).quotient P
  have e := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime Q) Q _ hQ
  rw [Ideal.map_map, ((Ideal.isRadical_iff_quotient_reduced _).2 q.isReduced).radical, Localization.AtPrime.map_eq_maximalIdeal] at e
  obtain ⟨x, hx⟩ : ∃ x : A ⧸ P →+* Q.ResidueField, PEtale p x :=
    ⟨_, (PEtale.of_bijective (f := (Ideal.quotEquivOfEq e).toRingHom) (RingEquiv.bijective _)).comp q⟩
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := P.ResidueField) (nonZeroDivisors (A ⧸ P))
  have key {L : Type} [Field L] [FFinite p L] {x : A ⧸ P →+* L} (h : PEtale p x) : CharP L p ∧ RingHom.ker x = ⊥ ∧ tanDim (RingHom.id L) = tanDim x := by
    have z : (p : L) = 0 := by rw [← map_natCast x, CharP.cast_eq_zero, map_zero]
    have := (CharP.charP_iff_prime_eq_zero Fact.out).2 z
    refine ⟨this, eq_bot_iff.2 fun a m => by_contra fun n => ?_, (Space.tanDim_comp p h _).symm⟩
    let := x.toAlgebra
    have : Module.Flat (A ⧸ P) L := h.flat (by simp)
    simpa using FlatColon.prime (y := (1 : L)) inferInstance n (by rw [Ideal.map_bot, mul_one]; exact m)
  obtain ⟨_, k, a⟩ := key hx
  obtain ⟨_, k', a'⟩ := key (PEtale.of_formallyEtale (B := P.ResidueField))
  exact a.trans (.trans (le_antisymm (Space.tanDim_mono p (by rw [k, k'])) (Space.tanDim_mono p (by rw [k, k']))) a'.symm)

end ArtinAllFields

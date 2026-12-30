import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Etale

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz


variable {k A B R ι : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing R]
  [Algebra k R]

def tangent (t : A →ₐ[k] B) : Submodule B (A →ₗ[k] B) where
  carrier := {δ | ∀ a b, δ (a * b) = δ a * t b + t a * δ b}
  zero_mem' := by simp
  add_mem' h h' a b := by simp only [LinearMap.add_apply, h a b, h' a b]; ring
  smul_mem' c δ h a b := by simp only [LinearMap.smul_apply, h a b, smul_eq_mul]; ring

theorem mem_tangent {t : A →ₐ[k] B} {δ : A →ₗ[k] B} :
    δ ∈ tangent t ↔ ∀ a b, δ (a * b) = δ a * t b + t a * δ b := .rfl

theorem comp_mem_tangent (t : A →ₐ[k] B) (D : Derivation k A A) :
    t.toLinearMap ∘ₗ D.toLinearMap ∈ tangent t := fun a b => by simp; ring

theorem tangent_one {t : A →ₐ[k] B} {δ} (h : δ ∈ tangent t) : δ 1 = 0 := by simpa using h 1 1

theorem tangent_algebraMap {t : A →ₐ[k] B} {δ} (h : δ ∈ tangent t) (c : k) : δ (algebraMap k A c) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one, tangent_one h]

theorem tangent_eq_zero {φ : R →ₐ[k] A} (hφ : (φ : R →+* A).Etale) {t : A →ₐ[k] B} {δ} (h : δ ∈ tangent t)
    (h0 : ∀ r, δ (φ r) = 0) : δ = 0 := by
  algebraize [φ.toRingHom, t.toRingHom, t.toRingHom.comp φ.toRingHom]
  have : Algebra.Etale R A := hφ
  let D : Derivation R A B := .mk' ⟨δ.toAddHom, fun r a => (h (φ r) a).trans (by rw [h0, zero_mul, zero_add]; rfl)⟩
    fun a b => (h a b).trans (by rw [add_comm, mul_comm (δ a)]; rfl)
  ext a
  refine (D.liftKaehlerDifferential_comp_D a).symm.trans ?_
  rw [Subsingleton.elim (KaehlerDifferential.D R A a) 0, map_zero]; rfl

theorem exists_derivation_lift {φ : R →ₐ[k] A} (hφ : (φ : R →+* A).Etale) (D : Derivation k R R) :
    ∃ D' : Derivation k A A, ∀ r, D' (φ r) = φ (D r) := by
  algebraize [φ.toRingHom]
  have : Algebra.Etale R A := hφ
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale k R A
  refine ⟨(h.lift (Algebra.linearMap R A ∘ₗ D.liftKaehlerDifferential)).compDer (KaehlerDifferential.D k A),
    fun r => ?_⟩
  have := h.lift_eq (Algebra.linearMap R A ∘ₗ D.liftKaehlerDifferential) (KaehlerDifferential.D k R r)
  rwa [KaehlerDifferential.map_D, LinearMap.comp_apply, D.liftKaehlerDifferential_comp_D] at this

theorem derivation_sum_apply (s : Finset ι) (D : ι → Derivation k A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k A A => D a) fun _ _ => rfl) D s

theorem derivation_mem_pow (D : Derivation k A A) {I : Ideal A} {m : ℕ} {f : A} (h : f ∈ I ^ (m + 1)) :
    D f ∈ I ^ m := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by simpa using add_mem ha hb
    rw [D.leibniz]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (pow_succ' I m ▸ Ideal.mul_mem_mul hb (ih ha))

theorem isUnit_natCast (k : Type) [Field k] [CharZero k] [Algebra k A] {m : ℕ} (hm : m ≠ 0) : IsUnit (m : A) := by
  simpa using (Nat.cast_ne_zero (R := k).2 hm).isUnit.map (algebraMap k A)

theorem derivation_mem_minimalPrimes [CharZero k] (D : Derivation k A A) {p : Ideal A}
    (hp : p ∈ minimalPrimes A) {f : A} (hf : f ∈ p) : D f ∈ p := by
  have h := hp.1.1
  obtain ⟨m, a, ha, e⟩ : ∃ m : ℕ, ∃ a ∉ p, a * f ^ m = 0 := by
    obtain ⟨m, hm⟩ := (IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p ⊥ hp).ge
      (Ideal.mem_map_of_mem _ hf)
    rw [Ideal.map_bot, Ideal.mem_bot, ← map_pow, IsLocalization.map_eq_zero_iff p.primeCompl] at hm
    obtain ⟨a, e⟩ := hm
    exact ⟨m, a, a.2, e⟩
  by_contra hD
  induction m generalizing a with
  | zero => simp_all
  | succ m ih =>
    refine ih (a * a * D f) (h.mul_notMem (h.mul_notMem ha ha) hD)
      ((isUnit_natCast k m.succ_ne_zero).mul_right_eq_zero.1 ?_)
    have := congrArg D e
    simp at this
    push_cast
    linear_combination a * this - D a * e

variable (k) in
def IsCoordinates (y : ι → A) : Prop := (MvPolynomial.aeval (R := k) y).toRingHom.Etale

def Separates (t : A →ₐ[k] B) (y : ι → A) : Prop := ∀ δ ∈ tangent t, (∀ i, δ (y i) = 0) → δ = 0

theorem Separates.etale {t : A →ₐ[k] k} {y : ι → A} (h : Separates t y) (N : EtaleNhd t) :
    Separates N.point fun i => N.hom (y i) := fun δ hδ h0 =>
  tangent_eq_zero N.etale hδ (LinearMap.congr_fun (h (δ ∘ₗ N.hom.toLinearMap) (fun a b => by simp [hδ _ _]) h0))

theorem exists_separates [Fintype ι] {t : A →ₐ[k] k} (h : Module.rank k (tangent t) ≤ Fintype.card ι) :
    ∃ y : ι → A, Separates t y := by
  have : Module.Finite k (tangent t) := Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := k) (M := tangent t) (M' := ι → k)).1
    (by simpa using Module.finrank_le_of_rank_le h)
  choose y hy using fun i => LinearMap.flip_surjective_iff₁.2 (tangent t).injective_subtype (.proj i ∘ₗ f)
  refine ⟨y, fun δ hδ h0 => congrArg Subtype.val ((map_eq_zero_iff f hf (x := ⟨δ, hδ⟩)).1 (funext fun i => ?_))⟩
  exact (LinearMap.congr_fun (hy i) ⟨δ, hδ⟩).symm.trans (h0 i)

namespace IsCoordinates
variable {y : ι → A} (hy : IsCoordinates k y)
include hy

theorem comp {φ : A →ₐ[k] B} (hφ : (φ : A →+* B).Etale) : IsCoordinates k fun i => φ (y i) := by
  rw [IsCoordinates, ← MvPolynomial.comp_aeval]
  exact RingHom.Etale.stableUnderComposition _ _ hy hφ

theorem smooth [Finite ι] : Algebra.Smooth k A := by
  algebraize [(MvPolynomial.aeval (R := k) y).toRingHom]
  have : Algebra.Etale (MvPolynomial ι k) A := hy
  have : Algebra.Smooth k (MvPolynomial ι k) := {}
  exact .comp k (MvPolynomial ι k) A

theorem separates (t : A →ₐ[k] B) : Separates t y := fun δ hδ h0 =>
    tangent_eq_zero (φ := MvPolynomial.aeval y) hy hδ fun p => by
  induction p using MvPolynomial.induction_on with
  | C c => simp [tangent_algebraMap hδ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hδ _ _, hp, h0]

def field (i : ι) : Derivation k A A :=
  (exists_derivation_lift (φ := MvPolynomial.aeval y) hy (MvPolynomial.pderiv i)).choose

@[simp] theorem field_apply [DecidableEq ι] (i j : ι) : hy.field i (y j) = if i = j then 1 else 0 := by
  have : hy.field i _ = _ :=
    (exists_derivation_lift (φ := MvPolynomial.aeval y) hy (MvPolynomial.pderiv i)).choose_spec (.X j)
  simpa [Pi.single_apply, eq_comm (a := j)] using this

variable [Fintype ι]

theorem tangent_apply {t : A →ₐ[k] B} {δ} (hδ : δ ∈ tangent t) (f : A) :
    δ f = ∑ i, δ (y i) * t (hy.field i f) := by
  classical
  have := hy.separates t _ (sub_mem hδ (sum_mem (t := .univ) fun i _ =>
    Submodule.smul_mem _ (δ (y i)) (comp_mem_tangent t (hy.field i)))) (by simp)
  simpa [sub_eq_zero] using LinearMap.congr_fun this f

theorem derivation_apply (D : Derivation k A A) (f : A) : D f = ∑ i, D (y i) * hy.field i f :=
  hy.tangent_apply (comp_mem_tangent (.id k A) D) f

theorem mem_pow_succ [CharZero k] {t : A →ₐ[k] k} {f : A} {m : ℕ} (h0 : t f = 0) (hf : f ∈ RingHom.ker t ^ m)
    (h : ∀ i, hy.field i f ∈ RingHom.ker t ^ m) : f ∈ RingHom.ker t ^ (m + 1) := by
  classical
  set I := RingHom.ker t
  have hI (a : A) : a - algebraMap k A (t a) ∈ I := by simp [I]
  obtain ⟨E, hE⟩ : ∃ E : Derivation k A A, ∀ f, E f = ∑ i, (y i - algebraMap k A (t (y i))) * hy.field i f :=
    ⟨∑ i, (y i - algebraMap k A (t (y i))) • hy.field i, by simp⟩
  have h1 (a : A) (ha : a ∈ I) : E a - a ∈ I ^ 2 := by
    have := hy.separates (Ideal.Quotient.mkₐ k (I ^ 2)) ((Ideal.Quotient.mkₐ k (I ^ 2)).toLinearMap ∘ₗ
      (E.toLinearMap - .id + Algebra.linearMap k A ∘ₗ t.toLinearMap)) (fun a b => by
        have := Ideal.Quotient.eq_zero_iff_mem.2 (sq I ▸ Ideal.mul_mem_mul (hI a) (hI b))
        simp at this ⊢
        linear_combination this) (by simp [hE])
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [RingHom.mem_ker.1 ha] using LinearMap.congr_fun this a
  have h2 (m : ℕ) : ∀ a ∈ I ^ m, E a - m * a ∈ I ^ (m + 1) := by
    induction m with
    | zero => simp [hE, I]
    | succ m ih =>
      intro c hc
      rw [pow_succ] at hc
      refine Submodule.mul_induction_on hc (fun a ha b hb => ?_) fun a b ha hb => ?_
      · convert (I ^ (m + 1 + 1)).add_mem ((pow_succ I _).ge (Ideal.mul_mem_mul (ih a ha) hb))
          ((pow_add I m 2).ge (Ideal.mul_mem_mul ha (h1 b hb))) using 1
        simp; ring
      · convert add_mem ha hb using 1
        simp; ring
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [I]
  refine (Ideal.unit_mul_mem_iff_mem _ (isUnit_natCast k hm)).1 ((Submodule.sub_mem_iff_right _ ?_).1 (h2 m f hf))
  rw [hE, pow_succ']
  exact sum_mem fun i _ => Ideal.mul_mem_mul (hI _) (h i)

theorem exists_mul_eq_zero [CharZero k] {t : A →ₐ[k] k} {J : Ideal A} (hJ : J ≤ RingHom.ker t)
    (h : ∀ i, ∀ f ∈ J, hy.field i f ∈ J) : ∃ a, t a ≠ 0 ∧ ∀ f ∈ J, a * f = 0 := by
  have := hy.smooth
  have := Algebra.FiniteType.isNoetherianRing k A
  have h1 (m : ℕ) : J ≤ RingHom.ker t ^ m := by
    induction m with
    | zero => simp
    | succ m ih => exact fun f hf => hy.mem_pow_succ (hJ hf) (ih hf) fun i => ih (h i f hf)
  obtain ⟨a, ha, e⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (RingHom.ker t) J
    (IsNoetherian.noetherian _) fun f hf => by
      obtain ⟨r, hr⟩ := ((RingHom.ker t).mem_iInf_smul_pow_eq_bot_iff f).1 (by simpa using fun m => h1 m hf)
      exact hr ▸ Submodule.smul_mem_smul r.2 hf
  exact ⟨a, fun h => by simp [h] at ha, e⟩

end IsCoordinates

variable [DecidableEq ι] {t : A →ₐ[k] k}

variable (ι t) in
def HasFields : Prop := ∃ (p : Ideal A) (z w : ι → A) (D : ι → Derivation k A A), p.IsPrime ∧
  p ≤ RingHom.ker t ∧ (∀ i, w i ∉ p) ∧ ∀ i j, D i (z j) = if i = j then w i else 0

theorem HasFields.etale (h : HasFields ι t) (N : EtaleNhd t) : HasFields ι N.point := by
  obtain ⟨p, z, w, D, h1, h2, h3, h4⟩ := h
  obtain ⟨q, h5, h6, h7⟩ := N.exists_isPrime h1 h2
  choose D' hD using fun i => exists_derivation_lift N.etale (D i)
  exact ⟨q, N.hom ∘ z, N.hom ∘ w, D', h5, h6, by simpa [h7], by simp [hD, h4, apply_ite N.hom]⟩

variable [Fintype ι] [CharZero k]

theorem HasFields.exists_of_surjective (h : HasFields ι t) {y : ι → R} (hy : IsCoordinates k y) (π : R →ₐ[k] A)
    (hπ : Function.Surjective π) : ∃ N : EtaleNhd t, IsDomain N.B ∧ IsCoordinates k fun i => N.hom (π (y i)) := by
  obtain ⟨q, z, w, D, hq, hqt, hw, hD⟩ := h
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := q))
  have hp' := hp.1.1
  choose z' hz using fun i => hπ (z i)
  let c := Ideal.Quotient.mk p
  have hc (a) : c a = 0 ↔ a ∈ p := Ideal.Quotient.eq_zero_iff_mem
  let M : Matrix ι ι (A ⧸ p) := .of fun i l => c (D i (π (y l)))
  have hM (f i) : M.mulVec (fun l => c (π (hy.field l f))) i = c (D i (π f)) := by
    have := hy.tangent_apply (t := π) (δ := (D i).toLinearMap ∘ₗ π.toLinearMap) (fun a b => by simp; ring) f
    simpa [Matrix.mulVec, dotProduct, M] using congrArg c this.symm
  have h1 : M * .of (fun l j => c (π (hy.field l (z' j)))) = .diagonal fun i => c (w i) :=
    Matrix.ext fun i j => (hM (z' j) i).trans (by simp [hz, hD, Matrix.diagonal_apply, apply_ite c])
  have h2 : M.det ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ : ∃ i, w i ∈ p := by simpa [h0, Finset.prod_eq_zero_iff, hc] using congrArg Matrix.det h1.symm
    exact hw i (hpq hi)
  obtain ⟨a, ha, e⟩ := hy.exists_mul_eq_zero (t := t.comp π) (J := p.comap π) (fun f hf => hqt (hpq hf))
    fun l f hf => (hc _).1 (congrFun (Matrix.eq_zero_of_mulVec_eq_zero h2 (funext fun i =>
      (hM f i).trans ((hc _).2 (derivation_mem_minimalPrimes _ hp hf)))) l)
  have hap (m : ℕ) : π a ^ m ∉ p := fun h => ha (hqt (hpq (hp'.mem_of_pow_mem m h)))
  let N := EtaleNhd.away (t := t) (a := π a) ha
  refine ⟨N, ?_, hy.comp (φ := N.hom.comp π) ?_⟩
  · have := IsLocalization.isPrime_of_isPrime_disjoint (.powers (π a)) (Localization.Away (π a)) p hp'
      (Set.disjoint_left.2 (by rintro _ ⟨m, rfl⟩; exact hap m))
    rw [(Ideal.map_eq_bot_iff_le_ker _).2 fun f hf => ?_] at this
    · exact IsDomain.of_bot_isPrime _
    obtain ⟨f, rfl⟩ := hπ f
    exact (IsLocalization.map_eq_zero_iff (.powers (π a)) _ _).2
      ⟨⟨_, Submonoid.mem_powers _⟩, by simpa using congrArg π (e f hf)⟩
  · let _ : Algebra R (Localization.Away (π a)) := (N.hom.comp π).toRingHom.toAlgebra
    have : IsLocalization.Away a (Localization.Away (π a)) := by
      refine .mk a (IsLocalization.Away.algebraMap_isUnit (π a)) (fun s => ?_) fun f g hfg => ⟨1, ?_⟩
      · obtain ⟨m, f, hf⟩ := IsLocalization.Away.surj (π a) s
        obtain ⟨f, rfl⟩ := hπ f
        exact ⟨m, f, hf⟩
      · obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away (π a)) (π a)
          (a := π f) (b := π g) hfg
        linear_combination e (f - g) ((hp'.mem_or_mem (by simp [mul_sub, hm])).resolve_left (hap m))
    exact (RingHom.etale_algebraMap (R := R) (S := Localization.Away (π a))).2 (.of_isLocalizationAway a)

theorem HasFields.exists_isCoordinates [Algebra.FiniteType k A] (h : HasFields ι t) {y : ι → A}
    (hy : Separates t y) : ∃ N : EtaleNhd t, IsDomain N.B ∧ IsCoordinates k fun i => N.hom (y i) := by
  algebraize [(MvPolynomial.aeval (R := k) y).toRingHom]
  let P := MvPolynomial ι k
  have hX (i) : algebraMap P A (.X i) = y i := MvPolynomial.aeval_X ..
  have : Algebra.FiniteType P A := .of_restrictScalars_finiteType k P A
  have ht := RingHom.ker_isPrime t
  have : Algebra.IsUnramifiedAt P (RingHom.ker t) := by
    obtain ⟨a, ha, e⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (RingHom.ker t)
      (⊤ : Submodule A Ω[A⁄P]) Module.Finite.fg_top (by
        refine (KaehlerDifferential.span_range_derivation P A).ge.trans (Submodule.span_le.2 ?_)
        rintro _ ⟨a, rfl⟩
        refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
          ((RingHom.ker t • ⊤ : Submodule A Ω[A⁄P]).restrictScalars k) _).1 fun l hl => ?_
        have h1 (a : A) (x : Ω[A⁄P]) : l (a • x) = t a * l x := by
          simpa [sub_smul, sub_eq_zero] using (Submodule.mem_dualAnnihilator _).1 hl
            ((a - algebraMap k A (t a)) • x) (Submodule.smul_mem_smul (N := (⊤ : Submodule A Ω[A⁄P])) (by simp) trivial)
        exact LinearMap.congr_fun (hy (l ∘ₗ (KaehlerDifferential.D P A).toLinearMap.restrictScalars k)
          (fun a b => by simp [h1]; ring) (by simp [← hX])) a)
    change (⟨_, ht⟩ : PrimeSpectrum A) ∈ Algebra.unramifiedLocus P A
    rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff, Module.notMem_support_iff']
    exact fun x => ⟨a, fun h : t a = 0 => by simp [h] at ha, e x trivial⟩
  obtain ⟨f, hf, Q, π, hπ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := P) (RingHom.ker t)
  let N := EtaleNhd.away (t := t) hf
  algebraize [(algebraMap P Q.Ring).comp (algebraMap k P)]
  have hQ : IsCoordinates k fun i => algebraMap P Q.Ring (.X i) := by
    refine .comp (φ := IsScalarTower.toAlgHom k P Q.Ring) ?_ (RingHom.etale_algebraMap.2 inferInstance)
    rw [IsCoordinates, MvPolynomial.aeval_X_left]
    exact .of_bijective Function.bijective_id
  obtain ⟨M, h1, h2⟩ := (h.etale N).exists_of_surjective hQ (π.restrictScalars k) hπ
  refine ⟨N.trans M, h1, ?_⟩
  convert h2 using 2 with i
  exact congrArg M.hom ((π.commutes _).trans (congrArg N.hom (hX i))).symm

end MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz

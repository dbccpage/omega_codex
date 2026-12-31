import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function LocalRingUniversalProperty RingTheory.Sequence
open scoped TensorProduct
section
variable {A B U R : Type} [CommRing A] [CommRing B] [CommRing U] [CommRing R] {w : A} {m : ℕ} {J K : Ideal A}

def IsPowSaturatedMod (w : A) (m : ℕ) (J : Ideal A) : Prop := ∀ a, w ^ m * a ∈ J → a ∈ J ⊔ .span {w}

theorem IsPowSaturatedMod.step (h : IsPowSaturatedMod w m J) {t} (r : ∀ a, t * a ∈ J ⊔ .span {w} → a ∈ J ⊔ .span {w}) : IsPowSaturatedMod w m (J ⊔ .span {t}) := fun a ha => by
  have (j : ℕ) : ∀ k, j + k = m → ∃ b, w ^ j * (w ^ k * a - t * b) ∈ J := by
    induction j with
    | zero => rintro k rfl; exact (mem_sup.1 ha).imp fun _ h => of_eq h
    | succ j ih =>
      rintro k rfl
      obtain ⟨b, hb⟩ := ih (k + 1) (by omega)
      obtain ⟨s, hs⟩ := mem_sup.1 (h (w ^ (k + 1) * a - t * b) (of_eq (J.mul_mem_left (w ^ (k + 1)) hb)))
      obtain ⟨c, hc⟩ := mem_sup.1 (r b (mem_sup.2 ⟨w ^ k * a - s, of_eq (neg_mem hs)⟩))
      exact ⟨c, of_eq (add_mem hb (J.mul_mem_left (w ^ j * t) hc))⟩
  obtain ⟨b, hb⟩ := this m 0 rfl
  rw [sup_right_comm]; exact mem_sup.2 ⟨b, of_eq (h _ hb)⟩

theorem IsPowSaturatedMod.cut [IsLocalRing A] [IsNoetherianRing A] [IsRegularLocalRing B] (h : IsPowSaturatedMod w m ⊥) (nil : IsNilpotent w) {φ : A →+* B} (su : Surjective φ)
    (k : RingHom.ker φ = .span {w}) (rad : maximalIdeal A ≤ K.radical) : ∃ J ≤ K, IsPowSaturatedMod w m J ∧ IsArtinianRing (A ⧸ J) := by
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ B
  have mem (J a) : a ∈ J ⊔ Ideal.span {w} ↔ φ a ∈ J.map φ := by rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' φ su, k]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (maximalIdeal.isMaximal B).ne_top)
  obtain ⟨l, hl, reg, rfl⟩ := IsCM.exists_regular (K.map φ) (n := n) (by
    rw [hn, (K.map φ).height_eq_inf_minimalPrimes]
    exact le_iInf₂ fun P q => Ideal.height_mono (su.forall.2 fun a ha =>
      (q.1.1.comap φ).radical_le_iff.2 (Ideal.map_le_iff_le_comap.1 q.1.2) (rad fun u => ha (u.map φ))))
  obtain ⟨J, le, fl, e⟩ : ∃ J ≤ K, IsPowSaturatedMod w m J ∧ J.map φ = .ofList l := by
    clear hn
    induction l using List.reverseRecOn with
    | nil => exact ⟨⊥, bot_le, h, by simp⟩
    | append_singleton l t ih =>
      rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotient_iff_mem_of_smul_mem] at reg
      obtain ⟨J, le, fl, e⟩ := ih (fun a m => hl a (by simp [m])) reg.1
      obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ su).1 (hl t (by simp))
      refine ⟨_, sup_le le (K.span_singleton_le_iff_mem.2 ht), fl.step fun a => ?_, by simp [Ideal.map_sup, e, Ideal.map_span]⟩
      rw [mem, mem, e]; simpa using reg.2 (φ a)
  refine ⟨J, le, fl, isArtinianRing_iff_krullDimLE_zero.2 (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun P q => ?_)⟩
  have pr := q.1.1
  have kP : RingHom.ker φ ≤ P := k ▸ P.span_singleton_le_iff_mem.2 (nilradical_le_prime P nil)
  have pr' := Ideal.map_isPrime_of_surjective su kP
  have : P.map φ = maximalIdeal B := (le_maximalIdeal pr'.ne_top).eq_of_not_lt fun lt => (Ideal.height_strict_mono_of_isPrime lt).not_ge
    (hn ▸ (IsCM.length_le_height reg).trans (Ideal.height_mono (e ▸ Ideal.map_mono q.1.2)))
  rw [← sup_eq_left.2 kP, ← Ideal.comap_map_of_surjective' φ su, this]
  exact Ideal.comap_isMaximal_of_surjective φ su

variable [IsLocalRing R] [IsArtinianRing R]
theorem nil_iff {a : R} : IsNilpotent a ↔ ¬ IsUnit a := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits
theorem isLocalHom_of_nontrivial [Nontrivial A] (f : R →+* A) : IsLocalHom f := ⟨fun _ u => by_contra fun h => ((nil_iff.2 h).map f).not_isUnit u⟩

theorem exists_flat_artinian_order {w : U} {I Y 𝔮} (h : IsRibbon w I Y) (fl : Y ≤ sat (I (m + 1) ⊔ .span {w}) 𝔮) (reg : RegAt Y 𝔮) [IsNoetherianRing (U ⧸ I (m + 1))]
    (x : U →+* R) (un : ∀ a, IsUnit (x a) ↔ a ∉ 𝔮) (le : I (m + 1) ≤ RingHom.ker x) : ∃ (A : Type) (_ : CommRing A) (_ : IsArtinianRing A) (φ : U →+* A) (ψ : A →+* R),
      (∀ a, ψ (φ a) = x a) ∧ I (m + 1) ≤ RingHom.ker φ ∧ (∀ a, φ w ^ m * a = 0 → φ w ∣ a) ∧ ∀ a, ∃ r u, IsUnit (φ u) ∧ φ u * a = φ r := by
  have pr := reg.1
  have l : I (m + 1) ≤ Y := h.one ▸ h.anti (by omega)
  have pw (k) : w ^ k ∈ I k := by simpa [h.zero] using h.pow_mul k 0 1
  obtain ⟨A, _, _, _, φ, ψ, g, e⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (φ : U →+* A) (ψ : A →+* R),
      IsGerm (I (m + 1)) 𝔮 φ ∧ ∀ a, ψ (φ a) = x a := by
    obtain ⟨f, e⟩ : ∃ f : Localization.AtPrime 𝔮 →+* R, ∀ a, f (algebraMap _ _ a) = x a := ⟨_, IsLocalization.lift_eq (M := 𝔮.primeCompl) fun a => (un _).2 a.2⟩
    have k : (I (m + 1)).map (algebraMap _ _) ≤ RingHom.ker f := Ideal.map_le_iff_le_comap.2 fun a m => (e a).trans (le m)
    have := (Ideal.Quotient.lift _ f k).domain_nontrivial
    exact ⟨_, _, .of_surjective' _ Ideal.Quotient.mk_surjective, IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (U ⧸ I (m + 1)) 𝔮.primeCompl) _ inferInstance,
      _, Ideal.Quotient.lift _ f k, (germ_bot pr).quot bot_le, e⟩
  have eY : Y.map φ = .span {φ w} := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r m => ?_) ((Ideal.span_singleton_le_iff_mem _).2 (Y.mem_map_of_mem φ (by simpa [h.one] using pw 1)))
    obtain ⟨u, hu, s, k⟩ := (sat_sup pr).1 (fl m)
    exact Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ((g.unit.2 hu).dvd_mul_left.1 ⟨φ s, by simpa [sub_eq_zero] using g.zero k⟩))
  have : Nontrivial (A ⧸ Y.map φ) := Ideal.Quotient.nontrivial_iff.2 (g.isPrime h.prime l reg.le).ne_top
  have := (g.quot l).regAt.1 reg
  have f0 : IsPowSaturatedMod (φ w) m ⊥ := fun a z => by
    obtain ⟨r, u, hu, rfl⟩ := g.assoc a
    rw [Ideal.mem_bot, mul_left_comm, hu.mul_right_eq_zero, ← map_pow, ← map_mul, g.ker, sat_iff pr] at z
    obtain ⟨v, hv, z⟩ := z
    rw [mul_left_comm, h.pow_mul, h.one] at z
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (eY ▸ Y.mem_map_of_mem φ ((h.prime.mem_or_mem z).resolve_left fun m => hv (reg.le m))))
  obtain ⟨J, lJ, fJ, art⟩ := f0.cut (K := RingHom.ker ψ) ⟨m + 1, by rw [← map_pow, g.zero (pw _)]⟩ Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans eY)
    (g.max ▸ Ideal.map_le_iff_le_comap.2 fun a m => (nil_iff.2 fun u => (un a).1 u m).imp fun k z => by simpa [e] using z)
  refine ⟨_, _, art, (Ideal.Quotient.mk J).comp φ, Ideal.Quotient.lift J ψ lJ, e, fun a m => by simp [g.zero m],
    Ideal.Quotient.mk_surjective.forall.2 fun a z => ?_, Ideal.Quotient.mk_surjective.forall.2 fun a => ?_⟩
  · obtain ⟨s, k⟩ := mem_sup.1 (fJ a (Ideal.Quotient.eq_zero_iff_mem.1 z))
    exact ⟨Ideal.Quotient.mk J s, Ideal.Quotient.eq.2 k⟩
  · obtain ⟨r, u, hu, k⟩ := g.surj a
    exact ⟨r, u, (g.unit.2 hu).map (Ideal.Quotient.mk J), congrArg (Ideal.Quotient.mk J) k⟩

theorem flat_dvd [Algebra A B] [Module.Flat A B] {v : A} (h : ∀ a, v * a = 0 → w ∣ a) (b : B) (z : algebraMap A B v * b = 0) : algebraMap A B w ∣ b := by
  obtain ⟨k, a, y, e, z⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (ι := Unit) (f := fun _ => v) (x := fun _ => b) (by simpa [Algebra.smul_def] using z)
  rw [show b = _ from e ()]
  exact Finset.dvd_sum fun j _ => by rw [Algebra.smul_def]; exact (map_dvd _ (h _ (by simpa using z j))).mul_right _

def fracs (S : Subring A) : Subsemiring A where
  carrier := {a | ∃ u ∈ S, IsUnit u ∧ u * a ∈ S}
  zero_mem' := ⟨1, by simp⟩
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨u, a, b, c⟩ ⟨v, d, e, f⟩ => ⟨_, mul_mem a d, b.mul e, by rw [mul_mul_mul_comm]; exact mul_mem c f⟩
  add_mem' := fun ⟨u, a, b, c⟩ ⟨v, d, e, f⟩ => ⟨_, mul_mem a d, b.mul e, by convert add_mem (mul_mem c d) (mul_mem a f) using 1; ring⟩

theorem exists_change {O : Type} (V : Type) [CommRing O] [CommRing V] [Algebra O V] [Module.Finite O V] [Module.Flat O V] [Algebra O A] [IsArtinianRing A] [Algebra O R]
    (ψ : A →ₐ[O] R) (χ : V →ₐ[O] R) : ∃ (Q : Type) (_ : CommRing Q) (_ : IsLocalRing Q) (_ : IsArtinianRing Q) (_ : Algebra A Q) (_ : Module.Flat A Q) (j : V →+* Q) (o : Q →+* R),
      (∀ a : O, algebraMap A Q (algebraMap O A a) = j (algebraMap O V a)) ∧ (∀ a, o (algebraMap A Q a) = ψ a) ∧ (∀ a, o (j a) = χ a) ∧
      ∀ S, (∀ a, algebraMap A Q a ∈ fracs S) → (∀ a, j a ∈ fracs S) → ∀ a, a ∈ fracs S := by
  let f := (Algebra.TensorProduct.productMap ψ χ).toRingHom
  let P := (maximalIdeal R).comap f
  have : IsArtinianRing (A ⊗[O] V) := .of_finite A _
  obtain ⟨o, e⟩ : ∃ o : Localization.AtPrime P →+* R, ∀ a, o (algebraMap _ _ a) = f a := ⟨_, IsLocalization.lift_eq (M := P.primeCompl) fun a => not_not.1 a.2⟩
  refine ⟨Localization.AtPrime P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (algebraMap (A ⊗[O] V) _).comp Algebra.TensorProduct.includeRight.toRingHom, o, fun a => congrArg (algebraMap (A ⊗[O] V) _) (Algebra.TensorProduct.includeRight.commutes a).symm,
    fun a => (e _).trans (Algebra.TensorProduct.productMap_left_apply ..), fun a => (e _).trans (Algebra.TensorProduct.productMap_right_apply ..), fun S h k a => ?_⟩
  have (b : A ⊗[O] V) : algebraMap _ _ b ∈ fracs S := by
    induction b with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | tmul a b => rw [show a ⊗ₜ[O] b = a ⊗ₜ 1 * 1 ⊗ₜ b by simp, map_mul]; exact mul_mem (h a) (k b)
  obtain ⟨⟨b, c⟩, z⟩ := IsLocalization.surj P.primeCompl a
  obtain ⟨⟨u, u₁, u₂, u₃⟩, v, v₁, v₂, v₃⟩ := And.intro (this b) (this c)
  refine ⟨_, mul_mem u₁ v₃, u₂.mul (v₂.mul (IsLocalization.map_units _ c)), ?_⟩
  convert mul_mem v₁ u₃ using 1
  linear_combination u * v * z
end

variable {O U : Type} [CommRing O] [CommRing U] [Algebra O U] {E : Scal O} {R : ArtinLocalAlgebra E.κ} (x : Tay E U R) (J : Ideal U) (w : U) (m : ℕ)

structure Order where
  (Λ Q : Type)
  [i₁ : CommRing Λ] [i₂ : IsCNL Λ] [i₃ : Algebra E.Λ Λ] [i₄ : Algebra O Λ] [i₅ : IsScalarTower O E.Λ Λ] [i₆ : Module.Finite E.Λ Λ]
  [i₇ : CommRing Q] [i₈ : IsLocalRing Q] [i₉ : IsArtinianRing Q] [i₁₀ : Algebra Λ Q] [i₁₁ : IsFractionRing Λ Q]
  y : U →ₐ[O] Λ
  e : Λ →ₐ[E.Λ] E.Λ
  o : Q →+* R
  o_alg : ∀ a, o (algebraMap Λ Q (algebraMap E.Λ Λ a)) = algebraMap _ _ a
  o_y : ∀ a, o (algebraMap Λ Q (y a)) = x.f a
  res : ∀ a, R.r (o (algebraMap Λ Q a)) = algebraMap _ _ (e a)
  nil : ∀ a, e a = 0 → IsNilpotent a
  [loc : IsLocalHom e.toRingHom]
  ker : J ≤ RingHom.ker y
  flat : ∀ a : Q, y w ^ m • a = 0 ↔ ∃ b, a = y w • b

variable {x J w m}

theorem order_of [Module.Finite O E.Λ] [IsNoetherianRing (U ⧸ J)] {Q : Type} [CommRing Q] [IsLocalRing Q] [IsArtinianRing Q] [Algebra E.Λ Q] [Algebra O Q] [IsScalarTower O E.Λ Q]
    (y : U →ₐ[O] Q) (o : Q →ₐ[E.Λ] R) (oy : ∀ a, o (y a) = x.f a) (k : J ≤ RingHom.ker y) (fl : ∀ a, y w ^ m * a = 0 ↔ y w ∣ a)
    (gen : ∀ S : Subalgebra E.Λ Q, (∀ a, y a ∈ S) → ∀ a, a ∈ fracs S.toSubring) : Nonempty (Order x J w m) := by
  obtain ⟨Λ, _, mem, res⟩ : ∃ Λ : Subalgebra E.Λ Q, IsNoetherianRing Λ ∧ (∀ a, y a ∈ Λ) ∧ ∀ a ∈ Λ, R.r (o a) ∈ (Algebra.ofId E.Λ E.κ).range := by
    have : IsNoetherianRing ((U ⧸ J) ⊗[O] E.Λ) := .of_finite (U ⧸ J) _
    have := isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm O (U ⧸ J) E.Λ).toRingEquiv
    let f := Algebra.TensorProduct.lift (Algebra.ofId E.Λ Q) (Ideal.Quotient.liftₐ J y k) fun _ _ => .all _ _
    have e (c a) : f (c ⊗ₜ Ideal.Quotient.mk J a) = algebraMap _ _ c * y a := rfl
    refine ⟨f.range, inferInstance, fun a => ⟨_, (e 1 a).trans (by simp)⟩, fun a m => ?_⟩
    obtain ⟨b, rfl⟩ := f.mem_range.1 m
    clear m
    induction b with
    | zero => simp
    | add _ _ a b => simp only [map_add]; exact add_mem a b
    | tmul c a =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨c * x.pt a, by simp [e, oy, x.res, Lat.r_const]⟩
  obtain ⟨e, he⟩ : ∃ e : Λ →ₐ[E.Λ] E.Λ, ∀ a : Λ, R.r (o a) = algebraMap _ _ (e a) :=
    let i := AlgEquiv.ofInjective (Algebra.ofId E.Λ E.κ) (FaithfulSMul.algebraMap_injective _ _)
    ⟨i.symm.toAlgHom.comp (((R.r.restrictScalars E.Λ).comp (o.comp Λ.val)).codRestrict _ fun a => res a a.2), fun a => congrArg Subtype.val (i.apply_symm_apply ⟨_, res a a.2⟩).symm⟩
  have nil (a) (z : e a = 0) : IsNilpotent a := (IsNilpotent.map_iff (f := Λ.val) Subtype.val_injective).1 (nil_iff.2 fun u => ((u.map o).map R.r).ne_zero (by simp [he, z]))
  have : Module.Finite E.Λ Λ := Module.finite_of_surjective_of_ker_le_nilradical e (fun c => ⟨_, e.commutes c⟩) nil (IsNoetherian.noetherian _)
  have : IsLocalHom e.toRingHom := ⟨fun a u => by simpa using (nil (a - algebraMap _ _ (e a)) (by simp)).isUnit_add_right_of_commute (u.map (algebraMap _ Λ)) (.all _ _)⟩
  have := e.toRingHom.domain_isLocalRing
  have := isCNL_of_finite_of_isLocalRing (algebraMap E.Λ Λ) (RingHom.finite_algebraMap.2 inferInstance)
  have : IsFractionRing Λ Q := by
    refine (isLocalization_iff _ _).2 ⟨fun a => by_contra fun h => ?_, fun a => ?_, fun h => ⟨1, congrArg _ (Subtype.ext h)⟩⟩
    · obtain ⟨k, z⟩ := nil_iff.2 h
      exact nonZeroDivisors.ne_zero (pow_mem a.2 k) (Subtype.ext z)
    · obtain ⟨u, u₁, u₂, u₃⟩ := gen Λ mem a
      exact ⟨(⟨_, u₃⟩, ⟨⟨u, u₁⟩, mem_nonZeroDivisors_of_injective (f := Λ.val) Subtype.val_injective u₂.mem_nonZeroDivisors⟩), mul_comm _ _⟩
  have : IsScalarTower O E.Λ Λ := .of_algebraMap_eq fun a => Subtype.ext (IsScalarTower.algebraMap_apply O E.Λ Q a)
  exact ⟨⟨Λ, Q, (⟨y.toRingHom.codRestrict Λ mem, fun a => Subtype.ext (y.commutes a)⟩ : U →ₐ[O] Λ), e, o, o.commutes, oy, he, nil, fun a m => Subtype.ext (k m), fl⟩⟩

theorem unit_jet {a} : IsUnit (x.f a) ↔ a ∉ x.prime := by rw [Lat.unit_iff_r, x.res]; simp

theorem nonempty_order [Module.Finite O E.Λ] [Module.Flat O E.Λ] {I Y} (h : IsRibbon w I Y) (fl : Y ≤ sat (I (m + 1) ⊔ .span {w}) x.prime) (reg : RegAt Y x.prime)
    [IsNoetherianRing (U ⧸ I (m + 1))] (le : I (m + 1) ≤ x.ker) : Nonempty (Order x (I (m + 1)) w m) := by
  have : IsArtinianRing R := .of_finite E.κ R
  obtain ⟨A, _, _, φ, ψ, e, k, fl, gen⟩ := exists_flat_artinian_order h fl reg x.f.toRingHom (fun _ => unit_jet) le
  let := (φ.comp (algebraMap O U)).toAlgebra
  obtain ⟨Q, _, _, _, _, _, j, o, c, oi, oj, gen'⟩ := exists_change E.Λ ⟨ψ, fun a => (e _).trans (x.f.commutes a)⟩ (IsScalarTower.toAlgHom O E.Λ R)
  let := j.toAlgebra
  let := (j.comp (algebraMap O _)).toAlgebra
  have : IsScalarTower O E.Λ Q := .of_algebraMap_eq' rfl
  let y : U →ₐ[O] Q := ⟨(algebraMap A Q).comp φ, c⟩
  have ky : I (m + 1) ≤ RingHom.ker y := fun a m => (congrArg (algebraMap A Q) (k m)).trans (map_zero _)
  refine order_of y ⟨o, oj⟩ (fun a => (oi _).trans (e a)) ky (fun a => ⟨fun z => flat_dvd fl a (by rwa [map_pow]), ?_⟩)
    fun S m => gen' _ (fun a => ?_) fun a => ⟨1, one_mem _, isUnit_one, mul_mem (one_mem _) (S.algebraMap_mem a)⟩
  · rintro ⟨b, rfl⟩
    rw [← mul_assoc, ← pow_succ, ← map_pow, show y _ = 0 from ky (by simpa [h.zero] using h.pow_mul (m + 1) 0 1), zero_mul]
  · obtain ⟨r, u, hu, z⟩ := gen a
    exact ⟨algebraMap A Q (φ u), m u, hu.map _, by rw [← map_mul, z]; exact m r⟩

namespace Order
attribute [instance] i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ i₁₀ i₁₁ loc
variable (M : Order x J w m)
instance (priority := high) : IsLocalRing M.Λ := M.i₂.isLocalRing

def out : M.Λ →ₐ[E.Λ] R := ⟨M.o.comp (algebraMap _ _), M.o_alg⟩
theorem out_y (a) : M.out (M.y a) = x.f a := M.o_y a
theorem e_y (a) : M.e (M.y a) = x.pt a := FaithfulSMul.algebraMap_injective _ E.κ (by rw [← M.res, M.o_y, x.res])
theorem y_loc (l : IsLocalHom x.pt) : IsLocalHom M.y := ⟨fun a u => l.1 a (M.e_y a ▸ u.map M.e)⟩

theorem unit {a} : IsUnit (algebraMap M.Λ M.Q a) ↔ M.e a ≠ 0 := by
  have := isLocalHom_of_nontrivial M.o
  rw [← isUnit_map_iff M.o, Lat.unit_iff_r, M.res]; simp

theorem regular {a} : _root_.IsRegular a ↔ M.e a ≠ 0 := by
  rw [← M.unit, isRegular_iff_mem_nonZeroDivisors]
  exact ⟨fun h => IsLocalization.map_units _ ⟨a, h⟩, fun u => mem_nonZeroDivisors_of_injective (IsFractionRing.injective _ _) u.mem_nonZeroDivisors⟩

instance : IsAddTorsionFree M.Λ := ⟨fun n h a b e => ((M.regular (a := n)).2 fun z => h (by simpa using congrArg (algebraMap _ E.κ) z)).left (by simpa using e)⟩
instance : Module.IsTorsionFree E.Λ M.Λ := ⟨fun c h a b e => ((M.regular (a := algebraMap _ _ c)).2 (by simpa using h.ne_zero)).left (by simpa [Algebra.smul_def] using e)⟩

theorem dvd_pow {a b} (h : M.e a ∣ M.e b) : ∃ k, a ∣ b ^ k := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, z⟩ := M.nil (b - a * algebraMap _ _ c) (by simp [h])
  exact ⟨k, dvd_of_mul_right_dvd (by simpa [z] using sub_dvd_pow_sub_pow b (b - a * algebraMap _ _ c) k)⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel.Order

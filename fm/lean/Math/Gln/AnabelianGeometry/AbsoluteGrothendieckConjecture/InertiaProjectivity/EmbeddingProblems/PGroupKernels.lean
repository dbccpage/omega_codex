import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.CentralElementOrderP
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting

variable (p : ℕ) [Fact p.Prime]

def LiftingKernelOrderP : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P),
    IsOpen (H : Set (padicInertiaSubgroup p)) → IsPrimitiveRoot ζ p → ζ ∈ InertiaFixedElements₂ p H → IsPGroup p P' →
    Function.Surjective q → Nat.card q.ker = p → Lifts p H q

def LiftingAbelianPKernel : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P),
    IsOpen (H : Set (padicInertiaSubgroup p)) → Function.Surjective q → IsPGroup p q.ker →
    (∀ a ∈ q.ker, ∀ b ∈ q.ker, a * b = b * a) → Lifts p H q

theorem card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G] (Z : Subgroup G) (hZ : Z ≠ ⊥) :
    Nat.card (G ⧸ Z) < Nat.card G := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
  have h1 : 1 < Nat.card Z := Z.one_lt_card_iff_ne_bot.2 hZ
  have h2 : 0 < Nat.card (G ⧸ Z) := Nat.card_pos
  nlinarith

theorem lifts_of_isPGroup (hC : LiftingKernelOrderP p) (H : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p)
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hζ : IsPrimitiveRoot ζ p) (hζH : ζ ∈ InertiaFixedElements₂ p H) :
    ∀ (n : ℕ) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P), Nat.card P' = n →
      IsPGroup p P' → Function.Surjective q → Lifts p H q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P' P _ _ _ q hn hP hq
  by_cases hk : q.ker = ⊥
  · exact lifts_of_bijective p H q ⟨(MonoidHom.ker_eq_bot_iff q).1 hk, hq⟩
  obtain ⟨z, hzk, hzo, hzc⟩ := exists_central_orderOf_eq_prime_mem_normal p hP q.ker hk
  let Z : Subgroup P' := Subgroup.zpowers z
  have : Z.Normal := ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have h1 : Commute g z := hzc g
    have h2 : g * z ^ k * g⁻¹ = z ^ k := by
      rw [(h1.zpow_right k).eq, mul_inv_cancel_right]
    rw [h2]; exact hx⟩
  have hZ : ∀ x ∈ Z, q x = 1 := fun x hx => (Subgroup.zpowers_le.2 hzk) hx
  have hZb : Z ≠ ⊥ := by
    intro h
    have h1 : z = 1 := Subgroup.zpowers_eq_bot.1 h
    rw [h1, orderOf_one] at hzo
    exact (Fact.out : p.Prime).one_lt.ne hzo
  refine lifts_of_lifts_quotient p H q Z hZ ?_ ?_
  · refine ih _ (hn ▸ card_quotient_lt_of_ne_bot Z hZb) (P' ⧸ Z) P _ rfl (hP.to_quotient Z) ?_
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨(x : P' ⧸ Z), rfl⟩
  · refine hC H ζ P' (P' ⧸ Z) _ hH hζ hζH hP (QuotientGroup.mk'_surjective Z) ?_
    rw [QuotientGroup.ker_mk', Nat.card_zpowers, hzo]

theorem exists_lift_of_isPGroup_ker_image (hC : LiftingKernelOrderP p) (H : Subgroup (padicInertiaSubgroup p)) (ζ : PadicAlgebraicClosure p)
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hζ : IsPrimitiveRoot ζ p) (hζH : ζ ∈ InertiaFixedElements₂ p H)
    {P' P : Type} [Group P'] [Group P] [Finite P'] (q : P' →* P) (hq : Function.Surjective q)
    (hk : IsPGroup p q.ker) (φ : H →* P) (hφ : IsLocallyConstant φ) (R : Subgroup P)
    (hRp : IsPGroup p R) (hR : ∀ h, φ h ∈ R) :
    ∃ φ' : H →* P', IsLocallyConstant φ' ∧ ∀ h, q (φ' h) = φ h :=
  exists_lift_of_lifts_restrict_comap p H q φ hφ R hR
    (lifts_of_isPGroup p hC H ζ hH hζ hζH _ (R.comap q) R (q.subgroupComap R) rfl
      (hRp.comap_of_ker_isPGroup q hk) (q.subgroupComap_surjective_of_surjective R hq))

theorem lifts_isPGroup_ker_of_abelian_ker (hAb : LiftingAbelianPKernel p) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∀ (n : ℕ) (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P), Nat.card P' = n →
      Function.Surjective q → IsPGroup p q.ker → Lifts p H q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P' P _ _ _ q hn hq hker
  by_cases hk : q.ker = ⊥
  · exact lifts_of_bijective p H q ⟨(MonoidHom.ker_eq_bot_iff q).1 hk, hq⟩
  let Z : Subgroup P' := (Subgroup.center q.ker).map q.ker.subtype
  have : Z.Normal := ConjAct.normal_of_characteristic_of_normal
  have hZ : ∀ x ∈ Z, q x = 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hZb : Z ≠ ⊥ := by
    have : Nontrivial q.ker := (Subgroup.nontrivial_iff_ne_bot _).2 hk
    have : Nontrivial (Subgroup.center q.ker) := hker.center_nontrivial
    obtain ⟨c, hc⟩ := exists_ne (1 : Subgroup.center q.ker)
    intro h
    have h1 : ((c : q.ker) : P') ∈ Z := ⟨c, c.2, rfl⟩
    rw [h, Subgroup.mem_bot] at h1
    exact hc (Subtype.ext (Subtype.ext h1))
  refine lifts_of_lifts_quotient p H q Z hZ ?_ ?_
  · refine ih _ (hn ▸ card_quotient_lt_of_ne_bot Z hZb) (P' ⧸ Z) P _ rfl ?_ ?_
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨(x : P' ⧸ Z), rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have hx : x ∈ q.ker := hy
      obtain ⟨k, hk'⟩ := hker ⟨x, hx⟩
      refine ⟨k, Subtype.ext ?_⟩
      have h1 : x ^ p ^ k = 1 := congrArg Subtype.val hk'
      show (x : P' ⧸ Z) ^ p ^ k = 1
      rw [← QuotientGroup.mk_pow, h1]
      rfl
  · refine hAb H P' (P' ⧸ Z) _ hH (QuotientGroup.mk'_surjective Z) ?_ ?_
    · rw [QuotientGroup.ker_mk']
      exact (hker.to_subgroup (Subgroup.center q.ker)).map _
    · intro a ha b hb
      rw [QuotientGroup.ker_mk'] at ha hb
      obtain ⟨a', _, rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hb' a')

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding

import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.Devissage

section FixedVector
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] [Finite A] {n r : ℕ}
  [Fact n.Prime]

theorem exists_fixed_mod (hA : ∀ x : A, n ^ r • x = 0)
    (hG : ∀ γ : G, ∃ m : ℕ, ∀ x : A, γ ^ n ^ m • x = x) {T : AddSubgroup A}
    (hT : ∀ γ : G, ∀ x ∈ T, γ • x ∈ T) (hne : T ≠ ⊤) :
    ∃ x : A, addOrderOf (x : A ⧸ T) = n ∧ ∀ γ : G, γ • x - x ∈ T := by
  let _ : MulAction G (A ⧸ T) :=
    { smul := fun γ => QuotientAddGroup.map T T (DistribSMul.toAddMonoidHom A γ) (hT γ)
      one_smul := by rintro ⟨x⟩; exact congrArg QuotientAddGroup.mk (one_smul G x)
      mul_smul := by rintro γ δ ⟨x⟩; exact congrArg QuotientAddGroup.mk (mul_smul γ δ x) }
  have hP : IsPGroup n (MulAction.toPermHom G (A ⧸ T)).range := by
    rintro ⟨_, γ, rfl⟩
    obtain ⟨m, hm⟩ := hG γ
    refine ⟨m, Subtype.ext ((map_pow (MulAction.toPermHom G (A ⧸ T)) γ _).symm.trans ?_)⟩
    ext ⟨x⟩
    exact congrArg QuotientAddGroup.mk (hm x)
  have hdvd (b : A ⧸ T) (hb : b ≠ 0) : n ∣ addOrderOf b := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
    have : n ^ r • (x : A ⧸ T) = 0 := congrArg QuotientAddGroup.mk (hA x)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 (addOrderOf_dvd_of_nsmul_eq_zero this)
    rw [hk]
    refine dvd_pow_self n fun h => hb ?_
    rwa [h, pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hk
  have := QuotientAddGroup.nontrivial_iff.2 hne
  obtain ⟨c, hc⟩ := exists_ne (0 : A ⧸ T)
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point (A ⧸ T)
    ((hdvd c hc).trans (addOrderOf_dvd_natCard c)) (a := 0)
    (by rintro ⟨_, γ, rfl⟩; exact congrArg QuotientAddGroup.mk (smul_zero γ))
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  refine ⟨(addOrderOf (x : A ⧸ T) / n) • x,
    addOrderOf_nsmul_addOrderOf_sub (addOrderOf_pos _).ne' (hdvd _ hb0.symm), fun γ => ?_⟩
  rw [smul_comm, ← smul_sub]
  exact nsmul_mem (QuotientAddGroup.eq_iff_sub_mem.1 (hb ⟨_, γ, rfl⟩)) _

end FixedVector

variable {p : ℕ} [Fact p.Prime]

structure Isotropic (Γ : Subgroup (AbsGalois p)) (A Z : Type) [AddCommGroup A]
    [DistribMulAction Γ A] [AddCommGroup Z] where
  e : A → A → PadicAlgCl p
  ne_zero : ∀ x y, e x y ≠ 0
  add_left : ∀ x x' y, e (x + x') y = e x y * e x' y
  add_right : ∀ x y y', e x (y + y') = e x y * e x y'
  equivariant : ∀ (γ : Γ) x y, e (γ • x) (γ • y) = γ.1 (e x y)
  z : Z →+ Γ → A
  locallyConstant : ∀ u, IsLocallyConstant (z u)
  cocycle : ∀ u σ τ, z u (σ * τ) = z u σ + σ • z u τ
  orthogonal : ∀ u v, IsCoboundary Γ fun σ τ => e (z u σ) (σ • z v τ)

namespace Isotropic
variable {Γ : Subgroup (AbsGalois p)} {A Z : Type} [AddCommGroup A] [DistribMulAction Γ A]
  [AddCommGroup Z] (I : Isotropic Γ A Z) {n : ℕ} [Fact n.Prime] {ζ : PadicAlgCl p}
  {T : AddSubgroup A} {x : A}

theorem zero_left (y : A) : I.e 0 y = 1 :=
  (mul_eq_left₀ (I.ne_zero 0 y)).1 (by rw [← I.add_left, add_zero])

theorem zero_right (x : A) : I.e x 0 = 1 :=
  (mul_eq_left₀ (I.ne_zero x 0)).1 (by rw [← I.add_right, add_zero])

theorem nsmul_left (k : ℕ) (x y : A) : I.e (k • x) y = I.e x y ^ k := by
  induction k with
  | zero => simp [zero_left]
  | succ k ih => rw [succ_nsmul, I.add_left, ih, pow_succ]

def valuedIn (T : AddSubgroup A) : AddSubgroup Z where
  carrier := {u | ∀ σ, I.z u σ ∈ T}
  zero_mem' := by simp
  add_mem' hu hv σ := by simpa using add_mem (hu σ) (hv σ)
  neg_mem' hu σ := by simpa using hu σ

def perp (T : AddSubgroup A) : AddSubgroup A where
  carrier := {y | ∀ x ∈ T, I.e x y = 1}
  zero_mem' x _ := I.zero_right x
  add_mem' hy hy' x hx := by rw [I.add_right, hy x hx, hy' x hx, mul_one]
  neg_mem' {y} hy x hx := by simpa [hy x hx, zero_right] using (I.add_right x y (-y)).symm

theorem eq_of_sub_mem {x x' y : A} (h : x - x' ∈ T) (hy : y ∈ I.perp T) : I.e x y = I.e x' y := by
  rw [← sub_add_cancel x x', I.add_left, hy _ h, one_mul]

theorem exists_characters_left {T' : AddSubgroup A} (hx : addOrderOf (x : A ⧸ T) = n)
    (hgen : ∀ a ∈ T', ∃ k : ℕ, (a : A ⧸ T) = k • (x : A ⧸ T))
    (htriv : ∀ γ : Γ, ∀ a ∈ T', γ • a - a ∈ T) :
    ∃ φ : I.valuedIn T' →+ Γ → ZMod n, (∀ u, IsCharacter (φ u)) ∧
      φ.ker = (I.valuedIn T).addSubgroupOf (I.valuedIn T') ∧
      ∀ u σ, I.z u.1 σ - (φ u σ).val • x ∈ T := by
  have hmod (k : ℕ) : (k % n) • (x : A ⧸ T) = k • (x : A ⧸ T) := hx ▸ mod_addOrderOf_nsmul _ k
  let ι : ZMod n →+ A ⧸ T := .mk' (fun k => k.val • (x : A ⧸ T)) fun k l => by
    rw [ZMod.val_add, hmod, add_nsmul]
  have hι : Function.Injective ι := fun k l h => ZMod.val_injective n <|
    nsmul_injOn_Iio_addOrderOf (k.val_lt.trans_eq hx.symm) (l.val_lt.trans_eq hx.symm) h
  have (u : I.valuedIn T') (σ : Γ) : ∃ k, ι k = I.z u.1 σ := by
    obtain ⟨k, hk⟩ := hgen _ (u.2 σ)
    exact ⟨k, by simp [ι, hmod, hk]⟩
  choose φ hφ using this
  refine ⟨.mk' φ fun u v => funext fun σ => hι (by simp [hφ]), fun u => ⟨?_, fun σ τ => hι ?_⟩, ?_,
    fun u σ => QuotientAddGroup.eq_iff_sub_mem.1 (hφ u σ).symm⟩
  · refine .desc _ ι ?_ hι
    simpa [Function.comp_def, hφ] using (I.locallyConstant u.1).comp ((↑) : A → A ⧸ T)
  · simp [hφ, I.cocycle, QuotientAddGroup.eq_iff_sub_mem.2 (htriv σ _ (u.2 τ))]
  · ext u
    refine funext_iff.trans (forall_congr' fun σ => hι.eq_iff.symm.trans ?_)
    simp [hφ]

theorem exists_characters_right (hζ : IsPrimitiveRoot ζ n) (hfix : ∀ σ ∈ Γ, σ ζ = ζ)
    (hx : n • x ∈ T) (htriv : ∀ γ : Γ, γ • x - x ∈ T) :
    ∃ ψ : I.valuedIn (I.perp T) →+ Γ → ZMod n, (∀ v, IsCharacter (ψ v)) ∧
      ∀ v (σ τ : Γ), I.e x (σ • I.z v.1 τ) = ζ ^ (ψ v τ).val := by
  let χ := AddChar.zmodChar n hζ.pow_eq_one
  have hχ : Function.Injective χ := fun k l h =>
    ZMod.val_injective n (hζ.pow_inj k.val_lt l.val_lt h)
  have (v : I.valuedIn (I.perp T)) (σ : Γ) : ∃ k, χ k = I.e x (I.z v.1 σ) := by
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one ((I.nsmul_left n x _).symm.trans (v.2 σ _ hx))
    exact ⟨k, (AddChar.zmodChar_apply' _ k).trans hk⟩
  choose ψ hψ using this
  have key (v : I.valuedIn (I.perp T)) (σ τ : Γ) : I.e x (σ • I.z v.1 τ) = χ (ψ v τ) := by
    rw [← smul_inv_smul σ x, I.equivariant, I.eq_of_sub_mem (htriv _) (v.2 τ), ← hψ,
      AddChar.zmodChar_apply, map_pow, hfix _ σ.2]
  refine ⟨.mk' ψ fun u v => funext fun σ => hχ (by simp [χ.map_add_eq_mul, hψ, I.add_right]),
    fun v => ⟨?_, fun σ τ => hχ ?_⟩, key⟩
  · refine .desc _ χ ?_ hχ
    simpa [Function.comp_def, hψ] using (I.locallyConstant v.1).comp (I.e x)
  · simp [χ.map_add_eq_mul, hψ, I.cocycle, I.add_right, key]

variable (h : HilbertSymbolBound p n) (hΓ : IsOpen (Γ : Set (AbsGalois p)))
  (hζ : IsPrimitiveRoot ζ n) (hfix : ∀ σ ∈ Γ, σ ζ = ζ)
include h hΓ hζ hfix

theorem relIndex_mul_relIndex_mem {T' : AddSubgroup A} (hT : ∀ γ : Γ, ∀ a ∈ T, γ • a ∈ T)
    (hx : addOrderOf (x : A ⧸ T) = n) (hx' : x ∈ T')
    (hgen : ∀ a ∈ T', ∃ k : ℕ, (a : A ⧸ T) = k • (x : A ⧸ T))
    (htriv : ∀ γ : Γ, ∀ a ∈ T', γ • a - a ∈ T) :
    (I.valuedIn T).relIndex (I.valuedIn T') *
      (I.valuedIn (I.perp T')).relIndex (I.valuedIn (I.perp T)) ∈
        Set.Ioc 0 (n ^ (2 + wildDegree Γ n)) := by
  obtain ⟨φ, hφ, hφker, hφx⟩ := I.exists_characters_left hx hgen htriv
  obtain ⟨ψ, hψ, hψx⟩ := I.exists_characters_right hζ hfix (T := T) (x := x)
    ((QuotientAddGroup.eq_zero_iff _).1 (hx ▸ addOrderOf_nsmul_eq_zero (x : A ⧸ T)))
    (htriv · x hx')
  have hψker : ψ.ker = (I.valuedIn (I.perp T')).addSubgroupOf (I.valuedIn (I.perp T)) := by
    ext v
    refine funext_iff.trans (forall_congr' fun τ => ?_)
    have hv := hψx v 1 τ
    rw [one_smul] at hv
    refine ⟨fun h0 a ha => ?_, fun h1 => ?_⟩
    · obtain ⟨k, hk⟩ := hgen a ha
      refine (I.eq_of_sub_mem (x' := k • x) (QuotientAddGroup.eq_iff_sub_mem.1 hk) (v.2 τ)).trans ?_
      simp [nsmul_left, hv, h0]
    · exact (ZMod.val_eq_zero _).1 <| Nat.eq_zero_of_dvd_of_lt
        (hζ.dvd_of_pow_eq_one _ (hv.symm.trans (h1 x hx'))) (ZMod.val_lt _)
  obtain ⟨_, _, hle⟩ := h Γ ζ φ.range ψ.range hΓ hζ hfix (by rintro _ ⟨u, rfl⟩; exact hφ u)
    (by rintro _ ⟨v, rfl⟩; exact hψ v) <| by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      convert I.orthogonal u v using 3 with σ τ
      have hv : σ • I.z v.1 τ ∈ I.perp T := fun a ha => by
        rw [← smul_inv_smul σ a, I.equivariant, v.2 τ _ (hT _ a ha), map_one]
      rw [I.eq_of_sub_mem (hφx u σ) hv, nsmul_left, hψx, ZMod.val_mul,
        ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_mul']
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, ← hφker, ← hψker, AddSubgroup.index_ker,
    AddSubgroup.index_ker]
  exact ⟨Nat.mul_pos Nat.card_pos Nat.card_pos, hle⟩

theorem card_sq_le [Finite A] {r : ℕ} (hA : ∀ x : A, n ^ r • x = 0)
    (hG : ∀ γ : Γ, ∃ m : ℕ, ∀ x : A, γ ^ n ^ m • x = x) (hz : Function.Injective I.z)
    (he : ∀ y, (∀ x, I.e x y = 1) → y = 0) :
    Finite Z ∧ Nat.card Z ^ 2 ≤ Nat.card A ^ (2 + wildDegree Γ n) := by
  have hbot : I.valuedIn ⊥ = ⊥ :=
    eq_bot_iff.2 fun u hu => (map_eq_zero_iff _ hz).1 (funext hu)
  have htop : I.valuedIn ⊤ = ⊤ := eq_top_iff.2 fun _ _ _ => trivial
  have hperp : I.perp ⊥ = ⊤ := eq_top_iff.2 fun y _ x hx => (AddSubgroup.mem_bot.1 hx) ▸ I.zero_left y
  have hperp' : I.perp ⊤ = ⊥ := eq_bot_iff.2 fun y hy => he y fun x => hy x trivial
  obtain ⟨T, ⟨hT, hpos, hle⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun T : AddSubgroup A => (∀ γ : Γ, ∀ a ∈ T, γ • a ∈ T) ∧
      Nat.card (I.valuedIn T) * (I.valuedIn (I.perp T)).index ∈
        Set.Ioc 0 (Nat.card T ^ (2 + wildDegree Γ n)))
    ⟨⊥, by simp, by rw [hbot, hperp, htop]; simp⟩
  suffices T = ⊤ by
    rw [this, htop, hperp', hbot, AddSubgroup.index_bot, AddSubgroup.card_top] at hpos hle
    exact ⟨Nat.finite_of_card_ne_zero (left_ne_zero_of_mul hpos.ne'), by
      rwa [AddSubgroup.card_top, ← sq] at hle⟩
  by_contra hne
  obtain ⟨x, hx, hxfix⟩ := exists_fixed_mod hA hG hT hne
  let T' := (AddSubgroup.zmultiples (x : A ⧸ T)).comap (QuotientAddGroup.mk' T)
  have hTT' : T ≤ T' := QuotientAddGroup.le_comap_mk' T _
  have hgen (a : A) (ha : a ∈ T') : ∃ k : ℕ, (a : A ⧸ T) = k • (x : A ⧸ T) :=
    (mem_multiples_iff_mem_zmultiples.2 ha).imp fun _ => Eq.symm
  have htriv (γ : Γ) (a : A) (ha : a ∈ T') : γ • a - a ∈ T := by
    obtain ⟨k, hk⟩ := hgen a ha
    have hk : a - k • x ∈ T := QuotientAddGroup.eq_iff_sub_mem.1 hk
    convert add_mem (sub_mem (hT γ _ hk) hk) (nsmul_mem (hxfix γ) k) using 1
    rw [smul_sub, smul_sub, smul_comm γ k]
    abel
  have hindex : T.relIndex T' = n := by
    conv_lhs => arg 1; rw [← QuotientAddGroup.ker_mk' T]
    rw [AddSubgroup.relIndex_ker,
      AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective T),
      Nat.card_zmultiples, hx]
  have hcard {B : Type} [AddCommGroup B] {H K : AddSubgroup B} (hHK : H ≤ K) :
      Nat.card K = Nat.card H * H.relIndex K := by
    simpa using (AddSubgroup.relIndex_mul_relIndex ⊥ H K bot_le hHK).symm
  obtain ⟨hpos', hle'⟩ := I.relIndex_mul_relIndex_mem h hΓ hζ hfix hT hx
    (show x ∈ T' from AddSubgroup.mem_zmultiples _) hgen htriv
  refine (Fact.out : n.Prime).ne_one (hindex.symm.trans (AddSubgroup.relIndex_eq_one.2
    (hmax ⟨fun γ a ha => by simpa using add_mem (hTT' (htriv γ a ha)) ha, ?_⟩ hTT')))
  rw [hcard hTT', hindex, mul_pow,
    hcard (show I.valuedIn T ≤ I.valuedIn T' from fun u hu σ => hTT' (hu σ)),
    ← AddSubgroup.relIndex_mul_index (show I.valuedIn (I.perp T') ≤ I.valuedIn (I.perp T) from
      fun u hu σ a ha => hu σ a (hTT' ha)), mul_comm _ (AddSubgroup.index _), mul_mul_mul_comm]
  exact ⟨Nat.mul_pos hpos hpos', Nat.mul_le_mul hle hle'⟩

end Isotropic
end MainClauses.AnabelianReciprocity.PadicSection.Index.Devissage

import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Clifford

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Module Density.Clifford

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] {σ : Representation k G V}
  {N : Subgroup G} {g : G} {c : k} {A B : End k V}

structure IsTwisted (σ : Representation k G V) (N : Subgroup G) (g : G) (c : k) (A : End k V) : Prop where
  commute : ∀ γ ∈ N, ∀ v, A (σ γ v) = σ γ (A v)
  twist : ∀ v, A (σ g v) = c • σ g (A v)

theorem IsTwisted.conj [hN : N.Normal] (hA : IsTwisted σ N g c A) (central : ∀ x, x⁻¹ * g * x * g⁻¹ ∈ N) (x : G) :
    IsTwisted σ N g c (σ.linHom σ x A) where
  commute γ hγ v := by simpa using congrArg (σ x) (hA.commute _ (hN.conj_mem' γ hγ x) (σ x⁻¹ v))
  twist v := by
    have := hA.commute _ (central x) (σ g (σ x⁻¹ v))
    rw [hA.twist] at this
    simpa using congrArg (σ x) this

variable [FiniteDimensional k V]

theorem IsTwisted.injective (hA : IsTwisted σ N g c A) (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g))
    (ne : A ≠ 0) : Function.Injective A := by
  refine LinearMap.ker_eq_bot.1 ((h _ (sup_le (fun γ hγ v hv => ?_)
    (Subgroup.zpowers_le.2 fun v hv => ?_))).resolve_right (mt LinearMap.ker_eq_top.1 ne))
  · simp [hA.commute γ hγ, LinearMap.mem_ker.1 hv]
  · simp [hA.twist, LinearMap.mem_ker.1 hv]

variable [IsAlgClosed k] [Nontrivial V]

theorem IsTwisted.exists_eq_smul (hA : IsTwisted σ N g c A) (hB : IsTwisted σ N g c B)
    (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g)) (ne : A ≠ 0) : ∃ a : k, B = a • A := by
  let e := LinearEquiv.ofInjectiveEndo A (hA.injective h ne)
  obtain ⟨a, ha⟩ := End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ B)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have eq : B v = a • A v := (e.symm_apply_eq.1 hv.apply_eq_smul).trans (A.map_smul a v)
  have : IsTwisted σ N g c (B - a • A) := ⟨fun γ hγ v => by simp [hA.commute γ hγ, hB.commute γ hγ],
    fun v => by simp [hA.twist, hB.twist, smul_sub, smul_comm a c]⟩
  exact ⟨a, by_contra fun n => hv.2 (this.injective h (sub_ne_zero.2 n) (by simp [eq]))⟩

theorem IsTwisted.eq_one [N.Normal] (hA : IsTwisted σ N g c A) (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g))
    (derived : IsIrreducibleOn σ (commutator G)) (central : ∀ x, x⁻¹ * g * x * g⁻¹ ∈ N) (ne : A ≠ 0) : c = 1 := by
  choose a ha using fun x => hA.exists_eq_smul (hA.conj central x) h ne
  let χ : G →* k := ⟨⟨a, smul_left_injective k ne (by simp only [← ha, map_one, one_smul, End.one_apply])⟩,
    fun x y => smul_left_injective k ne <| show a (x * y) • A = (a x * a y) • A by
      rw [← ha, map_mul, End.mul_apply, ha, map_smul, ha, smul_smul, mul_comm]⟩
  obtain ⟨b, hb⟩ := derived.exists_eq_smul (T := A) fun γ hγ v => by
    have one : a γ = 1 := congrArg Units.val (Abelianization.commutator_subset_ker χ.toHomUnits hγ)
    simpa [one] using (LinearMap.congr_fun (ha γ) (σ γ v)).symm
  refine smul_left_injective k ne (LinearMap.ext fun v => ?_)
  simpa [hb] using (hA.twist (σ g⁻¹ v)).symm

variable [CharZero k]

theorem isIrreducibleOn_of_central [hN : N.Normal] (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g))
    (derived : IsIrreducibleOn σ (commutator G)) (central : ∀ x, x⁻¹ * g * x * g⁻¹ ∈ N) {m : ℕ} (hm : m ≠ 0)
    (hgm : g ^ m ∈ N) : IsIrreducibleOn σ N := by
  let C := (Subalgebra.centralizer k (σ '' N)).toSubmodule
  have mem (A : End k V) : A ∈ C ↔ ∀ γ ∈ N, σ γ * A = A * σ γ := by
    simp [C, Subalgebra.mem_centralizer_iff]
  have stable : ∀ A ∈ C, σ.linHom σ g⁻¹ A ∈ C := fun A hA => (mem _).2 fun γ hγ => by
    ext v
    simpa using congrArg (σ g⁻¹) (LinearMap.congr_fun ((mem A).1 hA _ (hN.conj_mem γ hγ g)) (σ g v))
  let θ : End k C := (σ.linHom σ g⁻¹).restrict stable
  have apply (A : C) (v : V) : A.1 (σ g v) = σ g ((θ A).1 v) := by simp [θ]
  have order : θ ^ m = 1 := by
    refine LinearMap.ext fun A => Subtype.ext ?_
    rw [End.pow_restrict]
    change (σ.linHom σ g⁻¹ ^ m) A.1 = A.1
    rw [← map_pow, inv_pow]
    have := (mem A).1 A.2 _ (inv_mem hgm)
    generalize g ^ m = γ at this
    ext v
    simpa using LinearMap.congr_fun this (σ γ v)
  have one : θ = 1 := eq_one_of_pow_eq_one hm order fun c A hA =>
    IsTwisted.eq_one (A := A.1) ⟨fun γ hγ v => (LinearMap.congr_fun ((mem A).1 A.2 γ hγ) v).symm,
      fun v => by rw [apply, hA.apply_eq_smul]; simp⟩ h derived central (by simpa using hA.2)
  intro U hU
  obtain ⟨M, hM, hUM⟩ := h.exists_isCompl Subgroup.le_normalizer_of_normal hU
  obtain ⟨T, left, right, range⟩ : ∃ T : End k V, (∀ v ∈ U, T v = v) ∧ (∀ v ∈ M, T v = 0) ∧ ∀ v, T v ∈ U :=
    ⟨U.projection M hUM, fun v hv => by simpa using hv, fun v hv => by simpa using hv, by simp⟩
  have hT : T ∈ C := (mem T).2 fun γ hγ =>
    LinearMap.ext_on_codisjoint hUM.codisjoint (fun v hv => by simp [left v hv, left _ (hU hγ v hv)])
      fun v hv => by simp [right v hv, right _ (hM hγ v hv)]
  refine h U (sup_le hU (Subgroup.zpowers_le.2 fun v hv => ?_))
  have : T (σ g v) = σ g v := by simpa [one, left v hv] using apply ⟨T, hT⟩ v
  exact this ▸ range _

theorem isIrreducibleOn_of_commutator {p : ℕ} [hp : Fact p.Prime] (derived : IsIrreducibleOn σ (commutator G))
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] (hH : ∀ x, ∃ n : ℕ, x ^ p ^ n ∈ H) : IsIrreducibleOn σ H := by
  induction hi : H.index using Nat.strong_induction_on generalizing H with | _ i ih
  obtain rfl | ne := eq_or_ne H ⊤
  · exact fun U hU => derived U (le_top.trans hU)
  have := QuotientGroup.nontrivial_iff.2 ne
  have group : IsPGroup p (G ⧸ H) := QuotientGroup.forall_mk.2 fun x =>
    (hH x).imp fun n => (QuotientGroup.eq_one_iff (x ^ p ^ n)).2
  obtain ⟨z, hz, z1⟩ := SetLike.exists_of_lt group.bot_lt_center
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have normal : (Subgroup.zpowers (g : G ⧸ H)).Normal := ⟨fun a ha x => by
    rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 hz ha) x, mul_inv_cancel_right]⟩
  have : (H ⊔ Subgroup.zpowers g).Normal := by
    rw [← QuotientGroup.comap_map_mk', MonoidHom.map_zpowers]
    exact normal.comap _
  have : (H ⊔ Subgroup.zpowers g).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  obtain ⟨n, hn⟩ := hH g
  refine isIrreducibleOn_of_central (g := g)
    (ih _ (hi ▸ Subgroup.index_strictAnti ?_) _ (fun x => (hH x).imp fun _ => Subgroup.mem_sup_left) rfl) derived
    (fun x => (QuotientGroup.eq_one_iff _).1 ?_) (pow_ne_zero n hp.out.ne_zero) hn
  · simp [Subgroup.mem_center_iff.1 hz (x : G ⧸ H)⁻¹]
  · simpa using z1

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes

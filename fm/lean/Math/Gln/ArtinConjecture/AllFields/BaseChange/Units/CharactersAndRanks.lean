import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes.ExtendLocalCharacters
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.BaseChange₃.UnitsAndCharacters
open ArtinSoluble Function Module

class PP (p : outParam ℕ) (N : ℕ) : Prop where
  prime : p.Prime
  out : ∃ n, N = p ^ n

variable {p : ℕ} [hp : Fact p.Prime]
instance : PP p p := ⟨hp.out, 1, (pow_one p).symm⟩
instance (n : ℕ) : PP p (p ^ n) := ⟨hp.out, n, rfl⟩

section
variable (N : ℕ) [hN : PP p N]
include hN in
theorem PP.neZero : NeZero N := by obtain ⟨n, rfl⟩ := hN.out; infer_instance
theorem PP.tors : IsTorsionKilledByPow p (ZMod N) := by obtain ⟨n, rfl⟩ := hN.out; exact .zmod n
scoped instance isFiniteZpModule_zmod {p : ℕ} (N : ℕ) [hN : PP p N] : IsFiniteZpModule p (Multiplicative (ZMod N)) :=
  have : Fact p.Prime := ⟨hN.prime⟩
  have := PP.neZero N
  .of_isPGroup fun g => (PP.tors N).imp fun _ h => h g.toAdd
theorem exists_ringHom_padicInt_zmod : ∃ r : ℤ_[p] →+* ZMod N, (∀ x, r x = 0 ↔ (N : ℤ_[p]) ∣ x) ∧ ∀ x y, pmul x y = r x * y := by
  obtain ⟨n, rfl⟩ := hN.out
  exact ⟨_, fun x => by rw [Nat.cast_pow]; exact Aux.toZModPow_eq_zero, pmul_zmod⟩
def rd : ℤ_[p] →+* ZMod N := (exists_ringHom_padicInt_zmod N).choose
variable {N}
theorem rd_eq_zero_iff_dvd {x : ℤ_[p]} : rd N x = 0 ↔ (N : ℤ_[p]) ∣ x := (exists_ringHom_padicInt_zmod N).choose_spec.1 x
theorem pmul_eq_rd_mul (x : ℤ_[p]) (y : ZMod N) : pmul x y = rd N x * y := (exists_ringHom_padicInt_zmod N).choose_spec.2 x y
theorem ringHom_apply_eq_rd (f : ℤ_[p] →+* ZMod N) (x : ℤ_[p]) : f x = rd N x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (rd N x)
  obtain ⟨y, hy⟩ := (rd_eq_zero_iff_dvd (N := N) (x := x - (k : ℤ_[p]))).1 (by simp [hk])
  simpa [sub_eq_zero, hk] using congrArg f hy
theorem map_padicReduction {M : ℕ} [PP p M] (f : ZMod M →+* ZMod N) (x : ℤ_[p]) : f (rd M x) = rd N x := ringHom_apply_eq_rd (f.comp (rd M)) x
end

theorem p_mul_eq_zero {n : ℕ} (f : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n)) (y : ZMod (p ^ (n + 1))) : p * y = 0 ↔ f y = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, pow_succ',
    Nat.mul_dvd_mul_iff_left hp.out.pos]

def Ch (G A : Type) [Group G] [CommRing A] : Submodule A (G → A) where
  carrier := {χ | ∀ x y, χ (x * y) = χ x + χ y}
  zero_mem' := by simp
  add_mem' a b x y := by simp only [Pi.add_apply, a x y, b x y]; ring
  smul_mem' c _ a x y := by simp [a x y, mul_add]

section
variable {G G' A : Type} [Group G] [Group G'] [CommRing A] {χ : G → A} (h : χ ∈ Ch G A)
def additiveCharacterHom : G →* Multiplicative A := .mk' (fun x => .ofAdd (χ x)) h
theorem toAdd_hom_mem_Ch (f : G →* Multiplicative A) : (fun x => (f x).toAdd) ∈ Ch G A := map_mul f
include h
theorem additiveCharacter_mul (x y : G) : χ (x * y) = χ x + χ y := h x y
theorem additiveCharacter_one : χ 1 = 0 := map_one (additiveCharacterHom h)
theorem additiveCharacter_inv (x : G) : χ x⁻¹ = -χ x := map_inv (additiveCharacterHom h) x
theorem additiveCharacter_div (x y : G) : χ (x / y) = χ x - χ y := map_div (additiveCharacterHom h) x y
theorem additiveCharacter_pow (x : G) (n : ℕ) : χ (x ^ n) = n * χ x := (map_pow (additiveCharacterHom h) x n).trans (nsmul_eq_mul n (χ x))
theorem additiveCharacter_zpow (x : G) (n : ℤ) : χ (x ^ n) = n * χ x := (map_zpow (additiveCharacterHom h) x n).trans (zsmul_eq_mul (χ x) n)
theorem additiveCharacter_conj (g x : G) : χ (g⁻¹ * x * g) = χ x := by simp [additiveCharacter_mul h, additiveCharacter_inv h]
theorem comp_mem_additiveCharacters {Φ : Type} [FunLike Φ G' G] [MonoidHomClass Φ G' G] (f : Φ) : (fun x => χ (f x)) ∈ Ch G' A :=
  fun x y => by simp only [map_mul, additiveCharacter_mul h]
omit h
variable (A) in
def chMap (f : G' →* G) : Ch G A →ₗ[A] Ch G' A := ⟨⟨fun χ => ⟨_, comp_mem_additiveCharacters χ.2 f⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
end

theorem exists_of_ker {N : ℕ} [NeZero N] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] (b : Y → X → ZMod N)
    (b1 : ∀ y y' x, b (y + y') x = b y x + b y' x) (b2 : ∀ y x x', b y (x + x') = b y x + b y x') (ψ : X → ZMod N)
    (hψ : ∀ x x', ψ (x + x') = ψ x + ψ x') (h : ∀ x, (∀ y, b y x = 0) → ψ x = 0) : ∃ y, ∀ x, b y x = ψ x := by
  obtain ⟨y, e⟩ := Aux.AuxiliaryPrimeExistence₃.mem_of_ker_le (AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (b y) (b2 y))
    fun y y' => AddMonoidHom.ext (b1 y y')).range (.mk' ψ hψ) fun x a => h x fun y => a _ ⟨y, rfl⟩
  exact ⟨y, fun x => congr($e x)⟩

variable {G H A : Type} [CommGroup G] [CommGroup H] [CommRing A]

theorem additiveCharacter_prod {χ : G → A} (h : χ ∈ Ch G A) {ι : Type} (s : Finset ι) (x : ι → G) : χ (∏ i ∈ s, x i) = ∑ i ∈ s, χ (x i) :=
  map_prod (additiveCharacterHom h) x s

variable (G A) in
abbrev rk : ℕ := finrank A (Ch G A)

theorem rk_congr (e : G ≃* H) : rk G A = rk H A :=
  (LinearEquiv.ofLinear (chMap A e.symm.toMonoidHom) (chMap A e.toMonoidHom) (by ext; simp [chMap]) (by ext; simp [chMap])).finrank_eq

theorem rk_zero [Nontrivial A] (h : ∀ χ ∈ Ch G A, ∀ x, χ x = 0) : rk G A = 0 :=
  have : Subsingleton (Ch G A) := ⟨fun a b => Subtype.ext (funext fun x => (h _ a.2 x).trans (h _ b.2 x).symm)⟩
  finrank_zero_of_subsingleton

variable [TopologicalSpace G] [TopologicalSpace H] [IsFiniteZpModule p G] [IsFiniteZpModule p H]
include hp

section
variable [TopologicalSpace A] [hA : IsFiniteZpModule p (Multiplicative A)]
theorem continuous_of_mem_Ch {χ : G → A} (h : χ ∈ Ch G A) : Continuous χ := IsFiniteZpModule.continuous (additiveCharacterHom h)

instance [IsNoetherianRing A] : Module.Finite A (Ch G A) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := G)
  refine .of_injective (LinearMap.funLeft A A (Subtype.val : s → G) ∘ₗ Submodule.subtype _) fun a b e => Subtype.ext ?_
  exact Continuous.ext_on (f := additiveCharacterHom a.2) (g := additiveCharacterHom b.2) (X := Multiplicative A) hs (IsFiniteZpModule.continuous (additiveCharacterHom a.2)) (IsFiniteZpModule.continuous (additiveCharacterHom b.2))
    (MonoidHom.eqOn_closure fun x hx => congrFun e ⟨x, hx⟩)

variable [IsDomain A] [IsPrincipalIdealRing A]

theorem rk_prod : rk (G × H) A = rk G A + rk H A := by
  rw [← finrank_prod]
  refine (LinearEquiv.ofBijective ((chMap A (.inl G H)).prod (chMap A (.inr G H))) ⟨fun a b e => ?_, fun c => ?_⟩).finrank_eq
  · ext x
    rw [← Prod.fst_mul_snd x, a.2, b.2]
    exact congr(($e).1.1 x.1 + ($e).2.1 x.2)
  · refine ⟨⟨_, add_mem (comp_mem_additiveCharacters c.1.2 (MonoidHom.fst G H)) (comp_mem_additiveCharacters c.2.2 (MonoidHom.snd G H))⟩, ?_⟩
    ext <;> simp [chMap, additiveCharacter_one c.1.2, additiveCharacter_one c.2.2]

theorem rk_pi {ι : Type} [Fintype ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsFiniteZpModule p (G i)] :
    rk (∀ i, G i) A = ∑ i, rk (G i) A := by
  classical
  rw [← finrank_pi_fintype]
  refine (LinearEquiv.ofBijective (LinearMap.pi fun i => chMap A (.mulSingle G i)) ⟨fun a b e => ?_, fun c => ?_⟩).finrank_eq
  · ext x
    rw [← Finset.univ_prod_mulSingle x, additiveCharacter_prod a.2, additiveCharacter_prod b.2]
    exact Finset.sum_congr rfl fun i _ => congr(($e i).1 (x i))
  · refine ⟨⟨fun x => ∑ i, (c i).1 (x i), fun x y => by simp [additiveCharacter_mul (c _).2, Finset.sum_add_distrib]⟩, ?_⟩
    ext i x
    exact (Fintype.sum_eq_single i fun j hj => by simp [Pi.mulSingle_eq_of_ne hj, additiveCharacter_one (c j).2]).trans (by simp)

theorem rk_free (r : ℤ_[p] →+* A) (n : ℕ) : rk (Multiplicative (Fin n → ℤ_[p])) A = n := by
  refine (LinearEquiv.ofBijective (LinearMap.funLeft A A (fun i : Fin n => Multiplicative.ofAdd (Pi.single i 1 : Fin n → ℤ_[p])) ∘ₗ
    Submodule.subtype _) ⟨fun a b e => ?_, fun c => ?_⟩).finrank_eq.trans (finrank_fin_fun A)
  · ext x
    exact DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨additiveCharacterHom a.2, IsFiniteZpModule.continuous _⟩) (f' := ⟨additiveCharacterHom b.2, IsFiniteZpModule.continuous _⟩)
      fun i => congrFun e i) x
  · refine ⟨⟨fun x => ∑ i, r (x.toAdd i) * c i, fun x y => by simp [add_mul, Finset.sum_add_distrib]⟩, ?_⟩
    ext i; simp [LinearMap.funLeft, Pi.single_apply]
end

theorem rk_zmod : rk G (ZMod p) = rk G ℤ_[p] + rk (CommGroup.torsion G) (ZMod p) := by
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  rw [rk_congr e.toMulEquiv, rk_congr e.toMulEquiv, rk_prod, rk_prod, rk_free (RingHom.id _), rk_free (PadicInt.toZMod (p := p)),
    rk_zero (A := ℤ_[p]) fun χ h x => ?_, zero_add, add_comm]
  have := additiveCharacter_pow h x (Nat.card (CommGroup.torsion G))
  rw [pow_card_eq_one', additiveCharacter_one h, zero_eq_mul] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')

variable {N : ℕ} [hN : PP p N] {x : G}

instance : Finite (Ch G (ZMod N)) :=
  have : Fact p.Prime := ⟨hN.prime⟩
  have := PP.neZero N
  Module.finite_of_finite (ZMod N)

theorem mem_open_of_chars (U : Subgroup G) (o : IsOpen (U : Set G)) {n : ℕ} (hn : ∀ y, y ^ p ^ n ∈ U)
    (h : ∀ χ ∈ Ch G (ZMod (p ^ n)), (∀ y ∈ U, χ y = 0) → χ x = 0) : x ∈ U := by
  have := U.quotient_finite_of_isOpen o
  have t : ∀ m : Additive (G ⧸ U), p ^ n • m = 0 := fun m =>
    QuotientGroup.induction_on (C := fun m : G ⧸ U => m ^ p ^ n = 1) m.toMul fun y => (QuotientGroup.eq_one_iff _).2 (hn y)
  exact (QuotientGroup.eq_one_iff x).1 <| PoitouTate₃.eq_zero_of_hom t (.ofMul (x : G ⧸ U)) fun f =>
    h (fun y => f (.ofMul (y : G ⧸ U))) (fun a b => by simp) fun y hy => by simp [(QuotientGroup.eq_one_iff y).2 hy]

theorem exists_pow_iff : (∃ y, y ^ N = x) ↔ ∀ χ ∈ Ch G (ZMod N), χ x = 0 := by
  refine ⟨by rintro ⟨y, rfl⟩ χ h; simp [additiveCharacter_pow h], fun h => ?_⟩
  obtain ⟨n, rfl⟩ := hN.out
  exact mem_open_of_chars _ (IsFiniteZpModule.isOpen_range_pow G n) (fun y => ⟨y, rfl⟩) fun χ a _ => h χ a

theorem mem_of_chars (U : Subgroup G) (c : IsClosed (U : Set G))
    (h : ∀ n : ℕ, ∀ χ ∈ Ch G (ZMod (p ^ n)), (∀ y ∈ U, χ y = 0) → χ x = 0) : x ∈ U := by
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨U, c⟩).ge (Subgroup.mem_sInf.2 fun V hV => ?_)
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem ⟨V, hV.1⟩
  exact mem_open_of_chars V hV.1 hn fun χ a b => h n χ a fun y hy => b y (hV.2 hy)

theorem mem_zpowers_of_chars {s : G} (hs : IsOfFinOrder s) (h : ∀ n : ℕ, ∀ χ ∈ Ch G (ZMod (p ^ n)), χ s = 0 → χ x = 0) :
    x ∈ Subgroup.zpowers s :=
  mem_of_chars _ (Set.finite_coe_iff.1 hs.finite_zpowers).isClosed fun n χ a b => h n χ a (b _ (Subgroup.mem_zpowers s))

theorem eq_one_of_chars (h : ∀ n : ℕ, ∀ χ ∈ Ch G (ZMod (p ^ n)), χ x = 0) : x = 1 :=
  mem_of_chars ⊥ isClosed_singleton fun n χ a _ => h n χ a

theorem surjective_of_chars (f : H →* G) (h : ∀ χ ∈ Ch G (ZMod p), (∀ y, χ (f y) = 0) → ∀ x, χ x = 0) : Surjective f := fun x =>
  (isCompact_range (IsFiniteZpModule.continuous f)).isClosed.closure_subset <|
    LocalFinite.dense_of_chars (p := p) IsFiniteZpModule.pow_mem f.range (fun χ a => h _ (toAdd_hom_mem_Ch χ.toMonoidHom) fun y => a _ ⟨y, rfl⟩) x

theorem rk_of_free (h : ∀ x : G, IsOfFinOrder x → x = 1) : rk G (ZMod p) = rk G ℤ_[p] := by
  rw [rk_zmod, rk_zero (G := CommGroup.torsion G) fun χ a x => by rw [show x = 1 from Subtype.ext (h _ x.2), additiveCharacter_one a], add_zero]

theorem rk_of_cyclic (h : IsCyclic (CommGroup.torsion G)) (hx : IsOfFinOrder x) (ne : x ≠ 1) : rk G (ZMod p) = rk G ℤ_[p] + 1 := by
  rw [rk_zmod, add_right_inj]
  obtain ⟨s, hs⟩ := h
  refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective (f := LinearMap.proj s ∘ₗ Submodule.subtype _)
    fun a b e => ?_).trans (finrank_self (ZMod p)).le) (Nat.pos_of_ne_zero fun z => ?_)
  · ext y
    obtain ⟨k, rfl⟩ := hs y
    rw [additiveCharacter_zpow a.2, additiveCharacter_zpow b.2]; exact congrArg _ e
  · obtain ⟨_, e⟩ := surjective_of_chars (1 : G →* CommGroup.torsion G)
      (fun χ a _ y => congr($(finrank_zero_iff_forall_zero.1 z ⟨χ, a⟩).1 y)) ⟨x, hx⟩
    exact ne (congrArg Subtype.val e.symm)

omit [TopologicalSpace G] [IsFiniteZpModule p G] in
theorem mem_zpowers_of_socle {s : G} (h : ∀ x : G, x ^ p = 1 → x ∈ Subgroup.zpowers s) (hs : ∀ y, y ^ p = s → s = 1) (n : ℕ)
    (hx : x ^ p ^ n = 1) : x ∈ Subgroup.zpowers s := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨k, hk : s ^ k = _⟩ := ih (x := x ^ p) (by rwa [← pow_mul, ← pow_succ'])
    by_cases d : (p : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := d
      simpa using mul_mem (h (x / s ^ j) (by rw [div_pow, ← hk, zpow_mul', zpow_natCast, div_self'])) (Subgroup.zpow_mem_zpowers s j)
    · obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 d
      have := hs (s ^ a * x ^ b) (by
        rw [← zpow_natCast, mul_zpow, zpow_comm x, zpow_natCast x, ← hk, ← zpow_mul, ← zpow_mul', ← zpow_add, e, zpow_one])
      exact h x (by simp [← hk, this])

theorem isCyclic_of_socle {s : G} (hs : IsOfFinOrder s) (h : ∀ x : G, x ^ p = 1 → x ∈ Subgroup.zpowers s) :
    IsCyclic (CommGroup.torsion G) := by
  obtain ⟨t, ht, m⟩ := (Set.toFinite {t : CommGroup.torsion G | ⟨s, hs⟩ ∈ Subgroup.zpowers t}).exists_maximalFor
    Subgroup.zpowers _ ⟨_, Subgroup.mem_zpowers _⟩
  have o (x : CommGroup.torsion G) := IsFiniteZpModule.exists_pow_eq_one (isOfFinOrder_of_finite x)
  refine ⟨t, fun x => (o x).elim (mem_zpowers_of_socle (s := t) (fun x e => Subgroup.zpowers_le.2 ht
    (let ⟨k, hk⟩ := h x (congrArg Subtype.val e); ⟨k, Subtype.ext hk⟩)) ?_)⟩
  rintro y rfl
  have le := Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers y p)
  obtain ⟨k, hk : (y ^ p) ^ k = y⟩ := m (j := y) (le ht) le (Subgroup.mem_zpowers y)
  obtain ⟨n, hn⟩ := o y
  induction n with
  | zero => rw [pow_zero, pow_one] at hn; rw [hn, one_pow]
  | succ n ih => exact ih (by rw [← hk, ← zpow_natCast, zpow_comm, zpow_natCast, ← pow_mul, ← pow_succ', hn, one_zpow])

theorem exists_section (π : H →ₜ* G) (hπ : Surjective π) (pure : ∀ (n : ℕ) x, π (x ^ p ^ n) = 1 → ∃ b, π b = 1 ∧ b ^ p ^ n = x ^ p ^ n) :
    ∃ s : G →ₜ* H, ∀ c, π (s c) = c := by
  classical
  have cyc (m : ℕ) [NeZero m] (f : Multiplicative (ZMod m) →* G) : ∃ g : Multiplicative (ZMod m) →* H, ∀ x, π (g x) = f x := by
    obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod m))
    obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_eq_one (f.isOfFinOrder (isOfFinOrder_of_finite t))
    obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hk)
    obtain ⟨x, hx⟩ := hπ (f t)
    obtain ⟨b, b1, b2⟩ := pure n x (by rw [map_pow, hx, ← hn, pow_orderOf_eq_one])
    refine ⟨monoidHomOfForallMemZpowers ht (g' := x / b)
      (.trans (orderOf_dvd_of_pow_eq_one (by rw [hn, div_pow, b2, div_self'])) (orderOf_map_dvd f t)), fun y => ?_⟩
    obtain ⟨j, rfl⟩ := ht y
    simp only [map_zpow, monoidHomOfForallMemZpowers_apply_gen, map_div, b1, hx, div_one]
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  obtain ⟨g, hg⟩ : ∃ g : CommGroup.torsion G →* H, ∀ x, π (g x) = x := by
    obtain ⟨ι, _, m, hm, ⟨d⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (CommGroup.torsion G)
    have : ∀ i, NeZero (m i) := fun i => .of_gt (hm i)
    choose g hg using fun i => cyc (m i) (((CommGroup.torsion G).subtype.comp d.symm.toMonoidHom).comp (.mulSingle (fun i => Multiplicative (ZMod (m i))) i))
    refine ⟨.mk' (fun x => ∏ i, g i (d x i)) (by simp [Finset.prod_mul_distrib]), fun x => ?_⟩
    simp only [MonoidHom.mk'_apply, map_prod, hg, MonoidHom.comp_apply]
    simp only [← map_prod]
    simp [Finset.univ_prod_mulSingle]
  choose l hl using hπ
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) fun i : Fin n => l (e.symm (1, .ofAdd (Pi.single i 1)))
  have k (x) : π (f x) = e.symm (1, x) := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := π.comp f)
    (f' := ⟨e.symm.toMonoidHom.comp (.inr _ _), IsFiniteZpModule.continuous _⟩) fun i => (congrArg π (hf i)).trans (hl _)) x
  refine ⟨⟨(g.coprod f.toMonoidHom).comp e.toMonoidHom, IsFiniteZpModule.continuous _⟩, fun c => ?_⟩
  change π (g (e c).1 * f (e c).2) = c
  rw [map_mul, hg, k, ← he, ← map_mul]; simp

end ArtinAllFields.BaseChange₃.UnitsAndCharacters

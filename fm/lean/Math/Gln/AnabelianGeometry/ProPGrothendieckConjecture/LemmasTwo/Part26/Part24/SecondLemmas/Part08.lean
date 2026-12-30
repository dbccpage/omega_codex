import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module
def integerPowersHom {G : Type} [Group G] (x : G) : Multiplicative ℤ →* G := MonoidHom.mk' (fun n => x ^ n.toAdd) fun _ _ => zpow_add x _ _
section
variable {P A : Type} [Group P] [CommGroup A] (H : Subgroup P) (s : P)
theorem prime_dvd_of_zpow_mem {l : ℕ} (hl : l.Prime) (sl : s ^ l ∈ H) (ns : s ∉ H) (i : ℤ) (h : s ^ i ∈ H) : (l : ℤ) ∣ i := by
  by_contra q
  obtain ⟨a, b, e⟩ : IsCoprime (l : ℤ) i := (Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd.2 q
  refine ns ?_
  rw [← zpow_one s, ← e, zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast]
  exact H.mul_mem (H.zpow_mem sl a) (H.zpow_mem h b)
variable (κ : MulAut H) (hκ : ∀ d : H, (κ d : P) = s * d * s⁻¹)
include hκ in
theorem conj_zpow_apply_coe (n : ℤ) (d : H) : ((κ ^ n) d : P) = s ^ n * d * (s ^ n)⁻¹ := by
  have hi : ∀ d : H, (κ⁻¹ d : P) = s⁻¹ * d * s := fun d => by
    have := hκ (κ⁻¹ d)
    rw [MulAut.apply_inv_self] at this
    rw [this]; group
  induction n using Int.induction_on generalizing d with
  | zero => simp
  | succ n ih => rw [zpow_add_one, MulAut.mul_apply, ih, hκ, zpow_add_one]; group
  | pred n ih => rw [zpow_sub_one, MulAut.mul_apply, ih, hi, zpow_sub_one]; group
def semidirectPowersHom : H ⋊[integerPowersHom κ] Multiplicative ℤ →* P := SemidirectProduct.lift H.subtype (integerPowersHom s) fun n => MonoidHom.ext fun d => conj_zpow_apply_coe H s κ hκ n.toAdd d
theorem mem_range_semidirectPowersHom_iff {x : P} : x ∈ (semidirectPowersHom H s κ hκ).range ↔ ∃ (d : H) (n : ℤ), x = d * s ^ n :=
  ⟨fun ⟨a, e⟩ => ⟨a.1, a.2.toAdd, e.symm⟩, fun ⟨d, n, e⟩ => ⟨⟨d, Multiplicative.ofAdd n⟩, e.symm⟩⟩
theorem o3_ext (l : ℕ) (sl : s ^ l ∈ H) (hl : ∀ i : ℤ, s ^ i ∈ H → (l : ℤ) ∣ i) (E : H →* A) (inv : ∀ d, E (κ d) = E d) (c : A) (hc : c ^ l = E ⟨s ^ l, sl⟩) :
    ∃ E' : (semidirectPowersHom H s κ hκ).range →* A, ∀ (d : H) (m : (d : P) ∈ (semidirectPowersHom H s κ hκ).range), E' ⟨d, m⟩ = E d := by
  let S : Subgroup (MulAut H) :=
    { carrier := {f | ∀ d, E (f d) = E d}
      mul_mem' := fun {f g} a b d => (a (g d)).trans (b d)
      one_mem' := fun _ => rfl
      inv_mem' := fun {f} a d => by rw [← a (f⁻¹ d), MulAut.apply_inv_self] }
  have iv : ∀ (n : ℤ) d, E ((κ ^ n) d) = E d := fun n => S.zpow_mem (show κ ∈ S from inv) n
  let Ψ : H ⋊[integerPowersHom κ] Multiplicative ℤ →* A := SemidirectProduct.lift E (integerPowersHom c) fun n => MonoidHom.ext fun d => by
    show E ((κ ^ n.toAdd) d) = c ^ n.toAdd * E d * (c ^ n.toAdd)⁻¹
    rw [iv, mul_right_comm, mul_inv_cancel, one_mul]
  have ker : (semidirectPowersHom H s κ hκ).rangeRestrict.ker ≤ Ψ.ker := fun a ha => by
    have h1 : (a.1 : P) * s ^ a.2.toAdd = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 ha)
    have h2 : s ^ a.2.toAdd = (a.1 : P)⁻¹ := eq_inv_of_mul_eq_one_right h1
    obtain ⟨m, hm⟩ := hl _ (h2 ▸ H.inv_mem a.1.2)
    have h3 : a.1 = (⟨s ^ l, sl⟩ : H) ^ (-m) := Subtype.ext (by
      rw [Subgroup.coe_zpow, zpow_neg]
      show (a.1 : P) = ((s ^ l) ^ m)⁻¹
      rw [← zpow_natCast, ← zpow_mul, ← hm, h2, inv_inv])
    show E a.1 * c ^ a.2.toAdd = 1
    rw [h3, map_zpow, ← hc, hm, zpow_mul, zpow_natCast, zpow_neg, inv_mul_cancel]
  refine ⟨(semidirectPowersHom H s κ hκ).rangeRestrict.liftOfSurjective (MonoidHom.rangeRestrict_surjective _) ⟨Ψ, ker⟩, fun d m => ?_⟩
  have := (semidirectPowersHom H s κ hκ).rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (MonoidHom.rangeRestrict_surjective _)) ⟨Ψ, ker⟩ (SemidirectProduct.inl d)
  rw [show (semidirectPowersHom H s κ hκ).rangeRestrict (SemidirectProduct.inl d) = ⟨d, m⟩ from Subtype.ext (SemidirectProduct.lift_inl _ _ _ d)] at this
  exact this.trans (show E d * c ^ (0 : ℤ) = E d by rw [zpow_zero, mul_one])
end
theorem index_eq_prime_of_pow_mem_of_generates {G : Type} [Group G] (K : Subgroup G) [K.Normal] (s : G) {l : ℕ} (hl : l.Prime) (sl : s ^ l ∈ K) (ns : s ∉ K) (gen : ∀ x, ∃ n : ℤ, x * s ^ n ∈ K) : K.index = l := by
  have := Fact.mk hl
  have o : orderOf (s : G ⧸ K) = l := orderOf_eq_prime ((QuotientGroup.eq_one_iff _).2 sl) fun e => ns ((QuotientGroup.eq_one_iff s).1 e)
  have t : Subgroup.zpowers (s : G ⧸ K) = ⊤ := eq_top_iff.2 fun y _ => y.inductionOn fun x => by
    obtain ⟨n, h⟩ := gen x
    exact Subgroup.mem_zpowers_iff.2 ⟨-n, (zpow_neg _ _).trans (eq_inv_of_mul_eq_one_left (by
      rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul]; exact (QuotientGroup.eq_one_iff _).2 h)).symm⟩
  rw [Subgroup.index, ← Subgroup.card_top, ← t, Nat.card_zpowers, o]
theorem o3_rk {R W : Type} [CommRing R] [IsDomain R] [AddCommGroup W] [Module R W] (M : Submodule R W) [Module.Finite R M] (c : W →ₗ[R] W) (l : ℕ) (u : R) (ul : u * l = 1)
    (cM : ∀ x ∈ M, c x ∈ M) (cl : ∀ x ∈ M, (c ^ l) x = x) :
    finrank R ↥(M ⊓ LinearMap.ker (∑ j ∈ Finset.range l, c ^ j)) + finrank R ↥(M ⊓ LinearMap.ker (c - 1)) = finrank R M := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ j ∈ Finset.range l, c ^ j := ⟨_, rfl⟩
  rw [← hN]
  have pM : ∀ (j : ℕ), ∀ x ∈ M, (c ^ j) x ∈ M := fun j => j.rec (fun x h => h) fun j ih x h => by rw [pow_succ]; exact ih _ (cM x h)
  have NM : ∀ x ∈ M, N x ∈ M := fun x h => by rw [hN, LinearMap.sum_apply]; exact M.sum_mem fun j _ => pM j x h
  have r : LinearMap.range (N.domRestrict M) = M ⊓ LinearMap.ker (c - 1) := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨NM x x.2, ?_⟩
      show (c - 1) (N x.1) = 0
      rw [← Module.End.mul_apply, hN, mul_geom_sum, LinearMap.sub_apply, cl x x.2, Module.End.one_apply, sub_self]
    · rintro ⟨h, k⟩
      have k' : c y = y := sub_eq_zero.1 k
      have pj : ∀ j : ℕ, (c ^ j) y = y := fun j => j.rec rfl fun j ih => by rw [pow_succ, Module.End.mul_apply, k', ih]
      refine ⟨⟨u • y, M.smul_mem u h⟩, ?_⟩
      show N (u • y) = y
      rw [map_smul, hN, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => pj j, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R, smul_smul, ul, one_smul]
  have k : (LinearMap.ker (N.domRestrict M)).map M.subtype = M ⊓ LinearMap.ker N := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨h, q⟩; exact ⟨⟨y, h⟩, q, rfl⟩
  have := (LinearMap.ker (N.domRestrict M)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (N.domRestrict M).quotKerEquivRange, r, ← Submodule.finrank_map_subtype_eq, k] at this
  rw [add_comm]; exact this
theorem o3_fr {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (u : ∀ α β, ∃! E : Q → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) :
    Module.Finite ℤ_[p] (HomClassModule (P := Q) p) ∧ finrank ℤ_[p] (HomClassModule (P := Q) p) = 2 * g := by
  let ev : HomClassModule (P := Q) p →ₗ[ℤ_[p]] (Fin g → ℤ_[p]) × (Fin g → ℤ_[p]) := ((LinearMap.funLeft ℤ_[p] ℤ_[p] a).prod (LinearMap.funLeft ℤ_[p] ℤ_[p] b)).comp (HomClassModule p).subtype
  have bij : Function.Bijective ev := ⟨fun x y e => Subtype.ext ((u _ _).unique ⟨x.2, rfl, rfl⟩ ⟨y.2, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩), fun z => by
    obtain ⟨E, ⟨h, e1, e2⟩, -⟩ := u z.1 z.2
    exact ⟨⟨E, h⟩, Prod.ext e1 e2⟩⟩
  exact ⟨Module.Finite.equiv (LinearEquiv.ofBijective ev bij).symm, by rw [(LinearEquiv.ofBijective ev bij).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]; ring⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

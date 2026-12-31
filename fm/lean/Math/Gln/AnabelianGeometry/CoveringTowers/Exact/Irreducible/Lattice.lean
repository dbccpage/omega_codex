import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Basic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.LatticeCocycle
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Order

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Filter Matrix Module MulAut

variable {p g n h : ℕ} [prime : Fact p.Prime]

section Functionals

variable {R A : Type} [Ring R] [AddCommGroup A] [Module ℤ_[p] A] [Module.Finite ℤ_[p] A]

variable (p A) in
theorem rank_functionals_le [IsTorsionFree ℤ_[p] A] :
    Module.rank (ZMod p) (A →+ ZMod p) ≤ finrank ℤ_[p] A := by
  let B := finBasis ℤ_[p] A
  let f : (A →+ ZMod p) →ₗ[ZMod p] Fin (finrank ℤ_[p] A) → ZMod p :=
    ⟨⟨fun ℓ i => ℓ (B i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (f.rank_le_of_injective ((injective_iff_map_eq_zero f).2 fun ℓ hℓ => ?_)).trans (by simp)
  ext a
  rw [← B.sum_repr a, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨m, -, hm⟩ := (B.repr a i).exists_mem_range
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  simp [eq_add_of_sub_eq hc, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, show ℓ (B i) = 0 from congrFun hℓ i]

theorem exists_functional_of_ne_top [Algebra ℤ_[p] R] [Module R A] [IsScalarTower ℤ_[p] R A] {t : R} {j : ℕ}
    (ht : ∀ r, Commute t r) (hp : t ∣ p) (hj : (p : R) ∣ t ^ j) {S : Set A} (hS : Submodule.span R S = ⊤)
    {B : Submodule R A} (hB : B ≠ ⊤) :
    ∃ ℓ : A →+ ZMod p, (∀ a, ℓ (t • a) = 0) ∧ (∀ a ∈ B, ℓ a = 0) ∧ ∃ a ∈ S, ℓ a ≠ 0 := by
  let τ : End R A := ⟨⟨(t • ·), smul_add t⟩, fun r a => by simp [smul_smul, (ht r).eq]⟩
  let C := (B ⊔ LinearMap.range τ).toAddSubgroup
  have mem (a : A) : t • a ∈ C := Submodule.mem_sup_right ⟨a, rfl⟩
  obtain ⟨a, haS, ha⟩ : ∃ a ∈ S, a ∉ C := by
    by_contra! all
    have approx (a : A) (i : ℕ) : ∃ b ∈ B, ∃ a', a = b + t ^ i • a' := by
      induction i with
      | zero => exact ⟨0, zero_mem _, a, by simp⟩
      | succ i ih =>
        obtain ⟨b, hb, a, rfl⟩ := ih
        obtain ⟨b', hb', _, ⟨a', rfl⟩, rfl⟩ :=
          Submodule.mem_sup.1 ((Submodule.span_le (p := B ⊔ _)).2 all (hS.ge (Submodule.mem_top (x := a))))
        exact ⟨_, add_mem hb (B.smul_mem (t ^ i) hb'), a', by simp [τ, pow_succ, mul_smul, add_assoc]⟩
    refine hB (top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot (N := B.restrictScalars ℤ_[p])
      Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson _) fun a _ => ?_))
    obtain ⟨b, hb, a, rfl⟩ := approx a j
    obtain ⟨r, hr⟩ := hj
    rw [hr, mul_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact Submodule.add_mem_sup hb (Submodule.smul_mem_smul PadicInt.p_nonunit trivial)
  obtain ⟨r, hr⟩ := hp
  have : Module (ZMod p) (A ⧸ C) := QuotientAddGroup.zmodModule fun a => by
    simpa only [smul_smul, ← hr, Nat.cast_smul_eq_nsmul] using mem (r • a)
  have := Free.of_divisionRing (ZMod p) (A ⧸ C)
  have := Projective.of_free (R := ZMod p) (P := A ⧸ C)
  obtain ⟨ℓ, hℓ⟩ := Projective.exists_dual_ne_zero (ZMod p) (mt (QuotientAddGroup.eq_zero_iff a).1 ha)
  have kill {a : A} (ha : a ∈ C) : ℓ a = 0 := by rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  exact ⟨ℓ.toAddMonoidHom.comp (QuotientAddGroup.mk' C), fun a => kill (mem a),
    fun a ha => kill (Submodule.mem_sup_left ha), a, haS, hℓ⟩

end Functionals

section Expansions

variable {R : Type} [Ring R] {t : R}

theorem exists_pow_mul_eq (ht : t ∣ p) (m : ℕ) (r : R) :
    ∃ δ, (1 + t) ^ m * (1 + t ^ 2 * r) = 1 + t * δ ∧ t ∣ δ - (m : ZMod p).val := by
  obtain ⟨a, ha, hm⟩ := exists_one_add_pow (t := t) (k := 0) (a := 1) (by simp) m
  rw [zero_add, pow_one, mul_one] at ha
  have comm : Commute ((1 + t) ^ m) (t ^ 2) := ((Commute.one_left t).add_left rfl).pow_pow _ _
  refine ⟨a + t * ((1 + t) ^ m * r), by rw [mul_add, comm.left_comm, ha]; noncomm_ring, ?_⟩
  rw [← Nat.mod_add_div m p, Nat.cast_add, Nat.cast_mul] at hm
  convert dvd_add (dvd_add hm (ht.mul_right (m / p : ℕ))) (dvd_mul_right t ((1 + t) ^ m * r)) using 1
  rw [ZMod.val_natCast]
  abel

theorem exists_sub_eq_pow_mul (ht : t ^ p ^ h ∣ p) (reg : IsLeftRegular t) {δ δ' : R} {m : ℕ}
    (e : 1 + t * δ' = ((1 + t) ^ p ^ h) ^ m * (1 + t * δ)) (comm : ∀ r, Commute t r) :
    ∃ r, δ' - δ = t ^ (p ^ h - 1) * r ∧ t ∣ r - m := by
  obtain ⟨a, ha⟩ := exists_one_add_pow_prime_pow (p := p) t h
  obtain ⟨b, hb⟩ := ht
  obtain ⟨r, hr, hm⟩ := exists_one_add_pow (t := t) (k := p ^ h - 1) (a := 1 + t * (b * a)) (by simp) m
  have : (1 + t) ^ p ^ h = 1 + t ^ (p ^ h - 1 + 1) * (1 + t * (b * a)) := by
    rw [ha, Nat.sub_add_cancel (pow_pos prime.out.pos h), hb, (comm _).left_comm]
    noncomm_ring
  refine ⟨r + t * (r * δ), reg ?_, by simpa [add_sub_right_comm] using dvd_add hm (dvd_mul_right t (r * δ))⟩
  simp only [mul_sub, eq_sub_of_add_eq' e, this, hr, (comm r).left_comm]
  rw [pow_succ']
  noncomm_ring

end Expansions

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} {C L : Subgroup Φ.group}
  {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)}
  (hL : derived Φ.kernel 1 ≤ L) (R : Subalgebra ℤ_[p] (Matrix (Fin n) (Fin n) (PadicAlgCl p)))

theorem exists_apply_eq_zero_ne_zero (hZ : IsStableSpace C σ Z) (large : ¬ ∀ z ∈ Z, ∃ v, z = fun x => σ x *ᵥ v - v)
    {u : derived Φ.kernel 1} {ξ : PadicAlgCl p} (hξ : ξ ≠ 1) (hu : σ (Subgroup.inclusion hL u) = ξ • 1) :
    ∃ z ∈ Z, z (Subgroup.inclusion hL u) = 0 ∧ ∃ w, z (Subgroup.inclusion hL w) ≠ 0 := by
  contrapose! large
  intro z hz
  have act (v) : σ (Subgroup.inclusion hL u) *ᵥ v - v = (ξ - 1) • v := by simp [hu, sub_smul, smul_mulVec]
  let v := (ξ - 1)⁻¹ • z (Subgroup.inclusion hL u)
  have mem := sub_mem hz (hZ.coboundary v)
  have zero := large _ mem (by rw [Pi.sub_apply, act, smul_inv_smul₀ (sub_ne_zero.2 hξ), sub_self])
  refine ⟨v, sub_eq_zero.1 (funext fun x => ?_)⟩
  have mul := (hZ.isCocycle _ mem).2
  have := mul (Subgroup.inclusion hL u) x
  rw [show Subgroup.inclusion hL u * x = x * Subgroup.inclusion hL (conjNormal x.1⁻¹ u) from
    Subtype.ext (by simp [mul_assoc]), mul, zero, zero, mulVec_zero, add_zero, zero_add, eq_comm,
    ← sub_eq_zero, act] at this
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hξ)

variable (Z) in
def derivedLattice : Submodule R (Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p) :=
  .span R (Set.range fun u => evaluation Z (Subgroup.inclusion hL u))

instance instModuleSubtypeMatrixFinPadicAlgClMemSubalgebraPadicIntLinearMapIdForallCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupSubgroupForallSubmoduleDerivedLattice : Module R (derivedLattice Z hL R) := Submodule.module _

instance instSMulSubtypeMatrixFinPadicAlgClMemSubalgebraPadicIntLinearMapIdForallCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupSubgroupForallSubmoduleDerivedLattice : SMul R (derivedLattice Z hL R) := Submodule.smul _

variable (Z) in
def derivedCocycle (u : derived Φ.kernel 1) : derivedLattice Z hL R := ⟨_, Submodule.subset_span ⟨u, rfl⟩⟩

variable {R}

open Pointwise in
theorem derivedLattice_finite {E : Finset R} (hE : Submodule.span ℤ_[p] (E : Set R) = ⊤) {b : ℕ} (thin : IsThin Z b) :
    Module.Finite ℤ_[p] (derivedLattice Z hL R) ∧
      Module.rank (ZMod p) (derivedLattice Z hL R →+ ZMod p) ≤ (E.card * b : ℕ) := by
  classical
  obtain ⟨F, hb, hF⟩ := thin
  have le : (derivedLattice Z hL R).restrictScalars ℤ_[p] ≤ .span ℤ_[p] ↑(E • F) := by
    rw [Finset.coe_smul, Submodule.span_smul_of_span_eq_top hE]
    exact Submodule.restrictScalars_mono _ (Submodule.span_le.2
      (Set.range_subset_iff.2 fun _ => Submodule.span_subset_span ℤ_[p] R _ (hF _)))
  have finite := Module.Finite.of_fg (.of_le ⟨_, rfl⟩ le)
  have : IsTorsionFree ℤ_[p] (Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p) := .trans ℚ_[p]
  exact ⟨finite, (rank_functionals_le p ((derivedLattice Z hL R).restrictScalars ℤ_[p])).trans
    (Nat.cast_le.2 ((Submodule.finrank_mono le).trans ((finrank_span_finset_le_card _).trans
      (Finset.card_smul_le.trans (Nat.mul_le_mul_left _ hb)))))⟩

theorem continuous_functional_derivedLattice [finite : Module.Finite ℤ_[p] (derivedLattice Z hL R)]
    {y : derived Φ.kernel 1 → derivedLattice Z hL R} (hy : ∀ z, Continuous fun u => (y u).1 z)
    (ℓ : derivedLattice Z hL R →+ ZMod p) : Continuous fun u => ℓ (y u) :=
  continuous_functional (M := (derivedLattice Z hL R).restrictScalars ℤ_[p]) (f := y)
    (Module.Finite.iff_fg.1 finite) hy ℓ

theorem exists_derivedCocycle_commutator (hZ : IsStableSpace C σ Z) {c : Φ.group} (hc : c ∈ C)
    (hσ : ∀ x : L, ∃ hx : c * x * c⁻¹ ∈ L, σ ⟨_, hx⟩ = σ x) : ∃ T : End R (derivedLattice Z hL R),
      ∀ u, derivedCocycle Z hL R (conjNormal c u * u⁻¹) = T (derivedCocycle Z hL R u) := by
  choose mem hσ using hσ
  let f : End (PadicAlgCl p) Z := (LinearMap.funLeft _ _ fun x : L => (⟨_, mem x⟩ : L)).restrict
    (hZ.conj c hc fun x hx => mem ⟨x, hx⟩)
  let T : End R (Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p) := LinearMap.lcomp R _ (f - 1)
  have key (u) : (derivedCocycle Z hL R (conjNormal c u * u⁻¹)).1 = T (derivedCocycle Z hL R u) := by
    refine LinearMap.ext fun z => ?_
    let x := Subgroup.inclusion hL u
    have := (hZ.isCocycle z z.2).2 (⟨_, mem x⟩ * x⁻¹) x
    rw [inv_mul_cancel_right, map_mul, hσ, ← map_mul, mul_inv_cancel, map_one, one_mulVec] at this
    exact eq_sub_of_add_eq this.symm
  have le : derivedLattice Z hL R ≤ (derivedLattice Z hL R).comap T :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun u =>
      (key u ▸ Subtype.prop _ : T (derivedCocycle Z hL R u) ∈ derivedLattice Z hL R))
  exact ⟨T.restrict le, fun u => Subtype.ext (key u)⟩

theorem span_derivedCocycle : Submodule.span R (Set.range (derivedCocycle Z hL R)) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff _ _).2 rfl

theorem continuous_derivedCocycle (hZ : IsStableSpace C σ Z) (z : Z) :
    Continuous fun u => (derivedCocycle Z hL R u).1 z :=
  (hZ.isCocycle z z.2).1.comp (continuous_inclusion hL)

variable {t : R}

theorem isSMulRegular_derivedLattice (ht : IsUnit t.1) : IsSMulRegular (derivedLattice Z hL R) t :=
  fun _ _ e => Subtype.ext (LinearMap.ext fun z => mulVec_injective_iff_isUnit.2 ht (congrArg (·.1 z) e))

theorem derivedCocycle_mul (hZ : IsStableSpace C σ Z) {u : derived Φ.kernel 1} {δ : R}
    (hδ : σ (Subgroup.inclusion hL u) = (1 + t * δ : R)) (v : derived Φ.kernel 1) :
    derivedCocycle Z hL R (u * v) =
      derivedCocycle Z hL R u + derivedCocycle Z hL R v + t • δ • derivedCocycle Z hL R v := by
  refine Subtype.ext (LinearMap.ext fun z =>
    ((hZ.isCocycle z z.2).2 (Subgroup.inclusion hL u) (Subgroup.inclusion hL v)).trans ?_)
  rw [hδ, R.coe_add, R.coe_one, R.coe_mul, add_mulVec, one_mulVec, ← mulVec_mulVec, ← add_assoc]
  rfl

theorem continuous_of_sub_eq_smul (hZ : IsStableSpace C σ Z) (ht : IsUnit t.1) {x : Φ.group}
    {y : derived Φ.kernel 1 → derivedLattice Z hL R}
    (hy : ∀ u, derivedCocycle Z hL R (conjNormal x u) - derivedCocycle Z hL R u = t • y u) (z : Z) :
    Continuous fun u => (y u).1 z := by
  have cont := continuous_derivedCocycle (R := R) hL hZ z
  have conj : Continuous fun u : derived Φ.kernel 1 => conjNormal x u :=
    .subtype_mk (by fun_prop : Continuous fun u : derived Φ.kernel 1 => x * u * x⁻¹) _
  have : Continuous fun u => t.1 *ᵥ (y u).1 z :=
    ((cont.comp conj).sub cont).congr fun u => congrArg (·.1 z) (hy u)
  obtain ⟨a, ha⟩ := ht.exists_left_inv
  simpa [ha] using (continuous_const (y := a)).matrix_mulVec this

theorem exists_functional_derivedCocycle [Module.Finite ℤ_[p] (derivedLattice Z hL R)]
    (comm : ∀ r, Commute t r) (hp : t ∣ p) (ht : (1 + t) ^ p ^ h = 1) {u w : derived Φ.kernel 1} (z : Z)
    (hu : z.1 (Subgroup.inclusion hL u) = 0) (hw : z.1 (Subgroup.inclusion hL w) ≠ 0) :
    ∃ ℓ : derivedLattice Z hL R →+ ZMod p, (∀ a, ℓ (t • a) = 0) ∧ ℓ (derivedCocycle Z hL R u) = 0 ∧
      ∃ v, ℓ (derivedCocycle Z hL R v) ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_one_add_pow_prime_pow (p := p) t h
  rw [ht, left_eq_add, (comm _).eq, mul_assoc] at hr
  let f : derivedLattice Z hL R →ₗ[R] Fin n → PadicAlgCl p := ⟨⟨(·.1 z), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨ℓ, hℓ, kill, _, ⟨v, rfl⟩, hv⟩ := exists_functional_of_ne_top (p := p) comm hp
    ((dvd_add_left (dvd_mul_right _ (t * r))).1 (hr ▸ dvd_zero _) : (p : R) ∣ t ^ p ^ h)
    (span_derivedCocycle hL) (B := LinearMap.ker f)
    fun top => hw (top.ge (Submodule.mem_top (x := derivedCocycle Z hL R w)))
  exact ⟨ℓ, hℓ, kill _ hu, v, hv⟩

variable {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]}

theorem exists_values_of_isDeepTwist {D : RootTwist V₀ ψ h} {S : Finset (DualModule Φ)} (hσ : D.IsDeepTwist S σ)
    (hh : h ≠ 0) : ∃ η, IsDeep Φ S L η ∧
      (∀ u, ∃ m : ℕ, m = reduction ψ u ∧ σ (Subgroup.inclusion hL u) = D.root ^ m • V₀ u) ∧
      ∀ x ∈ D.level, ∀ u, σ (Subgroup.inclusion hL (conjNormal x u)) =
        (D.root ^ p ^ h) ^ (η (conjNormal x u) - η u).val • σ (Subgroup.inclusion hL u) := by
  obtain ⟨_, _, η, deep, hσ⟩ := hσ
  replace hσ (u) : σ (Subgroup.inclusion hL u) = (D.root ^ p ^ h) ^ (Characters.restrict hL η u).val •
    D.rep (Subgroup.inclusion le_sup_left u) := hσ _
  refine ⟨_, deep, fun u => ⟨_, ?_, by rw [hσ, D.rep_derived, smul_smul, ← pow_mul, ← pow_add]⟩, fun x hx u => ?_⟩
  · rw [Nat.cast_add, natCast_val_toZModPow]
    simp [hh]
  · let y : ↥(derived Φ.kernel 1 ⊔ D.level) := ⟨x, Subgroup.mem_sup_right hx⟩
    have : Subgroup.inclusion le_sup_left (conjNormal x u) = y * Subgroup.inclusion le_sup_left u * y⁻¹ := rfl
    rw [hσ, hσ, this, D.rep.map_mul, D.rep.map_mul, D.rep_level y hx, D.rep_level y⁻¹ (inv_mem hx), one_mul,
      mul_one, smul_smul, ← pow_add, pow_eq_pow_mod (_ + _) (n := p), ← ZMod.val_add, sub_add_cancel]
    rw [← pow_mul, ← pow_succ, D.isPrimitiveRoot.pow_eq_one]

section Uniformizer

variable {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (h + 1))) (ht : t.1 = algebraMap _ _ (ζ - 1))

include ht

theorem coe_one_add_uniformizer : (1 + t : R).1 = algebraMap _ _ ζ := by
  rw [R.coe_add, R.coe_one, ht, map_sub, map_one, add_sub_cancel]

theorem commute_uniformizer (r : R) : Commute t r :=
  Subtype.ext (by rw [R.coe_mul, R.coe_mul, ht, Algebra.commutes])

include hζ

theorem isUnit_coe_uniformizer : IsUnit t.1 :=
  ht ▸ (sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow h.succ_ne_zero prime.out.one_lt))).isUnit.map _

theorem uniformizer_pow_dvd {j : ℕ} (hj : j ≤ p ^ h) : t ^ j ∣ p :=
  pow_dvd_prime (sub_one_dvd_prime R.val.toRingHom Subtype.val_injective hζ (coe_one_add_uniformizer ht)) hj

theorem uniformizer_dvd : t ∣ p :=
  (dvd_pow_self t one_ne_zero).trans (uniformizer_pow_dvd hζ ht (Nat.one_le_pow _ _ prime.out.pos))

theorem exists_root_smul_eq (m : ℕ) (r : R) :
    ∃ δ : R, ζ ^ m • (1 + t ^ 2 * r : R).1 = (1 + t * δ : R) ∧ t ∣ δ - (m : ZMod p).val :=
  (exists_pow_mul_eq (uniformizer_dvd hζ ht) m r).imp fun δ hδ =>
    ⟨by rw [← hδ.1, R.coe_mul, R.coe_pow, coe_one_add_uniformizer ht, Algebra.smul_def, map_pow], hδ.2⟩

theorem exists_sub_eq_of_eq_root_smul {δ δ' : R} {m : ℕ}
    (e : (1 + t * δ' : R).1 = (ζ ^ p ^ h) ^ m • (1 + t * δ : R).1) :
    ∃ r, δ' - δ = t ^ (p ^ h - 1) * r ∧ t ∣ r - m := by
  refine exists_sub_eq_pow_mul (uniformizer_pow_dvd hζ ht le_rfl) (fun r r' e => ?_) (Subtype.ext ?_)
    (commute_uniformizer ht)
  · exact Subtype.ext ((isUnit_coe_uniformizer hζ ht).mul_left_cancel (congrArg Subtype.val e))
  · rw [e, R.coe_mul, R.coe_pow, R.coe_pow, coe_one_add_uniformizer ht, Algebra.smul_def, map_pow, map_pow]

theorem exists_functional_ne_mul [Module.Finite ℤ_[p] (derivedLattice Z hL R)] (hZ : IsStableSpace C σ Z)
    (large : ¬ ∀ z ∈ Z, ∃ v, z = fun x => σ x *ᵥ v - v) {s : DualModule Φ} {u : derived Φ.kernel 1} {m : ℕ}
    (hs : s u ≠ 0) (hm : m = s u) (hu : σ (Subgroup.inclusion hL u) = ζ ^ m • 1) :
    ∃ ℓ : derivedLattice Z hL R →+ ZMod p, (∀ a, ℓ (t • a) = 0) ∧
      ∀ a : ZMod p, ∃ v, ℓ (derivedCocycle Z hL R v) ≠ a * s v := by
  obtain ⟨z, hz, zero, w, hw⟩ := exists_apply_eq_zero_ne_zero hL hZ large (fun h₁ => hs (hm ▸
    (ZMod.natCast_eq_zero_iff m p).2 ((dvd_pow_self p h.succ_ne_zero).trans (hζ.dvd_of_pow_eq_one m h₁)))) hu
  have one : (1 + t) ^ p ^ (h + 1) = 1 :=
    Subtype.ext (by rw [R.coe_pow, coe_one_add_uniformizer ht, ← map_pow, hζ.pow_eq_one, map_one, R.coe_one])
  obtain ⟨ℓ, hℓ, kill, v, hv⟩ := exists_functional_derivedCocycle hL (commute_uniformizer ht)
    (uniformizer_dvd hζ ht) one ⟨z, hz⟩ zero hw
  refine ⟨ℓ, hℓ, fun a => ?_⟩
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨v, hv.trans_eq (zero_mul _).symm⟩
  · exact ⟨u, kill.trans_ne (mul_ne_zero ha hs).symm⟩

end Uniformizer

theorem eventually_latticeCocycle (hV : IsOpen (V₀.ker : Set (derived Φ.kernel 1)))
    (hψ : ∃ u, V₀ u = 1 ∧ reduction ψ u ≠ 0) :
    ∀ᶠ h in atTop, ∀ (D : RootTwist V₀ ψ h) (b : ℕ), ∃ k b' : ℕ, ∀ (S : Finset (DualModule Φ))
      (L : Subgroup Φ.group) (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
      ∀ Z, IsStableSpace (magnusCentralizer D.level) σ Z → IsThin Z b →
        (¬ ∀ z ∈ Z, ∃ v, z = fun x => σ x *ᵥ v - v) →
        ∃ η, IsDeep Φ S L η ∧ Nonempty (LatticeCocycle D.level (reduction ψ) η k b') := by
  filter_upwards [eventually_exists_order p hV, eventually_ne_atTop 0] with h order hh D b
  have hζ := D.isPrimitiveRoot
  obtain ⟨R, t, hR, ht, triv⟩ := order _ hζ
  obtain ⟨E, hE⟩ : (⊤ : Submodule ℤ_[p] R).FG := (Submodule.fg_top _).2 hR
  refine ⟨p ^ h - 1, E.card * b, fun S L σ hσ Z hZ thin large => ?_⟩
  have hL := hσ.1
  obtain ⟨η, deep, value, conj⟩ := exists_values_of_isDeepTwist hL hσ hh
  choose m hm value using value
  choose r hr using triv
  choose δ hδ dvd using fun u => exists_root_smul_eq hζ ht (m u) (r u)
  replace hδ (u) := (value u).trans ((congrArg _ (hr u)).trans (hδ u))
  obtain ⟨_, rank_le⟩ := derivedLattice_finite hL hE thin
  obtain ⟨u, hu, hs⟩ := hψ
  have unit := isUnit_coe_uniformizer hζ ht
  exact ⟨η, deep, ⟨
    { R, A := derivedLattice Z hL R, rank_le, t, δ, z := derivedCocycle Z hL R
      commute := commute_uniformizer ht
      regular := isSMulRegular_derivedLattice hL unit
      sq_dvd := uniformizer_pow_dvd hζ ht (Nat.one_lt_pow hh prime.out.one_lt)
      dvd_sub := fun u => hm u ▸ dvd u
      conj_sub := fun x hx u => exists_sub_eq_of_eq_root_smul hζ ht
        ((hδ _).symm.trans ((conj x hx u).trans (congrArg _ (hδ u))))
      map_mul := fun u => derivedCocycle_mul hL hZ (hδ u)
      span_eq_top := span_derivedCocycle hL
      continuous := continuous_functional_derivedLattice hL (continuous_derivedCocycle hL hZ)
      continuous_difference := fun x m y hy =>
        continuous_functional_derivedLattice hL (continuous_of_sub_eq_smul (t := t ^ m) hL hZ (unit.pow m) hy)
      commutator := fun c hc => exists_derivedCocycle_commutator hL hZ hc (apply_conj_of_isDeepTwist hσ hc)
      exists_ne := exists_functional_ne_mul hL hζ ht hZ large hs (hm u) (hu ▸ value u) }⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.WangSequence
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) {S : Set (Pl K)} {τ : Chr q K}
open Lc Module

theorem sUnit_princ {u : Kˣ} : IsSUnit S (princ u) ↔ u ∈ S.unit K :=
  forall₂_congr fun v _ => Eq.congr_left (v.valuedAdicCompletion_eq_valuation' (u : K))

theorem mem_latOne (lev : IsLev p S) {x : GA K 1} : x ∈ latOne p S ↔ IsSUnit S (X.cls x) := by
  refine ⟨fun h v hv => ?_, fun h => ?_⟩
  · simpa [cls_part, valuation_part, hv] using isSUnit_cls X S (a := part Sᶜ x) h v hv
  have k (a : GA K 1) (h : IsSUnit S a.det) (i j) : (part Sᶜ a).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
    have : (part Sᶜ a).val i j = (part Sᶜ a.det).val := by rw [← det_part, i.fin_one_eq_zero, j.fin_one_eq_zero]; simp
    rw [this]; intro v
    rw [valuation_part]; split_ifs with c; exacts [(h v c).le, le_rfl]
  have := nat_mem_cong X (part_mem_cong_of_tame (p := p) (T := Sᶜ) (fun v hv c => hv (lev.wild c)) (mem_cong_one.2 ⟨k (X.nat x) h, by
    rw [← map_inv]; refine k _ fun v hv => ?_
    rw [map_inv, map_units_inv, inv_eq_one]; exact h v hv⟩))
  rwa [part_part, Set.inter_self, X.nat_part, X.nat_nat] at this

theorem dirichlet (fin : S.Finite) : Module.Finite ℤ (Additive (S.unit K)) ∧ finrank ℤ (Additive (S.unit K)) = rk S := by
  have := fin.fintype
  have := isNoetherian_of_range_eq_ker _ _ (ClassFieldsTheory.I.range_unitsToSUnits_eq_ker (T := S))
  have := ClassFieldsTheory.I.finite_quotient_range_sUnitOrderMap (T := S)
  refine ⟨inferInstance, ?_⟩
  have a := (LinearMap.ker (ClassFieldsTheory.I.unitValuationMap S)).finrank_quotient_add_finrank
  have b := (LinearMap.range (ClassFieldsTheory.I.unitValuationMap S)).finrank_quotient_add_finrank
  rw [(ClassFieldsTheory.I.unitValuationMap S).quotKerEquivRange.finrank_eq, ← ClassFieldsTheory.I.range_unitsToSUnits_eq_ker, LinearMap.finrank_range_of_inj (ClassFieldsTheory.I.unitsToSUnits_injective (T := S)), NumberField.Units.finrank_eq] at a
  rw [Module.finrank_eq_zero_iff.2 fun x : _ ⧸ LinearMap.range (ClassFieldsTheory.I.unitValuationMap S) => isOfFinAddOrder_iff_zsmul_eq_zero.1 (isOfFinAddOrder_of_finite x),
    zero_add, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at b
  have c : 0 < deg K := Fintype.card_pos
  rw [← a, b, rk]
  show _ + (deg K - 1) = _
  omega

theorem exists_extend {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module (ZMod p) B] (g : A →+ B) (f : A →+ ZMod p)
    (h : ∀ x, g x = 0 → f x = 0) : ∃ F : B →+ ZMod p, ∀ x, F (g x) = f x := by
  obtain ⟨f', e⟩ : ∃ f' : AddSubgroup.toZModSubmodule p g.range →+ ZMod p, ∀ x, f' ⟨g x, x, rfl⟩ = f x :=
    ⟨g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨f, fun x e => h x (congrArg Subtype.val e)⟩,
      g.rangeRestrict.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (f'.toZModLinearMap p)
  exact ⟨F, fun x => (LinearMap.congr_fun hF _).trans (e x)⟩

variable (S τ) in
def onK : Kˣ →* Multiplicative (ZMod q) := τ.comp ((part S).comp princ)

theorem unit_of_pow {x : Kˣ} (ne : n ≠ 0) (h : x ^ n ∈ S.unit K) : x ∈ S.unit K := fun v hv =>
  (pow_eq_one_iff_left ne).1 (by simpa using h v hv)

variable (fin : S.Finite) (hτ : IsRetr p S τ)
include hτ

theorem neZero : NeZero q := by obtain ⟨e, rfl⟩ := hτ.pow; infer_instance

theorem exists_root (g) : ∃ x ∈ S.unit K, x ^ q = 1 ∧ onK S τ x = g := by
  have := neZero hτ
  obtain ⟨σ, a, b⟩ := hτ.root
  have e : (σ ^ g.toAdd.val) ^ q = 1 := by rw [pow_right_comm, a, one_pow]
  exact ⟨_, unit_of_pow this.1 (e ▸ one_mem _), e, by simp [onK, b, ← ofAdd_nsmul]⟩

theorem eq_one_of_pow {x : Kˣ} (h : onK S τ x = 1) (e : x ^ p = 1) : x = 1 := by
  have := neZero hτ
  obtain ⟨σ, a, b⟩ := hτ.root
  have k (i : ℕ) (h : onK S τ (σ ^ i) = 1) : q ∣ i := by simpa [onK, b, ← ofAdd_nsmul, ZMod.natCast_eq_zero_iff] using h
  have P : IsPrimitiveRoot σ q := ⟨a, fun i e => k i (by rw [e, map_one])⟩
  obtain ⟨m, hm⟩ := hτ.pow
  obtain ⟨i, -, rfl⟩ := P.eq_pow_of_mem_rootsOfUnity (ξ := x) (by rw [mem_rootsOfUnity, hm, pow_succ', pow_mul, e, one_pow])
  exact (P.pow_eq_one_iff_dvd i).2 (k i h)

include fin
theorem isDual {u : Fin (rk S) → Kˣ} {t : Fin (rk S) → Kˣ →* Multiplicative (ZMod p)} (m : ∀ a, u a ∈ S.unit K ⊓ (onK S τ).ker)
    (du : ∀ a b, (t a (u b)).toAdd = if a = b then 1 else 0) : Wang.IsDual (S.unit K ⊓ (onK S τ).ker) u t := by
  have hp : p.Prime := Fact.out
  have sat (x) (hx : onK S τ x = 1) (n : _ → ℤ) (e : x ^ p = ∏ a, u a ^ n a) : ∃ k : _ → ℤ, (∀ a, n a = p * k a) ∧ x = ∏ a, u a ^ k a := by
    have this (a) : (p : ℤ) ∣ n a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [du] using congrArg (fun x => (t a x).toAdd) e.symm
    choose k hk using this
    refine ⟨k, hk, div_eq_one.1 (eq_one_of_pow hτ (by simp [hx, MonoidHom.mem_ker.1 (m _).2]) ?_)⟩
    simp [div_pow, e, ← Finset.prod_pow, hk, _root_.zpow_mul']
  have ind (n : _ → ℤ) (e : ∏ a, u a ^ n a = 1) (a) : n a = 0 := by
    have (j : ℕ) : (p : ℤ) ^ j ∣ n a := by
      induction j generalizing n with
      | zero => simp
      | succ j ih =>
        obtain ⟨k, hk, e⟩ := sat 1 (map_one _) n (by simp [e])
        rw [hk, pow_succ']; exact mul_dvd_mul_left _ (ih k e.symm)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this (n a).natAbs) (by simpa using Nat.lt_pow_self hp.one_lt)
  refine ⟨m, by simp [du], fun a b h => (du a b).trans (if_neg h), fun a n h => ?_, ?_⟩
  · have li : LinearIndependent ℤ fun a => Additive.ofMul (u a) := Fintype.linearIndependent_iff.2 ind
    exact li.eq_zero_of_smul_mem_span a n ((Subgroup.closure_le (Submodule.span ℤ _).toAddSubgroup.toSubgroup').2
      (Set.image_subset_iff.2 fun b hb => Submodule.subset_span (by exact ⟨b, ⟨trivial, hb⟩, rfl⟩)) h)
  obtain ⟨fg, rank⟩ := dirichlet fin
  let v (a) : Additive (S.unit K) := .ofMul ⟨u a, (m a).1⟩
  have hv (n : _ → ℤ) : (∑ a, n a • v a).toMul.1 = ∏ a, u a ^ n a := by simp [v]
  have li : LinearIndependent ℤ v := Fintype.linearIndependent_iff.2 fun n e => ind n (by rw [← hv, e]; rfl)
  have tor := (Submodule.span ℤ (.range v)).finrank_quotient_add_finrank
  rw [finrank_span_eq_card li, rank, Fintype.card_fin, Nat.add_eq_right, Module.finrank_eq_zero_iff] at tor
  have : Group.FG (S.unit K) := GroupFG.iff_add_fg.2 (Module.Finite.iff_addGroup_fg.1 fg)
  have : Finite (_ ⧸ (Subgroup.closure (.range u)).subgroupOf (S.unit K)) := CommGroup.finite_of_fg_torsion _ (QuotientGroup.forall_mk.2 fun x => by
    obtain ⟨k, k0, e⟩ := tor (Submodule.Quotient.mk (.ofMul x))
    obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((Submodule.Quotient.mk_eq_zero _).1 e)
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨k, k0, (QuotientGroup.eq_one_iff (x ^ k)).2
      (Subgroup.mem_closure_range_iff_of_fintype.2 ⟨n, by rw [← hv, hn]; rfl⟩)⟩)
  have := Subgroup.fintypeOfIndexNeZero (mt (Subgroup.relIndex_eq_zero_of_le_right (H := .closure (.range u))
    (inf_le_left (a := S.unit K) (b := (onK S τ).ker))) Subgroup.index_ne_zero_of_finite)
  intro c
  obtain ⟨x, hx⟩ := QuotientGroup.exists_mk.1 (exists_prime_orderOf_dvd_card' p ((ZMod.natCast_eq_zero_iff _ _).1 c))
  obtain ⟨a, b⟩ := orderOf_eq_prime_iff.1 hx
  obtain ⟨n, hn⟩ := Subgroup.mem_closure_range_iff_of_fintype.1 (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff (x ^ p)).1 a))
  obtain ⟨k, -, e⟩ := sat x x.2.2 n hn
  exact b ((QuotientGroup.eq_one_iff x).2 (Subgroup.mem_closure_range_iff_of_fintype.2 ⟨k, e⟩))

theorem exists_dual : ∃ (u : _) (t : Fin (rk S) → Kˣ →* Multiplicative (ZMod p)), Wang.IsDual (S.unit K ⊓ (onK S τ).ker) u t := by
  obtain ⟨fg, rank⟩ := dirichlet fin
  obtain ⟨f, hf⟩ : ∃ f : Additive (S.unit K) →+ Fin (rk S) → ℤ, Function.Surjective f := by
    let b := (finBasisOfFinrankEq ℤ (_ ⧸ Submodule.torsion ℤ (Additive (S.unit K))) ((finrank_quotient_eq_of_le_torsion le_rfl).trans rank)).equivFun
    exact ⟨b.toAddMonoidHom.comp (Submodule.mkQ _).toAddMonoidHom, b.surjective.comp (Submodule.mkQ_surjective _)⟩
  have this (a) : ∃ t : Kˣ →* Multiplicative (ZMod p), ∀ x, (t x.toMul.1).toAdd = f x a := by
    obtain ⟨F, hF⟩ := exists_extend (p := p) ((ModN.mkQ p).comp (S.unit K).subtype.toAdditive) (.mk' (fun x => f x a) (by simp)) fun x e => by
      obtain ⟨y, hy : y.toMul ^ (p : ℤ) = x.toMul.1⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
      rw [zpow_natCast] at hy
      have m := unit_of_pow (NeZero.ne p) (hy ▸ x.toMul.2)
      obtain rfl : p • Additive.ofMul (⟨_, m⟩ : S.unit K) = x := Subtype.ext hy
      rw [map_nsmul]; simp
    exact ⟨(F.comp (ModN.mkQ p)).toMultiplicativeRight, hF⟩
  choose t ht using this
  choose u hu using fun a => hf (Pi.single a 1)
  choose z z1 z2 z3 using fun a => exists_root hτ (onK S τ (u a).toMul.1)
  refine ⟨fun a => (u a - .ofMul ⟨z a, z1 a⟩).toMul.1, t, isDual fin hτ (fun a => ⟨Subtype.prop _, by simp [z3]⟩) fun a b => ?_⟩
  have : f (.ofMul ⟨z b, z1 b⟩) = 0 := (smul_eq_zero_iff_right (neZero hτ).1).1
    (by rw [← map_nsmul, ← f.map_zero]; exact congrArg f (Subtype.ext (z2 b)))
  rw [ht, map_sub, this, hu]; simp [Pi.single_apply]

end ArtinAllFields.Zeta.RankOneChains

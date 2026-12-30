import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.Norms
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.Places
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp)
namespace ArtinAllFields.StageFunctoriality
open Cx Cx.Lc

structure IsCyc {Γ : Type} [Group Γ] (G G' : Subgroup Γ) (γ : Γ) (d : ℕ) : Prop where
  le : G' ≤ G
  mem : γ ∈ G
  conj : ∀ g ∈ G, ∀ a ∈ G', g * a * g⁻¹ ∈ G'
  pow : ∀ j : ℕ, γ ^ j ∈ G' ↔ d ∣ j
  gen : ∀ g ∈ G, ∃ j < d, (γ ^ j)⁻¹ * g ∈ G'

namespace IsCyc
variable {Γ : Type} [Group Γ] {G G' : Subgroup Γ} {γ g : Γ} {d : ℕ} (h : IsCyc G G' γ d)
include h
theorem pos : 0 < d := let ⟨_, l, _⟩ := h.gen 1 (one_mem _); l.pos
theorem conj' (k : g ∈ G) : ∀ a ∈ G', g⁻¹ * a * g ∈ G' := by simpa using h.conj _ (inv_mem k)

theorem uniq {i j} (hi : i < d) (hj : j < d) (a : (γ ^ i)⁻¹ * g ∈ G') (b : (γ ^ j)⁻¹ * g ∈ G') : i = j := by
  wlog l : i ≤ j
  · exact (this h hj hi b a (by omega)).symm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  have := Nat.eq_zero_of_dvd_of_lt ((h.pow r).1 (by simpa [pow_add, mul_assoc] using mul_mem a (inv_mem b))) (by omega)
  omega
end IsCyc

structure IsCycMod {A B : Type} [CommGroup A] [CommGroup B] (i : A →* B) (n : B →* A) (σ : B →* B) (d : ℕ) : Prop where
  inj : Injective i
  fix : ∀ x, σ x = x ↔ ∃ y, i y = x
  sum : ∀ x, i (n x) = ∏ j ∈ Finset.range d, σ^[j] x

namespace IsCycMod
variable {A B : Type} [CommGroup A] [CommGroup B] {i : A →* B} {n : B →* A} {σ : B →* B} {d p c j : ℕ} (h : IsCycMod i n σ d)
include h
theorem act_inc (x) : σ (i x) = i x := (h.fix _).2 ⟨x, rfl⟩
theorem norm_inc (x) : n (i x) = x ^ d := h.inj (by simp [h.sum, iterate_fixed (h.act_inc x)])
theorem norm_act (x) : n (σ x) = n x := h.inj <| by
  rw [← h.act_inc (n x), h.sum, h.sum, map_prod]; exact Finset.prod_congr rfl fun j _ => iterate_succ_apply' σ j x

variable {W : Subgroup B} (st : Set.MapsTo σ W W) (tor : ∀ y ∈ W, ∀ j : ℕ, y ^ p ^ j = 1 → y ^ p ^ c = 1) {y : B} (m : y ∈ W)
include st tor m

theorem root {x} (e : y ^ p ^ (c + j) = i x) : ∃ z, z ^ p ^ j = x := by
  have := tor _ (div_mem (st m) m) (c + j) (by rw [div_pow, ← map_pow, e, h.act_inc, div_self'])
  rw [div_pow, div_eq_one, ← map_pow, h.fix] at this
  exact this.imp fun z k => h.inj (by rw [map_pow, k, ← pow_mul, ← pow_add, e])

theorem near {x r} (hd : d = p ^ r) (e : y ^ p ^ (r + c + j) = σ x / x) : ∃ a : A × B, i a.1 * a.2 ^ p ^ j = x := by
  let δ := σ / .id B
  have k (j) : (σ^[j] y : B ⧸ δ.range) = y := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ← ih]; exact QuotientGroup.eq_iff_div_mem.2 ⟨_, rfl⟩
  obtain ⟨z, k⟩ : y ^ d / i (n y) ∈ δ.range := QuotientGroup.eq_iff_div_mem.1 (by simp [h.sum, k])
  have t := tor (i (n y)) (h.sum y ▸ prod_mem fun j _ => st.iterate j m) (r + c + j) (by rw [← map_pow, ← map_pow, e]; simp [h.norm_act])
  have : δ (x / (z ^ p ^ c) ^ p ^ j) = 1 := by
    rw [map_div, map_pow, map_pow, k, div_pow, t, div_one, hd, ← pow_mul y, ← pow_add, ← pow_mul, ← pow_add, e]; exact div_self' _
  obtain ⟨a, e⟩ := (h.fix _).1 (div_eq_one.1 this)
  exact ⟨(a, z ^ p ^ c), eq_div_iff_mul_eq'.1 e⟩
end IsCycMod

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {m d : ℕ}

theorem IsCyc.stage {s} (h : IsCyc F.G F'.G (ofSeq p s) d) : ∀ᶠ m in NatHyperfilter, IsCyc (grp (F.field m)) (grp (F'.field m)) (s m) d := by
  have a : ∀ᶠ m in NatHyperfilter, ∀ g ∈ grp (F.field m), ∀ a ∈ grp (F'.field m), g * a * g⁻¹ ∈ grp (F'.field m) := Z.los_eventually_forall fun g hg => Z.los_eventually_forall fun a ha =>
    (F'.ofSeq_mem (g * a * g⁻¹)).1 (by simpa using h.conj _ ((F.ofSeq_mem g).2 hg) _ ((F'.ofSeq_mem a).2 ha))
  have b : ∀ᶠ m in NatHyperfilter, ∀ g ∈ grp (F.field m), ∃ j < d, (s m ^ j)⁻¹ * g ∈ grp (F'.field m) := Z.los_eventually_forall fun g hg =>
    let ⟨j, l, k⟩ := h.gen _ ((F.ofSeq_mem g).2 hg); ((F'.ofSeq_mem ((s ^ j)⁻¹ * g)).1 (by simpa using k)).mono fun _ k => ⟨j, l, k⟩
  have c : ∀ᶠ m in NatHyperfilter, ∀ j ≤ d, s m ^ j ∈ grp (F'.field m) ↔ d ∣ j := (Set.finite_Iic d).eventually_all.2 fun j _ =>
    ev_iff (by rw [← h.pow, ← map_pow]; exact F'.ofSeq_mem _)
  filter_upwards [a, b, c, (fieldSeq F).le (fieldSeq F') h.le, (F.ofSeq_mem s).1 h.mem] with m a b c le mem
  refine ⟨le, mem, a, fun j => ?_, b⟩
  rw [← Nat.dvd_mod_iff dvd_rfl, ← c _ (j.mod_lt h.pos).le, iff_comm, ← mul_mem_cancel_left (pow_mem ((c d le_rfl).2 dvd_rfl) (j / d)), ← pow_mul, ← pow_add, Nat.div_add_mod]

namespace IsCyc
variable {s : GQ} (h : IsCyc (grp (F.field m)) (grp (F'.field m)) s d) {G : Type} [Group G] [MulSemiringAction G (F'.StageField m)] {σ : G} {i : F.StageField m →+* F'.StageField m}
include h

theorem exists_inc : ∃ i : F.StageField m →+* F'.StageField m, Lifts 1 i := exists_lifts fun a k => h.le (h.conj' (one_mem _) a k)

theorem triv (l : Lifts s (gal (F'.StageField m) σ)) (j : ℕ) : (∀ x : F'.StageField m, σ ^ j • x = x) ↔ d ∣ j := by
  rw [← h.pow, ← lifts_id]
  exact ⟨fun k x => (congrArg _ (k x).symm).trans (l.pow j x), fun k => RingHom.congr_fun ((l.pow j).unique k)⟩

theorem exists_gen : ∃ σ : RingAut (F'.StageField m), Lifts s (gal (F'.StageField m) σ) ∧ σ ^ d = 1 := by
  obtain ⟨i, l⟩ := exists_lifts (h.conj' h.mem)
  obtain ⟨σ, rfl⟩ := exists_aut i
  exact ⟨σ, l, RingEquiv.ext ((h.triv l d).2 dvd_rfl)⟩

theorem isFixed (k : Lifts 1 i) (l : Lifts s (gal (F'.StageField m) σ)) (o : σ ^ d = 1) : orderOf σ = d ∧ Cx.IsFixed i (Subgroup.zpowers σ) := by
  have nat (τ : Subgroup.zpowers σ) : ∃ j : ℕ, σ ^ j = τ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, h.pos, o⟩).mem_powers_iff_mem_zpowers.2 τ.2
  have e := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one o) ((h.triv l _).1 (by simp))
  refine ⟨e, faithfulSMul_iff.2 fun τ t => ?_, fun x => ⟨?_, fun t => ?_⟩⟩
  · obtain ⟨j, a⟩ := nat τ
    exact Subtype.ext (a.symm.trans (orderOf_dvd_iff_pow_eq_one.1 (e ▸ (h.triv l j).1 (a ▸ t))))
  · rintro ⟨x, rfl⟩ τ
    obtain ⟨j, a⟩ := nat τ
    rw [Subgroup.smul_def, ← a]
    exact (F'.toAlgebraicClosure m).injective ((l.pow j _).trans (by rw [k]; exact pow_mem h.mem j x))
  refine ⟨⟨F'.toAlgebraicClosure m x, (InfiniteGalois.fixedField_fixingSubgroup _).le fun g => ?_⟩, (F'.toAlgebraicClosure m).injective (k _)⟩
  obtain ⟨j, -, a⟩ := h.gen g g.2
  exact ((s ^ j).symm_apply_eq.1 (a x)).trans ((l.pow j x).symm.trans (congrArg _ (t ⟨σ ^ j, Subgroup.npow_mem_zpowers ..⟩)))

theorem ideles : IsCycMod (up F F' m 1) (nm F F' m) (up F' F' m s) d := by
  obtain ⟨i, k⟩ := h.exists_inc
  obtain ⟨σ, l, o⟩ := h.exists_gen
  obtain ⟨rfl, f⟩ := h.isFixed k l o
  let e := finEquivZPowers (orderOf_pos_iff.1 h.pos)
  have := Fintype.ofEquiv _ e
  rw [k.up, l.up]
  have it (j : ℕ) (x) : ideleMap (gal (F'.StageField m) (σ ^ j)) x = (ideleMap (gal (F'.StageField m) σ))^[j] x := by
    induction j with
    | zero => simp [ideleMap, Units.ext_iff]
    | succ j ih => rw [iterate_succ_apply', ← ih, pow_succ', gal_mul]; exact Units.ext (RingHom.congr_fun (finiteAdeleEmbeddingMap_comp _ _) x.1)
  have r (x) (t : ideleMap (gal (F'.StageField m) σ) x = x) : x.1 ∈ Set.range (finiteAdeleEmbeddingMap i) :=
    (f.af _).2 (e.surjective.forall.2 fun j => congrArg Units.val ((it j x).trans (iterate_fixed t j)))
  refine ⟨Units.map_injective (FieldEmbedding.finiteAdeleEmbeddingMap_injective i), fun x => ⟨fun t => ?_, ?_⟩, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := r x t
    obtain ⟨b, hb⟩ := r x⁻¹ (by rw [map_inv, t])
    exact ⟨.mkOfMulEqOne a b (FieldEmbedding.finiteAdeleEmbeddingMap_injective i (by rw [map_mul, ha, hb, Units.mul_inv, map_one])), Units.ext ha⟩
  · rintro ⟨y, rfl⟩; exact Units.ext ((f.af _).1 ⟨y.1, rfl⟩ ⟨σ, Subgroup.mem_zpowers σ⟩)
  rw [k.isNorm.gal _ f, ← e.prod_comp, Finset.prod_range]
  exact Finset.prod_congr rfl fun j _ => it j x
end IsCyc

theorem torsion_aux {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) [I.IsPrime] {e j : ℕ} (a : (p : R) ∈ I) (b : (p : R) ∉ I ^ (e + 1)) {x : R} (h : x ^ p ^ j = 1) :
    x ^ p ^ e = 1 := by
  have ex (x : R) (n) : ∃ r, x ^ p ^ n - 1 = (x - 1) ^ p ^ n + (x - 1) * p * r :=
    (exists_add_pow_prime_pow_eq hp.out (x - 1) 1 n).imp fun r k => by rw [sub_add_cancel] at k; rw [k]; ring
  have k (n) : x ^ p ^ n - 1 ∈ I ^ (n + 1) := by
    induction n with
    | zero =>
      obtain ⟨r, k⟩ := ex x j
      simpa using ‹I.IsPrime›.mem_of_pow_mem _ ((I.add_mem_iff_left (I.mul_mem_right r (I.mul_mem_left (x - 1) a))).1 (k ▸ (by simp [h] : x ^ p ^ j - 1 ∈ I)))
    | succ n ih =>
      obtain ⟨r, k⟩ := ex (x ^ p ^ n) 1
      rw [pow_add p, pow_mul, k, pow_one]
      exact add_mem (Ideal.pow_le_pow_right (by nlinarith [hp.out.two_le]) (pow_mul I _ p ▸ Ideal.pow_mem_pow ih p)) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ih a))
  induction j with
  | zero => simp [show x = 1 by simpa using h]
  | succ j ih =>
    obtain l | l := le_or_gt (j + 1) e
    · rw [← pow_mul_pow_sub p l, pow_mul, h, one_pow]
    exact ih (by_contra fun n => b (Ideal.pow_le_pow_right l (Ideal.mem_of_dvd _ (sub_one_dvd_natCast_of_pow_eq_one (by rwa [← pow_mul]) n) (k j))))

open WithZero in
theorem torsion_val {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {e j : ℕ} (a : v p < 1) (b : exp (-e : ℤ) ≤ v p) {x : K} (h : x ^ p ^ j = 1) : x ^ p ^ e = 1 := by
  have m (y : v.valuationSubring) : y ∈ IsLocalRing.maximalIdeal _ ↔ v y < 1 := v.mem_maximalIdeal_iff
  have k (n : ℕ) : ∀ y ∈ IsLocalRing.maximalIdeal v.valuationSubring ^ n, v y ≤ exp (-n : ℤ) := by
    induction n with
    | zero => exact fun y _ => y.2
    | succ n ih =>
      refine fun y h => Submodule.mul_induction_on h (fun y a z b => ?_) fun _ _ => v.map_add_le
      rw [Nat.cast_succ, neg_add, exp_add]
      exact (v.map_mul _ _).trans_le (mul_le_mul' (ih y a) ((lt_mul_exp_iff_le exp_ne_zero).1 (by rw [← exp_add, neg_add_cancel, exp_zero]; exact (m z).1 b)))
  exact congrArg Subtype.val (torsion_aux _ (j := j) ((m p).2 a) (fun n => by have := exp_le_exp.1 (b.trans (k _ _ n)); omega)
    (x := ⟨x, (pow_le_one_iff (x := v x) (NeZero.ne (p ^ j))).1 (by rw [← map_pow, h, map_one])⟩) (Subtype.ext h))

variable (F) in
theorem wild_torsion : ∃ c : ℕ, ∀ᶠ m in NatHyperfilter, ∀ y ∈ (part (B := Af (F.StageField m)) (wild p (F.StageField m))).range, ∀ j : ℕ, y ^ p ^ j = 1 → y ^ p ^ c = 1 := by
  refine ⟨F.G.relIndex ⊤, (Z.IsFieldSeq.relIndex (L := ⊤) (G := fun _ => ⊤) (fun s => by simp) (fieldSeq F)).mono fun m k y r j h => idele_ext fun v => ?_⟩
  by_cases w : v ∈ wild p _; swap
  · obtain ⟨y, rfl⟩ := r; simp [w]
  have e : Valued.v (p : v.adicCompletion (F.StageField m)) = v.valuation (F.StageField m) p := by
    rw [← map_natCast (algebraMap (F.StageField m) _)]; exact v.valuedAdicCompletion_eq_valuation' _
  rw [map_pow, map_one]
  refine Units.ext (torsion_val Valued.v (j := j) (e.trans_lt (mem_wild.1 w)) ?_ (by rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one]; rfl))
  obtain ⟨u, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ (F.field m) v
  refine le_trans (WithZero.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 ?_))) (e.trans ((place_mem_wild_iff _ u).1 w |>.subst
    (motive := fun q : ℕ => (pl (F.field m) u).valuation (F.field m) q = _) (valuation_char (F.field m) u))).ge
  rw [show WeilDeligneTheory.LocalInertiaGroup ⊥ u.ideal = _ from inf_eq_left.2 fun g _ => FrobeniusInertiaGalois₂.Gal_bot g, WeilDeligneTheory.LocalInertiaGroup, Subgroup.inf_relIndex_left]
  exact (Subgroup.relIndex_le_of_le_right le_top (k.trans_ne (Subgroup.FiniteIndex.index_ne_zero (H := F.G.subgroupOf _)))).trans k.le

end ArtinAllFields.StageFunctoriality

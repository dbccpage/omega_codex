import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Units
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
open Matrix Ch ArtinAllFields.Cx Lc
open scoped RankOneChains.LatticeCoefficients
variable {p n N q Q : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) (S : Set (Pl K)) (τ : Chr q K)

def tau : GA K 1 →* Multiplicative (ZMod q) := τ.comp ((part S).comp X.cls)

def small : Subgroup (GA K 1) where
  carrier := {u | u ∈ cong 1 K 1 ∧ tau X S τ u = 1 ∧ ∃ k : ℕ, u ^ p ^ k ∈ cong p K 1}
  one_mem' := by simp
  inv_mem' := by simp
  mul_mem' := fun ⟨a, b, k, c⟩ ⟨a', b', k', c'⟩ => ⟨mul_mem a a', by simp [b, b'], k + k', by
    rw [mul_pow, pow_add, pow_mul, pow_mul']; exact mul_mem (pow_mem c _) (pow_mem c' _)⟩

def avoids (ζ : K) : Set (GA K N) := ⋃ v ∈ S, {u | (evG v (X.nat u)).val.charpoly.eval (algebraMap K _ ζ) ≠ 0}

variable {S τ}

theorem good_of {U : Subgroup (GA K N)} (o : IsOpen (U : Set (GA K N))) (le : U ≤ cong 1 K N) (pro : ∀ u ∈ U, ∃ k : ℕ, u ^ p ^ k ∈ cong p K N)
    (av : ∀ u ∈ U, ∀ ζ ∈ (Polynomial.nthRootsFinset p (1 : K)).erase 1, u ∈ avoids X S ζ) :
    Kron.IsTest .univ (U : Set (GA K N)) ∧ ∀ a : GA K N, a • (U : Set (GA K N)) ∈ X.good := by
  have c := isCompact_cong.of_isClosed_subset (U.isClosed_of_isOpen o) le
  refine ⟨⟨c, o, Set.subset_univ _⟩, fun a => ⟨?_, fun γ h n x e => ?_⟩⟩
  · rw [← EpsilonCharacter.comap_cong_one X, show stab X.latAct [a • (U : Set (GA K N))] = (U.comap (MulAut.conj a⁻¹).toMonoidHom).comap X.emb from
      Subgroup.ext fun γ => EpsilonCharacter.mem_stab_coset X]
    let e := (Homeomorph.mulLeft a⁻¹).trans (.mulRight a)
    exact ⟨⟨Subgroup.relIndex_comap_ne_zero _ (EpsilonCharacter.relIndex_ne (o.preimage e.continuous) isCompact_cong)⟩, ⟨Subgroup.relIndex_comap_ne_zero _
      (EpsilonCharacter.relIndex_ne isOpen_cong (e.isCompact_preimage.2 c))⟩⟩
  have nat (γ) : X.nat (a⁻¹ * X.emb γ * a) = (X.nat a)⁻¹ * rat γ * X.nat a := by simp [Side.emb, X.nat_nat]
  obtain ⟨k, hk⟩ := pro _ ((EpsilonCharacter.mem_stab_coset X).1 h)
  rw [show (a⁻¹ * X.emb γ * a) ^ p ^ k = a⁻¹ * X.emb γ ^ p ^ k * a from conj_pow (a := a⁻¹), ← map_pow] at hk
  have fix : (γ ^ p ^ k).val *ᵥ x = x := EpsilonCharacter.mulVec_eq_self_of_pow_mulVec_eq_self (EpsilonCharacter.wild_nonempty p K) X.odd (nat _ ▸ nat_mem_cong X hk) n.succ_ne_zero (by
    rw [pow_right_comm]; exact (MulAction.stabilizer (GeneralLinearOver K N) x).pow_mem e _)
  clear hk
  induction k with
  | zero => simpa using fix
  | succ k ih =>
    refine ih ?_
    have m := (EpsilonCharacter.mem_stab_coset X).1 (pow_mem h (p ^ k))
    rw [pow_succ, pow_mul] at fix
    generalize γ ^ p ^ k = δ at m fix ⊢
    obtain ⟨ζ, hζ⟩ := X.mu
    have f := Polynomial.X_pow_sub_one_eq_prod hp.out.pos hζ
    rw [← Finset.prod_erase_mul _ _ (Polynomial.one_mem_nthRootsFinset hp.out.pos)] at f
    have u := Finset.prod_induction (s := (Polynomial.nthRootsFinset p (1 : K)).erase 1) (fun ζ => Polynomial.X - Polynomial.C ζ)
      (fun f => IsUnit (Polynomial.aeval δ.val f)) (fun _ _ a b => by rw [map_mul]; exact a.mul b) (by simp) fun ζ hζ => by
        obtain ⟨v, -, ne : _ ≠ _⟩ := Set.mem_iUnion₂.1 (av _ m ζ hζ)
        rw [nat, map_mul, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, ← map_mul, mul_inv_cancel_left,
          show (evG v (rat δ)).val = δ.val.map (algebraMap K _) from rfl, charpoly_map, Polynomial.eval_map_apply, map_ne_zero, eval_charpoly] at ne
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, IsUnit.sub_iff, isUnit_iff_isUnit_det]
        exact ne.isUnit
    have := mulVec_injective_of_isUnit u (a₁ := Polynomial.aeval δ.val (Polynomial.X - Polynomial.C (1 : K)) *ᵥ x) (a₂ := 0) (by
      rw [mulVec_mulVec, ← map_mul, ← f]; simpa [sub_mulVec, sub_eq_zero] using fix)
    simpa [sub_mulVec, sub_eq_zero] using this

theorem conj_mem {a c : GA K N} (ha : a ∈ cong 1 K N) (hc : c ∈ cong Q K N) : a * c * a⁻¹ ∈ cong Q K N := by
  obtain ⟨a, -, rfl⟩ := ha
  obtain ⟨c, h, rfl⟩ := hc
  exact ⟨a * c * a⁻¹, (MonoidHom.normal_ker _).conj_mem c h a, by simp only [map_mul, map_inv]⟩

theorem levi_mem {u : GA K 1} (h : u ∈ cong Q K 1) : levi ((1 : GA K n), u) ∈ cong Q K (n + 1) := by
  obtain ⟨u, h, rfl⟩ := h
  exact ⟨levi (1, u), MonoidHom.mem_ker.2 (by simp only [map_levi, map_one, MonoidHom.mem_ker.1 h, Prod.mk_one_one]), by simp only [map_levi, map_one]⟩

def nu (v : Pl K) (a : GA K 1) : ℤ := WithZero.log (ArtinSoluble.Z.K.Ad.val v a.det.val)

theorem exp_nu (v : Pl K) (a : GA K 1) : WithZero.exp (nu v a) = ArtinSoluble.Z.K.Ad.val v a.det.val := WithZero.exp_log (a.det.isUnit.map _).ne_zero

@[simp] theorem nu_mul (v : Pl K) (a b) : nu v (a * b) = nu v a + nu v b :=
  WithZero.exp_injective (by simp only [WithZero.exp_add, exp_nu, map_mul, Units.val_mul])

def nuHom (v : Pl K) : GA K 1 →* Multiplicative ℤ := .mk' (fun a => .ofAdd (nu v a)) (nu_mul v)

@[simp] theorem nu_inv (v : Pl K) (a) : nu v a⁻¹ = -nu v a := (nuHom v).map_inv a
@[simp] theorem nu_zpow (v : Pl K) (a) (k : ℤ) : nu v (a ^ k) = k * nu v a := (nuHom v).map_zpow a k
theorem nu_prod (v : Pl K) (T : Finset (Pl K)) (a : Pl K → GA K 1) : nu v (∏ w ∈ T, a w) = ∑ w ∈ T, nu v (a w) := map_prod (nuHom v) a T

theorem nu_part (v : Pl K) (a) : nu v (part S a) = if v ∈ S then nu v a else 0 := by
  rw [nu, det_part, valuation_part]; split_ifs <;> rfl

theorem part_mem_iff {a : GA K 1} : part S a ∈ cong 1 K 1 ↔ ∀ v ∈ S, nu v a = 0 := by
  refine ⟨fun h v hv => ?_, fun h => ?_⟩
  · exact ((nu_part v a).trans (if_pos hv)).symm.trans (congrArg WithZero.log (isSUnit_det ∅ h v id))
  have k (a : GA K 1) (h : ∀ v, nu v a = 0) (i j) : a.val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v =>
    show ArtinSoluble.Z.K.Ad.val v (a.val i j) ≤ 1 by simpa [h, i.fin_one_eq_zero, j.fin_one_eq_zero] using (exp_nu v a).ge
  exact mem_cong_one.2 ⟨k _ (by simpa [nu_part]), k _ (by simpa [nu_part])⟩

omit hp in
theorem tau_part (a) : tau X S τ (part S a) = tau X S τ a := by simp [tau, cls_part, part_part]

variable (hτ : IsRetr p S τ)
include hτ

theorem exists_section : ∃ ι : Multiplicative (ZMod q) →* GA K 1, ∀ g, tau X S τ (ι g) = g := by
  obtain ⟨σ, e, t⟩ : ∃ σ : GA K 1, σ ^ q = 1 ∧ tau X S τ σ = .ofAdd 1 :=
    let ⟨σ, e, t⟩ := hτ.root
    ⟨X.emb (GeneralLinearGroup.scalar _ σ), by rw [← map_pow, ← map_pow, e, map_one, map_one], by simpa [tau, X.cls_emb] using t⟩
  refine ⟨(ZMod.lift q ⟨zmultiplesHom _ (Additive.ofMul σ), (zpow_natCast σ q).trans e⟩).toMultiplicativeLeft,
    Multiplicative.forall.2 (ZMod.intCast_surjective.forall.2 fun k => ?_)⟩
  refine (congrArg (fun x => tau X S τ (Additive.toMul x)) (ZMod.lift_coe ..)).trans ?_
  simp [t, ← ofAdd_zsmul]

theorem exists_unif (v : Pl K) : ∃ g, tau X S τ g = 1 ∧ ∀ w, nu w g = if w = v then 1 else 0 := by
  have := RankOneChains.neZero hτ
  obtain ⟨ι, h⟩ := exists_section X hτ
  obtain ⟨g, e⟩ : ∃ g : GA K 1, g.det = unif v := ⟨Cx.diag fun _ => unif v, by simp [det_diag]⟩
  refine ⟨g⁻¹ * ι (tau X S τ g), by simp [h], fun w => ?_⟩
  rw [nu_mul, show nu w (ι _) = 0 from (((nuHom w).comp ι).isOfFinOrder (isOfFinOrder_of_finite _)).eq_one', nu_inv, nu, e, valuation_unif]
  split_ifs <;> rfl

theorem isOpen_small : IsOpen (small X S τ : Set (GA K 1)) :=
  Subgroup.isOpen_mono (H₁ := cong p K 1 ⊓ (tau X S τ).ker) (fun _ h => ⟨cong_anti (one_dvd p) h.1, h.2, 0, by simpa using h.1⟩)
    (isOpen_cong.inter ((hτ.smooth.comp_continuous (continuous_cls X)).isOpen_fiber 1))

theorem isSm_univ_small : IsLastVectorLevel X S (univ R τ) (small X S τ) := by
  refine ⟨isOpen_small X hτ, fun _ h => h.1, ?_, fun u h => (congrArg (MonoidAlgebra.of R _) h.2.1).trans (map_one _)⟩
  rintro _ ⟨u, h, rfl⟩
  exact ⟨part_mem_cong _ (cong_anti (one_dvd p) h), by simp [tau, cls_part, part_part], 0, by simpa using part_mem_cong _ h⟩

theorem small_avoids (u) (h : u ∈ small X S τ) (ζ) (hζ : ζ ∈ (Polynomial.nthRootsFinset p (1 : K)).erase 1) : u ∈ avoids X S ζ := by
  rw [Finset.mem_erase, Polynomial.mem_nthRootsFinset hp.out.pos] at hζ
  obtain ⟨ζ, rfl⟩ := IsUnit.of_pow_eq_one hζ.2 hp.out.ne_zero
  by_contra all
  refine hζ.1 (congrArg Units.val (RankOneChains.eq_one_of_pow hτ (x := ζ) ((congrArg τ (idele_ext fun v => ?_)).trans h.2.1) (Units.ext hζ.2)))
  simp only [MonoidHom.comp_apply, evalUnits_part]
  refine if_ctx_congr .rfl (fun hv => Units.ext ?_) fun _ => rfl
  have := not_not.1 fun ne => all (Set.mem_iUnion₂.2 ⟨v, hv, ne⟩)
  rw [eval_charpoly, det_fin_one] at this
  exact (sub_eq_zero.1 this).trans (congrArg (ev v) (det_fin_one (X.nat u).val).symm)

theorem good_small : Kron.IsTest .univ (small X S τ : Set (GA K 1)) ∧ ∀ a : GA K 1, a • (small X S τ : Set (GA K 1)) ∈ X.good :=
  good_of X (isOpen_small X hτ) (fun _ h => h.1) (fun _ h => h.2.2) (small_avoids X hτ)

theorem exists_big (n : ℕ) (lv : IsLev p S) : ∃ U, (big n X S (small X S τ)).V ≤ U ∧ Kron.IsTest .univ (U : Set (GA K (n + 1))) ∧
    ∀ a : GA K (n + 1), a • (U : Set (GA K (n + 1))) ∈ X.good := by
  let A : Subgroup (GA K (n + 1)) := (small X S τ).map (levi.comp (.inr _ _))
  have le : A ≤ cong 1 K (n + 1) := Subgroup.map_le_iff_le_comap.2 fun _ h => levi_mem h.1
  obtain ⟨V, hV, sub⟩ := compact_open_separated_mul_right (K := (A : Set (GA K (n + 1))))
    (U := ⋂ ζ ∈ (Polynomial.nthRootsFinset p (1 : K)).erase 1, avoids X S ζ)
    ((good_small X hτ).1.compact.image (continuous_levi.comp (.prodMk_right 1)))
    (isOpen_biInter_finset fun ζ _ => isOpen_biUnion fun v _ => isOpen_ne_fun (by
      simp only [eval_charpoly]
      exact (continuous_const.sub (Units.continuous_val.comp ((continuous_evalGL v).comp (continuous_nat X)))).matrix_det) continuous_const) (by
      rintro _ ⟨u, h, rfl⟩
      refine Set.mem_iInter₂.2 fun ζ hζ => ?_
      obtain ⟨v, hv, ne⟩ := Set.mem_iUnion₂.1 (small_avoids X hτ u h ζ hζ)
      refine Set.mem_iUnion₂.2 ⟨v, hv, ?_⟩
      have e (u : GL (Fin 1) (v.adicCompletion K)) : (levi ((1 : GL (Fin n) _), u)).val.charpoly = _ :=
        (charpoly_reindex finSumFinEquiv _).trans (charpoly_fromBlocks_zero₂₁ (1 : Matrix (Fin n) (Fin n) _) 0 u.val)
      simp only [Set.mem_setOf, MonoidHom.comp_apply, MonoidHom.inr_apply, nat_levi, evalGL_levi, map_one, e, charpoly_one, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 ((map_ne_one_iff _ (RingHom.injective _)).2 (Finset.ne_of_mem_erase hζ)))) ne)
  obtain ⟨Q, ne, hQ⟩ := hasBasis_cong.mem_iff.1 (Filter.inter_mem hV (isOpen_cong.mem_nhds (cong p K (n + 1)).one_mem))
  have : NeZero Q := ⟨ne⟩
  let U := cong 1 K (n + 1) ⊓ ((A ⊔ cong Q K (n + 1)).map (part S)).comap (part S)
  have low : A ⊔ cong Q K (n + 1) ≤ U := le_inf (sup_le le (cong_anti (one_dvd Q))) (Subgroup.le_comap_map _ _)
  have dec := Subgroup.coe_mul_of_left_le_normalizer_right A (cong Q K (n + 1)) fun a ha c =>
    ⟨conj_mem (le ha), fun h => by simpa [mul_assoc] using conj_mem (inv_mem (le ha)) h⟩
  refine ⟨U, sup_le (le_sup_left.trans low) ?_, good_of X (S := S) (Subgroup.isOpen_mono (le_sup_right.trans low) isOpen_cong) inf_le_left ?_ ?_⟩
  · rintro _ ⟨u, h, rfl⟩
    exact ⟨part_mem_cong _ (cong_anti (one_dvd p) h), 1, one_mem _, by simp [part_part]⟩
  · rintro g ⟨m, x, hx, e⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := dec.le hx
    have key (k : ℕ) : (a * c) ^ k * (a ^ k)⁻¹ ∈ cong p K (n + 1) := by
      induction k with
      | zero => simp
      | succ k ih => simpa only [pow_succ', _root_.mul_inv_rev, mul_assoc] using conj_mem (le ha) (mul_mem (hQ hc).2 ih)
    obtain ⟨u, ⟨-, -, k, hk⟩, rfl⟩ := ha
    refine ⟨k, ?_⟩
    rw [← part_mul_compl S (g ^ _), map_pow, ← e, ← map_pow]
    exact mul_mem (part_mem_cong _ ((mul_mem_cancel_right (inv_mem (by rw [← map_pow]; exact levi_mem hk))).1 (key _)))
      (part_mem_cong_of_tame (fun v a b => a (lv.wild b)) (pow_mem m _))
  · rintro g ⟨-, x, hx, e⟩ ζ hζ
    obtain ⟨v, hv, ne⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter₂.1 (sub (Set.mul_subset_mul_left (fun _ h => (hQ h).1) (dec.le hx))) ζ hζ)
    replace e : evG v x = evG v g := by simpa [hv] using congrArg (evG v) e
    exact Set.mem_iUnion₂.2 ⟨v, hv, by simpa only [Set.mem_setOf, evalGL_nat, e] using ne⟩

end ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus

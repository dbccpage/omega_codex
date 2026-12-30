import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.CocycleCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.NeatLevelAdelicPowers
open Topology Filter ArtinAllFields.Cx
open scoped ArtinAllFields.EF.Sh.Meta.MetaplecticWeights

variable {K : Type} [Field K] [NumberField K]

theorem exists_pow_nhds {T : Set (Pl K)} (fin : T.Finite) {Q : ℕ} (hQ : Q ≠ 0) :
    ∃ N ∈ 𝓝 (1 : (Af K)ˣ), ∀ x ∈ N, ∃ s : (Af K)ˣ, part T x = s ^ Q := by
  have pos : ∀ v : Pl K, 0 < ‖(Q : v.adicCompletion K)‖ ^ 2 := fun v => by
    have : (Q : v.adicCompletion K) ≠ 0 := by
      rw [← map_natCast (algebraMap K (v.adicCompletion K))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hQ)
    positivity
  refine ⟨{x | ∀ v ∈ T, ‖ArtinSoluble.Z.K.Ad.ev v x.val - 1‖ < ‖(Q : v.adicCompletion K)‖ ^ 2}, ?_, fun x hx => ?_⟩
  · refine (Filter.eventually_all_finite fin).2 fun v _ => ?_
    have c : Continuous fun x : (Af K)ˣ => ‖ArtinSoluble.Z.K.Ad.ev v x.val - 1‖ :=
      (((ArtinSoluble.Z.K.Ad.continuous_ev v).comp Units.continuous_val).sub continuous_const).norm
    exact c.continuousAt.eventually_lt continuousAt_const (by simpa using pos v)
  · have root : ∀ v ∈ T, ∃ y : (v.adicCompletion K)ˣ, y ^ Q = Units.map (ArtinSoluble.Z.K.Ad.ev v).toMonoidHom x := fun v hv => by
      obtain ⟨y, hy, -⟩ := ArtinAllFields.EF.Sh.Meta.MetaplecticWeights.exists_root (F := v.adicCompletion K) (R := v.adicCompletion K)
        (u := Units.map (ArtinSoluble.Z.K.Ad.ev v).toMonoidHom x) (t := 1) (by simpa using hx v hv) (Commute.one_left _)
      exact ⟨y, hy⟩
    let y : ∀ v : Pl K, (v.adicCompletion K)ˣ := fun v => if h : v ∈ T then Classical.choose (root v h) else 1
    obtain ⟨F, -, hF⟩ := ArtinAllFields.Cx.Tr.exists_extend fin (Z := Unit) (fun _ v => (y v : v.adicCompletion K)) (fun v => continuous_const)
      (fun _ v hv => by simp [y, hv])
    obtain ⟨G, -, hG⟩ := ArtinAllFields.Cx.Tr.exists_extend fin (Z := Unit) (fun _ v => ((y v)⁻¹ : (v.adicCompletion K)ˣ).val)
      (fun v => continuous_const) (fun _ v hv => by simp [y, hv])
    let s : (Af K)ˣ := ⟨F (), G (), ArtinSoluble.Z.K.Ad.ev_ext fun v => by simp [hF, hG], ArtinSoluble.Z.K.Ad.ev_ext fun v => by simp [hF, hG]⟩
    refine ⟨s, Units.ext (ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_)⟩
    change ArtinSoluble.Z.K.Ad.ev v (mix T (x, 1)).val = _
    rw [val_mix]
    by_cases hv : v ∈ T
    · have := Classical.choose_spec (root v hv)
      have e := congrArg Units.val this
      simp [ArtinSoluble.Z.K.Ad.ev_idem, hv, s, hF, y] at e ⊢
      rw [e]
    · simp [ArtinSoluble.Z.K.Ad.ev_idem, hv, s, hF, y]

section core
variable {M : ℕ} {T : Set (Pl K)}

theorem exists_core {J J₀ : Subgroup (GA K M)} (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (h₀ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J₀) (m : ℕ) [NeZero m] :
    ∃ 𝕂 : Subgroup (GA K M), ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T 𝕂 ∧ 𝕂 ≤ cong m K M ∧ 𝕂 ≤ J₀ ∧ 𝕂 ≤ J ∧ ∀ j ∈ J, ∀ k ∈ 𝕂, j * k * j⁻¹ ∈ 𝕂 := by
  let A : Subgroup (GA K M) := J ⊓ J₀ ⊓ cong m K M
  let 𝕂 : Subgroup (GA K M) :=
    { carrier := {k | ∀ j ∈ J, j⁻¹ * k * j ∈ A}
      one_mem' := fun j _ => by simp [A.one_mem]
      mul_mem' := fun {a b} ha hb j hj => by
        have := A.mul_mem (ha j hj) (hb j hj)
        simpa [mul_assoc] using this
      inv_mem' := fun {a} ha j hj => by
        have := A.inv_mem (ha j hj)
        simpa [mul_assoc] using this }
  have mem𝕂 : ∀ k, k ∈ 𝕂 ↔ ∀ j ∈ J, j⁻¹ * k * j ∈ A := fun _ => Iff.rfl
  have leA : 𝕂 ≤ A := fun k hk => by simpa using hk 1 J.one_mem
  have leJ : 𝕂 ≤ J := fun k hk => (leA hk).1.1
  have cpart : Continuous (part (K := K) (B := Matrix (Fin M) (Fin M) (Af K)) T) := Lc.continuous_part _
  have oA : IsOpen (part T ⁻¹' (A : Set (GA K M))) :=
    (hJ.isOpen.inter h₀.isOpen).inter (Lc.isOpen_cong.preimage cpart)
  obtain ⟨t, ht⟩ := hJ.compact.elim_finite_subcover (fun j : J => (fun g => (j : GA K M)⁻¹ * g) ⁻¹' (part T ⁻¹' (A : Set (GA K M))))
    (fun j => oA.preimage (continuous_const.mul continuous_id)) (fun g hg => Set.mem_iUnion.2 ⟨⟨g, hg⟩, by
      simp only [Set.mem_preimage, inv_mul_cancel, map_one]; exact A.one_mem⟩)
  have cov : ∀ j ∈ J, ∃ i ∈ t, ((i : GA K M)⁻¹ * j) ∈ A := fun j hj => by
    obtain ⟨i, hi, hji⟩ := Set.mem_iUnion₂.1 (ht hj)
    refine ⟨i, hi, ?_⟩
    have : part T ((i : GA K M)⁻¹ * j) = (i : GA K M)⁻¹ * j := hJ.at_ _ (J.mul_mem (J.inv_mem i.2) hj)
    simpa [this] using hji
  refine ⟨𝕂, ⟨?_, ?_, fun k hk => hJ.at_ k (leJ hk)⟩, fun k hk => (leA hk).2, fun k hk => (leA hk).1.2, leJ,
    fun j hj k hk j' hj' => ?_⟩
  · refine hJ.compact.of_isClosed_subset ?_ leJ
    have cA : IsClosed (A : Set (GA K M)) :=
      (hJ.compact.isClosed.inter h₀.compact.isClosed).inter (Subgroup.isClosed_of_isOpen _ Lc.isOpen_cong)
    have : (𝕂 : Set (GA K M)) = ⋂ j ∈ (J : Set (GA K M)), (fun k => j⁻¹ * k * j) ⁻¹' (A : Set (GA K M)) := by
      ext k; simp [mem𝕂]
    rw [this]
    exact isClosed_biInter fun j _ => cA.preimage (by fun_prop)
  · have : part T ⁻¹' (𝕂 : Set (GA K M)) = ⋂ i ∈ t, (fun g => (i : GA K M)⁻¹ * g * i) ⁻¹' (part T ⁻¹' (A : Set (GA K M))) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_iInter, SetLike.mem_coe]
      constructor
      · intro hg i _
        have := hg i i.2
        rwa [map_mul, map_mul, map_inv, hJ.at_ _ i.2]
      · intro hg j hj
        obtain ⟨i, hi, hij⟩ := cov j hj
        have h1 := hg i hi
        rw [map_mul, map_mul, map_inv, hJ.at_ _ i.2] at h1
        have : j⁻¹ * part T g * j = ((i : GA K M)⁻¹ * j)⁻¹ * ((i : GA K M)⁻¹ * part T g * i) * ((i : GA K M)⁻¹ * j) := by group
        rw [this]
        exact A.mul_mem (A.mul_mem (A.inv_mem hij) h1) hij
    rw [this]
    exact isOpen_biInter_finset fun i _ => oA.preimage (by fun_prop)
  · have : j'⁻¹ * (j * k * j⁻¹) * j' = (j⁻¹ * j')⁻¹ * k * (j⁻¹ * j') := by group
    rw [this]
    exact hk _ (J.mul_mem (J.inv_mem hj) hj')

end core

section roots
variable {p : ℕ} [hp : Fact p.Prime]

theorem val_le_one_of_pow {v : Pl K} {ζ : v.adicCompletion K} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    Valued.v ζ ≤ 1 := by
  by_contra hc
  push Not at hc
  have : (1 : WithZero (Multiplicative ℤ)) < Valued.v ζ ^ n := one_lt_pow₀ hc hn
  rw [← map_pow, h, map_one] at this
  exact lt_irrefl _ this

theorem val_one_sub_pow_le {v : Pl K} {ζ : v.adicCompletion K} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) (i : ℕ) :
    Valued.v (1 - ζ ^ i) ≤ Valued.v (1 - ζ) := by
  have h1 := val_le_one_of_pow hn h
  have e : 1 - ζ ^ i = (∑ j ∈ Finset.range i, ζ ^ j) * (1 - ζ) := by
    have := geom_sum_mul ζ i
    linear_combination this
  rw [e, map_mul]
  refine mul_le_of_le_one_left' (Valuation.map_sum_le _ fun j _ => ?_)
  rw [map_pow]; exact pow_le_one' h1 j

theorem val_prim_eq {v : Pl K} {ζ μ : v.adicCompletion K} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (hμ : IsPrimitiveRoot μ n) : Valued.v (1 - μ) = Valued.v (1 - ζ) := by
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨i', -, hi'⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  refine le_antisymm ?_ ?_
  · rw [← hi]; exact val_one_sub_pow_le (NeZero.ne n) hζ.pow_eq_one i
  · rw [← hi']; exact val_one_sub_pow_le (NeZero.ne n) hμ.pow_eq_one i'

theorem exists_bound (v : Pl K) (hv : v ∈ wild p K) : ∃ E : ℕ, ∀ (k : ℕ) (ζ : v.adicCompletion K),
    IsPrimitiveRoot ζ (p ^ (k + 1)) → (p ^ (k + 1)).totient ≤ E := by
  have hpv : Valued.v (algebraMap K (v.adicCompletion K) (p : K)) < 1 := by
    have := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v (p : NumberField.RingOfIntegers K)).2 hv
    rw [ArtinAllFields.EF.Sh.Meta.Tm.val_alg]
    simpa using this
  have hp0 : Valued.v (algebraMap K (v.adicCompletion K) (p : K)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero (algebraMap K (v.adicCompletion K))).2 (by exact_mod_cast hp.out.ne_zero)
  refine ⟨(-(WithZero.log (Valued.v (algebraMap K (v.adicCompletion K) (p : K))))).toNat, fun k ζ hζ => ?_⟩
  set n := p ^ (k + 1)
  have : NeZero n := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have prod : ∏ μ ∈ primitiveRoots n (v.adicCompletion K), (1 - μ) = (p : v.adicCompletion K) := by
    have := Polynomial.eval_one_cyclotomic_prime_pow (R := v.adicCompletion K) (p := p) k
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod] at this
    simpa using this
  have pv : Valued.v (algebraMap K (v.adicCompletion K) (p : K)) = Valued.v (1 - ζ) ^ n.totient := by
    have e1 : (algebraMap K (v.adicCompletion K) (p : K)) = (p : v.adicCompletion K) := map_natCast _ p
    rw [e1, ← prod, map_prod, Finset.prod_congr rfl fun μ hμ => val_prim_eq hζ ((mem_primitiveRoots (NeZero.pos n)).1 hμ),
      Finset.prod_const, hζ.card_primitiveRoots]
  set x := Valued.v (1 - ζ)
  have x0 : x ≠ 0 := fun h => hp0 (by rw [pv, h, zero_pow (Nat.totient_pos.2 (NeZero.pos n)).ne'])
  have x1 : x < 1 := by
    have xle : x ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le (by simp) (val_le_one_of_pow (NeZero.ne n) hζ.pow_eq_one))
    refine lt_of_le_of_ne xle fun h => ?_
    rw [h, one_pow] at pv
    exact (ne_of_lt hpv) pv
  have lx : WithZero.log x ≤ -1 := by
    have := x1
    rw [← WithZero.exp_log x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    omega
  have key : WithZero.log (Valued.v (algebraMap K (v.adicCompletion K) (p : K))) = n.totient • WithZero.log x := by
    rw [pv, ← WithZero.exp_log x0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  rw [key]
  have : (n.totient : ℤ) • WithZero.log x ≤ (n.totient : ℤ) • (-1) := smul_le_smul_of_nonneg_left lx (by positivity)
  simp only [nsmul_eq_mul, smul_eq_mul] at this ⊢
  omega

theorem exists_Q : ∃ Q : ℕ, (∃ e, Q = p ^ (e + 1)) ∧
    ∀ v ∈ wild p K, ∀ a : v.adicCompletion K, (a ^ Q) ^ p = 1 → a ^ Q = 1 := by
  have fin : (wild p K : Set (Pl K)).Finite := by
    have ne : Ideal.span {(p : NumberField.RingOfIntegers K)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hp.out.ne_zero
    refine (Ideal.finite_factors ne).subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.2 hv
  choose! E hE using fun v (hv : v ∈ wild p K) => exists_bound v hv
  let e := fin.toFinset.sup E
  refine ⟨p ^ (e + 1), ⟨e, rfl⟩, fun v hv a ha => ?_⟩
  by_contra hne
  have ord : orderOf a = p ^ (e + 1 + 1) := orderOf_eq_prime_pow hne (by rw [pow_succ, pow_mul]; exact ha)
  have b := hE v hv (e + 1) a (ord ▸ IsPrimitiveRoot.orderOf a)
  have le : E v ≤ e := Finset.le_sup (f := E) (fin.mem_toFinset.2 hv)
  rw [Nat.totient_prime_pow hp.out (by omega)] at b
  have : e < p ^ (e + 1) := Nat.lt_pow_self hp.out.one_lt |>.trans_le' (by omega)
  have h2 : p ^ (e + 1) ≤ p ^ (e + 1 + 1 - 1) * (p - 1) := by
    simp only [Nat.add_sub_cancel]; exact Nat.le_mul_of_pos_right _ (by have := hp.out.two_le; omega)
  omega

end roots

end ArtinAllFieldsProofs.NeatLevelAdelicPowers

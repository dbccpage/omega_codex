import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaOperatorConstruction
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open AdelicRules Tm
open Loc (ext0)
open Z.K.Ad (integralFiniteAdeles₈ val)
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [NumberField k] {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {N : ℕ}
  {R : Type} [CommRing R] {𝔠 : Cut p} {S T : Set (RamanujanSelberg.Pl K)} {φ : AdelicMatrix K N → R} {f : (FiniteAdeles₈ K)ˣ → R} {x y : AdelicMatrix K N}

def rat : Matrix (Fin N) (Fin N) K →+* AdelicMatrix K N := (algebraMap K (FiniteAdeles₈ K)).mapMatrix

theorem tube {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D] {C : Set B} (c : IsCompact C) {g : A × B → D}
    (hg : Continuous g) {a : A} {U : Set D} (h : ∀ b ∈ C, U ∈ 𝓝 (g (a, b))) : ∀ᶠ v in 𝓝 a, ∀ b ∈ C, g (v, b) ∈ U :=
  c.eventually_forall_of_forall_eventually fun b m => hg.tendsto _ (h b m)

theorem absorb {C U : Set (AdelicMatrix K N)} (c : IsCompact C) (h : U ∈ 𝓝 0) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ C, n • x ∈ U := by
  obtain ⟨n, h⟩ := (Z.K.Ad.tendsto_factorial.eventually (tube (a := (0 : FiniteAdeles₈ K)) (U := U) c continuous_smul (by simp [h]))).exists
  exact ⟨_, n.factorial_ne_zero, by simpa only [Nat.cast_smul_eq_nsmul] using h⟩

open Classical in
theorem val_ind (w) : val w (ind S) = if w ∈ S then 1 else 0 := by
  show Valued.v (ev w _) = _
  rw [ev_ind]; split_ifs <;> simp

theorem val_nat {w : RamanujanSelberg.Pl K} {m : ℕ} (h : (m : 𝓞 K) ∉ w.asIdeal) : val w m = 1 := by
  rw [Z.K.Ad.val_nat, ← map_natCast (algebraMap (𝓞 K) K), w.valuation_eq_one_iff_notMem]; exact h

variable (K N) in
theorem exists_std : ∃ L : AddSubgroup (Matrix (Fin N) (Fin N) K), IsLattice L ∧ ∀ l, l ∈ L ↔ ∀ i j w, val w (rat l i j) ≤ 1 := by
  have : AddGroup.FG (Matrix (Fin N) (Fin N) (𝓞 K)) := Module.Finite.iff_addGroup_fg.1 inferInstance
  let L := ((algebraMap (𝓞 K) K).mapMatrix (m := Fin N)).toAddMonoidHom.range
  have mem (l) : l ∈ L ↔ ∀ i j, rat l i j ∈ integralFiniteAdeles₈ K := ⟨by rintro ⟨l, rfl⟩ i j; exact Z.K.Ad.alg_mem _, fun h => by
    choose a e using fun i j => Z.K.Ad.of_alg_mem (h i j)
    exact ⟨a, Matrix.ext e⟩⟩
  refine ⟨L, ⟨(AddGroup.fg_iff_addSubgroup_fg _).1 inferInstance, fun l => ?_⟩, mem⟩
  obtain ⟨n, n0, h⟩ := absorb (isCompact_singleton (x := rat l)) (Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix.mem_nhds fun _ _ => (integralFiniteAdeles₈ K).zero_mem)
  exact ⟨n, n0, (mem _).2 (by rw [map_nsmul]; exact h _ rfl)⟩

theorem exists_nsmul (F V : Type) [Field F] [CharZero F] [AddCommGroup V] [Module F V] {n : ℕ} (h : n ≠ 0) : ∃ e : V ≃+ V, ∀ x, e x = n • x :=
  ⟨(LinearEquiv.smulOfNeZero F V n (mod_cast h)).toAddEquiv, Nat.cast_smul_eq_nsmul F n⟩

theorem small {U : Set (AdelicMatrix K N)} (h : U ∈ 𝓝 0) {m : ℕ} (hS : ∀ w ∈ S, (m : 𝓞 K) ∉ w.asIdeal) :
    ∃ L, IsLattice L ∧ ∀ a ∈ away m L, ind S • rat a ∈ U := by
  obtain ⟨L, lat, mem⟩ := exists_std K N
  obtain ⟨n, n0, h⟩ := absorb Z.K.Ad.isCompact_integral_finiteAdeles.matrix h
  obtain ⟨e, he⟩ := exists_nsmul K (Matrix (Fin N) (Fin N) K) n0
  refine ⟨_, lat_comap lat e.symm, e.surjective.forall.2 fun a ha => ?_⟩
  obtain ⟨r, hr⟩ : a ∈ away m L := by simpa using away_comap.1 ha
  rw [he, map_nsmul, smul_comm]
  refine h _ fun i j w => ?_
  have := (mem _).1 hr i j w
  rw [map_nsmul, Matrix.smul_apply] at this
  by_cases hw : w ∈ S
  exacts [by simpa [val_ind, hw, val_nat (hS w hw)] using this, by simp [val_ind, hw]]

variable (p) in
theorem large {C : Set (AdelicMatrix K N)} (c : IsCompact C) : ∃ L, IsLattice L ∧ ∀ a, ind (tame p K) • rat a ∈ C → a ∈ away p L := by
  obtain ⟨L, lat, mem⟩ := exists_std K N
  obtain ⟨n, n0, h⟩ := absorb c (Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix.mem_nhds fun _ _ => (integralFiniteAdeles₈ K).zero_mem)
  obtain ⟨e, he⟩ := exists_nsmul K (Matrix (Fin N) (Fin N) K) n0
  refine ⟨_, lat_comap lat e, fun a ha => away_comap.2 ?_⟩
  have h := h _ ha
  rw [smul_comm, ← map_nsmul, ← he] at h
  obtain ⟨d, d0, hd⟩ := lat.full (e a)
  obtain ⟨r, d, cop, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.out.ne_one
  refine ⟨r, (mem _).2 fun i j w => ?_⟩
  have := (mem _).1 hd i j w
  rw [map_nsmul, Matrix.smul_apply] at this ⊢
  by_cases hw : w ∈ tame p K
  · simpa [val_ind, hw, val_nat hw] using h i j w
  · simpa [val_nat (Ideal.IsPrime.notMem_of_isCoprime_of_mem (hp.out.coprime_iff_not_dvd.2 cop).cast (not_not.1 hw))] using this

theorem mem_line {r : Fin N → FiniteAdeles₈ K} : x ∈ Submodule.span K (.range fun y : Fin N → FiniteAdeles₈ K => vecMulVec y r) ↔ ∃ y, vecMulVec y r = x :=
  SetLike.ext_iff.1 (LinearMap.range (⟨⟨(vecMulVec · r), fun _ _ => add_vecMulVec _ _ _⟩, fun _ _ => smul_vecMulVec _ _ _⟩ :
    (Fin N → FiniteAdeles₈ K) →ₗ[K] AdelicMatrix K N)).span_eq x

theorem proj_indicator_smul_of_subset (h : S ⊆ T) (x : AdelicMatrix K N) : pr S (ind T • x) = pr S x := by
  rw [adelicProj_apply, adelicProj_apply, smul_sub, smul_sub, smul_smul, ind_mul, Set.inter_eq_left.2 h]

theorem tendsto_part (h : S.Finite) : Tendsto (part S) (comap Units.val (𝓝 (1 : FiniteAdeles₈ K))) (𝓝 1) := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact tendsto_const_nhds.congr fun _ => (part_empty _).symm
  | @insert w S hw _ ih =>
    have e (u : (FiniteAdeles₈ K)ˣ) : idele w (u.map (ev w).toMonoidHom) = part {w} u := Units.ext <| ev_ext fun v => by
      obtain rfl | h := eq_or_ne v w
      exacts [by simp, by simp [ev_idele_ne h, h]]
    have := ((continuous_idele w).tendsto (Units.map (ev w).toMonoidHom 1)).comp (f := Units.map (ev w).toMonoidHom)
      (Units.isEmbedding_val₀.tendsto_nhds_iff.2 (((continuous_ev w).tendsto 1).comp (tendsto_comap (f := Units.val))))
    have := (this.congr e).mul ih
    rw [e, map_one, one_mul] at this
    exact this.congr fun u => (part_union (Set.disjoint_singleton_left.2 hw) u).symm

variable (S) in
def dS (x : AdelicMatrix K N) : (FiniteAdeles₈ K)ˣ := Function.invFun Units.val (pr S x).det

variable (S f φ) in
def tw (c : (FiniteAdeles₈ K)ˣ) (x : AdelicMatrix K N) : R := ext0 (fun y : FiniteAdelicGeneralLinear₂ K N => f (c / y.det)) (pr S x) * φ x

theorem val_det_eq_proj_det (h : IsUnit (pr S x)) : (dS S x).val = pr S x.det := (Function.invFun_eq (h.map detMonoidHom)).trans (det_proj x)

theorem tw_eq (h : ∀ x, φ x ≠ 0 → IsUnit (pr S x)) (c x) : tw S φ f c x = f (c / dS S x) * φ x := by
  by_cases e : φ x = 0
  · simp [tw, e]
  obtain ⟨u, hu⟩ := h x e
  rw [tw, ← hu, ext0, Units.val_injective.extend_apply, show dS S x = GeneralLinearGroup.det u from Units.ext (by
    rw [val_det_eq_proj_det ⟨u, hu⟩, ← det_proj, ← hu]; rfl)]

variable (h : IsReg 𝔠 S φ)
include h

theorem apply_tame_indicator_smul (x) : φ (ind (tame p K) • x) = φ x := by rw [← h.off_p, proj_indicator_smul_of_subset le_rfl, h.off_p]

theorem exists_supp : ∃ C, IsCompact C ∧ (∀ x ∈ C, φ x ≠ 0) ∧ ∀ x, φ x ≠ 0 → ind (tame p K) • x ∈ C := by
  obtain ⟨C, c, m⟩ := h.compact
  refine ⟨_, (c.image (continuous_const_smul (ind (tame p K)))).diff (h.smooth.isOpen_fiber 0), fun _ => And.right,
    fun x n => ⟨⟨_, m x n, ?_⟩, (apply_tame_indicator_smul h x).trans_ne n⟩⟩
  simp only [adelicProj_apply, smul_add, smul_sub, smul_smul, ind_mul_self, sub_add_cancel]

theorem per_nhds : ∀ᶠ v in 𝓝 0, v ∈ per φ := by
  obtain ⟨C, c, -, m⟩ := exists_supp h
  have : ∀ᶠ v in 𝓝 0, ∀ x ∈ C, φ (x + v) - φ x = 0 := c.eventually_forall_of_forall_eventually fun x _ =>
    (((h.smooth.comp_continuous (continuous_snd.add continuous_fst)).sub (h.smooth.comp_continuous continuous_snd)).isOpen_fiber 0).mem_nhds
      (by simp)
  have : ∀ᶠ v in 𝓝 0, ∀ x, φ x ≠ 0 → φ (x + v) = φ x := this.mono fun v e x n => by
    have := e _ (m x n)
    rwa [sub_eq_zero, apply_tame_indicator_smul h, ← h.off_p, adelicProj_add, proj_indicator_smul_of_subset le_rfl, ← adelicProj_add, h.off_p] at this
  filter_upwards [this, (continuous_neg.tendsto' 0 0 neg_zero).eventually this] with v a b x
  have b := b (x + v)
  rw [add_neg_cancel_right] at b
  by_contra n
  exact n ((not_imp_comm.1 b (Ne.symm n)).trans (not_imp_comm.1 (a x) n).symm)

theorem miss {U : Submodule k (Matrix (Fin N) (Fin N) K)} (hU : ∀ l ∈ U, l.det = 0) : Miss 𝔠.d U (φ ∘ rat) := by
  obtain ⟨C, c, ne, m⟩ := exists_supp h
  obtain ⟨q, hq, d⟩ := h.supp
  obtain ⟨L, lat, s⟩ := small (S := {q}) (m := 𝔠.d) (tube (a := 0) (U := {0}ᶜ) (g := fun z : AdelicMatrix K N × AdelicMatrix K N => ((z.2 - z.1).map (ev q)).det) c
    ((continuous_snd.sub continuous_fst).matrix_map (continuous_ev q)).matrix_det fun x hx => by
      simpa [hq] using (((h.unit x (ne x hx)).map (ev q).mapMatrix).map detMonoidHom).ne_zero) (by simpa)
  refine ⟨L, lat, fun u hu a ha => not_not.1 fun n => s a ha _ (m _ n) ?_⟩
  have := ((ev q).comp (algebraMap K _)).map_det u
  rw [hU u hu, map_zero] at this
  exact (congrArg det (Matrix.ext fun i j => by simp [rat, h.sub hq])).trans this.symm

theorem kill {U : Submodule k (Matrix (Fin N) (Fin N) K)} (hU : ∀ l ∈ U, ∀ g, g * l ∈ U) (ne : U ≠ ⊥) : Kill 𝔠.c U (φ ∘ rat) := by
  obtain ⟨l, hl, l0⟩ := U.ne_bot_iff.1 ne
  obtain ⟨i, j, l0⟩ : ∃ i j, l i j ≠ 0 := by by_contra! e; exact l0 (Matrix.ext e)
  obtain ⟨q, -, fr⟩ := h.freq
  obtain ⟨I, _, v, r, card, mem, sum⟩ := kill_iff.1 <| fr (rat l i) fun e =>
    (map_ne_zero ((ev q).comp (algebraMap K _))).2 l0 (by simpa [rat] using congrArg (fun r => ev q (r j)) e)
  have (n : I) : ∃ w ∈ U, rat w - v n ∈ per φ := by
    obtain ⟨y, e⟩ := mem_line.1 (mem n).1
    have c : Continuous fun y : Fin N → FiniteAdeles₈ K => vecMulVec y (rat l i) - v n := (continuous_id.matrix_vecMulVec continuous_const).sub continuous_const
    obtain ⟨z, hz⟩ := Z.K.Ad.dense_diag.mem_nhds ((c.tendsto' (ind {q} • y) 0 (by simp [← e])).eventually (per_nhds h))
    refine ⟨_, hU l hl (vecMulVec z (Pi.single i 1)), ?_⟩
    rwa [vecMulVec_mul, single_one_vecMul, show rat (vecMulVec z (l.row i)) = vecMulVec (Z.K.Ad.diag z) (rat l i) from
      Matrix.ext fun _ _ => (algebraMap K (FiniteAdeles₈ K)).map_mul _ _]
  choose w hw e using this
  refine kill_iff.2 ⟨I, ‹_›, w, r, card, fun n => ⟨hw n, ?_⟩, fun x => .trans (Finset.sum_congr rfl fun n _ => ?_) (sum (rat x))⟩
  · obtain ⟨s, hs⟩ := (away 𝔠.c (per φ)).add_mem (le_away (e n)) (mem n).2
    exact ⟨s, fun x => by simpa only [Function.comp_apply, map_add, map_nsmul, sub_add_cancel] using hs (rat x)⟩
  · rw [Function.comp_apply, map_add, per_add (e n)]

theorem good (pos : 0 < N) : Good 𝔠 {U : Submodule k (Matrix (Fin N) (Fin N) K) | ∀ l ∈ U, l.det = 0 ∧ ∀ g, g * l ∈ U} (φ ∘ rat) := by
  have : NeZero N := ⟨pos.ne'⟩
  refine ⟨⟨?_, ?_⟩, miss h (by simp), fun U m => miss h fun l hl => (m l hl).1, fun 𝒯 le => kill h fun l hl g =>
    Submodule.mem_sInf.2 fun U m => (le m l (Submodule.mem_sInf.1 hl U m)).2 g⟩
  · obtain ⟨C, c, -, m⟩ := exists_supp h
    exact (large p c).imp fun L s => ⟨s.1, fun x n => s.2 x (m _ n)⟩
  · refine (small (S := tame p K) (m := p) (per_nhds h) fun _ => id).imp fun L s => ⟨s.1, fun a ha x => ?_⟩
    rw [Function.comp_apply, ← apply_tame_indicator_smul h, map_add, smul_add, s.2 a ha _, apply_tame_indicator_smul h]; rfl

theorem translate (a a' : FiniteAdelicGeneralLinear₂ K N) : IsReg 𝔠 S fun x => φ (a.val * x * a'.val) where
  finite := h.finite
  sub := h.sub
  smooth := h.smooth.comp_continuous ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  off_p x := by rw [← h.off_p, map_mul, map_mul, adelicProj_adelicProj, Set.inter_self, ← map_mul, ← map_mul, h.off_p]
  compact := let ⟨C, c, m⟩ := h.compact
    ⟨_, c.image (f := fun x => pr (tame p K) a⁻¹.val * x * pr (tame p K) a'⁻¹.val) ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const), fun x n => ⟨_, m _ n, by
      simp only [← map_mul, mul_assoc, Units.mul_inv, Units.inv_mul_cancel_left, mul_one]⟩⟩
  unit x n := by
    have := h.unit _ n
    rw [map_mul, map_mul] at this
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left this)
  supp := h.supp
  freq := h.freq.imp fun q fr => ⟨fr.1, fun r r0 => by
    obtain ⟨e, n, u, m, sum⟩ := fr.2 (r ᵥ* a'.val) fun e => r0 (vecMul_injective_of_isUnit a'.isUnit (by simpa [smul_vecMul] using e))
    have c (x : AdelicMatrix K N) : a.val * (a⁻¹.val * x * a'⁻¹.val) * a'.val = x := by
      simp only [mul_assoc, Units.inv_mul, Units.mul_inv_cancel_left, mul_one]
    refine ⟨e, n, fun i => a⁻¹.val * u i * a'⁻¹.val, fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
    · obtain ⟨y, e⟩ := mem_line.1 (m i).1
      exact mem_line.2 ⟨a⁻¹.val *ᵥ y, by
        beta_reduce; rw [← e, ← smul_vecMul, ← vecMulVec_mul, mul_assoc, Units.mul_inv_cancel_right, mul_vecMulVec]⟩
    · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, c, (m i).2 _]
    · simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, c, sum]⟩

theorem near {A : Type} {f : (FiniteAdeles₈ K)ˣ → A} (hf : IsRay S f) (c) (n : φ x ≠ 0) : ∀ᶠ y in 𝓝 x, f (c / dS S y) = f (c / dS S x) := by
  have v {x} (n : φ x ≠ 0) := val_det_eq_proj_det (h.unit x n)
  have s {x} (n : φ x ≠ 0) : part S (dS S x) = dS S x := Units.ext (by simp [v n, adelicProj_adelicProj])
  have co : Continuous fun y : AdelicMatrix K N => pr S y.det * (dS S x)⁻¹.val := ((continuous_adelicProj₂ S).comp continuous_id.matrix_det).mul continuous_const
  filter_upwards [h.smooth.eventually_eq x, (co.tendsto' x 1 (by simp [← v n])).eventually
    (eventually_comap.1 ((tendsto_part h.finite).eventually hf))] with y e r
  rw [← r (dS S y / dS S x) (by rw [← v (e ▸ n)]; rfl), part_part, Set.inter_self, map_div, s n, s (e ▸ n), div_mul_div_cancel]

theorem twist (hf : IsRay S f) (c) : IsReg 𝔠 S (tw S φ f c) where
  finite := h.finite
  sub := h.sub
  smooth := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [h.smooth.eventually_eq x, eventually_imp_distrib_left.2 (near h hf c)] with y e r
    by_cases n : φ x = 0 <;> simp [tw_eq h.unit, e, r, n]
  off_p x := by rw [tw, adelicProj_adelicProj, Set.inter_eq_left.2 h.sub, h.off_p, tw]
  compact := h.compact.imp fun C m => ⟨m.1, fun x n => m.2 x (right_ne_zero_of_mul n)⟩
  unit x n := h.unit x (right_ne_zero_of_mul n)
  supp := h.supp
  freq := h.freq.imp fun q fr => ⟨fr.1, fun r r0 => by
    obtain ⟨e, n, u, m, sum⟩ := fr.2 r r0
    have z (i) (d : ℕ) : ind S • d • u i = 0 := by
      obtain ⟨y, e⟩ := mem_line.1 (m i).1
      rw [smul_comm, ← e, vecMulVec_smul, smul_smul, ind_mul, Set.inter_singleton_eq_empty.2 fr.1, ind_empty, zero_smul, smul_zero]
    refine ⟨e, n, u, fun i => ⟨(m i).1, fun x => ?_⟩, fun x => ?_⟩
    · simp only [tw, adelicProj_add, z, add_zero, (m i).2 _]
    · simp only [tw, adelicProj_add, Finset.smul_sum, z, ← Finset.mul_sum, sum, mul_zero]⟩

theorem finite_image {A : Type} {f : (FiniteAdeles₈ K)ˣ → A} (hf : IsRay S f) (c) : ((fun x => f (c / dS S x)) '' {x | φ x ≠ 0}).Finite := by
  obtain ⟨C, cp, ne, m⟩ := exists_supp h
  obtain ⟨t, -, cov⟩ := cp.elim_nhds_subcover _ fun x hx => near h hf c (ne x hx)
  refine (t.finite_toSet.image fun x => f (c / dS S x)).subset ?_
  rintro _ ⟨x, n, rfl⟩
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.1 (cov (m x n))
  exact ⟨y, hy, (Eq.symm e).trans (by simp only [dS, proj_indicator_smul_of_subset h.sub])⟩

end ArtinSoluble.L.Op.ZetaOperatorConstruction

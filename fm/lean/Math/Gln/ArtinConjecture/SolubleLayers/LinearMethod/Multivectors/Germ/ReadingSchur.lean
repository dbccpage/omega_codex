import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ReadingSimpleModule
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.ApproximateEquivariance
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.LocalComponents.PadicClasses
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.GermScalars
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {S : Set (RamanujanSelberg.Pl K)} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N}

namespace ZetaKernelSchur

theorem exists_ind {G : Type} [Group G] {U : Subgroup G} {g : G} {s s' : Finset (G ⧸ U)} (hs : ↑s = MulAction.orbit U (g : G ⧸ U))
    (hs' : ↑s' = MulAction.orbit U ((g⁻¹ : G) : G ⧸ U)) (x : G) :
    ((x : G ⧸ U) ∈ s' ↔ ((x⁻¹ : G) : G ⧸ U) ∈ s) ∧ ∀ u : U, ((u * x : G) : G ⧸ U) ∈ s ↔ (x : G ⧸ U) ∈ s := by
  simp only [← Finset.mem_coe, hs, hs']
  have k (x g : G) : (x : G ⧸ U) ∈ MulAction.orbit U (g : G ⧸ U) → ((x⁻¹ : G) : G ⧸ U) ∈ MulAction.orbit U ((g⁻¹ : G) : G ⧸ U) :=
    fun ⟨u, e⟩ => ⟨⟨x⁻¹ * (u * g), QuotientGroup.eq.1 e.symm⟩, show ((x⁻¹ * (u * g) * g⁻¹ : G) : G ⧸ U) = _ by simp [mul_assoc]⟩
  refine ⟨⟨by simpa using k x g⁻¹, by simpa using k x⁻¹ g⟩, fun u => ?_⟩
  rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, ← MulAction.orbit_smul u (x : G ⧸ U)]; rfl

variable (sub : S ⊆ tame p K) (fit : Fits X 𝒱 hU 1 S Λ) {k : Kern K 𝒦 𝒱} (h : Good U S Z Λ k) {g : FiniteAdelicGeneralLinear₂ K N} (hg : part Sᶜ g = 1)
  {s s' : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)} (hs : ↑s = MulAction.orbit U (g : FiniteAdelicGeneralLinear₂ K N ⧸ U))
include fit

include h in
theorem isKer : cob k = 0 ∧ IsKer (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) (top K N) k ∧
    ∀ π η, ClassOf X hU 1 π η → ClassOf X hU 1 π (cap (Z.fund U) k η) :=
  let ⟨T, fin, z⟩ := h.zeta
  ⟨z.closed, IsZeta.isKer (S := S ∪ T) { z with sph := fun w h => z.sph w ⟨h.1, mt Or.inr h.2⟩ }
    ⟨fit.finite.union fin, fit.std_of_le Set.subset_union_left, fit.mem, fit.neb⟩ Z.isFund h.line⟩

theorem localEmbedding_mem_level₂ (max : ∀ v, (Λ v).IsMax) (w) (hw : w ∉ S) (g) (hg : g ∈ RamanujanSelberg.KO w N) : finitePlaceInclusion₂ w g ∈ U := by
  by_cases t : w ∈ tame p K
  · exact (Op.StandardTests.exists_jF₀ fit.std ⟨t, hw⟩ hg).elim fun u h => h.1 ▸ u.2
  rw [← Op.StandardTests.part_localEmbedding_eq_self (Set.mem_compl t), fit.mem]
  intro v
  obtain ⟨a, e⟩ := Op.Cl.localEmbedding_mem_KO_iff.2 hg (X.pl v)
  have int (x : (X.pl v).adicCompletionIntegers K) : ‖X.iso v x‖ ≤ 1 := le_of_not_gt fun h => by
    have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := X.iso v x.1⁻¹) (by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ h)
    simp only [← map_pow] at t
    rw [← map_zero (X.iso v)] at t
    have := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (((X.homeo v).isInducing.tendsto_nhds_iff (f := (x.1⁻¹ ^ ·))).2 t)
    rw [norm_inv, inv_lt_one₀ (norm_pos_iff.2 fun e => by norm_num [e] at h)] at this
    exact this.not_ge (Valued.toNormedField.norm_le_one_iff.2 x.2)
  rw [ZetaEigenvalues.map_π, ← e]
  refine (max v).mem _ (fun i j => int (a i j)) ?_
  rw [GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]
  refine (int a.det.1).antisymm ((inv_le_one₀ (Units.norm_pos (a.det.map ((X.iso v).toRingHom.comp (ValuationSubring.subtype _)).toMonoidHom))).1 ?_)
  rw [← norm_inv, ← Units.val_inv_eq_inv_val]; exact int a.det⁻¹.1

include hg hs

theorem mk_part {q} (hq : q ∈ s) : ((part S q.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ U) = q := by
  obtain ⟨u, e⟩ := hs.le hq
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U (u * g)
  refine Eq.trans (QuotientGroup.eq.2 ?_) q.out_eq'
  rw [inv_mul_eq_of_eq_mul (AdelicRules.part_mul_compl S _).symm, ← show ((u * g : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ U) = q from e, hv, MonoidHom.map_mul, MonoidHom.map_mul, hg, mul_one]
  exact U.mul_mem (fit.std.prod _ _ u.2) (fit.std.prod _ _ v.2)

include sub h

theorem ker_comm (hs' : ↑s' = MulAction.orbit U ((g⁻¹ : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ U)) (τ a a') :
    ∑ q ∈ s, k τ (a * part S q.out) a' = ∑ q ∈ s', k τ a (a' * part S q.out) := by
  classical
  have ev (a a') : IsContinuousLinear p fun k : Kern K 𝒦 𝒱 => k τ a a' := ((IsContinuousLinear.id.app τ).app a).app a'
  have cl := (IsContinuousLinear.sum (fun q => ev (a * part S q.out) a') s).sub (IsContinuousLinear.sum (fun q => ev a (a' * part S q.out)) s')
  refine sub_eq_zero.1 (Weak.sep (p := p) _ fun l => h.span (l.comp cl.clm) fun A f t le hf => (congr_arg l (sub_eq_zero.2 ?_)).trans l.map_zero)
  have reg : IsReg A.cut A.S (A.fn (1 : U →* ℂ_[p]ˣ)) := (fit.std_of_le le).isReg
  have e₁ : A.Sᶜ ∩ S = ∅ := (Set.disjoint_compl_left_iff_subset.2 le).inter_eq
  have tm (y : FiniteAdelicGeneralLinear₂ K N) := KernelTranslationLemmas.ker_tame Z reg hf.ray (KernelTranslationLemmas.null_tensorVector t) (g := part S y) (by rw [AdelicRules.part_part, Set.inter_eq_right.2 sub]) τ a a'
  have u := KernelTranslationLemmas.ker_sum Z s (fun q => reg.translate (part S q.out⁻¹) 1) hf.ray (KernelTranslationLemmas.null_tensorVector t) τ a a'
  have v := KernelTranslationLemmas.ker_sum Z s' (fun q => reg.translate 1 (part S q.out)) hf.ray (KernelTranslationLemmas.null_tensorVector t) τ a a'
  simp only [AdelicRules.det_part, AdelicRules.part_part, e₁, AdelicRules.part_empty, Units.val_one, mul_one, one_mul] at tm u v
  simp only [← (tm _).1, ← (tm _).2, ← MonoidHom.map_inv, inv_inv] at u v
  refine u.trans (.trans (congr_arg (Z.ker _ _ _ · _ τ a a') (funext fun x => ?_)) v.symm)
  clear u v tm cl ev
  have o (x : AdelicMatrix K N) : (outside p A.S A.q' x : ℂ_[p]) = outside p A.S A.q' (Op.pr A.Sᶜ x) := by
    simp +contextual only [Op.StandardTests.outside_eq, AdelicRules.map_pr, Set.mem_compl_iff, A.notMem, Set.mem_diff, Set.mem_insert_iff, not_or, not_false_eq_true, if_true]
  have f (x) : A.fn (1 : U →* ℂ_[p]ˣ) x = outside p A.S A.q' (Op.pr A.Sᶜ x) * ext0 (nebentypusIndicator U 1) (Op.pr A.S x) := by rw [Aux.fn, o, mul_comm]
  suffices ∀ x, ∑ q ∈ s, ext0 (nebentypusIndicator U (1 : U →* ℂ_[p]ˣ)) ((part S q.out)⁻¹.val * x) = ∑ q ∈ s', ext0 (nebentypusIndicator U 1) (x * (part S q.out).val) by
    simp only [← MonoidHom.map_inv, Units.coe_map] at this ⊢
    simp only [f, MonoidHom.map_mul, AdelicRules.adelicProj_adelicProj, e₁, Set.inter_eq_right.2 le, AdelicRules.adelicProj_empty, one_mul, mul_one, ← Finset.mul_sum, this]
  intro x
  obtain ⟨x, rfl⟩ | n := em (IsUnit x)
  · have ind (y : FiniteAdelicGeneralLinear₂ K N) : ext0 (nebentypusIndicator U (1 : U →* ℂ_[p]ˣ)) y.val = if y ∈ U then 1 else 0 := by
      split_ifs with m
      exacts [Op.StandardTests.ext0_nebentypusIndicator_val (1 : U →* ℂ_[p]ˣ) ⟨y, m⟩, Op.StandardTests.ext0_nebentypusIndicator_eq_zero _ fun ⟨u, e⟩ => m (Units.ext e ▸ u.2)]
    have r (y : FiniteAdelicGeneralLinear₂ K N) : x * y ∈ U ↔ ((x⁻¹ : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ U) = y := by rw [QuotientGroup.eq, inv_inv]
    have hg' : part Sᶜ g⁻¹ = 1 := by rw [MonoidHom.map_inv, hg, inv_one]
    simp +contextual only [← Units.val_mul, ind, r, ← QuotientGroup.eq, mk_part fit hg hs, mk_part fit hg' hs', Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp only [(exists_ind hs hs' _).1, inv_inv]
  · rw [Finset.sum_eq_zero fun _ _ => Op.StandardTests.ext0_nebentypusIndicator_eq_zero _ fun ⟨u, e⟩ => n ((Units.isUnit_units_mul _ _).1 ⟨_, e⟩),
      Finset.sum_eq_zero fun _ _ => Op.StandardTests.ext0_nebentypusIndicator_eq_zero _ fun ⟨u, e⟩ => n ((Units.isUnit_mul_units _ _).1 ⟨_, e⟩)]

set_option maxHeartbeats 400000 in
theorem cap_comm {η} (co : (X.level 𝒱 hU 1).IsCo η) (cl : cob η = 0) : (X.level 𝒱 hU 1).IsCo (∑ q ∈ s, LocalComponents.sh X 𝒱 q.out η) ∧
    Exact (X.level 𝒱 hU 1).IsCo (cap (Z.fund U) k (∑ q ∈ s, LocalComponents.sh X 𝒱 q.out η) - ∑ q ∈ s, LocalComponents.sh X 𝒱 q.out (cap (Z.fund U) k η)) := by
  classical
  obtain ⟨s', hs'⟩ := exists_orb hU g⁻¹
  obtain ⟨closed, ker, -⟩ := isKer fit h
  have σ (u : U) : (X.level 𝒱 hU 1).σ u = X.rep 𝒱 u := one_smul _ _
  obtain ⟨c, hc⟩ : ∃ c : FiniteAdelicGeneralLinear₂ K N → _, ∀ x : FiniteAdelicGeneralLinear₂ K N, c x = if (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) ∈ s then X.rep 𝒱 x⁻¹ else 0 := ⟨_, fun _ => rfl⟩
  have cor : IsCor (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) c := by
    refine ⟨Op.StandardTests.Reps.compact (s := s) (y := Quotient.out) (U := U) ⟨by simp [Set.InjOn], fun x n => ⟨x, by_contra fun k => n (by rw [hc, if_neg k]), by simp⟩⟩
      hU.compact, fun (u u' : U) x => ?_⟩
    simp only [σ, hc, QuotientGroup.mk_mul_of_mem _ u'.2, (exists_ind hs hs' x).2 u, mul_ite, ite_mul, mul_zero, zero_mul, ← MonoidHom.map_mul,
      _root_.mul_inv_rev, mul_inv_cancel_left, inv_mul_cancel_right]
  have fs {M : Type} [AddCommMonoid M] (s : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)) (f : _ → M) : (∑ᶠ q, if q ∈ s then f q else 0) = ∑ q ∈ s, f q := by
    simp only [← finsum_eq_if, finsum_mem_finset_eq_sum]
  have he (η) : hecke U c η = ∑ q ∈ s, LocalComponents.sh X 𝒱 q.out η := funext₂ fun t a => by
    simp only [hecke, hc, QuotientGroup.out_eq', Finset.sum_apply, LocalComponents.sh_apply]
    rw [← fs]; exact finsum_congr fun _ => by split_ifs; exacts [rfl, vecMul_zero _]
  rw [← he, ← he]
  have e₁ : hecke U c (cap (Z.fund U) k η) = cap (Z.fund U) (fun τ a a' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, k τ (a * x.out) a' * c x.out) η := cor.hecke_cap _ k η
  have e₂ : Exact (X.level 𝒱 hU 1).IsCo (cap (Z.fund U) k (hecke U c η) -
      cap (Z.fund U) (fun τ a a' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, c x.out⁻¹ * k τ a (a' * x.out)) η) := (HeckeKernels.of_htpy (cor.cap_hecke ker closed Z.isFund) co cl :)
  suffices ∀ τ a a', ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, k τ (a * x.out) a' * c x.out = ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, c x.out⁻¹ * k τ a (a' * x.out) from
    ⟨cor.isCo_hecke co, by simp only [e₁, this, e₂]⟩
  clear e₁ e₂
  intro τ a a'
  simp only [hc, ← (exists_ind hs hs' _).1, QuotientGroup.out_eq', mul_ite, ite_mul, mul_zero, zero_mul, fs, inv_inv]
  have one (y : FiniteAdelicGeneralLinear₂ K N) : X.rep 𝒱 (part S y) = 1 := KernelTranslationLemmas.rep_tame (by rw [AdelicRules.part_part, Set.inter_eq_right.2 sub])
  have rt (u u' : U) (a a') : X.rep 𝒱 u' * k τ (a * u) (a' * u') = k τ a a' * X.rep 𝒱 u := by rw [← σ, ← σ]; exact ker.right u u' τ a a'
  refine (Finset.sum_congr rfl fun q hq => ?_).trans ((ker_comm sub fit h hg hs hs' τ a a').trans (Finset.sum_congr rfl fun q hq => .symm ?_)) <;>
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (part S q.out)
  · have := rt u 1 (a * part S q.out) a'
    rw [OneMemClass.coe_one, MonoidHom.map_one, one_mul, mul_one] at this
    conv_lhs => rw [← mk_part fit hg hs hq, e]
    rw [← mul_assoc, this, mul_assoc, ← MonoidHom.map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, ← MonoidHom.map_inv, one, mul_one]
  · conv_lhs => rw [← mk_part fit (by rw [MonoidHom.map_inv, hg, inv_one]) hs' hq, e]
    simpa only [MonoidHom.map_mul, one, one_mul, OneMemClass.coe_one, MonoidHom.map_one, mul_one, mul_assoc] using rt 1 u a (a' * part S q.out)

omit hg hs in
theorem scal_dn (max : ∀ v, (Λ v).IsMax) {π : ArtinSoluble.Z.Form} (C : Op.Cl.Cu (complexTwistedRep X.emb 𝒱 0) π) (ℓ : Op.Cl.ComplexLinearForm 𝔰.Q.ι) : ∃ c : ℂ, ∀ θ,
    IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 0) U) (eulerAt K π) θ → C.cl (Op.Cl.dn (X.rep 𝒱) ℓ (cap (Z.fund U) k (LocalComponents.riseSemilinearMap X 𝒱 θ))) = c • C.cl θ := by
  obtain ⟨closed, ker, cls⟩ := isKer fit h
  have f := Op.Cl.fits_one X 𝒱 hU
  have tw := Op.Cl.twists_one X 𝒱 (eulerAt K π)
  obtain ⟨D, hD⟩ : ∃ D : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) →+ _, ∀ η, D η = Op.Cl.dn (X.rep 𝒱) ℓ η :=
    ⟨.mk' (Op.Cl.dn (X.rep 𝒱) ℓ) fun _ _ => funext₃ fun _ _ _ => by simp [Op.Cl.dn, add_vecMul], fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ (AdelicCochain K N ℂ (AllEmbeddings 𝒦 → 𝒱.d)), ∀ θ, T θ = D (cap (Z.fund U) k (LocalComponents.riseSemilinearMap X 𝒱 θ)) :=
    ⟨⟨⟨fun θ => D ((HeckeKernels.capBilinearMap (Z.fund U)).flip k (LocalComponents.riseSemilinearMap X 𝒱 θ)), fun _ _ => by simp only [map_add]⟩, fun c θ => by
      simp only [map_smulₛₗ, hD, RingHom.id_apply]
      exact funext₃ fun _ _ _ => by simp only [Op.Cl.dn, Pi.smul_apply, smul_vecMul, smul_eq_mul, ℓ.2]⟩, fun _ => rfl⟩
  let M := Op.Cl.classes (complexTwistedRep X.emb 𝒱 0) (eulerAt K π) hU.isOpen fit.std.le
  have TM {θ} (m : θ ∈ M) : T θ ∈ M := by rw [hT, hD]; exact f.isClass_dn ℓ tw (cls π _ (f.isClass_rise tw m))
  have ex {θ} (e : Exact (X.level 𝒱 hU 1).IsCo (LocalComponents.riseSemilinearMap X 𝒱 θ)) : Exact (IsComplexCochain (complexTwistedRep X.emb 𝒱 0) U) (T θ) := by
    rw [hT, hD]; exact f.exact_iff.1 (HeckeKernels.exact_cap ker closed Z.isFund e) ℓ
  obtain ⟨T', hT'⟩ := exists_factor M C.cl (C.cl ∘ₗ T) fun θ m z => (C.ker U hU _ (TM m)).2 (ex (f.exact_rise.2 ((C.ker U hU _ m).1 z)))
  replace hT' {θ} (m : θ ∈ M) : T' (C.cl θ) = C.cl (T θ) := hT' θ m
  have fix {θ} (m : θ ∈ M) := (C.image U hU).le ⟨θ, m, rfl⟩
  refine (scalar fit.std.prod fit.std.le hU C.irr C.smooth (C.adm U hU) (T := tame p K \ S)
    (by rw [Set.compl_diff, ← X.range_place]; exact fit.finite.union (Set.finite_range _)) (fun a h => (fit.std.full a h).elim fun u h => h.1 ▸ u.2)
    (localEmbedding_mem_level₂ fit max) T' (fun x hx => ?_) fun w hw g (s : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)) hs x hx => ?_).imp fun c h θ m => by rw [← hD, ← hT, ← hT' m, h _ (fix m)]
  all_goals obtain ⟨θ, m, rfl⟩ := (C.image U hU).ge hx; rw [hT' m]
  · exact fix (TM m)
  intro fx
  obtain ⟨θ', m', e⟩ := (C.image U hU).ge fx
  have key {θ θ'} (m : θ ∈ M) (m' : θ' ∈ M) : ∃ W ≤ U, IsNeat W ∧
      (C.cl θ' = ∑ q ∈ s, C.ρ q.out (C.cl θ) ↔ Exact (IsComplexCochain (complexTwistedRep X.emb 𝒱 0) W) (θ' - ∑ q ∈ s, Op.Cl.rt q.out θ)) := by
    obtain ⟨W, hW, k⟩ := (LocalComponents.classes π (complexTwistedRep X.emb 𝒱 0)).sub_mem ⟨U, hU, m'⟩ (sum_mem (t := s) fun q _ => LocalComponents.rt_mem_classes ⟨U, hU, m⟩ q.out)
    have n := Op.Cl.isNeat_of_le_of_isOpen hU (inf_le_left (b := W)) (hU.isOpen.inter hW.isOpen)
    refine ⟨_, inf_le_left, n, .trans ?_ (C.ker _ n _ (LocalComponents.class_le k inf_le_right))⟩
    simp only [map_sub, map_sum, C.smul U hU _ m, sub_eq_zero]
  have up := f.isClass_rise tw m
  have cm := cap_comm sub fit h (Op.StandardTests.part_localEmbedding_of_notMem (S := Sᶜ) (not_not.2 hw) g) hs (η := LocalComponents.riseSemilinearMap X 𝒱 θ) up.mem up.closed
  rw [show ∑ q ∈ s, LocalComponents.sh X 𝒱 q.out (LocalComponents.riseSemilinearMap X 𝒱 θ) = LocalComponents.riseSemilinearMap X 𝒱 (∑ q ∈ s, Op.Cl.rt q.out θ) by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => LocalComponents.sh_rise ..] at cm
  obtain ⟨W, -, hW, a⟩ := key m m'
  have a := LocalComponents.of_exact ((Op.Cl.fits_one X 𝒱 hW).exact_rise.2 (a.1 e)) 1
  rw [MonoidHom.map_one] at a
  have a := ex (θ := θ' - ∑ q ∈ s, Op.Cl.rt q.out θ) (LocalComponents.to_exact (.const 1) a (by
    rw [map_sub]; exact (Slant.co (X.level 𝒱 hU 1)).sub_mem (f.isClass_rise tw m').mem cm.1))
  have b := ((Op.Cl.cx (complexTwistedRep X.emb 𝒱 0) U).map Op.Cl.cochainCoboundaryEnd).add_mem a (f.exact_iff.1 cm.2 ℓ)
  have ds (g η) : D (LocalComponents.sh X 𝒱 g η) = Op.Cl.rt g (D η) := funext₃ fun _ _ _ => by simp [hD, Op.Cl.dn, LocalComponents.sh_apply, Op.Cl.rt]
  rw [← hD, map_sub, map_sub, ← hT, sub_add_sub_cancel, map_sum] at b
  simp only [ds, ← hT] at b
  obtain ⟨W, le, hW, c⟩ := key (TM m) (TM m')
  rw [← e, hT' m']
  exact c.2 (Exists.imp (fun _ h => ⟨⟨h.1.1, h.1.2, fun u m => h.1.3 u (le m)⟩, h.2⟩) b)

end ZetaKernelSchur

theorem Good.scal [Fam.IsIso B] [IsScalarTower B.F₀ K Qb] [IsTotallyComplex K] {k : Kern K 𝒦 𝒱} (h : Good U S Z Λ k) {g} (hX : X.Along g) (sub : S ⊆ tame p K)
    (fit : Fits X 𝒱 hU 1 S Λ) (max : ∀ v, (Λ v).IsMax) {π : ArtinSoluble.Z.Form} (wt : ArtinGalois.Z.HasWeights₂ π K fun _ => 𝒱.wt) :
    ∃ s, OperatorSummands.Scal (X.level 𝒱 hU 1) (Z.fund U) k (fun w => (eulerAt K π w).map 𝔰.Q.ι) s := by
  obtain ⟨C⟩ := Op.Cl.nonempty_cuspClassData_of_hasWts (f := π) X.emb (𝒱 := 𝒱) 0 (by simpa using wt)
  have f := Op.Cl.fits_one X 𝒱 hU
  have tw := Op.Cl.twists_one X 𝒱 (eulerAt K π)
  obtain ⟨closed, ker, cls⟩ := ZetaKernelSchur.isKer fit h
  choose c hc using ZetaKernelSchur.scal_dn sub fit h max C
  obtain ⟨r, hr⟩ := Op.Cl.exists_retract 𝔰.Q.ι
  let M := Op.Cl.classes (complexTwistedRep X.emb 𝒱 0) (eulerAt K π) hU.isOpen fit.std.le
  obtain ⟨E, hE⟩ : ∃ E : Submodule ℂ_[p] (AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)), ∀ η, η ∈ E ↔ Exact (X.level 𝒱 hU 1).IsCo (cap (Z.fund U) k η - r c • η) :=
    ⟨(HeckeKernels.exacts (X.level 𝒱 hU 1)).comap ((HeckeKernels.capBilinearMap (Z.fund U)).flip k - r c • 1), fun _ => .rfl⟩
  have ex {η} (e : Exact (X.level 𝒱 hU 1).IsCo η) : η ∈ E := (hE η).2
    ((HeckeKernels.exacts (X.level 𝒱 hU 1)).sub_mem (HeckeKernels.exact_cap (η := η) ker closed Z.isFund e) ((HeckeKernels.exacts (X.level 𝒱 hU 1)).smul_mem (x := η) (r c) e) :)
  suffices ∀ θ ∈ M, Op.Cl.rise 𝔰.Q.ι (X.rep 𝒱) θ ∈ E by
    refine ⟨r c, fun η hη => (hE η).1 ?_⟩
    obtain ⟨n, a, θ, -, m, e⟩ := C.exists_sum f tw hη
    have := E.add_mem (ex e) (E.sum_mem (t := .univ) fun i _ => E.smul_mem (a i) (this (θ i) (m i)))
    rwa [sub_add_cancel] at this
  intro θ m
  by_cases z : C.cl θ = 0
  · exact ex (f.exact_rise.2 ((C.ker U hU _ m).1 z))
  have iff (ℓ) (a : ℂ) : Exact (IsComplexCochain (complexTwistedRep X.emb 𝒱 0) U) (Op.Cl.dn (X.rep 𝒱) ℓ (cap (Z.fund U) k (LocalComponents.riseSemilinearMap X 𝒱 θ)) - a • θ) ↔ c ℓ = a := by
    rw [← C.ker U hU, map_sub, hc ℓ θ m, map_smul, sub_eq_zero]
    exacts [(smul_left_injective ℂ z).eq_iff, M.sub_mem (f.isClass_dn ℓ tw (cls π _ (f.isClass_rise tw m))) (M.smul_mem a m)]
  obtain ⟨a, ha⟩ := f.exists_sum (η := cap (Z.fund U) k (LocalComponents.riseSemilinearMap X 𝒱 θ)) (fun _ : Fin 1 => θ) fun ℓ =>
    ⟨fun _ => c ℓ, by rw [Fin.sum_univ_one]; exact (iff ℓ _).2 rfl⟩
  rw [Fin.sum_univ_one] at ha
  suffices c = (·.1 (a 0)) by rw [hE, this, hr]; exact ha
  refine funext fun ℓ => (iff ℓ _).1 ((congr_arg (Exact _) (funext₃ fun t x i => ?_)).mp (f.exact_iff.1 ha ℓ))
  simp only [Op.Cl.dn, Op.Cl.rise, Pi.sub_apply, Pi.smul_apply, sub_vecMul, smul_vecMul, vecMul_vecMul, ← MonoidHom.map_mul, mul_inv_cancel, MonoidHom.map_one,
    vecMul_one, map_sub, smul_eq_mul, Function.comp]
  rw [mul_comm (a 0), ℓ.2, mul_comm]

end ArtinSoluble.L.Multivectors.GermScalars

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.DeterminantDivisor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.GodementJacquet
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
open scoped Classical

theorem tamagawa {w : RamanujanSelberg.Pl K} {ϖ} (h : RamanujanSelberg.Unif w ϖ) (x : Matrix (Fin N) (Fin N) (w.adicCompletion K)) :
    ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Ideal.absNorm w.asIdeal ^ i.choose 2 *
      {y ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N) | ∀ a b, ‖(y.out⁻¹.val * x) a b‖ ≤ 1}.ncard =
        if ∃ g ∈ RamanujanSelberg.KO w N, g.val = x then 1 else 0 :=
  ZetaEulerProduct.sum_cnt h

set_option maxHeartbeats 600000 in
theorem tendsto_euler {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) V) (A : Aux p K) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)}
    (hU : IsNeat U) (std : Level.IsStd p (⟨U, hU, 1⟩ : Level K N ℂ Unit) A.S 1) {v : V} (hv : ∀ u ∈ U, ρ u v = v) (H : RamanujanSelberg.Pl K → Polynomial ℂ)
    (hH : ∀ w ∈ tame p K \ A.S, (H w).natDegree = N ∧ ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N,
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N), ρ (finitePlaceInclusion₂ w h.out) v = eigen w (H w) j • v)
    {Φ : FiniteAdelicGeneralLinear₂ K N → ℂ} (compact : HasCompactSupport Φ) (eqv : ∀ u ∈ U, ∀ x, Φ (u * x) = Φ x ∧ Φ (x * u) = Φ x)
    (supp : ∀ x, Φ x ≠ 0 → part (tame p K \ A.S) x ∈ U) (ξ : V →ₗ[ℂ] ℂ) {s z : ℂ}
    (sum : HasSum (fun d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U =>
      (adet d.out : ℂ) ^ s * (Φ (part (tame p K \ A.S)ᶜ d.out) * outside p A.S A.q' d.out.val) *
        ξ (∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), ρ x.out v)) z) :
    Tendsto (fun T : Finset ↥(tame p K \ A.S) => (∏ w ∈ T, (H w).eval ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s))) * z) atTop
      (𝓝 ((H A.q').reverse.eval ((Ideal.absNorm A.q'.asIdeal : ℂ) ^ (s - 1)) / (H A.q').leadingCoeff *
        ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, (adet x.out : ℂ) ^ s * Φ x.out * ξ (ρ x.out v))) := by
  let I := tame p K \ A.S
  let q : I := ⟨A.q', fun h => by
    obtain ⟨a, b, e⟩ := (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 A.cut.coprime).coprime_dvd_right A.cut.dvd).cast (R := 𝓞 K)
    exact A.q'.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ A.freq)), A.notMem⟩
  have full {x : FiniteAdelicGeneralLinear₂ K N} (h : ∀ w ∈ I, cpt w x ∈ RamanujanSelberg.KO w N) : part I x ∈ U := by
    obtain ⟨u, e, -⟩ := std.full (part I x) fun w => by rw [AdelicRules.cpt_part]; split_ifs with m; exacts [h w m, one_mem _]
    rw [AdelicRules.part_part, Set.inter_self] at e; exact e ▸ u.2
  have inI (w : I) (g : GL (Fin N) _) : part I (finitePlaceInclusion₂ w.1 g) = finitePlaceInclusion₂ w.1 g := by
    rw [← AdelicRules.component_localEmbedding₃ g, AdelicRules.localEmbedding_cpt_eq_part, AdelicRules.part_part, Set.inter_singleton_of_mem w.2]
  have zero : ZetaEulerProduct.piece I Φ ∅ 0 = Φ := funext fun x => by
    rw [ZetaEulerProduct.piece]; split_ifs with h
    · rw [← (eqv _ (full (x := x) fun w m => by exact ZetaEulerProduct.mem_KO_iff_isIntegralLocalMatrix.2 ⟨h.2 ⟨w, m⟩ id, (ZetaEulerProduct.deg_apply I x ⟨w, m⟩).symm.trans (by rw [h.1]; rfl)⟩) _).1, AdelicRules.part_mul_compl]
    by_contra n
    have (w : I) := (ZetaEulerProduct.mem_KO_iff_isIntegralLocalMatrix (g := cpt w.1 x)).1 (by have := std.le _ (supp x (Ne.symm n)) w.1; rwa [AdelicRules.cpt_part, if_pos w.2] at this)
    exact h ⟨Finsupp.ext fun w => (ZetaEulerProduct.deg_apply I x w).trans (this w).2, fun w _ => (this w).1⟩
  obtain ⟨u, base, val, L, rfl, comm⟩ : ∃ u, ZetaEulerProduct.Acts ρ (ZetaEulerProduct.pw s) U v u Φ 1 ∧ ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, ZetaEulerProduct.pw s x.out * Φ x.out * ξ (ρ x.out v) = ξ u ∧
      ∃ L : V →ₗ[ℂ] V, L v = u ∧ ∀ (w : I) g, ρ (finitePlaceInclusion₂ w.1 g) u = L (ρ (finitePlaceInclusion₂ w.1 g) v) := by
    obtain ⟨T, hT⟩ := ((ZetaEulerProduct.finite_mk hU.isOpen compact).subset (t := {x | Φ x.out ≠ 0}) fun x n => ⟨_, subset_tsupport _ n, x.out_eq⟩).exists_finset
    let L := ∑ x ∈ T, (ZetaEulerProduct.pw s x.out * Φ x.out) • ρ (part Iᶜ x.out)
    have e (ξ : V →ₗ[ℂ] ℂ) : ξ (L v) = ∑ x ∈ T, ZetaEulerProduct.pw s x.out * Φ x.out * ξ (ρ x.out v) := by
      rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun x m => (ξ.map_smul _ _).trans (congrArg (_ * ξ ·) ?_)
      conv_lhs => rw [← hv _ (supp _ ((hT x).1 m)), ← Module.End.mul_apply, ← _root_.map_mul, AdelicRules.part_comm disjoint_compl_left, AdelicRules.part_mul_compl]
    refine ⟨_, fun σ sec ξ => ?_, ?_, L, rfl, fun w g => ?_⟩
    · rw [one_mul, e]
      refine (hasSum_sum_of_ne_finset_zero (by simp +contextual [hT])).congr_fun fun x => ?_
      obtain ⟨b, k⟩ := QuotientGroup.mk_out_eq_mul U (σ x)
      rw [sec] at k
      simp [k, (eqv _ b.2 _).2, hv, show ZetaEulerProduct.pw s b.1 = 1 by simp [ZetaEulerProduct.pw, adet, ZetaEulerProduct.norm_det, (ZetaEulerProduct.mem_KO_iff_isIntegralLocalMatrix.1 (std.le _ b.2 _)).2]]
    · rw [e]; exact finsum_eq_sum_of_support_subset _ fun x n => (hT x).2 (right_ne_zero_of_mul (left_ne_zero_of_mul n))
    simp only [L, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [← inI, ← Module.End.mul_apply, ← _root_.map_mul, AdelicRules.part_comm disjoint_compl_right, _root_.map_mul]; rfl
  have eig (w : I) (j) (l : j ≤ N) : ∑ y ∈ ZetaEulerProduct.orb (RamanujanSelberg.blockScalarDiagonal j (ZetaEulerProduct.unif w.1)), ρ (finitePlaceInclusion₂ w.1 y.out) (L v) = eigen w.1 (H w) j • L v := by
    rw [← map_smul, ← (hH w w.2).2 _ (ZetaEulerProduct.unif_spec _) j l, ZetaEulerProduct.coe_orb, finsum_mem_coe_finset]; simp only [comm, map_sum]
  rw [← zero] at base
  obtain ⟨c, acts, R⟩ := ZetaEulerProduct.exists_acts eig base ξ
  have c0 := (base _ QuotientGroup.out_eq' ξ).unique (acts 0 _ QuotientGroup.out_eq' ξ)
  rw [← ZetaEulerProduct.sum_star A.q' s (hH _ q.2).1, show ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, (adet x.out : ℂ) ^ s * Φ x.out * ξ (ρ x.out v) = _ from val.trans ((one_mul _).symm.trans c0)]
  refine (ZetaEulerProduct.tendsto_of_rec (q := q) (c := fun n => c n * ξ (L v)) R ?_).congr fun T => congrArg (· * z) (Finset.prod_congr rfl fun w _ => by
    rw [Polynomial.eval_eq_sum_range, (hH w w.2).1])
  let b (i : ℕ) : ℂ := (-1) ^ i * Ring.inverse (Ideal.absNorm q.1.asIdeal : ℂ) ^ (N * i - i.choose 2)
  have out (x : FiniteAdelicGeneralLinear₂ K N) : outside p A.S A.q' x.val = if ∀ w ∉ ({q} : Set I), ZetaEulerProduct.IsIntegralLocalMatrix₄ (cpt w.1 x).val then
      ∑ i ∈ .range (N + 1), b i * ZetaEulerProduct.cnt (RamanujanSelberg.blockScalarDiagonal i (ZetaEulerProduct.unif q.1))⁻¹ (cpt q.1 x).val else 0 := by
    split_ifs with h
    exacts [if_pos fun w m => h ⟨w, m.1, m.2 ∘ .inr⟩ fun e => m.2 (.inl (congrArg Subtype.val e)),
      if_neg fun k => h fun w n => k w ⟨w.2.1, not_or.2 ⟨Subtype.coe_ne_coe.2 n, w.2.2⟩⟩]
  refine ZetaEulerProduct.hasSum_deg hU.isOpen hU.compact (fun x => ZetaEulerProduct.pw s x * (Φ (part Iᶜ x) * outside p A.S A.q' x.val)) (ZetaEulerProduct.deg I) (ρ ·.out v) ξ sum
    (fun a ha b hb x => ?_) fun n => ?_
  · have d (w) : ZetaEulerProduct.dg (cpt w (a * x * b)) = ZetaEulerProduct.dg (cpt w x) := by simp only [_root_.map_mul, ZetaEulerProduct.dg_mul_mul_of_mem_KO (std.le a ha w) (std.le b hb w)]
    refine ⟨congrArg₂ _ (by simp only [ZetaEulerProduct.pw, MonoidHom.coe_mk, OneHom.coe_mk, adet, ZetaEulerProduct.norm_det, d]) ?_, Finsupp.ext fun w => by rw [ZetaEulerProduct.deg_apply, ZetaEulerProduct.deg_apply, d]⟩
    rw [out, out]
    simp only [_root_.map_mul, Units.val_mul, (eqv _ (std.prod Iᶜ a ha) _).1, (eqv _ (std.prod Iᶜ b hb) _).2,
      ZetaEulerProduct.cnt_bi (std.le a ha _) (std.le b hb _), ZetaEulerProduct.integral_mul_mul_iff_of_mem_KO (std.le a ha _) (std.le b hb _)]
  have inv := ZetaEulerProduct.sum_inv (ρ := ρ.comp (ZetaEulerProduct.jH q.1)) (v := L v) (fun g m => (comm q g).trans (congrArg L (hv _ (inI q g ▸ full (x := finitePlaceInclusion₂ q.1 g) fun w _ => by
    obtain rfl | n := eq_or_ne w q.1
    exacts [by rwa [AdelicRules.component_localEmbedding₃], by rw [AdelicRules.cpt_jF_of_ne n]; exact one_mem _])))) (eig q)
  refine (congrArg₂ (HasSum · ·) (funext fun x => ?_) ?_).mp
    (ZetaEulerProduct.Acts.sum (s := .range (N + 1)) b (fun i _ => ZetaEulerProduct.acts_cnt (w := q) (n := n) (acts _) (inv i)) _ QuotientGroup.out_eq' ξ)
  · simp only [out, ← mul_assoc (b _), ← Finset.sum_mul, ZetaEulerProduct.piece, ite_and]
    split_ifs <;> ring
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [ZetaEulerProduct.detOrder_inv, ZetaEulerProduct.detOrder_diagonal (ZetaEulerProduct.unif_spec _) (Finset.mem_range_succ_iff.1 m)]; simp only [b, q, mul_assoc]

theorem isBracket_of_critical {f : Z.Form} {Φ : Set GQ} (type : ∀ g, g ∈ Φ ↔ Qb.conj * g ∉ Φ) (h : f.Critical Φ) {S : Set QPlace}
    (hS : Z.IsFinitePlaceSet f.G S) : f.IsBracket S ∅ (f.bracket S ∅) :=
  Classical.epsilon_spec (ZetaEulerProduct.entire type h (C.Zeta.finite_place_image f.K hS.finite))

end ArtinSoluble.L.Op

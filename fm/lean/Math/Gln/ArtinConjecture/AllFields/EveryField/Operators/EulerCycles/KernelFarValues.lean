import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.OverconvergentFarValues
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.EulerProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.RationalPointSeries
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.KernelInterpolation
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {R I J M κ : Type} [CommRing R] [Fintype J] {S : Set (Pl K)} {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ} {s : J → Finset I} {x : I → (Af K)ˣ} {r : I → List (MatrixSiteVertex k K N)}

section
variable {K R' : Type} [Field K] [NumberField K] [CommRing R'] (S T : Set (Pl K)) (χ : (Af K)ˣ →* R)
structure IsHeckeCharacterUnramifiedOff : Prop where
  princ : ∀ u, χ (princ u) = 1
  unram : ∀ u, IsSUnit S u → χ (part Sᶜ u) = 1

structure IsTame : Prop extends IsHeckeCharacterUnramifiedOff S χ where
  order : ∃ n ≠ 0, ∀ u, χ u ^ n = 1
  triv : ∀ u, χ (part T u) = 1

variable {S T χ}
theorem IsHeckeCharacterUnramifiedOff.map (h : IsHeckeCharacterUnramifiedOff S χ) (f : R →+* R') : IsHeckeCharacterUnramifiedOff S (f.toMonoidHom.comp χ) := ⟨by simp [h.1], by simp +contextual [h.2]⟩

theorem IsTame.map (h : IsTame S T χ) (f : R →+* R') : IsTame S T (f.toMonoidHom.comp χ) :=
  ⟨h.1.map f, h.2.imp fun _ => .imp_right fun h u => by simpa using congrArg f (h u), by simp [h.3]⟩

theorem eventually_sunit : ∀ᶠ u : (Af K)ˣ in 𝓝 1, IsSUnit S u := by
  have : ∀ᶠ u : (Af K)ˣ in 𝓝 1, u.val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := ((ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂ (k := K)).preimage Units.continuous_val).mem_nhds (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).one_mem
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with z a b using isSUnit_of_mem _ a b

theorem IsTame.smooth (h : IsTame S T χ) (fin : S.Finite) : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
  obtain ⟨n, n0, o⟩ := h.order
  have := NeZero.mk n0
  rw [← map_mul_left_nhds_one u, eventually_map]
  filter_upwards [Sh.FixedFieldPlaces.pows_nhds fin n, eventually_sunit (S := S)] with z ⟨y, e⟩ un
  rw [← part_mul_compl S z, map_mul, map_mul, h.unram z un, ← e, map_pow, o, mul_one, mul_one]

theorem IsTame.range {χ : (Af K)ˣ →* ℂ_[p]} (h : IsTame S T χ) (ι : ℂ →+* ℂ_[p]) (u) : χ u ∈ ι.range :=
  h.order.elim fun _ o => mem_range_of_pow ι o.1 ((o.2 u).trans ι.map_one.symm)

theorem cl_central (fin : S.Finite) (χ : (Af K)ˣ →* R) {h : Mat K N N → R} (su : support h ⊆ invOn N S) (x z : (Af K)ˣ) (y) :
    χ (cl S x (z.val • y)) * h (z.val • y) = χ (part S z⁻¹) ^ N * χ (cl S x y) * h (z.val • y) := by
  by_cases c : h (z.val • y) = 0
  · simp [c]
  · rw [cl_smul fin ((smul_invOn z).1 (su c)), map_mul, map_pow, mul_comm (χ _)]

theorem IsTame.central (t : IsTame S T χ) (fin : S.Finite) {h : Mat K N N → R} (su : support h ⊆ invOn N S) (x) {z : (Af K)ˣ} {T'} (le : T' ⊆ T) (e : part T' z = z) (y) :
    χ (cl S x (z.val • y)) * h (z.val • y) = χ (cl S x y) * h (z.val • y) := by
  rw [cl_central fin χ su, ← e, ← map_inv, part_part, ← Set.inter_eq_right.2 ((Set.inter_subset_right (s := S)).trans le), ← part_part, t.triv, one_pow, one_mul]
end

variable [NeZero N]

variable (S s x r M) in
def HasEuler (𝒮 : Submodule ℂ_[p] (Mat K N N → ℂ_[p])) (T : List (MatrixSiteVertex k K N) → (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop :=
  ∀ {A h}, IsEuler S 𝒮 A s x r h → ∀ (m : J → ℂ_[p]) (a : Pl K → ℕ → ℂ_[p]) j₀, m j₀ ≠ 0 → (∀ v ∉ S, A v 0 = 1 ∧ ∀ n, A v n *ᵥ m = a v n • m) →
    (∀ v ∉ S, ∀ n, a v n ∈ Q.ι.range) → ∀ ξ : M → (Af K)ˣ →* ℂ_[p], (∀ q, IsTame S (wild (p * 𝔰.j) K) (ξ q)) → ∀ V : M → J → ℂ_[p],
    (∀ q j, ∑ i ∈ s j, T (r i) ((fun y => ξ q (cl S (x i) y)) * h i) = V q j) → (∀ q j, m j₀ * V q j = m j * V q j₀) →
    IsEulerProductMultiple Q.ι (fun q (v : {v // v ∉ S}) => invFun Q.ι (∑ n ∈ .range (N + 1), ξ q (unif v.1) ^ n * a v n)) (V · j₀)

variable (s x r M) in
theorem exists_hasEuler (hS : 𝔰.IsModulus S) (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) : ∃ T, HasEuler 𝔰 M S s x r (alg 𝔰 S 𝒱 w) T ∧ ∀ r, IsVal 𝔰 S 𝒱 w r (T r) := by
  obtain ⟨G, β, hG, hβ, closed, ser⟩ := exists_series 𝔰 hS lop
  refine ⟨fun r => G r + cob β r, @fun A h E m a j₀ m0 eig rg ξ tame V hV pr => ?_, fun r => (ser r).2⟩
  choose! a' ha using rg
  choose ξ' hξ using fun q => exists_complex Q.ι (ξ q) ((tame q).range _)
  have inj := Q.ι.injective
  convert E.isL hS.finite hG closed hS.lt.le (fun r => (ser r).1) (a := a') (fun v hv => ⟨(eig v hv).1, inj ?_⟩) ξ' (fun q => ⟨?_, fun _ _ => inj ?_, fun _ u hu => inj ?_⟩)
    (fun q u => inj ?_) (V := V) (fun q j => ?_) (fun q v hv n => ?_) j₀ using 1
  · refine funext₂ fun q v => .trans (congrArg _ ?_) (leftInverse_invFun inj _)
    simp only [map_sum Q.ι, Q.ι.map_mul, Q.ι.map_pow, hξ, ha v v.2]
  · simpa [(eig v hv).1, m0, ha v hv] using congrFun ((eig v hv).2 0) j₀
  · exact .desc _ Q.ι (by simpa only [comp_def, hξ] using (tame q).smooth hS.finite) inj
  · rw [hξ, hξ, (ξ q).map_mul, (tame q).princ, mul_one]
  · rw [hξ, hξ, (ξ q).map_mul, (tame q).unram u hu, mul_one]
  · rw [hξ, (tame q).triv, map_one]
  · have := (E.twist hS.finite (ξ q) (tame q).princ (tame q).unram fun x h => mul_mem_locs_of_locally_constant hS.finite (smooth_cl hS.finite ((tame q).smooth hS.finite) x)).cycle _ hβ j
    have e h r : cob (β · h) r = cob β r h := (ArtinSoluble.Z.K.map_cob (LinearMap.applyₗ (R := ℂ_[p]) h) β r).symm
    simp only [e] at this
    simp only [← hV, hξ, LinearMap.add_apply, Finset.sum_add_distrib, this, add_zero]
  · rw [show V q = (V q j₀ / m j₀) • m from funext fun j => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff m0, mul_comm, pr, mul_comm], mulVec_smul, (eig v hv).2, ha v hv, smul_comm]

theorem part_cen (u) : part (wild p K) (𝔰.cen u) = 𝔰.cen u := by simp only [Stage.cen, map_prod, LocallyAlgebraicSpan.part_inc]

open MC (𝕆 Ints)
open scoped MC
variable [Fact (7 ≤ p)] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O] [ι : Ints p O]

variable (N) in
def factor {K : Type} [Field K] [NumberField K] (a : Pl K → ℕ → O) (χ : (Af K)ˣ → O) (ζ : ℂ_[p]) (v : Pl K) : ℂ_[p] :=
  ∑ n ∈ .range (N + 1), ι.e (χ (unif v)) ^ n * (evZ ζ (cyclotomicTwistIdele p O (unif v)).val ^ n * ι.e (a v n))

variable (O) in
theorem far_char {K : Type} [Field K] [NumberField K] (X : Side p K) {S} (le : wild p K ⊆ S) :
    ∀ᶠ t in far p, ∃ ε, IsTame S ∅ ε ∧ ∀ u, evZ t.2 (cyclotomicTwistIdele p O u).val = ε u := by
  filter_upwards [far_hom p O] with t ⟨f, e, o⟩
  have := X.totallyComplex
  exact ⟨f.toMonoidHom.comp ((Units.coeHom _).comp (cyclotomicTwistIdele p O)), ⟨⟨fun u => by simp [cyclotomicTwistIdele, eps, (EpsilonCharacter.isEps (p := p)).princ u],
    fun u h => by simp [cyclotomicTwistIdele, eps_unit (R := ℤ_[p]) (T := .univ) (h := le) (u := h)]⟩, ⟨_, NeZero.ne (p ^ (2 * t.1)), fun _ => o _⟩, by simp⟩, fun _ => congrFun e _⟩

theorem isLev_of (hS : 𝔰.IsModulus S) : IsLev p S := ⟨hS.finite, (Set.subset_union_left.trans MayerVietoris₅.wild_mul.ge).trans hS.lt.le⟩

variable [IsWittCompatible p O] [Fintype κ]

set_option maxHeartbeats 800000 in
theorem vals_central (X : Side p K) (hS : 𝔰.IsModulus S) (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) (η : ∀ v, (𝒦 v)ˣ →* Oˣ) (one : ∀ v u, (η v u).val - 1 ∈ maximalIdeal O)
    (wt : ∀ v, ∀ᶠ u in 𝓝 1, ι.e (η v u).val = (algHom (w ⟨v, ·⟩) u).val) {A} {h : κ → I → Mat K N N → O}
    (E : ∀ k, IsEuler S (alg 𝔰 S 𝒱 w) A s x r (ι.e ∘ h k ·)) (ω : κ → (P → (Z2 p)ˣ) →* Oˣ) (cen : ∀ k i u y, h k i ((𝔰.cen u).val • y) = ω k u * h k i y)
    {m : J → O} (m0 : m ≠ 0) {a : Pl K → ℕ → O} (eig : ∀ v ∉ S, A v 0 = 1 ∧ ∀ n, A v n *ᵥ (ι.e ∘ m) = ι.e (a v n) • (ι.e ∘ m)) (rg : ∀ v ∉ S, ∀ n, ι.e (a v n) ∈ Q.ι.range)
    {ξ : M → (Af K)ˣ →* O} (tame : ∀ q, IsTame S (wild (p * 𝔰.j) K) (ξ q)) {θ : M → 𝕆 O} (eq : ∀ q j, ∑ k, ∑ i ∈ s j, theta 𝔰 S (ξ q) (x i) (r i) (h k i) = m j • θ q) :
    Vals (fun q t => Q.ι (lval fun v : {v // v ∉ S} => invFun Q.ι (factor N a (ξ q) t.2 v))) θ := by
  have fin := hS.finite
  have le : wild p K ⊆ wild (p * 𝔰.j) K := Set.subset_union_left.trans MayerVietoris₅.wild_mul.ge
  obtain ⟨T, hT, val⟩ := exists_hasEuler 𝔰 Bool s x r hS lop
  choose l l0 C z hl using fun k => exists_values 𝔰 hS lop η one wt (ω k)
  obtain ⟨j₀, m0⟩ := Function.ne_iff.1 m0
  have this k q j : ∃ Y : OverconvergentRing O, Y.out = l k * ∑ i ∈ s j, theta 𝔰 S (ξ q) (x i) (r i) (h k i) ∧ ∀ᶠ t in far p, Y.at t = ∑ i ∈ s j, C k t.1 t.2 * T (r i)
      ((fun y => ι.e (ξ q (cl S (x i) y))) * ((fun y => evZ t.2 (cyclotomicTwistIdele p O (cl S (x i) y)).val) * ι.e ∘ h k i) ∘ ((part (wild p K) (z k t.1)).val • ·)) := by
    have su i : support (h k i) ⊆ invOn N S := fun y n => invOn_of_ne ((E k).mem i) ((map_ne_zero_iff _ ι.inj).2 n)
    have hl i := hl k (x i) (r i) (fun y => ξ q (cl S (x i) y) * h k i y)
      (by simpa only [comp_def, Pi.mul_def, ι.e.map_mul] using mul_mem_locs_of_locally_constant fin (smooth_cl fin (((tame q).smooth fin).comp ι.e) (x i)) ((E k).mem i))
      fun u y => by rw [(tame q).central fin (su i) _ le (part_cen 𝔰 u), cen, mul_left_comm]
    choose Y hY using fun i => OverconvergentRing.isOver_iff.1 (hl i).1
    refine ⟨∑ i ∈ s j, .C 1 * Y i, by simp only [map_one, one_mul, map_sum, hY, Finset.mul_sum, theta, Pi.one_apply], ?_⟩
    filter_upwards [OverconvergentRing.at_sum p (s j) (fun _ => .C 1) Y, OverconvergentRing.at_C p (O := O), (s j).eventually_all.2 fun i _ => far_of ((hl i).2 _ (val (r i)))] with t a b c
    refine a.trans (Finset.sum_congr rfl fun i m => ?_)
    rw [b, map_one, one_mul]
    refine ((congrArg (boundaryValueAtZeta t.2) (hY i)).trans (c i m)).trans (congrArg _ (congrArg _ (funext fun y => ?_)))
    simp only [Function.comp, Pi.mul_apply]
    rw [(tame q).central fin (su i) _ le (by rw [part_part, Set.inter_self]), ι.e.map_mul, mul_left_comm]
  choose Y hY at' using this
  refine vals_of m0 l0 hY eq fun c pr o q => ?_
  obtain ⟨q, rfl, rfl⟩ : ∃ f : Bool → M, f true = o ∧ f false = q := ⟨(cond · o q), rfl, rfl⟩
  filter_upwards [far_char O X (isLev_of 𝔰 hS).2, eventually_all.2 fun b => eventually_all.2 fun j =>
    (pr (q b) j).and ((OverconvergentRing.at_sum p .univ c (Y · (q b) j)).and (eventually_all.2 (at' · (q b) j)))] with t ⟨ε, hε, e⟩ H
  have E₁ k := (E k).twist fin ε hε.princ hε.unram fun x h => mul_mem_locs_of_locally_constant fin (smooth_cl fin (hε.smooth fin) x)
  have E₂ k := (E₁ k).central (z := part (wild p K) (z k t.1)) (fun v hv => by rw [valuation_part, if_neg fun m => hv ((isLev_of 𝔰 hS).2 m)]) (central_mem 𝔰 _)
  obtain ⟨D, hD⟩ := hT (IsEuler.sum E₂ .univ fun k => (c k).at t * C k t.1 t.2) (ι.e ∘ m) (fun v n => ε (unif v) ^ n * ι.e (a v n)) j₀ ((map_ne_zero_iff _ ι.inj).2 m0)
    (fun v hv => ⟨by rw [(eig v hv).1, pow_zero, one_smul], fun n => by rw [smul_mulVec, (eig v hv).2, mul_smul]⟩)
    (fun v hv n => mul_mem (pow_mem (hε.range _ _) _) (rg v hv n)) _ (fun b => (tame (q b)).map ι.e) (fun b j => (∑ k, c k * Y k (q b) j).at t)
    (fun b j => by
      simp only [(H b j).2, e, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_assoc]
      exact Finset.sum_comm) fun b j => (H b j).1
  simp only [factor, e]
  exact ⟨D, fun n => ⟨(map_ne_zero _).2 ((hD true).1 n), (map_ne_zero _).2 ((hD false).1 n)⟩, (hD true).2, (hD false).2⟩

end ArtinAllFields.EF.Op.EulerCycleRatio

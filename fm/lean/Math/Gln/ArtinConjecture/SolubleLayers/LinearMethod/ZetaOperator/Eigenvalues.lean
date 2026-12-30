import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.EulerLFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Main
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
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)

def Zeta.HasSign (s : Bool) (ε : ℤˣ) : Prop :=
  ∀ (𝒱 : Weight N) (A : Aux p K) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (ϰ : U →* ℂ_[p]ˣ), (X.level 𝒱 hU ϰ).IsStd p A.S ϰ →
  ∀ χ, IsTwist p A.S (toChar χ) → ∀ f f', X.IsCrit s 𝒱 χ f f' →
  ∀ Φ, (∀ v, IsCc (Φ v)) → IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (X.cor 𝒱 ϰ Φ) →
  ∀ η, IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η →
    Exact (X.level 𝒱 hU ϰ).IsCo
      (Z.std A ϰ (toChar χ) (X.t F s 𝒱 χ Φ) η - ((ε : ℤ) * 𝔭.value s A f') • hecke U (X.cor 𝒱 ϰ Φ) η)

theorem Zeta.isSeries (s : Bool) : ZetaEigenvalues.IsSeries Z s (Classical.epsilon (ZetaEigenvalues.IsSeries Z s)) :=
  Classical.epsilon_spec (p := ZetaEigenvalues.IsSeries Z s) (ZetaEigenvalues.exists_isSeries Z s)

def Zeta.sign (s : Bool) : ℤˣ := Classical.epsilon (ZetaEigenvalues.IsSeries Z s) * (-1) ^ low K N

theorem ZetaEigenvalues.map_outside (S q) (x : AdelicMatrix K N) : Q.ι (outside p S q x) = outside p S q x := by
  simp only [outside, smoothing, apply_ite Q.ι, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, Ring.inverse_eq_inv, map_inv₀, map_zero]

set_option maxHeartbeats 800000 in
open ZetaEigenvalues AdelicRules in
theorem Zeta.values (s : Bool) : Z.HasSign s (Z.sign s) := by
  intro 𝒱 A U hU ϰ std χ tw f f' crit Φ cc cor η cl
  refine IsSeries.eigen (φ := A.fn ϰ) (Z.isSeries s) std A.finite le_rfl crit ((isVec_t (posOn crit) cc cor).isTest std std rfl tw)
    (fun u m n x => ?_) (fun x => mul_mem ?_ ⟨_, map_outside ..⟩) cc cor cl A fun χ₀ U₁ h m ℓ _ cl Φ Ψ c eΨ ec kc st => ?_
  · have e := (congrArg (· * A.fn ϰ x) ((nebentypusIndicator_of_mem₂ (ϰ := ϰ) (std.prod A.S u m)).symm.trans (n _))).trans (one_mul _)
    exact ⟨(StandardTests.fn_left std ⟨u, m⟩ x).trans e, (StandardTests.fn_right std ⟨u, m⟩ x).trans e⟩
  · by_cases u : IsUnit (pr A.S x)
    · rw [← u.unit_spec, LocalModelProperties.extendByZeroFromUnits_val]; exact nebentypusIndicator_mem_fieldRange hU std.smooth _
    · rw [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ u]; exact zero_mem _
  have full (a : FiniteAdelicGeneralLinear₂ K N) (k : ∀ w, cpt w a ∈ RamanujanSelberg.KO w N) : part (tame p K \ A.S) a ∈ U₁ := by
    obtain ⟨u, e, -⟩ := std.full a k
    have := m.full _ (by rw [← e]; exact u.2) (nebentypusIndicator_part_tame_sdiff_eq_one std k)
    rwa [part_part, Set.inter_self] at this
  obtain rfl : Ψ = fun a => c (part (tame p K \ A.S)ᶜ a) * outside p A.S A.q' a.val := funext fun a => Q.ι.injective <| by
    rw [eΨ, map_mul, ec, map_outside, sc, fp_part X Φ (S := (tame p K \ A.S)ᶜ) fun v m => pl_not_mem_tame X v m.1, det_part, part_part, ← Set.diff_eq,
      Set.diff_diff_cancel_left A.sub, Aux.fn, ← Units.coe_map, LocalModelProperties.extendByZeroFromUnits_val]
    ring
  refine hasZeta_std crit A m.neat ⟨fun u k => std.le u (m.le u k).1, m.prod, fun a k => ⟨⟨_, full a k⟩, rfl, rfl⟩, .const _,
    fun _ _ => (one_smul ℂ _).symm⟩ cl kc st fun x n => ?_
  have n := (map_ne_zero Q.ι).2 n
  rw [ec, div_ne_zero_iff, sc] at n
  have := full _ (std.le _ (mem_of_nebentypusIndicator_ne_zero (ϰ := ϰ) (left_ne_zero_of_mul n.1)))
  rwa [part_part, Set.inter_eq_left.2 Set.diff_subset] at this

theorem Zeta.exists_sign (s : Bool) : ∃ ε, Z.HasSign s ε := ⟨_, Z.values s⟩

variable {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)} {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]}

theorem Frame.isVec_t {s χ} (pos : ∀ v, (F v).PosOn s 𝒱 (χ.comp (X.inc v))) (hΦ : ∀ v, IsCc (Φ v))
    (h : IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (X.cor 𝒱 ϰ Φ)) :
    X.IsVec (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (toChar χ) (X.t F s 𝒱 χ Φ) := ZetaEigenvalues.isVec_t pos hΦ h

theorem Frame.cor_unit (std : (X.level 𝒱 hU ϰ).IsStd p S ϰ) (h : ∀ a : FiniteAdelicGeneralLinear₂ K N, ∏ v, Φ v (a.map (X.π v)) = nebentypusIndicator U ϰ (part (tame p K)ᶜ a)) :
    IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (X.cor 𝒱 ϰ Φ) ∧ ∀ η, (X.level 𝒱 hU ϰ).IsCo η → hecke U (X.cor 𝒱 ϰ Φ) η = η := by
  suffices X.cor 𝒱 ϰ Φ = ZetaEigenvalues.one (X.level 𝒱 hU ϰ) by rw [this]; exact ⟨ZetaEigenvalues.isCor_one, fun _ => ZetaEigenvalues.hecke_one⟩
  funext a
  rw [Frame.cor, h]
  by_cases t : part (tame p K) a ∈ U
  · rw [← ZetaEigenvalues.nebentypusIndicator_mul₂ (.inl t), AdelicRules.part_mul_compl]
    by_cases m : a ∈ U
    · rw [ZetaEigenvalues.nebentypusIndicator_of_mem₂ m, ← map_inv]; exact (ZetaEigenvalues.one_mem (L := X.level 𝒱 hU ϰ) ⟨a, m⟩).symm
    · rw [ZetaEigenvalues.nebentypusIndicator_of_not_mem m, zero_smul, ZetaEigenvalues.one, dif_neg]; exact m
  · rw [ZetaEigenvalues.nebentypusIndicator_of_not_mem t, zero_mul, zero_smul, ZetaEigenvalues.one, dif_neg]; exact mt (std.prod _ a) t

end ArtinSoluble.L.Op

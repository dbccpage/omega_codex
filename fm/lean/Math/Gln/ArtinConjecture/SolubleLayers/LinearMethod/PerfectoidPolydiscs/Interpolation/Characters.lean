import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.LocalMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
open Loc Blk Chars
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K}
  {A B : Type} [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A]
  [NormedCommRing B] [NormedAlgebra (PadicAlgCl p) B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
  [NormedAlgebra ℂ_[p] B] [IsScalarTower (PadicAlgCl p) ℂ_[p] B]
  (Λ : Legs F) {θ χ : Chars Kˣ ℂ_[p]} {δ : Kˣ →ₜ* Aˣ}

def AgreesWithScalarOnUnits (θ : Chars Kˣ ℂ_[p]) (δ : Kˣ →ₜ* Aˣ) : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → (δ u : A) = algebraMap ℂ_[p] A (θ u)

def pi : Kˣ := .mk0 Λ.U.π Λ.U.ne

theorem exists_ord (u : Kˣ) : ∃ n : ℤ, ‖(u : K)‖ = ‖Λ.U.π‖ ^ n := by
  have pos := norm_pos_iff.2 Λ.U.ne
  obtain ⟨n, l, r⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 u.ne_zero) ((one_lt_inv₀ pos).2 Λ.U.lt)
  rw [inv_zpow'] at l r
  refine ⟨_, r.eq_of_not_lt fun h => l.not_ge ?_⟩
  have := Λ.U.max (u / Λ.U.π ^ (-(n + 1)))
  rw [norm_div, norm_zpow, div_lt_one (by positivity), div_le_iff₀ (by positivity), ← zpow_one_add₀ pos.ne'] at this
  exact (this h).trans_eq (congrArg _ (by ring))

theorem exists_on (θ : Chars Kˣ ℂ_[p]) (x : Aˣ) : ∃ δ : Kˣ →ₜ* Aˣ, AgreesWithScalarOnUnits θ δ ∧ δ (pi Λ) = x := by
  choose o h using exists_ord Λ
  have pos := norm_pos_iff.2 Λ.U.ne
  have eq {u : Kˣ} {n : ℤ} (e : ‖(u : K)‖ = ‖Λ.U.π‖ ^ n) : o u = n := zpow_right_injective₀ pos Λ.U.lt.ne ((h u).symm.trans e)
  let δ := push (algebraMap ℂ_[p] A) (continuous_algebraMap _ _) θ
  let ν : Kˣ →* Aˣ := .mk' (fun u => (x / δ (pi Λ)) ^ o u) fun u w => by
    rw [← zpow_add, eq (n := o u + o w) (by rw [Units.val_mul, norm_mul, h, h, zpow_add₀ pos.ne'])]
  have one (u : Kˣ) (e : ‖(u : K)‖ = 1) : ν u = 1 := (congrArg _ (eq (e.trans (zpow_zero _).symm))).trans (zpow_zero _)
  refine ⟨⟨ν, continuous_of_continuousAt_one ν (EventuallyEq.continuousAt ((LocalCharacterWeights.eventually_norm p K).mono one))⟩ * δ, fun u e => ?_, ?_⟩
  · change (ν u * δ u).1 = _; rw [one u e, one_mul]; rfl
  · change _ ^ o _ * δ _ = _; rw [eq (u := pi Λ) (zpow_one _).symm]; simp

theorem AgreesWithScalarOnUnits.map {δ' : Kˣ →ₜ* Bˣ} (h : AgreesWithScalarOnUnits θ δ) (h' : AgreesWithScalarOnUnits θ δ') (f : A →ₐ[ℂ_[p]] B) (e : f (δ (pi Λ)) = δ' (pi Λ)) (u) : f (δ u) = δ' u := by
  obtain ⟨n, q⟩ := exists_ord Λ u
  have one : ‖(u / pi Λ ^ n).1‖ = 1 := by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, pi, Units.val_mk0, ← q, div_self (norm_ne_zero_iff.2 u.ne_zero)]
  rw [← div_mul_cancel u (pi Λ ^ n)]
  simp only [map_mul, Units.val_mul, h _ one, h' _ one, f.commutes, map_zpow]
  rw [← show Units.map (f : A →* B) (δ (pi Λ)) = δ' (pi Λ) from Units.ext e, ← map_zpow (Units.map (f : A →* B))]; rfl

theorem isLin (f : A →ₐ[ℂ_[p]] B) : IsLin p f.toRingHom := (f.restrictScalars (PadicAlgCl p)).commutes

theorem AgreesWithScalarOnUnits.twist (h : AgreesWithScalarOnUnits θ δ) (χ) : AgreesWithScalarOnUnits (θ * χ) (twist δ (.id _) χ) := fun u e => by simp [h u e]

theorem AgreesWithScalarOnUnits.pos (h : AgreesWithScalarOnUnits θ δ) (a : IsAlg θ) {σ} (le : 1 ≤ integerWeights θ σ) : Pos δ σ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) A
  refine ⟨(integerWeights θ σ).toNat, by omega, ((wt_eq_int_iff δ (integerWeights θ)).2 ?_ σ).trans (by rw [← Int.cast_natCast]; congr 1; omega)⟩
  filter_upwards [(wt_eq_int_iff θ _).1 a, LocalCharacterWeights.eventually_norm p K] with u e n
  rw [h u n, e, ← IsScalarTower.algebraMap_apply]

def plain : Subgroup (Chars Kˣ ℂ_[p]) := .ofDiv {θ | ∃ k, ∀ u : Kˣ, ‖(u : K)‖ = 1 → θ u = algHom k u} ⟨_, 0, fun _ _ => rfl⟩
  fun _ ⟨k, a⟩ _ ⟨l, b⟩ => ⟨k - l, fun u e => by simp [a u e, b u e, algHom, zpow_sub, Finset.prod_mul_distrib]⟩

theorem alg_plain (k : Emb p K → ℤ) : algHom k ∈ plain := ⟨k, fun _ _ => rfl⟩

theorem exists_plain (h : IsLocallyConstant θ) : ∃ n > 0, θ ^ n ∈ plain := by
  have := FiniteDimensional.proper ℚ_[p] K
  let U := ((normHom : K →*₀ ℝ).toMonoidHom.comp (Units.coeHom K)).ker
  have c : IsCompact (U : Set Kˣ) := by
    refine (congrArg IsCompact ?_).mp (Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : K) 1)
      fun x m => (ne_zero_of_mem_unit_sphere ⟨x, m⟩).isUnit)
    exact Set.ext fun u => mem_sphere_zero_iff_norm (a := u.1)
  have : CompactSpace U := isCompact_iff_compactSpace.1 c
  let f := θ.toMonoidHom.comp U.subtype
  have : Finite f.range := (h.comp_continuous (X := U) continuous_subtype_val).range_finite
  exact ⟨Nat.card f.range, Nat.card_pos, 0, fun u e => ((Chars.pow_apply ..).trans
    (congrArg Subtype.val (pow_card_eq_one' (x := f.rangeRestrict ⟨u, e⟩)))).trans (by simp [algHom])⟩

theorem not_plain {n m} (h : Good n m χ) : χ ^ n ∉ plain := fun q => by
  obtain ⟨k, e⟩ : sm χ ^ n ∈ plain := by rw [sm, div_pow]; exact div_mem q (pow_mem (alg_plain _) n)
  obtain ⟨u, one, ne⟩ := h.far
  have := (isAlg_of_smooth (χ := sm χ ^ n) (by rw [funext (Chars.pow_apply _ n)]; exact h.isAlg.smooth.comp (· ^ n))).2
  rw [show integerWeights (sm χ ^ n) = integerWeights (algHom k) from funext fun σ => by rw [integerWeights, integerWeights, wt_congr ((LocalCharacterWeights.eventually_norm p K).mono e)], (isAlg_algHom k).2] at this
  exact ne (by simpa [this, algHom] using e u one)

open BlockBundleRank Filter Topology in
theorem AgreesWithScalarOnUnits.off (h : AgreesWithScalarOnUnits θ δ) (n : θ ∉ plain) : Off δ ∧ ∀ k, Avoids δ (mono k) := by
  have key (k) : Avoids δ (mono k) ∧ Avoids δ (mono k * absK) := by
    obtain ⟨u, one, ne⟩ := not_forall₂.1 (not_exists.1 n k)
    have : IsUnit ((δ u : A) - algebraMap _ A (mono k u)) := by
      rw [h u one, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] A, ← map_sub]
      exact (sub_ne_zero.2 fun e => ne (Units.ext (by simp only [e, algHom_apply, mono, map_prod, map_zpow₀]; rfl))).isUnit.map _
    have a : absK u = 1 := by rw [absK, ← ord, ord_eq_zero.2 one]; simp
    exact ⟨.of_isUnit this, .of_isUnit (u := u) (by rwa [Pi.mul_apply, a, mul_one])⟩
  exact ⟨⟨fun k _ => (key k).1, fun k _ => (key k).2⟩, fun k => (key k).1⟩

theorem approx_clm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] {U : Set (Chars Kˣ ℂ_[p])} (h : Affinoid U) {T : _ → V →L[ℂ_[p]] V} {t}
    (hT : Chars.Hol T) (ht : Approx U t) : Approx U fun χ => T χ (t χ) :=
  (UnifLim.bilin h.unif (ContinuousLinearMap.coeLM ℂ_[p]) ContinuousLinearMap.le_opNorm (hT U h).unif ht.unif).approx

end ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation

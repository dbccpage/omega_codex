import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.RadialClasses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassicalVector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Capelli
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
namespace Lift
open CompactSupportDeRham
variable {N : ℕ} {F : Model 𝔈 K} {𝒱 : Weight N} {χ : Kˣ →ₜ* ℂ_[p]ˣ} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ}
  {A : Type} [CommRing A] [Algebra ℂ_[p] A] {η : Fin N → Kˣ →* Aˣ}

theorem extendByZero_unit (Φ : Kˣ → ℂ_[p]) (u : Kˣ) : ext0 Φ u = Φ u := Units.val_injective.extend_apply ..
theorem extendByZero_of_not_isUnit₂ (Φ : Kˣ → ℂ_[p]) {a : K} (h : ¬ IsUnit a) : ext0 Φ a = 0 := Function.extend_apply' _ _ _ h

theorem isCc_div {Φ : GL (Fin N) K → ℂ_[p]} (h : IsCc Φ) (hχ : IsAlg χ) : IsCc fun g => Φ g / sm χ g.det :=
  ⟨h.smooth.div ((hχ.smooth.comp Units.val).comp_continuous Matrix.GeneralLinearGroup.continuous_det),
    h.compact.mono fun _ k => (div_ne_zero_iff.1 k).1⟩

theorem exists_upper {b : GL (Fin N) K} (h : b.1.BlockTriangular id) : ∃ d, Multivectors.Upper b d :=
  ⟨fun k => .mk0 (b k k) ((Finset.prod_ne_zero_iff (f := fun i => b i i)).1 (Matrix.det_of_upperTriangular h ▸ b.det_ne_zero) k (Finset.mem_univ _)), h, fun _ => rfl⟩

open Classical in
theorem exists_phi (hε : ∀ k, IsLocallyConstant (ε k)) (a : Agree η ε) : ∃ Φ, IsUnitFn η Φ ∧
    ∀ b d, Multivectors.Upper b d → Φ b = if ∀ i j, i < j → ‖b i j‖ ≤ 1 then torusFn ε d else 0 := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨O, hO⟩ : ∃ O : Subring K, ∀ a, a ∈ O ↔ ‖a‖ ≤ 1 := ⟨(NormedField.valuation (K := K)).integer, fun _ => Iff.rfl⟩
  have eO : (O : Set K) = Metric.closedBall 0 1 := Set.ext fun a => (hO a).trans mem_closedBall_zero_iff.symm
  let G : Subgroup (GL (Fin N) K) := (O.matrix (n := Fin N)).toSubmonoid.units
  have cG : IsCompact (G : Set (GL (Fin N) K)) := Submonoid.units_isCompact (IsCompact.matrix (S := (O : Set K)) (eO ▸ isCompact_closedBall _ _))
  have oG : IsOpen (G : Set (GL (Fin N) K)) := Submonoid.isOpen_units (IsOpen.matrix (S := (O : Set K)) (eO ▸ IsUltrametricDist.isOpen_closedBall _ one_ne_zero))
  have det {X : Matrix (Fin N) (Fin N) K} (h : ∀ i j, X i j ∈ O) : X.det ∈ O ∧ ∀ i j, X.adjugate i j ∈ O := by
    rw [show X = O.subtype.mapMatrix (.of fun i j => ⟨_, h i j⟩) from rfl, ← RingHom.map_det, ← RingHom.map_adjugate]
    exact ⟨Subtype.prop _, fun _ _ => Subtype.prop _⟩
  have mem {b d} (h : Multivectors.Upper b d) : b ∈ G ↔ (∀ i j, i < j → ‖b i j‖ ≤ 1) ∧ ∀ k, ‖(d k : K)‖ = 1 := by
    have e : ‖b.1.det‖ = ∏ k, ‖(d k : K)‖ := by simp only [Matrix.det_of_upperTriangular h.1, h.2, norm_prod]
    refine ⟨fun m => ⟨fun i j _ => (hO _).1 (m.1 i j), fun k => ?_⟩, fun m => ?_⟩
    · have le (k) : ‖(d k : K)‖ ≤ 1 := h.2 k ▸ (hO _).1 (m.1 k k)
      have := (hO _).1 (det (X := (b⁻¹).1) m.2).1
      rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 b.det_ne_zero), e,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)] at this
      exact (le k).antisymm (this.trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => le k)))
    · have int (i j) : b i j ∈ O := by
        rcases lt_trichotomy i j with l | rfl | l
        exacts [(hO _).2 (m.1 i j l), h.2 i ▸ (hO _).2 (m.2 i).le, h.1 l ▸ zero_mem O]
      refine ⟨int, fun i j => show (b⁻¹).1 i j ∈ O from ?_⟩
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
      exact O.mul_mem (by rw [hO, norm_inv, e, Finset.prod_eq_one fun k _ => m.2 k, inv_one]) ((det int).2 i j)
  let Φ := (G : Set (GL (Fin N) K)).indicator fun g => ∏ k, ext0 (unitFn (ε k)) (g k k)
  have val {b d} (h : Multivectors.Upper b d) : Φ b = if b ∈ G then torusFn ε d else 0 := by
    simp only [Φ, Set.indicator_apply, h.2, extendByZero_unit, torusFn, SetLike.mem_coe]
  refine ⟨Φ, ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, .intro cG fun _ h => Set.indicator_of_notMem h _⟩, G,
    fun b d h => ⟨fun m => ?_, fun m => (val h).trans (if_neg m)⟩⟩, fun b d h => ?_⟩
  · have l : ∀ᶠ x in 𝓝 g, x ∈ G ↔ g ∈ G := by
      rw [← map_mul_left_nhds_one, eventually_map]
      filter_upwards [oG.mem_nhds G.one_mem] with x h using G.mul_mem_cancel_right h
    have l' (k) : IsLocallyConstant (ext0 (unitFn (ε k))) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      have z (y : K) (h : ‖y‖ < 1) : ext0 (unitFn (ε k)) y = 0 := by
        by_cases u : IsUnit y
        exacts [(extendByZero_unit _ u.unit).trans (if_neg h.ne), extendByZero_of_not_isUnit₂ _ u]
      rcases eq_or_ne x 0 with rfl | n
      · filter_upwards [Metric.ball_mem_nhds _ one_pos] with y h; rw [z y (mem_ball_zero_iff.1 h), z 0 (by simp)]
      · obtain ⟨u, rfl⟩ := n.isUnit
        rw [← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map]
        simpa only [extendByZero_unit] using (isCc_unitFn (hε k)).1.eventually_eq u
    filter_upwards [l, eventually_all.2 fun k => ((l' k).comp_continuous (Units.continuous_val.matrix_elem k k)).eventually_eq g] with x u v
    simp only [Function.comp_apply] at v
    simp only [Φ, Set.indicator_apply, SetLike.mem_coe, u, v]
  · rw [val h, if_pos m, torusFn, ← Finset.prod_smul]
    refine Finset.prod_eq_one fun k _ => ?_
    have u := ((mem h).1 m).2 k
    rw [a k _ u, unitFn, if_pos u, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ (Units.ne_zero _)]
  · rw [val h]
    by_cases u : ∀ k, ‖(d k : K)‖ = 1
    · exact if_congr ((mem h).trans (and_iff_left u)) rfl rfl
    · obtain ⟨k, u⟩ := not_forall.1 u
      rw [show torusFn ε d = 0 from Finset.prod_eq_zero (Finset.mem_univ k) (if_neg u), ite_self, ite_self]

theorem radialConst_crit (w s) : radialConst Λ w (fun j : LegIndex F N => F.emb (s, j.2)) 1 = ∏ σ, 𝔈.per s (side σ) ^ (-(N * w σ)) := by
  refine Finset.prod_congr rfl fun σ _ => ?_
  simp only [Pi.one_apply, Units.val_one, map_one, one_div, Finset.prod_inv_distrib, Fintype.prod_prod_type, Legs.prod_per, Finset.prod_const,
    Finset.card_fin]
  rw [mul_pow, mul_inv_rev, mul_inv_cancel_left₀ (pow_ne_zero _ (Λ.c_ne σ)), zpow_neg, zpow_mul, zpow_natCast, inv_zpow]

theorem allPos_high (h : AllPos 𝒱.low χ) : AllPos (high 𝒱) χ :=
  ⟨h.1, fun σ => by have := (isGreatest_high 𝒱).2 𝒱.isLeast.1; have := h.2 σ; omega⟩

theorem Data.crit (D : Data 𝔅 N) (J : Proj ε) (hε : ∀ k, IsLocallyConstant (ε k)) (a : Agree η ε)
    (hΔ : IsUnit (MonoidAlgebra.lift ℂ_[p] _ _ (torusPairCharacter₂ η) (Delta D.u D.L))) {c} {b : _ → _}
    (hb : ∀ ϑ : Kˣ →ₜ* ℂ_[p]ˣ, IsLocallyConstant ϑ → 𝔅.IsDiag ε ϑ c (b ϑ)) {s κ c'} (hκ : IsKappa F 𝒱 s κ c') {Φ} (hΦ : IsCc Φ) :
    ∃ ζ : A, (IsUnitFn η Φ → IsUnit ζ) ∧ ∀ χ, AllPos 𝒱.low χ → ∀ Z ∈ etaForms F 𝒱 η χ,
      Z (F.tM s 𝒱 χ Φ) = ζ * weightFactorial F 𝒱 s χ * c' • Z (D.v 𝒱 J b (χ * algHom fun _ => high 𝒱) (fun j => F.emb (s, j.2)) 1) := by
  classical
  obtain ⟨Φ₀, h0, val⟩ := exists_phi hε a
  obtain ⟨ζ, uζ, hζ⟩ := h0.exists_ratio hΦ
  obtain ⟨δ, hδ⟩ := hΔ.pow 3
  refine ⟨ζ * δ⁻¹.1 * algebraMap ℂ_[p] A (c s), fun h => ((uζ h).mul δ⁻¹.isUnit).mul ((c s).isUnit.map _), fun χ hχ Z hZ => ?_⟩
  have pos : F.PosOn s 𝒱 χ := ⟨hχ.1, fun _ => hχ.2 _⟩
  have hϑ := hχ.1.smooth
  have act := classVectorLinearMap_equivariant 𝒱 D (allPos_high hχ)
  have key {Φ} (hΦ : IsCc Φ) : Z (F.tM s 𝒱 χ Φ) = ((weightFactorial F 𝒱 s χ : ℂ_[p]) * ∏ σ, 𝔈.per s (side σ) ^ (-(N * (integerWeights χ σ + high 𝒱)))) •
      (δ⁻¹.1 * (Z ∘ₗ classVectorLinearMap F 𝒱 (integerWeights χ)) ((D.Y hϑ).can J ((D.Y hϑ).r (cls _ _ (κ fun g => Φ g / sm χ g.det))))) := by
    rw [(isForm hZ (D.Y hϑ).smooth _ act).can a, ← hδ, Units.inv_mul_cancel_left, hκ.vec Φ hΦ χ hχ, map_smul, LinearMap.comp_apply,
      classVectorLinearMap_eq 𝒱 (allPos_high hχ).2 (is (hκ.closed _ (isCc_div hΦ hχ.1)))]
  refine (hζ (fun Φ => Z (F.tM s 𝒱 χ Φ)) ⟨fun Φ Ψ u v => ?_, fun c Φ u => ?_, fun Φ (u : IsCc Φ) g d g' d' x y => ?_, fun Φ u z => ?_⟩).trans ?_
  · rw [← map_add]; exact congrArg Z (funext₂ fun i j => DFunLike.ext _ _ fun a => congrFun₃ (pos.t_add u v) a i j)
  · rw [← map_smul]; exact congrArg Z (funext₂ fun i j => DFunLike.ext _ _ fun a => congrFun₃ (pos.t_smul u c) a i j)
  · simp only [← translate_testVector pos u]
    refine hZ _ (level_of_smooth ?_) g d g' d' x y
    rw [hκ.vec Φ u χ hχ, ← classVectorLinearMap_eq 𝒱 (allPos_high hχ).2 (is (hκ.closed _ (isCc_div u hχ.1))), ← map_smul]
    simp only [← act]
    exact ((D.Y hϑ).smooth _).mono fun g e => congrArg _ e
  · obtain ⟨k, -⟩ := 𝒱.isLeast.1
    have tri {Φ : GL (Fin N) K → ℂ_[p]} (u : IsCc Φ) (z : ∀ b : GL (Fin N) K, b.1.BlockTriangular id → Φ b = 0) := hκ.tri _ (isCc_div u hχ.1) 0 (fun _ => ⟨.const 0, .zero⟩) fun g t => by
      obtain ⟨d, h⟩ := exists_upper t
      rw [z g t, zero_div, Set.indicator_apply, Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h.2, extendByZero_unit]; rfl), ite_self]
    have u0 : IsCc ((0 : ℂ_[p]) • Φ) := by rw [zero_smul]; exact ⟨.const 0, .zero⟩
    obtain ⟨r, e, e'⟩ := ((tri u z).and (tri u0 fun _ _ => zero_mul _)).exists
    have := e.sub e'
    rw [sub_sub_sub_cancel_right] at this
    rw [key u, ((D.isY_r hϑ (is (hκ.closed _ (isCc_div u hχ.1)))).eq_iff (D.isY_r hϑ (is (hκ.closed _ (isCc_div u0 hχ.1))))).1 this, ← key u0, ← Z.map_zero]
    exact congrArg Z (funext₂ fun i j => DFunLike.ext _ _ fun a => congrFun₃ ((pos.t_smul u 0).trans (zero_smul _ _)) a i j)
  · obtain ⟨r, e, e'⟩ := ((hκ.tri _ (isCc_div h0.1 hχ.1) (fun k => unitFn (ε k * sm χ)) (fun k => isCc_unitFn ((hε k).mul hϑ)) fun g t => by
      obtain ⟨d, h⟩ := exists_upper t
      simp only [val g d h, upper_det h, Set.indicator_apply, Set.mem_setOf_eq, h.2, extendByZero_unit, ite_div, zero_div, torusFn, map_prod, Units.coe_prod,
        ← Finset.prod_div_distrib, unitFn]
      simp only [div_eq_mul_inv, ← mul_inv]; rfl).and ((hb _ hϑ).crit s)).exists
    have := e.add (e'.smul c')
    rw [smul_sub, sub_add_sub_cancel] at this
    rw [key h0.1, ((D.isY_r hϑ (is (hκ.closed _ (isCc_div h0.1 hχ.1)))).eq_iff (((is ((hb _ hϑ).closed _)).smul _).smul _)).1 this,
      D.v_shift 𝒱 J b hχ.1, radialConst_crit, Data.h, dif_pos hϑ, show blockProd (1 : LegIndex F N → Kˣ) = 1 from funext fun _ => Finset.prod_const_one]
    simp only [inv_one, Pi.one_apply, Finset.prod_const_one, Prod.mk_one_one, map_one, Units.val_one, one_mul, one_smul, Module.End.one_apply,
      map_smul, LinearMap.comp_apply]
    simp only [Algebra.smul_def, map_mul, map_natCast]; ring
end ArtinSoluble.L.BerkovichSpaces.Lift

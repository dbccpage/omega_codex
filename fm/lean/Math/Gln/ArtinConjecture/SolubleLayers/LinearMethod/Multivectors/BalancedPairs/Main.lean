import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.OneBlock
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Loc Function
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {χ ψ : Chars Kˣ ℂ_[p]}
attribute [local instance] Vec.CoefficientExtension₂.ultra

theorem root_mem {A : Type} [CommRing A] [Algebra ℂ_[p] A] [IsLocalRing A] {x : A} (h : IsOfFinOrder x) : ∃ z, algebraMap ℂ_[p] A z = x := by
  classical
  obtain ⟨n, n0, e⟩ := h.exists_pow_eq_one
  have := NeZero.of_pos n0
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n
  have k := congrArg (Polynomial.aeval x) (Polynomial.X_pow_sub_one_eq_prod n0 r)
  simp only [map_sub, map_pow, Polynomial.aeval_X, e, map_one, sub_self, map_prod, Polynomial.aeval_C] at k
  obtain ⟨z, m, u⟩ : ∃ z ∈ Polynomial.nthRootsFinset n (1 : ℂ_[p]), ¬ IsUnit (x - algebraMap _ A z) := by
    by_contra! q
    exact (IsUnit.prod_iff.2 q).ne_zero k.symm
  rw [← Finset.mul_prod_erase _ _ m] at k
  refine ⟨z, (sub_eq_zero.1 ((IsUnit.prod_iff.2 fun y h => ?_).mul_left_eq_zero.1 k.symm)).symm⟩
  refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (b := -(x - algebraMap _ A z)) ?_).resolve_right (by rwa [IsUnit.neg_iff])
  convert (sub_ne_zero.2 (Finset.ne_of_mem_erase h).symm).isUnit.map (algebraMap _ A) using 1
  rw [map_sub]; ring

theorem exists_const {A : Type} [NormedCommRing A] [Algebra ℂ_[p] A] [IsLocalRing A] {η : Kˣ →ₜ* Aˣ} (h : IsLocallyConstant η) :
    ∃ φ : Chars Kˣ ℂ_[p], IsLocallyConstant φ ∧ Pro φ ∧ (Kills η → ∀ u : Kˣ, ‖(u : K)‖ = 1 → algebraMap ℂ_[p] A (φ u) = η u) := by
  obtain ⟨G, _, _, _, E, S, hS⟩ := Vec.exists_isUniv K
  obtain ⟨s, hs⟩ := hS.exists_sec
  have inj := (algebraMap ℂ_[p] A).injective
  have lc : IsLocallyConstant fun g => (η (s g) : A) := (h.comp_continuous (map_continuous s)).comp _
  choose f e using fun g => root_mem (p := p) (x := (η (s g) : A)) ((Units.coeHom A).isOfFinOrder <| (finite_powers (a := η (s g))).1 ((h.comp_continuous (map_continuous s)).range_finite.subset (by
    rintro _ ⟨n, rfl⟩; exact ⟨g ^ n, by simp⟩)))
  have lf : IsLocallyConstant f := .desc _ _ (by simpa only [comp_def, e]) inj
  let φ := Chars.ofHom ⟨⟨f, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ lf.continuous
  have pro := pro_comp φ S.π
  refine ⟨φ.comp S.π, .desc _ Units.val (lf.comp_continuous (map_continuous S.π)) Units.val_injective, pro, fun k => ?_⟩
  exact fun u n => congrArg Units.val (Kills.ext (f := (Units.map (algebraMap ℂ_[p] A).toMonoidHom).comp (φ.comp S.π).toMonoidHom) (g := η.toMonoidHom)
    (fun a m x y => (congrArg (Units.map _) (pro.kills a m x y)).trans (map_one _)) k (fun v l => Units.ext ((e _).trans (congrArg (η · |>.1) (hs v l)))) u n)

theorem of_high {k : ℕ} (h : High k χ) : IsAlg χ ∧ ∀ σ, k < integerWeights χ σ := by
  choose w l e using h
  obtain ⟨a, b⟩ := isAlg_of_wt (χ := χ) (k := (w ·)) (by simpa using e)
  exact ⟨a, by simpa [b] using l⟩

theorem fac_pow (W : Basic) {w : ℤ} (h : W.top < w) : ((W.top + w - 1).toNat.factorial : ℂ_[p]) ^ W.N = W.poly (w : ℂ_[p]) * W.fac w := by
  rw [Basic.poly, Basic.fac, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Fin.prod_const]
  refine Finset.prod_congr rfl fun j _ => ?_
  have a : 0 < W.wt j + w := by have : (0 : ℤ) ≤ j * W.κ := by positivity
                                unfold Basic.wt; omega
  have b : W.wt j ≤ W.top := by
    have : j.1 * W.κ ≤ 2 * W.top := (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.2)).trans (mul_assoc ..).le
    unfold Basic.wt; zify at this; omega
  generalize (W.top : ℤ) = t at b
  induction t, b using Int.le_induction with
  | base => simp
  | succ t l ih =>
    rw [show (t + 1 + w - 1).toNat = (t + w - 1).toNat + 1 by omega, Nat.factorial_succ, Nat.cast_mul, ih,
      show Finset.Ico (W.wt j) (t + 1) = insert t (.Ico (W.wt j) t) by ext; simp; omega, Finset.prod_insert (by simp), mul_assoc,
      ← Int.cast_natCast (_ + 1), ← Int.cast_add]
    congr 2; omega

theorem size_eq {W : Basic} {𝒱 : Weight W.N} (h : 𝒱.IsBasic W) (F : Model 𝔈 K) (e : ∀ σ, integerWeights ψ σ = W.top + integerWeights χ σ) :
    Vec.size .one ψ * W.N = Vec.size 𝒱 χ + Module.finrank ℚ_[p] K * W.top * W.N := by
  have c : Fintype.card (Emb p K) = 2 * (F.m + 1) := (Fintype.card_congr F.emb).symm.trans (by simp)
  have k {W : Basic} {𝒱 : Weight W.N} (h : 𝒱.IsBasic W) (χ : Chars Kˣ ℂ_[p]) : Vec.size 𝒱 χ = W.N * (∑ σ, integerWeights χ σ - (F.m + 1)) := by
    refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
    simp only [h.doubledWeightSize_eq_size, Basic.size, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, c]
    ring
  rw [k h, show Vec.size .one ψ = 1 * _ from k Weight.isBasic_one ψ, ← AlgHom.card ℚ_[p] K (PadicAlgCl p)]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  ring

set_option maxHeartbeats 600000 in
theorem balanced [HasQuad K] (h7 : 7 ≤ p) {W : Basic} {𝒱 : Weight W.N} (h𝒱 : 𝒱.IsBasic W) {F : Model 𝔈 K} (vec : Vec.Vectors F 𝒱) {Fr : Blk.Frame K}
    (D : Blk.Bd Fr) (hκ : (∃ ζ : K, IsPrimitiveRoot ζ p) → CharacterCase.Scales Fr 𝔈.toRoots 1) : Balanced W F Fr vec.u D := by
  intro mu C A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η ϰ smooth cen
  have : IsScalarTower (PadicAlgCl p) ℂ_[p] A := .to₁₂₄ _ _ C _
  by_cases kill : ∀ i, Kills (η i)
  swap
  · exact ⟨1, 0, .const 1, fun _ => one_ne_zero, by simp, .of_forall fun x _ h => (kill fun i a k b c => (h a k b c).2 i).elim⟩
  choose φ lc pro eq using fun i => exists_const (p := p) (smooth i)
  replace eq := fun i => eq i (kill i)
  have nm (a : (Z2 p)ˣ) : ‖(a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom : K)‖ = 1 := by
    rw [show (a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom : K) = Vec.ofUnramifiedQuadraticIntegers F a from rfl]; exact Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers F a
  have hϰ (a : (Z2 p)ˣ) : ∏ i, (φ i (a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom) : ℂ_[p]) = ϰ a := (algebraMap ℂ_[p] A).injective <| by
    rw [← cen, map_prod]; exact Finset.prod_congr rfl fun i _ => eq i (a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom) (nm a)
  have fin : IsOfFinOrder ϰ := by
    obtain ⟨G, _, _, _, E, S, hS⟩ := Vec.exists_isUniv K
    obtain ⟨s, hs⟩ := hS.exists_sec
    have fin (i) := Chars.isOfFinOrder_of_eventually (χ := (φ i).comp s) (by simpa using ((lc i).comp_continuous (map_continuous s)).eventually_eq 1)
    have := Finset.prod_induction (s := .univ) (fun i => (φ i).comp s) IsOfFinOrder (fun _ _ => .mul) .one fun i _ => fin i
    convert (MonoidHom.mk' (fun δ : Chars G ℂ_[p] => (δ.comp S.π).toMonoidHom.comp (Units.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom)) fun _ _ => rfl).isOfFinOrder this
    refine MonoidHom.ext fun a => Units.ext (.trans ?_ (congrArg Units.val (Chars.prod_apply _ _ (S.π (a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom))).symm))
    rw [← hϰ, Units.coe_prod]
    have k (i) := (pro i).lifts hs (a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom) (nm a)
    simp only [k, Algebra.algebraMap_self_apply]
  obtain ⟨m, β, hol, ne, same, H⟩ := rank_one C A h7 mu F D (hκ mu)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = algHom fun _ : Emb p K => (W.top : ℤ) := ⟨_, rfl⟩
  have aτ := hτ ▸ isAlg_algHom fun _ : Emb p K => (W.top : ℤ)
  have aφ (i) := isAlg_of_smooth (lc i)
  have aψ (i) := aτ.1.mul (aφ i).1
  let r (t n) (χ : Chars Kˣ ℂ_[p]) := vec.u t ϰ n χ / (weightFactorial₂ W t χ * ∏ i, m t n (τ * φ i * χ) * (τ Blk.primeUnit₂ : ℂ_[p]) ^ (n / 2))
  refine ⟨fun χ => ∏ i, β (up C (τ * φ i) * χ), fun t n χ => algebraMap C A ((∏ i, β (up C (τ * φ i * χ))) * algebraMap _ C (r t n χ)),
    .prod _ fun i _ => hol.translate _, fun _ => Finset.prod_ne_zero_iff.2 fun _ _ => ne _, fun t n χ χ' k => ?_, ?_⟩
  · have this (i) := same (τ * φ i * χ) (τ * φ i * χ') fun u n => congrArg (_ * ·) (k u n)
    simp only [r, this, weightFactorial₂, weights_congr_units k, vec.isScalars.congr t ϰ n χ χ' k]
  filter_upwards [eventually_all.2 fun i => far_mul (aψ i).1 (.mul (hτ ▸ pro_norm mu _) (pro i)) H, vec.isScalars.product ϰ fin, far_isFar 𝔈 K]
    with x H prod ⟨j, f⟩ high _
  obtain ⟨ax, pos⟩ := of_high high
  have w (σ) : integerWeights (τ * x.χ) σ = W.top + integerWeights x.χ σ := by rw [(aτ.1.mul ax).2, aτ.2]; rfl
  have wi (i) : integerWeights (τ * φ i * x.χ) = integerWeights (τ * x.χ) := by rw [((aψ i).1.mul ax).2, (aψ i).2, (aφ i).2, add_zero, (aτ.1.mul ax).2]
  choose m0 sq ratio using fun i => H i fun σ => by have := pos σ; rw [wi, w]; omega
  have hr (t) : vec.u t ϰ x.n x.χ = r t x.n x.χ * (weightFactorial₂ W t x.χ * ∏ i, m t x.n (τ * φ i * x.χ) * (τ Blk.primeUnit₂ : ℂ_[p]) ^ (x.n / 2)) :=
    (div_mul_cancel₀ _ (by simp [Finset.prod_eq_zero_iff, m0, weightFactorial₂, Basic.fac, Nat.factorial_ne_zero])).symm
  clear_value r
  refine ⟨?_, fun t z alt => ?_⟩
  · replace prod := prod fun s => ⟨ax, fun i => by have := pos (F.emb (s, i)); rw [h𝒱.low]; omega⟩
    have g (i) : Vec.gauss F ⟨x.n, x.η, τ * φ i * x.χ⟩ = φ i (x.η₂.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom) * Vec.gauss F x := by
      simp only [Vec.gauss, auxCharacterMap_mul_of_isAlg (aψ i).1 ax, auxCharacterMap_mul_of_isAlg aτ.1 (aφ i).1, sm_eq_of_isLocallyConstant (lc i)]
      rw [hτ, sm_algHom_eq_one, one_mul]; exact mul_left_comm ..
    have sz (i) : Vec.size .one (τ * φ i * x.χ) = Vec.size .one (τ * x.χ) := by rw [Vec.size, wi]; rfl
    have a : (∏ σ, ((integerWeights (τ * x.χ) σ - 1).toNat.factorial : ℂ_[p])) ^ W.N = W.P p x.χ * (weightFactorial₂ W true x.χ * weightFactorial₂ W false x.χ) := by
      rw [← Nat.cast_mul, weightFactorial₂, weightFactorial₂, prod_types, Nat.cast_prod, Basic.P, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun σ _ => by rw [w, fac_pow W (pos σ), ax σ]
    have b : ((p : ℂ_[p]) ^ (x.n * Vec.size .one (τ * x.χ))) ^ W.N = (p : ℂ_[p]) ^ (x.n * Vec.size 𝒱 x.χ) * (τ Blk.primeUnit₂ : ℂ_[p]) ^ (2 * (x.n / 2) * W.N) := by
      rw [← zpow_natCast, ← zpow_mul, mul_assoc, size_eq h𝒱 F w, mul_add, zpow_add₀ (mod_cast hp.out.ne_zero), hτ, algHom_const,
        Nat.two_mul_div_two_of_even f.even, show ((Blk.primeUnit₂ : Kˣ) : K) = algebraMap ℚ_[p] K p from (map_natCast _ p).symm, Algebra.norm_algebraMap, map_pow, map_natCast]
      congr 1
      simp only [zpow_mul, zpow_natCast]; ring
    rw [← map_prod, Fintype.prod_bool, mul_mul_mul_comm, ← _root_.sq, ← Finset.prod_pow, IsScalarTower.algebraMap_apply ℂ_[p] C A]
    simp only [sq, ← map_prod, ← map_mul]
    congr 2
    simp only [hr, g, sz, wi, Finset.prod_mul_distrib, Fin.prod_const, hϰ, a, b] at prod ⊢
    linear_combination W.P p x.χ * prod
  have val (i u) : (blk₁ W (η i) x.χ u : A) = algebraMap ℂ_[p] A (τ u) * η i u * algebraMap ℂ_[p] A (x.χ u) := by
    rw [Blk.twist_apply, mul_comm (η i), ← Finset.prod_pow]
    let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] A
    refine congrArg (· * (η i u : A) * _) ((LocalCharacterWeights.coe_prod_char (A := A) (fun _ : Emb p K => (W.top : ℤ)) u).trans ?_)
    rw [IsScalarTower.algebraMap_apply _ ℂ_[p] A, hτ, ← LocalCharacterWeights.coe_prod_char]; rfl
  rw [ratio_det (fun i => ratio i t (blk₁ W (η i) x.χ) fun u n => by rw [val, ← eq i u n, ← map_mul, ← map_mul]; rfl) (enum K) (enum_bijective K) z alt, hr]
  generalize z _ = y
  simp only [val, ← IsScalarTower.algebraMap_apply ℂ_[p] C A, Algebra.smul_def, map_mul, map_prod, map_pow, map_natCast, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const]
  ring

end ArtinSoluble.L.Multivectors.BalancedPairs

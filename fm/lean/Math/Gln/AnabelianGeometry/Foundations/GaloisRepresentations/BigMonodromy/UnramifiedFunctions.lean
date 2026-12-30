import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.FrobeniusElements
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.ContinuousUnramifiedFunctions
open HE ComplexPowerSumRoots FrobeniusMeanData MonodromyRankBound MonodromyRootsOfUnity LocalSystemEquidistribution FrobeniusDegreeDensity FrobeniusElementExistence₄
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
variable (ka kb l) in
def ContinuousUnramifiedFunctions₂ (a : A) : Subalgebra (PadicAlgCl l) (FractionFieldGaloisGroup A → PadicAlgCl l) where
  carrier := {f | Continuous f ∧ (∃ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K ∧ ∀ g, f g ∈ K) ∧ ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z 0 g → f g = f 1}
  add_mem' := fun ⟨h1, ⟨K, _, h2⟩, h3⟩ ⟨k1, ⟨L, _, k2⟩, k3⟩ => ⟨h1.add k1, ⟨K ⊔ L, inferInstance, fun g => add_mem (le_sup_left (a := K) (h2 g)) (le_sup_right (a := K) (k2 g))⟩,
    fun z hz g hg => by rw [Pi.add_apply, h3 z hz g hg, k3 z hz g hg]; rfl⟩
  mul_mem' := fun ⟨h1, ⟨K, _, h2⟩, h3⟩ ⟨k1, ⟨L, _, k2⟩, k3⟩ => ⟨h1.mul k1, ⟨K ⊔ L, inferInstance, fun g => mul_mem (le_sup_left (a := K) (h2 g)) (le_sup_right (a := K) (k2 g))⟩,
    fun z hz g hg => by rw [Pi.mul_apply, h3 z hz g hg, k3 z hz g hg]; rfl⟩
  algebraMap_mem' := fun x => ⟨continuous_const, ⟨IntermediateField.adjoin _ {x}, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
    fun _ => IntermediateField.mem_adjoin_simple_self _ x⟩, fun _ _ _ _ => rfl⟩
def fr (n : ℕ) (z : A →ₐ[ka] kb) : FractionFieldGaloisGroup A := if h : ∃ g, Frb z n g then h.choose else 1
variable (ka kb) in
def fs (a : A) (n : ℕ) : Finset (A →ₐ[ka] kb) := if h : (RationalPointsOfBasicOpen ka kb a n).Finite then h.toFinset else ∅
variable (ka kb) in
def fm (a : A) (io : PadicAlgCl l →+* ℂ) (F : FractionFieldGaloisGroup A) (D : ℕ) : FrobeniusMeanData₂ (PadicAlgCl l) (FractionFieldGaloisGroup A) where
  io := io
  Al := ContinuousUnramifiedFunctions₂ ka kb l a
  N := G0 A
  F := F
  Fr := {g | ∃ n, 1 ≤ n ∧ ∃ z : A →ₐ[ka] kb, z a ≠ 0 ∧ Frb z n g}
  av n := (((Nat.card ka : ℂ) ^ n) ^ D)⁻¹ • ∑ z ∈ fs ka kb a n, LinearMap.proj (fr n z)
def du {G E ι : Type} [Group G] [Field E] [Fintype ι] [DecidableEq ι] (Φ : G →* Matrix ι ι E) : G →* Matrix ι ι E where
  toFun g := (Φ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp
theorem isAlgebraic_kc (A : Type) [CommRing A] [IsDomain A] : Algebra.IsAlgebraic A (FractionFieldClosure A) :=
  (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing A)).2 inferInstance
theorem nonempty_algEquiv_kc (B L : Type) [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra B L] [h : Algebra.IsAlgebraic B L] (hi : Function.Injective (algebraMap B L)) :
    Nonempty (L ≃ₐ[B] FractionFieldClosure B) := by
  have := (faithfulSMul_iff_algebraMap_injective B L).2 hi
  have := (faithfulSMul_iff_algebraMap_injective B (FractionFieldClosure B)).2 ((algebraMap (FractionRing B) (FractionFieldClosure B)).injective.comp (IsFractionRing.injective B _))
  have : IsAlgClosure B L := ⟨inferInstance, h⟩
  have : IsAlgClosure B (FractionFieldClosure B) := ⟨inferInstance, isAlgebraic_kc B⟩
  exact ⟨IsAlgClosure.equiv B _ _⟩
variable {a : A} {io : PadicAlgCl l →+* ℂ} {F : FractionFieldGaloisGroup A} {D : ℕ}
theorem map_inv_eq_one_of_frobenius_degree_zero {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : FractionFieldGaloisGroup A →* Matrix ι ι (PadicAlgCl l)} (h : ∀ x y, (fun g => Φ g x y) ∈ ContinuousUnramifiedFunctions₂ ka kb l a) (z : A →ₐ[ka] kb) (hz : z a ≠ 0) (g) (hg : Frb z 0 g) :
    Φ g⁻¹ = 1 := by
  have : Φ g = Φ 1 := Matrix.ext fun x y => (h x y).2.2 z hz g hg
  rw [← mul_one (Φ g⁻¹), ← map_one Φ, ← this, ← map_mul, inv_mul_cancel, this]
theorem entry_inv_mem_of_entry_mem {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : FractionFieldGaloisGroup A →* Matrix ι ι (PadicAlgCl l)} (h : ∀ x y, (fun g => Φ g x y) ∈ ContinuousUnramifiedFunctions₂ ka kb l a) (x y) : (fun g => Φ g⁻¹ x y) ∈ ContinuousUnramifiedFunctions₂ ka kb l a :=
  ⟨(h x y).1.comp continuous_inv, (h x y).2.1.imp fun _ k => ⟨k.1, fun _ => k.2 _⟩, fun z hz g hg => by simp [map_inv_eq_one_of_frobenius_degree_zero h z hz g hg]⟩
def ofS (R : LadicGaloisSystem l A) : FractionFieldGaloisGroup A →* Matrix (Fin R.d) (Fin R.d) (PadicAlgCl l) := du ((Units.coeHom _).comp R.ρ)
theorem simple_ofSystem {R : LadicGaloisSystem l A} (h : R.Simple) : SpansMatrixAlgebra (ofS R) := by
  refine ⟨⟨⟨0, h.1⟩⟩, ?_⟩
  have : Set.range (ofS R) = (transposeLinearEquiv _ _ (PadicAlgCl l) _).toLinearMap '' Set.range fun g => (R.ρ g).val := by
    rw [← Set.range_comp, ← inv_surjective.range_comp]; ext; simp [ofS, du]
  rw [this, Submodule.span_image, h.2, Submodule.map_top, LinearEquiv.range]
theorem de_fm_iff_deg (hF : Deg ka F 1) {n g} : HasFrobeniusDegree₄ (fm ka kb a io F D) n g ↔ Deg ka g n := by
  have := deg_pow hF n
  rw [one_mul] at this
  exact ⟨by rintro ⟨h, hh, rfl⟩; exact deg_mul this (deg_zero.2 hh), fun h => ⟨_, geo_of this h, (mul_inv_cancel_left _ _).symm⟩⟩
variable (hp : Pts) (hb : Base ka kb l) (h : Nice ka A a)
include hb in
theorem tp (hF : Deg ka F 1) : ContinuityAndFrobeniusDensity (fm ka kb a io F D) := by
  have := hb.1
  exact ⟨fun f hf => hf.1, by simpa only [de_fm_iff_deg hF] using dense le_rfl hF⟩
include hp hb h
theorem tr_eq_trace_ofSystem {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {n g} (hg : Frb z n g) : R.tr n z = (ofS R g).trace :=
  (tr_eq hp hb h hR hz hg).trans (trace_transpose _).symm
theorem ev_eq_roots_charpoly_ofSystem {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) {z : A →ₐ[ka] kb} (hz : z a ≠ 0) {n g} (hg : Frb z n g) : R.ev n z = (ofS R g).charpoly.roots :=
  (ev_eq hp hb h hR hz hg).trans (congrArg _ (charpoly_transpose _).symm)
theorem good_ofSystem_of_pure_weight_zero {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) (hP : R.Pure kb ka a io 0) : (fm ka kb a io F D).Good (ofS R) := by
  refine ⟨fun x y => entry_inv_mem_of_entry_mem (Φ := (Units.coeHom _).comp R.ρ) (fun x y => ⟨R.cont x y, R.fin.imp fun _ k => ⟨k.1, fun _ => k.2 _ _ _⟩, fun z hz g hg => by simp [hR z hz g hg]⟩) y x, ?_⟩
  rintro g ⟨n, hn, z, hz, hg⟩ x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have := hP n hn z hz y (ev_eq_roots_charpoly_ofSystem hp hb h hR hz hg ▸ hy)
  show ‖io y‖ = 1
  simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using this)
theorem fr_spec {n} {z : A →ₐ[ka] kb} (hz : z ∈ RationalPointsOfBasicOpen ka kb a n) : Frb z n (fr n z) := by
  rw [fr, dif_pos (exists_Frb_of_mem_PQ hp hb h hz)]; exact (exists_Frb_of_mem_PQ hp hb h hz).choose_spec
omit hp hb h in
theorem frobeniusMean_eq_inv_mul_sum (n f) : (fm ka kb a io F D).av n f = (((Nat.card ka : ℂ) ^ n) ^ D)⁻¹ * ∑ z ∈ fs ka kb a n, f (fr n z) := by simp [fm]
omit hp hb h [IsDomain A] in
theorem of_fs {n} {z : A →ₐ[ka] kb} (hz : z ∈ fs ka kb a n) : z ∈ RationalPointsOfBasicOpen ka kb a n := by
  unfold fs at hz; split_ifs at hz <;> simp_all
theorem hav (hF : Deg ka F 1) (n f f') (e : ∀ g, HasFrobeniusDegree₄ (fm ka kb a io F D) n g → f g = f' g) : (fm ka kb a io F D).av n f = (fm ka kb a io F D).av n f' := by
  rw [frobeniusMean_eq_inv_mul_sum, frobeniusMean_eq_inv_mul_sum, Finset.sum_congr rfl fun z hz => e _ ((de_fm_iff_deg hF).2 (deg_of hp hb h (of_fs hz).1 (fr_spec hp hb h (of_fs hz))))]
theorem finite_PQ (hD : Algebra.trdeg ka A = D) {n} (hn : 1 ≤ n) : (RationalPointsOfBasicOpen ka kb a n).Finite := by
  obtain ⟨C, hC⟩ := (hp ka kb l A hb h.2.1).2.1 D hD
  exact (hC n hn).1.subset fun z hz => ⟨by simp, hz.2⟩

theorem exists_tendsto_frobeniusMean_trace_sub_powerSum (hM : Mean) (hF : Deg ka F 1) (hD : Algebra.trdeg ka A = D) {d : ℕ} (Θ : FractionFieldGaloisGroup A →* Matrix (Fin d) (Fin d) (PadicAlgCl l)) (hΘ : (fm ka kb a io F D).Good Θ)
    (W : Submodule (PadicAlgCl l) (Fin d → PadicAlgCl l)) (hW : ∀ v, v ∈ W ↔ ∀ g ∈ G0 A, Θ g *ᵥ v = v) : ∃ B : Multiset (PadicAlgCl l), B.card = Module.finrank (PadicAlgCl l) W ∧
      (∀ x ∈ B, ‖io x‖ = 1) ∧ (∀ μ, μ ∈ B ↔ ∃ v ∈ W, v ≠ 0 ∧ Θ F *ᵥ v = μ • v) ∧ Tendsto (fun n => (fm ka kb a io F D).av n (fun g => io (Θ g).trace) - psm (B.map io) n) atTop (𝓝 0) := by
  let P : LadicGaloisSystem l A := ⟨d, (du Θ).toHomUnits, fun x y => (entry_inv_mem_of_entry_mem hΘ.1 y x).1, by
    obtain ⟨K, k1, k2⟩ := common (fun (x : Fin d × Fin d) g => Θ g x.1 x.2) fun x => (hΘ.1 _ _).2.1
    exact ⟨K, k1, fun g x y => k2 (y, x) _⟩⟩
  have hP : ∀ g, (P.ρ g⁻¹).val = (Θ g)ᵀ := fun g => congrArg (fun x => (Θ x)ᵀ) (inv_inv g)
  have hU : P.Unr kb ka a := fun z hz g hg => Units.ext ((congrArg transpose (map_inv_eq_one_of_frobenius_degree_zero hΘ.1 z hz g hg)).trans transpose_one)
  obtain ⟨c, r, U, C, de, -, c1, hde, u1, u2, u3⟩ := hM ka kb l A a D P io hb h hD hU (fun n hn z hz x hx => by
    by_cases e : ∃ g, Frb z n g
    · obtain ⟨g, hg⟩ := e
      rw [ev_eq hp hb h hU hz hg, hP, charpoly_transpose] at hx
      rw [show ‖io x‖ = 1 from hΘ.2 g ⟨n, hn, z, hz, hg⟩ _ (Multiset.mem_map_of_mem _ hx)]; simp
    · simp [LadicGaloisSystem.ev, e] at hx)
  obtain rfl : c = 1 := Nat.dvd_one.1 ((c1 1 le_rfl).2 ⟨F, hF⟩)
  change Matrix (Fin r) (Fin d) _ at U
  have u4 : Submodule.span (PadicAlgCl l) (Set.range U.row) = W := by
    refine u2.trans (Submodule.ext fun v => ?_)
    simp only [LadicGaloisSystem.cofix, Submodule.mem_iInf, hW]
    exact ⟨fun e g hg => (vecMul_transpose _ _).symm.trans (hP g ▸ e g⁻¹ ((G0 A).inv_mem hg)), fun e g hg => (vecMul_transpose _ _).trans (e g⁻¹ ((G0 A).inv_mem hg))⟩
  have u5 : ∀ v, v ∈ W ↔ ∃ w, w ᵥ* U = v := fun v => by rw [← u4, ← range_vecMulLinear]; rfl
  have u6 : Function.Injective (· ᵥ* U) := vecMul_injective_iff.2 u1
  have hst : ∀ v ∈ W, Θ F *ᵥ v ∈ W := fun v hv => (hW _).2 fun g hg => by
    rw [← (hW v).1 hv _ (Subgroup.Normal.conj_mem' inferInstance _ hg F), mulVec_mulVec, ← map_mul]
    conv_lhs => rw [(hW v).1 hv _ (Subgroup.Normal.conj_mem' inferInstance _ hg F)]
    rw [mulVec_mulVec, ← map_mul]; simp [mul_assoc]
  choose M hM1 using fun i => (u5 _).1 (hst (U i) (u4 ▸ Submodule.subset_span ⟨i, rfl⟩))
  let M₁ : Matrix (Fin r) (Fin r) (PadicAlgCl l) := Matrix.of M
  have m1 : M₁ * U = U * (Θ F)ᵀ := by ext1 i j; exact congrFun ((hM1 i).trans (vecMul_transpose _ _).symm) j
  have mn : ∀ n, M₁ ^ n * U = U * (Θ (F ^ n))ᵀ := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, m1, pow_succ, map_mul, transpose_mul, Matrix.mul_assoc]
  refine ⟨M₁.charpoly.roots, ?_, (u3 1 F M₁ le_rfl hF (hP F ▸ m1)).1, fun μ => ?_, ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, ← u4]; exact (finrank_span_eq_card u1).symm
  · rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_vecMul_eq_zero_iff]
    have e : ∀ w, (w ᵥ* (scalar (Fin r) μ - M₁)) ᵥ* U = μ • (w ᵥ* U) - Θ F *ᵥ (w ᵥ* U) := fun w => by
      rw [← vecMul_transpose, vecMul_vecMul, vecMul_vecMul, ← m1, Matrix.sub_mul, vecMul_sub, scalar_apply, ← smul_eq_diagonal_mul, vecMul_smul]
    constructor
    · rintro ⟨w, w0, hw⟩
      exact ⟨_, (u5 _).2 ⟨w, rfl⟩, fun e' => w0 (u6 (e'.trans (zero_vecMul U).symm)), (sub_eq_zero.1 (by rw [← e, hw, zero_vecMul])).symm⟩
    · rintro ⟨v, hv, v0, e'⟩
      obtain ⟨w, rfl⟩ := (u5 v).1 hv
      exact ⟨w, fun e0 => v0 (by rw [e0, zero_vecMul]), u6 ((e w).trans (by rw [e', sub_self]; exact (zero_vecMul U).symm))⟩
  · have := hb.1
    have hq : (1 : ℝ) < Nat.card ka := by exact_mod_cast Finite.one_lt_card
    refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_rpow_neg_atTop hde).comp (tendsto_pow_atTop_atTop_of_one_lt hq)).const_mul C)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := (u3 n (F ^ n) (M₁ ^ n) hn (by simpa using deg_pow hF n) (hP _ ▸ mn n)).2
    have hQ : (0 : ℝ) < (Nat.card ka : ℝ) ^ n := by positivity
    have hQ' : ((Nat.card ka : ℂ) ^ n) ^ D ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_PQ hp hb h hD hn), sub_eq_add_neg (D : ℝ), Real.rpow_add hQ, Real.rpow_natCast, Nat.cast_one, one_mul,
      Finset.sum_congr rfl fun z hz => by rw [tr_eq hp hb h hU ((Set.Finite.mem_toFinset _).1 hz).1 (fr_spec hp hb h ((Set.Finite.mem_toFinset _).1 hz)), hP, trace_transpose]] at h1
    rw [frobeniusMean_eq_inv_mul_sum, fs, dif_pos (finite_PQ hp hb h hD hn), show psm (M₁.charpoly.roots.map io) n = _ from powerSum_roots_eq_trace_pow io M₁ hn, ← inv_mul_cancel_left₀ hQ' (io _), ← mul_sub, norm_mul, norm_inv, norm_pow, norm_pow,
      Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h1.trans_eq (by ring)

theorem mn (hM : Mean) (hF : Deg ka F 1) (hD : Algebra.trdeg ka A = D) : (fm ka kb a io F D).MeanEqIntertwinerTrace := by
  intro ι κ _ _ _ _ Φ Ψ hΦ hΨ
  let q := (Fintype.equivFin (κ × ι)).symm
  let v : Matrix κ ι (PadicAlgCl l) ≃ₗ[PadicAlgCl l] (Fin _ → PadicAlgCl l) :=
    { toFun := fun X i => X (q i).1 (q i).2, invFun := fun w => Matrix.of fun x y => w (q.symm (x, y)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun X => by ext; simp, right_inv := fun w => by ext; simp }
  let t : FractionFieldGaloisGroup A → Matrix _ _ (PadicAlgCl l) := fun g => Matrix.of fun i j => Ψ g (q i).1 (q j).1 * Φ g⁻¹ (q j).2 (q i).2
  have ht : ∀ g X, t g *ᵥ v X = v (Ψ g * X * Φ g⁻¹) := fun g X => by
    ext i
    refine (Equiv.sum_comp q fun y => Ψ g (q i).1 y.1 * Φ g⁻¹ y.2 (q i).2 * X y.1 y.2).trans ?_
    show _ = (Ψ g * X * Φ g⁻¹) (q i).1 (q i).2
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let Θ : FractionFieldGaloisGroup A →* Matrix _ _ (PadicAlgCl l) :=
    { toFun := t
      map_one' := Matrix.mulVec_injective (funext fun w => by obtain ⟨X, rfl⟩ := v.surjective w; rw [ht]; simp)
      map_mul' := fun g g' => Matrix.mulVec_injective (funext fun w => by obtain ⟨X, rfl⟩ := v.surjective w; rw [← mulVec_mulVec, ht, ht, ht]; simp [Matrix.mul_assoc]) }
  have tr : ∀ g, (Θ g).trace = (Ψ g).trace * (Φ g⁻¹).trace := fun g =>
    (Equiv.sum_comp q fun y => Ψ g y.1 y.1 * Φ g⁻¹ y.2 y.2).trans (by rw [Fintype.sum_prod_type, trace, trace, Finset.sum_mul_sum]; rfl)
  have iff : ∀ g (X Y : Matrix κ ι (PadicAlgCl l)), Ψ g * X * Φ g⁻¹ = Y ↔ Ψ g * X = Y * Φ g := fun g X Y =>
    ⟨fun e => by rw [← e, Matrix.mul_assoc, ← map_mul]; simp, fun e => by rw [e, Matrix.mul_assoc, ← map_mul]; simp⟩
  obtain ⟨B, b1, b2, b3, b4⟩ := exists_tendsto_frobeniusMean_trace_sub_powerSum hp hb h hM hF hD Θ ⟨fun i j => mul_mem (hΨ.1 _ _) (entry_inv_mem_of_entry_mem hΦ.1 _ _), fun g hg => unitEigenvalues_of_trace_pow_bounded Θ (Fintype.card κ * Fintype.card ι) fun n hn => by
      simp only [tr, map_mul, norm_mul, ← inv_pow, inv_inv]
      simp only [map_pow]
      exact ⟨mul_le_mul (norm_trace_pow_le_card (hΨ.2 g hg) hn) (norm_trace_pow_le_card (unitEigenvalues_inv _ (hΦ.2 g hg)) hn) (norm_nonneg _) (Nat.cast_nonneg _),
        mul_le_mul (norm_trace_pow_le_card (unitEigenvalues_inv _ (hΨ.2 g hg)) hn) (norm_trace_pow_le_card (hΦ.2 g hg) hn) (norm_nonneg _) (Nat.cast_nonneg _)⟩⟩
    ((SubgroupIntertwiners (G0 A) Φ Ψ).map v.toLinearMap) fun w => by
      obtain ⟨X, rfl⟩ := v.surjective w
      rw [Submodule.mem_map_equiv, v.symm_apply_apply]
      exact forall₂_congr fun g _ => (iff g X X).symm.trans (v.injective.eq_iff.symm.trans (by rw [← ht]; rfl))
  refine ⟨B, b1.trans (v.finrank_map_eq _), b2, fun μ => (b3 μ).trans ?_, b4.congr' ?_⟩
  · rw [v.surjective.exists]
    refine exists_congr fun X => ?_
    rw [Submodule.mem_map_equiv, v.symm_apply_apply, v.map_ne_zero_iff, show Θ F *ᵥ v X = _ from ht F X, ← map_smul, v.injective.eq_iff, iff, Matrix.smul_mul]; rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [frobeniusMean_eq_inv_mul_sum, frobeniusMean_eq_inv_mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [tr, map_mul, trace_inv_eq_star_trace_of_unitEigenvalues (io := io) Φ (hΦ.2 _ ⟨n, hn, z, (of_fs hz).1, fr_spec hp hb h (of_fs hz)⟩)]; rfl

theorem rk (hR : WeightZeroRankOne) (hS : Rst) (H : Subgroup (FractionFieldGaloisGroup A)) (ho : IsOpen (H : Set (FractionFieldGaloisGroup A))) (hN : G0 A ≤ H) (δ) (hδ : δ ∈ ContinuousUnramifiedFunctions₂ ka kb l a) (d1 : δ 1 = 1)
    (d2 : ∀ x ∈ H, ∀ y ∈ H, δ (x * y) = δ x * δ y) : (δ '' G0 A).Finite := by
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  obtain ⟨t, ht⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover (fun x : {x : FractionFieldClosure A // IsOfFinOrder x} => {g : FractionFieldGaloisGroup A | g x ≠ x}) (fun x => lc x.1 {y | y ≠ x})
    fun g hg => by
      by_contra hn
      exact hg (hN fun x hx => by_contra fun e => hn (Set.mem_iUnion.2 ⟨⟨x, hx⟩, e⟩))
  let B := Algebra.adjoin A ((t.image Subtype.val : Finset (FractionFieldClosure A)) : Set (FractionFieldClosure A))
  have := h.2.1
  have : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType _).1 ⟨_, rfl⟩
  have hft : Algebra.FiniteType ka B := Algebra.FiniteType.trans ‹Algebra.FiniteType ka A› this
  have hinj : Function.Injective (algebraMap A (FractionFieldClosure A)) := (algebraMap (FractionRing A) (FractionFieldClosure A)).injective.comp (IsFractionRing.injective A _)
  have hinj' : Function.Injective (algebraMap A B) := fun x y e => hinj (congrArg Subtype.val e)
  obtain ⟨a', a1, a2, -⟩ := (hp ka kb l B hb hft).1 (algebraMap A B a) ((map_ne_zero_iff _ hinj').2 h.1)
  have := isAlgebraic_kc A
  have : Algebra.IsAlgebraic B (FractionFieldClosure A) := Algebra.IsAlgebraic.extendScalars hinj'
  obtain ⟨e⟩ := nonempty_algEquiv_kc B (FractionFieldClosure A) Subtype.val_injective
  obtain ⟨r, r1, r2, r3, -⟩ := (hS ka kb A B (IsScalarTower.toAlgHom ka A B) hinj').2 e fun x => e.commutes (algebraMap A B x)
  have hH : ∀ g, r g ∈ H := fun g => by
    by_contra hn
    obtain ⟨x, hx, e'⟩ := Set.mem_iUnion₂.1 (ht hn)
    have k : e x = algebraMap (FractionRing B) _ (algebraMap B _ ⟨x, Algebra.subset_adjoin (Finset.mem_image_of_mem _ hx)⟩) := e.commutes (⟨x, _⟩ : B)
    exact e' (e.injective ((r2 g x).symm.trans (by show g (e x) = _; rw [k, g.commutes])))
  let θ : FractionFieldGaloisGroup B →* PadicAlgCl l := ⟨⟨fun g => δ (r g), by rw [map_one, d1]⟩, fun g g' => (congrArg δ (map_mul r g g')).trans (d2 _ (hH g) _ (hH g'))⟩
  let R : LadicGaloisSystem l B := ⟨1, ((Matrix.scalar (Fin 1)).toMonoidHom.comp θ).toHomUnits, fun i j => by rw [Subsingleton.elim i j]; simpa [Function.comp_def, θ] using hδ.1.comp r1,
    hδ.2.1.imp fun K k => ⟨k.1, fun g i j => by rw [Subsingleton.elim i j]; simpa [θ] using k.2 _⟩⟩
  refine ((hR ka kb l B a' R hb a2 (fun z hz g hg => Units.ext ?_) rfl).image fun u : GL (Fin 1) (PadicAlgCl l) => u.val 0 0).subset ?_
  · have := hδ.2.2 _ (fun e0 => hz (by obtain ⟨c, rfl⟩ := a1; rw [map_mul]; exact mul_eq_zero_of_left e0 _)) _ (((r3 g).2 0).2 z hg)
    show Matrix.scalar (Fin 1) (δ (r g)) = 1
    rw [this, d1, map_one]
  · rintro _ ⟨g, hg, rfl⟩
    have hB : ∀ x ∈ B, g x = x := fun x hx => by
      induction hx using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact hg _ y.2
      | algebraMap r => exact g.commutes (algebraMap A (FractionRing A) r)
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    have hB' : ∀ x : B, e (g (e.symm (algebraMap (FractionRing B) _ (algebraMap B _ x)))) = algebraMap (FractionRing B) _ (algebraMap B _ x) := fun x =>
      (congrArg (fun y => e (g y)) (e.symm.commutes x)).trans ((congrArg e (hB x x.2)).trans (e.commutes x))
    let g' : FractionFieldGaloisGroup B := AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv.trans (g.toRingEquiv.trans e.toRingEquiv)) fun y => by
      obtain ⟨x, x', -, rfl⟩ := IsFractionRing.div_surjective (A := B) y
      show e (g (e.symm _)) = _
      simp only [map_div₀, hB']
    have hr : r g' = g := AlgEquiv.ext fun x => e.injective ((r2 g' x).symm.trans (congrArg (fun y => e (g y)) (e.symm_apply_apply x)))
    exact ⟨_, ⟨g', (r3 g').1.2 (hr ▸ hg), rfl⟩, congrArg δ hr⟩
end PadicSections.G.FunctionFieldLanglands.ContinuousUnramifiedFunctions

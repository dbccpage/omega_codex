import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.GodementJacquetIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.EpsilonFactors₂.DeepTwists (twistForm class_twistForm eigen_twistForm)
open GeneralLinearForms.Proofs₂.IwahoriTwistedForm (det_finiteEmbedding_eq_det_finiteEmbedding_det)
open GeneralLinearForms.Proofs₂.InnerProductTranslation (char_eq)
namespace Twists
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {f : Form K} {η χ : (Ad K)ˣ →* ℂ}

theorem exists_centre (f : Form K) : ∃ η, IsCentre f η := let ⟨η, h, h', _⟩ := (adelic_analysis_character_statement K).1 f; ⟨η, h, h'⟩
theorem centre_at (h : IsCentre f η) {a} (s : Sat v f.φ a) : IsUnramifiedWithValueAt η v a.prod ∧ ‖a.prod‖ = 1 := by
  obtain ⟨η', -, h', H⟩ := (adelic_analysis_character_statement K).1 f
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f.cusp.ne
  obtain rfl : η = η' := MonoidHom.ext fun z => mul_right_cancel₀ hg ((h.2 z g).symm.trans (h' z g))
  exact H v a s
theorem localEmbedding_scalar_eq_scalar_det (z : (kv v)ˣ) : (finitePlaceEmbedding v (blockScalarDiagonal n z) : G K n) = blockScalarDiagonal n (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G K 1)) := by
  ext a b : 2
  by_cases e : a = b
  · subst e; simp [finitePlaceEmbedding, emb, blockScalarDiagonal]
  · simp [finitePlaceEmbedding, emb, blockScalarDiagonal, e]
theorem centre (h : IsCentre f η) {φ} (c : InCuspidalClass f φ) (z : (kv v)ˣ) (g) : φ (g * finitePlaceEmbedding v (blockScalarDiagonal f.n z)) = cu η v z * φ g := by
  obtain ⟨c, s, -⟩ := c
  obtain ⟨η', h'⟩ := exists_centre ⟨f.n, f.pos, φ, c⟩
  obtain rfl : η = η' := char_eq adelic_analysis_weak_approximation h.1 h'.1 (s.mono fun u ⟨a, h1, h2⟩ => ⟨_, (centre_at h h1).2, (centre_at h h1).1, (centre_at h' h2).1⟩)
  rw [localEmbedding_scalar_eq_scalar_det, ← scalarUnit_commute]
  exact h'.2 _ _
theorem cu_ne_zero₂ (h : IsChar χ) (z : (kv v)ˣ) : cu χ v z ≠ 0 := norm_ne_zero_iff.1 (by rw [cu, h.abs]; simp)
theorem deep_det {L : Place v} {ξ c e} (d : L.Deep ξ c e) {k : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n e.val) : ξ (GeneralLinearGroup.det k) = L.ψ (c * (k.val - 1).trace) := by
  obtain ⟨y, y1, ey⟩ := Proofs₂.DeepTwistGaussSums.det_exp (adelic_analysis_basis_statement K) v _ e.ne_zero d.1.1.le k.val hk.2
  rw [d.2 (GeneralLinearGroup.det k) (Proofs₂.DeepTwistGaussSums.det_near (adelic_analysis_basis_statement K) v _ e.ne_zero d.1.1.le k.val hk.2),
    show c * ((GeneralLinearGroup.det k).val - 1) = c * (k.val - 1).trace + c * (e.val ^ 2 * y) by rw [show (GeneralLinearGroup.det k).val = _ from ey]; simp [trace]; ring,
    AddChar.map_add_eq_mul, d.1.eq_one (x := _ * y) (by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) y1), mul_one]

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def twistRep (π : Representation ℂ (GLv v n) V) (ξ : (kv v)ˣ →* ℂ) : Representation ℂ (GLv v n) V where
  toFun h := ξ (GeneralLinearGroup.det h) • π h
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]
def twistMap (i : V →ₗ[ℂ] G K n → ℂ) (χ : (Ad K)ˣ →* ℂ) : V →ₗ[ℂ] G K n → ℂ where
  toFun x g := i x g * χ (GeneralLinearGroup.det g)
  map_add' x y := by funext g; simp [add_mul]
  map_smul' a x := by funext g; simp [mul_assoc]
theorem twistRep_irr {π : Representation ℂ (GLv v n) V} (h : π.IsIrreducible) (ξ : (kv v)ˣ →* ℂ) : (twistRep π ξ).IsIrreducible := by
  let e : Subrepresentation (twistRep π ξ) ≃o Subrepresentation π :=
    { toFun := fun U => ⟨U.1, fun g x m => (U.1.smul_mem_iff ((Group.isUnit _).map ξ).ne_zero).1 (U.2 g m)⟩
      invFun := fun U => ⟨U.1, fun g x m => U.1.smul_mem _ (U.2 g m)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder
theorem component {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) (hf : Eigen f) (h : IsChar χ) : IsComponent (twistForm f h) (twistRep π (loc χ v)) (twistMap i χ) :=
  ⟨twistRep_irr c.irr _, fun y x (g : G K f.n) => by
    show i (cu χ v _ • π y x) g * _ = i x _ * _
    rw [map_smul, Pi.smul_apply, c.comm, map_mul, map_mul, det_finiteEmbedding_eq_det_finiteEmbedding_det (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K), smul_eq_mul, cu]; ring, fun x hx => class_twistForm h hf (c.cl x hx)⟩
end

variable [AdeleTopologyProperties K]
theorem member (E : EpsilonFactors K) (L : Place v) (hL : IsStandard L.μ L.ψ) {D} (hD : IsDif D) (hf : Eigen f) (hη : IsCentre f η) : ∃ ε > (0 : ℝ), ∀ χ (h : IsChar χ),
    (cu χ v = 1 → lr (FunctorialLifts₂.sat (twistForm f h)) v = lr (FunctorialLifts₂.sat f) v ∧ EpsilonFactors₂.epsilonExponentAndRootNumber v (twistForm f h) = EpsilonFactors₂.epsilonExponentAndRootNumber v f) ∧ ∀ c e s, L.Deep (cu χ v) c e → ‖e.val‖ ≤ ε →
      (EpsilonFactors₂.epsilonExponentAndRootNumber v (twistForm f h)).2 * ((q v ^ (EpsilonFactors₂.epsilonExponentAndRootNumber v (twistForm f h)).1 * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (1 / 2 - s) * eulerFactorPolynomial (lr (FunctorialLifts₂.sat (twistForm f h)) v) (qs v s) =
        L.stable f.n (cu η v c * cu χ v c ^ f.n) c s * EpsilonFactors₂.eul' v (lr (FunctorialLifts₂.sat (twistForm f h)) v) (qs v s) := by
  obtain ⟨C, F⟩ := free K
  obtain ⟨φ, hφ⟩ := C.ne f hf
  obtain ⟨V, -, π, hπ⟩ := C.ex f v φ hφ
  have := hπ.irr
  obtain ⟨x, x0⟩ : ∃ x : V, x ≠ 0 := by
    by_contra! c
    exact (bot_ne_top (α := Subrepresentation π)) (Subrepresentation.ext (by ext x; simp [c x]))
  obtain ⟨t, t0, ht⟩ := EpsilonFactors₂.DeepTwists.level v (hπ.cl x x0)
  refine ⟨‖t‖, norm_pos_iff.2 t0, fun χ h => ?_⟩
  have c' := component hπ hf h
  refine ⟨fun o => ?_, fun c e s d le => ?_⟩
  · rw [show twistRep π (loc χ v) = π from MonoidHom.ext fun g => by show cu χ v _ • π g = _; rw [o]; simp] at c'
    have e := ((F.cusp _ v V π _ hπ _).1.1 ((F.cusp (twistForm f h) v V π _ c' _).1.2 rfl))
    exact ⟨e, (E _ v V π _ hπ _ _).1 (e ▸ (E (twistForm f h) v V π _ c' _ _).2 rfl)⟩
  have A := s_coeffs K (s_model K) _ v V _ _ c'
  obtain ⟨b, hb, -⟩ := A.form
  have key : ∀ (y : GLv v f.n) z, π y x = z • x → ∀ g, coef (twistForm f h) (twistRep π (loc χ v)) (twistMap V.subtype χ) x x (g * y) =
      cu χ v (GeneralLinearGroup.det y) * z * coef (twistForm f h) (twistRep π (loc χ v)) (twistMap V.subtype χ) x x g := fun y z hy g => by
    rw [coef, coef, ← hb, ← hb, map_mul, Module.End.mul_apply, show twistRep π (loc χ v) y x = (cu χ v (GeneralLinearGroup.det y) * z) • x by rw [mul_smul, ← hy]; rfl, map_smul]
    exact @InnerProductSpace.Core.inner_smul_right ℂ V _ _ _ b.toCore _ _ _
  refine gamma L hL hD ((E _ v V _ _ c' _ _).2 rfl) d.1 ((A.mem _).2 ⟨x, x, rfl⟩) ?_ (fun k hk g => ?_) (mul_ne_zero (cu_ne_zero₂ hη.1 c) (pow_ne_zero _ (cu_ne_zero₂ h c))) (fun g => ?_) s
  · rw [coef, ← hb, map_one]; exact fun z => x0 (b.definite x z)
  · rw [key k 1 (Subtype.ext (funext fun g => (hπ.comm k x g).trans (by rw [one_smul]; exact ht k (Kl_mono le hk) g))), mul_one, deep_det d hk]
  · rw [key _ (cu η v c) (Subtype.ext (funext fun g => (hπ.comm _ x g).trans (centre hη (hπ.cl x x0) c g))),
      show GeneralLinearGroup.det (blockScalarDiagonal f.n c : GLv v f.n) = c ^ f.n from Units.ext (by simp [blockScalarDiagonal]), ← coe_loc, map_pow, mul_comm (_ ^ _)]

omit [AdeleTopologyProperties K] in
theorem epsilon_eq (Y : RealIsobaricSum K) (D : (Ad K)ˣ) (s : ℂ) :
    epsilon Y D v s = ∏ i, (EpsilonFactors₂.epsilonExponentAndRootNumber v (Y.f i)).2 * ((q v ^ (EpsilonFactors₂.epsilonExponentAndRootNumber v (Y.f i)).1 * ‖pv v D.val‖ ^ (Y.f i).n : ℝ) : ℂ) ^ (1 / 2 - s) := by
  have q0 := one_pos.trans (one_lt_q (v := v))
  rw [Pairs.epsilon, EpsilonFactors₂.root, EpsilonFactors₂.cond, RealIsobaricSum.rank, Finset.prod_mul_distrib]
  congr 1
  induction (Finset.univ : Finset (Fin Y.r)) using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, Finset.sum_insert h, ← ih, ← mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← ofReal_mul, zpow_add₀ q0.ne', pow_add, mul_mul_mul_comm]
omit [AdeleTopologyProperties K] in
theorem stable_prod (L : Place v) {ι : Type} (T : Finset ι) (N : ι → ℕ) (Ω : ι → ℂ) (c s) : L.stable (∑ i ∈ T, N i) (∏ i ∈ T, Ω i) c s = ∏ i ∈ T, L.stable (N i) (Ω i) c s := by
  induction T using Finset.induction_on with
  | empty => simp [Place.stable]
  | insert i T h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Finset.sum_insert h, ← ih]
    simp only [Place.stable, Nat.cast_add, add_mul, AddChar.map_add_eq_mul]
    rw [cpow_add _ _ (by simp)]; ring
end Twists
open Twists Proofs₂.PairGroupingShift Proofs₂.GodementJacquetShift

theorem s_twists (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_twists K := fun L hL => by
  refine ⟨fun f η φ u z g h c => centre h c z g, fun E D f f' ω ω' Y hD hf hf' hω hω' hY => ?_⟩
  have F := (free K).2
  have eig : ∀ i, Eigen (Y.f i) := fun i => hY.2.mono fun u ⟨b, h, _⟩ => ⟨_, h i⟩
  choose η hη using fun i => exists_centre (Y.f i)
  choose ε ε0 H using fun u i => member E (L u) (hL u) hD (eig i) (hη i)
  have sat : ∀ᶠ u in cofinite, ∃ a a', ∃ b : Fin Y.r → Multiset ℂ, Sat u f.φ a ∧ Sat u f'.φ a' ∧ (∀ i, Sat u (Y.f i).φ (b i)) ∧ ten a a' = ∑ i, b i := by
    filter_upwards [hf, hf', hY.2] with u h h' ⟨b, hb, e⟩ using ⟨_, _, b, FunctorialLifts₂.HasSatakeParameterAt.sat h, FunctorialLifts₂.HasSatakeParameterAt.sat h', hb, by simpa [hY.1 _, product] using e⟩
  have ce : ω ^ f'.n * ω' ^ f.n = ∏ i, η i := by
    refine char_eq adelic_analysis_weak_approximation ⟨(hω.1.cont.pow _).mul (hω'.1.cont.pow _), fun z => by simp [hω.1.abs, hω'.1.abs], fun x => ?_⟩
      ⟨by rw [MonoidHom.coe_finsetProd]; exact (continuous_finsetProd _ fun i _ => (hη i).1.cont).congr fun z => (Finset.prod_apply ..).symm, fun z => by simp [(hη _).1.abs], fun x => ?_⟩
      (sat.mono fun u ⟨a, a', b, h, h', hb, e⟩ => ⟨(ten a a').prod, by simp [prod_multisetTensor, (centre_at hω h).2, (centre_at hω' h').2], fun t j ht => ?_, fun t j ht => ?_⟩)
    · rw [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, hω.1.triv, hω'.1.triv]; simp
    · rw [MonoidHom.finsetProd_apply]; exact Finset.prod_eq_one fun i _ => (hη i).1.triv x
    · rw [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, (centre_at hω h).1 t j ht, (centre_at hω' h').1 t j ht, prod_multisetTensor, h.1, h'.1, mul_zpow]
      simp only [← zpow_natCast, ← _root_.zpow_mul, mul_comm j]
    · rw [MonoidHom.finsetProd_apply, e, Multiset.prod_sum, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun i _ => (centre_at (hη i) (hb i)).1 t j ht
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have rk : Y.rank = f.n * f'.n := by
    obtain ⟨u, a, a', b, h, h', hb, e⟩ := sat.exists
    rw [← h.1, ← h'.1, ← card_multisetTensor, e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (hb i).1.symm
  have : ∀ u, ∃ r > (0 : ℝ), ∀ i, r ≤ ε u i := fun u => ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).and
    (eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (ε0 u i)))).exists
  choose r r0 hr using this
  refine ⟨r, r0, fun χ h => ?_⟩
  have has : Has ⟨Y.r, fun i => twistForm (Y.f i) h, Y.x⟩ fun u => ∑ i, FunctorialLifts₂.sat (twistForm (Y.f i) h) u :=
    ⟨hY.1, (eventually_all.2 fun i => eigen_twistForm h (eig i)).mono fun u m => ⟨_, fun i => FunctorialLifts₂.HasSatakeParameterAt.sat (m i), by simp [hY.1 _]⟩⟩
  refine ⟨_, _, has, rk, fun u a e ⟨b, hb, ea⟩ he => ⟨_, fun i => (s_IwahoriForms_St_twF K _ _ χ h).2 u _ _ (hb i) he, ?_⟩, fun u => ⟨fun o => ⟨?_, funext fun s => ?_⟩, fun c e s d le => ?_⟩⟩
  · rw [ea, ← Multiset.coe_mapAddMonoidHom, map_sum]; simp [hY.1 _]
  · rw [F.sum _ _ u has, F.sum _ _ u hY]; exact Finset.sum_congr rfl fun i _ => ((H u i χ h).1 o).1
  · rw [epsilon_eq, epsilon_eq]; exact Finset.prod_congr rfl fun i _ => by rw [← ((H u i χ h).1 o).2]
  · rw [F.sum _ _ u has, epsilon_eq, EpsilonFactors₂.eul', eul_sum, eul_sum, map_prod, ce, RealIsobaricSum.rank, ← Finset.prod_pow_eq_pow_sum, cu, MonoidHom.finsetProd_apply, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      stable_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (H u i χ h).2 c e s d (le.trans (hr u i))

end GeneralLinearForms.Pairs

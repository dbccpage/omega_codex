import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.EqualMinors

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.IR (onePlusXMulPderiv)
theorem exists_eigenvector_of_monic_aeval_eq_zero {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] (T : Module.End K V) (n : ℕ) : ∀ (P : Polynomial K) (l : V), P.natDegree = n → P.Monic → l ≠ 0 → P.aeval T l = 0 →
    ∃ β v, P.IsRoot β ∧ v ≠ 0 ∧ T v = β • v := by
  induction n with
  | zero => exact fun P l d m n z => absurd (by simpa [m.natDegree_eq_zero.1 d] using z) n
  | succ n ih =>
    intro P l d m l0 z
    obtain ⟨β, r⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨R, rfl⟩ := Polynomial.dvd_iff_isRoot.2 r
    have m' := (Polynomial.monic_X_sub_C β).of_mul_monic_left m
    by_cases o : R.aeval T l = 0
    · obtain ⟨b, v, a, e⟩ := ih R l (by rw [(Polynomial.monic_X_sub_C β).natDegree_mul m', Polynomial.natDegree_X_sub_C] at d; omega) m' l0 o
      exact ⟨b, v, Polynomial.root_mul_left_of_isRoot _ a, e⟩
    · exact ⟨β, _, r, o, by simpa [sub_eq_zero] using z⟩
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
def LayerHomologySubmodule (O : Subgroup Y.Q) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {l | IsZeroExtendedHom O l}
  add_mem' a b := ⟨a.1.add b.1, fun y n => by simp [a.2.1 y n, b.2.1 y n], fun y m z m' => by simp only [Pi.add_apply, a.2.2 y m z m', b.2.2 y m z m']; ring⟩
  zero_mem' := ⟨continuous_zero, fun _ _ => rfl, by simp⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun y n => by simp [a.2.1 y n], fun y m z m' => by simp only [Pi.smul_apply, a.2.2 y m z m', smul_add]⟩
theorem continuousMulAut_apply_mem_iff (c : IsOpenCharacteristicSubgroup O) (k : ContinuousMulAut Y) (y) : k.1 y ∈ O ↔ y ∈ O := ⟨fun m => by simpa using c.2 _ k⁻¹.2 _ m, c.2 _ k.2 _⟩
theorem hom_comp_continuousMulAut {A : Type} [AddGroup A] [TopologicalSpace A] (c : IsOpenCharacteristicSubgroup O) (k : ContinuousMulAut Y) {l : Y.Q → A} (o : IsZeroExtendedHom O l) : IsZeroExtendedHom O (l ∘ k.1) :=
  ⟨o.1.comp k.2, fun y n => o.2.1 _ (mt (continuousMulAut_apply_mem_iff c k y).1 n), fun y m z m' => by simp [o.2.2 _ (c.2 _ k.2 _ m) _ (c.2 _ k.2 _ m')]⟩
theorem eigenvalue_weight_of_pow (c : IsOpenCharacteristicSubgroup O) (σ : ContinuousMulAut Y) {ν : ℂ_[p] →* ℝ} {q : ℝ} (w : ∀ (l : Y.Q → ℂ_[p]) α, IsZeroExtendedHom O l → l ≠ 0 → l ∘ σ.1 = α • l → ν α = q) {n : ℕ} (n0 : n ≠ 0) {l : Y.Q → ℂ_[p]} {α} (o : IsZeroExtendedHom O l) (l0 : l ≠ 0)
    (e : l ∘ (σ ^ n).1 = α • l) : ν α = q ^ n := by
  let T : Module.End ℂ_[p] (LayerHomologySubmodule O) := (LinearMap.funLeft _ _ σ.1).restrict fun _ => hom_comp_continuousMulAut c σ
  have t : ∀ n (l : LayerHomologySubmodule O), ((T ^ n) l).1 = l.1 ∘ (σ ^ n).1 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro l; rw [pow_succ, Module.End.mul_apply, ih, pow_succ' σ]; rfl
  obtain ⟨β, v, r, v0, k⟩ := exists_eigenvector_of_monic_aeval_eq_zero T _ _ ⟨l, o⟩ rfl (Polynomial.monic_X_pow_sub_C α n0) (fun z => l0 (congrArg Subtype.val z)) (by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
    exact Subtype.ext ((t n _).trans e))
  rw [← w v β v.2 (fun z => v0 (Subtype.ext z)) (congrArg Subtype.val k), ← map_pow]
  exact congrArg ν (by simpa [sub_eq_zero, eq_comm] using r)
variable (O) in
def LevelCharacters₂ (n : ℕ) : Set (O →* ℂ_[p]) := {φ | Continuous φ ∧ ∀ y, φ y ^ p ^ n = 1}
theorem comp_restrict_mem_levelCharacters (c : IsOpenCharacteristicSubgroup O) (k) {n : ℕ} {φ} (m : φ ∈ LevelCharacters₂ O n) : φ.comp (rs c k).toMonoidHom ∈ LevelCharacters₂ O n := ⟨m.1.comp (continuous_rs₃ c k), fun _ => m.2 _⟩
theorem xn_pow (c : IsOpenCharacteristicSubgroup O) (τ : ContinuousMulAut Y) (H : ∀ φ ∈ LevelCharacters₂ O 1, ∀ y, φ (rs c τ y) = φ y) (n : ℕ) : ∀ φ ∈ LevelCharacters₂ O n, ∀ y, φ (rs c (τ ^ p ^ n) y) = φ y := by
  have H' : ∀ j : ℕ, ∀ φ ∈ LevelCharacters₂ O 1, ∀ y, φ (rs c (τ ^ j) y) = φ y := fun j φ m => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => intro y; rw [pow_succ, map_mul, MulAut.mul_apply, ih, H φ m]
  induction n with
  | zero => exact fun φ m y => ((pow_one _).symm.trans (m.2 _)).trans ((pow_one _).symm.trans (m.2 _)).symm
  | succ n ih =>
    intro φ m y
    let η : O →* ℂ_[p] := MonoidHom.mk ⟨fun y => φ (rs c (τ ^ p ^ n) y) * φ y⁻¹, by simp⟩ fun a b => by simp only [map_mul, _root_.mul_inv_rev]; ring
    have e : ∀ y, φ (rs c (τ ^ p ^ n) y) = η y * φ y := fun y => by
      show _ = _ * φ y⁻¹ * φ y
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    have mη : η ∈ LevelCharacters₂ O 1 := ⟨(m.1.comp (continuous_rs₃ c _)).mul (m.1.comp continuous_inv), fun y => by
      have : φ _ ^ p = φ y ^ p := ih ((powMonoidHom p).comp φ) ⟨m.1.pow p, fun y => (pow_mul _ _ _).symm.trans (pow_succ' p n ▸ m.2 y)⟩ y
      show (φ _ * φ y⁻¹) ^ p ^ 1 = 1
      rw [pow_one, mul_pow, this, ← mul_pow, ← map_mul, mul_inv_cancel, map_one, one_pow]⟩
    have : ∀ j : ℕ, ∀ y, φ (rs c ((τ ^ p ^ n) ^ j) y) = η y ^ j * φ y := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro y; rw [pow_succ, map_mul, MulAut.mul_apply, ih, H' _ η mη, e, pow_succ, mul_assoc]
    rw [pow_succ, pow_mul, this, show η y ^ p = 1 by simpa using mη.2 y, one_mul]
variable (u : IsUniversalSurfaceCharacter x χ)
include u
theorem xn_ev {n : ℕ} {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (t : IsPointOfLevel₂ n ev) : ev.toMonoidHom.comp χ ∈ LevelCharacters₂ O n := ⟨t.1.comp u.2.2.1, DFunLike.congr_fun (IR.t2_ext (pro Y) u (ψ := (powMonoidHom (p ^ n)).comp (ev.toMonoidHom.comp χ)) (ψ' := 1)
  ((t.1.comp u.2.2.1).pow _) continuous_const fun i => by simpa [u.2.2.2] using t.2 i)⟩
omit u in
theorem finite_primePow_rootsOfUnity (n : ℕ) : {z : ℂ_[p] | z ^ p ^ n = 1}.Finite := (Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p])).finite_toSet.subset fun _ m =>
  (Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos n) 1).2 m
theorem xn_fin (n : ℕ) : (LevelCharacters₂ O n).Finite := .of_finite_image (f := fun φ i => φ (x i)) ((Set.Finite.pi' fun _ => finite_primePow_rootsOfUnity n).subset (by rintro _ ⟨φ, m, rfl⟩ i; exact m.2 _))
  fun _ m _ m' e => IR.t2_ext (pro Y) u m.1 m'.1 (congrFun e)
variable (c : IsOpenCharacteristicSubgroup O)
include c
theorem exists_characteristicOpen_ker_levelCharacters (n : ℕ) : ∃ U ≤ O, IsOpenCharacteristicSubgroup U ∧ ∀ y : O, y.1 ∈ U ↔ ∀ φ ∈ LevelCharacters₂ O n, φ y = 1 := by
  refine ⟨(⨅ φ ∈ LevelCharacters₂ O n, φ.ker).map O.subtype, Subgroup.map_subtype_le _, ⟨c.1.isOpenMap_subtype_val _ ?_, ?_⟩, fun y => by
    rw [show y.1 = O.subtype y from rfl, Subgroup.mem_map_iff_mem O.subtype_injective]; simp [Subgroup.mem_iInf]⟩
  · simp only [Subgroup.coe_iInf]
    refine (xn_fin u n).isOpen_biInter fun φ m => ?_
    rw [show (φ.ker : Set O) = (φ ⁻¹' ({z | z ^ p ^ n = 1} \ {1}))ᶜ from Set.ext fun y => by simp [m.2]]
    exact ((finite_primePow_rootsOfUnity n).diff.isClosed.preimage m.1).isOpen_compl
  · rintro k ck _ ⟨y, m, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_iInf] at m
    exact ⟨rs c ⟨k, ck⟩ y, by simp only [SetLike.mem_coe, Subgroup.mem_iInf]; exact fun φ w => m _ (comp_restrict_mem_levelCharacters c _ w), rfl⟩
theorem xn_one (σ : ContinuousMulAut Y) : ∃ m ≠ 0, ∀ φ ∈ LevelCharacters₂ O 1, ∀ y, φ (rs c (σ ^ m) y) = φ y := by
  have := (xn_fin u 1).to_subtype
  obtain ⟨a, b, n, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (m : ℕ) (φ : LevelCharacters₂ O 1) => (⟨_, comp_restrict_mem_levelCharacters c (σ ^ m) φ.2⟩ : LevelCharacters₂ O 1)
  wlog l : a < b generalizing a b
  · exact this b a n.symm e.symm (by omega)
  refine ⟨b - a, by omega, fun φ m => (rs c (σ ^ a)).surjective.forall.2 fun y => ?_⟩
  rw [← MulAut.mul_apply, ← map_mul, pow_sub_mul_pow _ l.le]
  exact (DFunLike.congr_fun (congrArg Subtype.val (congrFun e ⟨φ, m⟩)) y).symm
theorem co_ex : ∃ m : O → (Fin h ⊕ Fin h) → ℤ_[p], (∀ i, Continuous (m · i)) ∧ (∀ u v, m (u * v) = m u + m v) ∧ of (m ∘ x) = 1 ∧ (∀ i y, onePlusXMulPderiv i (χ y) = C (m y i) * χ y) ∧ (∀ y α, IsSurfaceFoxVector x χ y α → constantCoeff ∘ α = m y) ∧
    ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ι : ℤ_[p] →+* R) (l : O → R), Continuous ι → Continuous l → (∀ u v, l (u * v) = l u + l v) → ∀ y, l y = ∑ i, ι (m y i) * l (x i) := by
  have f1 := (fx c u).1
  have cχ := u.2.2.1
  have c1 : ∀ y, constantCoeff (χ y) = 1 := IR.kl_one f1 _ fun i => constantCoeff_X i
  have k : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ι : ℤ_[p] →+* R) (l : O → R), Continuous ι → Continuous l → (∀ u v, l (u * v) = l u + l v) →
      ∀ y α, IsSurfaceFoxVector x χ y α → l y = ∑ i, ι (constantCoeff (α i)) * l (x i) := fun R _ _ _ _ ι l cι cl la y α f =>
    f R (ι.comp constantCoeff) (cι.comp (WithPiTopology.continuous_constantCoeff _)) l (Submodule.subset_span ⟨cl, fun u v => by simp [c1, la]⟩)
  have mc i : Continuous fun y => constantCoeff (onePlusXMulPderiv i (χ y)) := (WithPiTopology.continuous_constantCoeff _).comp ((IR.continuous_onePlusXMulPderiv i).comp cχ)
  have ma i u v : constantCoeff (onePlusXMulPderiv i (χ (u * v))) = constantCoeff (onePlusXMulPderiv i (χ u)) + constantCoeff (onePlusXMulPderiv i (χ v)) := by simp [IR.onePlusXMulPderiv_mul, c1, add_comm]
  have mx i j : constantCoeff (onePlusXMulPderiv i (χ (x j))) = if j = i then 1 else 0 := by simp [u.2.2.2, onePlusXMulPderiv, pderiv_X, Pi.single_apply, apply_ite]
  have me : ∀ y α, IsSurfaceFoxVector x χ y α → ∀ i, constantCoeff (α i) = constantCoeff (onePlusXMulPderiv i (χ y)) := fun y α f i => by
    rw [k _ (.id _) _ continuous_id (mc i) (ma i) y α f]
    simp [mx, -Fintype.sum_sum_type]
  choose α hα _ using f1
  refine ⟨fun y i => constantCoeff (onePlusXMulPderiv i (χ y)), mc, fun u v => funext fun i => ma i u v, Matrix.ext fun j i => mx i j, fun i y => ?_, fun y α f => funext (me y α f), fun R _ _ _ _ ι l cι cl la y => by
    simpa only [me y _ (hα y)] using k R ι l cι cl la y _ (hα y)⟩
  have iv : ∀ u, χ u * χ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  have := k _ C (fun u => onePlusXMulPderiv i (χ u) * χ u⁻¹) WithPiTopology.continuous_C (((IR.continuous_onePlusXMulPderiv i).comp cχ).mul (cχ.comp continuous_inv)) (fun u v => by
    simp only [_root_.mul_inv_rev, map_mul, IR.onePlusXMulPderiv_mul]
    linear_combination onePlusXMulPderiv i (χ v) * χ v⁻¹ * iv u + onePlusXMulPderiv i (χ u) * χ u⁻¹ * iv v) y _ (hα y)
  have k j : onePlusXMulPderiv i (χ (x j)) * χ (x j)⁻¹ = if j = i then 1 else 0 := by
    split_ifs with e
    · rw [← iv (x j), u.2.2.2, e]; simp [onePlusXMulPderiv]
    · simp [u.2.2.2, onePlusXMulPderiv, pderiv_X_of_ne e]
  simp only [k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, me y _ (hα y)] at this
  linear_combination χ y * this - onePlusXMulPderiv i (χ y) * iv y
theorem exists_continuous_substitution_action : ∃ G : ContinuousMulAut Y →* RingAut (SurfacePowerSeriesRing p h), ∀ k, Continuous (G k) ∧ ∀ y, G k (χ y) = χ (rs c k y) := by
  have c1 : ∀ y, constantCoeff (χ y) = 1 := IR.kl_one (fx c u).1 _ fun i => constantCoeff_X i
  choose σ cσ eσ using fun s : ContinuousMulAut Y => ((fx c u).2.2.2 _ (χ.comp (rs c s).toMonoidHom) (u.2.2.1.comp (continuous_rs₃ c s)) fun y => c1 _).exists
  replace eσ : ∀ s y, σ s (χ y) = χ (rs c s y) := fun s => DFunLike.congr_fun (eσ s)
  have ex : ∀ i, X i = χ (x i) - 1 := fun i => by rw [u.2.2.2, add_sub_cancel_left]
  have m : ∀ s t, (σ s).comp (σ t) = σ (s * t) := fun s t => IR.continuous_eval_mvPowerSeries_ext ((cσ s).comp (cσ t)) (cσ _) fun i => by simp [ex, eσ]
  have o : σ 1 = .id _ := IR.continuous_eval_mvPowerSeries_ext (cσ _) continuous_id fun i => by simp [ex, eσ]
  exact ⟨MonoidHom.mk' (fun s => RingEquiv.ofRingHom (σ s) (σ s⁻¹) (by rw [m, mul_inv_cancel, o]) (by rw [m, inv_mul_cancel, o])) fun s t => RingEquiv.ext fun a => (DFunLike.congr_fun (m s t) a).symm, fun k => ⟨cσ k, eσ k⟩⟩
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers

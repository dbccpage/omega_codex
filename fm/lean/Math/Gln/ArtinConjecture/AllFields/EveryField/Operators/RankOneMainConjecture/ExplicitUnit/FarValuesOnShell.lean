import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.LocalUnit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.TranslationTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PluckerLinearForm
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Defs
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues
open ArtinAllFields.Cx Lc
open ArtinSoluble.Z.K.Ad (val val_eq continuous_ev)
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc algHom)
open ArtinSoluble.L.Op (Quad AllEmbeddings)
open Kron (IsTest IsDist)
open MC (𝕆 Ints)
open ArtinAllFields.Zeta.RankOneMeasure (shell)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {𝔰 : Stage Q K F}
  [Fact (7 ≤ p)] {O R : Type} [CommRing R] [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O] [Ints p O] [IsWittCompatible p O]
  {S : Set (Pl K)} {w : AllEmbeddings 𝒦 → ℤ} {Y : Set (Mat K 1 1)} {f : ∀ v, GL (Fin 1) (𝒦 v) → O} (hS : 𝔰.IsModulus S)
set_option maxHeartbeats 800000

theorem pure_mem_farValueSubmodule [Algebra (Z2 p) O] [Agree p O] {t : ∀ v, (GL (Fin 1) (𝒦 v) → ℂ_[p]) →ₗ[ℂ_[p]] ArtinSoluble.C.Rec.M p ((F v).Idx 1)} {u : P → 𝕆 O} {C : P → RootOfUnityPoint p → ℂ_[p]}
    (ht : ∀ v, IsTestFunctionVector 𝔰.s .one (w ⟨v, ·⟩) (t v)) (m : ∀ v, ee p O ∘ f v ∈ LA .one (w ⟨v, ·⟩)) {z : ∀ v, ArtinSoluble.C.Rec.Pole p ((F v).Idx 1) → BB O}
    (hz : ∀ v α, toO O (z v α) = u v * toO O ((spot 𝔰 v).D.sp O (KernelInterpolation.vec (F v) 𝔰.s (spot 𝔰 v).S (f v) α))) (n : ∀ v, IsBoundedNullFamily (z v))
    (h : ∀ v, (pts p O).Has (z v) fun ξ α => C v ξ * t v (tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) α) (hY : IsTest (invOn 1 S) Y) (x r) :
    sliceTimesWildFunctions 𝔰 Y f ∈ farValueSubmodule .one w hS (∏ v, u v) (fun ξ => ∏ v, C v ξ) x r := by
  have vals {Y} (hY : IsTest (invOn 1 S) Y) : Vals ((∏ v, u v) * pre 𝔰 r (algebraMap O (𝕆 O) ∘ sliceTimesWildFunctions 𝔰 Y f))
      fun ξ => ∑' α, (𝔰.J 1 r Y α : ℂ_[p]) * ∏ v, C v ξ * t v (tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) (poleAt v α) := by
    refine vals_sum (fun α v => poleAt (F := F) (N := 1) v α) (fun a b e => ArtinSoluble.C.Rec.Pole.ext (funext fun i => congrArg (fun x => (x i.1).1 i.2) e)) n h _ fun e => ?_
    rw [map_mul]
    exact familySum_congr (familySum_mul_left (fsum_red_pre_pur hS hY m r e) _) fun α => by simp only [hz, mul_smul_comm, map_prod, map_mul, Finset.prod_mul_distrib]
  have lev := lev_of hS
  have d : IsDist (invOn 1 S) fun Y => sliceTimesWildFunctions 𝔰 Y f := fun U V _ _ d => Set.indicator_union_of_disjoint (d.preimage (sl p)) (wildPlacesProduct 𝔰 f)
  rw [← Submodule.mem_toAddSubgroup]
  refine d.mem_of_local hY fun y₀ i => Kron.eventually_smallTestSets.2 ⟨_, inter_mem (hY.2.mem_nhds i) (smooth_cl hS.1 (isLocallyConstant_einf_part_compl_wild 𝔰 O) x y₀ (hY.3 i)), fun Z z => ?_⟩
  have hZ := z.mono (Set.inter_subset_left.trans hY.3)
  obtain ⟨b, c⟩ : ∃ b, ∀ y, sl p y ∈ Z → (cyclotomicTwistIdele p O (cl S x (sl p y))).val = b := ⟨_, fun y m => by rw [← tame_cl_mk 𝔰 1 lev (hZ.3 m), mk_one]; exact (z.3 m).2⟩
  have : theta 𝔰 S 1 x r (sliceTimesWildFunctions 𝔰 Z f) = MC.𝕆.of O b * pre 𝔰 r (algebraMap O (𝕆 O) ∘ sliceTimesWildFunctions 𝔰 Z f) := by
    rw [← pre_smul (isCts_alg hS (ee_comp_pur_mem_alg hS hZ m))]
    refine congrArg (pre 𝔰 r) (funext fun y => ?_)
    obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
    · by_cases m : sl p y ∈ Z
      · rw [tame_cl_mk 𝔰 g lev (hZ.3 m), c y m, Pi.one_apply, one_mul, Algebra.smul_def, mul_comm]; rfl
      · simp [pur_mk_eq_ite_prod, m]
    · simp [pur_eq_zero_of_not_isUnit 𝔰 n]
  have val := (Vals.of b).mul (vals hZ)
  rw [mul_left_comm, ← this] at val
  refine ⟨ee_comp_pur_mem_alg hS hZ m, _, val, fun T hT ξ => ?_⟩
  obtain ⟨Φ, cc, e⟩ := exists_mc (f := fun v => tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) fun v => tw_mem (m v) (θ_smooth ξ) _
  have k (v) : t v (tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) = _ := (congrArg (t v) ((congrFun e v).trans (funext trace_loc))).trans ((ht v).eq _ (cc v))
  rw [twAll_pur_eq_evH_smul_pur lev hZ.3 c, map_smul, e, ← (hT Z hZ Φ cc).tsum_eq]
  simp only [k, Finset.prod_mul_distrib, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

theorem val_one {v : Pl K} {x} : val v x = 1 ↔ ‖ev v x‖ = 1 := by
  rw [val_eq, le_antisymm_iff, le_antisymm_iff, Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.one_le_norm_iff]

variable (𝔰) in
theorem val_place_eq_one_iff (v x) : val (𝔰.X.pl v) x = 1 ↔ ‖𝔰.X.π v x‖ = 1 := by
  have lt x : ‖𝔰.X.iso v x‖ < 1 ↔ ‖x‖ < 1 := by
    simp only [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, ← map_pow]
    rw [← map_zero (𝔰.X.iso v)]; exact (𝔰.X.homeo v).isInducing.tendsto_nhds_iff.symm
  have e {F : Type} [NormedField F] (x : F) : ‖x‖ = 1 ↔ ¬ ‖x⁻¹‖ < 1 ∧ ¬ ‖x‖ < 1 := by
    rw [not_lt, not_lt, norm_inv, le_antisymm_iff]; exact and_congr_left fun h => (one_le_inv₀ (one_pos.trans_le h)).symm
  rw [val_one, π_ev, e, e, ← map_inv₀ (𝔰.X.iso v), lt, lt]

theorem mul_shell (z a : (Af K)ˣ) (y) : z.1 * y ∈ shell S a ↔ y ∈ shell S (a * z⁻¹) := forall_congr' fun v => by
  have := (z.isUnit.map (val v)).ne_zero
  rw [Units.val_mul, map_mul, map_mul, map_units_inv, le_mul_inv_iff₀ (zero_lt_iff.2 this), eq_mul_inv_iff_mul_eq₀ this, mul_comm]

theorem test_shell (fin : S.Finite) (a) : IsTest (invOn 1 S) {y : Mat K 1 1 | y 0 0 ∈ shell S a} := by
  have c : IsClopen (⋂ v ∈ S, ev v ⁻¹' Metric.sphere 0 1) := fin.isClopen_biInter fun v _ => (IsUltrametricDist.isClopen_sphere _ one_ne_zero).preimage (continuous_ev v)
  let h : Mat K 1 1 ≃ₜ Af K := ((Homeomorph.funUnique (Fin 1) _).trans (.funUnique (Fin 1) _)).trans (.smul a⁻¹)
  have e : {y : Mat K 1 1 | y 0 0 ∈ shell S a} = h ⁻¹' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ∩ ⋂ v ∈ S, ev v ⁻¹' Metric.sphere 0 1) := Set.ext fun y => by
    refine Iff.trans (b := h y ∈ shell S 1) (.trans (by rw [inv_inv, one_mul]; rfl) (mul_shell a⁻¹ 1 (y 0 0)).symm) ?_
    simp only [shell, Set.mem_setOf, Units.val_one, map_one, forall_and, val_one, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, mem_sphere_zero_iff_norm]
    rfl
  refine ⟨e ▸ h.isCompact_preimage.2 (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.inter_right c.1), e ▸ h.isOpen_preimage.2 (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.inter c.2), fun y m v i z => (a.isUnit.map (val v)).ne_zero ?_⟩
  rw [← (m v).2 i, ← det_fin_one y, val_eq, z, map_zero]

variable (S) in
def onShell (Ψ : (Af K)ˣ →* Rˣ) (a : (Af K)ˣ) (y : Mat K 1 1) : R := if y 0 0 ∈ shell S a then (Ψ (cl S a⁻¹ y)).1 else 0

include hS in
theorem onShell_mk (Ψ : (Af K)ˣ →* Rˣ) {a} (ha : part S a = 1) (y) : ∃ c, ∀ g, onShell S Ψ a (mk 𝔰 y g) = c * ∏ v, onU (fun z => (Ψ (𝔰.X.inc v z)).1) (g v) := by
  have lev := lev_of hS
  have key (g) : mk 𝔰 y g 0 0 ∈ shell S a ↔ (∀ v ∉ wild p K, val v (y 0 0) ≤ val v a.1 ∧ (v ∈ S → val v (y 0 0) = val v a.1)) ∧ ∀ v, g v ∈ ArtinSoluble.L.Vec.cpt _ 1 := by
    have e₁ {v} (n : v ∉ wild p K) : val v (mk 𝔰 y g 0 0) = val v (y 0 0) := by rw [val_eq, val_eq]; exact congrArg _ (congrFun₂ (ev_mk 𝔰 g n) 0 0)
    have e₂ (v) : val (𝔰.X.pl v) (mk 𝔰 y g 0 0) = val (𝔰.X.pl v) a.1 ↔ g v ∈ ArtinSoluble.L.Vec.cpt _ 1 := by
      rw [← (valuation_part S (𝔰.X.pl v) a).trans (if_pos (lev.2 (place_mem_wild₂ 𝔰 v))), ha, Units.val_one, map_one, val_place_eq_one_iff, mem_cpt, GeneralLinearGroup.val_det_apply, det_fin_one, ← π_mk 𝔰 (y := y)]; rfl
    refine ⟨fun h => ⟨fun v n => e₁ n ▸ h v, fun v => (e₂ v).1 ((h _).2 (lev.2 (place_mem_wild₂ 𝔰 v)))⟩, fun h v => ?_⟩
    by_cases n : v ∈ wild p K
    · obtain ⟨v, rfl⟩ := (wild_iff 𝔰).1 n
      exact ⟨((e₂ v).2 (h.2 v)).le, fun _ => (e₂ v).2 (h.2 v)⟩
    rw [e₁ n]; exact h.1 v n
  simp only [← (key 1).trans (and_iff_left fun _ => ArtinSoluble.L.Vec.RationalInterpolation.one_mem_cpt), mk_one] at key
  refine ⟨onShell S Ψ a (sl p y), fun g => ?_⟩
  simp only [onShell, onU, key, Fintype.prod_ite_zero, ite_zero_mul_ite_zero]
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  rw [cl_mk 𝔰 g lev ((test_shell hS.1 a).3 h.1), div_eq_mul_inv, wildComponentIdele, ← Finset.prod_inv_distrib, map_mul, map_prod, Units.val_mul, Units.coe_prod]
  simp only [map_inv]

include hS in
theorem shell_mem {Ψ : (Af K)ˣ →* Oˣ} (wt : ∀ᶠ a in 𝓝 1, ee p O (Ψ a) = ArtinSoluble.L.Op.Cl.algebraicIdeleCharacter 𝔰.X w a) {a} (ha : part S a = 1) (M : Submodule O (Mat K 1 1 → O))
    (h : ∀ Y, IsTest (invOn 1 S) Y → sliceTimesWildFunctions 𝔰 Y (fun v => onU fun z => (Ψ (𝔰.X.inc v z)).1) ∈ M) : onShell S Ψ a ∈ M := by
  have lev := lev_of hS
  refine mem_submodule_of_forall_pur_mem (𝔰 := 𝔰) (𝒱 := .one) (w := w + 0) lev ?_ (fun v => ℂ_[p] ∙ ee p O ∘ onU fun z => (Ψ (𝔰.X.inc v z)).1) (fun v y g _ => ?_) M fun Y f t m => ?_
  · refine Set.mem_of_eq_of_mem (funext fun y => ?_) (twist_mem 𝔰 lev (𝒱 := .one) (w := 0) (χ := (ee p O).toMonoidHom.comp ((Units.coeHom O).comp Ψ))
      (Submodule.subset_span ⟨_, test_shell hS.1 a, _, ⟨fun _ => .of fun _ _ => 1, rfl⟩, rfl⟩) wt a⁻¹)
    simp only [Function.comp, onShell, Pi.mul_apply, Set.indicator, Set.mem_setOf]
    split_ifs with m
    swap; · rw [map_zero, mul_zero]
    refine (mul_one _).symm.trans (congrArg _ (Finset.prod_eq_one fun v _ => ?_).symm)
    obtain ⟨g, e⟩ := (isUnit_π 𝔰 v).2 ((test_shell hS.1 a).3 m _ (lev.2 (place_mem_wild₂ 𝔰 v)))
    have : mc (𝒦 := 𝒦) .one 0 v (.of fun _ _ => 1) g = 1 := (trace_loc (Φ := fun _ => .of fun _ _ => 1) g).trans (by
      rw [ArtinSoluble.L.CharacterCase.PluckerOverconvergence.coef_one fun _ => 1]; simp [ArtinSoluble.L.Loc.algHom_apply])
    rw [← e]; simpa [ArtinSoluble.L.Loc.ext0, Units.val_injective.extend_apply] using this
  · obtain ⟨c, e⟩ := onShell_mk hS Ψ ha y
    refine Submodule.mem_span_singleton.2 ⟨ee p O (c * ∏ u ∈ Finset.univ.erase v, onU (fun z => (Ψ (𝔰.X.inc u z)).1) (g u)), funext fun u => ((ee p O).map_mul ..).symm.trans (congrArg _ ?_)⟩
    rw [e, ← Finset.prod_erase_mul _ _ (Finset.mem_univ v), update_self, mul_assoc]
    exact congrArg (fun x => c * (x * _)) (Finset.prod_congr rfl fun _ m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
  have e (v g) : f v g = f v 1 * onU (fun z => (Ψ (𝔰.X.inc v z)).1) g := by
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (m v)
    have e (g) : ee p O (f v g) = c * ee p O (onU (fun z => (Ψ (𝔰.X.inc v z)).1) g) := congrFun e.symm g
    refine (Ints.inj : Injective (ee p O)) ?_
    rw [RingHom.map_mul, e g, e 1]; simp [onU, ArtinSoluble.L.Vec.RationalInterpolation.one_mem_cpt]
  refine Set.mem_of_eq_of_mem (funext fun y => ?_) (M.smul_mem (∏ v, f v 1) (h Y t))
  obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
  · simp only [Pi.smul_apply, pur_mk_eq_ite_prod, smul_eq_mul, mul_ite, mul_zero, ← Finset.prod_mul_distrib, ← e]
  simp only [Pi.smul_apply, pur_eq_zero_of_not_isUnit 𝔰 n, smul_zero]

include hS in
theorem tw_shell {Ψ : (Af K)ˣ →* Oˣ} {χ : (Af K)ˣ →* ℂ_[p]ˣ} {ξ : RootOfUnityPoint p} (e : ∀ c, (χ c).1 = evH O ξ (cyclotomicTwistIdele p O c).1 * ee p O (Ψ c)) (a) :
    (∏ v, (χ (𝔰.X.inc v (localPrimeUnit _))).1 ^ ξ.1) • twAll 𝔰 S a⁻¹ ξ (onShell S Ψ a) = onShell S χ (a * part (wild p K) (wildComponentIdele 𝔰 fun _ => localPrimeUnit _)⁻¹ ^ ξ.1) := by
  have pw : (wildComponentIdele 𝔰 fun v => localPrimeUnit (𝒦 v)) ^ ξ.1 = wildComponentIdele 𝔰 fun v => localPrimeUnit (𝒦 v) ^ ξ.1 := by simp only [wildComponentIdele, map_pow, Finset.prod_pow]
  have pr : ∏ v, (χ (𝔰.X.inc v (localPrimeUnit _))).1 ^ ξ.1 = χ (wildComponentIdele 𝔰 fun v => localPrimeUnit (𝒦 v) ^ ξ.1) := by simp only [wildComponentIdele, map_pow, map_prod, Units.coe_prod, Units.val_pow_eq_pow_val]
  have pt := part_wildComponentIdele 𝔰 (fun v => localPrimeUnit (𝒦 v) ^ ξ.1) (lev_of hS).2
  rw [map_inv, part_wildComponentIdele 𝔰 _ subset_rfl, inv_pow, pw, pr, twAll]
  generalize wildComponentIdele 𝔰 (fun v => localPrimeUnit (𝒦 v) ^ ξ.1) = z at pt
  ext y
  simp only [Pi.smul_apply, Function.comp, onShell, Matrix.smul_apply, smul_eq_mul, mul_shell]
  split_ifs with m
  swap; · rw [map_zero, mul_zero, mul_zero]
  rw [← e, ← Units.val_mul, ← map_mul, cl_smul hS.1 ((test_shell hS.1 _).3 m), map_inv, pt, pow_one, mul_inv, inv_inv, cl_mul,
    show part Sᶜ z = 1 by rw [← pt, part_part]; simp, mul_one, mul_inv_cancel_comm_assoc]

theorem vals_kuhn {V : Type} {n} {l : 𝕆 O} {c : List V → 𝕆 O} {y : List V → RootOfUnityPoint p → ℂ_[p]} (h : ∀ r, Vals (l * c r) (y r)) (v : Finset (Fin n) → V) :
    Vals (l * Kron.kuhn c v) fun ξ => Kron.kuhn (y · ξ) v := by
  have z (n : ℤ) : Vals (n : 𝕆 O) fun _ : RootOfUnityPoint p => n := by simpa only [map_intCast] using Vals.of (p := p) (n : O⟦X⟧)
  simp only [Kron.kuhn, zsmul_eq_mul, Finset.mul_sum, mul_left_comm l]
  induction (Finset.univ : Finset (Equiv.Perm (Fin n))) using Finset.cons_induction with
  | empty => simpa using z 0
  | cons _ _ _ ih => simp only [Finset.sum_cons]; exact ((z _).mul (h _)).add ih

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues

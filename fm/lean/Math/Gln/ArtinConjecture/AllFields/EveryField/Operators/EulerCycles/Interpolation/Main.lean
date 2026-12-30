import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.LagrangeInterpolation
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.CyclotomicTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.LocalOverconvergence
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc algHom)
open ArtinSoluble.L.Op (Quad AllEmbeddings)
open Kron (IsTest IsDist)
open MC (𝕆 Ints)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {𝔰 : Stage Q K F}
  [Fact (7 ≤ p)] [NeZero N] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O] [Ints p O] [IsWittCompatible p O]
  {S : Set (Pl K)} {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ} {Y : Set (Mat K N N)} {f : ∀ v, GL (Fin N) (𝒦 v) → O}

def Vals (z : 𝕆 O) (y : RootOfUnityPoint p → ℂ_[p]) : Prop := ∃ b, toO O b = z ∧ (pts p O).Has (fun _ : Unit => b) fun ξ _ => y ξ

theorem Vals.of (s : O⟦X⟧) : Vals (MC.𝕆.of O s) fun ξ : RootOfUnityPoint p => evH O ξ s := ⟨algebraMap _ _ s, rfl, .alg (pts p O) fun _ => s⟩

theorem Vals.add {z z' : 𝕆 O} {y y' : RootOfUnityPoint p → ℂ_[p]} : Vals z y → Vals z' y' → Vals (z + z') fun ξ => y ξ + y' ξ := by
  rintro ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨a + b, map_add .., h.add k⟩

theorem Vals.mul {z z' : 𝕆 O} {y y' : RootOfUnityPoint p → ℂ_[p]} : Vals z y → Vals z' y' → Vals (z * z') fun ξ => y ξ * y' ξ := by
  rintro ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨a * b, map_mul .., h.mul k⟩

theorem vals_sum {α : Type} {β : P → Type} (q : α → ∀ v, β v) (inj : q.Injective) {x : ∀ v, β v → BB O} {y : ∀ v, RootOfUnityPoint p → β v → ℂ_[p]}
    (n : ∀ v, IsBoundedNullFamily (x v)) (h : ∀ v, (pts p O).Has (x v) (y v)) (J : α → Witt p) {z : 𝕆 O}
    (sum : ∀ e, FSum O⟦X⟧ (fun a => algebraMap _ O⟦X⟧ (J a) • ∏ v, red O e (toO O (x v (q a v)))) (red O e z)) :
    Vals z fun ξ => ∑' a, (J a : ℂ_[p]) * ∏ v, y v ξ (q a v) := by
  obtain ⟨c, n⟩ := (IsBoundedNullFamily.prod n q inj).smul fun a => algebraMap _ O⟦X⟧ (J a)
  obtain ⟨b, -, t⟩ := n.exists_sum
  have s : ArtinSoluble.L.Vec.Sums c (fun a => algebraMap O⟦X⟧ (BB O) (algebraMap _ _ (J a)) * ∏ v, x v (q a v)) b := fun j =>
    (t j).mono fun s h => by rw [← neg_sub, mul_neg]; exact h.neg
  refine ⟨b, red_ext fun e => familySum_unique (familySum_congr (fsum_red_toO_of_sums s) fun a => by rw [red_smul, map_prod, map_prod]) (sum e), ?_⟩
  have := (Pts.Has.alg (pts p O) fun a => algebraMap _ O⟦X⟧ (J a)).mul (Pts.Has.prod (fun v => (h v).comp (q · v)) .univ)
  refine ((this.comp (Prod.snd : Unit × α → α)).sums (z := fun _ => b) fun _ => s).congr (fun _ => rfl) fun ξ _ => ?_
  simp only [pts, PowerSeries.algebraMap_apply, evalAtRoot_C, ee, IsWittCompatible.eq]

theorem exists_mc {f : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} (m : ∀ v, f v ∈ LA 𝒱 (w ⟨v, ·⟩)) :
    ∃ Φ : ∀ v, GL (Fin N) (𝒦 v) → 𝒱.End (𝒦 v) ℂ_[p], (∀ v, IsCc (Φ v)) ∧ f = fun v g => mc 𝒱 w v (Φ v g) g := by
  choose Φ cc e using m
  exact ⟨Φ, cc, funext₂ fun v g => (e v g).trans (trace_loc g).symm⟩

theorem ee_comp_pur_mem_alg (hS : 𝔰.IsModulus S) (t : IsTest (invOn N S) Y) (m : ∀ v, ee p O ∘ f v ∈ LA 𝒱 (w ⟨v, ·⟩)) : ee p O ∘ sliceTimesWildFunctions 𝔰 Y f ∈ alg 𝔰 S 𝒱 w := by
  obtain ⟨Φ, cc, e⟩ := exists_mc m
  rw [ringHom_comp_pur, e, alg_eq 𝔰 (lev_of hS)]
  exact Submodule.subset_span ⟨Y, t, Φ, cc, rfl⟩

theorem isCts_alg (hS : 𝔰.IsModulus S) {h : Mat K N N → O} (m : ee p O ∘ h ∈ alg 𝔰 S 𝒱 w) : IsCts 𝔰 (algebraMap O (𝕆 O) ∘ h) := by
  simpa only [mul_one, comp_def] using isCts_mul hS m (φ := fun _ => 1) (by simp)

variable (𝔰) in
abbrev θAt (v) (ξ : RootOfUnityPoint p) := ((spot 𝔰 v).D.θ ξ).comp (spot 𝔰 v).S.π

variable (𝔰 S) in
def twAll (x : (Af K)ˣ) (ξ : RootOfUnityPoint p) (h : Mat K N N → O) : Mat K N N → ℂ_[p] :=
  (fun y => evH O ξ (cyclotomicTwistIdele p O (cl S x y)).val * ee p O (h y)) ∘ ((wildComponentIdele 𝔰 fun v => localPrimeUnit (𝒦 v) ^ ξ.1).val • ·)

theorem twAll_pur_eq_evH_smul_pur (lev : IsLev p S) (t : Y ⊆ invOn N S) {x b} (c : ∀ y, sl p y ∈ Y → (cyclotomicTwistIdele p O (cl S x (sl p y))).val = b) (ξ) :
    twAll 𝔰 S x ξ (sliceTimesWildFunctions 𝔰 Y f) = evH O ξ b • sliceTimesWildFunctions 𝔰 Y fun v => tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v) := by
  funext y
  obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
  · have e (v u) : evH O ξ (cyclotomicTwistIdele p O (𝔰.X.inc v u)).val = θAt 𝔰 v ξ u := .trans (by rw [Spot.l_π]; rfl) ((spot 𝔰 v).D.evalAtRoot_onePow (O := O) ξ ((spot 𝔰 v).S.π u))
    simp only [twAll, Function.comp_apply, wildComponentIdele_smul_mk, pur_mk_eq_ite_prod, Pi.smul_apply, smul_eq_mul]
    split_ifs with m
    · rw [cl_mk 𝔰 _ lev (t m), map_div, div_eq_mul_inv, Units.val_mul, RingHom.map_mul, c y m, map_units_inv, mul_assoc, ← div_eq_inv_mul]
      simp only [wildComponentIdele, map_prod, Units.coe_prod, e, ← Finset.prod_div_distrib]
      rfl
    · simp
  · simp [twAll, pur_eq_zero_of_not_isUnit 𝔰 n, pur_eq_zero_of_not_isUnit 𝔰 (smul_not 𝔰 n _)]

set_option maxHeartbeats 800000

variable (𝒱 w) in
def farValueSubmodule (hS : 𝔰.IsModulus S) (l : 𝕆 O) (C : RootOfUnityPoint p → ℂ_[p]) (x : (Af K)ˣ) (r : List (MatrixSiteVertex k K N)) : Submodule O (Mat K N N → O) :=
  have ct {h : Mat K N N → O} (m : ee p O ∘ h ∈ alg 𝔰 S 𝒱 w) := isCts_theta hS m (la := 1) (fun _ => .of_constant _ fun _ _ => rfl) x
  have sm {h : Mat K N N → O} (m : ee p O ∘ h ∈ alg 𝔰 S 𝒱 w) (a : O) : theta 𝔰 S 1 x r (a • h) = MC.𝕆.of O (.C a) * theta 𝔰 S 1 x r h :=
    .trans (congrArg (pre 𝔰 r) (funext fun y => by simp [Algebra.smul_def, MC.𝕆.of_C, mul_assoc])) (pre_smul (ct m) r _)
  { carrier := {h | ee p O ∘ h ∈ alg 𝔰 S 𝒱 w ∧ ∃ y, Vals (l * theta 𝔰 S 1 x r h) y ∧ ∀ T, IsVal 𝔰 S 𝒱 w r T → ∀ ξ, y ξ = C ξ * T (twAll 𝔰 S x ξ h)}
    zero_mem' := by
      have := sm (h := 0) (by simp) 0
      simp only [smul_zero, map_zero, zero_mul] at this
      refine ⟨by simp, fun _ => 0, by simpa only [this, mul_zero, map_zero] using Vals.of (p := p) (0 : O⟦X⟧), fun T _ ξ => ?_⟩
      rw [show twAll 𝔰 S x ξ (0 : Mat K N N → O) = 0 by ext; simp [twAll], map_zero, mul_zero]
    add_mem' := by
      rintro h h' ⟨m, y, a, b⟩ ⟨m', y', a', b'⟩
      have : theta 𝔰 S 1 x r (h + h') = theta 𝔰 S 1 x r h + theta 𝔰 S 1 x r h' :=
        .trans (congrArg (pre 𝔰 r) (funext fun y => by simp [add_smul])) (pre_add (ct m) r (ct m'))
      refine ⟨by rw [map_comp_add]; exact add_mem m m', fun ξ => y ξ + y' ξ, by rw [this, mul_add]; exact a.add a', fun T v ξ => ?_⟩
      rw [show twAll 𝔰 S x ξ (h + h') = twAll 𝔰 S x ξ h + twAll 𝔰 S x ξ h' by ext; simp [twAll, mul_add], map_add, mul_add, ← b T v, ← b' T v]
    smul_mem' := by
      rintro c h ⟨m, y, a, b⟩
      refine ⟨Set.mem_of_eq_of_mem (by ext; simp) (Submodule.smul_mem _ (ee p O c) m), fun ξ => evH O ξ (.C c) * y ξ,
        by rw [sm m, mul_left_comm]; exact (Vals.of _).mul a, fun T v ξ => ?_⟩
      rw [show twAll 𝔰 S x ξ (c • h) = evH O ξ (.C c) • twAll 𝔰 S x ξ h by ext; simp [twAll, evalAtRoot_C, mul_left_comm], map_smul, smul_eq_mul, mul_left_comm, ← b T v] }

section
variable [Algebra (Z2 p) O] [Agree p O]

theorem fsum_red_pre_pur (hS : 𝔰.IsModulus S) (t : IsTest (invOn N S) Y) (m : ∀ v, ee p O ∘ f v ∈ LA 𝒱 (w ⟨v, ·⟩)) (r e) :
    FSum O⟦X⟧ (fun α => algebraMap _ O⟦X⟧ (𝔰.J N r Y α) • ∏ v, red O e (toO O ((spot 𝔰 v).D.sp O (KernelInterpolation.vec (F v) 𝔰.s (spot 𝔰 v).S (f v) (poleAt v α)))))
      (red O e (pre 𝔰 r (algebraMap O (𝕆 O) ∘ sliceTimesWildFunctions 𝔰 Y f))) := by
  obtain ⟨c, a⟩ := exists_pre N (stdTw 𝔰 O e)
  rw [red_pre (isCts_alg hS (ee_comp_pur_mem_alg hS t m)) r e _ c (fun _ => rfl) a, ringHom_comp_pur, ringHom_comp_pur]
  refine familySum_congr (isPre_integ_pur_sum_prod a r (t.mono (le_dom hS)) fun v => ⟨smooth_red (LA.continuous (m v)),
    (LA.compact (m v)).mono fun g n z => n (by simp [(map_eq_zero_iff (ee p O) Ints.inj).1 z]), Set.subset_univ _⟩) fun α =>
    congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  have := map_adic_of_nil ((LocalMeasure.spec N (F v) 𝔰.s (spot 𝔰 v).S O).dist (poleAt v α)) (isCont (spot 𝔰 v).D (m v))
    ((red O e).comp ((toO O).comp ((spot 𝔰 v).D.sp O))) ((spot 𝔰 v).nil O e)
  refine .trans (congrArg₂ integ (funext fun U => boundaryMeasure_eq_of_char_eq _ _ (fun g _ => Units.ext ((spot 𝔰 v).char_eq O e _).symm) _) (funext fun g => ?_)) this.symm
  rw [IsScalarTower.algebraMap_apply O (ArtinSoluble.Iwasawa O (spot 𝔰 v).G) ((spot 𝔰 v).D.E.𝔸 O), RingHom.comp_apply, RingHom.comp_apply,
    (spot 𝔰 v).D.extends_specialization.eq, GroupOverPadicInt.sp₀_alg, Function.comp_apply, Function.comp_apply, ← MC.𝕆.of_C]
  rfl

variable {t : ∀ v, (GL (Fin N) (𝒦 v) → ℂ_[p]) →ₗ[ℂ_[p]] ArtinSoluble.C.Rec.M p ((F v).Idx N)} {l : ∀ v, (spot 𝔰 v).D.E.𝔸 O} {C : P → RootOfUnityPoint p → ℂ_[p]}
  (hS : 𝔰.IsModulus S) (m : ∀ v, ee p O ∘ f v ∈ LA 𝒱 (w ⟨v, ·⟩)) (good : ∀ v, Good 𝔰.s (spot 𝔰 v).S (f v) (t v) (l v) (C v))
include hS m good

theorem vals_pur_tsum_prod (hY : IsTest (invOn N S) Y) (r) : Vals ((∏ v, toO O ((spot 𝔰 v).D.sp O (l v))) * pre 𝔰 r (algebraMap O (𝕆 O) ∘ sliceTimesWildFunctions 𝔰 Y f))
    fun ξ => ∑' α, (𝔰.J N r Y α : ℂ_[p]) * ∏ v, C v ξ * t v (tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) (poleAt v α) := by
  have n (v) := (good v).1.map (spot 𝔰 v).D.extends_specialization (by simp [GroupOverPadicInt.sp₀_T])
  have h (v) := (good v).2.map (pts p O) (spot 𝔰 v).D.extends_specialization fun ξ a => (spot 𝔰 v).D.evalAtRoot_specialization ξ a
  refine vals_sum (fun α v => poleAt (F := F) (N := N) v α) (fun a b e => ArtinSoluble.C.Rec.Pole.ext (funext fun i => congrArg (fun x => (x i.1).1 i.2) e)) n h _ fun e => ?_
  rw [map_mul]
  exact familySum_congr (familySum_mul_left (fsum_red_pre_pur hS hY m r e) _) fun α => by simp only [mul_smul_comm, map_prod, map_mul, Finset.prod_mul_distrib]

theorem pur_mem_oks (ht : ∀ v, IsTestFunctionVector 𝔰.s 𝒱 (w ⟨v, ·⟩) (t v)) (hY : IsTest (invOn N S) Y) (x r) :
    sliceTimesWildFunctions 𝔰 Y f ∈ farValueSubmodule 𝒱 w hS (∏ v, toO O ((spot 𝔰 v).D.sp O (l v))) (fun ξ => ∏ v, C v ξ) x r := by
  have lev := lev_of hS
  have d : IsDist (invOn N S) fun Y => sliceTimesWildFunctions 𝔰 Y f := fun U V _ _ d => Set.indicator_union_of_disjoint (d.preimage (sl p)) (wildPlacesProduct 𝔰 f)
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
  have val := (Vals.of b).mul (vals_pur_tsum_prod hS m good hZ r)
  rw [mul_left_comm, ← this] at val
  refine ⟨ee_comp_pur_mem_alg hS hZ m, _, val, fun T hT ξ => ?_⟩
  obtain ⟨Φ, cc, e⟩ := exists_mc (f := fun v => tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) fun v => tw_mem (m v) (θ_smooth ξ) _
  have k (v) : t v (tw (θAt 𝔰 v ξ) ξ.1 (ee p O ∘ f v)) = _ := (congrArg (t v) ((congrFun e v).trans (funext trace_loc))).trans ((ht v).eq _ (cc v))
  rw [twAll_pur_eq_evH_smul_pur lev hZ.3 c, map_smul, e, ← (hT Z hZ Φ cc).tsum_eq]
  simp only [k, Finset.prod_mul_distrib, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring
end

theorem exists_isUnit_mem_farValueSubmodule (hS : 𝔰.IsModulus S) (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) (η : ∀ v, (𝒦 v)ˣ →* Oˣ) (one : ∀ v u, (η v u).val - 1 ∈ maximalIdeal O)
    (wt : ∀ v, ∀ᶠ u in 𝓝 1, ee p O (η v u).val = (algHom (w ⟨v, ·⟩) u).val) (ω : (P → (Z2 p)ˣ) →* Oˣ) :
    ∃ l C, IsUnit l ∧ ∀ x r (h : Mat K N N → O), ee p O ∘ h ∈ alg 𝔰 S 𝒱 w → (∀ u y, h ((𝔰.cen u).val • y) = ω u * h y) → h ∈ farValueSubmodule 𝒱 w hS l C x r := by
  obtain ⟨_, _⟩ := exists_agree p O
  have hz (z : Z2 p) : ee p O (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p]) := by rw [← WittRing.alg_alg, ee, IsWittCompatible.eq, WittRing.coe_alg]
  choose t ht using fun v => exists_isTestFunctionVector (F := F v) (s := 𝔰.s) (𝒱 := 𝒱) (w := (w ⟨v, ·⟩)) fun _ =>
    let ⟨i, e⟩ := 𝒱.isLeast.1; e ▸ (lop.crit ⟨v, _⟩ i).2 ((F v).side_emb _ _)
  let ω' (v) := ω.comp (MonoidHom.mulSingle (fun _ : P => (Z2 p)ˣ) v)
  choose l C u good using fun v => exists_good (ω' v) hz (ht v) (spot 𝔰 v).log (η := (η v).comp (spot 𝔰 v).sec) (fun _ => one v _)
    (by filter_upwards [wt v, (spot 𝔰 v).sec_π] with u a b using by rwa [MonoidHom.comp_apply, b])
  refine ⟨∏ v, toO O ((spot 𝔰 v).D.sp O (l v)), fun ξ => ∏ v, C v ξ, IsUnit.prod_univ_iff.2 fun v => ((u v).map _).map _, fun x r h m ce => ?_⟩
  refine mem_submodule_of_forall_pur_mem (lev_of hS) m (fun v => typ (F v) 𝒱 (w ⟨v, ·⟩) (ω' v)) (fun v y g m => ⟨m, fun z a => ?_⟩) _
    fun Y f hY m => pur_mem_oks hS (fun v => (m v).1) (fun v => good v _ (m v)) ht hY x r
  refine (congrArg (ee p O) (.trans (congrArg h (.trans (congrArg (mk 𝔰 y) (funext fun u => ?_)) (wildComponentIdele_smul_mk 𝔰 (update g v a) _).symm))
    (ce (Pi.mulSingle v z) _))).trans (map_mul _ _ _)
  obtain rfl | n := eq_or_ne u v
  · simp only [update_self, Pi.mulSingle_eq_same]; rfl
  · simp [n]

theorem far_values_interpolation {hS : 𝔰.IsModulus S} {l : 𝕆 O} (C : RootOfUnityPoint p → ℂ_[p]) : ∃ (C' : ℕ → ℂ_[p] → ℂ_[p]) (z : ℕ → (Af K)ˣ), ∀ x r, ∀ h ∈ farValueSubmodule 𝒱 w hS l C x r,
    ArtinSoluble.L.Bdry.IsOver (l * theta 𝔰 S 1 x r h : 𝕆 O) ∧
      ∀ T, IsVal 𝔰 S 𝒱 w r T → ∀ᶠ n in atTop, ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (2 * n)) → boundaryValueAtZeta ζ (l * theta 𝔰 S 1 x r h) =
        C' n ζ * T ((fun y => evZ ζ (cyclotomicTwistIdele p O (cl S x y)).val * Ints.e (h y)) ∘ ((part (wild p K) (z n)).val • ·)) := by
  have := (ArtinSoluble.L.Vec.CoefficientExtension₂.exists_roots 𝔈 1).nonempty
  choose! z hz using fun n pos ζ => exists_root 𝔈 (n := n) pos (ζ := ζ)
  refine ⟨fun n ζ => C (n, z n ζ), fun n => wildComponentIdele 𝔰 fun v => localPrimeUnit (𝒦 v) ^ n, ?_⟩
  rintro x r h ⟨-, y, ⟨b, e, ⟨c, m, o⟩, val⟩, k⟩
  rw [← e]
  refine ⟨⟨c, m, o ()⟩, fun T hT => ?_⟩
  filter_upwards [eventually_comap.1 val, eventually_gt_atTop 0] with n val pos ζ pr
  have := (val (n, z n ζ) rfl ()).trans (k T hT _)
  have ev : ⇑(evH O (n, z n ζ)) = evZ ζ := congrArg evZ (hz n pos ζ pr)
  simp only [pts, twAll, ev, hz n pos ζ pr] at this
  rw [part_wildComponentIdele 𝔰 _ subset_rfl]
  exact this

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation

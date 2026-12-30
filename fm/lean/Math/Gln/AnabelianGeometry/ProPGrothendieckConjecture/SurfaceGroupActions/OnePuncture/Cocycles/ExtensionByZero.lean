import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.CuspLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Commutation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Decomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureFrame X} {V : Subgroup X.Q}
theorem isLocallyConstant_quotient_mk_of_isOpen₅ [V.Normal] (o : IsOpen (V : Set X.Q)) : IsLocallyConstant (QuotientGroup.mk' V) :=
  have := QuotientGroup.discreteTopology o
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
theorem exists_additive_zmod_conj_loop_ne_zero (h : M.O1 V) (g : X.Q) : ∃ l : X.Q → ZMod p, IsLocallyConstant l ∧ (∀ v ∈ V, ∀ w, l (v * w) = l v + l w) ∧ l (g * M.x * g⁻¹) ≠ 0 := by
  obtain ⟨n, i, o, k, h⟩ := h
  have := V.quotient_finite_of_isOpen o
  have P : IsPGroup p (X.Q ⧸ V) := .of_card (n := 1) (by rw [pow_one]; exact i)
  obtain ⟨t, ⟨a, b⟩, -⟩ := X.fr (RegularWreathProduct (Multiplicative (ZMod p)) (X.Q ⧸ V)) (.of_card (n := p + 1) (by
    rw [RegularWreathProduct.card, ← V.index_eq_card, i, pow_succ]; simp)) fun j => ⟨if j = M.e (.inr k) then Pi.mulSingle 1 (.ofAdd 1) else 1, X.z j⟩
  replace b : ∀ j, t (X.z j) = _ := congrFun b
  have e : RegularWreathProduct.rightHom.comp t = QuotientGroup.mk' V := (X.fr _ P _).unique ⟨a.comp (·.right), funext fun j => by simp [b]⟩ ⟨isLocallyConstant_quotient_mk_of_isOpen₅ o, rfl⟩
  have u : (M.z (.inl k) : X.Q ⧸ V) ≠ 1 := fun u => (Fact.out : p.Prime).one_lt.ne' (i ▸ Subgroup.index_eq_one.2 (top_le_iff.1 fun y _ =>
    mem_closed_subgroup_of_frame_generators V (V.isClosed_of_isOpen o) (fun j => by
      obtain ⟨j, rfl⟩ := M.e.surjective j
      exact if c : j = .inl k then c ▸ (QuotientGroup.eq_one_iff _).1 u else h j c) y))
  have w (j) (c : j ≠ .inl k) : (X.z (M.e j) : X.Q ⧸ V) = 1 := (QuotientGroup.eq_one_iff _).2 (h j c)
  refine ⟨fun y => ((t (g⁻¹ * y * g)).left 1).toAdd, (a.comp_continuous (by fun_prop)).comp fun s => (s.left 1).toAdd, fun v m y => ?_, ?_⟩ <;> beta_reduce
  · have : (t (g⁻¹ * v * g)).right = 1 := (DFunLike.congr_fun e _).trans ((QuotientGroup.eq_one_iff _).2 (by simpa using n.conj_mem v m g⁻¹))
    rw [show g⁻¹ * (v * y) * g = g⁻¹ * v * g * (g⁻¹ * y * g) by group, map_mul, RegularWreathProduct.mul_left, this]; simp
  · rw [show g⁻¹ * (g * M.x * g⁻¹) * g = M.x by group, OnePunctureFrame.x, M.lop.1, ProSigmaSurfaceGroups.map_surfaceRel, rel, List.ofFn_eq_map, List.prod_map_eq_pow_single k _ fun j c _ => by
      simp only [Function.comp, b, w (.inr j) (by simp), if_neg (show M.e (.inr j) ≠ M.e (.inr k) by simpa using c)]
      exact show _ * 1 * _ * 1⁻¹ = _ by simp]
    simp [b, w, Pi.mulSingle_apply, show ¬ (X.z (M.e (.inl k)) : X.Q ⧸ V) = 1 from u]
def zeroExtendedCocycles (θ : V →* ℂ_[p]) : Submodule ℂ_[p] X.F where
  carrier := {f | Continuous f ∧ (∀ x ∉ V, f x = 0) ∧ ∀ v : V, ∀ a ∈ V, f (v * a) = f v + θ v * f a}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun x m => by simp [a.2.1 x m, b.2.1 x m], fun v x m => by simp only [Pi.add_apply, a.2.2 v x m, b.2.2 v x m]; ring⟩
  smul_mem' t _ a := ⟨a.1.const_smul t, fun x m => by simp [a.2.1 x m], fun v x m => by simp only [Pi.smul_apply, smul_eq_mul, a.2.2 v x m]; ring⟩
variable {θ : V →* ℂ_[p]} {N : Subgroup X.Q}
theorem zeroExtendedCocycles_apply_one {f} (h : f ∈ zeroExtendedCocycles θ) : f 1 = 0 := by simpa using h.2.2 1 1 V.one_mem
theorem extendByZero_apply_coe₃ (f : V → ℂ_[p]) (v : V) : ex V f v = f v := dif_pos v.2
theorem continuous_of_eq_zero_off_open_subgroup (o : IsOpen (V : Set X.Q)) {f : X.F} (h : ∀ x ∉ V, f x = 0) (c : Continuous fun v : V => f v) : Continuous f := continuous_iff_continuousAt.2 fun x => by
  by_cases m : x ∈ V
  · exact o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, m⟩).1 c.continuousAt
  · exact continuousAt_const.congr (mem_of_superset ((V.isClosed_of_isOpen o).isOpen_compl.mem_nhds m) fun y n => (h y n).symm)
theorem isLocallyConstant_of_left_invariant_open {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {S : Set G} (o : IsOpen S) (m : 1 ∈ S) {f : G → A} (h : ∀ n ∈ S, ∀ a, f (n * a) = f a) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{y | y * x⁻¹ ∈ S}, o.preimage (by fun_prop), by simpa using m, fun y n => by simpa using h _ n x⟩
theorem zeroExtendedCocycles_eq_span {σ : Type} [Fintype σ] {y : σ → V} {ch : V →* PS p σ} {c} (u : IsUniversalCharacterData y ch c) (e : ∀ v, ch v 0 = θ v) :
    (∀ s : σ → ℂ_[p], ∃ f ∈ zeroExtendedCocycles θ, ∀ k, f (y k) = s k) ∧ zeroExtendedCocycles θ = Submodule.span ℂ_[p] (Set.range fun k => ex V (c k · 0)) := by
  obtain ⟨o, fz, -, ct, -, co⟩ := u
  have := OpenImageReduction.compactSpace_open_subgroup o
  have z (k) : ex V (c k · 0) ∈ zeroExtendedCocycles θ := ⟨continuous_of_eq_zero_off_open_subgroup o (fun _ n => dif_neg n) (by simpa only [extendByZero_apply_coe₃] using (ct 0).2 k), fun _ n => dif_neg n, fun v a m => by
    lift a to V using m
    rw [← V.coe_mul, extendByZero_apply_coe₃, extendByZero_apply_coe₃, extendByZero_apply_coe₃, (co k).1, ← e]
    exact (map_add MvPowerSeries.constantCoeff _ _).trans (congrArg _ (map_mul MvPowerSeries.constantCoeff _ _))⟩
  have d (s : σ → ℂ_[p]) : ∑ k, s k • ex V (c k · 0) ∈ zeroExtendedCocycles θ ∧ ∀ l, (∑ k, s k • ex V (c k · 0)) (y l) = s l := ⟨sum_mem fun k _ => (zeroExtendedCocycles θ).smul_mem _ (z k), fun l => by
    simp only [Finset.sum_apply, Pi.smul_apply, extendByZero_apply_coe₃, (co _).2]
    rw [Finset.sum_eq_single l (fun k _ n => by rw [if_neg n]; exact smul_zero _) (by simp), if_pos rfl]
    rw [show (1 : PS p σ) 0 = 1 from MvPowerSeries.coeff_zero_one (σ := σ) (R := ℂ_[p]), smul_eq_mul, mul_one]⟩
  refine ⟨fun s => ⟨_, d s⟩, le_antisymm (fun f h => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => f (y k), sub_eq_zero.1 (funext fun x => ?_)⟩) (Submodule.span_le.2 (Set.range_subset_iff.2 z))⟩
  obtain ⟨a, b⟩ := d fun k => f (y k)
  have a := sub_mem a h
  by_cases m : x ∈ V
  · exact mem_closed_submonoid_of_generators₂ (isFreeProPOn_open_subgroup X V o).1 fz ⟨⟨{v | (_ - f) v.1 = 0}, fun {v w} s t => (a.2.2 v w w.2).trans (by rw [s, t, mul_zero, add_zero])⟩, zeroExtendedCocycles_apply_one a⟩
      (isClosed_eq (a.1.comp continuous_subtype_val) continuous_const) (fun k => sub_eq_zero.2 (b k)) ⟨x, m⟩
  · exact a.2.1 x m
theorem exists_zeroExtendedCocycle_ne_zero {σ : Type} {y : σ → V} (o : IsOpen (V : Set X.Q)) (fz : IsFreeProPOn₄ p y) (b : ∀ s : σ → ℂ_[p], ∃ f ∈ zeroExtendedCocycles θ, ∀ k, f (y k) = s k) (t : ∀ v, ‖θ v - 1‖ < 1)
    {l : X.Q → ZMod p} (c : IsLocallyConstant l) (a : ∀ v ∈ V, ∀ w, l (v * w) = l v + l w) {v : V} (n : l v ≠ 0) : ∃ f ∈ zeroExtendedCocycles θ, f v ≠ 0 := by
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨f, h, e⟩ := b fun k => (l (y k)).val
  have s {u w : ℂ_[p]} (i : ‖u‖ < 1) (j : ‖w‖ < 1) : ‖u + w‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt i j)
  have m {u w : ℂ_[p]} (i : ‖u‖ < 1) (j : ‖w‖ ≤ 1) : ‖u * w‖ < 1 := norm_mul u w ▸ mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) i j
  have : ‖f v - (l v).val‖ < 1 := mem_closed_submonoid_of_generators₂ (isFreeProPOn_open_subgroup X V o).1 fz ⟨⟨{v | ‖f v.1 - (l v).val‖ < 1}, fun {v w} i j => by
      have k := congrArg (Nat.cast (R := ℂ_[p])) (Nat.mod_add_div ((l v).val + (l w).val) p)
      have := s (s (s i j) (m (t v) j.le)) (s (m (t v) (IsUltrametricDist.norm_natCast_le_one _ (l w).val)) (m SurfaceActionWeightCriterion.norm_p_padicComplex_lt_one (IsUltrametricDist.norm_natCast_le_one _ (((l v).val + (l w).val) / p))))
      rw [Set.mem_ofPred_eq, V.coe_mul, h.2.2 v w w.2, a _ v.2, ZMod.val_add]
      push_cast at k
      convert this using 2
      linear_combination -k⟩, by simp [zeroExtendedCocycles_apply_one h, show l 1 = 0 by simpa using a 1 V.one_mem 1]⟩
    (by simpa [Set.preimage] using (IsUltrametricDist.isClosed_ball (0 : ℂ_[p]) 1).preimage (f := fun v : V => f v.1 - (l v).val) ((h.1.sub (c.comp fun x => (x.val : ℂ_[p])).continuous).comp continuous_subtype_val)) (fun k => by simp [e]) v
  refine ⟨f, h, fun z => n ?_⟩
  rw [z, zero_sub, norm_neg, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff, ← ZMod.natCast_eq_zero_iff] at this
  simpa using this
theorem exists_zeroExtendedCocycle_eq_mul_on (o : IsOpen (N : Set X.Q)) (t : ∀ v : V, v.1 ∈ N → θ v = 1) (le : N ≤ V) (nm : N.Normal) {f : X.Q → ℂ_[p]} (h : C.IsZeroExtendedHom N f) (i : ∀ (v : V) a, f (v * a * v⁻¹) = θ v * f a) :
    ∃ F ∈ zeroExtendedCocycles θ, ∃ k : ℂ_[p], k ≠ 0 ∧ ∀ n ∈ N, F n = k * f n := by
  have := N.quotient_finite_of_isOpen o
  have : N.FiniteIndex := N.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (V ⧸ N.subgroupOf V)
  have m (v : V) : v.1 * ((v : V ⧸ N.subgroupOf V).out)⁻¹ ∈ N := nm.mem_comm ((QuotientGroup.eq (s := N.subgroupOf V)).1 (Quotient.out_eq' (v : V ⧸ N.subgroupOf V)))
  obtain ⟨φ, a⟩ : ∃ φ : V → ℂ_[p], ∀ n v : V, n.1 ∈ N → φ (n * v) = f n + φ v := ⟨fun v => f (v.1 * ((v : V ⧸ N.subgroupOf V).out)⁻¹), fun n v c => by
    simp only [← h.2.2 _ c _ (m v), QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := N.subgroupOf V) n).2 c, one_mul, V.coe_mul, mul_assoc]⟩
  have b (v w : V) : φ (v * w) - θ v * φ w = φ (v * (w : V ⧸ N.subgroupOf V).out) - θ v * φ (w : V ⧸ N.subgroupOf V).out := by
    have c := m w
    generalize (w : V ⧸ N.subgroupOf V).out = u at c ⊢
    obtain ⟨n, rfl⟩ : ∃ n, w = n * u := ⟨w * u⁻¹, by simp⟩
    replace c : n.1 ∈ N := by simpa using c
    rw [show v * (n * u) = v * n * v⁻¹ * (v * u) by group, a _ _ (nm.conj_mem _ c v), a _ _ c, show f (v * n * v⁻¹ : V) = _ from i v n]; ring
  let F : V → ℂ_[p] := fun v => ∑ s : V ⧸ N.subgroupOf V, (φ (v * s.out) - θ v * φ s.out)
  have c (v w) : F (v * w) = F v + θ v * F w := by
    simp only [F]
    rw [← Equiv.sum_comp (Equiv.mulLeft (w : V ⧸ N.subgroupOf V)) fun s => φ (v * s.out) - _, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := b v (w * s.out)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at this
    rw [Equiv.coe_mulLeft, ← this, map_mul, mul_assoc]; ring
  have d (n : V) (u : n.1 ∈ N) : F n = Fintype.card (V ⧸ N.subgroupOf V) * f n := by simp [F, a _ _ u, t n u, Finset.sum_add_distrib]
  refine ⟨ex V F, ⟨continuous_of_eq_zero_off_open_subgroup (N.isOpen_mono le o) (fun _ n => dif_neg n) (continuous_iff_continuousAt.2 fun x => ?_), fun _ n => dif_neg n, fun v w u => ?_⟩, _, by simp, fun n u => (extendByZero_apply_coe₃ F ⟨n, le u⟩).trans (d _ u)⟩
  · have := h.1
    refine ContinuousAt.congr (f := fun y : V => Fintype.card (V ⧸ N.subgroupOf V) * f (y * x⁻¹ : V) + F x) (by fun_prop) (mem_of_superset
      ((o.preimage (f := fun y : V => (y * x⁻¹).1) (by fun_prop)).mem_nhds (by simp)) fun y u => ?_)
    show _ * f (y * x⁻¹ : V) + F x = ex V F y
    rw [extendByZero_apply_coe₃, ← d _ u, ← one_mul (F x), ← t _ u, ← c, inv_mul_cancel_right]
  · lift w to V using u
    rw [← V.coe_mul, extendByZero_apply_coe₃, extendByZero_apply_coe₃, extendByZero_apply_coe₃, c]
theorem extensionByZero_of_closedSurfaceFunctions : LogarithmConvergenceBounds₂ → FamilyOperatorExists → LayerCohomologyBasis → StableFunctionSpaceDescent → UniversalCharacterExists₂ → IZ → I0 → I1 := by
  intro an op _ _ uc iz i0 p _ X M H s Θ Θ' Θ'' pt rg pt' rg' pt'' rg'' T0 V N θ o0 o1 cv oN t le nm ⟨g, v, e, tv⟩ f ⟨h, i⟩ ne z ev
  have nt := pt.2.2.2.1
  have ⟨nV, _, oV, _⟩ := o1
  obtain ⟨T, oT, hT, -⟩ := op p X 1 Θ nt
  have pf : IsKilledByIteratedDifferences N 2 f := ⟨h.1, iteratedDifference_two_eq_zero_of_hom h⟩
  replace ev : T f = z • f := by
    obtain ⟨d, ρ, φ, t, -, h, -⟩ := ((an p X).2 N 2 oN).2.2
    obtain ⟨x, rfl⟩ := h f pf
    rw [← ev, o0 _ ρ φ t, oT _ ρ φ t]
  have kl (G : X.F) (a : ∀ n ∈ N, ∀ x, G (n * x) = G x) : T G = 0 :=
    have c := isLocallyConstant_of_left_invariant_open oN N.one_mem a
    have : IsKilledByIteratedDifferences N 1 G := ⟨c.continuous, fun l u m => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
      exact funext fun y => sub_eq_zero.2 (a x (m x (by simp)) y)⟩
    (hT N 1 G G oN this this).2.2 c
  have kt (ψ : ℂ_[p] → ℂ_[p]) : T (ex V (ψ ∘ θ)) = 0 := kl _ fun n m x => by
    lift n to V using le m
    by_cases a : x ∈ V
    · lift x to V using a
      simp only [← V.coe_mul, extendByZero_apply_coe₃, Function.comp, map_mul, t n m, one_mul]
    · simp [ex, a, V.mul_mem_cancel_left n.2]
  have cut (S : Subgroup X.Q) (a : N ≤ S) (f) (pl : IsKilledByIteratedDifferences N 2 f) : T (subgroupCharFunction S * f) = subgroupCharFunction S * T f := by
    obtain ⟨-, c, b⟩ := hT N 2 (subgroupCharFunction S) f oN (unipotent_mono (degreeBelow_subgroupCharFunction₂ (Subgroup.isOpen_mono a oN) 1) a le_rfl) pl
    rw [c, b (isLocallyConstant_subgroupCharFunction₂ (Subgroup.isOpen_mono a oN)), zero_mul, zero_add]
  have ad {f} (a : f ∈ zeroExtendedCocycles θ) (n) (m : n ∈ N) (x) : f (n * x) = (if x ∈ V then f n else 0) + f x := by
    split_ifs with b
    · simpa [t ⟨n, le m⟩ m] using a.2.2 ⟨n, le m⟩ x b
    · rw [a.2.1 x b, a.2.1 _ (by rwa [V.mul_mem_cancel_left (le m)]), add_zero]
  have pl {f} (a : f ∈ zeroExtendedCocycles θ) : IsKilledByIteratedDifferences N 2 f := ⟨a.1, fun l u m => by
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 u
    funext q
    simp [IteratedDifference₂, ad a y (m y (by simp)), V.mul_mem_cancel_left (le (m x (by simp)))]⟩
  have st (f) (a : f ∈ zeroExtendedCocycles θ) : T f ∈ zeroExtendedCocycles θ := ⟨(hT N 2 f f oN (pl a) (pl a)).1.1, fun x n => by
      rw [show f = subgroupCharFunction V * f from funext fun y => if k : y ∈ V then by simp [subgroupCharFunction, k] else by simp [a.2.1 y k], cut V le f (pl a)]; simp [subgroupCharFunction, n], fun x y m => by
    rw [(commutation_of_stableNormalLevels an (dc_of_an an) p X 1 Θ T N 2 f nt oT oN (pl a)).2, show (fun q => f (q * y)) = f + f y • ex V (id ∘ θ) from funext fun q => if k : q ∈ V then
      by simpa [ex, k, mul_comm] using a.2.2 ⟨q, k⟩ y m else by simp [ex, k, a.2.1, V.mul_mem_cancel_right m],
      show (fun q => f (x * q)) = θ x • f + f x • ex V ((fun _ => 1) ∘ θ) from funext fun q => if k : q ∈ V then by simp [ex, k, a.2.2 x q k, add_comm] else by simp [ex, k, a.2.1, V.mul_mem_cancel_left x.2]]
    simp only [map_add, map_smul, kt, smul_zero, add_zero]; rfl⟩
  obtain ⟨d, y, uc⟩ := uc p X V oV
  obtain ⟨ch, c, u, e0⟩ := uc θ (isLocallyConstant_of_left_invariant_open (G := V) (oN.preimage continuous_subtype_val) N.one_mem fun n m x => by rw [map_mul, t n m, one_mul])
  obtain ⟨b, sp⟩ := zeroExtendedCocycles_eq_span u e0
  rcases iz p X Θ T _ V y ch c M.cen nt rg oT u (cv _ y ch c u) (i0 p X M H s Θ Θ' Θ'' pt rg pt' rg' pt'' rg'' T V oT oV
    (ker_quotientMap_le_of_loop_mem M V (V.isClosed_of_isOpen oV) (by simpa [e, mul_assoc] using nV.conj_mem _ v.2 g⁻¹))) _ sp with zi | zi
  · obtain ⟨F, a, k, k0, r⟩ := exists_zeroExtendedCocycle_eq_mul_on oN t le nm h i
    obtain rfl | z0 := eq_or_ne z 0
    · exact ⟨0, by simp⟩
    have w (n) (m : n ∈ N) : T F n = z * (k * f n) := by
      have := congrFun (cut N le_rfl F (pl a)) n
      rw [show subgroupCharFunction N * F = k • f from funext fun q => if j : q ∈ N then by simp [subgroupCharFunction, j, r] else by simp [subgroupCharFunction, j, h.2.1], map_smul, ev] at this
      simpa [subgroupCharFunction, m, mul_left_comm] using this.symm
    refine zi _ (st F a) (fun j => ne (hom_eq_zero_of_eq_zero_on_open oN h fun n m => by simpa [j, z0, k0] using w n m)) z ?_
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact kl _ fun n m x => by rw [ad (sub_mem (st F a) ((zeroExtendedCocycles θ).smul_mem z a)) n m]; simp [w n m, r n m]
  · obtain ⟨l, l1, l2, l3⟩ := exists_additive_zmod_conj_loop_ne_zero o1 g
    obtain ⟨m, hm⟩ := X.pro N oN nm
    obtain ⟨F, a, r⟩ := exists_zeroExtendedCocycle_ne_zero oV u.2.1 b (fun q => SurfaceActionWeightCriterion.norm_sub_one_lt_one_of_pow_prime_pow (m := m) (by rw [← map_pow, ← hm]; exact t _ (N.pow_index_mem q.1))) l1 l2 (e ▸ l3)
    have : FiniteDimensional ℂ_[p] (zeroExtendedCocycles θ) := sp ▸ FiniteDimensional.span_of_finite _ (Set.finite_range _)
    obtain ⟨G, j⟩ := LinearMap.surjective_of_injective (f := T.restrict st + 1) ((injective_iff_map_eq_zero _).2 fun G j => by
      replace j : T G + G = 0 := congrArg Subtype.val j
      obtain ⟨q, w⟩ := zi G G.2 (-1) 1 (by simpa using j)
      rw [show T G = 0 by rw [w, map_smul, show (ch · 0 - 1) = (· - 1) ∘ θ from funext fun x => by simp [e0], kt, smul_zero], zero_add] at j
      exact Subtype.ext j) ⟨F, a⟩
    obtain rfl : T G + G = F := congrArg Subtype.val j
    let K := θ.ker.map V.subtype
    have k : N ≤ K := fun n w => ⟨⟨n, le w⟩, t _ w, rfl⟩
    have w : g * M.x * g⁻¹ ∈ K := ⟨v, tv, e⟩
    have := operator_hom_cusp_line_eq_neg_mul M an nt oT (Subgroup.isOpen_mono k oN) (f := subgroupCharFunction K * G) ⟨(isLocallyConstant_subgroupCharFunction₂ (Subgroup.isOpen_mono k oN)).continuous.mul G.2.1, fun x n => by simp [subgroupCharFunction, n], fun x n q o => by
      simp only [subgroupCharFunction, Pi.mul_apply, n, o, K.mul_mem n o, if_true, one_mul]
      obtain ⟨x, n, rfl⟩ := n
      simpa [show θ x = 1 from n] using G.2.2.2 x q (V.map_subtype_le _ o)⟩ g 1 w
    rw [cut K k _ (pl G.2)] at this
    simp only [subgroupCharFunction, Pi.mul_apply, w, if_true] at this
    exact (r (by rw [e, Pi.add_apply]; linear_combination this)).elim
end ProPGrothendieck.SurfaceGroupOuterActions.K

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology LinearMap
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
theorem ad_tr {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (r : V →ₗ[K] W) (T : Module.End K V) (T' : Module.End K W)
    (h : ∀ v, r (T v) = T' (r v)) (k : ∀ v, r v = 0 → T v = 0) (s : ∀ w, ∃ v, T' w = r v) : trace K W T' = trace K V T := by
  obtain ⟨a, u⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨b, v⟩ := (range r).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have g : ∀ x, r (a (b (r x))) = r x := fun x => by
    rw [show b (r x) = ⟨r x, x, rfl⟩ from LinearMap.congr_fun v ⟨r x, x, rfl⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun u ⟨r x, x, rfl⟩)
  calc trace K W T' = trace K W (r ∘ₗ (a ∘ₗ b ∘ₗ T')) := congrArg _ (ext fun w => by obtain ⟨x, e⟩ := s w; simp [e, g])
    _ = trace K V ((a ∘ₗ b ∘ₗ r) * T) := (trace_comp_comm' _ _).trans (congrArg _ (ext fun x => by simp [h]))
    _ = _ := (trace_mul_comm _ _ _).trans (congrArg _ (ext fun x => sub_eq_zero.1 ((map_sub T _ _).symm.trans (k _ (by simp [g])))))
theorem ad_pi {K I : Type} [Field K] [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] (A : ∀ i, Module.End K (V i)) :
    trace K _ (pi fun i => A i ∘ₗ proj i : Module.End K (∀ i, V i)) = ∑ i, trace K _ (A i) := by
  have : (pi fun i => A i ∘ₗ proj i : Module.End K (∀ i, V i)) = ∑ i, single K V i ∘ₗ (A i ∘ₗ proj i) := ext fun x => by
    rw [LinearMap.sum_apply]; exact (Finset.univ_sum_single _).symm
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => (trace_comp_comm' _ _).trans (congrArg _ (ext fun x => by simp))
theorem index_ker_eq_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime] {V : Type} [Group V] {ζ : V →* ℂ_[p]} (n : ζ ≠ 1) (e : ζ ^ p = 1) : ζ.ker.index = p ∧ (∀ y ∉ ζ.ker, IsPrimitiveRoot (ζ y) p) ∧ Function.Injective fun i : Fin p => ζ ^ i.1 := by
  have q : ∀ y ∉ ζ.ker, IsPrimitiveRoot (ζ y) p := fun y m => by
    have := IsPrimitiveRoot.orderOf (ζ y)
    rwa [orderOf_eq_prime (show ζ y ^ p = 1 from DFunLike.congr_fun e y) m] at this
  obtain ⟨t, m⟩ : ∃ t, t ∉ ζ.ker := by_contra fun h => n (MonoidHom.ext fun y => by_contra fun m => h ⟨y, m⟩)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨((Nat.dvd_prime Fact.out).1 ?_).resolve_left fun h => m ((Subgroup.index_eq_one.1 h).ge trivial), q, fun i j h => Fin.ext ((q t m).pow_inj i.2 j.2 (DFunLike.congr_fun h t))⟩
  have k : ζ.ker = ζ.toHomUnits.ker := Subgroup.ext fun y => (Units.ext_iff (u := ζ.toHomUnits y) (v := 1)).symm
  have := Subgroup.card_dvd_of_le (show ζ.toHomUnits.range ≤ rootsOfUnity p ℂ_[p] by rintro _ ⟨y, rfl⟩; exact Units.ext (by simpa using DFunLike.congr_fun e y))
  rwa [(q t m).card_rootsOfUnity, ← Subgroup.index_ker, ← k] at this
theorem ad_of (lG : LogarithmsOnPolynomialFunctions) (_ : S2) : IndexCyclicCoveringRelation := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ cκ s e f U m o U' le ζ z n zp ke ψ y
  have H := ad_k lG p Q g a b G h1 h2 h3 h4 h5 E κ cκ s
  obtain ⟨ix1, pr, inj⟩ := index_ker_eq_of_pow_prime_eq_one n zp
  have km : ∀ t : U, t.1 ∈ U' ↔ ζ t = 1 := fun t => SetLike.ext_iff.1 ke t
  have o' : IsOpen (U' : Set Q) := by rw [← Subgroup.map_subgroupOf_eq_of_le le, ke]; exact isOpen_map_ker_of_finiteOrderCharacter o z
  have ci : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  have y' : ψ.comp (Subgroup.inclusion le) ∈ FiniteOrderCharacters₂ p U' := IsLocallyConstant.comp_continuous (g := ψ) y ci
  have yi : ∀ i : Fin p, ψ * ζ ^ i.1 ∈ FiniteOrderCharacters₂ p U := fun i => IsLocallyConstant.mul y (IsLocallyConstant.comp z (· ^ i.1))
  have := (H.2 U o).2.2
  have := (H.2 U' o').2.2
  choose A tA hA using fun i => ad_op H m o (yi i)
  obtain ⟨A', tA', hA'⟩ := ad_op H m o' y'
  obtain ⟨B, hB⟩ := exists_end_eq_bracket_logCombination H m
  have rs : ∀ (i : Fin p) (t : U'), (ψ * ζ ^ i.1) (Subgroup.inclusion le t) = ψ (Subgroup.inclusion le t) := fun i t => by
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply, (km _).1 t.2, one_pow, mul_one]
  let r : (∀ i : Fin p, ContinuousTwistedCocycles (ψ * ζ ^ i.1)) →ₗ[ℂ_[p]] ContinuousTwistedCocycles (ψ.comp (Subgroup.inclusion le)) := ∑ i, ((funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion le) ∘ₗ (ContinuousTwistedCocycles _).subtype).codRestrict _ fun c =>
    Submodule.subset_span ⟨(continuous_and_map_mul_of_mem_cocycles c.2).1.comp ci, fun u v => by simp only [comp_apply, funLeft_apply, Submodule.subtype_apply, map_mul, (continuous_and_map_mul_of_mem_cocycles c.2).2, rs]; rfl⟩) ∘ₗ proj i
  have rv : ∀ c t, (r c).1 t = ∑ i, (c i).1 (Subgroup.inclusion le t) := fun c t => by
    simp only [r, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]; rfl
  have tw : ∀ c, r (fun i => A i (c i)) = A' (r c) := fun c => Subtype.ext (funext fun t => by
    have := congrFun (hB (∑ i, ⟨_, indexOperator_aux_le_of_finiteOrder H o (yi i) (ad_ex o (c i).2)⟩)) t
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply] at this
    rw [rv, hA']
    refine (Finset.sum_congr rfl fun i _ => (hA i (c i) _).trans (congrFun (hB ⟨_, indexOperator_aux_le_of_finiteOrder H o (yi i) (ad_ex o (c i).2)⟩) t.1).symm).trans (this.trans (bracket_logCombination_congr_on_open_subgroup H m o' (fun w u => ?_) _ t.2))
    rw [Submodule.coe_sum, Finset.sum_apply, ad_e1 _ ⟨w, u⟩, rv]
    exact Finset.sum_congr rfl fun i _ => ad_e1 _ ⟨w, le u⟩)
  rw [Finset.sum_range fun i => ix e f (ψ * ζ ^ i), tA', Finset.sum_congr rfl fun i _ => tA i, ← ad_pi]
  refine ad_tr r _ _ (fun c => ?_) (fun c k => funext fun i => ?_) fun c => ?_
  · rw [pow_two, Module.End.mul_apply, ← tw, ← tw]
    exact congrArg r (funext fun i => by simp [pow_two])
  · have : A i (c i) = 0 := Subtype.ext (funext fun t => (hA ..).trans (congrFun (ad_b0 H m (isOpen_map_ker_of_finiteOrderCharacter o' y') ?_) _))
    · simp [pow_two, this]
    rintro _ ⟨w, u, rfl⟩ x
    let w' := Subgroup.inclusion le w
    have k1 : ∀ j : Fin p, (ψ * ζ ^ j.1) w' = 1 := fun j => (rs j w).trans u
    refine sub_eq_zero.1 ((ad_xn (ad_ex o (c i).2) ⟨w', k1 i, rfl⟩ x).trans (ite_eq_right_iff.2 fun _ => (ad_e1 _ w').trans ?_))
    refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp (fun j : Fin p => ζ ^ j.1) inj) (fun j => (c j).1 w') (funext fun v => ?_) i
    have := (rv c ⟨(v * w' * v⁻¹ : U), (km _).2 (ζ.normal_ker.conj_mem _ ((km w').1 w.2) v)⟩).symm.trans (congrFun (congrArg Subtype.val k) _)
    refine mul_left_cancel₀ (ψ.toHomUnits v).ne_zero (Eq.trans ?_ (this.trans (mul_zero _).symm))
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have d := (continuous_and_map_mul_of_mem_cocycles (c j).2).2
    have d1 := d (v * w' * v⁻¹) v
    rw [inv_mul_cancel_right, d, map_mul, map_mul, k1, mul_one, ← map_mul, mul_inv_cancel, map_one, one_mul] at d1
    change ψ v * ((c j).1 w' * (ζ ^ j.1) v) = (c j).1 (v * w' * v⁻¹)
    rw [MonoidHom.mul_apply] at d1
    linear_combination d1
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨d, dz, α, hd⟩ := sh_holds U ℂ_[p] ζ.ker (Fin p) ψ (fun i => ζ ^ i.1) (Units.mk0 _ p0) (z {1}) (IsLocallyConstant.continuous y) (by rw [ix1]; rfl) (ix1.trans_ne (Fact.out : p.Prime).ne_zero)
    (fun i t u => by rw [MonoidHom.mem_ker, MonoidHom.pow_apply, u, one_pow])
    (fun t => ⟨fun u => by simp [show ζ t = 1 from u], fun u => (Finset.sum_range fun i => ζ t ^ i).symm.trans ((pr t u).geom_sum_eq_zero (Fact.out : p.Prime).one_lt)⟩)
    (fun t => c.1 ⟨t.1.1, (km _).2 t.2⟩) (Submodule.subset_span ⟨(continuous_and_map_mul_of_mem_cocycles c.2).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun u v => (continuous_and_map_mul_of_mem_cocycles c.2).2 ⟨_, (km _).2 u.2⟩ ⟨_, (km _).2 v.2⟩⟩)
  let D : ∀ i : Fin p, ContinuousTwistedCocycles (ψ * ζ ^ i.1) := fun i => ⟨d i, dz i⟩
  have : A' (c - r D) = 0 := Subtype.ext (funext fun t => (hA' ..).trans (congrFun (ad_b0 H m (isOpen_map_ker_of_finiteOrderCharacter o' y') ?_) _))
  · exact ⟨_, by rw [pow_two, Module.End.mul_apply, sub_eq_zero.1 ((map_sub ..).symm.trans this), ← tw, ← tw]⟩
  rintro _ ⟨w, u, rfl⟩ x
  refine sub_eq_zero.1 ((ad_xn (ad_ex o' (c - r D).2) ⟨w, u, rfl⟩ x).trans (ite_eq_right_iff.2 fun _ => (ad_e1 _ w).trans ?_))
  have := hd ⟨Subgroup.inclusion le w, (km _).1 w.2⟩
  rw [show ψ (Subgroup.inclusion le w) = 1 from u, sub_self, mul_zero, add_zero] at this
  exact sub_eq_zero.2 (this.trans (rv D w).symm)
end ProPGrothendieck.VirtuallySolubleAction

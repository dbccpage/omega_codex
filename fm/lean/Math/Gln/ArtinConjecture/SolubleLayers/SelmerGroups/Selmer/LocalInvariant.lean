import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness

open Function Topology

namespace ArtinSoluble.Tate
open DiscreteCohomology Dual Selmer

variable {p : ℕ} {K : LimitField p} {w : Place p} {H : Subgroup (𝔾 p)} {A X Y : Type} [CommRing A]
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] {m n : ℕ}

instance : CompactSpace (Loc K.toSubgroup w) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact

@[simp] theorem toD_toK (g : Loc H w) : toD (toK g) = g := dif_pos g.2.1

theorem coe_toD {g : H} (h : ↑g ∈ w.D) : ((toD g : Loc H w) : 𝔾 p) = g := by rw [toD, dif_pos h]

theorem toD_mul {a b : H} (ha : ↑a ∈ w.D) (hb : ↑b ∈ w.D) : (toD (a * b) : Loc H w) = toD a * toD b :=
  Subtype.ext (by rw [coe_toD (g := a * b) (mul_mem ha hb), Subgroup.coe_mul, Subgroup.coe_mul, coe_toD ha, coe_toD hb])

variable (A X) in
theorem killed_quot (n : ℕ) : Killed A (X ⧸ (Ring.jacobson A ^ n • ⊤ : Submodule A X)) n :=
  fun r hr _ => Module.isTorsionBySet_quotient_ideal_smul X _ (a := ⟨r, hr⟩)

theorem Killed.le_ker (h : Killed A Y m) (f : X →ₗ[A] Y) (hn : m ≤ n) : Ring.jacobson A ^ n • ⊤ ≤ LinearMap.ker f :=
  Submodule.smul_le.2 fun r hr x _ => (f.map_smul r x).trans (h r (Ideal.pow_le_pow_right hn hr) _)

variable [Fact p.Prime]

variable (A) in
noncomputable def ep (g : 𝔾 p) : A := epsChar ⊤ A A ⟨g, Subgroup.mem_top g⟩

variable (A) in
structure IsTateTwistTwoCocycle (c : H → H → X) : Prop where
  p_mem : (p : A) ∈ nonunits A
  cont : IsCont A (uncurry c)
  eq : ∀ a b d : H, c (a * b) d + c a b = ep A a.1 • c b d + c a (b * d)

variable (A) in
noncomputable def d1 (u : H → X) (a b : H) : X := ep A a.1 • u b - u (a * b) + u a

theorem IsTateTwistTwoCocycle.map {c : H → H → X} (h : IsTateTwistTwoCocycle A c) (f : X →ₗ[A] Y) : IsTateTwistTwoCocycle A fun a b => f (c a b) :=
  ⟨h.p_mem, h.cont.map f, fun a b d => by simpa using congrArg f (h.eq a b d)⟩

theorem IsTateTwistTwoCocycle.res {c : H → H → X} (h : IsTateTwistTwoCocycle A c) {L : Subgroup (𝔾 p)} (hL : L ≤ H) :
    IsTateTwistTwoCocycle A fun a b => c (Subgroup.inclusion hL a) (Subgroup.inclusion hL b) :=
  ⟨h.p_mem, h.cont.comp ((continuous_inclusion hL).prodMap (continuous_inclusion hL)), fun a b d =>
    h.eq (Subgroup.inclusion hL a) (Subgroup.inclusion hL b) (Subgroup.inclusion hL d)⟩

theorem IsTateTwistTwoCocycle.add {c c' : H → H → X} (h : IsTateTwistTwoCocycle A c) (h' : IsTateTwistTwoCocycle A c') : IsTateTwistTwoCocycle A fun a b => c a b + c' a b :=
  ⟨h.p_mem, h.cont.add h'.cont, fun a b d => by rw [add_add_add_comm, h.eq, h'.eq, smul_add, add_add_add_comm]⟩

variable [CA.IsCNL A]

theorem ep_eq_map_eps (hp : (p : A) ∈ nonunits A) (ψ : ℤ_[p] →+* A) (g : 𝔾 p) : ep A g = ψ (eps p g) := epsChar_eq hp ψ _

theorem IsTateTwistTwoCocycle.d1 (hp : (p : A) ∈ nonunits A) {u : H → X} (hu : IsCont A u) : IsTateTwistTwoCocycle A (d1 A u) := by
  have he : IsCont A fun x : H × H => ep A x.1.1 := (isCont_epsChar (K := ⊤) hp).comp (by fun_prop)
  refine ⟨hp, ((he.smul (hu.comp continuous_snd)).sub (hu.comp continuous_mul)).add (hu.comp continuous_fst), fun a b d => ?_⟩
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  simp only [Tate.d1, ep_eq_map_eps hp ψ, Subgroup.coe_mul, map_mul, Units.val_mul, mul_assoc]
  module

theorem IsTateTwistTwoCocycle.cod {c : H → H → X} (h : IsTateTwistTwoCocycle A c) {N : Submodule A X} (hN : ∀ a b, c a b ∈ N) :
    IsTateTwistTwoCocycle A fun a b => (⟨c a b, hN a b⟩ : N) :=
  ⟨h.p_mem, .of_injective N.subtype N.subtype_injective h.cont, fun a b d => Subtype.ext (h.eq a b d)⟩

variable (K) in
theorem Killed.twist (h : Killed A X n) (hp : (p : A) ∈ nonunits A) :
    ∃ α : Representation ℤ K.toSubgroup X, IsTwist α ∧ ∀ g x, α g x = ep A g.1 • x := by
  have hT : IsTorsionKilledByPow p X := ⟨n, fun x => by
    rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]
    exact h _ (Ideal.pow_mem_pow (IsLocalRing.ringJacobson_eq_maximalIdeal A ▸ hp) n) x⟩
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  let _ := Module.compHom X ψ
  exact ⟨_, isTwist_twist K.toSubgroup hT, fun g x => ep_eq_map_eps hp ψ g.1 ▸ pmul_eq_smul hT _ x⟩

variable {c c' : Loc K.toSubgroup w → Loc K.toSubgroup w → X} {x y : X}

omit [CA.IsCNL A] in
theorem IsTateTwistTwoCocycle.mem_Z2 (h : IsTateTwistTwoCocycle A c) (hX : Killed A X n) {α : Representation ℤ K.toSubgroup X}
    (hα : ∀ g x, α g x = ep A g.1 • x) : (fun a b => c (toD a) (toD b)) ∈ Z2 α w.D := by
  have hf := h.cont.isLocallyConstant hX
  obtain ⟨U, hU⟩ := uniform_right hf
  obtain ⟨V, hV⟩ := uniform_right (hf.comp_continuous continuous_swap)
  refine ⟨⟨U ⊓ V, fun a b u v ha hb hu hv hu' hv' => ?_⟩, fun a b d ha hb hd => ?_⟩
  · simp only [toD_mul ha hu, toD_mul hb hv]
    exact (hU _ (by rw [coe_toD hu]; exact hu'.1) _ _).trans (hV _ (by rw [coe_toD hv]; exact hv'.2) _ _)
  · simp only [toD_mul ha hb, toD_mul hb hd, h.eq, hα, coe_toD ha]

scoped instance complete [Module.Finite A X] : IsAdicComplete (Ring.jacobson A) X :=
  IsLocalRing.ringJacobson_eq_maximalIdeal A ▸ CA.isAdicComplete_of_finite _

variable (A) in
theorem eq_of_discrete [Module.Finite A X]
    (h : ∀ (Y : Type) [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) (n : ℕ), Killed A Y n → f x = f y) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I := Ring.jacobson A)).2 fun n => h _ (Submodule.mkQ _) n (killed_quot A X n)

theorem IsTateTwistTwoCocycle.exists_hasInv [Module.Finite A X] (h : IsTateTwistTwoCocycle A c) : ∃ x, HasInv A c x := by
  choose x hx using fun n => (Ring.jacobson A ^ n • ⊤ : Submodule A X).mkQ_surjective (dinv fun a b => Submodule.mkQ _ (c a b))
  have key : ∀ (Y : Type) [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) {m n : ℕ}, Killed A Y m → m ≤ n →
      dinv (fun a b => f (c a b)) = f (x n) := by
    intro Y _ _ f m n hY hn
    obtain ⟨α, hα, e⟩ := (killed_quot A X n).twist K h.p_mem
    obtain ⟨β, hβ, -⟩ := hY.twist K h.p_mem
    exact (inv_map hα hβ.tors (Submodule.liftQ _ f (hY.le_ker f hn)).toAddMonoidHom
      ((h.map (Submodule.mkQ _)).mem_Z2 (killed_quot A X n) e)).trans (congrArg _ (hx n).symm)
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := Ring.jacobson A) x fun {m n} hn =>
    (key _ (Submodule.mkQ _) (killed_quot A X m) le_rfl).symm.trans (key _ _ (killed_quot A X m) hn)
  exact ⟨y, fun Y _ _ f n hY => (key Y f hY le_rfl).trans
    (LinearMap.sub_mem_ker_iff.1 (hY.le_ker f le_rfl (SModEq.sub_mem.1 (hy n))))⟩

omit [CA.IsCNL A] in
theorem HasInv.map (h : HasInv A c x) (f : X →ₗ[A] Y) : HasInv A (fun a b => f (c a b)) (f x) :=
  fun Z _ _ g => h Z (g ∘ₗ f)

theorem HasInv.unique [Module.Finite A X] (h : HasInv A c x) (h' : HasInv A c y) : x = y :=
  eq_of_discrete A fun Y _ _ f n hY => (h Y f n hY).symm.trans (h' Y f n hY)

theorem IsTateTwistTwoCocycle.spec (h : IsTateTwistTwoCocycle A c) : ∃ x : Submodule.span A (Set.range (uncurry c)), x = localInvariantCoeff A c ∧
    HasInv A (fun a b => ⟨c a b, Submodule.subset_span ⟨(a, b), rfl⟩⟩) x :=
  have := Module.Finite.iff_fg.2 h.cont.fg_span
  ⟨_, rfl, Classical.epsilon_spec (h.cod _).exists_hasInv⟩

theorem IsTateTwistTwoCocycle.hasInv (h : IsTateTwistTwoCocycle A c) : HasInv A c (localInvariantCoeff A c) :=
  let ⟨_, e, hx⟩ := h.spec; e ▸ hx.map (Submodule.subtype _)

theorem IsTateTwistTwoCocycle.localInvariant_map (h : IsTateTwistTwoCocycle A c) (f : X →ₗ[A] Y) : localInvariantCoeff A (fun a b => f (c a b)) = f (localInvariantCoeff A c) := by
  obtain ⟨x, e, hx⟩ := h.spec
  obtain ⟨y, e', hy⟩ := (h.map f).spec
  have := Module.Finite.iff_fg.2 (h.map f).cont.fg_span
  have hle : Submodule.span A (Set.range (uncurry c)) ≤
      (Submodule.span A (Set.range (uncurry fun a b => f (c a b)))).comap f :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun t => Submodule.subset_span (Set.mem_range_self t))
  rw [← e, ← e', hy.unique (hx.map (f.restrict hle))]; rfl

theorem IsTateTwistTwoCocycle.localInvariant_add (h : IsTateTwistTwoCocycle A c) (h' : IsTateTwistTwoCocycle A c') : localInvariantCoeff A (fun a b => c a b + c' a b) = localInvariantCoeff A c + localInvariantCoeff A c' := by
  have H : IsTateTwistTwoCocycle A fun a b => (c a b, c' a b) := by simpa using (h.map (.inl A X X)).add (h'.map (.inr A X X))
  have := H.localInvariant_map (LinearMap.fst A X X + LinearMap.snd A X X)
  rw [LinearMap.add_apply, ← H.localInvariant_map, ← H.localInvariant_map] at this
  exact this

theorem localInvariant_coboundary (hp : (p : A) ∈ nonunits A) {u : Loc K.toSubgroup w → X} (hu : IsCont A u) : localInvariantCoeff A (d1 A u) = 0 := by
  obtain ⟨N, hN, hm, -⟩ := id hu
  have := Module.Finite.iff_fg.2 hN
  have hv : IsCont A fun a => (⟨u a, hm a⟩ : N) := .of_injective N.subtype N.subtype_injective hu
  refine ((IsTateTwistTwoCocycle.d1 hp hv).localInvariant_map N.subtype).trans ((congrArg _ ?_).trans (map_zero _))
  generalize (fun a => (⟨u a, hm a⟩ : N)) = v at hv
  refine (IsTateTwistTwoCocycle.d1 hp hv).hasInv.unique fun Y _ _ f n hY => ?_
  obtain ⟨α, hα, e⟩ := hY.twist K hp
  rw [map_zero, dinv, inv_eq_zero_iff hα (((IsTateTwistTwoCocycle.d1 hp hv).map f).mem_Z2 hY e)]
  obtain ⟨U, hU⟩ := uniform_right (T := Unit) (((hv.map f).isLocallyConstant hY).comp_continuous continuous_fst)
  refine ⟨fun a => f (v (toD a)), ⟨U, fun a b ha hb h => ?_⟩, fun a b ha hb => by simp [d1, e, toD_mul ha hb, coe_toD ha]⟩
  simp only [toD_mul ha hb]
  exact hU _ (by rwa [coe_toD hb]) _ ()

theorem IsTateTwistTwoCocycle.approx (h : IsTateTwistTwoCocycle A c) (h0 : localInvariantCoeff A c = 0) {N : Submodule A X} (hN : ∀ a b, c a b ∈ N) :
    ∃ u, IsLocallyConstant u ∧ (∀ a, u a ∈ N) ∧ ∀ a b, c a b + Tate.d1 A u a b ∈ Ring.jacobson A • N := by
  have h1 := (h.cod hN).hasInv _ (Submodule.mkQ _) 1 (killed_quot A N 1)
  obtain ⟨α, hα, e⟩ := (killed_quot A N 1).twist K h.p_mem
  rw [show localInvariantCoeff A (fun a b => (⟨c a b, hN a b⟩ : N)) = 0 from Subtype.ext (((h.cod hN).localInvariant_map N.subtype).symm.trans h0),
    map_zero, dinv, inv_eq_zero_iff hα (((h.cod hN).map _).mem_Z2 (killed_quot A N 1) e)] at h1
  obtain ⟨u, ⟨U, hU⟩, hu⟩ := h1
  have hl : IsLocallyConstant (loc w u) := (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(fun x : Loc K.toSubgroup w => (g⁻¹ * x).1) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun x hx => by
      simpa using hU (toK g) (toK (g⁻¹ * x)) g.2.1 (g⁻¹ * x).2.1 hx⟩
  obtain ⟨s, hs⟩ := (Ring.jacobson A ^ 1 • ⊤ : Submodule A N).mkQ_surjective.hasRightInverse
  refine ⟨fun a => s (-loc w u a), hl.comp fun x => (s (-x)).1, fun a => (s _).2, fun a b => ?_⟩
  refine Submodule.smul_mono_left (pow_one (Ring.jacobson A)).le ?_
  refine (Submodule.mem_smul_top_iff _ N (⟨c a b, hN a b⟩ + Tate.d1 A (fun a => s (-loc w u a)) a b)).1 ?_
  have := hu (toK a) (toK b) a.2.1 b.2.1
  simp only [toD_toK, e, Subgroup.coe_inclusion] at this
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  simp only [map_add, this, Tate.d1, map_sub, map_smul, hs _, loc, map_mul]
  module

theorem IsTateTwistTwoCocycle.exists_d1 (h : IsTateTwistTwoCocycle A c) (h0 : localInvariantCoeff A c = 0) : ∃ u, IsCont A u ∧ ∀ a b, c a b + Tate.d1 A u a b = 0 := by
  wlog hX : Module.Finite A X generalizing X
  · obtain ⟨N, hN, hm, -⟩ := h.cont
    have h' := h.cod fun a b => hm (a, b)
    obtain ⟨u, hu, e⟩ := this h' (Subtype.ext ((h'.localInvariant_map N.subtype).symm.trans h0)) (Module.Finite.iff_fg.2 hN)
    exact ⟨_, hu.map N.subtype, fun a b => congrArg Subtype.val (e a b)⟩
  let F : ℕ → Submodule A X := fun n => Ring.jacobson A ^ n • ⊤
  let T := fun n => {u // IsLocallyConstant u ∧ ∀ a b, c a b + Tate.d1 A u a b ∈ F n}
  have step : ∀ n (u : T n), ∃ v : T (n + 1), ∀ a, u.1 a ≡ v.1 a [SMOD F n] := by
    rintro n ⟨u, hu, e⟩
    have hc : IsCont A u := .of_isLocallyConstant hu
    obtain ⟨v, hv, h1, h2⟩ := (h.add (.d1 h.p_mem hc)).approx
      (by rw [h.localInvariant_add (.d1 h.p_mem hc), h0, localInvariant_coboundary h.p_mem hc, add_zero]) e
    refine ⟨⟨u + v, hu.add hv, fun a b => ?_⟩, fun a => SModEq.sub_mem.2 (by simpa using h1 a)⟩
    convert h2 a b using 1
    · simp only [F, pow_succ', mul_smul]
    · simp only [Tate.d1, Pi.add_apply]; module
  choose s hs using step
  let U : ∀ n, T n := Nat.rec ⟨0, .const 0, by simp [F]⟩ s
  choose u hu using fun a => IsPrecomplete.prec' (I := Ring.jacobson A) (fun n => (U n).1 a)
    ((AdicCompletion.isAdicCauchy_iff _ _ _).2 fun n => hs n (U n) a)
  refine ⟨u, isCont_iff_of_finite.2 fun n a => ((U n).2.1.eventually_eq a).mono fun b e =>
    SModEq.sub_mem.1 ((hu b n).symm.trans (e ▸ hu a n)), fun a b => IsHausdorff.haus' (I := Ring.jacobson A) _ fun n => ?_⟩
  exact (SModEq.rfl.add ((((hu b n).smul _).sub (hu _ n)).add (hu a n))).symm.trans (SModEq.zero.2 ((U n).2.2 a b))

theorem IsTateTwistTwoCocycle.exists_finite {c : H → H → X} (h : IsTateTwistTwoCocycle A c) : ∃ (N : Submodule A X) (c' : H → H → N),
    Module.Finite A N ∧ IsTateTwistTwoCocycle A c' ∧ c = fun a b => N.subtype (c' a b) :=
  let ⟨N, hN, hm, _⟩ := h.cont; ⟨N, _, Module.Finite.iff_fg.2 hN, h.cod fun a b => hm (a, b), rfl⟩

theorem IsTateTwistTwoCocycle.localInvariantCoeff_of_isDeep (h : IsTateTwistTwoCocycle A c) {τ φ : Loc K.toSubgroup w} (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hu : w.I ≤ K)
    (ψ : ℤ_[p] →+* A) : ψ (w.tame τ) • localInvariantCoeff A c = c τ φ - c φ τ := by
  obtain ⟨N, c, _, hc, rfl⟩ := h.exists_finite
  replace h := hc
  rw [h.localInvariant_map, ← map_smul, ← map_sub]
  refine congrArg _ (eq_of_discrete A fun Y _ _ f n hY => ?_)
  obtain ⟨α, hα, e⟩ := hY.twist K h.p_mem
  let _ := Module.compHom Y ψ
  have := inv_deep hα hq hu ((h.map f).mem_Z2 hY e) (τ := toK τ) (φ := toK φ) rfl rfl
  rw [pmul_eq_smul hα.tors, toD_toK, toD_toK] at this
  rwa [map_smul, ← h.hasInv Y f n hY, map_sub]

theorem IsTateTwistTwoCocycle.localInvariant_res (h : IsTateTwistTwoCocycle A c) {L : LimitField p} (hL : L.toSubgroup ≤ K) :
    localInvariantCoeff A (fun a b : Loc L.toSubgroup w => c (Subgroup.inclusion (inf_le_inf_left _ hL) a)
      (Subgroup.inclusion (inf_le_inf_left _ hL) b)) = L.toSubgroup.relIndex (w.D ⊓ K) • localInvariantCoeff A c := by
  obtain ⟨N, c, _, hc, rfl⟩ := h.exists_finite
  replace h := hc
  have h' := h.res (inf_le_inf_left _ hL)
  rw [h.localInvariant_map, h'.localInvariant_map, ← map_nsmul]
  refine congrArg _ (eq_of_discrete A fun Y _ _ f n hY => ?_)
  obtain ⟨α, hα, e⟩ := hY.twist K h.p_mem
  rw [map_nsmul, ← h.hasInv Y f n hY, ← h'.hasInv Y f n hY]
  refine (inv_congr fun a b ha hb => ?_).trans (inv_res hα hL ((h.map f).mem_Z2 hY e))
  simp only [toD, Subgroup.coe_inclusion, ha, hb, dite_true]; rfl

theorem IsTateTwistTwoCocycle.sum_localInvariant_eq_zero {c : K.toSubgroup → K.toSubgroup → X} (h : IsTateTwistTwoCocycle A c) (hK : TotallyComplex K.toSubgroup)
    {S : Set (Place p)} (hS : IsLevel K S) {σ : Type} [Fintype σ] {v : σ → Place p} (hv : IsReps K S v)
    (hu : ∀ w ∉ S, Unram2 w.D w c) : ∑ i, localInvariantCoeff A (fun a b : Loc K.toSubgroup (v i) => c (toK a) (toK b)) = 0 := by
  obtain ⟨N, c, _, hc, rfl⟩ := h.exists_finite
  replace h := hc
  have h' := fun i => h.res (inf_le_right (a := (v i).D))
  rw [Finset.sum_congr rfl fun i _ => (h' i).localInvariant_map N.subtype, ← map_sum, ← N.subtype.map_zero]
  refine congrArg _ (eq_of_discrete A fun Y _ _ f n hY => ?_)
  obtain ⟨α, hα, e⟩ := hY.twist K h.p_mem
  have hz : (fun a b => f (c a b)) ∈ Z2 α ⊤ := ⟨smoothOn₂_of ((h.cont.map f).isLocallyConstant hY) _, fun a b d _ _ _ => by
    rw [e]; exact (h.map f).eq a b d⟩
  rw [map_sum, map_zero, ← sum_inv hK hS.toIsPrimeSet hv hα hz fun w hw => ?_]
  · refine Finset.sum_congr rfl fun i _ => ((h' i).hasInv Y f n hY).symm.trans (inv_congr fun a b ha hb => ?_)
    simp only [toD, ha, hb, dite_true]; rfl
  refine mem_B2_of_unram (smooth_of_isOpen fun x => ?_) hα.tors (fun g hg x => ?_) (Z2_anti le_top hz) fun a b j ha hb hj =>
    (hu w hw a b j ha hb hj).imp (congrArg f ∘ Subtype.ext) (congrArg f ∘ Subtype.ext)
  · have he : IsCont A fun x : K.toSubgroup => ep A x.1 := (isCont_epsChar (K := ⊤) h.p_mem).comp (by fun_prop)
    simp only [e]
    exact (he.smul (.const x)).isLocallyConstant hY {x}
  · rw [e, ep, epsChar_eq_one (g := ⟨g.1, Subgroup.mem_top _⟩)
      (Place.eps_eq_one_of_mem_I (fun h => hw (hS.pPlaces_subset h)) hg), Units.val_one, one_smul]

end ArtinSoluble.Tate

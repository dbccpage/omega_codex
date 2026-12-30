import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Vertex
open Filter Topology Layers.Existence

section definitions
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

def characters (H : Type) [Group H] [TopologicalSpace H] : Submodule R (H → R) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x y => by simp [hf.2, hg.2, add_add_add_comm]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x y => by simp [hf.2, mul_add]⟩

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H]

variable {R} in
theorem comp_mem_characters [TopologicalSpace H] {f : G → R} (hf : f ∈ characters R G) {j : H →* G}
    (hj : Continuous j) : f ∘ j ∈ characters R H :=
  ⟨hf.1.comp hj, fun x y => by simp [hf.2]⟩

variable {R} in
theorem character_pow {f : G → R} (hf : f ∈ characters R G) (x : G) (n : ℕ) : f (x ^ n) = n * f x := by
  induction n with
  | zero => simpa using hf.2 1 1
  | succ n ih => rw [pow_succ, hf.2, ih]; push_cast; ring

def extendable (j : H →* G) : Submodule R (H → R) where
  carrier := {f | ∃ (O : Subgroup G) (h : ∀ x, j x ∈ O), IsOpen (O : Set G) ∧
    ∃ F ∈ characters R O, F ∘ j.codRestrict O h = f}
  zero_mem' := ⟨⊤, fun _ => trivial, isOpen_univ, 0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨O, h, hO, F, hF, rfl⟩ ⟨O', h', hO', F', hF', rfl⟩
    exact ⟨O ⊓ O', fun x => ⟨h x, h' x⟩, hO.inter hO', _, add_mem
      (comp_mem_characters hF (j := Subgroup.inclusion inf_le_left) (continuous_subtype_val.subtype_mk _))
      (comp_mem_characters hF' (j := Subgroup.inclusion inf_le_right)
        (continuous_subtype_val.subtype_mk _)), rfl⟩
  smul_mem' := by
    rintro c _ ⟨O, h, hO, F, hF, rfl⟩
    exact ⟨O, h, hO, _, Submodule.smul_mem _ c hF, rfl⟩

end definitions

def CharactersLift (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ O : Subgroup G, IsOpen (O : Set G) → ∀ f : O →* Multiplicative (ZMod p), IsLocallyConstant f →
    ∃ F ∈ characters ℤ_[p] O, ∀ x, PadicInt.toZMod (F x) = (f x).toAdd

variable {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [TopologicalSpace G] [Group H] {j : H →* G}

theorem isLocallyConstant_toZMod : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (mem_ball_iff_norm.1 hy)
  rw [← sub_eq_zero, ← map_sub, hz]
  simp

theorem coe_mem_extendable {f : H → ℤ_[p]} (hf : f ∈ extendable ℤ_[p] j) :
    (fun x => algebraMap ℚ_[p] ℂ_[p] (f x)) ∈ extendable ℂ_[p] j := by
  obtain ⟨O, h, hO, F, hF, rfl⟩ := hf
  exact ⟨O, h, hO, fun x => algebraMap ℚ_[p] ℂ_[p] (F x),
    ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp hF.1), by simp [hF.2]⟩, rfl⟩

namespace CharactersLift
variable [IsTopologicalGroup G] (hG : CharactersLift p G)
include hG

theorem exists_lift (f : H →* Multiplicative (ZMod p)) (N : OpenNormalSubgroup G)
    (hN : ∀ x, j x ∈ N → f x = 1) :
    ∃ F ∈ extendable ℤ_[p] j, ∀ x, PadicInt.toZMod (F x) = (f x).toAdd := by
  let q := QuotientGroup.mk' N.toSubgroup
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have hq : Continuous q := continuous_quot_mk
  obtain ⟨g, hg⟩ : ∃ g : (q.comp j).range →* Multiplicative (ZMod p),
      ∀ x, g ((q.comp j).rangeRestrict x) = f x :=
    ⟨(q.comp j).rangeRestrict.liftOfSurjective (MonoidHom.rangeRestrict_surjective _)
      ⟨f, fun x hx => hN x ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hx))⟩, by simp⟩
  have hO : IsOpen ((q.comp j).range.comap q : Set G) :=
    (isOpen_discrete ((q.comp j).range : Set (G ⧸ N.toSubgroup))).preimage hq
  obtain ⟨F, hF, h⟩ := hG _ hO (g.comp (q.subgroupComap _))
    ((IsLocallyConstant.of_discrete g).comp_continuous
      ((hq.comp continuous_subtype_val).subtype_mk _))
  exact ⟨_, ⟨(q.comp j).range.comap q, fun x => ⟨x, rfl⟩, hO, F, hF, rfl⟩,
    fun x => (h _).trans (congrArg _ (hg x))⟩

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_ne_zero {y : G} (hy : IsProP p y) (h1 : y ≠ 1) :
    ∃ (V : OpenNormalSubgroup G) (n : ℕ) (h : y ^ n ∈ V.toSubgroup),
      ∃ φ ∈ characters ℂ_[p] V.toSubgroup, φ ⟨_, h⟩ ≠ 0 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_ne h1.symm
  obtain ⟨m, hm⟩ := (hy.eventually_mem (N.isOpen.mem_nhds N.one_mem)).exists
  obtain ⟨F, hF, h⟩ := hG.exists_lift (j := zpowersHom G y)
    (Int.castAddHom (ZMod p)).toMultiplicative N fun n hn => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd n.toAdd p).2 (by_contra fun hp => ?_)
      obtain ⟨a, b, hab⟩ :=
        ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hp).pow_left (m := m)
      refine hN (N.toSubgroup.mul_mem (N.toSubgroup.zpow_mem hm a) (N.toSubgroup.zpow_mem hn b)) ?_
      rw [zpowersHom_apply, ← zpow_natCast, ← zpow_mul', ← zpow_mul', ← zpow_add, Nat.cast_pow, hab,
        zpow_one]
  have h0 : F (.ofAdd 1) ≠ 0 := fun h0 => by simpa [h0] using h (.ofAdd 1)
  obtain ⟨O, hyO, hO, φ, hφ, he⟩ := coe_mem_extendable hF
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO O.one_mem
  have hy' : y ∈ O := by simpa using hyO (.ofAdd 1)
  have he : φ ⟨y, hy'⟩ = algebraMap ℚ_[p] ℂ_[p] (F (.ofAdd 1)) := by simpa using congrFun he (.ofAdd 1)
  refine ⟨V, _, V.toSubgroup.pow_index_mem y, _, comp_mem_characters hφ
    (j := Subgroup.inclusion (H := V.toSubgroup) hV) (continuous_subtype_val.subtype_mk _), ?_⟩
  refine (character_pow hφ ⟨y, hy'⟩ _).trans_ne (mul_ne_zero ?_ (by simpa [he] using h0))
  exact Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite

variable [T2Space G] [TopologicalSpace H] [CompactSpace H] (hj : Continuous j)
  (hi : Function.Injective j) {T : Set H} (hT : T.Finite) (hd : Dense (Subgroup.closure T : Set H))
include hj hi hT hd

theorem integral_le : characters ℤ_[p] H ≤ extendable ℤ_[p] j := by
  have : Finite T := hT
  have hfg : (characters ℤ_[p] H).FG := Module.Finite.iff_fg.1 <|
    .of_injective (LinearMap.funLeft ℤ_[p] ℤ_[p] ((↑) : T → H) ∘ₗ Submodule.subtype _) <|
      (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext <| funext <|
        mem_of_dense_closure hd f.2.1 f.2.2 ⊥ isClosed_singleton fun x hx => congrFun hf ⟨x, hx⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson _)
    fun f hf => ?_
  let g : H →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (PadicInt.toZMod (f x))) (by simp [hf.2])
  have hg : IsLocallyConstant g := isLocallyConstant_toZMod.comp_continuous hf.1
  obtain ⟨U, hU, hUg⟩ := (hj.isClosedEmbedding hi).isOpen_iff.1 (hg {1})
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using hUg.ge g.map_one)
  obtain ⟨F, hF, h⟩ := hG.exists_lift (j := j) g N fun x hx => hUg.le (hN hx)
  have hs : f - F ∈ characters ℤ_[p] H := by
    obtain ⟨O, _, _, F, hF, rfl⟩ := hF
    exact sub_mem hf (comp_mem_characters hF (hj.subtype_mk _))
  have hdvd (x) : (p : ℤ_[p]) ∣ (f - F) x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [h, g]
  choose u hu using hdvd
  have hu : f - F = (p : ℤ_[p]) • u := funext hu
  have hp : Function.Injective ((p : ℤ_[p]) * ·) := mul_right_injective₀ (NeZero.ne _)
  rw [hu] at hs
  rw [eq_add_of_sub_eq' hu]
  refine Submodule.add_mem_sup hF (Submodule.smul_mem_smul PadicInt.p_nonunit ⟨?_, fun x y => hp ?_⟩)
  · exact ((continuous_const.mul continuous_id).isClosedEmbedding hp).continuous_iff.2 hs.1
  · exact (hs.2 x y).trans (mul_add _ _ _).symm

theorem characters_le : characters ℂ_[p] H ≤ extendable ℂ_[p] j := by
  have rational (f : H → ℚ_[p]) (hf : f ∈ characters ℚ_[p] H) :
      (fun x => algebraMap ℚ_[p] ℂ_[p] (f x)) ∈ extendable ℂ_[p] j := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.1.continuousOn
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] C
    have hlt (x) : ‖f x‖ < ‖a‖ := (hC x trivial).trans_lt ha
    have h0 : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt 1))
    let g (x) : ℤ_[p] := ⟨f x / a, (norm_div _ _).trans_le (div_le_one_of_le₀ (hlt x).le (norm_nonneg _))⟩
    have hg : g ∈ characters ℤ_[p] H := ⟨(hf.1.div_const a).subtype_mk _,
      fun x y => Subtype.ext ((congrArg (· / a) (hf.2 x y)).trans (add_div _ _ _))⟩
    convert Submodule.smul_mem _ (algebraMap ℚ_[p] ℂ_[p] a)
      (coe_mem_extendable (hG.integral_le hj hi hT hd hg)) using 1
    exact funext fun x => (congrArg _ (mul_div_cancel₀ (f x) h0).symm).trans (map_mul _ _ _)
  intro φ hφ
  let W := Submodule.span ℚ_[p] (φ '' T)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (hT.image φ)
  let ψ (x) : W := ⟨φ x, mem_of_dense_closure hd hφ.1 hφ.2 W.toAddSubgroup W.closed_of_finiteDimensional
    (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) x⟩
  have hψ (x y) : ψ (x * y) = ψ x + ψ y := Subtype.ext (hφ.2 x y)
  let b := Module.finBasis ℚ_[p] W
  have h : φ = ∑ i, (b i).1 • fun x => algebraMap ℚ_[p] ℂ_[p] (b.coord i (ψ x)) := by
    ext x
    refine (congrArg Subtype.val (b.sum_repr (ψ x))).symm.trans ?_
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ (b i).1).trans (mul_comm _ _)
  rw [h]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (rational _
    ⟨(b.coord i).continuous_of_finiteDimensional.comp (hφ.1.subtype_mk _), by simp [hψ]⟩)

end CharactersLift
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Vertex

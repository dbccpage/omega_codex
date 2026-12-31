import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.IndexPSubgroup

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology Filter Pointwise
noncomputable section

section Top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem isLocallyConstant_of_mul_right_invariant₂ {Y : Type*} (g : G → Y) (W : Set G) (hW : IsOpen W) (h1 : (1 : G) ∈ W)
    (h : ∀ y, ∀ w ∈ W, g (y * w) = g y) : IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  refine ⟨(fun w => y⁻¹ * w) ⁻¹' W, hW.preimage (continuous_const.mul continuous_id), by simpa using h1,
    fun w hw => ?_⟩
  have := h y (y⁻¹ * w) hw
  rwa [mul_inv_cancel_left] at this

theorem isOpen_of_mul_mem_nhds_one (S : Set G) (V : Set G) (hV : V ∈ 𝓝 (1 : G)) (h : ∀ z ∈ S, ∀ v ∈ V, z * v ∈ S) :
    IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have t : Tendsto (fun w => z⁻¹ * w) (𝓝 z) (𝓝 1) := by
    have := (continuous_const_mul z⁻¹).tendsto z
    rwa [inv_mul_cancel] at this
  refine mem_of_superset (t hV) fun w hw => ?_
  have := h z hz _ hw
  simpa using this

theorem exists_nhds_one_mul_right_invariant [CompactSpace G] {Y : Type*} (f : G → Y) (hf : IsLocallyConstant f) :
    ∃ V ∈ 𝓝 (1 : G), ∀ v ∈ V, ∀ y, f (y * v) = f y := by
  haveI : Finite (Set.range f) := hf.range_finite
  have hV : ∀ m : Set.range f, ∃ V ∈ 𝓝 (1 : G), f ⁻¹' {m.1} * V ⊆ f ⁻¹' {m.1} := fun m =>
    compact_open_separated_mul_right (hf.isClosed_fiber m.1).isCompact (hf.isOpen_fiber m.1) subset_rfl
  choose V hV1 hV2 using hV
  refine ⟨⋂ m, V m, Filter.iInter_mem.2 hV1, fun v hv y => ?_⟩
  have hv' := Set.mem_iInter.1 hv ⟨f y, y, rfl⟩
  have := hV2 ⟨f y, y, rfl⟩ (Set.mul_mem_mul (show y ∈ f ⁻¹' {f y} from rfl) hv')
  exact this

end Top

variable (p : ℕ) [Fact p.Prime]

section Mod
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type) [AddCommGroup M] [Module (ZMod p) M]

def locConstFuns : Submodule (ZMod p) (G → M) where
  carrier := {f | IsLocallyConstant f}
  add_mem' ha hb := IsLocallyConstant.add ha hb
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' c f hf := hf.comp (fun m => c • m)

def locConstRightTranslate (z : G) : locConstFuns p G M →ₗ[ZMod p] locConstFuns p G M where
  toFun f := ⟨fun y => f.1 (y * z), f.2.comp_continuous (continuous_mul_const z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def locConstRep : Representation (ZMod p) G (locConstFuns p G M) where
  toFun := locConstRightTranslate p G M
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun w => by
    show f.1 (w * 1) = f.1 w; rw [mul_one])
  map_mul' y z := LinearMap.ext fun f => Subtype.ext (funext fun w => by
    show f.1 (w * (y * z)) = f.1 (w * y * z); rw [mul_assoc])

variable {p G M}
theorem rE_app (z : G) (f : locConstFuns p G M) (y : G) : (locConstRep p G M z f).1 y = f.1 (y * z) := rfl

theorem smooth_of_exists_nhds_fixing {X : Type} [AddCommGroup X] [Module (ZMod p) X] (ρ : Representation (ZMod p) G X)
    (h : ∀ v, ∃ V ∈ 𝓝 (1 : G), ∀ w ∈ V, ρ w v = v) : HasOpenStabilizers p ρ := by
  intro v
  obtain ⟨V, hV, hw⟩ := h v
  refine isOpen_of_mul_mem_nhds_one _ V hV fun z hz w hw' => ?_
  show ρ (z * w) v = v
  rw [map_mul, Module.End.mul_apply, hw w hw']; exact hz

theorem smooth_locConstRep [CompactSpace G] : HasOpenStabilizers p (locConstRep p G M) := by
  refine smooth_of_exists_nhds_fixing _ fun f => ?_
  obtain ⟨V, hV, hf⟩ := exists_nhds_one_mul_right_invariant f.1 f.2
  exact ⟨V, hV, fun w hw => Subtype.ext (funext fun y => hf w hw y)⟩

variable (r : Representation (ZMod p) G M)

def orbitFuns : Submodule (ZMod p) (locConstFuns p G M) where
  carrier := {f | ∃ m, ∀ y, f.1 y = r y m}
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩; exact ⟨m + n, fun y => by
      show f.1 y + g.1 y = _; rw [hm, hn, map_add]⟩
  zero_mem' := ⟨0, fun y => by simp⟩
  smul_mem' := by
    rintro c f ⟨m, hm⟩; exact ⟨c • m, fun y => by
      show c • f.1 y = _; rw [hm, map_smul]⟩

theorem orbitFuns_le_comap (z : G) : orbitFuns r ≤ (orbitFuns r).comap (locConstRep p G M z) := by
  rintro f ⟨m, hm⟩
  exact ⟨r z m, fun y => by
    show f.1 (y * z) = _; rw [hm, map_mul, Module.End.mul_apply]⟩

abbrev locConstQuotient := locConstFuns p G M ⧸ orbitFuns r

def locConstQuotientRep : Representation (ZMod p) G (locConstQuotient r) := (locConstRep p G M).quotient (orbitFuns r) (orbitFuns_le_comap r)

theorem rQ_mk₂ (z : G) (f : locConstFuns p G M) :
    locConstQuotientRep r z (Submodule.Quotient.mk f) = Submodule.Quotient.mk (locConstRep p G M z f) := rfl

theorem smooth_locConstQuotientRep [CompactSpace G] : HasOpenStabilizers p (locConstQuotientRep r) := by
  refine smooth_of_exists_nhds_fixing _ fun q => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨V, hV, hf⟩ := exists_nhds_one_mul_right_invariant f.1 f.2
  refine ⟨V, hV, fun w hw => ?_⟩
  rw [rQ_mk₂]; congr 1; exact Subtype.ext (funext fun y => hf w hw y)

def orbitFun (hr : HasOpenStabilizers p r) (m : M) : locConstFuns p G M :=
  ⟨fun y => r y m, isLocallyConstant_of_mul_right_invariant₂ _ _ (hr m) (by simp) (fun y w hw => by
    simp only [map_mul, Module.End.mul_apply]; rw [show r w m = m from hw])⟩

theorem orbitFunction_mem_S (hr : HasOpenStabilizers p r) (m : M) : orbitFun r hr m ∈ orbitFuns r := ⟨m, fun _ => rfl⟩

theorem orbitFunction_apply (hr : HasOpenStabilizers p r) (m : M) (y : G) : (orbitFun r hr m).1 y = r y m := rfl

end Mod

section Maps
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B C : Type} [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [AddCommGroup C] [Module (ZMod p) C]
variable {rA : Representation (ZMod p) G A} {rB : Representation (ZMod p) G B}
  {rC : Representation (ZMod p) G C}

def locConstFunsMap (i : A →ₗ[ZMod p] B) : locConstFuns p G A →ₗ[ZMod p] locConstFuns p G B where
  toFun f := ⟨fun y => i (f.1 y), f.2.comp i⟩
  map_add' f g := Subtype.ext (funext fun y => map_add i _ _)
  map_smul' c f := Subtype.ext (funext fun y => map_smul i _ _)

theorem Em_app (i : A →ₗ[ZMod p] B) (f : locConstFuns p G A) (y : G) : (locConstFunsMap p i f).1 y = i (f.1 y) := rfl

theorem locConstFunsMap_locConstRep (i : A →ₗ[ZMod p] B) (z : G) (f : locConstFuns p G A) :
    locConstFunsMap p i (locConstRep p G A z f) = locConstRep p G B z (locConstFunsMap p i f) := rfl

theorem Em_S (i : A →ₗ[ZMod p] B) (hi : ∀ y a, i (rA y a) = rB y (i a)) :
    orbitFuns rA ≤ (orbitFuns rB).comap (locConstFunsMap p i) := by
  rintro f ⟨m, hm⟩
  exact ⟨i m, fun y => by rw [Em_app, hm, hi]⟩

def locConstQuotientMap (i : A →ₗ[ZMod p] B) (hi : ∀ y a, i (rA y a) = rB y (i a)) : locConstQuotient rA →ₗ[ZMod p] locConstQuotient rB :=
  Submodule.mapQ _ _ (locConstFunsMap p i) (Em_S p i hi)

theorem quotientFunctionsMap_mk (i : A →ₗ[ZMod p] B) (hi : ∀ y a, i (rA y a) = rB y (i a)) (f : locConstFuns p G A) :
    locConstQuotientMap p i hi (Submodule.Quotient.mk f) = Submodule.Quotient.mk (locConstFunsMap p i f) := rfl

theorem quotientFunctionsMap_equivariant (i : A →ₗ[ZMod p] B) (hi : ∀ y a, i (rA y a) = rB y (i a)) (z : G) (q : locConstQuotient rA) :
    locConstQuotientMap p i hi (locConstQuotientRep rA z q) = locConstQuotientRep rB z (locConstQuotientMap p i hi q) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rfl

theorem locConstFunsMap_injective (i : A →ₗ[ZMod p] B) (h : Function.Injective i) : Function.Injective (locConstFunsMap (G := G) p i) :=
  fun f g e => Subtype.ext (funext fun y => h (congrArg (fun F => F.1 y) e))

theorem locConstFunsMap_surjective (π : B →ₗ[ZMod p] C) (h : Function.Surjective π) :
    Function.Surjective (locConstFunsMap (G := G) p π) := by
  intro g
  refine ⟨⟨fun y => Function.surjInv h (g.1 y), show IsLocallyConstant _ from g.2.comp (Function.surjInv h)⟩, Subtype.ext (funext fun y => ?_)⟩
  exact Function.surjInv_eq h _

theorem Em_exact (i : A →ₗ[ZMod p] B) (π : B →ₗ[ZMod p] C) (hex : Function.Exact i π) :
    Function.Exact (locConstFunsMap (G := G) p i) (locConstFunsMap p π) := by
  intro g
  constructor
  · intro h0
    have hy : ∀ y, ∃ a, i a = g.1 y := fun y =>
      (hex _).1 (by have := congrArg (fun F => F.1 y) h0; exact this)
    let s : B → A := fun b => if h : ∃ a, i a = b then h.choose else 0
    refine ⟨⟨fun y => s (g.1 y), show IsLocallyConstant _ from g.2.comp s⟩, Subtype.ext (funext fun y => ?_)⟩
    show i (s (g.1 y)) = g.1 y
    simp only [s, dif_pos (hy y)]
    exact (hy y).choose_spec
  · rintro ⟨f, rfl⟩
    exact Subtype.ext (funext fun y => (hex _).2 ⟨f.1 y, rfl⟩)

theorem quotientFunctionsMap_injective (i : A →ₗ[ZMod p] B) (hi : ∀ y a, i (rA y a) = rB y (i a)) (h : Function.Injective i) :
    Function.Injective (locConstQuotientMap p i hi) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [quotientFunctionsMap_mk, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨b, hb⟩ := hq
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨f.1 1, fun y => h ?_⟩
  have h1 := hb 1
  rw [Em_app, map_one, Module.End.one_apply] at h1
  rw [hi, h1, ← Em_app p i f y, hb]

theorem quotientFunctionsMap_exact (i : A →ₗ[ZMod p] B) (π : B →ₗ[ZMod p] C) (hi : ∀ y a, i (rA y a) = rB y (i a))
    (hπ : ∀ y b, π (rB y b) = rC y (π b)) (hB : HasOpenStabilizers p rB) (hs : Function.Surjective π)
    (hex : Function.Exact i π) : Function.Exact (locConstQuotientMap p i hi) (locConstQuotientMap p π hπ) := by
  intro q
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  constructor
  · intro h0
    rw [quotientFunctionsMap_mk, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    obtain ⟨b, rfl⟩ := hs c
    have h1 : locConstFunsMap p π (g - orbitFun rB hB b) = 0 := Subtype.ext (funext fun y => by
      show π (g.1 y - rB y b) = 0
      rw [map_sub, ← Em_app p π g y, hc, hπ, sub_self])
    obtain ⟨f, hf⟩ := (Em_exact p i π hex _).1 h1
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    rw [quotientFunctionsMap_mk, hf, Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).2 (orbitFunction_mem_S rB hB b),
      sub_zero]
  · rintro ⟨q', hq'⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [← hq', quotientFunctionsMap_mk, quotientFunctionsMap_mk]
    have : locConstFunsMap p π (locConstFunsMap p i f) = 0 := Subtype.ext (funext fun y => (hex _).2 ⟨f.1 y, rfl⟩)
    rw [this, Submodule.Quotient.mk_zero]

theorem quotientFunctionsMap_surjective (π : B →ₗ[ZMod p] C) (hπ : ∀ y b, π (rB y b) = rC y (π b)) (h : Function.Surjective π) :
    Function.Surjective (locConstQuotientMap p π hπ) := by
  intro q
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨f, rfl⟩ := locConstFunsMap_surjective (G := G) p π h g
  exact ⟨_, quotientFunctionsMap_mk p π hπ f⟩

end Maps

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound

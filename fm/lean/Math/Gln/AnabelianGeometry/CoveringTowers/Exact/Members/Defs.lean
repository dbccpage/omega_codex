import Gln.AnabelianGeometry.CoveringTowers.Exact.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Matrix

section Characters

variable (p : ℕ) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (U : Subgroup E)

def characterSpace : Submodule (ZMod p) (U → ZMod p) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x y => by simp only [Pi.add_apply, h.2, h'.2]; ring⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x y => by simp [h.2, mul_add]⟩

def Characters : Type := characterSpace p U

namespace Characters

instance instAddCommGroup : AddCommGroup (Characters p U) := inferInstanceAs (AddCommGroup (characterSpace p U))

instance instModuleZMod : Module (ZMod p) (Characters p U) := inferInstanceAs (Module (ZMod p) (characterSpace p U))

instance instFunLikeSubtypeMemSubgroupZMod : FunLike (Characters p U) U (ZMod p) := ⟨Subtype.val, Subtype.val_injective⟩

variable {p U} {U' : Subgroup E}

def comap (f : U' →ₜ* U) : Characters p U →ₗ[ZMod p] Characters p U' where
  toFun s := ⟨fun x => s (f x), s.2.1.comp f.continuous,
    fun x y => (congrArg s (map_mul f x y)).trans (s.2.2 _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrict (h : U' ≤ U) : Characters p U →ₗ[ZMod p] Characters p U' :=
  comap ⟨Subgroup.inclusion h, continuous_inclusion h⟩

def act [U.Normal] : Representation (ZMod p) E (Characters p U) where
  toFun e := comap ⟨(MulAut.conjNormal e⁻¹).toMonoidHom,
    Continuous.subtype_mk (by fun_prop : Continuous fun x : U => e⁻¹ * x * e⁻¹⁻¹) _⟩
  map_one' := LinearMap.ext fun s => DFunLike.ext _ _ fun x =>
    congrArg s (Subtype.ext (show (1 : E)⁻¹ * x * 1⁻¹⁻¹ = x by group))
  map_mul' a b := LinearMap.ext fun s => DFunLike.ext _ _ fun x =>
    congrArg s (Subtype.ext (show (a * b)⁻¹ * x * (a * b)⁻¹⁻¹ = b⁻¹ * (a⁻¹ * x * a⁻¹⁻¹) * b⁻¹⁻¹ by group))

theorem act_apply [U.Normal] (e : E) (s : Characters p U) (x : U) :
    act e s x = s (MulAut.conjNormal e⁻¹ x) := rfl

def IsCupPrimitive (s t : Characters p U) (h : U → ZMod p) : Prop :=
  Continuous h ∧ ∀ x y, h (x * y) = h x + h y + s x * t y

def johnson [U.Normal] (c : E) : Characters p U →ₗ[ZMod p] Module.End (ZMod p) (Characters p U) :=
  Classical.epsilon fun B => ∀ s t h, IsCupPrimitive s t h → ∀ x,
    B s t x = h (MulAut.conjNormal c x) - h x

end Characters

def normalFrattini : Subgroup E :=
  (Subgroup.normalClosure ((⁅U, U⁆ : Subgroup E) ∪ (· ^ p) '' (U : Set E))).topologicalClosure

instance instNormalNormalFrattini : (normalFrattini p U).Normal := Subgroup.is_normal_topologicalClosure _

def centralizerModulo (N : Subgroup E) [N.Normal] : Subgroup E :=
  (Subgroup.centralizer (U.map (QuotientGroup.mk' N) : Set (E ⧸ N))).comap (QuotientGroup.mk' N)

end Characters

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p g G)
  (Φ : Extension (SurfaceGroup p g) G)

structure Setting : Prop where
  genus : 3 ≤ g
  prime : 4 * g - 1 ≤ p
  liesOver : Φ.LiesOver ρ
  isAsymmetric : Φ.IsAsymmetric ρ

abbrev DualModule : Type := Characters p (derived Φ.kernel 1)

def translation (x : Layer Φ.kernel) : Module.End (ZMod p) (DualModule Φ) :=
  Characters.act (Quotient.out x : Φ.kernel).1

def fixedSpace (L : Subgroup Φ.group) : Submodule (ZMod p) (DualModule Φ) :=
  Representation.invariants (Characters.act.comp L.subtype)

def magnusKernel (W : Subgroup Φ.group) : Subgroup Φ.group :=
  centralizerModulo Φ.kernel (normalFrattini p W)

def johnsonOperators (C : Subgroup Φ.group) (s : DualModule Φ) :
    Set (Module.End (ZMod p) (DualModule Φ)) :=
  (fun c => Characters.johnson c s) '' C

structure IsDeep (S : Finset (DualModule Φ)) (L : Subgroup Φ.group) (η : DualModule Φ) : Prop where
  derived_le : derived Φ.kernel 1 ≤ L
  isOpenIn : IsOpenIn L Φ.kernel
  mem_fixedSpace : η ∈ fixedSpace Φ L
  annihilator : ∀ a ∈ Submodule.span (ZMod p) (Set.range (translation Φ)), a η = 0 → ∀ s ∈ S, a s = 0
  stabilizer : ∀ x ∈ Φ.kernel, Characters.act x η - η ∈ Submodule.span (ZMod p) S → x ∈ L

def layerAction (e : Φ.group) : Layer Φ.kernel →ₜ* Layer Φ.kernel :=
  Layer.conjugate e fun x hx => Subgroup.Normal.conj_mem inferInstance x hx e

structure Model where
  complex : Crowell p (Layer Φ.kernel)
  rank_eq : complex.rank = 2 * g
  action : complex.Action (layerAction Φ)
  hom : derived Φ.kernel 1 →ₜ* Multiplicative complex.module
  surjective : Function.Surjective hom
  hom_eq_one : ∀ x, hom x = 1 ↔ x.1 ∈ derived Φ.kernel 2
  hom_conj : ∀ e x, (hom (MulAut.conjNormal e x)).toAdd = action.rep e (hom x).toAdd
  inner : ∀ (x : Φ.kernel) v, action.rep x v = Iwasawa.of p (Layer.mk _ x) • v

variable {Φ} in
structure Model.Pairing (M : Model Φ) where
  form : M.complex.module →+ M.complex.module →+ Iwasawa p (Layer Φ.kernel)
  smul_left : ∀ (a : Iwasawa p (Layer Φ.kernel)) v w, form (a • v) w = a * form v w
  skew : ∀ v w, form w v = -Iwasawa.map p (ContinuousMonoidHom.inv _) (form v w)
  perfect : ∀ f : Module.Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module, ∃! w, ∀ v, form v w = f v
  equivariant : ∀ e v w, form (M.action.rep e v) (M.action.rep e w) =
    ρ.multiplier (Φ.proj e) • Iwasawa.map p (layerAction Φ e) (form v w)
  isotropic : ∃ u : Fin 2 → M.complex.module, (∀ i j, form (u i) (u j) = 0) ∧
    ∀ (a : Fin 2 → Iwasawa p (Layer Φ.kernel)) (w : M.complex.module), ∑ i, a i • u i = p • w →
      ∀ i, (p : Iwasawa p (Layer Φ.kernel)) ∣ a i

variable {Φ}

def Avoids (ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]) (S : Finset (DualModule Φ)) : Prop :=
  ∀ s ∈ S, ∃ x, s x ≠ (ψ x).toAdd.toZMod

structure RootTwist (V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
    (ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]) (h : ℕ) where
  root : PadicAlgCl p
  isPrimitiveRoot : IsPrimitiveRoot root (p ^ (h + 1))
  level : Subgroup Φ.group
  [normal : level.Normal]
  isOpenIn : IsOpenIn level Φ.kernel
  rep : ↥(derived Φ.kernel 1 ⊔ level) →* Matrix (Fin n) (Fin n) (PadicAlgCl p)
  rep_level : ∀ x, x.1 ∈ level → rep x = 1
  rep_derived : ∀ x, rep (Subgroup.inclusion le_sup_left x) =
    root ^ ((ψ x).toAdd.toZModPow (h + 1)).val • V₀ x

attribute [instance] RootTwist.normal

def RootTwist.IsDeepTwist {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
    {ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]} {h : ℕ} (D : RootTwist V₀ ψ h)
    (S : Finset (DualModule Φ)) {L : Subgroup Φ.group}
    (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) : Prop :=
  ∃ (h₁ : derived Φ.kernel 1 ≤ L) (h₂ : L ≤ derived Φ.kernel 1 ⊔ D.level) (η : Characters p L),
    IsDeep Φ S L (Characters.restrict h₁ η) ∧
      ∀ x, σ x = (D.root ^ p ^ h) ^ (η x).val • D.rep (Subgroup.inclusion h₂ x)

structure IsStableSpace (C : Subgroup Φ.group) {L : Subgroup Φ.group}
    (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
    (Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)) : Prop where
  coboundary : ∀ v, (fun x => σ x *ᵥ v - v) ∈ Z
  isCocycle : ∀ z ∈ Z, IsCocycle σ z
  conj : ∀ c ∈ C, ∀ hc : ∀ x ∈ L, c * x * c⁻¹ ∈ L, ∀ z ∈ Z, (fun x : L => z ⟨_, hc x x.2⟩) ∈ Z

end MainClauses.AnabelianReciprocity.Tower.Exact

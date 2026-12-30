import Gln.AnabelianGeometry.ReciprocityLaw.Local.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.BothWeightsDescent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicAbsGalois_smul_coe galoisExtendCompletion_continuous padicAbsGalois_smul_algebraMap)
open AbsoluteGrothendieck.L0 (chi)
open AbsoluteGrothendieck.FreeProPHodgeTateWeights (isContinuousHomToCp)

namespace LayerForms
variable {p : ℕ} [Fact p.Prime]

theorem chi_mul (s t : padicAbsGaloisGroup p) : chi p (s * t) = chi p s * chi p t := by
  simp only [chi, map_mul, Units.val_mul]

theorem chi_one : chi p 1 = 1 := by simp only [chi, map_one, Units.val_one]

theorem smul_chi_mul (s t : padicAbsGaloisGroup p) (w : ℕ) (z : ℂ_[p]) :
    s • (chi p t ^ w * t • z) = chi p t ^ w * (s * t) • z :=
  (smul_mul' s _ _).trans (congrArg₂ (· * ·)
    ((smul_pow' s (chi p t) w).trans (congrArg (· ^ w) (padicAbsGalois_smul_algebraMap s _)))
    (mul_smul s t z).symm)

variable {K : Type} [Field K] {X : Extension K} {R : OpenSubgroup X.E}

def conj (r : R.toSubgroup) (x : ↥(R.toSubgroup ⊓ X.Δ)) : ↥(R.toSubgroup ⊓ X.Δ) :=
  ⟨r.1⁻¹ * x * r.1, R.toSubgroup.mul_mem (R.toSubgroup.mul_mem r⁻¹.2 x.2.1) r.2,
    Subgroup.Normal.conj_mem' (H := X.Δ) inferInstance _ x.2.2 _⟩

variable (p R) in
def space : Submodule ℂ_[p] (↥(R.toSubgroup ⊓ X.Δ) → ℂ_[p]) where
  carrier := X.layerForms p R
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x y => by
    simp only [Pi.add_apply, hf.2, hg.2, add_add_add_comm]⟩
  smul_mem' a _ hf := ⟨hf.1.const_smul a, fun x y => by simp only [Pi.smul_apply, hf.2, smul_add]⟩

variable [Algebra ℚ_[p] K] (c : Chart p X) (w : ℕ)

theorem smul_ι (r : X.E) (z : AlgebraicClosure K) : (c.π r).1 • c.ι z = c.ι (X.proj r z) :=
  (padicAbsGalois_smul_coe _ (c.θ z)).trans (congrArg _ (c.apply r z).symm)

theorem cyclotomic_eq (r : X.E) :
    algebraMap ℚ_[p] ℂ_[p] (cyclotomicCharacter _ p (X.proj r).toRingEquiv : ℤ_[p]) =
      chi p (c.π r) := by
  rw [AnabelianReciprocityLaw.Weights.Embedding.cyclotomicCharacter_eq c.θ.toRingEquiv.toRingHom
    (σ := (X.proj r).toRingEquiv) (s := (c.π r).1.toRingEquiv) (c.apply r)]
  rfl

def Equivariant (f : ↥(R.toSubgroup ⊓ X.Δ) → ℂ_[p]) (r : X.E) : Prop :=
  ∀ x y : ↥(R.toSubgroup ⊓ X.Δ), (y : X.E) = r * x * r⁻¹ → f y = chi p (c.π r) ^ w * (c.π r).1 • f x

theorem layerFormsOfWeight_eq : X.layerFormsOfWeight c.ι R w =
    Submodule.span ℂ_[p] {f | f ∈ X.layerForms p R ∧ ∀ r ∈ R, Equivariant c w f r} := by
  refine congrArg (Submodule.span ℂ_[p]) (Set.ext fun f => and_congr_right fun _ =>
    forall₂_congr fun r _ => ?_)
  rw [cyclotomic_eq c]
  refine ⟨fun h => h (MulSemiringAction.toRingEquiv _ ℂ_[p] (c.π r).1) (galoisExtendCompletion_continuous _)
    (smul_ι c r), fun h σ hσ hι => ?_⟩
  have e : ⇑σ = fun z => (c.π r).1 • z :=
    (AnabelianReciprocityLaw.Weights.Embedding.denseRange_padicComplex c.ι.toRingHom).equalizer hσ
      (galoisExtendCompletion_continuous _) (funext fun z => (hι z).trans (smul_ι c r z).symm)
  rw [e]
  exact h

def act (r : R.toSubgroup) : space p R →+ space p R :=
  .mk' (fun f => ⟨fun x => chi p (c.π r) ^ w * (c.π r).1 • f.1 (conj r x),
    continuous_const.mul ((galoisExtendCompletion_continuous _).comp (f.2.1.comp
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _))),
    fun x y => by
      have h : conj r (x * y) = conj r x * conj r y := Subtype.ext (by simp [conj, mul_assoc])
      simp only [h, f.2.2, ← mul_add]
      exact congrArg _ (smul_add (c.π r).1 (f.1 _) (f.1 _))⟩)
    fun f g => Subtype.ext (funext fun x =>
      (congrArg _ (smul_add (c.π r).1 (f.1 _) (g.1 _))).trans (mul_add _ _ _))

theorem act_apply (r : R.toSubgroup) (f : space p R) (x) :
    (act c w r f).1 x = chi p (c.π r) ^ w * (c.π r).1 • f.1 (conj r x) := rfl

theorem act_mul (r s : R.toSubgroup) (f : space p R) :
    act c w (r * s) f = act c w r (act c w s f) := by
  refine Subtype.ext (funext fun x => ?_)
  have h : conj (r * s) x = conj s (conj r x) := Subtype.ext (by simp [conj, mul_assoc])
  rw [act_apply, act_apply, act_apply, h, smul_chi_mul, Subgroup.coe_mul, map_mul, Subgroup.coe_mul,
    chi_mul, mul_pow, mul_assoc]

theorem act_smul (r : R.toSubgroup) (a : ℂ_[p]) (f : space p R) :
    act c w r (a • f) = ((c.π r).1 • a) • act c w r f :=
  Subtype.ext (funext fun _ =>
    (congrArg _ (smul_mul' (c.π r).1 a (f.1 _))).trans (mul_left_comm _ _ _))

theorem act_eq_iff (r : R.toSubgroup) (f : space p R) : act c w r f = f ↔ Equivariant c w f.1 r := by
  refine ⟨fun h x y e => ?_, fun h => Subtype.ext (funext fun x =>
    (h (conj r x) x (by simp [conj, mul_assoc])).symm)⟩
  have hx : conj r y = x := Subtype.ext (by simp [conj, e, mul_assoc])
  rw [← hx, ← act_apply, h]

theorem act_of_mem (r : R.toSubgroup) (hr : r.1 ∈ X.Δ) (f : space p R) : act c w r f = f := by
  refine (act_eq_iff c w r f).2 fun x y e => ?_
  let d : ↥(R.toSubgroup ⊓ X.Δ) := ⟨r, r.2, hr⟩
  have h : f.1 (y * d) = f.1 (d * x) := congrArg f.1 (Subtype.ext (eq_mul_inv_iff_mul_eq.1 e))
  rw [f.2.2, f.2.2, add_comm] at h
  rw [MonoidHom.mem_ker.1 (c.ker.ge hr), Subgroup.coe_one, chi_one, one_pow, one_mul]
  exact (add_left_cancel h).trans (one_smul (padicAbsGaloisGroup p) (f.1 x)).symm

theorem mem_layerFormsOfWeight {f : ↥(R.toSubgroup ⊓ X.Δ) → ℂ_[p]} (hf : f ∈ X.layerForms p R)
    {U : Subgroup X.E} (hU : IsOpen (U : Set X.E)) (h : ∀ r ∈ U, Equivariant c w f r) :
    f ∈ X.layerFormsOfWeight c.ι R w := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨F, _, hF⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    ((X.proj.isOpenMap_of_sigmaCompact X.surjective X.continuous _ (hU.inter R.isOpen)).mem_nhds
      ⟨1, ⟨U.one_mem, R.one_mem⟩, map_one _⟩)
  let B := Field.powerBasisOfFiniteOfSeparable K F
  have key := AnabelianReciprocityLaw.Weights.Semilinear.mem_span_invariants
    ((MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p]).comp
      (c.Γ.subtype.comp (c.π.comp R.toSubgroup.subtype)))
    (act c w) (act_mul c w) (act_smul c w) (t := c.ι B.gen)
    ((Set.finite_range fun j : F →ₐ[K] AlgebraicClosure K => c.ι (j B.gen)).subset (by
      rintro _ ⟨r, rfl⟩
      exact ⟨(X.proj r).toAlgHom.comp F.val, (smul_ι c r _).symm⟩))
    (x := ⟨f, hf⟩) fun r hr => by
      obtain ⟨u, ⟨hu, huR⟩, e⟩ := @hF (X.proj r) (AlgHom.congr_fun
        (B.algHom_ext (f := (X.proj r).toAlgHom.comp F.val) (g := F.val)
          (c.ι.injective ((smul_ι c r _).symm.trans hr))))
      let v : R.toSubgroup := ⟨u, huR⟩
      rw [← mul_inv_cancel_left v r, act_mul, act_of_mem c w (v⁻¹ * r) (X.proj.eq_iff.1 e.symm)]
      exact (act_eq_iff c w v _).2 (h u hu)
  rw [layerFormsOfWeight_eq]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (space p R).subtype key)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g.2, fun r hr => (act_eq_iff c w ⟨r, hr⟩ g).1 (hg _)⟩

theorem exists_openSubgroup {V : Subgroup c.π.ker} (hV : IsOpen (V : Set c.π.ker)) :
    ∃ R : OpenSubgroup X.E, R.toSubgroup.subgroupOf c.π.ker = V := by
  obtain ⟨W, hW, e⟩ := hV
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (e.ge V.one_mem)
  refine ⟨⟨V.map c.π.ker.subtype ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩,
    le_antisymm (fun x hx => ?_) fun x hx => Subgroup.mem_subgroupOf.2
      (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hx))⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, n, hn, h⟩ :=
    Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_subgroupOf.1 hx)
  obtain rfl : n = (v⁻¹ * x : c.π.ker) := eq_inv_mul_of_mul_eq h
  exact (V.mul_mem_cancel_left (V.inv_mem hv)).1 (e.le (hN hn))

variable (R) in
def equiv : R.toSubgroup.subgroupOf c.π.ker ≃ₜ* ↥(R.toSubgroup ⊓ X.Δ) where
  toFun u := ⟨u.1.1, u.2, c.ker.le u.1.2⟩
  invFun x := ⟨⟨x.1, c.ker.ge x.2.2⟩, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def EquivariantOn {V : Subgroup c.π.ker} (ψ : V → ℂ_[p]) (U : Subgroup X.E) : Prop :=
  ∀ e ∈ U, ∀ (u : V) (y : c.π.ker), (y : X.E) = e * ((u : c.π.ker) : X.E) * e⁻¹ →
    ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = chi p (c.π e) ^ w * (c.π e : padicAbsGaloisGroup p) • ψ u

variable {c w} {f : ↥(R.toSubgroup ⊓ X.Δ) → ℂ_[p]} {ψ : R.toSubgroup.subgroupOf c.π.ker → ℂ_[p]}

theorem isHom_comp (hf : f ∈ X.layerForms p R) : isContinuousHomToCp p _ (f ∘ equiv R c) :=
  ⟨hf.1.comp (equiv R c).continuous, fun u v => hf.2 (equiv R c u) (equiv R c v)⟩

theorem comp_mem_layerForms (hψ : isContinuousHomToCp p _ ψ) : ψ ∘ (equiv R c).symm ∈ X.layerForms p R :=
  ⟨hψ.1.comp (equiv R c).symm.continuous, fun x y => hψ.2 ((equiv R c).symm x) ((equiv R c).symm y)⟩

theorem equivariantOn_comp (h : ∀ r ∈ R, Equivariant c w f r) :
    EquivariantOn c w (f ∘ equiv R c) R.toSubgroup := fun r hr u y e =>
  have hy : y.1 ∈ R.toSubgroup := e ▸ mul_mem (mul_mem hr u.2) (inv_mem hr)
  ⟨hy, h r hr (equiv R c u) (equiv R c ⟨y, hy⟩) e⟩

theorem comp_mem_layerFormsOfWeight (hψ : isContinuousHomToCp p _ ψ) {U : Subgroup X.E}
    (hU : IsOpen (U : Set X.E)) (h : EquivariantOn c w ψ U) :
    ψ ∘ (equiv R c).symm ∈ X.layerFormsOfWeight c.ι R w :=
  mem_layerFormsOfWeight c w (comp_mem_layerForms hψ) hU fun r hr x y e =>
    (h r hr ((equiv R c).symm x) ((equiv R c).symm y).1 e).2

theorem layerHasWeight_iff :
    X.LayerHasWeight c.ι R w ↔ HasForm p c.π (R.toSubgroup.subgroupOf c.π.ker) w := by
  constructor
  · intro h
    rw [Extension.LayerHasWeight, layerFormsOfWeight_eq, Ne, Submodule.span_eq_bot] at h
    obtain ⟨f, hf, h0⟩ := not_forall₂.1 h
    exact ⟨f ∘ equiv R c, R.toSubgroup, R.isOpen,
      fun e => h0 (funext fun x => congrFun e ((equiv R c).symm x)), isHom_comp hf.1,
      equivariantOn_comp hf.2⟩
  · rintro ⟨ψ, U, hU, h0, hψ, h⟩
    exact (Submodule.ne_bot_iff _).2 ⟨_, comp_mem_layerFormsOfWeight hψ hU h,
      fun e => h0 (funext fun u => congrFun e (equiv R c u))⟩

theorem layerWeightsZeroOne_iff : (∀ R, X.LayerWeightsZeroOne c.ι R) ↔ AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p c.π := by
  constructor
  · intro h V hV ψ hψ
    obtain ⟨R, rfl⟩ := exists_openSubgroup c hV
    have key := h R _ (comp_mem_layerForms hψ)
    rw [layerFormsOfWeight_eq, layerFormsOfWeight_eq, ← Submodule.span_union] at key
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.funLeft ℂ_[p] ℂ_[p] (equiv R c)) key)
    rintro _ ⟨f, hf | hf, rfl⟩
    · refine ⟨isHom_comp hf.1, (0 : ℕ), R.toSubgroup, .inl rfl, R.isOpen, fun r => ?_⟩
      rw [zpow_natCast]
      exact equivariantOn_comp hf.2 r
    · refine ⟨isHom_comp hf.1, (1 : ℕ), R.toSubgroup, .inr rfl, R.isOpen, fun r => ?_⟩
      rw [zpow_natCast]
      exact equivariantOn_comp hf.2 r
  · intro h R f hf
    refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.funLeft ℂ_[p] ℂ_[p] (equiv R c).symm)
      (h _ (R.isOpen.preimage continuous_subtype_val) _ (isHom_comp (c := c) hf)))
    rintro _ ⟨ψ, ⟨hψ, k, U, rfl | rfl, hU, e⟩, rfl⟩
    · refine Submodule.mem_sup_left (comp_mem_layerFormsOfWeight hψ hU fun r => ?_)
      rw [← zpow_natCast]
      exact e r
    · refine Submodule.mem_sup_right (comp_mem_layerFormsOfWeight hψ hU fun r => ?_)
      rw [← zpow_natCast]
      exact e r

end LayerForms

theorem weightsAgree (p : ℕ) [Fact p.Prime] : WeightsAgree p := fun _ _ _ _ _ =>
  ⟨LayerForms.layerWeightsZeroOne_iff, fun _ _ => LayerForms.layerHasWeight_iff⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

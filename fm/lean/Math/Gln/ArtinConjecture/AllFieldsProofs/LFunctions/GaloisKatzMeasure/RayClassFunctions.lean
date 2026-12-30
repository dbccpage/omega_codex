import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAbove
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Pointwise commutatorElement
namespace ArtinAllFieldsLemmas.FiniteOrderTwistDensity
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace}

def ext (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S))) :
    (ArtinAllFieldsProofs.Z.Gal K (levelOf K S) → ℂ_[p]) →ₗ[ℂ_[p]] GQ → ℂ_[p] where
  toFun F g := if h : g ∈ K.fixingSubgroup then F (rec.symm (QuotientGroup.mk ⟨g, h⟩)) else 0
  map_add' F F' := funext fun g => by
    simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := funext fun g => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

variable (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S)))

theorem ext_apply (F : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) → ℂ_[p]) (g : K.fixingSubgroup) :
    ext rec F g = F (rec.symm (QuotientGroup.mk g)) := by
  show (if h : (g : GQ) ∈ K.fixingSubgroup then _ else _) = _
  rw [dif_pos g.2]

theorem pull_ext (F : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) → ℂ_[p]) : pull rec (ext rec F) = F := funext fun x => by
  rw [pull, ext_apply, QuotientGroup.out_eq', MulEquiv.symm_apply_apply]

theorem not_under (hS : IsFinitePlaceSet K.fixingSubgroup S) {v : QPlace} (hv : v ∉ S) :
    ∀ w ∈ levelOf K S, v.ideal.under (𝓞 K) ≠ w.asIdeal := by
  rintro w ⟨v', hv', hw'⟩ e
  have := v'.isMaximal.isPrime
  have := v.isMaximal.isPrime
  obtain ⟨g, hg, he⟩ := ArtinAllFieldsLemmas.ExtensionFieldLevel.trans_primes K v'.ideal v.ideal (hw'.trans e.symm)
  exact hv ((QPlace.ext (he.trans (QPlace.smul_ideal g v').symm) : v = g • v') ▸ hS.stable g hg v' hv')

theorem inertia_mem (hS : IsFinitePlaceSet K.fixingSubgroup S) {v : QPlace} (hv : v ∉ S) {i : K.fixingSubgroup}
    (hi : (i : GQ) ∈ v.I) : i ∈ galKer K (levelOf K S) :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right
    (Subgroup.subset_normalClosure ⟨v, not_under hS hv, hi⟩))

theorem commutator_mem (a b : K.fixingSubgroup) : (b * a)⁻¹ * (a * b) ∈ galKer K (levelOf K S) := by
  refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ?_)
  have e : (b * a)⁻¹ * (a * b) = ⁅a⁻¹, b⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem continuousOn_ext (hr : Continuous rec.symm) {F : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) → ℂ_[p]}
    (hF : Continuous F) : ContinuousOn (ext rec F) K.fixingSubgroup := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (K.fixingSubgroup : Set GQ).domRestrict (ext rec F) =
      fun g : K.fixingSubgroup => F (rec.symm (QuotientGroup.mk g)) := funext fun g => ext_apply rec F g
  rw [this]
  exact hF.comp (hr.comp QuotientGroup.continuous_mk)

theorem isFn_ext (hS : IsFinitePlaceSet K.fixingSubgroup S) (hr : Continuous rec.symm)
    {F : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) → ℂ_[p]} (hF : Continuous F) :
    IsFn K.fixingSubgroup S (ext rec F) where
  cont := continuousOn_ext rec hr hF
  comm := fun g hg a ha b hb => by
    lift g to K.fixingSubgroup using hg
    lift a to K.fixingSubgroup using ha
    lift b to K.fixingSubgroup using hb
    simp only [← Subgroup.coe_mul, ext_apply]
    refine congrArg F (congrArg rec.symm (QuotientGroup.eq.2 ?_))
    have e : (g * (a * b))⁻¹ * (g * (b * a)) = (a * b)⁻¹ * (b * a) := by group
    rw [e]
    exact commutator_mem b a
  unr := fun v hv g hg i hi hiv => by
    lift g to K.fixingSubgroup using hg
    lift i to K.fixingSubgroup using hi
    simp only [← Subgroup.coe_mul, ext_apply]
    rw [QuotientGroup.mk_mul_of_mem _ (inertia_mem hS hv hiv)]

theorem isChar_ext (hS : IsFinitePlaceSet K.fixingSubgroup S) (hr : Continuous rec.symm)
    {χ : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ} (hχ : ArtinAllFieldsProofs.Z.Cont χ) :
    IsChar K.fixingSubgroup S (ext rec fun x => (χ x : ℂ_[p])) where
  cont := continuousOn_ext rec hr hχ
  one := by
    rw [← Subgroup.coe_one K.fixingSubgroup, ext_apply, QuotientGroup.mk_one, map_one, map_one, Units.val_one]
  mul := fun a ha b hb => by
    lift a to K.fixingSubgroup using ha
    lift b to K.fixingSubgroup using hb
    simp only [← Subgroup.coe_mul, ext_apply]
    rw [QuotientGroup.mk_mul, map_mul, map_mul, Units.val_mul]
  unr := fun v hv i hi hiv => by
    lift i to K.fixingSubgroup using hi
    rw [ext_apply, (QuotientGroup.eq_one_iff i).2 (inertia_mem hS hv hiv), map_one, map_one, Units.val_one]

theorem fn_mul_mem {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) {x : K.fixingSubgroup}
    (hx : x ∈ galKer K (levelOf K S)) (g : K.fixingSubgroup) : f (g * x : K.fixingSubgroup) = f g := by
  have swap : ∀ g a b : K.fixingSubgroup, f (g * (a * b) : K.fixingSubgroup) = f (g * (b * a) : K.fixingSubgroup) :=
    fun g a b => hf.comm g g.2 a a.2 b b.2
  let H : Subgroup K.fixingSubgroup :=
    { carrier := {x | ∀ g : K.fixingSubgroup, f (g * x : K.fixingSubgroup) = f g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * a⁻¹)
        rwa [inv_mul_cancel_right, eq_comm] at this }
  have hN : H.Normal := ⟨fun a ha y g => by
    show f (g * (y * a * y⁻¹) : K.fixingSubgroup) = f g
    have e : g * (y * a * y⁻¹) = (g * y) * (a * y⁻¹) := by group
    rw [e, swap, ← mul_assoc, mul_inv_cancel_right]
    exact ha g⟩
  have hc : IsClosed (H : Set K.fixingSubgroup) := by
    have : (H : Set K.fixingSubgroup) =
        ⋂ g : K.fixingSubgroup, {x | f (g * x : K.fixingSubgroup) = f g} := by
      ext x; simp [H]
    rw [this]
    refine isClosed_iInter fun g => isClosed_eq ?_ continuous_const
    exact (continuousOn_iff_continuous_domRestrict.1 hf.cont).comp (continuous_const_mul g)
  refine (Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hc : galKer K (levelOf K S) ≤ H) hx g
  · refine Subgroup.commutator_le.2 fun a _ b _ g => ?_
    show f (g * ⁅a, b⁆ : K.fixingSubgroup) = f g
    have e : g * ⁅a, b⁆ = (g * a * b) * (a⁻¹ * b⁻¹) := by rw [commutatorElement_def]; group
    rw [e, swap]
    congr 2
    group
  · refine Subgroup.normalClosure_le_normal ?_
    rintro x ⟨v, hv, hx⟩ g
    exact hf.unr v (fun h => hv ⟨v.ideal.under (𝓞 K), inferInstance,
      Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩
      ⟨v, h, rfl⟩ rfl) g g.2 x x.2 hx

theorem ext_pull {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) {g : GQ} (hg : g ∈ K.fixingSubgroup) :
    ext rec (pull rec f) g = f g := by
  lift g to K.fixingSubgroup using hg
  rw [ext_apply, pull, MulEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul (galKer K (levelOf K S)) g
  rw [hx, fn_mul_mem hf x.2]

theorem continuous_pull (hr : Continuous rec) {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) :
    Continuous (pull rec f) := by
  refine Continuous.comp (g := fun q : K.fixingSubgroup ⧸ galKer K (levelOf K S) => f (q.out : GQ)) ?_ hr
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  have : ((fun q : K.fixingSubgroup ⧸ galKer K (levelOf K S) => f (q.out : GQ)) ∘ QuotientGroup.mk) =
      fun g : K.fixingSubgroup => f g := funext fun g => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul (galKer K (levelOf K S)) g
    simp only [Function.comp_apply, hx]
    exact fn_mul_mem hf x.2 g
  rw [this]
  exact continuousOn_iff_continuous_domRestrict.1 hf.cont

end ArtinAllFieldsLemmas.FiniteOrderTwistDensity

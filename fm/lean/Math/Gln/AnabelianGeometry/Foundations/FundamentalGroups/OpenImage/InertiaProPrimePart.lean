import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.InertiaReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.ProLPart

noncomputable section

namespace PadicSections
namespace G
namespace ProPrimeInertia

open scoped Pointwise

variable {K : Type} [Field K]

theorem inert_mul {w : ValuationSubring (HE.Cl K)} {a b : HE.GK K} (ha : HE.InertAt a w)
    (hb : HE.InertAt b w) : HE.InertAt (a * b) w := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [AlgEquiv.mul_apply, ha.1, hb.1]
  · have hbx : b x ∈ w := (hb.1 x).mpr hx
    rw [AlgEquiv.mul_apply, show a (b x) - x = (a (b x) - b x) + (b x - x) by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (ha.2 _ hbx) (hb.2 x hx))

theorem inert_inv {w : ValuationSubring (HE.Cl K)} {a : HE.GK K} (ha : HE.InertAt a w) :
    HE.InertAt a⁻¹ w := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [← ha.1 (a⁻¹ x)]
    simp
  · have hy : a⁻¹ x ∈ w := by
      rw [← ha.1 (a⁻¹ x)]; simpa using hx
    have h := ha.2 _ hy
    have e : a (a⁻¹ x) = x := by simp
    rw [e] at h
    rw [← Valuation.map_neg, neg_sub]
    exact h

theorem inert_one (w : ValuationSubring (HE.Cl K)) : HE.InertAt (1 : HE.GK K) w :=
  ⟨fun x => Iff.rfl, fun x _ => by simp⟩

def inSub (w : ValuationSubring (HE.Cl K)) : Subgroup (HE.GK K) where
  carrier := {g | HE.InertAt g w}
  mul_mem' := inert_mul
  one_mem' := inert_one w
  inv_mem' := inert_inv

theorem open_of_apply (a : HE.Cl K) (Q : HE.Cl K → Prop) :
    IsOpen {g : HE.GK K | Q (g a)} := by
  have hfd : FiniteDimensional K (IntermediateField.adjoin K {a}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have hH := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K {a})
  have heq : {g : HE.GK K | Q (g a)} * ((IntermediateField.adjoin K {a}).fixingSubgroup : Set (HE.GK K)) =
      {g : HE.GK K | Q (g a)} := by
    ext g
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hva : v a = a :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hv a (IntermediateField.mem_adjoin_simple_self K a)
      show Q ((u * v) a)
      rw [AlgEquiv.mul_apply, hva]; exact hu
    · intro hg
      exact ⟨g, hg, 1, Subgroup.one_mem _, mul_one g⟩
  rw [← heq]
  exact hH.mul_left

theorem closed_of_apply (a : HE.Cl K) (Q : HE.Cl K → Prop) :
    IsClosed {g : HE.GK K | Q (g a)} := by
  have := open_of_apply a (fun b => ¬ Q b)
  rw [← isOpen_compl_iff]
  convert this using 1
  ext g; simp

theorem inSub_closed (w : ValuationSubring (HE.Cl K)) :
    IsClosed ((inSub w : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  have : ((inSub w : Subgroup (HE.GK K)) : Set (HE.GK K)) =
      ⋂ a : HE.Cl K, ({g : HE.GK K | (g a ∈ w ↔ a ∈ w)} ∩
        {g : HE.GK K | a ∈ w → w.valuation (g a - a) < 1}) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  rw [this]
  exact isClosed_iInter fun a => (closed_of_apply a (fun b => (b ∈ w ↔ a ∈ w))).inter
    (closed_of_apply a (fun b => a ∈ w → w.valuation (b - a) < 1))

theorem closure_inert {w : ValuationSubring (HE.Cl K)} {g : HE.GK K} (hg : HE.InertAt g w) :
    ∀ z ∈ closure (Subgroup.zpowers g : Set (HE.GK K)), HE.InertAt z w := by
  intro z hz
  have hle : (Subgroup.zpowers g : Set (HE.GK K)) ⊆ (inSub w : Set (HE.GK K)) :=
    (Subgroup.zpowers_le (H := inSub w)).mpr hg
  exact closure_minimal hle (inSub_closed w) hz

end ProPrimeInertia
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProPrimeInertia

theorem exists_moved {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Sort*}
    (E : ι → IntermediateField K L) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ ⨆ i, E i) (hne : σ x ≠ x) :
    ∃ i, ∃ y ∈ E i, σ y ≠ y := by
  by_contra h
  push_neg at h
  exact hne (TameExtensionInertiaAction.fix_iSup E σ h x hx)

variable {p : ℕ} [Fact p.Prime]

def toConstantExtensionAut (σ : HE.GK (RatFunc (ZMod p))) (h : ∀ z ∈ HE.kz (F := ZMod p) p, σ z = z) :
    HE.Cl (RatFunc (ZMod p)) ≃ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p)) :=
  { σ.toRingEquiv with commutes' := fun c => h c c.2 }

theorem toConstantExtensionAut_apply (σ : HE.GK (RatFunc (ZMod p))) (h : ∀ z ∈ HE.kz (F := ZMod p) p, σ z = z)
    (x : HE.Cl (RatFunc (ZMod p))) : toConstantExtensionAut σ h x = σ x := rfl

theorem toConstantExtensionAut_pow (σ : HE.GK (RatFunc (ZMod p))) (h : ∀ z ∈ HE.kz (F := ZMod p) p, σ z = z)
    (k : ℕ) (x : HE.Cl (RatFunc (ZMod p))) : ((toConstantExtensionAut σ h) ^ k) x = (σ ^ k) x := by
  induction k generalizing x with
  | zero => simp only [pow_zero, AlgEquiv.one_apply]
  | succ n ih => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, toConstantExtensionAut_apply]

theorem fix_fin {k L : Type} [Field k] [Field L] [Algebra k L] (E : IntermediateField k L)
    [FiniteDimensional k E] (σ : L ≃ₐ[k] L)
    (hb : ∀ i, σ ((Module.finBasis k E i : E) : L) = ((Module.finBasis k E i : E) : L)) :
    ∀ x ∈ E, σ x = x := by
  intro x hx
  obtain ⟨y, rfl⟩ : ∃ y : E, (y : L) = x := ⟨⟨x, hx⟩, rfl⟩
  have hs := (Module.finBasis k E).sum_repr y
  rw [← hs, IntermediateField.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul E, map_smul, hb i]

theorem resHom {k L : Type} [Field k] [Field L] [Algebra k L] (E : IntermediateField k L)
    [Normal k E] (χ : L ≃ₐ[k] L) (e : E) :
    ((AlgEquiv.restrictNormalHom E χ e : E) : L) = χ e :=
  AlgEquiv.restrictNormal_commutes χ E e

end ProPrimeInertia
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProPrimeInertia

theorem core (p : ℕ) [Fact p.Prime] {k L : Type} [Field k] [Field L] [Algebra k L]
    (E : IntermediateField k L) [FiniteDimensional k E] [IsGalois k E]
    (hcop : Nat.Coprime (Module.finrank k E) p) (σ : L ≃ₐ[k] L) {y : L} (hy : y ∈ E)
    (hmy : σ y ≠ y) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ ∀ n : ℕ, Nat.Coprime n r → ∃ e ∈ E, (σ ^ n) e ≠ e := by
  set τ := AlgEquiv.restrictNormalHom E σ with hτ
  have hτ1 : τ ≠ 1 := by
    intro h
    apply hmy
    have := resHom E σ ⟨y, hy⟩
    rw [← hτ, h] at this
    exact this.symm
  have hd : orderOf τ ∣ Module.finrank k E := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard τ
  have hd1 : orderOf τ ≠ 1 := fun h => hτ1 (orderOf_eq_one_iff.mp h)
  refine ⟨(orderOf τ).minFac, Nat.minFac_prime hd1, ?_, fun n hn => ?_⟩
  · intro hrp
    have hrm : p ∣ Module.finrank k E := hrp ▸ (Nat.minFac_dvd _).trans hd
    have := Nat.Coprime.coprime_dvd_left hrm hcop
    exact (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : p.Prime)).mp this rfl
  · have hτn : τ ^ n ≠ 1 := by
      intro h
      have hdn : orderOf τ ∣ n := orderOf_dvd_of_pow_eq_one h
      exact (Nat.minFac_prime hd1).one_lt.ne'
        (hn.symm.eq_one_of_dvd ((Nat.minFac_dvd _).trans hdn))
    obtain ⟨e, he⟩ : ∃ e : E, (τ ^ n) e ≠ e := by
      by_contra hno
      push_neg at hno
      exact hτn (AlgEquiv.ext hno)
    refine ⟨(e : L), e.2, fun hc => he (Subtype.ext ?_)⟩
    rw [hτ, ← map_pow, resHom]
    exact hc

end ProPrimeInertia
end G
end PadicSections

namespace PadicSections
namespace G

open ProPrimeInertia in
theorem proPrimeInertiaMovesTameExtension_holds : ProPrimeInertiaMovesTameExtension := by
  intro p _ K' _ _ th hcont hgeo T w hw g hg x hx hne
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  have hkz : ∀ g' : HE.GK K', HE.InertAt g' w → ∀ z ∈ HE.kz (F := ZMod p) p, th g' z = z :=
    fun g' hg' => TameExtensionInertiaAction.fix_adjoin _ (th g') (hgeo g' (GeometricInertiaUnitRoots.inertGeo p hg'))
  have hx' := hx
  unfold MaximalSolvablePrimeToPExtension at hx'
  obtain ⟨Ei, y, hy, hmy⟩ := exists_moved _ (th g) hx' hne
  have hEM : ∀ e ∈ Ei.1, e ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p T := fun e he => by
    unfold MaximalSolvablePrimeToPExtension
    exact (le_iSup (fun E' => E'.1.restrictScalars (RatFunc (ZMod p))) Ei)
      ((IntermediateField.mem_restrictScalars _).mpr he)
  rw [IntermediateField.mem_restrictScalars] at hy
  haveI : FiniteDimensional (HE.kz (F := ZMod p) p) Ei.1 := Ei.2.1
  haveI : IsGalois (HE.kz (F := ZMod p) p) Ei.1 := Ei.2.2.1
  obtain ⟨r, hr, hrp, hall⟩ := core p Ei.1 Ei.2.2.2.2.1 (toConstantExtensionAut (th g) (hkz g hg)) hy hmy
  let F0 := IntermediateField.adjoin (RatFunc (ZMod p))
    (Set.range fun i => ((Module.finBasis (HE.kz (F := ZMod p) p) Ei.1 i : Ei.1) :
      HE.Cl (RatFunc (ZMod p))))
  haveI : FiniteDimensional (RatFunc (ZMod p)) F0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hNo : IsOpen ((F0.fixingSubgroup.comap th : Subgroup (HE.GK K')) : Set (HE.GK K')) :=
    (IntermediateField.fixingSubgroup_isOpen F0).preimage hcont
  obtain ⟨z, hzc, hzpro, k, hk, hkN⟩ := proLPartModOpenSubgroup_holds K' r hr g _ hNo
  have hzI : HE.InertAt z w := closure_inert hg z hzc
  have hgk : HE.InertAt (g ^ k) w := (inSub w).pow_mem hg k
  have hhI : HE.InertAt ((g ^ k)⁻¹ * z) w := inert_mul (inert_inv hgk) hzI
  have hhE : ∀ e ∈ Ei.1, th ((g ^ k)⁻¹ * z) e = e := by
    refine fix_fin Ei.1 (toConstantExtensionAut (th ((g ^ k)⁻¹ * z)) (hkz _ hhI)) fun i => ?_
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (Subgroup.mem_comap.mp hkN) _
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  obtain ⟨e, he, hmov⟩ := hall k hk
  refine ⟨r, z, hr, hrp, hzpro, hzI, e, hEM e he, fun hc => hmov ?_⟩
  rw [toConstantExtensionAut_pow]
  have hz : z = g ^ k * ((g ^ k)⁻¹ * z) := by group
  rw [hz, map_mul, AlgEquiv.mul_apply, hhE e he, map_pow] at hc
  exact hc

end G
end PadicSections

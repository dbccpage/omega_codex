import Mathlib.NumberTheory.NumberField.AdeleRing
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Analysis.Complex.Circle
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem
variable {F : Type*} [Field F] [NumberField F]

abbrev IdeleGroup₅ (F : Type*) [Field F] [NumberField F] := (AdeleRing (𝓞 F) F)ˣ

def ev (v : HeightOneSpectrum (𝓞 F)) : IdeleGroup₅ F →* v.adicCompletion F where
  toFun y := y.val.2 v
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ev_mul_inv (v : HeightOneSpectrum (𝓞 F)) (y : IdeleGroup₅ F) : ev v y * ev v y⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem continuous_ev (v : HeightOneSpectrum (𝓞 F)) : Continuous (ev (F := F) v) :=
  ((RestrictedProduct.continuous_eval v).comp continuous_snd).comp Units.continuous_val

def truncateOutside (S : Finset (HeightOneSpectrum (𝓞 F))) : FiniteAdeleRing (𝓞 F) F → FiniteAdeleRing (𝓞 F) F :=
  RestrictedProduct.mapAlong _ _ id Filter.tendsto_id
    (fun v (a : v.adicCompletion F) => if v ∈ S then a else 1)
    (Filter.Eventually.of_forall fun v a ha => by
      by_cases h : v ∈ S
      · simpa [h] using ha
      · simp only [h, if_false]; exact one_mem _)

theorem truncateOutside_apply (S : Finset (HeightOneSpectrum (𝓞 F))) (x : FiniteAdeleRing (𝓞 F) F) (v) :
    truncateOutside S x v = if v ∈ S then x v else 1 := rfl

theorem continuous_truncateOutside (S : Finset (HeightOneSpectrum (𝓞 F))) : Continuous (truncateOutside (F := F) S) :=
  RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ fun v => by
    by_cases h : v ∈ S
    · simp only [h, if_true]; exact continuous_id
    · simp only [h, if_false]; exact continuous_const

def piS (S : Finset (HeightOneSpectrum (𝓞 F))) : FiniteAdeleRing (𝓞 F) F →* FiniteAdeleRing (𝓞 F) F where
  toFun := truncateOutside S
  map_one' := FiniteAdeleRing.ext F fun v => by
    rw [truncateOutside_apply]; split_ifs <;> rfl
  map_mul' x y := FiniteAdeleRing.ext F fun v => by
    show truncateOutside S (x * y) v = truncateOutside S x v * truncateOutside S y v
    rw [truncateOutside_apply, truncateOutside_apply, truncateOutside_apply]; split_ifs
    · rfl
    · exact (mul_one 1).symm


def rr (S : Finset (HeightOneSpectrum (𝓞 F))) : AdeleRing (𝓞 F) F →* AdeleRing (𝓞 F) F :=
  (MonoidHom.id _).prodMap (piS S)

def rS (S : Finset (HeightOneSpectrum (𝓞 F))) : IdeleGroup₅ F →* IdeleGroup₅ F := Units.map (rr S)

theorem continuous_ideleTruncation (S : Finset (HeightOneSpectrum (𝓞 F))) : Continuous (rS (F := F) S) :=
  Continuous.units_map _ (continuous_fst.prodMk ((continuous_truncateOutside S).comp continuous_snd))

theorem eval_ideleTruncation (S : Finset (HeightOneSpectrum (𝓞 F))) (y : IdeleGroup₅ F) (v) :
    ev v (rS S y) = if v ∈ S then ev v y else 1 := rfl

theorem rS_eq_self_of_trivial_outside (S : Finset (HeightOneSpectrum (𝓞 F))) (y : IdeleGroup₅ F) (hy : ∀ v ∉ S, ev v y = 1) : rS S y = y := by
  refine Units.ext (Prod.ext rfl (FiniteAdeleRing.ext F fun v => ?_))
  show ev v (rS S y) = ev v y
  rw [eval_ideleTruncation]; split_ifs with h
  · rfl
  · exact (hy v h).symm

theorem isOpen_ltOne (v : HeightOneSpectrum (𝓞 F)) : IsOpen {x : v.adicCompletion F | Valued.v x < 1} := by
  have := Valued.isOpen_ball (v.adicCompletion F) ((Valued.v (R := v.adicCompletion F)).restrict 1)
  simpa [Valuation.restrict_lt_iff] using this

theorem val_eq_one_of_sub {v : HeightOneSpectrum (𝓞 F)} {a : v.adicCompletion F} (h : Valued.v (a - 1) < 1) :
    Valued.v a = 1 := by
  have := Valuation.map_eq_of_sub_lt (Valued.v (R := v.adicCompletion F)) (x := 1) (y := a) (by rwa [map_one])
  rwa [map_one] at this

def U₂ (S T : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (IdeleGroup₅ F) where
  carrier := {y | (∀ v ∉ S, ev v y ∈ v.adicCompletionIntegers F ∧ ev v y⁻¹ ∈ v.adicCompletionIntegers F) ∧
    ∀ v ∈ T, Valued.v (ev v y - 1) < 1}
  one_mem' := ⟨fun v _ => by simp only [inv_one, map_one]; exact ⟨one_mem _, one_mem _⟩,
    fun v _ => by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [mul_inv, map_mul, map_mul]
      exact ⟨mul_mem (ha.1 v hv).1 (hb.1 v hv).1, mul_mem (ha.1 v hv).2 (hb.1 v hv).2⟩
    · have h1 := ha.2 v hv
      have h2 := hb.2 v hv
      rw [map_mul, show ev v a * ev v b - 1 = ev v a * (ev v b - 1) + (ev v a - 1) by ring]
      refine Valuation.map_add_lt _ ?_ h1
      rw [map_mul, val_eq_one_of_sub h1, one_mul]; exact h2
  inv_mem' {a} ha := by
    refine ⟨fun v hv => by rw [inv_inv]; exact (ha.1 v hv).symm, fun v hv => ?_⟩
    have h1 := ha.2 v hv
    have e := ev_mul_inv v a
    have e1 : Valued.v (ev v a⁻¹) = 1 := by
      have := congrArg Valued.v e
      rwa [map_mul, map_one, val_eq_one_of_sub h1, one_mul] at this
    rw [show ev v a⁻¹ - 1 = -(ev v a⁻¹ * (ev v a - 1)) by linear_combination e, Valuation.map_neg,
      map_mul, e1, one_mul]
    exact h1

theorem isOpen_U₂ (S T : Finset (HeightOneSpectrum (𝓞 F))) : IsOpen (U₂ (F := F) S T : Set (IdeleGroup₅ F)) := by
  have hO : IsOpen {x : FiniteAdeleRing (𝓞 F) F | ∀ v, v ∉ S → x v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_imp_mem (fun v => Valued.isOpen_valuationSubring _)
  have c1 : Continuous fun y : IdeleGroup₅ F => y.val.2 := continuous_snd.comp Units.continuous_val
  have c2 : Continuous fun y : IdeleGroup₅ F => (y⁻¹).val.2 := c1.comp continuous_inv
  have h3 : IsOpen {y : IdeleGroup₅ F | ∀ v ∈ T, Valued.v (ev v y - 1) < 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun v _ =>
      (isOpen_ltOne v).preimage ((continuous_ev v).sub continuous_const)
  have := ((hO.preimage c1).inter (hO.preimage c2)).inter h3
  convert this using 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨fun v hv => (h.1 v hv).1, fun v hv => (h.1 v hv).2⟩, h.2⟩,
    fun h => ⟨fun v hv => ⟨h.1.1 v hv, h.1.2 v hv⟩, h.2⟩⟩

def IsLocalPowerTimesPrincipalUnit (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : Prop :=
  ∃ w u : v.adicCompletion F, Valued.v (u - 1) < 1 ∧ algebraMap F (v.adicCompletion F) x = w ^ p * u
def HasPowerValuation (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : Prop :=
  ∃ w : v.adicCompletion F, Valued.v (algebraMap F (v.adicCompletion F) x) = Valued.v w ^ p

abbrev princ (F : Type*) [Field F] [NumberField F] : Fˣ →* IdeleGroup₅ F :=
  Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom

theorem ev_princ (v : HeightOneSpectrum (𝓞 F)) (f : Fˣ) :
    ev v (princ F f) = algebraMap F (v.adicCompletion F) f := rfl

theorem finite_roots (p : ℕ) (hp : 0 < p) : {z : Circle | z ^ p = 1}.Finite := by
  refine ((Polynomial.nthRoots p (1 : ℂ)).toFinset.finite_toSet).preimage
    (Set.injOn_of_injective (f := fun z : Circle => (z : ℂ)) Circle.coe_injective) |>.subset fun z hz => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hp]
  rw [← Circle.coe_pow, hz]; rfl

theorem keyB (p : ℕ) (hp : 0 < p) (S T : Finset (HeightOneSpectrum (𝓞 F))) (hTS : ∀ v ∈ T, v ∉ S)
    (B : Subgroup (IdeleGroup₅ F)) (hB : (B : Set (IdeleGroup₅ F)) = {y | ∀ v ∉ S, y.val.2 v = 1}) (ξ : B →* Circle)
    (hξc : Continuous ξ) (hξp : ∀ y, ξ y ^ p = 1)
    (KA : ∀ f : Fˣ, (∀ v ∉ S, HasPowerValuation p v (f : F)) → (∀ v ∈ T, IsLocalPowerTimesPrincipalUnit p v (f : F)) → ∃ g : Fˣ, f = g ^ p) :
    ∃ U : Subgroup (IdeleGroup₅ F), IsOpen (U : Set (IdeleGroup₅ F)) ∧ ∀ y : B,
      (y : IdeleGroup₅ F) ∈ (princ F).range ⊔ (powMonoidHom p : IdeleGroup₅ F →* IdeleGroup₅ F).range ⊔ U → ξ y = 1 := by
  have memB : ∀ y : IdeleGroup₅ F, y ∈ B ↔ ∀ v ∉ S, ev v y = 1 := fun y => by
    rw [← SetLike.mem_coe, hB]; rfl
  let r' : IdeleGroup₅ F →* B := (rS S).codRestrict B fun y => (memB _).2 fun v hv => by rw [eval_ideleTruncation, if_neg hv]
  have cr' : Continuous r' := continuous_induced_rng.2 (continuous_ideleTruncation S)
  have hr' : ∀ y : B, r' y = y := fun y => Subtype.ext (rS_eq_self_of_trivial_outside S y ((memB y).1 y.2))
  let U₁ : Subgroup (IdeleGroup₅ F) := (ξ.comp r').ker
  have oU₁ : IsOpen (U₁ : Set (IdeleGroup₅ F)) := by
    have hO : IsOpen ({z : Circle | z ^ p = 1} \ {1})ᶜ := ((finite_roots p hp).sdiff).isClosed.isOpen_compl
    convert hO.preimage (hξc.comp cr') using 1
    ext y
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Function.comp_apply]
    exact ⟨fun h h' => h'.2 h, fun h => by by_contra h'; exact h ⟨hξp _, h'⟩⟩
  refine ⟨U₁ ⊓ U₂ S T, oU₁.inter (isOpen_U₂ S T), fun y hy => ?_⟩
  obtain ⟨a, ha, u, hu, hau⟩ := Subgroup.mem_sup.1 hy
  obtain ⟨d, ⟨f, rfl⟩, e, ⟨w, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
  have hd : princ F f = (y : IdeleGroup₅ F) * (w⁻¹) ^ p * u⁻¹ := by
    rw [← hau, powMonoidHom_apply, inv_pow, mul_right_comm _ u, mul_inv_cancel_right, mul_inv_cancel_right]
  have hyv : ∀ v ∉ S, ev v (y : IdeleGroup₅ F) = 1 := (memB _).1 y.2
  have key : ∀ v ∉ S, algebraMap F (v.adicCompletion F) f = ev v w⁻¹ ^ p * ev v u⁻¹ := fun v hv => by
    rw [← ev_princ, hd, map_mul, map_mul, hyv v hv, one_mul, map_pow]
  have u2 := (U₂ S T).inv_mem hu.2
  obtain ⟨g, hg⟩ := KA f (fun v hv => ⟨ev v w⁻¹, by
      have h1 := (u2.1 v hv).1
      have h2 := (u2.1 v hv).2
      rw [inv_inv] at h2
      have e := ev_mul_inv v u⁻¹
      rw [inv_inv] at e
      have e' : Valued.v (ev v u⁻¹) = 1 := by
        have hm := congrArg Valued.v e
        rw [map_mul, map_one] at hm
        rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h1 h2
        exact le_antisymm h1 (by
          calc (1 : _) = Valued.v (ev v u⁻¹) * Valued.v (ev v u) := hm.symm
            _ ≤ Valued.v (ev v u⁻¹) * 1 := by gcongr
            _ = _ := mul_one _)
      rw [key v hv, map_mul, e', mul_one, map_pow]⟩)
    (fun v hv => ⟨ev v w⁻¹, ev v u⁻¹, u2.2 v hv, key v (hTS v hv)⟩)
  have hy' : (y : IdeleGroup₅ F) = (princ F g * w) ^ p * u := by
    rw [← hau]; subst hg; simp only [powMonoidHom_apply, map_pow, mul_pow]
  rw [← hr' y]
  have e2 : r' (y : IdeleGroup₅ F) = r' (princ F g * w) ^ p * r' u := by rw [hy', map_mul, map_pow]
  rw [e2, map_mul, map_pow, hξp, one_mul]
  exact hu.1

end ArtinGaloisProofs.GrunwaldWangTheorem

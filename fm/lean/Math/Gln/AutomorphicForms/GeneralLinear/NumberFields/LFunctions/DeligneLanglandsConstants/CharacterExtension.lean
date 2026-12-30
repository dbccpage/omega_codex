import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.InducedClassFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.WeilCharacterGenerators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.TateGaussSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace LocalConstantHomomorphism
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {t' : E →+* PadicAlgCl p} {v : Pl K}

omit [NumberField K] in
theorem normPow_add (x y : ℝ) : normPow t (x + y) = normPow t x * normPow t y := funext fun w => by
  simp only [normPow, Pi.mul_apply, ← exp_add]; congr 1; push_cast; ring
omit [NumberField K] in
theorem normPow_class (y : ℝ) : IsClass (normPow t y) := fun g h => by
  simp [normPow, QuaternionForms.Local.Fields.deg_mul, QuaternionForms.Local.Fields.deg_inv]

def absPow (v : Pl K) (y : ℝ) : (kv v)ˣ →ₜ* Circle := LocalArtinMap₄.loc v (LocalArtinMap₄.nrm K y)
theorem absPow_apply (y : ℝ) (x : (kv v)ˣ) : (absPow v y x : ℂ) = (‖x.val‖ : ℂ) ^ (y * I) := by
  rw [absPow, LocalArtinMap₄.loc_nrm, Circle.coe_exp, cpow_def_of_ne_zero (by simp), ← ofReal_log (norm_nonneg _)]
  congr 1; push_cast; ring
theorem classField [Footing] (K : Type) [Field K] [NumberField K] : ClassField K := (endClassOf.2 K).1
theorem tate [Footing] (K : Type) [Field K] [NumberField K] : St_tate K := have := Main.Top.s_Ra_adelesLocallyCompact K; s_tate K
theorem absPow_artin [Footing] {a : Weil t →ₜ* (kv v)ˣ} (h : IsArtinMap t v a) (y : ℝ) (w : Weil t) : (absPow v y (a w) : ℂ) = normPow t y w := by
  rw [absPow, LocalArtinMap₄.loc_nrm, Circle.coe_exp, ((classField K p t v h.1).2 a h).2.1, Real.log_zpow, normPow]
  congr 1; push_cast; ring

theorem rules (t' : E →+* PadicAlgCl p) (t : K →+* PadicAlgCl p) :
    ∃ _ : ((Weil t').subgroupOf (Weil t)).FiniteIndex, St_induce _ ((Weil t').subgroupOf (Weil t)) :=
  have := WeilGroupSubfields.finiteIndex t'; ⟨inferInstance, s_induce _ _⟩
def induceHom (t' : E →+* PadicAlgCl p) (t : K →+* PadicAlgCl p) : (Weil t' → ℂ) →+ (Weil t → ℂ) :=
  .mk' (induce t' t) fun _ _ => have ⟨_, h⟩ := rules t' t; h.add _ _
theorem induce_mul (σ : Weil t' → ℂ) (y : ℝ) : induce t' t (σ * normPow t' y) = induce t' t σ * normPow t y :=
  have ⟨_, h⟩ := rules t' t; h.mul _ _ (normPow_class y)
theorem isChar_induce : ∃ d, Automorphic.IsChar d (induce t' t 1) :=
  have ⟨_, h⟩ := rules t' t; ⟨_, h.char (LocalArtinMap₄.isOpen_weil.preimage continuous_subtype_val)⟩
omit [NumberField K] in
theorem induce_self : induce t t 1 = 1 := by
  have (H : Subgroup (Weil t)) (h : H = ⊤) : Automorphic.ind (1 : H → ℂ) = 1 := by
    subst h
    have := QuotientGroup.subsingleton_quotient_top (G := Weil t)
    exact funext fun w => (finsum_eq_single _ ((1 : Weil t) : _ ⧸ _) fun _ h => (h (Subsingleton.elim ..)).elim).trans (by simp)
  exact this _ (Subgroup.subgroupOf_self _)

variable (P : Piece t)
def full : Weil t → ℂ := induce P.t' t fun w => P.ξ (P.a w)
def withChar (ξ : (kv P.u)ˣ →ₜ* Circle) : Piece t := { P with ξ := ξ }
def twist (y : ℝ) : Piece t := withChar P (P.ξ * absPow P.u y)
theorem char_eq : P.char = full P - induce P.t' t 1 := (induceHom P.t' t).map_sub (fun w => P.ξ (P.a w)) 1
theorem full_one : full (withChar P 1) = induce P.t' t 1 := rfl
theorem full_twist [Footing] (y : ℝ) : full (twist P y) = full P * normPow t y :=
  (congrArg _ (funext fun w => (Circle.coe_mul ..).trans (congrArg _ (absPow_artin P.artin y w)))).trans (induce_mul _ y)
theorem char_twist [Footing] (y : ℝ) : (twist P y).char = full P * normPow t y - induce P.t' t 1 := by rw [char_eq, full_twist]; rfl
theorem weil_le : Weil P.t' ≤ Weil t := (WeilGroupSubfields.weil_le P.t' _).trans (congrArg Weil P.lies).le

theorem tate_twist [Footing] {z} (h : IsTate P.ξ z) : ∃ k : ℤ, ∀ y z', IsTate (twist P y).ξ z' → (z' : ℂ) = qs P.u (y * I) ^ k * z :=
  ((tate _ _ _).2 z h).2.2.imp fun _ h y z' => h y _ z' fun x => (Circle.coe_mul ..).trans (congrArg _ (absPow_apply y x))

omit P
theorem exists_trivial [Footing] (t : K →+* PadicAlgCl p) : ∃ P : Piece t, full P = 1 ∧ induce P.t' t 1 = 1 :=
  have ⟨v, h⟩ := PlaceOfEmbedding₆.place t
  have ⟨a, ha, _⟩ := (classField K p t v h).1
  ⟨{ E := K, t' := t, lies := rfl, u := v, a := a, artin := ha, ξ := 1 }, induce_self, induce_self⟩

theorem generated [Footing] {S : AddSubgroup (Weil t → ℂ)} (h1 : 1 ∈ S) (h : ∀ P : Piece t, P.char ∈ S) {d σ} (c : Automorphic.IsChar d σ) : σ ∈ S := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  refine (S.closure_le.2 ?_) (s_generators K p t d σ c)
  rintro _ ⟨y, rfl | ⟨P, -, rfl⟩⟩
  · obtain ⟨P, a, b⟩ := exists_trivial t
    have := S.add_mem (h (twist P y)) h1
    rwa [char_twist, a, b, one_mul, sub_add_cancel] at this
  · have := S.sub_mem (h (twist P y)) (h (twist (withChar P 1) y))
    rw [char_twist, char_twist, full_one] at this
    rw [char_eq, mul_comm, sub_mul, ← sub_sub_sub_cancel_right _ _ (induce P.t' t 1)]
    exact this

theorem exists_addChar {A : Type} [AddCommGroup A] (r : A → Circle → Prop) (h0 : r 0 1) (add : ∀ a z b w, r a z → r b w → r (a + b) (z * w))
    (uniq : ∀ a z w, r a z → r a w → z = w) : ∃ e : AddChar A Circle, ∀ a z, r a z → e a = z := by
  let V : Subgroup (Multiplicative A × Circle) :=
    { carrier := {x | ∃ a z b w, r a z ∧ r b w ∧ x = (.ofAdd (a - b), w / z)}
      one_mem' := ⟨0, 1, 0, 1, h0, h0, by simp [Prod.ext_iff]⟩
      mul_mem' := by
        rintro _ _ ⟨a, z, b, w, h, h', rfl⟩ ⟨a', z', b', w', g, g', rfl⟩
        exact ⟨_, _, _, _, add _ _ _ _ h g, add _ _ _ _ h' g', Prod.ext (congrArg Multiplicative.ofAdd (sub_add_sub_comm ..)) (div_mul_div_comm ..)⟩
      inv_mem' := by
        rintro _ ⟨a, z, b, w, h, h', rfl⟩
        exact ⟨_, _, _, _, h', h, Prod.ext (congrArg Multiplicative.ofAdd (neg_sub ..)) (inv_div ..)⟩ }
  obtain ⟨g, g1, g2⟩ := Main.Top.converseParameterLists_xt_holds _ (MonoidHom.fst _ _).ker V ((MonoidHom.snd _ _).comp (Subgroup.subtype _)) (by
    rintro ⟨_, x⟩ ⟨a, z, b, w, h, h', rfl⟩
    obtain rfl : a = b := sub_eq_zero.1 x
    exact div_eq_one.2 (uniq _ _ _ h' h))
  refine ⟨AddChar.toMonoidHomEquiv.symm (g.comp (.inl _ _)), fun a z h => ?_⟩
  have := (map_mul g _ (1, z)).trans (congrArg₂ (· * ·) (g2 _ ⟨a, z, 0, 1, h, h0, rfl⟩) (g1 ⟨(1, z), rfl⟩))
  simpa using this

end LocalConstantHomomorphism
end GeneralLinearForms.Deligne

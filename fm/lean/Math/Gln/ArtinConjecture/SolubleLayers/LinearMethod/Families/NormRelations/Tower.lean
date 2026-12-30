import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.FunctionalEquationTwoLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.FunctionalEquationDescent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
noncomputable section
namespace ArtinSoluble.L.Fam.Tower
open IsLocalRing
open Z (Reached reached_K)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (𝒯 : Tower D Λ) {L L₁ : LimitField p}
  (h : Reached D.toR L)

theorem hasLims : HasLims D.B D.basic (𝒯.fam L h) := fun a z => by
  obtain ⟨d, hd, k⟩ := 𝒯.lims L h
  refine hd.2 _ ((𝒯.fam L h).dense _ fun x hx => ?_)
  by_cases e : x d = 0
  · simp [e]
  · simp [z x ⟨hx, k x hx e⟩]

abbrev forms : Forms D.B D.basic L Λ := (𝒯.hasLims h).forms

theorem res_branchCharacter (b g) : (Ch.res (br D b) h.le g : ℂ_[p]) = ((cond b (D.ω g) 1 : ℤˣ) : ℤ) := by cases b; exacts [Int.cast_one.symm, rfl]

theorem res_branchCharacter_sq (b) : Ch.res (br D b) h.le ^ 2 = 1 := ContinuousMonoidHom.ext fun g => Units.ext (by
  rcases Int.units_eq_one_or (cond b (D.ω g) 1) with e | e <;> simp [res_branchCharacter h, e, -Bool.cond_eq_ite])

theorem conj_branchCharacter (b) {a} (hc) : Ch.conj (Ch.res (br D b) h.le) a hc = Ch.res (br D b) h.le := ContinuousMonoidHom.ext fun g =>
  Units.ext ((res_branchCharacter h b ⟨_, hc g g.2⟩).trans (by rw [res_branchCharacter h, map_mul, map_mul, map_inv, mul_inv_cancel_comm]))

theorem rel (h₁ : Reached D.toR L₁) {r : ℕ → Z.Form → Z.Form → Prop} (k : ∀ {π π' π₁ : ℕ → Z.Form}, Z.IsFieldSeq D.K.toSubgroup (fun m => (π m).G) →
    Z.IsFieldSeq L.toSubgroup (fun m => (π' m).G) → Z.IsFieldSeq L₁.toSubgroup (fun m => (π₁ m).G) →
      ∀ᶠ m in NatHyperfilter, (π m).IsBC (π' m) → (π m).IsBC (π₁ m) → r m (π' m) (π₁ m)) : (𝒯.forms h).Rel (𝒯.forms h₁) (.id Λ) r := fun a z => by
  obtain ⟨d, hd, b⟩ := 𝒯.bc L h
  obtain ⟨d₁, hd₁, b₁⟩ := 𝒯.bc L₁ h₁
  obtain ⟨e, he, l⟩ := 𝒯.lims L h
  obtain ⟨e₁, he₁, l₁⟩ := 𝒯.lims L₁ h₁
  refine (mul_mem (mul_mem hd hd₁) (mul_mem he he₁)).2 a ((𝒯.fam _ (reached_K _)).dense _ fun x hx => by_contra fun n => ?_)
  simp only [map_mul, mul_eq_zero, not_or] at n
  obtain ⟨m, b⟩ := b x hx n.2.1.1
  obtain ⟨m₁, b₁⟩ := b₁ x hx n.2.1.2
  exact n.1 (z x ⟨⟨m, l x m n.2.2.1⟩, ⟨m₁, l₁ x m₁ n.2.2.2⟩, b₁.mp (b.mp (k (Z.Family.field _ x hx) (Z.Family.field _ x m) (Z.Family.field _ x m₁)))⟩)

theorem forms_rel_baseChange (h₁ : Reached D.toR L₁) (le : L₁ ≤ L) : (𝒯.forms h).Rel (𝒯.forms h₁) (.id Λ) fun _ => Z.Form.IsBC :=
  𝒯.rel h h₁ fun _ f f₁ => (f.le f₁ le).mono fun _ c a b => a.of_le b c

variable [D.B.Over L.toSubgroup] [D.B.Over L₁.toSubgroup]

abbrev Θ (V : Values D.B D.basic) (b : Bool) (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)] : Bool → (edge D.B L S).𝔸 Λ :=
  V.Θ (𝒯.forms h) (Ch.res (br D b) h.le) S

variable [IsIso D.B] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {V : Values D.B D.basic} (hV : V.Laws)
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] (b : Bool)

include hV

variable (prim : Prim D V (𝒯.forms (reached_K _)))
include prim

variable (D L) in
def _root_.ArtinSoluble.L.Fam.PReached : Prop :=
  Relation.ReflTransGen (fun M M₁ => Z.IsPrimeDegreeGaloisExt M M₁ ∧ (M₁.toSubgroup.relIndex M = p ∨ M₁ = M ⊓ D.Kω)) D.K L

end ArtinSoluble.L.Fam.Tower

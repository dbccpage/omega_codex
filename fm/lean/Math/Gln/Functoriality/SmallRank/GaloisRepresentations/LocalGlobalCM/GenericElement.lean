import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.FrobeniusDensityDiscreteLogarithms
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.GaloisFromLocalComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section

namespace LocalGlobalTorsion.GenericElementSelection
variable {Q Γ : Type} [Group Q] [CommGroup Γ]

structure GenericElementHypotheses (H K : Subgroup Q) (f : Q → Γ) (s τ : Q) : Prop where
  hom : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b
  nK : K.Normal
  KH : K ≤ H
  sH : ∀ a ∈ H, s * a * s⁻¹ ∈ H
  s2 : s * s ∈ H
  sn : s ∉ H
  τK : τ ∈ K
  τ1 : ∀ y, y ∉ H → f (y * τ * y⁻¹) = 1
  τo : ∀ k : ℕ, 0 < k → k < 53 → f τ ^ k ≠ 1

def val (f : Q → Γ) (s g x : Q) : Γ := f (x * g * x⁻¹) * f (s * (x * g * x⁻¹) * s⁻¹)

def AllConjugatesMem (H : Subgroup Q) (g : Q) : Prop := ∀ x, x * g * x⁻¹ ∈ H

variable {H K : Subgroup Q} {f : Q → Γ} {s τ : Q}

theorem GenericElementHypotheses.f_one (h : GenericElementHypotheses H K f s τ) : f 1 = 1 := by
  have := h.hom 1 H.one_mem 1 H.one_mem
  simpa using this

theorem GenericElementHypotheses.f_conj (h : GenericElementHypotheses H K f s τ) {a b : Q} (ha : a ∈ H) (hb : b ∈ H) : f (a * b * a⁻¹) = f b := by
  have h1 := h.hom a ha a⁻¹ (inv_mem ha)
  have h2 := h.hom (a * b) (mul_mem ha hb) a⁻¹ (inv_mem ha)
  rw [mul_inv_cancel, h.f_one] at h1
  rw [h2, h.hom a ha b hb, mul_right_comm, ← h1, one_mul]

theorem GenericElementHypotheses.val_mul (h : GenericElementHypotheses H K f s τ) {g k : Q} (hg : AllConjugatesMem H g) (hk : AllConjugatesMem H k) (x : Q) :
    val f s (g * k) x = val f s g x * val f s k x := by
  have e1 : x * (g * k) * x⁻¹ = (x * g * x⁻¹) * (x * k * x⁻¹) := by group
  have e2 : s * (x * (g * k) * x⁻¹) * s⁻¹ = (s * (x * g * x⁻¹) * s⁻¹) * (s * (x * k * x⁻¹) * s⁻¹) := by group
  unfold val
  rw [e2, e1, h.hom _ (hg x) _ (hk x), h.hom _ (h.sH _ (hg x)) _ (h.sH _ (hk x))]
  exact mul_mul_mul_comm _ _ _ _

theorem AllConjugatesMem.mul {g k : Q} (hg : AllConjugatesMem H g) (hk : AllConjugatesMem H k) : AllConjugatesMem H (g * k) := fun x => by
  have := mul_mem (hg x) (hk x)
  rwa [show x * g * x⁻¹ * (x * k * x⁻¹) = x * (g * k) * x⁻¹ by group] at this

theorem AllConjugatesMem.pow {k : Q} (hk : AllConjugatesMem H k) (n : ℕ) : AllConjugatesMem H (k ^ n) := by
  induction n with
  | zero => exact fun x => by simp
  | succ n ih => exact pow_succ k n ▸ ih.mul hk

theorem GenericElementHypotheses.val_pow (h : GenericElementHypotheses H K f s τ) {k : Q} (hk : AllConjugatesMem H k) (n : ℕ) (x : Q) :
    val f s (k ^ n) x = val f s k x ^ n := by
  induction n with
  | zero =>
    simp [val, h.f_one]
  | succ n ih => rw [pow_succ, h.val_mul (hk.pow n) hk, ih, pow_succ]

theorem GenericElementHypotheses.val_left (h : GenericElementHypotheses H K f s τ) {g : Q} (hg : AllConjugatesMem H g) {a : Q} (ha : a ∈ H) (x : Q) :
    val f s g (a * x) = val f s g x := by
  have e1 : a * x * g * (a * x)⁻¹ = a * (x * g * x⁻¹) * a⁻¹ := by group
  have e2 : s * (a * (x * g * x⁻¹) * a⁻¹) * s⁻¹ = (s * a * s⁻¹) * (s * (x * g * x⁻¹) * s⁻¹) * (s * a * s⁻¹)⁻¹ := by group
  unfold val
  rw [e1, e2, h.f_conj (h.sH _ ha) (h.sH _ (hg x)), h.f_conj ha (hg x)]

theorem GenericElementHypotheses.val_s (h : GenericElementHypotheses H K f s τ) {g : Q} (hg : AllConjugatesMem H g) (x : Q) : val f s g (s * x) = val f s g x := by
  have e1 : s * x * g * (s * x)⁻¹ = s * (x * g * x⁻¹) * s⁻¹ := by group
  have e2 : s * (s * (x * g * x⁻¹) * s⁻¹) * s⁻¹ = (s * s) * (x * g * x⁻¹) * (s * s)⁻¹ := by group
  unfold val
  rw [e1, e2, h.f_conj h.s2 (hg x), mul_comm]

theorem GenericElementHypotheses.cn (h : GenericElementHypotheses H K f s τ) {n : Q} (hn : n ∈ K) : AllConjugatesMem H n := fun x =>
  h.KH (h.nK.conj_mem n hn x)

theorem GenericElementHypotheses.val_tau (h : GenericElementHypotheses H K f s τ) {x y : Q} (h1 : y * x⁻¹ ∉ H) (h2 : s * (y * x⁻¹) ∉ H) :
    val f s (x⁻¹ * τ * x) y = 1 := by
  have e1 : y * (x⁻¹ * τ * x) * y⁻¹ = (y * x⁻¹) * τ * (y * x⁻¹)⁻¹ := by group
  have e2 : s * ((y * x⁻¹) * τ * (y * x⁻¹)⁻¹) * s⁻¹ = (s * (y * x⁻¹)) * τ * (s * (y * x⁻¹))⁻¹ := by group
  unfold val
  rw [e1, e2, h.τ1 _ h1, h.τ1 _ h2, one_mul]

theorem GenericElementHypotheses.val_tau_self (h : GenericElementHypotheses H K f s τ) (x : Q) : val f s (x⁻¹ * τ * x) x = f τ := by
  have e1 : x * (x⁻¹ * τ * x) * x⁻¹ = τ := by group
  unfold val
  rw [e1, h.τ1 s h.sn, mul_one]

theorem ex_pick (S : Finset Γ) (hS : S.card < 53) (v t : Γ) (ht : ∀ k : ℕ, 0 < k → k < 53 → t ^ k ≠ 1) :
    ∃ k : ℕ, v * t ^ k ∉ S := by
  by_contra hc
  push_neg at hc
  have : (Finset.range 53).card ≤ S.card := Finset.card_le_card_of_injOn (fun k => v * t ^ k) (fun k _ => hc k) (by
    have key : ∀ i j : ℕ, i < j → j < 53 → t ^ i ≠ t ^ j := fun i j hij hj e => by
      refine ht (j - i) (Nat.sub_pos_of_lt hij) (by omega) ?_
      have : t ^ j = t ^ i * t ^ (j - i) := by rw [← pow_add]; congr 1; omega
      rw [this] at e
      exact (mul_eq_left.1 e.symm)
    intro i hi j hj e
    have hi' : i < 53 := by simpa using hi
    have hj' : j < 53 := by simpa using hj
    have e' : t ^ i = t ^ j := mul_left_cancel e
    rcases lt_trichotomy i j with c | c | c
    · exact absurd e' (key i j c hj')
    · exact c
    · exact absurd e'.symm (key j i c hi'))
  simp at this
  omega

variable [DecidableEq Γ]

theorem GenericElementHypotheses.step (h : GenericElementHypotheses H K f s τ) {σ : Q} (hσ : AllConjugatesMem H σ) (B : Q → Finset Γ) (hB : ∀ x, (B x).card ≤ 16)
    (hBl : ∀ a ∈ H, ∀ x, B (a * x) = B x) (A : Finset Q) [DecidableEq Q] :
    ∃ g, σ⁻¹ * g ∈ K ∧ ∀ a ∈ A, val f s g a ∉ B a ∧ val f s g a ∉ B (s * a) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨σ, by simp [one_mem], by simp⟩
  | insert x A _ ih =>
    obtain ⟨g, hg, hA⟩ := ih
    have hgc : AllConjugatesMem H g := by
      have := hσ.mul (h.cn hg)
      rwa [mul_inv_cancel_left] at this
    have bs : ∀ a ∈ H, ∀ y, B (s * (a * y)) = B (s * y) := fun a ha y => by
      rw [show s * (a * y) = (s * a * s⁻¹) * (s * y) by group, hBl _ (h.sH _ ha)]
    have bss : ∀ y, B (s * (s * y)) = B y := fun y => by rw [← mul_assoc, hBl _ h.s2]
    by_cases c : ∃ a ∈ A, x * a⁻¹ ∈ H ∨ x * (s * a)⁻¹ ∈ H
    · obtain ⟨a, ha, c⟩ := c
      refine ⟨g, hg, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rcases c with c | c
        · have e : y = (y * a⁻¹) * a := by group
          rw [e, h.val_left hgc c, hBl _ c, bs _ c]
          exact hA a ha
        · have e : y = (y * (s * a)⁻¹) * (s * a) := by group
          rw [e, h.val_left hgc c, hBl _ c, bs _ c, h.val_s hgc, bss]
          exact (hA a ha).symm
      · exact hA y hy
    · push_neg at c
      have hτc : AllConjugatesMem H (x⁻¹ * τ * x) := h.cn (by
        have := h.nK.conj_mem τ h.τK x⁻¹
        simpa using this)
      obtain ⟨k, hk⟩ := ex_pick (B x ∪ B (s * x)) (lt_of_le_of_lt (Finset.card_union_le _ _)
        (by have := hB x; have := hB (s * x); omega)) (val f s g x) (f τ) h.τo
      refine ⟨g * (x⁻¹ * τ * x) ^ k, ?_, fun y hy => ?_⟩
      · rw [← mul_assoc]
        refine mul_mem hg (pow_mem ?_ k)
        have := h.nK.conj_mem τ h.τK x⁻¹
        simpa using this
      · rw [h.val_mul hgc (hτc.pow k), h.val_pow hτc]
        rcases Finset.mem_insert.1 hy with rfl | hy
        · rw [h.val_tau_self]
          simpa [not_or] using hk
        · have n1 : y * x⁻¹ ∉ H := fun e => (c y hy).1 (by simpa using inv_mem e)
          have n2 : s * (y * x⁻¹) ∉ H := fun e => (c y hy).2 (by
            have := inv_mem e
            simpa [mul_assoc] using this)
          rw [h.val_tau n1 n2, one_pow, mul_one]
          exact hA y hy

theorem GenericElementHypotheses.choose (h : GenericElementHypotheses H K f s τ) {σ : Q} (hσ : AllConjugatesMem H σ) (B : Q → Finset Γ) (hB : ∀ x, (B x).card ≤ 16)
    (hBl : ∀ a ∈ H, ∀ x, B (a * x) = B x) (A : Finset Q) (hA : ∀ x, ∃ a ∈ A, x * a⁻¹ ∈ H) [DecidableEq Q] :
    ∃ g, σ⁻¹ * g ∈ K ∧ ∀ x, val f s g x ∉ B x := by
  obtain ⟨g, hg, hg2⟩ := h.step hσ B hB hBl A
  refine ⟨g, hg, fun x => ?_⟩
  have hgc : AllConjugatesMem H g := by
    have := hσ.mul (h.cn hg)
    rwa [mul_inv_cancel_left] at this
  obtain ⟨a, ha, c⟩ := hA x
  have e : x = (x * a⁻¹) * a := by group
  rw [e, h.val_left hgc c, hBl _ c]
  exact (hg2 a ha).1

end LocalGlobalTorsion.GenericElementSelection
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.GenericElementSelection
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem one_of_hom {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (left_eq_mul.1 this)

theorem hasResidue_iff {T : CompleteNoetherianLocalAlgebra E} {a : T.R} {x : kl l} : Rsd T a x ↔ LocalLiftingRing.A.rr T a = x := by
  constructor
  · rintro ⟨o, h1, h2⟩; rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]
  · intro h
    obtain ⟨o, ho⟩ := T.res a
    exact ⟨o, ho, ((LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 ho).symm.trans h⟩

def twistedRayClassChar (c : Pc D E') (θ : RC F (OE E')) : RC F c.T.R where
  η := c.ψ.η * (Units.map (algebraMap (OE E') c.T.R).toMonoidHom).comp θ.η
  op := Subgroup.isOpen_mono (H₁ := c.ψ.η.ker ⊓ θ.η.ker) (fun a ha => by
    have h1 : c.ψ.η a = 1 := ha.1
    have h2 : θ.η a = 1 := ha.2
    simp [MonoidHom.mem_ker, h1, h2]) (c.ψ.op.inter θ.op)
  triv a := by simp [c.ψ.triv, θ.triv]

theorem twistedRayClassChar_loc (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (y : Fv w) : (twistedRayClassChar c θ).loc w y = c.eta θ w y := by
  by_cases h : y = 0
  · simp [Pc.eta, RC.loc, h]
  · simp [Pc.eta, RC.loc, h, twistedRayClassChar]

theorem twistedRayClassChar_unramified {c : Pc D E'} {θ : RC F (OE E')} {w : Pl F} (h₁ : c.ψ.Unr w) (h₂ : θ.Unr w) : (twistedRayClassChar c θ).Unr w :=
  fun y hy => by rw [twistedRayClassChar_loc, Pc.eta, h₁ y hy, h₂ y hy]; simp

theorem loc_mul {A : Type} [CommRing A] (η : RC F A) (w : Pl F) {a b : Fv w} (ha : a ≠ 0) (hb : b ≠ 0) :
    η.loc w (a * b) = η.loc w a * η.loc w b := by
  have e : Units.mk0 (a * b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb := Units.ext rfl
  simp only [RC.loc, ha, hb, mul_ne_zero ha hb, dite_false, e, AutomorphicRepresentationsGL.localIdeleInclusion_mul, Prod.snd_mul, map_mul]

theorem eta_frob {A : Type} [CommRing A] (η : RC F A) {Θ : G → Aˣ} (fd : FiniteDimensional ℚ F)
    (t : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = η.loc w (TameTaylorWilesSystems.rc w P g)) {w : Pl F} {P : Ideal Zb} {φ : G}
    (o : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) (hu : η.Unr w) (ϖ : (Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) : η.loc w ϖ = Θ φ⁻¹ := by
  have v1 := (TameTaylorWilesSystems.T.rc F w P o).2.2.2 φ hφ
  have n1 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun e => by rw [e, map_zero] at v1; exact WithZero.exp_ne_zero v1.symm
  have e1 := t w P _ o (inv_mem (LocalLiftingRing.B.frob_loc fd o.1 hφ)) n1
  have e2 : (ϖ : Fv w) = TameTaylorWilesSystems.rc w P φ⁻¹ * ((TameTaylorWilesSystems.rc w P φ⁻¹)⁻¹ * ϖ) := by rw [mul_inv_cancel_left₀ n1]
  have n2 : (TameTaylorWilesSystems.rc w P φ⁻¹)⁻¹ * (ϖ : Fv w) ≠ 0 := mul_ne_zero (inv_ne_zero n1) ϖ.ne_zero
  have v2 : Valued.v ((TameTaylorWilesSystems.rc w P φ⁻¹)⁻¹ * (ϖ : Fv w)) = 1 := by
    rw [map_mul, map_inv₀, v1, show Valued.v (ϖ : Fv w) = _ from hϖ]
    exact inv_mul_cancel₀ WithZero.exp_ne_zero
  rw [e2, loc_mul η w n1 n2, ← e1, hu _ v2, mul_one]

theorem eq_one_of_mem_inertia_of_unramified {A : Type} [CommRing A] (η : RC F A) {Θ : G → Aˣ}
    (t : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = η.loc w (TameTaylorWilesSystems.rc w P g)) {w : Pl F} {P : Ideal Zb}
    (o : TameTaylorWilesSystems.Ov w P) (hu : η.Unr w) {g : G} (hg : g ∈ Ine P ⊓ Gal F) : Θ g = 1 := by
  have v := (TameTaylorWilesSystems.T.rc F w P o).1 g hg
  have n : TameTaylorWilesSystems.rc w P g ≠ 0 := fun e => by rw [e, map_zero] at v; exact zero_ne_one v
  rw [t w P g o (LocalLiftingRing.B.mem_loc_of_mem_inertia hg) n, hu _ v]

theorem bot_mem (g : G) : g ∈ Gal (⊥ : Fld) := mem_Gal.2 fun x hx => by
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes y

theorem dec_le {P : Ideal Zb} (hP : P.IsMaximal) {r : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∈ P) (hI : Ine P ≤ Gal F)
    (hc : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = r) : Dec P ≤ Gal F := by
  have : FiniteDimensional ℚ F := inferInstance
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  have f : IsFrob ⊥ P φ := ⟨bot_mem φ, fun x => by rw [AutomorphyLiftingStatement.card_bot hr hP hrP, ← hc]; exact hφ.2 x⟩
  have : NumberField (⊥ : Fld) := nf ⊥
  intro d hd
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc F bot_le f (bot_mem d) hd
  exact mul_mem (mul_mem (pow_mem hφ.1 j) (hI hi.1)) hn

def fB (T : CompleteNoetherianLocalAlgebra E') (Θ : G → T.Rˣ) (g : G) : (kl l)ˣ := Units.map (LocalLiftingRing.A.rr T).toMonoidHom (Θ g)

def ResidualCyclotomicKernel (E : Cf l) {ρb : Rep 2 (kl l)} {F : Fld} (hom : IsHom (Gal F) ρb) : Subgroup G where
  carrier := {g | g ∈ Gal F ∧ ρb g = 1 ∧ rs E (PolarisedDeformation.integralCyclotomicChar E g) = 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hom a ha.1 b hb.1, ha.2.1, hb.2.1, one_mul], by
    rw [PolarisedDeformation.df3.integralCyclotomicChar_mul, map_mul, ha.2.2, hb.2.2, one_mul]⟩
  one_mem' := ⟨one_mem _, one_of_hom hom, by rw [PolarisedDeformation.df3.integralCyclotomicChar_one, map_one]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have := hom a ha.1 a⁻¹ (inv_mem ha.1)
    rw [mul_inv_cancel, one_of_hom hom, ha.2.1, one_mul] at this
    exact this.symm, by
    have := congrArg (rs E) (PolarisedDeformation.df3.integralCyclotomicChar_mul (E := E) a a⁻¹)
    rw [mul_inv_cancel, PolarisedDeformation.df3.integralCyclotomicChar_one, map_one, map_mul, ha.2.2, one_mul] at this
    exact this.symm⟩

theorem root_one {z : OE E'} {n : ℕ} (hn : ¬ l ∣ n) (h : z ^ n = 1) (hz : rs E' z = 1) : z = 1 := by
  by_contra hne
  have e : (∑ i ∈ Finset.range n, z ^ i) * (z - 1) = 0 := by rw [geom_sum_mul, h, sub_self]
  have e2 : ∑ i ∈ Finset.range n, z ^ i = 0 := (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hne)
  have e3 := congrArg (rs E') e2
  simp only [map_sum, map_pow, hz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at e3
  exact hn ((CharP.cast_eq_zero_iff (kl l) l n).1 e3)

theorem false_of_distinct_primes_mem {A : Type} [CommRing A] {I : Ideal A} (hI : I ≠ ⊤) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h1 : (p : A) ∈ I) (h2 : (q : A) ∈ I) : False := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  have e' := congrArg (Int.cast : ℤ → A) e
  push_cast at e'
  apply hI
  rw [Ideal.eq_top_iff_one, ← e']
  exact add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)

theorem nat_smul_mem {P : Ideal Zb} {r : ℕ} (h : (r : Zb) ∈ P) (b : G) : (r : Zb) ∈ b • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show b⁻¹ • (r : Zb) = r from map_natCast (MulSemiringAction.toRingHom G Zb b⁻¹) r]
  exact h

theorem exists_sel_normalCore {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)} {θ : RC F (OE E')}
    {R : Finset (Pl F)} (hP : PieceHypotheses ι ρb c w₀ X) (hb : Base c X θ R) (htw : Tw ρb X θ R) {Θ : G → c.T.Rˣ}
    (a1 : IsHom (Gal F) Θ)
    (t1 : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = (twistedRayClassChar c θ).loc w (TameTaylorWilesSystems.rc w P g)) {s : G}
    (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) :
    ∃ τ, GenericElementHypotheses (Gal F) (ResidualCyclotomicKernel E hP.res.ovr.1).normalCore (fB c.T Θ) s τ := by
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨r, q₀, hr, hrl, hr53, hq, hqR, hI, hU, u, hu, h53⟩ := htw
  have hrw₀ : (r : 𝓞 F) ∈ q₀.asIdeal := by
    have := Ideal.absNorm_mem q₀.asIdeal
    rwa [show Ideal.absNorm q₀.asIdeal = r from hq] at this
  obtain ⟨P₀, hP₀, e₀⟩ := WeilDeligneTheory.exists_over F q₀
  have o₀ : TameTaylorWilesSystems.Ov q₀ P₀ := ⟨hP₀, e₀⟩
  have hrP₀ : (r : Zb) ∈ P₀ := (nat_mem_under F P₀ r).1 (e₀ ▸ hrw₀)
  have hD : Dec P₀ ≤ Gal F := dec_le hP₀ hr hrP₀ (hI P₀ hP₀ hrP₀).1 ((TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ o₀).trans hq)
  have hu0 : u ≠ 0 := fun e => by rw [e, map_zero] at hu; exact zero_ne_one hu
  obtain ⟨τ, hτl, hτu, hτI, -⟩ := (TameTaylorWilesSystems.T.rc F q₀ P₀ o₀).2.1 (Units.mk0 u hu0)
  have hτI' : τ ∈ Ine P₀ := hτI hu
  have hψ : ∀ w : Pl F, (r : 𝓞 F) ∈ w.asIdeal → c.ψ.Unr w := fun w hw => hP.pc.unr w (hU w hw).1 fun hl =>
    false_of_distinct_primes_mem w.isPrime.ne_top hr (Fact.out : l.Prime) hrl hw hl
  have hconj : ∀ b, b * τ * b⁻¹ ∈ Ine (b • P₀) := fun b => mem_Ine_smul.2 (by
    simpa [mul_assoc] using hτI')
  refine ⟨τ, ⟨fun a ha b hb => ?_, inferInstance, fun g hg => (Subgroup.normalCore_le _ hg).1,
    fun a ha => RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_mem hcm hs hs' ha, hcm.two s hs s hs hs' hs', hs', ?_, fun y hy => ?_, fun k hk hk' e => ?_⟩⟩
  · simp [fB, a1 a ha b hb]
  · change ∀ b : G, b * τ * b⁻¹ ∈ _
    intro b
    have hm := WeilDeligneTheory.max_smul b hP₀
    have hrP := nat_smul_mem hrP₀ b
    have hl : (l : Zb) ∉ b • P₀ := fun h => false_of_distinct_primes_mem hm.ne_top hr (Fact.out : l.Prime) hrl hrP h
    have hg := (hI _ hm hrP).1 (hconj b)
    refine ⟨hg, (hI _ hm hrP).2 _ (hconj b), ?_⟩
    have : PolarisedDeformation.integralCyclotomicChar E (b * τ * b⁻¹) = 1 := Subtype.ext (PolarisedDeformation.quotientKrullDim.cyclotomic_eq_one_on_inertia (K := F) hm hl ⟨hconj b, hg⟩)
    rw [this, map_one]
  · have hm := WeilDeligneTheory.max_smul y hP₀
    have hrP := nat_smul_mem hrP₀ y
    have o := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (K := F) hm
    have hrw : (r : 𝓞 F) ∈ (PolarisedDeformation.pt F (y • P₀) hm).v.asIdeal := by
      rw [← o.2]; exact (nat_mem_under F _ r).2 hrP
    have hw : (PolarisedDeformation.pt F (y • P₀) hm).v ≠ q₀ := fun e => by
      have o2 : TameTaylorWilesSystems.Ov q₀ (y • P₀) := e ▸ o
      obtain ⟨g, hg, eg⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o₀ o2
      have hd : g⁻¹ * y ∈ Dec P₀ := MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, eg, inv_smul_smul])
      exact hy (by simpa using mul_mem hg (hD hd))
    have e1 := eq_one_of_mem_inertia_of_unramified (twistedRayClassChar c θ) t1 o (twistedRayClassChar_unramified (hψ _ hrw) ((hU _ hrw).2 hw))
      (g := y * τ * y⁻¹) ⟨hconj y, (hI _ hm hrP).1 (hconj y)⟩
    simp [fB, e1]
  · have hv : Θ τ = (twistedRayClassChar c θ).loc q₀ u := by
      have := t1 q₀ P₀ τ o₀ hτl (by rw [hτu]; exact hu0)
      rwa [hτu] at this
    have hv2 : Θ τ = Units.map (algebraMap (OE E') c.T.R).toMonoidHom (θ.loc q₀ u) := by
      rw [hv, twistedRayClassChar_loc, Pc.eta, hψ q₀ hrw₀ u hu, one_mul]
    have hv3 : ((fB c.T Θ τ : (kl l)ˣ) : kl l) = rs E' (θ.loc q₀ u : OE E') := by
      simp [fB, hv2, LocalLiftingRing.A.residueMap_algebraMap₃]
    obtain ⟨n, hn, hθ⟩ := hb.ord
    have z1 : θ.loc q₀ u ^ k = 1 := by
      refine Units.ext (root_one hn ?_ ?_)
      · have : θ.loc q₀ u ^ n = 1 := by
          unfold RC.loc
          rw [dif_neg hu0]
          exact hθ _
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, this, one_pow, Units.val_one]
      · have := congrArg (Units.val) e
        rw [Units.val_pow_eq_pow_val, hv3, ← map_pow, Units.val_one] at this
        simpa using this
    have := Nat.le_of_dvd hk (h53 k z1)
    omega

end LocalGlobalTorsion.GenericElementSelection
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.GenericElementSelection
set_option linter.unusedSectionVars false

def T4 {κ : Type} [Field κ] (q : κ) (α : Fin 4 → κ) (i j k m : Fin 4) : Prop :=
  α i * α j ≠ q ^ 2 * (α k * α m) ∧ α i * α j ≠ q ^ 4 * (α k * α m)

theorem T4.sw1 {κ : Type} [Field κ] {q : κ} {α : Fin 4 → κ} {i j k m : Fin 4} (h : T4 q α i j k m) : T4 q α j i k m := by
  unfold T4 at *; rwa [mul_comm (α j)]

theorem T4.sw2 {κ : Type} [Field κ] {q : κ} {α : Fin 4 → κ} {i j k m : Fin 4} (h : T4 q α i j k m) : T4 q α i j m k := by
  unfold T4 at *; rwa [mul_comm (α m)]

def L4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(1,0,2,3),(0,1,3,2),(1,0,3,2),(2,3,0,1),(3,2,0,1),(2,3,1,0),(3,2,1,0),
   (0,2,1,3),(2,0,1,3),(0,2,3,1),(2,0,3,1),(1,3,0,2),(3,1,0,2),(1,3,2,0),(3,1,2,0),
   (0,3,1,2),(3,0,1,2),(0,3,2,1),(3,0,2,1),(1,2,0,3),(2,1,0,3),(1,2,3,0),(2,1,3,0)]

theorem mem_L4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (a, b, c, d) ∈ L4 := by decide

theorem T4.all {κ : Type} [Field κ] {q : κ} {α : Fin 4 → κ} (h1 : T4 q α 0 1 2 3) (h2 : T4 q α 2 3 0 1)
    (h3 : T4 q α 0 2 1 3) (h4 : T4 q α 1 3 0 2) (h5 : T4 q α 0 3 1 2) (h6 : T4 q α 1 2 0 3) (π : Equiv.Perm (Fin 4)) :
    T4 q α (π 0) (π 1) (π 2) (π 3) := by
  have hn : ∀ i j : Fin 4, i ≠ j → π i ≠ π j := fun i j h e => h (π.injective e)
  have hm := mem_L4 _ _ _ _ (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 0 3 (by decide)) (hn 1 2 (by decide))
    (hn 1 3 (by decide)) (hn 2 3 (by decide))
  generalize π 0 = a at hm ⊢
  generalize π 1 = b at hm ⊢
  generalize π 2 = c at hm ⊢
  generalize π 3 = d at hm ⊢
  simp only [L4, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals first
    | exact h1 | exact h1.sw1 | exact h1.sw2 | exact h1.sw1.sw2
    | exact h2 | exact h2.sw1 | exact h2.sw2 | exact h2.sw1.sw2
    | exact h3 | exact h3.sw1 | exact h3.sw2 | exact h3.sw1.sw2
    | exact h4 | exact h4.sw1 | exact h4.sw2 | exact h4.sw1.sw2
    | exact h5 | exact h5.sw1 | exact h5.sw2 | exact h5.sw1.sw2
    | exact h6 | exact h6.sw1 | exact h6.sw2 | exact h6.sw1.sw2

section
variable {κ : Type} [Field κ] {q u v B a b a' b' x y x' y' Q : κ}

theorem mix (hu : u ≠ 0) (hB : B ≠ 0) (h : x * x' ≠ Q * (y * y')) : u * x * (B * x') ≠ Q * (u * y * (B * y')) := fun e =>
  h (mul_left_cancel₀ (mul_ne_zero hu hB) (by linear_combination e))

theorem mul_ne_of_ne_pow_three (hu : u ≠ 0) (hvB : v * B = u * q ^ 2) (h : v * x ≠ q ^ 3 * x') : u * x ≠ q * (B * x') := fun e =>
  h (mul_left_cancel₀ hu (by linear_combination v * e + q * x' * hvB))

theorem mul_ne_of_ne_pow_one (hu : u ≠ 0) (hq : q ≠ 0) (hvB : v * B = u * q ^ 2) (h : v * x ≠ q * x') : B * x' ≠ q * (u * x) := fun e =>
  h (mul_left_cancel₀ (mul_ne_zero hu hq) (by linear_combination (-v) * e + x' * hvB))

theorem same1 (hq : q ≠ 1) {t : κ} (ht : t ≠ 0) : t ≠ q * t := fun e =>
  hq (mul_right_cancel₀ ht (by linear_combination -e))

theorem isGenericQuadruple_of_ne (hq : q ≠ 0) (hu : u ≠ 0) (hvB : v * B = u * q ^ 2) (hab : a * b = q) (hab' : a' * b' = q)
    (h3 : q ^ 3 ≠ 1) (h4 : q ^ 4 ≠ 1) (H1 : a ≠ q * b) (H2 : b ≠ q * a) (H3 : a' ≠ q * b') (H4 : b' ≠ q * a')
    (J : ∀ x y x' y', (x = a ∧ y = b ∨ x = b ∧ y = a) → (x' = a' ∧ y' = b' ∨ x' = b' ∧ y' = a') →
      x * x' ≠ q ^ 2 * (y * y') ∧ x * x' ≠ q ^ 4 * (y * y'))
    (V1 : v ^ 2 ≠ 1) (V2 : v ^ 2 ≠ q ^ 2) (V3 : v ^ 2 ≠ q ^ 6) (V4 : v ^ 2 ≠ q ^ 8)
    (V5 : ∀ x x', (x = a ∨ x = b) → (x' = a' ∨ x' = b') → v * x ≠ q ^ 3 * x' ∧ v * x ≠ q * x') :
    IsGenericQuadruple q ![u * a, u * b, B * a', B * b'] := by
  have hq1 : q ≠ 1 := fun e => h3 (by rw [e, one_pow])
  have hB : B ≠ 0 := fun e => mul_ne_zero hu (pow_ne_zero 2 hq) (by rw [← hvB, e, mul_zero])
  have ha : a ≠ 0 := fun e => hq (by rw [← hab, e, zero_mul])
  have hb : b ≠ 0 := fun e => hq (by rw [← hab, e, mul_zero])
  have ha' : a' ≠ 0 := fun e => hq (by rw [← hab', e, zero_mul])
  have hb' : b' ≠ 0 := fun e => hq (by rw [← hab', e, mul_zero])
  have hu2 : q * u ^ 2 ≠ 0 := mul_ne_zero hq (pow_ne_zero 2 hu)
  refine ⟨h3, h4, fun i j => ?_, fun π => T4.all (α := ![u * a, u * b, B * a', B * b']) ?_ ?_ ?_ ?_ ?_ ?_ π⟩
  · have s1 : u * a ≠ q * (u * b) := fun e => H1 (mul_left_cancel₀ hu (by linear_combination e))
    have s2 : u * b ≠ q * (u * a) := fun e => H2 (mul_left_cancel₀ hu (by linear_combination e))
    have s3 : B * a' ≠ q * (B * b') := fun e => H3 (mul_left_cancel₀ hB (by linear_combination e))
    have s4 : B * b' ≠ q * (B * a') := fun e => H4 (mul_left_cancel₀ hB (by linear_combination e))
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact same1 hq1 (mul_ne_zero hu ha)
    · exact s1
    · exact mul_ne_of_ne_pow_three hu hvB (V5 _ _ (.inl rfl) (.inl rfl)).1
    · exact mul_ne_of_ne_pow_three hu hvB (V5 _ _ (.inl rfl) (.inr rfl)).1
    · exact s2
    · exact same1 hq1 (mul_ne_zero hu hb)
    · exact mul_ne_of_ne_pow_three hu hvB (V5 _ _ (.inr rfl) (.inl rfl)).1
    · exact mul_ne_of_ne_pow_three hu hvB (V5 _ _ (.inr rfl) (.inr rfl)).1
    · exact mul_ne_of_ne_pow_one hu hq hvB (V5 _ _ (.inl rfl) (.inl rfl)).2
    · exact mul_ne_of_ne_pow_one hu hq hvB (V5 _ _ (.inr rfl) (.inl rfl)).2
    · exact same1 hq1 (mul_ne_zero hB ha')
    · exact s3
    · exact mul_ne_of_ne_pow_one hu hq hvB (V5 _ _ (.inl rfl) (.inr rfl)).2
    · exact mul_ne_of_ne_pow_one hu hq hvB (V5 _ _ (.inr rfl) (.inr rfl)).2
    · exact s4
    · exact same1 hq1 (mul_ne_zero hB hb')
  · refine ⟨fun e => V3 ?_, fun e => V4 ?_⟩
    · simp only [Matrix.cons_val] at e
      have e1 : u ^ 2 * q = q ^ 3 * B ^ 2 := by linear_combination e - u ^ 2 * hab + q ^ 2 * B ^ 2 * hab'
      exact mul_left_cancel₀ hu2 (by linear_combination v ^ 2 * e1 + q ^ 3 * (v * B + u * q ^ 2) * hvB)
    · simp only [Matrix.cons_val] at e
      have e1 : u ^ 2 * q = q ^ 5 * B ^ 2 := by linear_combination e - u ^ 2 * hab + q ^ 4 * B ^ 2 * hab'
      exact mul_left_cancel₀ hu2 (by linear_combination v ^ 2 * e1 + q ^ 5 * (v * B + u * q ^ 2) * hvB)
  · have hu3 : q ^ 3 * u ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hq) (pow_ne_zero 2 hu)
    have hu5 : q ^ 5 * u ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 5 hq) (pow_ne_zero 2 hu)
    refine ⟨fun e => V2 ?_, fun e => V1 ?_⟩
    · simp only [Matrix.cons_val] at e
      have e1 : B ^ 2 * q = q ^ 3 * u ^ 2 := by linear_combination e - B ^ 2 * hab' + q ^ 2 * u ^ 2 * hab
      exact mul_left_cancel₀ hu3 (by linear_combination (-v ^ 2) * e1 + q * (v * B + u * q ^ 2) * hvB)
    · simp only [Matrix.cons_val] at e
      have e1 : B ^ 2 * q = q ^ 5 * u ^ 2 := by linear_combination e - B ^ 2 * hab' + q ^ 4 * u ^ 2 * hab
      exact mul_left_cancel₀ hu5 (by linear_combination (-v ^ 2) * e1 + q * (v * B + u * q ^ 2) * hvB)
  · have := J a b a' b' (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
    exact ⟨mix hu hB this.1, mix hu hB this.2⟩
  · have := J b a b' a' (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
    exact ⟨mix hu hB this.1, mix hu hB this.2⟩
  · have := J a b b' a' (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
    exact ⟨mix hu hB this.1, mix hu hB this.2⟩
  · have := J b a a' b' (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
    exact ⟨mix hu hB this.1, mix hu hB this.2⟩
end

theorem quad {κ : Type} [CommRing κ] (t x y : κ) :
    (X ^ 2 - C (t * (x + y)) * X + C (t ^ 2 * (x * y)) : κ[X]) = (X - C (t * x)) * (X - C (t * y)) := by
  simp only [C_mul, C_add, C_pow]
  ring

variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem p4_res (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) {u v' a b a' b' q : kl l}
    (ht : Rsd c.T (c.ev (D.t w)) (a + b)) (ht' : Rsd c.T (c.ev (D.t (cP (E := F) w))) (a' + b'))
    (hu : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) = u)
    (hv : LocalLiftingRing.A.rr c.T ((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) = v')
    (hq : ((qw w : ℕ) : kl l) = q) (hab : a * b = q) (hab' : a' * b' = q) (i : ℕ) :
    Rsd c.T ((c.P4 θ w).coeff i) ((∏ j, (X - C ((![u * a, u * b, q ^ 2 * v' * a', q ^ 2 * v' * b'] : Fin 4 → kl l) j))).coeff i) := by
  have e : (c.P4 θ w).map (LocalLiftingRing.A.rr c.T) = ∏ j, (X - C ((![u * a, u * b, q ^ 2 * v' * a', q ^ 2 * v' * b'] : Fin 4 → kl l) j)) := by
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    rw [mul_assoc ((X - C (u * a)) * _), mul_assoc (X - C (u * a)), ← mul_assoc (X - C (u * a)), ← quad, ← quad]
    unfold Pc.P4 LocalGlobalTorsion.P4
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_mul,
      map_pow, map_natCast, Units.val_pow_eq_pow_val, hu, hv, hasResidue_iff.1 ht, hasResidue_iff.1 ht', hab, hab']
    have hm : Polynomial.map (LocalLiftingRing.A.rr c.T) ((qw w : ℕ) : c.T.R[X]) = C q := by
      rw [Polynomial.map_natCast, ← hq, map_natCast]
    rw [hm]
    ring
  rw [hasResidue_iff, ← coeff_map, e]

end LocalGlobalTorsion.GenericElementSelection
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.GenericElementSelection
set_option linter.unusedSectionVars false

section
variable {κ : Type} [Field κ]

def excludedSignedPowers (q : κ) : Finset κ := (Finset.univ : Finset (Fin 8)).image ![1, -1, q, -q, q ^ 3, -q ^ 3, q ^ 4, -q ^ 4]

def bad (p p' : κ[X]) (q : κ) : Finset κ :=
  excludedSignedPowers q ∪ Finset.image₂ (fun x x' => q ^ 3 * x' / x) p.roots.toFinset p'.roots.toFinset ∪
    Finset.image₂ (fun x x' => q * x' / x) p.roots.toFinset p'.roots.toFinset

theorem bad_card {p p' : κ[X]} (hp : p.natDegree ≤ 2) (hp' : p'.natDegree ≤ 2) (q : κ) : (bad p p' q).card ≤ 16 := by
  have h1 : p.roots.toFinset.card ≤ 2 := (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hp)
  have h2 : p'.roots.toFinset.card ≤ 2 := (Multiset.toFinset_card_le _).trans ((card_roots' p').trans hp')
  have h0 : (excludedSignedPowers q).card ≤ 8 := Finset.card_image_le.trans (by simp)
  have h3 := Finset.card_image₂_le (fun x x' => q ^ 3 * x' / x) p.roots.toFinset p'.roots.toFinset
  have h4 := Finset.card_image₂_le (fun x x' => q * x' / x) p.roots.toFinset p'.roots.toFinset
  have h5 : p.roots.toFinset.card * p'.roots.toFinset.card ≤ 4 := Nat.mul_le_mul h1 h2
  unfold bad
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (excludedSignedPowers q) (Finset.image₂ (fun x x' => q ^ 3 * x' / x) p.roots.toFinset p'.roots.toFinset)
  omega

theorem bad_V {p p' : κ[X]} {q v : κ} (hv : v ∉ bad p p' q) : v ^ 2 ≠ 1 ∧ v ^ 2 ≠ q ^ 2 ∧ v ^ 2 ≠ q ^ 6 ∧ v ^ 2 ≠ q ^ 8 ∧
    ∀ x x', p ≠ 0 → p' ≠ 0 → p.IsRoot x → p'.IsRoot x' → x ≠ 0 → v * x ≠ q ^ 3 * x' ∧ v * x ≠ q * x' := by
  have hS : ∀ i : Fin 8, v ≠ (![1, -1, q, -q, q ^ 3, -q ^ 3, q ^ 4, -q ^ 4] : Fin 8 → κ) i := fun i e => hv
    (Finset.mem_union_left _ (Finset.mem_union_left _ (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have sq : ∀ (t : κ) (i j : Fin 8), v ≠ t ∨ v ≠ t → (v ≠ t → v ≠ -t → v ^ 2 ≠ t ^ 2) := fun t _ _ _ a b e =>
    (sq_eq_sq_iff_eq_or_eq_neg.1 e).elim a b
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun x x' h0 h0' hx hx' hx0 => ⟨fun e => ?_, fun e => ?_⟩⟩
  · exact (sq_eq_sq_iff_eq_or_eq_neg.1 (e.trans (one_pow 2).symm)).elim (hS 0) (hS 1)
  · exact (sq_eq_sq_iff_eq_or_eq_neg.1 e).elim (hS 2) (hS 3)
  · exact (sq_eq_sq_iff_eq_or_eq_neg.1 (e.trans (by ring : q ^ 6 = (q ^ 3) ^ 2))).elim (hS 4) (hS 5)
  · exact (sq_eq_sq_iff_eq_or_eq_neg.1 (e.trans (by ring : q ^ 8 = (q ^ 4) ^ 2))).elim (hS 6) (hS 7)
  · refine hv (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image₂.2 ⟨x, ?_, x', ?_, ?_⟩)))
    · exact Multiset.mem_toFinset.2 ((mem_roots h0).2 hx)
    · exact Multiset.mem_toFinset.2 ((mem_roots h0').2 hx')
    · rw [← e]; field_simp
  · refine hv (Finset.mem_union_right _ (Finset.mem_image₂.2 ⟨x, ?_, x', ?_, ?_⟩))
    · exact Multiset.mem_toFinset.2 ((mem_roots h0).2 hx)
    · exact Multiset.mem_toFinset.2 ((mem_roots h0').2 hx')
    · rw [← e]; field_simp

theorem cp2 [IsAlgClosed κ] (M : Matrix (Fin 2) (Fin 2) κ) :
    ∃ a b, M.charpoly = (X - C a) * (X - C b) ∧ M.trace = a + b ∧ M.det = a * b := by
  have hc := Matrix.charpoly_fin_two M
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root M.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  have e : a ^ 2 - M.trace * a + M.det = 0 := by
    have := ha
    rw [hc] at this
    simpa [IsRoot] using this
  refine ⟨a, M.trace - a, ?_, by ring, by linear_combination e⟩
  rw [hc, show M.det = a * (M.trace - a) by linear_combination e]
  simp only [C_mul, C_sub]
  ring

variable {e q u u' v' : κ}

theorem gen_place [IsAlgClosed κ] {M M' : Matrix (Fin 2) (Fin 2) κ} (he : e ^ 12 ≠ 1) (hq : q * e = 1) (hd : M.det = q)
    (hd' : M'.det = q)
    (G1 : ∀ a b a' b', M.charpoly = (X - C a) * (X - C b) → M'.charpoly = (X - C a') * (X - C b') →
      a ≠ e * b ∧ a * a' ≠ e ^ 2 * (b * b') ∧ a * a' ≠ e ^ 4 * (b * b'))
    (G2 : ∀ a b a' b', M.charpoly = (X - C a) * (X - C b) → M'.charpoly = (X - C a') * (X - C b') → a' ≠ e * b')
    (hu : u ≠ 0) (huv : u' * v' = 1) (hb : u * u' ∉ bad M.charpoly M'.charpoly q) :
    ∃ a b a' b', M.trace = a + b ∧ M'.trace = a' + b' ∧ a * b = q ∧ a' * b' = q ∧
      IsGenericQuadruple q ![u * a, u * b, q ^ 2 * v' * a', q ^ 2 * v' * b'] := by
  obtain ⟨a, b, c1, t1, d1⟩ := cp2 M
  obtain ⟨a', b', c2, t2, d2⟩ := cp2 M'
  have hab : a * b = q := d1 ▸ hd
  have hab' : a' * b' = q := d2 ▸ hd'
  have hq0 : q ≠ 0 := fun h => one_ne_zero (by rw [← hq, h, zero_mul])
  have c1' : M.charpoly = (X - C b) * (X - C a) := by rw [c1, mul_comm]
  have c2' : M'.charpoly = (X - C b') * (X - C a') := by rw [c2, mul_comm]
  have flip : ∀ {x y : κ}, y ≠ e * x → x ≠ q * y := fun {x y} h e' => h (by rw [e']; linear_combination (-y) * hq)
  have flip2 : ∀ {x y : κ}, y ≠ e ^ 2 * x → x ≠ q ^ 2 * y := fun {x y} h e' => h (by
    rw [e']; linear_combination (-y) * (q * e + 1) * hq)
  have flip4 : ∀ {x y : κ}, y ≠ e ^ 4 * x → x ≠ q ^ 4 * y := fun {x y} h e' => h (by
    rw [e']; linear_combination (-y) * (q * e + 1) * (q ^ 2 * e ^ 2 + 1) * hq)
  have ha0 : a ≠ 0 := fun h => hq0 (by rw [← hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hq0 (by rw [← hab, h, mul_zero])
  obtain ⟨V1, V2, V3, V4, V5⟩ := bad_V hb
  have m0 : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have m0' : M'.charpoly ≠ 0 := (Matrix.charpoly_monic M').ne_zero
  have r1 : M.charpoly.IsRoot a := by simp [c1, IsRoot]
  have r2 : M.charpoly.IsRoot b := by simp [c1, IsRoot]
  have r3 : M'.charpoly.IsRoot a' := by simp [c2, IsRoot]
  have r4 : M'.charpoly.IsRoot b' := by simp [c2, IsRoot]
  have p12 : q ^ 12 * e ^ 12 = 1 := by rw [← mul_pow, hq, one_pow]
  have e3 : q ^ 3 ≠ 1 := fun h => he (by
    rwa [show q ^ 12 = (q ^ 3) ^ 4 by ring, h, one_pow, one_mul] at p12)
  have e4 : q ^ 4 ≠ 1 := fun h => he (by
    rwa [show q ^ 12 = (q ^ 4) ^ 3 by ring, h, one_pow, one_mul] at p12)
  have G : ∀ x y x' y', M.charpoly = (X - C y) * (X - C x) → M'.charpoly = (X - C y') * (X - C x') →
      x * x' ≠ q ^ 2 * (y * y') ∧ x * x' ≠ q ^ 4 * (y * y') := fun x y x' y' h h' =>
    ⟨flip2 (G1 y x y' x' h h').2.1, flip4 (G1 y x y' x' h h').2.2⟩
  refine ⟨a, b, a', b', t1, t2, hab, hab', isGenericQuadruple_of_ne (v := u * u') hq0 hu (by linear_combination u * q ^ 2 * huv) hab hab' e3 e4
    (flip (G1 b a b' a' c1' c2').1) (flip (G1 a b a' b' c1 c2).1) (flip (G2 b a b' a' c1' c2')) (flip (G2 a b a' b' c1 c2))
    (fun x y x' y' h h' => G x y x' y' (h.elim (fun p => by rw [p.1, p.2]; exact c1') fun p => by rw [p.1, p.2]; exact c1)
      (h'.elim (fun p => by rw [p.1, p.2]; exact c2') fun p => by rw [p.1, p.2]; exact c2)) V1 V2 V3 V4
    fun x x' hx hx' => V5 x x' m0 m0' (hx.elim (· ▸ r1) (· ▸ r2)) (hx'.elim (· ▸ r3) (· ▸ r4)) (hx.elim (· ▸ ha0) (· ▸ hb0))⟩
end

theorem charpoly_conj_eq₂ {l : ℕ} [Fact l.Prime] {ρb : Rep 2 (kl l)} {H : Subgroup G} (hom : IsHom H ρb) {h Y : G} (hh : h ∈ H)
    (hY : Y ∈ H) : (ρb (h * Y * h⁻¹)).val.charpoly = (ρb Y).val.charpoly := by
  have e3 : ρb h⁻¹ = (ρb h)⁻¹ := by
    have := hom h hh h⁻¹ (inv_mem hh)
    rw [mul_inv_cancel, one_of_hom hom] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  rw [hom _ (mul_mem hh hY) _ (inv_mem hh), hom _ hh _ hY, e3, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj]

variable {F : Fld} [NumberField F]

theorem cheb_g {N : Fld} (fdN : FiniteDimensional ℚ N) (hNF : Gal N ≤ Gal F) (hn : ∀ x, ∀ h ∈ Gal N, x * h * x⁻¹ ∈ Gal N)
    {g : G} (hg : AllConjugatesMem (Gal F) g) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q ∉ B ∧ ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal F ∧ GaloisComparison.qq F P = q ∧
      ∃ x φ, IsFrob F P φ ∧ (x * g * x⁻¹)⁻¹ * φ⁻¹ ∈ Gal N := by
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have : NumberField (⊥ : Fld) := nf ⊥
  obtain ⟨P₁, hP₁, hPB, hIne, φ₁, hφ₁, hφg⟩ := hc ⊥ N fdN ⟨bot_le, fun x _ h hh => hn x h hh⟩ g⁻¹ (bot_mem _) B hB
  have := hP₁
  obtain ⟨q, hq, hqP⟩ := exists_prime_under P₁
  have hφc : AllConjugatesMem (Gal F) φ₁ := fun x => by
    have := mul_mem (inv_mem (hg x)) (hNF (hn x _ (inv_mem hφg)))
    rwa [show (x * g * x⁻¹)⁻¹ * (x * (φ₁⁻¹ * g⁻¹)⁻¹ * x⁻¹) = x * φ₁ * x⁻¹ by group] at this
  refine ⟨q, hq, fun h => hPB q h hqP, fun P hP hqP' => ?_⟩
  obtain ⟨x, rfl⟩ := same_bot hq hP₁ hP hqP hqP'
  obtain ⟨h1, h2⟩ := DworkFamily.M.MonodromyResidueSums.frob_down F _ hP _ (hφc x) (WeilDeligneTheory.IsFrob.conj hφ₁ (bot_mem x))
  refine ⟨fun d hd => ?_, ?_, x, _, h2, ?_⟩
  · obtain ⟨j, i, hi, n, hnn, e⟩ := CharactersWithLocalConditions.cyc N bot_le hφ₁ (bot_mem _) (mem_Dec_smul.1 hd)
    have ed : d = (x * φ₁ ^ j * x⁻¹) * (x * (i * n) * x⁻¹) := by
      have : d = x * (x⁻¹ * d * x) * x⁻¹ := by group
      rw [this, e]; group
    rw [ed]
    exact mul_mem (hφc.pow j x) (hNF (hn x _ (mul_mem (hIne hi) hnn)))
  · obtain ⟨f, -, ef⟩ := AutomorphyLiftingStatement.card_pow (k := F) inferInstance hP hq hqP'
    exact ((Nat.Prime.pow_eq_iff h1).1 ef.symm).1.symm
  · have := hn (x * g⁻¹) _ hφg
    rwa [show x * g⁻¹ * (φ₁⁻¹ * g⁻¹) * (x * g⁻¹)⁻¹ = (x * g * x⁻¹)⁻¹ * (x * φ₁ * x⁻¹)⁻¹ by group] at this

end LocalGlobalTorsion.GenericElementSelection
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.GenericElementSelection
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem lc_eq {H : Subgroup G} {A : Type} {f : G → A} {N : Fld} (h : ∀ g ∈ H, ∀ u ∈ H, u ∈ Gal N → f (g * u) = f g)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) (hu : x⁻¹ * y ∈ Gal N) : f y = f x := by
  have := h x hx _ (mul_mem (inv_mem hx) hy) hu
  rwa [mul_inv_cancel_left] at this

theorem conjPlace_conjPlace₇ (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem gp1 {Q : Type} [Group Q] (a x σ : Q) : a * x * σ * (a * x)⁻¹ = a * (x * σ * x⁻¹) * a⁻¹ := by group

theorem gp2 {Q : Type} [Group Q] (s a y : Q) : s * (a * y * a⁻¹) * s⁻¹ = (s * a * s⁻¹) * (s * y * s⁻¹) * (s * a * s⁻¹)⁻¹ := by
  group

theorem gp3 {Q : Type} [Group Q] (s x n : Q) : s * x * n * (s * x)⁻¹ = s * (x * n * x⁻¹) * s⁻¹ := by group

theorem gp4 {Q : Type} [Group Q] (x σ g : Q) : x * g * x⁻¹ = (x * σ * x⁻¹) * (x * (σ⁻¹ * g) * x⁻¹) := by group

theorem gp5 {Q : Type} [Group Q] (s a b : Q) : s * (a⁻¹ * b) * s⁻¹ = (s * a * s⁻¹)⁻¹ * (s * b * s⁻¹) := by group

theorem gp6 {Q : Type} [Group Q] (s y : Q) : s * (s * y * s⁻¹) * s⁻¹ = (s * s) * y * (s * s)⁻¹ := by group

theorem gp7 {Q : Type} [Group Q] (s a b : Q) : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group

theorem gp8 {Q : Type} [Group Q] (a b : Q) : b = a * (a⁻¹ * b) := by group

theorem units_val_injective : Function.Injective (Units.val : (kl l)ˣ → kl l) := fun _ _ h => Units.ext h

def Bd (ρb : Rep 2 (kl l)) (e : kl l) (s σ x : G) : Finset (kl l)ˣ :=
  (bad (ρb (x * σ * x⁻¹)).val.charpoly (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly e).preimage Units.val (units_val_injective.injOn)

theorem bd_card (ρb : Rep 2 (kl l)) (e : kl l) (s σ x : G) : (Bd ρb e s σ x).card ≤ 16 :=
  (Finset.card_le_card_of_injOn Units.val (fun a ha => Finset.mem_preimage.1 ha) (units_val_injective.injOn)).trans
    (bad_card (by rw [Matrix.charpoly_natDegree_eq_dim]; simp) (by rw [Matrix.charpoly_natDegree_eq_dim]; simp) e)

theorem bd_left {ρb : Rep 2 (kl l)} {H : Subgroup G} (hom : IsHom H ρb) {s σ : G} (hσ : AllConjugatesMem H σ)
    (hsH : ∀ a ∈ H, s * a * s⁻¹ ∈ H) (e : kl l) {a : G} (ha : a ∈ H) (x : G) : Bd ρb e s σ (a * x) = Bd ρb e s σ x := by
  have c1 : (ρb (a * x * σ * (a * x)⁻¹)).val.charpoly = (ρb (x * σ * x⁻¹)).val.charpoly := by
    rw [gp1 a x σ]
    exact charpoly_conj_eq₂ hom ha (hσ x)
  have c2 : (ρb (s * (a * x * σ * (a * x)⁻¹) * s⁻¹)).val.charpoly = (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly := by
    rw [gp1 a x σ, gp2 s a (x * σ * x⁻¹)]
    exact charpoly_conj_eq₂ hom (hsH _ ha) (hsH _ (hσ x))
  unfold Bd
  simp only [c1, c2]

theorem ex_cover {H : Subgroup G} (hH : IsOpen (H : Set G)) : ∃ A : Finset G, ∀ x, ∃ a ∈ A, x * a⁻¹ ∈ H := by
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen _ hH
  let _ := Fintype.ofFinite (G ⧸ H)
  refine ⟨Finset.univ.image fun c : G ⧸ H => (Quotient.out c)⁻¹, fun x =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ((x⁻¹ : G) : G ⧸ H)), ?_⟩⟩
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((x⁻¹ : G) : G ⧸ H)).symm
  simpa using this

theorem exists_prime_mem_asIdeal₃ (v : Pl F) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨P, hP', e⟩ := WeilDeligneTheory.exists_over F v
  have := hP'
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  exact ⟨p, hp, e ▸ (nat_mem_under F P p).2 hpP⟩

theorem frob_vals {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)} {θ : RC F (OE E')}
    {R : Finset (Pl F)} (hP : PieceHypotheses ι ρb c w₀ X) (hb : Base c X θ R) {Θ : G → c.T.Rˣ}
    (t1 : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = (twistedRayClassChar c θ).loc w (TameTaylorWilesSystems.rc w P g)) {s : G}
    (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {w : Pl F} {P : Ideal Zb} {φ : G} (o : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ)
    (hT : w ∉ D.B ∪ X ∪ R) (hne : cP (E := F) w ≠ w) :
    c.eta θ w (D.ϖ w) = Θ φ⁻¹ ∧ c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = Θ (s * φ⁻¹ * s⁻¹) ∧
      Rsd c.T (c.ev (D.t w)) (ρb φ⁻¹).val.trace ∧
      Rsd c.T (c.ev (D.t (cP (E := F) w))) (ρb (s * φ⁻¹ * s⁻¹)).val.trace := by
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  have hcj := RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_iff hcm hs hs'
  simp only [Finset.mem_union, not_or] at hT
  obtain ⟨⟨b1, b2⟩, b3⟩ := hT
  have cB : cP (E := F) w ∉ D.B := fun e => b1 (by simpa [conjPlace_conjPlace₇] using hP.ok.cj.1 _ e)
  have cX : cP (E := F) w ∉ X := fun e => b2 (by simpa [conjPlace_conjPlace₇] using hP.xc _ e)
  have cR : cP (E := F) w ∉ R := fun e => b3 (by simpa [conjPlace_conjPlace₇] using (hb.cj _ e).1)
  have sub := hP.ok.sub.2.2
  have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
    have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
    rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
  have f' : IsFrob F (s • P) (s * φ * s⁻¹) := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' fd hcj o.1 hφ
  have ei : (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ := by group
  refine ⟨?_, ?_, hP.pc.res w b1 hne P φ o hφ, ?_⟩
  · rw [← twistedRayClassChar_loc]
    exact eta_frob _ fd t1 o hφ (twistedRayClassChar_unramified (hP.pc.unr w b2 fun e => b1 (sub e)) (hb.unr w b3)) _ (hP.ok.unif w)
  · rw [← twistedRayClassChar_loc, ← ei]
    exact eta_frob _ fd t1 o' f' (twistedRayClassChar_unramified (hP.pc.unr _ cX fun e => cB (sub e)) (hb.unr _ cR)) _ (hP.ok.unif _)
  · rw [← ei]
    exact hP.pc.res _ cB (by rw [conjPlace_conjPlace₇]; exact hne.symm) _ _ o' f'

def eF (E : Cf l) (g : G) : kl l := rs E (PolarisedDeformation.integralCyclotomicChar E g)

theorem eF_map_mul (a b : G) : eF E (a * b) = eF E a * eF E b := by
  unfold eF
  rw [PolarisedDeformation.df3.integralCyclotomicChar_mul, map_mul]

theorem eF_conj_eq (a b : G) : eF E (a * b * a⁻¹) = eF E b := by
  have : PolarisedDeformation.integralCyclotomicChar E (a * b * a⁻¹) = PolarisedDeformation.integralCyclotomicChar E b := Subtype.ext (PolarisedDeformation.quotientKrullDim.eps_conj a b)
  unfold eF
  rw [this]

theorem eF_eq_one_of_mem_gal_cyc {u : G} (h : u ∈ Gal (AutomorphyLiftingStatement.cyc l)) : eF E u = 1 := by
  unfold eF
  rw [PolarisedDeformation.df4.rs_epsO_eq_modCyclotomicCharacter, modCyclotomicCharacter_one h]
  simp

theorem eF_eq_qq_of_isFrob {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob F P φ) :
    eF E φ = (GaloisComparison.qq F P : kl l) := by
  have : PolarisedDeformation.integralCyclotomicChar E φ = (GaloisComparison.qq F P : OE E) := Subtype.ext (by
    show eps l φ = _
    rw [LocalLiftingRing.B.eps_frob hP hl hφ]
    simp)
  unfold eF
  rw [this, map_natCast]

end LocalGlobalTorsion.GenericElementSelection
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace LocalGlobalTorsion.GenericElementSelection
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem auxCharacter_one : eF E 1 = 1 := by
  unfold eF
  rw [PolarisedDeformation.df3.integralCyclotomicChar_one, map_one]

theorem gen_at {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)} {θ : RC F (OE E')}
    {R : Finset (Pl F)} (hP : PieceHypotheses ι ρb c w₀ X) (hb : Base c X θ R) {Θ : G → c.T.Rˣ}
    (t1 : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = (twistedRayClassChar c θ).loc w (TameTaylorWilesSystems.rc w P g)) {s : G}
    (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {σ g x φ : G} {N N₁ N₃ : Fld} {w : Pl F} {P : Ideal Zb} {q : ℕ}
    (hσ : ∀ x : G, x * σ * x⁻¹ ∈ Gal F) (he : eF E σ ^ 12 ≠ 1)
    (hgen : ∀ (x s : G) (α β α' β' : kl l), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F →
      (ρb (x * σ * x⁻¹)).val.charpoly = (Polynomial.X - C α) * (Polynomial.X - C β) →
      (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (Polynomial.X - C α') * (Polynomial.X - C β') → α ≠ eF E σ * β ∧
        α * α' ≠ eF E σ ^ 2 * (β * β') ∧ α * α' ≠ eF E σ ^ 4 * (β * β'))
    (hgK : ∀ y, y * (σ⁻¹ * g) * y⁻¹ ∈ ResidualCyclotomicKernel E hP.res.ovr.1)
    (hgv : val (fB c.T Θ) s g x ∉ Bd ρb (eF E σ)⁻¹ s σ x) (hu : (x * g * x⁻¹)⁻¹ * φ⁻¹ ∈ Gal N)
    (hn : ∀ x, ∀ h ∈ Gal N, x * h * x⁻¹ ∈ Gal N) (hN1 : Gal N ≤ Gal N₁) (hN3 : Gal N ≤ Gal N₃)
    (hNc : Gal N ≤ Gal (AutomorphyLiftingStatement.cyc l)) (l1 : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal N₁ → Θ (g * u) = Θ g)
    (l3 : ∀ u ∈ Gal F, u ∈ Gal N₃ → ρb u = 1) (o : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) (hT : w ∉ D.B ∪ X ∪ R)
    (hne : cP (E := F) w ≠ w) (hq : GaloisComparison.qq F P = q) (hqw : qw w = q) (hl : (l : Zb) ∉ P) :
    ∃ α : Fin 4 → kl l, IsGenericQuadruple (q : kl l) α ∧
      ∀ i, Rsd c.T ((c.P4 θ w).coeff i) ((∏ j, (Polynomial.X - C (α j))).coeff i) := by
  have hcm := hP.res.bs.2.2
  have hsH : ∀ a ∈ Gal F, s * a * s⁻¹ ∈ Gal F := fun a ha => RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_mem hcm hs hs' ha
  have hom := hP.res.ovr.1
  obtain ⟨E1, E2, R1, R2⟩ := frob_vals hP hb t1 hs hs' o hφ hT hne
  have hm := hgK x
  have hm' : s * (x * (σ⁻¹ * g) * x⁻¹) * s⁻¹ ∈ ResidualCyclotomicKernel E hP.res.ovr.1 := gp3 s x (σ⁻¹ * g) ▸ hgK (s * x)
  have hG := gp4 x σ g
  have hY := hσ x
  have hG₀ : x * g * x⁻¹ ∈ Gal F := hG ▸ mul_mem hY hm.1
  have hφi : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hsY := hsH _ hY
  have hsG := hsH _ hG₀
  have hsφ := hsH _ hφi
  have hu' : (s * (x * g * x⁻¹) * s⁻¹)⁻¹ * (s * φ⁻¹ * s⁻¹) ∈ Gal N := gp5 s _ _ ▸ hn s _ hu
  have T1 : Θ φ⁻¹ = Θ (x * g * x⁻¹) := lc_eq l1 hG₀ hφi (hN1 hu)
  have T2 : Θ (s * φ⁻¹ * s⁻¹) = Θ (s * (x * g * x⁻¹) * s⁻¹) := lc_eq l1 hsG hsφ (hN1 hu')
  have l3' : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal N₃ → ρb (g * u) = ρb g := fun g hg u hu hN => by
    rw [hom g hg u hu, l3 u hu hN, mul_one]
  have P1 : ρb φ⁻¹ = ρb (x * σ * x⁻¹) := (lc_eq l3' hG₀ hφi (hN3 hu)).trans (by
    rw [hG, hom _ hY _ hm.1, hm.2.1, mul_one])
  have P2 : ρb (s * φ⁻¹ * s⁻¹) = ρb (s * (x * σ * x⁻¹) * s⁻¹) := (lc_eq l3' hsG hsφ (hN3 hu')).trans (by
    rw [hG, gp7, hom _ hsY _ hm'.1, hm'.2.1, mul_one])
  have q1 : eF E φ⁻¹ = eF E σ := by
    rw [gp8 (x * g * x⁻¹) φ⁻¹, eF_map_mul, eF_eq_one_of_mem_gal_cyc (hNc hu), mul_one, hG, eF_map_mul, eF_conj_eq]
    exact (congrArg _ hm.2.2).trans (mul_one _)
  have q2 : eF E (s * φ⁻¹ * s⁻¹) = eF E σ := (eF_conj_eq _ _).trans q1
  have hqe : (q : kl l) * eF E σ = 1 := by
    rw [← hq, ← eF_eq_qq_of_isFrob o.1 hl hφ, ← q1, ← eF_map_mul, mul_inv_cancel, auxCharacter_one]
  have d1 : eF E σ * (ρb φ⁻¹).val.det = 1 := q1 ▸ hP.res.det φ⁻¹ hφi
  have d2 : eF E σ * (ρb (s * φ⁻¹ * s⁻¹)).val.det = 1 := q2 ▸ hP.res.det _ hsφ
  have einv : (q : kl l) = (eF E σ)⁻¹ := eq_inv_of_mul_eq_one_left hqe
  have hu0 : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) ≠ 0 := (Units.map (LocalLiftingRing.A.rr c.T).toMonoidHom (c.eta θ w (D.ϖ w))).ne_zero
  have huv : LocalLiftingRing.A.rr c.T (c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) : c.T.Rˣ) *
      LocalLiftingRing.A.rr c.T ((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ev : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) * LocalLiftingRing.A.rr c.T (c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) : c.T.Rˣ) =
      ((val (fB c.T Θ) s g x : (kl l)ˣ) : kl l) := by
    simp only [val, fB, Units.val_mul, Units.coe_map, E1, E2, T1, T2]
    rfl
  have hbad : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) * LocalLiftingRing.A.rr c.T (c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) : c.T.Rˣ) ∉
      bad (ρb φ⁻¹).val.charpoly (ρb (s * φ⁻¹ * s⁻¹)).val.charpoly (q : kl l) := by
    have h := hgv
    unfold Bd at h
    rw [Finset.mem_preimage] at h
    rw [ev, P1, P2, einv]
    exact h
  obtain ⟨a, b, a', b', t₁, t₂, hab, hab', gn⟩ := gen_place (e := eF E σ) (q := (q : kl l)) he hqe
    (by linear_combination (q : kl l) * d1 - (ρb φ⁻¹).val.det * hqe)
    (by linear_combination (q : kl l) * d2 - (ρb (s * φ⁻¹ * s⁻¹)).val.det * hqe)
    (fun a b a' b' c1 c2 => hgen x s a b a' b' hs hs' (by rw [← P1]; exact c1) (by rw [← P2]; exact c2))
    (fun a b a' b' c1 c2 => (hgen (s * x) s a' b' a b hs hs' (by rw [gp1 s x σ, ← P2]; exact c2)
      (by rw [gp1 s x σ, gp6, charpoly_conj_eq₂ hom (hcm.two s hs s hs hs' hs') hY, ← P1]; exact c1)).1)
    hu0 huv hbad
  exact ⟨_, gn, fun i => p4_res c θ w (t₁ ▸ R1) (t₂ ▸ R2) rfl rfl (congrArg _ hqw) hab hab' i⟩

end LocalGlobalTorsion.GenericElementSelection

namespace LocalGlobalTorsion.AdmissibleCharacterExistence
open LocalGlobalTorsion.GenericElementSelection
theorem genEx_holds : GenEx := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R hP hb htw Bs
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨s, hs, hs'⟩ : ∃ s, s ∈ Gal (PolarisedDeformation.kp F) ∧ s ∉ Gal F := by
    obtain ⟨c₀, hc₀⟩ := PolarisedDeformation.mh1.exists_conj
    exact ⟨c₀, PolarisedDeformation.kb.conj_mem hc₀, hcm.cx c₀ hc₀⟩
  obtain ⟨Θ, a1, ⟨N₁, f1, l1⟩, t1⟩ := LocalGlobalTorsion.T.cft_holds F c.T.R (twistedRayClassChar c θ) hP.pc.fin
  have hom := hP.res.ovr.1
  obtain ⟨N₃, f3, l3⟩ := hP.res.ovr.2.1
  obtain ⟨σ, hσ, he, hgen⟩ := hP.res.gen
  obtain ⟨τ, hsel⟩ := exists_sel_normalCore hP hb htw a1 t1 hs hs'
  obtain ⟨A, hA⟩ := ex_cover (isOpen_Gal F)
  obtain ⟨g, hgK, hgv⟩ := hsel.choose (σ := σ) hσ (Bd ρb (eF E σ)⁻¹ s σ) (bd_card ρb _ s σ)
    (fun a ha x => bd_left hom hσ hsel.sH _ ha x) A hA
  have hgc : AllConjugatesMem (Gal F) g := by
    have := AllConjugatesMem.mul (H := Gal F) hσ (hsel.cn hgK)
    rwa [mul_inv_cancel_left] at this
  have := f1
  have := f3
  have := fd_cyc (n := l) (Fact.out : l.Prime).pos
  obtain ⟨N, fdN, hle, hnorm⟩ := exists_normal (F ⊔ N₁ ⊔ N₃ ⊔ AutomorphyLiftingStatement.cyc l)
  have hNF : Gal N ≤ Gal F := Gal_anti (le_trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) hle)
  have hN1 : Gal N ≤ Gal N₁ := Gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans le_sup_left)) hle)
  have hN3 : Gal N ≤ Gal N₃ := Gal_anti (le_trans (le_sup_right.trans le_sup_left) hle)
  have hNc : Gal N ≤ Gal (AutomorphyLiftingStatement.cyc l) := Gal_anti (le_trans le_sup_right hle)
  choose pf pf1 pf2 using exists_prime_mem_asIdeal₃ (F := F)
  obtain ⟨q, hq, hqB, hall⟩ := cheb_g fdN hNF hnorm hgc (Bs.filter Nat.Prime ∪ {l} ∪ (D.B ∪ X ∪ R).image pf) (fun p hp => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with (h | rfl) | ⟨v, -, rfl⟩
    · exact h.2
    · exact Fact.out
    · exact pf1 v)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, not_or, not_and] at hqB
  obtain ⟨⟨hq1, hql⟩, hq3⟩ := hqB
  refine ⟨q, hq, fun h => hq1 h hq, fun P hP hqP => (hall P hP hqP).1, fun w hw => ?_⟩
  obtain ⟨P, hPm, eP⟩ := WeilDeligneTheory.exists_over F w
  have o : TameTaylorWilesSystems.Ov w P := ⟨hPm, eP⟩
  have hqP : (q : Zb) ∈ P := (nat_mem_under F P q).1 (eP ▸ hw)
  obtain ⟨hD, hqq, x, φ, hφ, hu⟩ := hall P hPm hqP
  have hT : w ∉ D.B ∪ X ∪ R := fun h => by
    have e : pf w = q := by
      by_contra ne
      exact false_of_distinct_primes_mem w.isPrime.ne_top (pf1 w) hq ne (pf2 w) hw
    simp only [Finset.mem_union] at h
    exact hq3 ⟨w, h, e⟩
  have hl : (l : Zb) ∉ P := fun h => false_of_distinct_primes_mem hPm.ne_top hq (Fact.out : l.Prime) hql hqP h
  have hne : cP (E := F) w ≠ w := fun e => by
    have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
      have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
      rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
    rw [e] at o'
    obtain ⟨h, hh, eh⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o o'
    have hd : h⁻¹ * s ∈ Dec P := MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, eh, inv_smul_smul])
    exact hs' (by simpa using mul_mem hh (hD hd))
  refine ⟨hT, gen_at hP hb t1 hs hs' hσ he hgen (fun y => hgK y) (hgv x) hu hnorm hN1 hN3 hNc l1
    (fun u hu hN => l3 u hu hN) o hφ hT hne hqq ((TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ o).symm.trans hqq) hl⟩
end LocalGlobalTorsion.AdmissibleCharacterExistence
end
end

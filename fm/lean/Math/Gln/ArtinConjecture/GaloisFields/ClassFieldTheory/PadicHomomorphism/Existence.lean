import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.PadicCharacter
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

def PadicHomExtendByZero (θ : Gal K →* Multiplicative ℤ_[p]) (x : G) : ℚ_[p] := if hx : x ∈ Gal K then padicCharacterValue (θ ⟨x, hx⟩) else 0

lemma Th_of (θ : Gal K →* Multiplicative ℤ_[p]) (x : Gal K) : PadicHomExtendByZero θ x.1 = padicCharacterValue (θ x) := by
  simp only [PadicHomExtendByZero, dif_pos x.2]

lemma Th_mul (θ : Gal K →* Multiplicative ℤ_[p]) {x y : G} (hx : x ∈ Gal K) (hy : y ∈ Gal K) :
    PadicHomExtendByZero θ (x * y) = PadicHomExtendByZero θ x + PadicHomExtendByZero θ y := by
  have e1 : PadicHomExtendByZero θ x = padicCharacterValue (θ ⟨x, hx⟩) := Th_of θ ⟨x, hx⟩
  have e2 : PadicHomExtendByZero θ y = padicCharacterValue (θ ⟨y, hy⟩) := Th_of θ ⟨y, hy⟩
  have e3 : PadicHomExtendByZero θ (x * y) = padicCharacterValue (θ (⟨x, hx⟩ * ⟨y, hy⟩)) := Th_of θ (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [e1, e2, e3, map_mul, padicValue_mul]

lemma Th_one (θ : Gal K →* Multiplicative ℤ_[p]) : PadicHomExtendByZero θ 1 = 0 := by
  have e : PadicHomExtendByZero θ 1 = padicCharacterValue (θ 1) := Th_of θ 1
  rw [e, map_one]
  simp [padicCharacterValue]

lemma Th_conj (θ : Gal K →* Multiplicative ℤ_[p]) {k h : G} (hk : k ∈ Gal K) (hh : h ∈ Gal K) :
    PadicHomExtendByZero θ (k * h * k⁻¹) = PadicHomExtendByZero θ h := by
  have i1 : PadicHomExtendByZero θ (k * k⁻¹) = PadicHomExtendByZero θ k + PadicHomExtendByZero θ k⁻¹ := Th_mul θ hk (inv_mem hk)
  rw [mul_inv_cancel, Th_one] at i1
  rw [Th_mul θ (mul_mem hk hh) (inv_mem hk), Th_mul θ hk hh]
  linear_combination -i1

lemma acts_one : Acts (1 : G) (RingEquiv.refl K) := fun x => rfl

lemma Th_eq (θ : Gal K →* Multiplicative ℤ_[p]) {a b : G} {s t : K ≃+* K} (ha : Acts a s) (hb : Acts b t)
    (e : ∀ z, s z = t z) {h : G} (hh : h ∈ Gal K) : PadicHomExtendByZero θ (a * h * a⁻¹) = PadicHomExtendByZero θ (b * h * b⁻¹) := by
  have hb' : Acts b s := fun z => by rw [e]; exact hb z
  have hk := ha.inv_mul hb'
  have eb : b * h * b⁻¹ = (a * (a⁻¹ * b) * a⁻¹) * (a * h * a⁻¹) * (a * (a⁻¹ * b) * a⁻¹)⁻¹ := by group
  rw [eb, Th_conj θ (ha.conj hk) (ha.conj hh)]

lemma Th_conj_mul (θ : Gal K →* Multiplicative ℤ_[p]) {a : G} {s : K ≃+* K} (ha : Acts a s) {x y : G}
    (hx : x ∈ Gal K) (hy : y ∈ Gal K) : PadicHomExtendByZero θ (a * (x * y) * a⁻¹) = PadicHomExtendByZero θ (a * x * a⁻¹) + PadicHomExtendByZero θ (a * y * a⁻¹) := by
  rw [show a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by group, Th_mul θ (ha.conj hx) (ha.conj hy)]

lemma Th_contOn (θ : Gal K →* Multiplicative ℤ_[p]) (hθ : Continuous θ) {a : G} {s : K ≃+* K} (ha : Acts a s) :
    ContinuousOn (fun x => PadicHomExtendByZero θ (a * x * a⁻¹)) (Gal K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : Set.domRestrict (Gal K : Set G) (fun x => PadicHomExtendByZero θ (a * x * a⁻¹)) =
      fun x : Gal K => padicCharacterValue (θ ⟨a * x.1 * a⁻¹, ha.conj x.2⟩) := funext fun x => Th_of θ ⟨_, ha.conj x.2⟩
  rw [e]
  exact continuous_padicValue.comp (hθ.comp (Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _))

end ArtinGaloisProofs.PadicHomomorphismExistence

open ArtinGaloisProofs.PadicHomomorphismExistence in
theorem ArtinGalois.AutomorphyLiftingGlobalData.l_abs_holds : ArtinGalois.AutomorphyLiftingGlobalData.L_abs := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.L_abs ArtinGalois.AutomorphyLiftingGlobalData.LamAbs
  intro hU p _ K _ c c' σ τ hσ hτ h4
  have hc : Acts c σ := hσ
  have hc' : Acts c' τ := hτ
  have hcc := hc.mul hc'
  obtain ⟨θ, hθc, g, A, hA, e0, e1, e2, e3⟩ := exists_theta (p := p) hc hc' h4 hU
  have T1 : ContinuousOn (fun x => PadicHomExtendByZero θ x) (Gal K) := by
    have := Th_contOn θ hθc acts_one
    simpa using this
  refine ⟨fun x => PadicHomExtendByZero θ x - PadicHomExtendByZero θ (c * x * c⁻¹) + PadicHomExtendByZero θ (c' * x * c'⁻¹) - PadicHomExtendByZero θ ((c * c') * x * (c * c')⁻¹),
    fun x hx y hy => ?_, ?_, fun h hh => ?_, fun h hh => ?_, g.1, g.2, ?_⟩
  · simp only
    rw [Th_mul θ hx hy, Th_conj_mul θ hc hx hy, Th_conj_mul θ hc' hx hy, Th_conj_mul θ hcc hx hy]
    ring
  · exact ((T1.sub (Th_contOn θ hθc hc)).add (Th_contOn θ hθc hc')).sub (Th_contOn θ hθc hcc)
  · have r2 : PadicHomExtendByZero θ (c * (c * h * c⁻¹) * c⁻¹) = PadicHomExtendByZero θ h := by
      rw [show c * (c * h * c⁻¹) * c⁻¹ = (c * c) * h * (c * c)⁻¹ by group,
        Th_eq θ (hc.mul hc) acts_one (fun z => by simp [h4.s2]) hh]
      simp
    have r3 : PadicHomExtendByZero θ (c' * (c * h * c⁻¹) * c'⁻¹) = PadicHomExtendByZero θ ((c * c') * h * (c * c')⁻¹) := by
      rw [show c' * (c * h * c⁻¹) * c'⁻¹ = (c' * c) * h * (c' * c)⁻¹ by group]
      exact Th_eq θ (hc'.mul hc) hcc (fun z => by simp [h4.cm]) hh
    have r4 : PadicHomExtendByZero θ ((c * c') * (c * h * c⁻¹) * (c * c')⁻¹) = PadicHomExtendByZero θ (c' * h * c'⁻¹) := by
      rw [show (c * c') * (c * h * c⁻¹) * (c * c')⁻¹ = (c * c' * c) * h * (c * c' * c)⁻¹ by group]
      exact Th_eq θ (hcc.mul hc) hc' (fun z => by simp [← h4.cm, h4.s2]) hh
    simp only
    rw [r2, r3, r4]
    ring
  · have s2 : PadicHomExtendByZero θ (c * (c' * h * c'⁻¹) * c⁻¹) = PadicHomExtendByZero θ ((c * c') * h * (c * c')⁻¹) := by
      rw [show c * (c' * h * c'⁻¹) * c⁻¹ = (c * c') * h * (c * c')⁻¹ by group]
    have s3 : PadicHomExtendByZero θ (c' * (c' * h * c'⁻¹) * c'⁻¹) = PadicHomExtendByZero θ h := by
      rw [show c' * (c' * h * c'⁻¹) * c'⁻¹ = (c' * c') * h * (c' * c')⁻¹ by group,
        Th_eq θ (hc'.mul hc') acts_one (fun z => by simp [h4.t2]) hh]
      simp
    have s4 : PadicHomExtendByZero θ ((c * c') * (c' * h * c'⁻¹) * (c * c')⁻¹) = PadicHomExtendByZero θ (c * h * c⁻¹) := by
      rw [show (c * c') * (c' * h * c'⁻¹) * (c * c')⁻¹ = (c * c' * c') * h * (c * c' * c')⁻¹ by group]
      exact Th_eq θ (hcc.mul hc') hc (fun z => by simp [h4.t2]) hh
    simp only
    rw [s2, s3, s4]
    ring
  · have f0 : PadicHomExtendByZero θ g.1 = A := (Th_of θ g).trans e0
    have f1 : PadicHomExtendByZero θ (c * g.1 * c⁻¹) = -A := (Th_of θ ⟨_, hc.conj g.2⟩).trans (e1 _ rfl)
    have f2 : PadicHomExtendByZero θ (c' * g.1 * c'⁻¹) = A := (Th_of θ ⟨_, hc'.conj g.2⟩).trans (e2 _ rfl)
    have f3 : PadicHomExtendByZero θ ((c * c') * g.1 * (c * c')⁻¹) = -A := (Th_of θ ⟨_, hcc.conj g.2⟩).trans (e3 _ rfl)
    simp only
    rw [f0, f1, f2, f3]
    intro h0
    apply hA
    linear_combination h0 / 4

import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.LocalFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.UnipotentProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1 uni_jFin sup_jFin dif_iff)
open GeneralLinearForms.Proofs₂.EisensteinShintaniFormula (diagonal_const_one base_one)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (ev_add)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (uni_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def pc (u : Pl k) (c : k) (y : GL (Fin n) (u.adicCompletion k)) : ℂ := psi (algebraMap k _ c * ev u (sup 0 y))

theorem unipotentCharacter_mul₇ (hm : St_mat) (hp : St_psi) (u : Pl k) (c : k) {y y' : GL (Fin n) (u.adicCompletion k)} (h : Uni y) (h' : Uni y') :
    pc u c (y * y') = pc u c y * pc u c y' := by
  unfold pc
  rw [(hm _ n).sup 0 y y' h h', ev_add, mul_add, (hp k).1]

theorem uni_inv (hm : St_mat) {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) : Uni y⁻¹ := by
  have z := (hm R n).z0
  rw [(z _).2.1] at h ⊢
  exact ((hm R n).zs 0).2.2 y h

theorem uni_one (hm : St_mat) {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := by
  rw [((hm R n).z0 _).2.1]
  exact ((hm R n).zs 0).1

theorem unipotentCharacter_eq_one_of_mem_KO (hb : St_bas) (hd : St_dif) (hm : St_mat) {u : Pl k} {c : k} {S : Set (Pl k)} (hU : IsUnramifiedCharacterOff c S) (hu : u ∉ S)
    {x : GL (Fin n) (u.adicCompletion k)} (hx : x ∈ KO u n) : pc u c x = 1 := by
  have hU' : IsUnramifiedCharacterOff c ({u}ᶜ : Set (Pl k)) := ⟨hU.1, fun D hD w hw => by
    have e : w = u := by simpa using hw
    subst e; exact hU.2 D hD _ hu⟩
  have le : ‖sup 0 x‖ ≤ 1 := by
    obtain ⟨x0, rfl⟩ := hx
    rw [(((hm _ n).map _ (u.adicCompletionIntegers k).subtype).2.2.2 x0).2.1 0]
    exact (((hb k).nrm u _).1).2 (Subtype.property _)
  have := (dif_iff hb hd hU' 1).2 (by simp) _ le
  rwa [one_mul] at this

theorem wd (hb : St_bas) (hp : St_psi) (hd : St_dif) (hm : St_mat) {u : Pl k} {c : k} {S : Set (Pl k)} (hU : IsUnramifiedCharacterOff c S) (hu : u ∉ S)
    {y y' x x' : GL (Fin n) (u.adicCompletion k)} (hy : Uni y) (hy' : Uni y') (hx : x ∈ KO u n) (hx' : x' ∈ KO u n) (e : y * x = y' * x') :
    pc u c y = pc u c y' := by
  have e1 : y'⁻¹ * y = x' * x⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_assoc, mul_inv_cancel, mul_one]
  have e2 : y = y' * (y'⁻¹ * y) := by group
  have k1 : y'⁻¹ * y ∈ KO u n := by rw [e1]; exact (KO u n).mul_mem hx' ((KO u n).inv_mem hx)
  rw [e2, unipotentCharacter_mul₇ hm hp u c hy' (uni_mul hm (uni_inv hm hy') hy), unipotentCharacter_eq_one_of_mem_KO hb hd hm hU hu k1, mul_one]

def W0 (u : Pl k) (c : k) (g : GL (Fin n) (u.adicCompletion k)) : ℂ :=
  if h : ∃ y x, Uni y ∧ x ∈ KO u n ∧ g = y * x then pc u c h.choose else 0

theorem W0_eq (hb : St_bas) (hp : St_psi) (hd : St_dif) (hm : St_mat) {u : Pl k} {c : k} {S : Set (Pl k)} (hU : IsUnramifiedCharacterOff c S) (hu : u ∉ S)
    {y x : GL (Fin n) (u.adicCompletion k)} (hy : Uni y) (hx : x ∈ KO u n) : W0 u c (y * x) = pc u c y := by
  have h : ∃ y' x', Uni y' ∧ x' ∈ KO u n ∧ y * x = y' * x' := ⟨y, x, hy, hx, rfl⟩
  rw [W0, dif_pos h]
  obtain ⟨x', h1, h2, h3⟩ := h.choose_spec
  exact (wd hb hp hd hm hU hu hy h1 hx h2 h3).symm

theorem W0_props (hb : St_bas) (hp : St_psi) (hd : St_dif) (hm : St_mat) {u : Pl k} {c : k} {S : Set (Pl k)} (hU : IsUnramifiedCharacterOff c S) (hu : u ∉ S) :
    GeneralLinearForms.GammaMultiplicativity.IsLocalWhittakerType u c (W0 (n := n) u c) ∧ GeneralLinearForms.GammaMultiplicativity.Sph u (W0 (n := n) u c) ∧ W0 (n := n) u c 1 = 1 := by
  refine ⟨fun y g hy => ?_, fun x hx g => ?_, ?_⟩
  · by_cases h : ∃ y0 x0, Uni y0 ∧ x0 ∈ KO u n ∧ g = y0 * x0
    · obtain ⟨y0, x0, h1, h2, rfl⟩ := h
      rw [← mul_assoc, W0_eq hb hp hd hm hU hu (uni_mul hm hy h1) h2, W0_eq hb hp hd hm hU hu h1 h2, unipotentCharacter_mul₇ hm hp u c hy h1]
      rfl
    · have h' : ¬ ∃ y0 x0, Uni y0 ∧ x0 ∈ KO u n ∧ y * g = y0 * x0 := fun ⟨y0, x0, h1, h2, e⟩ =>
        h ⟨y⁻¹ * y0, x0, uni_mul hm (uni_inv hm hy) h1, h2, by rw [mul_assoc, ← e, inv_mul_cancel_left]⟩
      rw [W0, W0, dif_neg h, dif_neg h', mul_zero]
  · by_cases h : ∃ y0 x0, Uni y0 ∧ x0 ∈ KO u n ∧ g = y0 * x0
    · obtain ⟨y0, x0, h1, h2, rfl⟩ := h
      rw [mul_assoc, W0_eq hb hp hd hm hU hu h1 ((KO u n).mul_mem h2 hx), W0_eq hb hp hd hm hU hu h1 h2]
    · have h' : ¬ ∃ y0 x0, Uni y0 ∧ x0 ∈ KO u n ∧ g * x = y0 * x0 := fun ⟨y0, x0, h1, h2, e⟩ =>
        h ⟨y0, x0 * x⁻¹, h1, (KO u n).mul_mem h2 ((KO u n).inv_mem hx), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
      rw [W0, W0, dif_neg h, dif_neg h']
  · have := W0_eq (n := n) hb hp hd hm hU hu (uni_one hm) (KO u n).one_mem
    rw [mul_one] at this
    rw [this, unipotentCharacter_eq_one_of_mem_KO hb hd hm hU hu (KO u n).one_mem]

end GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.CuspForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PartialLFunctionProducts
noncomputable section
namespace ArtinSoluble.L.Fam
open Z (Form)
open Polynomial Pointwise
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {k l : GQ → ℤ}
  {π π₁ : Form} {S : Set QPlace} {t : Bool} {per : ℤ → ℂ_[p]}

theorem HasWt.isChar (h : HasWt B G χ k) : Z.IsChar G Set.univ χ := h.elim fun _ a => a.1 ▸ a.2.1.char
theorem HasWt.congr (h : HasWt B G χ k) (e : Set.EqOn ψ χ G) : HasWt B G ψ k := C.IsAlg.congr (B := B.toZ) h e.symm

section
variable (hG : G ≤ B.E)
include hG
theorem HasWt.unique (h : HasWt B G χ k) (h' : HasWt B G χ l) : k = l := C.IsAlg.unique (B := B.toZ) h h'
theorem HasWt.mul (h : HasWt B G χ k) (h' : HasWt B G ψ l) : HasWt B G (χ * ψ) (k + l) := C.IsAlg.mul (B := B.toZ) h h'
theorem HasWt.zpow (h : HasWt B G χ k) (n : ℤ) : HasWt B G (χ ^ n) (n • k) := C.IsAlg.zpow (B := B.toZ) h n
theorem HasWt.res (h : HasWt B G χ k) (le : G₁ ≤ G) (o : IsOpen (G₁ : Set GQ)) : HasWt B G₁ χ k := C.IsAlg.res (B := B.toZ) h le o
theorem HasWt.conj (h : HasWt B G χ k) (a : GQ) (e : ∀ g, g ∈ G₁ ↔ a * g * a⁻¹ ∈ G) :
    HasWt B G₁ (fun g => χ (a * g * a⁻¹)) fun g => k (g * a⁻¹) := by
  obtain ⟨o, ν, c, w, q⟩ := (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).1 h
  have ct := IsTopologicalGroup.continuous_conj a
  refine (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).2 ⟨(Set.ext e : ↑G₁ = (a * · * a⁻¹) ⁻¹' G) ▸ o.preimage ct, fun g => ν (a * g * a⁻¹),
    ⟨c.1.comp ct.continuousOn fun g => (e g).1, by simp [c.2], fun x hx y hy => by rw [← c.3 _ ((e x).1 hx) _ ((e y).1 hy), conj_mul], by simp⟩,
    fun g => ?_, fun g m => q _ ((e g).1 m)⟩
  simpa only [B.toZ.loc_mul_left, inv_inv] using w (g * a⁻¹)
theorem hasWt_zero_iff (o : IsOpen (G : Set GQ)) : HasWt B G χ 0 ↔ Z.IsChar G Set.univ χ ∧ ∃ n, 0 < n ∧ ∀ g ∈ G, χ g ^ n = 1 := 
  ⟨fun h => ⟨h.isChar, Z.PartialLFunctionIdentity.finite_of_zero (B := B.toZ) h⟩, fun ⟨c, _, n, e⟩ => C.IsAlg.of_finite (B := B.toZ) o c n e⟩
end

theorem twist_congr (e : Set.EqOn ψ χ π.G) : twist B π ψ = twist B π χ := 
  congrArg (@Classical.epsilon _ ⟨π⟩) (funext fun _ => propext ⟨(Z.PartialLFunctionIdentity.congr · e), (Z.PartialLFunctionIdentity.congr · e.symm)⟩)

theorem Aut.tc (hG : π.G ≤ B.E) : ArtinGalois.Z.IsOverTotallyComplexField π := fun g h =>
  B.imaginary (by simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm (hG h))

theorem Aut.isTwist (h : HasWt B π.G χ k) : π.IsTwist B.ι χ (twist B π χ) :=
  Classical.epsilon_spec ((Z.PadicHeckeCharacter.exists_twist (B := B.toZ) π h).imp fun _ => And.left)

theorem Aut.isType (le : G ≤ B.F₀.fixingSubgroup) : ArtinGalois.Z.IsType G (type B t) := by
  refine ⟨fun g => ?_, fun g m h hh => ?_⟩
  · have : ofAbsGaloisRat p Qb.conj * ofAbsGaloisRat p g ∈ B.E₀ ↔ ofAbsGaloisRat p g ∉ B.E₀ :=
      (Subgroup.mul_mem_iff_of_index_two B.index_E₀).trans (iff_false_left B.complexConjugation_notMem_E₀)
    cases t <;> simp [type, Base.side, this]
  · have : ofAbsGaloisRat p h ∈ B.E₀ := show toAbsoluteGalois p (ofAbsGaloisRat p h) ∈ B.F₀.fixingSubgroup from (toAbsGaloisRat_ofAbsGaloisRat (p := p) h).symm ▸ le hh
    cases t <;> simpa [type, Base.side, mul_mem_cancel_right this] using m

theorem Aut.wt_mul (h : HasWt B G χ k) (g a) (m : a ∈ G) : k (g * a) = k g := by
  obtain ⟨α, rfl, -, w⟩ := h
  simpa [w] using Z.PartialLFunctionIdentity.wt_mul g m

section
variable (hG : π.G ≤ B.E) (h : HasWt B π.G χ k)
include hG h
theorem isTwist_twist : π.IsTwist B.ι χ (twist B π χ) := Aut.isTwist h
theorem twist_twist (h' : HasWt B π.G ψ l) : (twist B π χ).IsTwist B.ι ψ (twist B π (χ * ψ)) := 
  Z.PartialLFunctionIdentity.cancel (Aut.isTwist h) (Aut.isTwist (h.mul hG h')) (h'.imp fun _ a => ⟨a.1, a.2.1⟩)
end

variable (hπ : IsBasic B W π)
include hπ

theorem IsBasic.exists_cc : ∃ ω, IsCC B π ω ∧ HasWt B π.G ω 0 := by
  obtain ⟨α, ω, c, f, a, w⟩ := (Partner.twEx p B.toZ IsIso.out π hπ.le_E).2.2.2.1
  refine ⟨ω, c, α, f, a, fun g => ?_⟩
  rw [w, hπ.wt]
  refine congrArg _ (Finset.sum_involution (fun k _ => -k) (by simp) (fun _ _ _ => by omega) (Finset.forall_mem_image.2 fun j _ => ?_) (by simp))
  have : ((j.rev : ℕ) : ℤ) = 2 * W.b - (j : ℕ) := by have : W.N = 2 * W.b + 1 := rfl; rw [Fin.val_rev]; omega
  exact Finset.mem_image.2 ⟨j.rev, Finset.mem_univ _, by simp only [Basic.wt, this, Basic.top]; push_cast; ring⟩

end ArtinSoluble.L.Fam

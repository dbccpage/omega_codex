import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RieszContinuousBounded
open ArtinGalois.AW ArtinGalois.AW.Places

section bar
variable {B : Places}

theorem place_conj_eq (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split p.1.1
  · rw [show bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ from dif_pos h]; rfl
  · rw [show bar p = p from dif_neg h]

theorem bar_deg (p : B.P) : deg (bar p) = deg p := by
  by_cases h : B.split p.1.1
  · rw [show bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ from dif_pos h]; rfl
  · rw [show bar p = p from dif_neg h]

theorem norm_conj_primePower_eq (p : B.P) : nm (bar p) = nm p := by
  unfold nm; rw [place_conj_eq, bar_deg]

theorem bar_mu (p : B.P) : mu (bar p) = mu p := by
  unfold mu; rw [place_conj_eq, bar_deg]

theorem bar_bar (p : B.P) : bar (bar p) = p := by
  by_cases h : B.split p.1.1
  · have e : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [e]
    have e2 : bar (⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ : B.P) =
        ⟨(p.1.1, !!p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [e2]; apply Subtype.ext; simp
  · have e : bar p = p := dif_neg h
    rw [e, e]

theorem mu_conj (p : B.P) : conj (mu p) = mu p := by
  unfold mu; split_ifs <;> simp

theorem tsum_bar {α : Type} [AddCommMonoid α] [TopologicalSpace α] (f : B.P → α) :
    ∑' p, f (bar p) = ∑' p, f p :=
  Equiv.tsum_eq ((Function.Involutive.toPerm bar (fun p => bar_bar p))) f
end bar

theorem cpow_nat_conj (m : ℕ) (u : ℂ) : (m : ℂ) ^ (-(conj u)) = conj ((m : ℂ) ^ (-u)) := by
  have harg : (m : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  rw [← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_natCast]

theorem asai_shift_conj {B : Base} (c : ℤˣ) (a : B.P → ℂ) (ha : ∀ p, a (bar p) = conj (a p)) (u : ℂ) :
    ArtinGalois.AsaiFamilyMasses.Apm c (sh a (conj u)) = conj (ArtinGalois.AsaiFamilyMasses.Apm c (sh a u)) := by
  set b := sh a u with hbdef
  set b' := sh a (conj u) with hb'def
  have hb : ∀ p, b' (bar p) = conj (b p) := fun p => by
    simp only [hbdef, hb'def, sh, norm_conj_primePower_eq, ha p, map_mul, cpow_nat_conj]
  have hb2 : ∀ p, conj (b (bar p)) = b' p := fun p => by rw [← hb, bar_bar]
  unfold ArtinGalois.AsaiFamilyMasses.Apm
  rw [← Complex.exp_conj]
  congr 1
  have hL : conj (∑' p, mu p * b p / (Real.sqrt (deg p) : ℂ)) = ∑' p, mu p * b' p / (Real.sqrt (deg p) : ℂ) := by
    rw [Complex.conj_tsum]
    rw [← tsum_bar (fun p => mu p * b' p / (Real.sqrt (deg p) : ℂ))]
    congr 1; funext p
    rw [map_div₀, map_mul, mu_conj, Complex.conj_ofReal, hb, bar_mu, bar_deg]
  have hP : conj (pr b b) = pr b' b' := by
    unfold pr
    rw [Complex.conj_tsum]
    rw [← tsum_bar (fun p => b' p * b' (bar p))]
    congr 1; funext p
    rw [map_mul, hb2, bar_bar, ← hb, mul_comm]
  rw [map_add, map_mul, map_div₀, hL, hP, map_ofNat]
  simp
end ArtinGaloisProofs.RieszContinuousBounded

import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
set_option autoImplicit false
namespace ArtinGaloisProofs.FrobeniusFixedPeriods₂
open PadicHodge Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_emb (f : ℕ) : Nonempty (GaloisField p f →+* Fl p) := by
  letI : Algebra (ZMod p) (Fl p) := ZMod.algebra _ _
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p f)
  obtain ⟨x, hx⟩ := fl1.root ((minpoly (ZMod p) pb.gen).map (algebraMap (ZMod p) (Fl p)))
    ((minpoly.monic pb.isIntegral_gen).map _)
    (by rw [natDegree_map]; exact minpoly.natDegree_pos pb.isIntegral_gen)
  exact ⟨(pb.lift x (by rw [aeval_def, eval₂_eq_eval_map]; exact hx)).toRingHom⟩

theorem pow_inj (K : Type) [Field K] [Fintype K] (f : ℕ) (hK : Fintype.card K = p ^ f)
    (u : Kˣ) (hu : orderOf u = Nat.card Kˣ) : Function.Injective (fun i : Fin f => (u : K) ^ p ^ (i : ℕ)) := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  have hc : Nat.card Kˣ = p ^ f - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hK]
  have key : ∀ a b : ℕ, a < b → b < f → (u : K) ^ p ^ a ≠ (u : K) ^ p ^ b := by
    intro a b hab hbf h
    have h1 : u ^ p ^ a = u ^ p ^ b := Units.ext (by simpa using h)
    have hle : p ^ a ≤ p ^ b := Nat.pow_le_pow_right (by omega) hab.le
    have h2 : u ^ (p ^ b - p ^ a) = 1 := by
      have : u ^ p ^ b = u ^ p ^ a * u ^ (p ^ b - p ^ a) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this] at h1
      exact (mul_eq_left.1 h1.symm)
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [hu, hc] at h3
    have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp hab
    have hbf' : p ^ b < p ^ f := Nat.pow_lt_pow_right hp hbf
    have h1a : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    have := Nat.le_of_dvd (by omega) h3
    omega
  intro i j h
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · exact absurd h (key _ _ hij j.2)
  · exact Fin.ext hij
  · exact absurd h.symm (key _ _ hij i.2)

theorem ex_z (f : ℕ) (hf : 0 < f) : ∃ z : Fl p, z ^ p ^ f = z ∧
    IsUnit (Matrix.det (Matrix.vandermonde (fun i : Fin f => (WittVector.teichmuller p z) ^ p ^ (i : ℕ)))) := by
  let K := GaloisField p f
  letI : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p f hf.ne']
  obtain ⟨ι⟩ := ex_emb (p := p) f
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  refine ⟨ι u, ?_, ?_⟩
  · rw [← map_pow, ← hK, FiniteField.pow_card]
  let t : WittVector p K := WittVector.teichmuller p (u : K)
  have h0 : IsUnit (Matrix.det (Matrix.vandermonde (fun i : Fin f => t ^ p ^ (i : ℕ)))) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    have e1 : (Matrix.det (Matrix.vandermonde (fun i : Fin f => t ^ p ^ (i : ℕ)))).coeff 0 =
        WittVector.constantCoeff (Matrix.det (Matrix.vandermonde (fun i : Fin f => t ^ p ^ (i : ℕ)))) := rfl
    rw [e1, RingHom.map_det]
    have e2 : (WittVector.constantCoeff : WittVector p K →+* K).mapMatrix
        (Matrix.vandermonde (fun i : Fin f => t ^ p ^ (i : ℕ))) =
        Matrix.vandermonde (fun i : Fin f => (u : K) ^ p ^ (i : ℕ)) := by
      ext i j
      simp [Matrix.vandermonde_apply, t, map_pow]
    rw [e2]
    exact Matrix.det_vandermonde_ne_zero_iff.2 (pow_inj K f hK u hu)
  have h1 := h0.map (WittVector.map ι)
  rw [RingHom.map_det] at h1
  convert h1 using 2
  ext i j
  simp [Matrix.vandermonde_apply, t, map_pow, WittVector.map_teichmuller]

end
end ArtinGaloisProofs.FrobeniusFixedPeriods₂

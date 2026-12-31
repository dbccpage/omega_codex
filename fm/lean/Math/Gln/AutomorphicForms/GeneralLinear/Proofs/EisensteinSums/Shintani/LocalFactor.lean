import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.FourierWhittakerExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.EntireBoundedOnStrips
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1 uni_jFin)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def sphericalPolynomialValue (P : (Fin n → ℤ) → MvPolynomial (Fin (n + 1)) ℂ) (A : Multiset ℂ) (μ : Fin n → ℤ) : ℂ :=
  MvPolynomial.eval (fun j : Fin (n + 1) => if j.val < n then A.esymm (j.val + 1) else A.prod⁻¹) (P μ)

structure LocalChoiceData₂ (k : Type) [Field k] [NumberField k] (n : ℕ) where
  P : (Fin n → ℤ) → MvPolynomial (Fin (n + 1)) ℂ
  ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ
  lf : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → Fin n → ℤ
  yf : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k)
  xf : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → GL (Fin n) (v.adicCompletion k)

structure LocalChoiceData₂.Ok (X : LocalChoiceData₂ k n) : Prop where
  P : ∀ μ (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ), Pieri a s → s μ = s 0 * sphericalPolynomialValue X.P a μ
  ϖ : ∀ v, Unif v (X.ϖ v)
  dec : ∀ v h, Uni (X.yf v h) ∧ X.xf v h ∈ KO v n ∧ h = X.yf v h * dg (fun j => X.ϖ v ^ X.lf v h j) * X.xf v h

theorem exists_localChoiceData (hU : PieriSolutionUniversalPolynomial) (hi : LocalIwasawaDecomposition₃) (k : Type) [Field k] [NumberField k] (n : ℕ) : ∃ X : LocalChoiceData₂ k n, X.Ok := by
  choose P hP using hU n
  have ux : ∀ v : Pl k, ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := fun v => by
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
    have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
    have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
    exact ⟨Units.mk0 _ ne, h⟩
  choose ϖ hϖ using ux
  have := fun v h => (hi k v n (ϖ v) (hϖ v) h).exists
  choose lf yf xf hd using this
  exact ⟨⟨P, ϖ, lf, yf, xf⟩, ⟨hP, hϖ, hd⟩⟩

def loc (X : LocalChoiceData₂ k n) (c : k) (a b : Sys k) (v : Pl k) (z : ℂ) (h : GL (Fin n) (v.adicCompletion k)) : ℂ :=
  if h ∈ KO v n then 1 else psi (algebraMap k _ c * sup 0 (finitePlaceEmbedding v (X.yf v h) : G k n)) *
    (sphericalPolynomialValue X.P (aZ a b z v) (X.lf v h) / (√(q v) : ℂ) ^ twoRhoPairing (X.lf v h))

theorem entireBoundedOnStrips_sfun (P : (Fin n → ℤ) → MvPolynomial (Fin (n + 1)) ℂ) (μ : Fin n → ℤ) (A : ℂ → Multiset ℂ) (h1 : ∀ i, Nice fun z => (A z).esymm i)
    (h2 : Nice fun z => (A z).prod⁻¹) : Nice fun z => sphericalPolynomialValue P (A z) μ := by
  have := nice_eval (P μ) (fun (j : Fin (n + 1)) (z : ℂ) => if j.val < n then (A z).esymm (j.val + 1) else (A z).prod⁻¹) fun j => by
    by_cases hj : j.val < n
    · simp only [if_pos hj]; exact h1 _
    · simp only [if_neg hj]; exact h2
  exact this

theorem nice_loc (hq : NumberFieldPlaces.St_q1) (X : LocalChoiceData₂ k n) (c : k) (a b : Sys k) (v : Pl k) (h : GL (Fin n) (v.adicCompletion k)) :
    Nice fun z => loc X c a b v z h := by
  have q1 : 1 ≤ q v := by have := (hq k).1 v; linarith
  unfold loc
  split_ifs
  · exact nice_const 1
  · refine (nice_const _).mul ?_
    simp only [div_eq_mul_inv]
    refine Nice.mul ?_ (nice_const _)
    exact entireBoundedOnStrips_sfun X.P _ (fun z => aZ a b z v) (fun i => entireBoundedOnStrips_esymm_az (a v) (b v) q1 i) (entireBoundedOnStrips_inv_prod_az (a v) (b v) q1)

theorem diagonal_const_one {R : Type} [CommRing R] : (dg (fun _ : Fin n => (1 : Rˣ)) : GL (Fin n) R) = 1 := by
  apply Units.ext; simp [dg]

theorem base_one {c : k} {S : Finset (Pl k)} (hU : IsUnramifiedCharacterOff c S) {D : (Ad k)ˣ} (hD : IsDif D) : Base (n := n) c D S fun _ => 1 := by
  intro i
  refine ⟨by simp, fun v _ => by simp, fun _ v hv => ?_⟩
  have : rt (fun _ : Fin n => (1 : (Ad k)ˣ)) i = 1 := by unfold rt; simp
  rw [this, Units.val_one, mul_one]
  exact hU.2 D hD v hv

theorem whittakerCoefficient_mul_maximalCompact [AdeleTopologyProperties k] {c : k} (h1 : CoefficientOperatorProperties k n c) {Φ : G k n → ℂ} {v : Pl k} {A : Multiset ℂ} (sat : Sat v Φ A) {x} (hx : x ∈ KO v n) (g : G k n) :
    co c 0 Φ (g * finitePlaceEmbedding v x) = co c 0 Φ g := by
  rw [← h1.rt 0 Φ (finitePlaceEmbedding v x) g]
  congr 1
  funext u
  exact sat.2.1 x hx u

theorem step [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hC : MirabolicCoefficientProperties) (hf : WhittakerFactorisationAtPlace) {X : LocalChoiceData₂ k n} (hX : X.Ok) {c : k} (h1 : CoefficientOperatorProperties k n c)
    {S : Finset (Pl k)} (hU : IsUnramifiedCharacterOff c S) {D : (Ad k)ˣ} (hD : IsDif D) {a b : Sys k} {z : ℂ} {Φ : G k n → ℂ} (cΦ : Continuous Φ) (iΦ : IsInvariantRationalUnipotentFromRow n Φ)
    {v : Pl k} (hv : v ∉ S) (sat : Sat v Φ (aZ a b z v)) (ne : (aZ a b z v).prod ≠ 0) (h : GL (Fin n) (v.adicCompletion k)) {g : G k n}
    (hg : gv v g = 1) : co c 0 Φ (g * finitePlaceEmbedding v h) = loc X c a b v z h * co c 0 Φ g := by
  by_cases hk : h ∈ KO v n
  · rw [whittakerCoefficient_mul_maximalCompact h1 sat hk, loc, if_pos hk, one_mul]
  obtain ⟨uy, kx, e⟩ := hX.dec v h
  have e2 : (finitePlaceEmbedding v h : G k n) = finitePlaceEmbedding v (X.yf v h) * finitePlaceEmbedding v (dg fun j => X.ϖ v ^ X.lf v h j) * finitePlaceEmbedding v (X.xf v h) := by
    rw [← map_mul, ← map_mul, ← e]
  obtain ⟨s, hs⟩ := hf k n c D v (X.ϖ v) (aZ a b z v) hD (hX.ϖ v) ne
  have H := hs Φ S (fun _ => 1) (finitePlaceEmbedding v (X.xf v h) * g) cΦ iΦ sat (by simpa using hv) (base_one hU hD)
    (by rw [map_mul, ((hc k n).jF v _).2.1, hg, mul_one]; exact kx)
  rw [diagonal_const_one, one_mul] at H
  have e3 : co c 0 Φ (finitePlaceEmbedding v (X.xf v h) * g) = co c 0 Φ g := by rw [← comm1 hc hg, whittakerCoefficient_mul_maximalCompact h1 sat kx]
  rw [comm1 hc hg, e2, mul_assoc, mul_assoc,
    (hC k n c Φ n cΦ iΦ 0 (Nat.zero_le _)).2.2.1 _ _ (((hm (Ad k) n).z0 _).2.2.1.1 (uni_jFin hb hc v uy)), loc, if_neg hk]
  have H2 := H.2 (X.lf v h)
  rw [one_mul] at H2
  rw [H2, e3, mul_assoc]
  by_cases w0 : co c 0 Φ g = 0
  · simp [w0]
  · obtain ⟨pi, s0⟩ := H.1 (by rw [e3]; exact w0)
    rw [hX.P _ _ s pi, s0, one_mul]

end GeneralLinearForms.Proofs₂.EisensteinShintaniFormula

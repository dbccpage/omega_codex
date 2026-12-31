import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnramifiedFactor
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniRecursion
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIntegralRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.MirabolicFactorization GeneralLinearForms.Proofs₂.ZetaIntegralOneSide

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem pieri_whittaker_localDiagonal {v : Pl k} (hq : 2 ≤ q v) (hsh : ShintaniFormula₂) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n)
    (hp1 : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (hp0 : psi (0 : Ad k) = 1)
    (W : G k n → ℂ) (c : k) (D : (Ad k)ˣ) (ϖ : (v.adicCompletion k)ˣ) (a : Multiset ℂ) (hD : IsDif D) (hϖ : Unif v ϖ)
    (ha : a.prod ≠ 0) (hS : Sat v W a)
    (hE : ∀ y g, Uni y → W (finitePlaceEmbedding v y * g) = psi (algebraMap k _ c * sup 0 (finitePlaceEmbedding v y : G k n)) * W g) (t : Fin n → (Ad k)ˣ) (g : G k n)
    (hB : ∀ i : Fin n, i.val + 1 < n → ‖pv v (algebraMap k _ c * (rt t i).val)‖ = ‖pv v D.val‖) (hg : gv v g ∈ KO v n) :
    Pieri a (fun l => W (dg t * finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) * (√(q v) : ℂ) ^ twoRhoPairing l) := by
  obtain ⟨ι, hι, hj⟩ := exists_nonUnitalRingHom_jFin_eq_emb v n
  have hDv : pv v D.val ≠ 0 := (Units.map (pv v).toMonoidHom D).ne_zero
  obtain ⟨e, he1, he2⟩ := ex_e (fun i => Units.map (pv v).toMonoidHom (t i)) (pv v (algebraMap k _ c)) (pv v D.val) hDv
    (fun i hi => by
      have := hB i hi
      rw [map_mul] at this; rw [← unitsMap_root]; exact this)
  have hek := diagonalUnits_mem_maximalCompact hc v e he1
  let ψl : AddChar (v.adicCompletion k) ℂ :=
    { toFun := fun x => psi (D.val * ev v x)
      map_zero_eq_one' := by rw [← hι, map_zero, mul_zero, hp0]
      map_add_eq_mul' := fun x y => by rw [← hι, map_add, mul_add, hp1, hι, hι] }
  have hψ : ∀ x, ψl x = psi (D.val * ev v x) := fun _ => rfl
  have hP := hsh k v n ϖ ψl (fun y => W (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y))) a hϖ ?_ ?_ hS.1 ha ?_ ?_ ?_
  · convert hP using 3 with l
    rw [key2 hc, map_mul, ← mul_assoc, hS.2.1 _ hg, mul_assoc (gv v g)⁻¹ (dg e), diagonalUnits_comm₂, ← mul_assoc, map_mul _ _ (dg e),
      ← mul_assoc, hS.2.1 _ hek]
  · intro x hx
    have := (hD.2.2 v 1).2 (by simp) x (((hb.nrm v x).1).2 hx)
    rwa [one_mul] at this
  · by_contra H
    push Not at H
    have h1 : ‖(ϖ.val)⁻¹‖ ≤ 1 := (hD.2.2 v (ϖ.val)⁻¹).1 fun x hx => by
      have := H x (((hb.nrm v x).1).1 hx)
      rwa [hψ, div_eq_inv_mul] at this
    have h2 : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [norm_inv, h2, _root_.zpow_neg_one, inv_inv] at h1
    linarith
  · intro u y hu
    rw [key1 hc, hE _ _ (conj_uni _ _ hu), hψ, hj, emb_sup, hι, ev_mul hb,
      conj_sup _ u _ _ he2, ← ev_mul hb]
  · intro x hx y
    rw [← mul_assoc, map_mul, ← mul_assoc, hS.2.1 x hx]
  · intro i hi y
    have h3 := hS.2.2 ϖ hϖ i hi (dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y))
    have h4 : ∀ h : GL (Fin n) (v.adicCompletion k), dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * (y * h)) =
        dg t * g * finitePlaceEmbedding v ((gv v g)⁻¹ * dg e * y) * finitePlaceEmbedding v h := fun h => by
      rw [← mul_assoc, map_mul, ← mul_assoc]
    simp only [h4]
    exact h3

theorem unramified_sign_of_unramified_one {S : Finset (Pl k)} (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S) {c : ℤ} (hc : c = 1 ∨ c = -1) : WhittakerRays.IsUnramifiedCharacterOff ((c : ℤ) : k) (S : Set (Pl k)) := by
  rcases hc with rfl | rfl
  · simpa using hU
  · simpa using unramified_neg₂ hU

theorem shRel (hB : St_base) (c : ℤ) (hc1 : c = 1 ∨ c = -1) (S : Finset (Pl k)) (a : Sys k) (sh : G k n → ℂ) (hU : WhittakerRays.IsUnramifiedCharacterOff (1 : k) S)
    (hs : IsSphericalWhittakerOff c S a sh) (u : Pl k) (hu : u ∉ S) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) :
    ∃ s : (Fin n → ℤ) → ℂ, Pieri (a u) s ∧ s 0 = 1 ∧ ∀ g0, gv u g0 = 1 → ∀ κ ∈ KO u n, ∀ l : Fin n → ℤ,
      sh (g0 * finitePlaceEmbedding u ((dg fun j => ϖ ^ l j) * κ)) = s l / (√(q u) : ℂ) ^ twoRhoPairing l * sh g0 ∧ sh (g0 * finitePlaceEmbedding u κ) = sh g0 := by
  have hq1 := GeneralLinearForms.Proofs₂.PlaceNormsFirst.main
  have hsh : ShintaniFormula₂ := GeneralLinearForms.Proofs₂.ShintaniRecursionProof.main hq1 hB.cos
  have huq : PieriFunctionUniqueness := GeneralLinearForms.Proofs₂.SymmetricFunctionUniqueness.main
  have C := hB.cmp k n
  obtain ⟨D, hD⟩ := hB.dif k
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (hB.psi k).2.2.2.1 0
    rwa [map_zero] at this
  have q0 : 0 < q u := by linarith [(hq1 k).1 u]
  have ha : (a u).prod ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    have := ((hs.sat u hu).2 0 h0).1
    rw [norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 (pow_pos q0 2)))
  have hP := fun g hg => pieri_whittaker_localDiagonal ((hq1 k).1 u) hsh (hB.bas k) C (hB.psi k).1 hp0 sh (c : k) D ϖ (a u) hD hϖ ha (hs.sat u hu).1
    (fun y g hy => hs.typ _ g (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed u _ hy) (C.jF u y).1 fun v hv => (C.jF u y).2.2 v fun e => hu (e ▸ hv))
    (fun _ => 1) g (fun i hi => ((GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.base_one (unramified_sign_of_unramified_one hU hc1) hD) i).2.2 hi u hu) hg
  simp only [GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.diagonal_const_one, one_mul] at hP
  have h0 : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
    rw [← GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.diagonal_const_one]; congr 1
  have hr : twoRhoPairing (0 : Fin n → ℤ) = 0 := by simp [twoRhoPairing]
  have h1 := pieri_normalised_spec huq (hP 1 (by rw [map_one]; exact one_mem _))
  simp only [h0, hr, map_one, mul_one, zpow_zero, hs.one] at h1
  have hq0 : ∀ l : Fin n → ℤ, (√(q u) : ℂ) ^ twoRhoPairing l ≠ 0 := fun l => by
    apply zpow_ne_zero
    have : 0 < √(q u) := Real.sqrt_pos.2 q0
    exact_mod_cast this.ne'
  refine ⟨sel n (a u), (h1.1 one_ne_zero).1, (h1.1 one_ne_zero).2, fun g0 e0 κ hκ l => ⟨?_, (hs.sat u hu).1.2.1 κ hκ g0⟩⟩
  have h2 := (pieri_normalised_spec huq (hP g0 (by rw [e0]; exact one_mem _))).2 l
  simp only [h0, hr, map_one, one_mul, mul_one, zpow_zero] at h2
  rw [map_mul, ← mul_assoc, (hs.sat u hu).1.2.1 κ hκ, ← comm1 hB.cmp u g0 e0]
  have := hq0 l
  field_simp
  linear_combination h2

end GeneralLinearForms.Proofs₂.LocalZetaIntegralRelation

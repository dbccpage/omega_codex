import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.ConjugateCuspidalIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.UnitaryCentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Topology Classical
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology (cohomologyBottomDegree)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem esymm_map (σ : ℂ ≃+* ℂ) (s : Multiset ℂ) (k : ℕ) : (s.map σ).esymm k = σ (s.esymm k) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum]
  exact congrArg _ (Multiset.map_congr rfl fun t _ => (map_multiset_prod σ t).symm)

theorem esymm_scale (c : ℂ) (s : Multiset ℂ) (k : ℕ) : (s.map (· * c)).esymm k = c ^ k * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  simp only [Function.comp, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate]
  rw [(Multiset.mem_powersetCard.1 ht).2, mul_comm]

theorem esymm_top (s : Multiset ℂ) : s.esymm s.card = s.prod := by
  induction s using Quotient.inductionOn with
  | h l => simp [Multiset.esymm, Multiset.powersetCard_coe, List.sublistsLen_length]

theorem sqrt_pow (v : Pl E) (d : ℕ) : (SymplecticTransfer.qv v : ℂ) ^ ((d : ℂ) / 2) = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ d := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le, ← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

theorem ev_eq (v : Pl E) (n j : ℕ) (s : Multiset ℂ) :
    UnitaryTraceFormula.ev v n j s = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (j * (n - j)) * s.esymm j := by
  rw [UnitaryTraceFormula.ev, sqrt_pow]

theorem sat_n {n : ℕ} (P : Cusp E (Fin n)) (hn : 0 < n) {v : Pl E} (s : (P.loc v).Sph) :
    (AutomorphicTensorProduct.sat (P.loc v)).card = n := BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob P hn s

theorem conj_member (σ : ℂ ≃+* ℂ) (N m : ℕ) (hN : Odd N) (hm : m ≤ N) (v : Pl E) (a b : Multiset ℂ)
    (ha : a.card = m) (hb : b.card = m)
    (h : ∀ k ∈ Finset.Icc 1 m, σ (UnitaryTraceFormula.ev v m k a) = UnitaryTraceFormula.ev v m k b) :
    (a.map (· * (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (N - m))).map σ = b.map (· * (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (N - m)) := by
  set r : ℂ := (Real.sqrt (SymplecticTransfer.qv v) : ℂ) with hr
  have r0 : r ≠ 0 := by
    rw [hr]; exact_mod_cast (Real.sqrt_pos.2 (SymplecticTransfer.residueCard_pos₃ v)).ne'
  have r2 : σ r * σ r = r * r := by
    rw [← map_mul, hr, ← Complex.ofReal_mul, Real.mul_self_sqrt (SymplecticTransfer.residueCard_pos₃ v).le]
    show σ ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ)
    rw [Complex.ofReal_natCast, map_natCast]
  have rs : σ r = r ∨ σ r = -r := mul_self_eq_mul_self_iff.1 r2
  refine PolarisedDeformation.kc.eq_of_esymm (by simp [ha, hb]) fun k => ?_
  rw [esymm_map, esymm_scale, esymm_scale, map_mul, map_pow, map_pow]
  rcases Nat.eq_zero_or_pos k with rfl | k1
  · simp [Multiset.esymm]
  by_cases km : k ≤ m
  · have h1 := h k (Finset.mem_Icc.2 ⟨k1, km⟩)
    rw [ev_eq, ev_eq, map_mul, map_pow, ← hr] at h1
    refine mul_left_cancel₀ (pow_ne_zero (k * (m - k)) r0) ?_
    rw [mul_left_comm (r ^ (k * (m - k))) ((r ^ (N - m)) ^ k) (b.esymm k), ← h1]
    rcases rs with e | e <;> rw [e]
    · ring
    · have ev : Even (k * (N - k)) := by
        rcases Nat.even_or_odd k with he | ho
        · exact he.mul_right _
        · exact (Nat.Odd.sub_odd hN ho).mul_left _
      have ek : (N - m) * k + k * (m - k) = k * (N - k) := by
        zify [hm, km, km.trans hm]; ring
      have e1 : ((-1 : ℂ) ^ ((N - m) * k)) * (-1) ^ (k * (m - k)) = 1 := by
        rw [← pow_add, ek, ev.neg_one_pow]
      have e2 : ((-1 : ℂ) ^ (k * (m - k))) * (-1) ^ (k * (m - k)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      rw [← neg_one_mul r]
      simp only [mul_pow, ← pow_mul]
      calc _ = ((-1 : ℂ) ^ ((N - m) * k) * (-1) ^ (k * (m - k))) * (-1 : ℂ) ^ (k * (m - k)) * r ^ ((N - m) * k) * (r ^ (k * (m - k)) * σ (a.esymm k)) := by
            linear_combination (-(r ^ (k * (m - k))) * r ^ ((N - m) * k) * σ (a.esymm k) * (-1) ^ ((N - m) * k)) * e2
        _ = _ := by rw [e1]; ring
  · have h1 : a.esymm k = 0 := by simp [Multiset.esymm, Multiset.powersetCard_eq_empty k (by omega : a.card < k)]
    have h2 : b.esymm k = 0 := by simp [Multiset.esymm, Multiset.powersetCard_eq_empty k (by omega : b.card < k)]
    simp [h1, h2]

theorem unit_sat (π : AutomorphicTensorProduct.CF E) : ∃ u : AutomorphicTensorProduct.CF E, ∃ x : ℝ, u.f.Unitary ∧ ∀ᶠ v in cofinite, (u.f.loc v).Sph ∧
    AutomorphicTensorProduct.sat (π.f.loc v) = (AutomorphicTensorProduct.sat (u.f.loc v)).map (fun a : ℂ => a * (((SymplecticTransfer.qv v) ^ (-x) : ℝ) : ℂ)) := by
  obtain ⟨x, u, hu, e⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π.f π.2
  refine ⟨AutomorphicTensorProduct.cf u π.2, x, hu, ?_⟩
  filter_upwards [BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob ({AutomorphicTensorProduct.cf u π.2, π} : AutomorphicTensorProduct.Isob E)] with v hv
  have s : (u.loc v).Sph := hv (AutomorphicTensorProduct.cf u π.2) (by simp)
  have s' : ((u.twAbs x).loc v).Sph := e ▸ hv π (by simp)
  refine ⟨s, ?_⟩
  rw [e, AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn π.2 x s s']
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le, Complex.ofReal_neg]
  exact mul_comm _ _

theorem form_cusp (f : RamanujanSelberg.Form E) (hr : UnitaryTraceFormula.RegAlg f) : ∃ P : Cusp E (Fin f.n), P.Unitary ∧ P.IsRegularAlgebraic ∧
    ∀ v a, RamanujanSelberg.Sat v f.φ a → (P.loc v).Sph ∧ AutomorphicTensorProduct.sat (P.loc v) = a := by
  obtain ⟨⟨⟨n, P⟩, hpos, hu⟩, hn, hs, hi, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG f
  dsimp only at hn
  subst hn
  refine ⟨P, hu, ?_, fun v a h => hs v a h⟩
  choose l h1 h2 h3 using hr
  choose a ha hl using fun τ => UnitaryTraceFormula.WeakGaloisSubfieldModel.wt_of (l τ) (RamanujanSelberg.ParameterCardinality.inf_card (h1 τ)) (h2 τ) (h3 τ)
  exact ⟨a, fun τ => ⟨ha τ, (hi τ (l τ) (h1 τ)).trans (hl τ)⟩⟩

theorem cusp_form {n : ℕ} (hn : 0 < n) (P : Cusp E (Fin n)) (hu : P.Unitary) (hR : P.IsRegularAlgebraic) :
    ∃ f : RamanujanSelberg.Form E, f.n = n ∧ UnitaryTraceFormula.RegAlg f ∧ ∀ v, (P.loc v).Sph → RamanujanSelberg.Sat v f.φ (AutomorphicTensorProduct.sat (P.loc v)) := by
  obtain ⟨f, h1, h2, h3⟩ := RamanujanSelberg.up E ⟨⟨n, P⟩, hn, hu⟩
  refine ⟨f, h1, fun τ => ⟨_, h3 τ, ?_⟩, fun v s => h2 v s⟩
  obtain ⟨a, ha⟩ := hR
  dsimp only
  rw [(ha τ).2]
  constructor
  · refine (Finset.univ.nodup.map ?_)
    intro i j e
    have e' : (a τ i : ℂ) + rhoB n i = (a τ j : ℂ) + rhoB n j := neg_inj.1 e
    have e2 : (a τ i : ℤ) - (i : ℕ) = a τ j - (j : ℕ) := by
      simp only [rhoB] at e'
      have : ((a τ i - (i : ℕ) : ℤ) : ℂ) = ((a τ j - (j : ℕ) : ℤ) : ℂ) := by push_cast; linear_combination e'
      exact_mod_cast this
    rcases lt_trichotomy i j with h | h | h
    · have := (ha τ).1 h.le; have : (i : ℕ) < j := h; omega
    · exact h
    · have := (ha τ).1 h.le; have : (j : ℕ) < i := h; omega
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨-a τ i + (i : ℕ) - ((n : ℤ) - 1), ?_⟩
    rw [h1]
    simp only [rhoB]
    push_cast
    ring

end ArtinGaloisProofs.l1c

import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AdjacentPairDatum
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.HeckeRelationStatements
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.JacquetModuleFunctional
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.MaximalCompactGenerators
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
namespace In
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {m : ℤ}
theorem one_bd (P : OddUnitaryIndex n → ℤ) (i j : OddUnitaryIndex n) : ‖(1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j‖ ≤ cq v n ^ (P i - P j) := by
  by_cases e : i = j
  · subst e; rw [one_apply_eq, sub_self, zpow_zero, norm_one]
  · rw [one_apply_ne e, norm_zero]; exact (zpow_pos zero_lt_cq _).le
theorem norm_single_le_residueCardRoot_zpow {P : OddUnitaryIndex n → ℤ} {p q : OddUnitaryIndex n} {x : Fv F v} {e : ℤ} (hx : ‖x‖ ≤ qv v ^ e)
    (h : (2 * n + 1) * e ≤ P p - P q) (i j : OddUnitaryIndex n) : ‖single p q x i j‖ ≤ cq v n ^ (P i - P j) := by
  rw [single_apply]; split_ifs with z
  · obtain ⟨rfl, rfl⟩ := z; exact le_c hx h
  · rw [norm_zero]; exact (zpow_pos zero_lt_cq _).le
theorem bdA (h : a ≠ b) (e : b ≠ a.swap) {P : OddUnitaryIndex n → ℤ} (hP : ∀ i, P (sw i) = -P i) (p : 0 ≤ P (l a) - P (l b))
    {c : Fv F v} (hc : ‖c‖ ≤ 1) : Bd P (xA h e c) := fun i j => by
  rw [mat_xA]; simp only [Matrix.add_apply]
  exact norm_add_le_of_le_local (norm_add_le_of_le_local (one_bd P i j) (norm_single_le_residueCardRoot_zpow (e := 0) (by simpa using hc) (by simpa using p) i j))
    (norm_single_le_residueCardRoot_zpow (e := 0) (by simpa using hc) (by
      rw [← indexSwap_isotropic, ← indexSwap_isotropic, hP, hP]; simp only [mul_zero]; linarith) i j)
theorem bdB {P : OddUnitaryIndex n → ℤ} (hP : ∀ i, P (sw i) = -P i) {x c : Fv F v} (h) {e : ℤ} (hx : ‖x‖ ≤ qv v ^ e)
    (hc : ‖c‖ ≤ qv v ^ e) (p : (2 * n + 1) * e ≤ P (l a)) (p' : (2 * n + 1) * e ≤ 2 * P (l a)) :
    Bd P (rankOneRootElement a x c h) := fun i j => by
  have o0 : P (o : OddUnitaryIndex n) = 0 := by have := hP o; rw [indexSwap_middle] at this; omega
  have s : P (l a.swap) = -P (l a) := hP (l a)
  rw [mat_rankOneUnipotent]; simp only [Matrix.add_apply]
  exact norm_add_le_of_le_local (norm_add_le_of_le_local (norm_add_le_of_le_local (one_bd P i j) (norm_single_le_residueCardRoot_zpow (e := e) (by simpa using hx) (by rw [o0]; linarith) i j))
    (norm_single_le_residueCardRoot_zpow (e := e) hc (by rw [s]; linarith) i j)) (norm_single_le_residueCardRoot_zpow (e := e) hx (by rw [o0, s]; linarith) i j)
theorem SimpleAffineRootData.K (r : IsSimpleAffineRoot₂ a b m) : 0 < wtB n a - wtB n b + (2 * n + 1) * m := by
  have := borelWeight_swap_eq_neg a
  rcases r with ⟨rfl, r⟩ | ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩ <;> omega
def Dat (a b : SymplecticIndex₂ n) (m : ℤ) (h : a ≠ b) (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] : Prop :=
  ∃ R : R1 (UnitaryIwahori n v), Mon R.s (τG h) (fun i => m * εG a b i) ∧ Mon R.s⁻¹ (τG h) (fun i => m * εG a b i) ∧
    ∀ P : OddUnitaryIndex n → ℤ, (∀ i, P (sw i) = -P i) → 0 < P (l a) - P (l b) + (2 * n + 1) * m → ∀ x ∈ R.X, Bd P x
theorem rankOneDatum_swap (H : RankOneDatumShortAndAffineRoot) (un : IsOddUnramifiedInvolution v) (h : a ≠ a.swap) {u : Fv F v} (hu : u ≠ 0) (e : ‖u‖ = qv v ^ (-m))
    (c : m = 0 ∧ wtB n a = 1 ∨ m = 1 ∧ wtB n a = -n) : Dat a a.swap m h v := by
  obtain ⟨R, hs, hX, -⟩ := H F v n a m u hu un e c
  refine ⟨R, hs ▸ monomial_monomialElement a hu e, ?_, fun P hP p x hx => ?_⟩
  · rw [hs, monomialElement_inv]; exact monomial_monomialElement a _ (by rw [norm_star, e])
  · rw [hX] at hx
    obtain ⟨x, b, h', hx, hb, rfl⟩ := hx
    have s : P (l a.swap) = -P (l a) := hP (l a)
    rw [s] at p
    refine bdB hP h' hx hb ?_ ?_ <;> rcases c with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
theorem dat (H : RankOneDatumShortAndAffineRoot) (un : IsOddUnramifiedInvolution v) (r : IsSimpleAffineRoot₂ a b m) (h : a ≠ b) : Dat a b m h v := by
  rcases r with ⟨rfl, r⟩ | ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩
  · have f0 : (fun i : OddUnitaryIndex n => (0 : ℤ) * εG a b i) = fun _ => 0 := by funext; simp
    refine ⟨AdjacentPairRankOneDatum v r, ?_, ?_, fun P hP p x hx => ?_⟩
    · rw [f0]; exact mon_sA h (nsw r)
    · rw [f0]; show Mon (sA (hne r) (nsw r))⁻¹ _ _
      rw [sA_inv]; exact mon_sA h (nsw r)
    · obtain ⟨c, hc, rfl⟩ := hx
      exact bdA _ _ hP (by simp only [mul_zero, add_zero] at p; exact p.le) hc
  · exact rankOneDatum_swap H un h one_ne_zero (by simp) (.inl ⟨rfl, r⟩)
  · obtain ⟨p, hp, -⟩ := un.herm
    have p0 : p ≠ 0 := fun z => by
      rw [z, norm_zero] at hp; exact (inv_pos.2 (residueCard_pos₃ v)).ne hp
    exact rankOneDatum_swap H un h p0 (by simpa using hp) (.inr ⟨rfl, r⟩)
end In
end UnitaryLift.UnitaryCasselmanShalika₂

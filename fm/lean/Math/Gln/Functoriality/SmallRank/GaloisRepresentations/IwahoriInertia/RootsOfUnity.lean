import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.CyclotomicCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.UnipotentMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.InertiaRootsOfUnity
variable {l : ℕ} [Fact l.Prime]

theorem rep_pow {F : Fld} {r : Rep 4 (Ol l)} (hR : IsRep (Gal F) r) {g : G} (hg : g ∈ Gal F) (n : ℕ) :
    r (g ^ n) = r g ^ n := by
  induction n with
  | zero =>
    have := hR.1 1 (one_mem _) 1 (one_mem _)
    simpa using this
  | succ n ih => rw [pow_succ, hR.1 _ (pow_mem hg n) _ hg, ih, pow_succ]

theorem gen_pow {F : Fld} {r : Rep 4 (Ol l)} (hR : IsRep (Gal F) r) {g : G} (hg : g ∈ Gal F) (n : ℕ) :
    (gen r (g ^ n)).val = (gen r g).val ^ n := by
  simp only [gen, rep_pow hR hg, map_pow, Units.val_pow_eq_pow_val]

theorem core {F : Fld} [NumberField F] {r : Rep 4 (Ol l)} (hR : IsRep (Gal F) r) {w : Pl F} {P : Ideal Zb}
    {χ : Fin 4 → Fv w → Ql l} (a8 : TameTaylorWilesSystems.Ov w P) (a9 : (l : Zb) ∉ P) (a12 : ∀ i, TameTaylorWilesSystems.IsTameChar w (χ i))
    {g : G} (hg : g ∈ Ine P ⊓ Gal F) :
    ∃ N, 0 < N ∧ (∀ x ∈ (gen r g).val.charpoly.roots, x ^ N = 1) ∧ ∀ i, χ i (TameTaylorWilesSystems.rc w P g) ^ N = 1 := by
  obtain ⟨K, hK, hKk⟩ := exists_ker' (inferInstance : FiniteDimensional ℚ F) hR
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hK }
  have D0 : (Gal K).index ≠ 0 := by
    change (IntermediateField.fixingSubgroup K).index ≠ 0
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  obtain ⟨e, he0, -, he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero D0 g
  have hle : ∀ x ∈ loc K P, x ∈ Gal F ∧ red r x = 1 := fun x hx => (hKk x).1 hx.2
  have hrt := (RankTwoModularityLifting.root 4 l K P r a8.1 a9 (hR.mono fun x hx => (hle x hx).1)
    fun x hx => (hle x hx).2).1
  have rts : ∀ x, ∃ m : ℕ, x ∈ (gen r g).val.charpoly.roots → (x ^ e) ^ l ^ m = 1 := fun x => by
    by_cases hx : x ∈ (gen r g).val.charpoly.roots
    · obtain ⟨m, hm⟩ := hrt (g ^ e) ⟨pow_mem hg.1 e, he⟩ (x ^ e) (by
        rw [gen_pow hR hg.2]; exact RankTwoModularityLifting.UnipotentMatrixRanks.root_pow (isRoot_of_mem_roots hx) e)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose m hm using rts
  have hv := (TameTaylorWilesSystems.T.rc F w P a8).1 g hg
  choose n hn0 hn using fun i => TameTaylorWilesSystems.CgF.tame_root (a12 i) hv
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ (gen r g).val.charpoly.roots, m x ≤ M :=
    ⟨∑ x ∈ (gen r g).val.charpoly.roots.toFinset, m x, fun x hx => Finset.single_le_sum (f := m)
      (fun _ _ => Nat.zero_le _) (Multiset.mem_toFinset.2 hx)⟩
  have lp : 0 < l := (Fact.out : l.Prime).pos
  obtain ⟨Q, hQ, hQn⟩ : ∃ Q, 0 < Q ∧ ∀ i, n i ∣ Q := ⟨∏ i, n i, Finset.prod_pos fun i _ => hn0 i,
    fun i => Finset.dvd_prod_of_mem n (Finset.mem_univ i)⟩
  refine ⟨e * l ^ M * Q, Nat.mul_pos (Nat.mul_pos he0 (pow_pos lp M)) hQ, fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨d, hd⟩ : l ^ m x ∣ l ^ M := pow_dvd_pow _ (hM x hx)
    rw [hd, show e * (l ^ m x * d) * Q = e * l ^ m x * (d * Q) by ring,
      pow_mul x (e * l ^ m x), pow_mul x e, hm x hx, one_pow]
  · obtain ⟨c, hc⟩ := hQn i
    rw [hc, show e * l ^ M * (n i * c) = n i * (e * l ^ M * c) by ring, pow_mul, hn, one_pow]

end LocalGlobalTorsion.T.InertiaRootsOfUnity
namespace LocalGlobalTorsion.T
theorem inertiaEigenvaluesRootsOfUnity_holds : IwahoriInertiaTraces.IwahoriInertiaEigenvaluesRootsOfUnity := by
  intro l _ ι F _ _ Pi r w P χ hl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 g hg
  exact InertiaRootsOfUnity.core a7.1 a8 a9 a12 hg
end LocalGlobalTorsion.T

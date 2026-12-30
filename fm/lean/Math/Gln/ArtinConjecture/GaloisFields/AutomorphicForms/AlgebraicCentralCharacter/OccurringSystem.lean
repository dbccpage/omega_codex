import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AlgebraicCentralCharacter.IsobaricSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AlgebraicCentralCharacter.PadicAvatar
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SumAlgebraicCentralCharacter
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem bind_eq_sum {r : ℕ} (g : Fin r → AutomorphicTensorProduct.CF E) (h : AutomorphicTensorProduct.CF E → Multiset ℂ) :
    ((Finset.univ : Finset (Fin r)).val.map g).bind h = ∑ j, h (g j) := by
  rw [Multiset.bind_map]
  rfl

theorem members (Sb : RamanujanSelberg.RealIsobaricSum E) (Bi : AutomorphicTensorProduct.Isob E) {S : Set (RamanujanSelberg.Pl E)} (hS : S.Finite) (A : RamanujanSelberg.Pl E → Multiset ℂ)
    (hsph : ∀ j, ArtinGalois.Aut.Sph (Sb.f j).φ) (hA : ∀ w ∉ S, Sb.HasIsobaricSatakeParameters w (A w))
    (hB : ∀ w ∉ S, AutomorphicTensorProduct.satI Bi w = A w) (i : Fin Sb.r) :
    ∃ π ∈ Bi, ∀ᶠ w in cofinite, (π.f.loc w).Sph ∧ ∀ b, RamanujanSelberg.Sat w (Sb.f i).φ b →
      AutomorphicTensorProduct.sat (π.f.loc w) = b.map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-Sb.x i) : ℝ) : ℂ) := by
  have md : ∀ j, ∃ p : AutomorphicRepresentationsGL.Cusp E (Fin (Sb.f j).n), ∀ v a, RamanujanSelberg.Sat v (Sb.f j).φ a →
      (p.loc v).Sph ∧ AutomorphicTensorProduct.sat (p.loc v) = a := fun j => by
    obtain ⟨⟨⟨N, p⟩, hN, hU⟩, hn, hs, -⟩ := CyclicBaseChange.FormCuspidalModel.dnG (Sb.f j)
    dsimp only at hn
    subst hn
    exact ⟨p, fun v a h => hs v a h⟩
  choose p hp using md
  let g : Fin Sb.r → AutomorphicTensorProduct.CF E := fun j => AutomorphicTensorProduct.cf ((p j).twAbs ((Sb.x j : ℝ) : ℂ)) (Sb.f j).pos
  have hg : ∀ j v b, RamanujanSelberg.Sat v (Sb.f j).φ b → ((g j).f.loc v).Sph ∧
      AutomorphicTensorProduct.sat ((g j).f.loc v) = b.map fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-Sb.x j) : ℝ) : ℂ) := fun j v b hb => by
    obtain ⟨s, e⟩ := hp j v b hb
    have s' : (((p j).twAbs ((Sb.x j : ℝ) : ℂ)).loc v).Sph := AutomorphicTensorProduct.Sl.sph_abs _ s
    refine ⟨s', ?_⟩
    show AutomorphicTensorProduct.sat (((p j).twAbs ((Sb.x j : ℝ) : ℂ)).loc v) = _
    rw [AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn (Sb.f j).pos _ s s', e]
    refine Multiset.map_congr rfl fun a _ => ?_
    show _ = a * (((SymplecticTransfer.qv v : ℝ) ^ (-Sb.x j) : ℝ) : ℂ)
    rw [Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le, Complex.ofReal_neg]
    exact mul_comm _ _
  let A0 : AutomorphicTensorProduct.Isob E := (Finset.univ : Finset (Fin Sb.r)).val.map g
  have h0 : A0 = Bi := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds CyclicBaseChange.Top.inn E A0 Bi (by
    filter_upwards [hS.eventually_cofinite_notMem] with w hw
    rw [hB w hw]
    obtain ⟨b, hb, e⟩ := hA w hw
    rw [e, AutomorphicTensorProduct.satI, bind_eq_sum]
    exact Finset.sum_congr rfl fun j _ => (hg j w (b j) (hb j)).2)
  refine ⟨g i, h0 ▸ Multiset.mem_map_of_mem g (Finset.mem_univ i), ?_⟩
  filter_upwards [hsph i] with w hw
  obtain ⟨a, ha⟩ := hw
  exact ⟨(hg i w a ha).1, fun b hb => (hg i w b hb).2⟩

theorem rk_le (Bi : AutomorphicTensorProduct.Isob E) {π : AutomorphicTensorProduct.CF E} (h : π ∈ Bi) : π.rk ≤ AutomorphicTensorProduct.rank Bi :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ h)

theorem half_nat {N : ℕ} (hN : Odd N) (m : ℕ) : ∃ k : ℕ, m * (N - m) = 2 * k := by
  obtain ⟨k, hk⟩ : Even (m * (N - m)) := by
    rcases Nat.even_or_odd m with he | ho
    · exact he.mul_right _
    · exact (Nat.Odd.sub_odd hN ho).mul_left _
  exact ⟨k, hk.trans (two_mul k).symm⟩

end ArtinGaloisProofs.SumAlgebraicCentralCharacter

open ArtinGalois.Fam in
theorem ArtinGalois.CuspidalCohomologyInputs.algCen0Of_holds : ArtinGalois.CuspidalCohomologyInputs.AlgCen0Of := by
  unfold ArtinGalois.CuspidalCohomologyInputs.AlgCen0Of
  intro hP B D wt m σ hσ U Uw S A i hLev hcard hGE Sb hSb j
  obtain ⟨-, hsph, hA⟩ := hSb
  refine ⟨hsph j, ?_⟩
  obtain ⟨Bi, hrk, hRA, hB⟩ := ArtinGaloisProofs.SumAlgebraicCentralCharacter.exists_isobaric_regularAlgebraic_satake_eq D hP σ hσ hLev hcard hGE
  obtain ⟨π, hπ, hev⟩ := ArtinGaloisProofs.SumAlgebraicCentralCharacter.members Sb Bi hLev.2.1 A hsph hA (fun w hw => (hB w hw).2) j
  have hm : π.rk ≤ D.N := hrk ▸ ArtinGaloisProofs.SumAlgebraicCentralCharacter.rk_le Bi hπ
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.SumAlgebraicCentralCharacter.half_nat (show Odd D.N from ⟨B.b, B.hp⟩) π.rk
  obtain ⟨ρ, hρ, hfr⟩ := ArtinGaloisProofs.SumAlgebraicCentralCharacter.cen_rep (K := D.K) B.iC π.2 _ (hRA π hπ) (k : ℤ)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hev, hfr] with w ⟨hs, he⟩ hfw P f b hP' hu hf hb
  rw [hfw P f hP' hu hf, ← he b hb, AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn π.2 _ hs (AutomorphicTensorProduct.Sl.sph_abs _ hs), Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob π.f π.2 hs, zpow_natCast,
    ← Complex.cpow_nat_mul, mul_right_comm, ← Complex.cpow_natCast _ k,
    ← Complex.cpow_add _ _ (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne')]
  have e : (π.rk : ℂ) * -(((D.N : ℂ) - π.rk) / 2) + (k : ℂ) = 0 := by
    have hk' : (π.rk : ℂ) * ((D.N : ℂ) - π.rk) = 2 * (k : ℂ) := by
      rw [← Nat.cast_sub hm]; exact_mod_cast hk
    linear_combination (-1 / 2 : ℂ) * hk'
  rw [e, Complex.cpow_zero, one_mul]

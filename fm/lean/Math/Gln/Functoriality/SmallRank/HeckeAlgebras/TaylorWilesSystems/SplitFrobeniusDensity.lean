import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes

open scoped NumberField Pointwise Topology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace TameTaylorWilesSystems.CommonEigenvectors
noncomputable section

theorem ex_B' (F : Fld) (T : Finset (Ideal Zb)) : ∃ B : Finset ℕ, (∀ p ∈ B, p.Prime) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∀ p ∈ B, (p : Zb) ∉ P) → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := by
  classical
  let pr : Ideal Zb → ℕ := fun P' => if h : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P' then h.choose else 2
  have hpr : ∀ P', (pr P').Prime := fun P' => by
    simp only [pr]; split_ifs with h
    · exact h.choose_spec.1
    · exact Nat.prime_two
  refine ⟨T.image pr, fun p hp => (by obtain ⟨P', -, rfl⟩ := Finset.mem_image.1 hp; exact hpr P'), ?_⟩
  rintro P hP hB P' hP' ⟨g, -, e⟩
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  have hs : ∀ (s : G) (n : ℕ), s • (n : Zb) = n := fun s n => map_natCast (MulSemiringAction.toRingHom G Zb s) n
  have h1 : (p : Zb) ∈ P' := by
    have := Ideal.smul_mem_pointwise_smul g⁻¹ _ _ hpP
    rwa [hs, e, inv_smul_smul] at this
  have hex : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P' := ⟨p, hp, h1⟩
  have h2 : (pr P' : Zb) ∈ P' := by
    simp only [pr, dif_pos hex]; exact hex.choose_spec.2
  apply hB (pr P') (Finset.mem_image_of_mem _ hP')
  have := Ideal.smul_mem_pointwise_smul g _ _ h2
  rwa [hs, ← e] at this

theorem splitDense : TameTaylorWilesSystems.TaylorWilesLevels.SplitDense := by
  intro F L _ T B Z hCM hZ hfrob g hg
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have fdL : FiniteDimensional ℚ L := hCM.fd
  have fdF : FiniteDimensional ℚ F := hCM.tr.1
  have nfF : NumberField F := nf F
  by_contra ne
  have o : Zᶜ ∈ 𝓝 g := hZ.isOpen_compl.mem_nhds ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.tendsto (by rwa [one_mul]))
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fdL hN)
  obtain ⟨B', hB'p, hB'⟩ := ex_B' F T
  classical
  obtain ⟨P, p1, p2, p3, φ, p4, p5⟩ := hc F M c1 (c3.over (hCM.le.trans (le_sup_left.trans c2))) g⁻¹
    (Gal_anti hCM.le (inv_mem hg)) (B.filter Nat.Prime ∪ B') (fun p hp => by
      rcases Finset.mem_union.1 hp with h | h
      · exact (Finset.mem_filter.1 h).2
      · exact hB'p p h)
  have : P.IsMaximal := p1
  have hML : Gal M ≤ Gal L := Gal_anti (le_sup_left.trans c2)
  have hMN : Gal M ≤ Gal N := Gal_anti (le_sup_right.trans c2)
  have φL : φ ∈ Gal L := by
    have := mul_mem (hML p5) hg
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    simpa using inv_mem this
  have split : loc F P ≤ Gal L := fun h hh => by
    obtain ⟨w, hw, hw'⟩ := exists_mem_weilGroup_inv_mul_mem_gal M hh
    have d := frob_dec p4 hw
    have hwL : w ∈ Gal L := by
      have h1 : (φ ^ deg F P w)⁻¹ * w ∈ Gal L := hML (p3 d)
      have h2 : φ ^ deg F P w ∈ Gal L := zpow_mem φL _
      simpa using mul_mem h2 h1
    simpa using mul_mem hwL (hML hw')
  have hqq : GaloisComparison.qq L P = GaloisComparison.qq F P := by
    obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow₃ hCM.le P
    have h1 := TotallyRealAndCMFunctoriality.fdeg_eq_one_of_splitAt hCM.le p1 split
    rw [AutomorphicRepresentationsGL.relativeResidueDegree₂, hf, Nat.log_pow (one_lt_residueCard₁₃ F P)] at h1
    rw [hf, h1, pow_one]
  have frobL : IsFrob L P φ := ⟨φL, fun x => by
    have := p4.2 x
    rwa [← GaloisComparison.qq, ← hqq] at this⟩
  have avoid : ∀ p ∈ B', (p : Zb) ∉ P := fun p hp => p2 p (Finset.mem_union_right _ hp)
  have hOut : PolarisedDeformation.GreenbergWilesCohomology.Out F T P := hB' P p1 avoid
  have hOv : Ov (placeUnderMaximalIdeal₃ L P) P := ⟨p1, rfl⟩
  have hGd : Gd F T (placeUnderMaximalIdeal₃ L P) := fun P' hP' => by
    have : P'.IsMaximal := hP'.1
    obtain ⟨s, hs, e⟩ := trans_primes L P P' (hP'.2.symm ▸ rfl)
    refine ⟨fun P'' hP'' ⟨t, ht, e'⟩ => hOut P'' hP'' ⟨s⁻¹ * t, (Gal F).mul_mem ((Gal F).inv_mem (Gal_anti hCM.le hs)) ht, ?_⟩,
      fun x hx => ?_⟩
    · rw [mul_smul, ← e', e, inv_smul_smul]
    · have hx1 : s⁻¹ * x * s ∈ loc F P := ⟨by
          show (s⁻¹ * x * s) • P = P
          have hx0 : x • P' = P' := hx.1
          rw [mul_smul, mul_smul, ← e, hx0, e, inv_smul_smul],
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (Gal_anti hCM.le hs)) hx.2) (Gal_anti hCM.le hs)⟩
      have := split hx1
      have := (Gal L).mul_mem ((Gal L).mul_mem hs this) ((Gal L).inv_mem hs)
      simpa [mul_assoc] using this
  have hZφ := hfrob (placeUnderMaximalIdeal₃ L P) P φ hGd hOv (fun p hp hpr => p2 p (Finset.mem_union_left _
    (Finset.mem_filter.2 ⟨hp, hpr⟩))) frobL
  have := hs (hMN p5)
  simp only [Set.mem_preimage, inv_mul_cancel_right] at this
  exact this hZφ
end
end TameTaylorWilesSystems.CommonEigenvectors

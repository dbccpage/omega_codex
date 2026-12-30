import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InfinitelyManyPrimes
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryFieldData
open ArtinGalois.Data (sqrtF I1 I2 I3 Over LieOverSamePlace UnrIn SplitIn InertIn)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

lemma mem_sqrt (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.mem_adjoin_simple_self ℚ _

lemma sq_ne {a : ℚ} (ha : a ≠ 0) : ArtinGalois.Data.sq a ≠ 0 := fun h => by
  have e := ArtinGaloisProofs.b1_i3inf.sq_sq a
  rw [h, zero_pow two_ne_zero] at e
  exact ha ((algebraMap ℚ Qb).injective (by rw [← e, map_zero]))

lemma hkE (d2 : I2 d1) : sqrtF (-(d2.q1 : ℚ)) ≤ d2.k := le_sup_left.trans le_sup_left
lemma hk2 (d2 : I2 d1) : sqrtF (-(d2.q2 : ℚ)) ≤ d2.k := le_sup_right.trans le_sup_left
lemma hk3 (d2 : I2 d1) : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ d2.k := le_sup_right
lemma hk' (d2 : I2 d1) : d2.k ≤ d1.L ⊔ d2.k' := le_sup_left.trans le_sup_right

lemma fix_k {g : G} (h1 : g (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)))
    (h2 : g (ArtinGalois.Data.sq (-(d2.q2 : ℚ))) = ArtinGalois.Data.sq (-(d2.q2 : ℚ)))
    (h3 : g (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) = ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) : g ∈ Gal d2.k :=
  mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.2 h1, ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.2 h2⟩,
    ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.2 h3⟩

lemma pow_two_map_sqrt (g : G) (a : ℚ) : (g ^ 2) (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  rcases ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg g a with h | h
  · rw [pow_two, AlgEquiv.mul_apply, h, h]
  · rw [pow_two, AlgEquiv.mul_apply, h, map_neg, h, neg_neg]

lemma deg (hu : UnrIn (d1.L ⊔ d2.k') p) (hi : InertIn (sqrtF ((d2.l1 : ℚ) * d2.l2)) p) {P : Ideal Zb} (hP : Over p P) :
    DworkFamily.St.qN d2.k P = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have := hP.1
  have := CharactersWithLocalConditions.nf ⊥
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob ⊥ P
  have hD : φ ∈ Dec P := CharactersWithLocalConditions.frob_Dec hφ
  have hI : Ine P ≤ Gal d2.k := (ArtinGaloisProofs.RelativeIndexOrder.inertia_le_gal_of_unramified hu hP).trans (Gal_anti (hk' d2))
  have h2k : φ ^ 2 ∈ Gal d2.k := fix_k (pow_two_map_sqrt φ _) (pow_two_map_sqrt φ _) (pow_two_map_sqrt φ _)
  have h1 : φ ∉ Gal d2.k := fun hk => by
    obtain ⟨hl1, hl2⟩ := And.intro d2.prime.2.2.1 d2.prime.2.2.2
    obtain ⟨σ, -, -, hσ⟩ := ArtinGaloisProofs.b1_i3inf.exists_galois_fix_sqrt_neg_sqrt_mul d2
    obtain ⟨g, hgD, hg⟩ := hi.2 P hP.1 hP.2 σ
    obtain ⟨j, i, hi', n, hn, e⟩ := CharactersWithLocalConditions.cyc d2.k bot_le hφ (AutomorphyLiftingStatement.Gal_bot g) hgD
    have hgk : g ∈ Gal d2.k := by
      rw [e]; exact mul_mem (mul_mem (pow_mem hk j) (hI hi'.1)) hn
    have e2 := hg _ (mem_sqrt _)
    rw [ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.1 (Gal_anti (hk3 d2) hgk), hσ] at e2
    have hne : ((d2.l1 : ℚ) * d2.l2) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hl1.ne_zero) (by exact_mod_cast hl2.ne_zero)
    exact sq_ne hne (self_eq_neg.1 e2)
  show Nat.card _ = p ^ 2
  refine ArtinGaloisProofs.RelativeIndexOrder.card_eq inferInstance hP.1 hp hP.2 hI hφ two_pos h2k fun j hj hmem => ?_
  rcases j with _ | _ | j
  · omega
  · exact absurd (by simpa using hmem) h1
  · omega

lemma exists_sigma (d2 : I2 d1) : ∃ σ : G, σ (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∧
    σ (ArtinGalois.Data.sq (-(d2.q2 : ℚ))) = -ArtinGalois.Data.sq (-(d2.q2 : ℚ)) := by
  obtain ⟨hq1, hq2, -, -⟩ := d2.prime
  have hd := d2.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hd
  have n : ¬ d2.q1 ∣ d2.q2 := fun h => absurd ((Nat.prime_dvd_prime_iff_eq hq1 hq2).1 h) (by tauto)
  have p1 : (0 : ℚ) < d2.q1 := by exact_mod_cast hq1.pos
  have p2 : (0 : ℚ) < d2.q2 := by exact_mod_cast hq2.pos
  have e : -(d2.q1 : ℚ) * -(d2.q2 : ℚ) = ((d2.q1 * d2.q2 : ℕ) : ℚ) := by push_cast; ring
  have hns : ¬ IsSquare (-(d2.q1 : ℚ) * -(d2.q2 : ℚ)) := by
    rw [e, Rat.isSquare_natCast_iff]; exact ArtinGaloisProofs.b1_i3inf.not_sq_prime_mul hq1 n
  obtain ⟨σ, h1, -, h3⟩ := ArtinGaloisProofs.b1_i3inf.exists_g (-(d2.q1 : ℚ)) (-(d2.q1 : ℚ)) (-(d2.q2 : ℚ))
    (fun h => by have := h.nonneg; linarith) hns hns
    (fun h => by have := h.nonneg; nlinarith [mul_pos p1 (mul_pos p1 p2)])
  exact ⟨σ, h1, h3⟩

omit [Fact p.Prime] in
lemma not_same (hu : UnrIn (d1.L ⊔ d2.k') p) (hs : SplitIn (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) p)
    {P : Ideal Zb} (hP : Over p P) {σ : G} (hσ : σ (ArtinGalois.Data.sq (-(d2.q2 : ℚ))) = -ArtinGalois.Data.sq (-(d2.q2 : ℚ))) :
    ¬ LieOverSamePlace d2.k P (σ • P) := by
  intro e
  have := hP.1
  have := CharactersWithLocalConditions.nf ⊥
  have hI : Ine P ≤ Gal d2.k := (ArtinGaloisProofs.RelativeIndexOrder.inertia_le_gal_of_unramified hu hP).trans (Gal_anti (hk' d2))
  let w : TameTaylorWilesSystems.Pl d2.k := ⟨P.under (𝓞 d2.k), inferInstance, CharactersWithLocalConditions.under_ne_bot d2.k P⟩
  have hσP : (σ • P).IsMaximal := ArtinGaloisProofs.RelativeIndexOrder.max_smul σ hP.1
  obtain ⟨τ, hτ, hτe⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (w := w) ⟨hP.1, rfl⟩ ⟨hσP, e.symm⟩
  have hd : τ⁻¹ * σ ∈ Dec P := by
    show (τ⁻¹ * σ) • P = P
    rw [mul_smul, hτe, inv_smul_smul]
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob ⊥ P
  obtain ⟨j, i, hi, n, hn, e2⟩ := CharactersWithLocalConditions.cyc d2.k bot_le hφ (AutomorphyLiftingStatement.Gal_bot _) hd
  have hφ2 : φ ∈ Gal (sqrtF (-(d2.q2 : ℚ))) := ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.2 (by
    simpa using hs P hP.1 hP.2 φ (CharactersWithLocalConditions.frob_Dec hφ) 1 _ (le_sup_right (a := d2.E) (mem_sqrt _)))
  have h := (show τ⁻¹ * σ ∈ Gal (sqrtF (-(d2.q2 : ℚ))) by
    rw [e2]
    exact mul_mem (mul_mem (pow_mem hφ2 j) (Gal_anti (hk2 d2) (hI hi.1))) (Gal_anti (hk2 d2) hn))
  have hτi := ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.1 (Gal_anti (hk2 d2) (inv_mem hτ))
  rw [ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂, AlgEquiv.mul_apply, hσ, map_neg, hτi] at h
  have hq2 := d2.prime.2.1
  exact sq_ne (neg_ne_zero.2 (by exact_mod_cast hq2.ne_zero)) (self_eq_neg.1 h.symm)

lemma i3_nonempty (h7 : 7 ≤ p) (hu : UnrIn (d1.L ⊔ d2.k') p) (hc : Nat.Coprime p (Module.finrank ℚ d1.L))
    (hs : SplitIn (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) p) (hi : InertIn (sqrtF ((d2.l1 : ℚ) * d2.l2)) p) :
    Nonempty (I3 p d1 d2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  let j0 : Qb →ₐ[ℚ] DworkFamily.St.Ql p := IsAlgClosed.lift
  obtain ⟨P, hPm, hpP, hind⟩ := EllipticTateModule.DihedralCaseInduction.exists_P (j0 : Qb →+* DworkFamily.St.Ql p)
  obtain ⟨σ, hσ1, hσ2⟩ := exists_sigma d2
  have hO : Over p P := ⟨hPm, hpP⟩
  have hO' : Over p (σ • P) := ⟨ArtinGaloisProofs.RelativeIndexOrder.max_smul σ hPm, by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      show σ⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb σ⁻¹) p]; exact hpP⟩
  have hσE : σ ∈ Gal d2.E := ArtinGaloisProofs.b1_i3inf.mem_gal_sqrtField_iff₂.2 hσ1
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  exact ⟨⟨p / 2, by omega, h7, hu, hc, hs, hi, ι, (j0 : Qb →+* DworkFamily.St.Ql p), P, hind, P, σ • P, hO, hO',
    rfl, (AutomorphyLiftingStatement.Same.under ⟨σ, hσE, rfl⟩).symm, not_same hu hs hO hσ2, deg hu hi hO, deg hu hi hO'⟩⟩

end ArtinGaloisProofs.AuxiliaryFieldData

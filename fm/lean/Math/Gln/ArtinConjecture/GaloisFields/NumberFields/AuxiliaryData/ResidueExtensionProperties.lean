import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueDegree
set_option autoImplicit false
open scoped NumberField Pointwise
open NumberField
noncomputable section
namespace ArtinGaloisProofs.RelativeIndexOrder
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)

lemma sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

lemma sqrtField_mul_le {a b : ℚ} {F : Fld} (ha : sqrtF a ≤ F) (hb : sqrtF b ≤ F) : sqrtF (a * b) ≤ F := by
  have m1 : ArtinGalois.Data.sq a ∈ F := ha (IntermediateField.mem_adjoin_simple_self ℚ _)
  have m2 : ArtinGalois.Data.sq b ∈ F := hb (IntermediateField.mem_adjoin_simple_self ℚ _)
  have e : ArtinGalois.Data.sq (a * b) ^ 2 = (ArtinGalois.Data.sq a * ArtinGalois.Data.sq b) ^ 2 := by rw [mul_pow, sq_spec, sq_spec, sq_spec, map_mul]
  refine IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ?_)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;> rw [SetLike.mem_coe, e]
  · exact mul_mem m1 m2
  · exact neg_mem (mul_mem m1 m2)

lemma unrIn_of {F : Fld} {l : ℕ} (h : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Ine Q ≤ Gal F) :
    UnrIn F l := by
  intro P hP hl g hg σ x hx
  have hQ : AutomorphyLiftingStatement.Same ⊥ P (σ⁻¹ • P) := ⟨σ⁻¹, AutomorphyLiftingStatement.Gal_bot _, rfl⟩
  have hm : (σ⁻¹ • P).IsMaximal := ArtinGaloisProofs.RelativeIndexOrder.max_smul σ⁻¹ hP
  have h1 : σ⁻¹ * g * σ ∈ CharactersWithLocalConditions.Ine (σ⁻¹ • P) := AutomorphyLiftingStatement.mem_Ine_smul.2 (by
    convert (show g ∈ CharactersWithLocalConditions.Ine P from hg) using 1
    group)
  have h2 := CharactersWithLocalConditions.mem_Gal.1 (h _ hm (hQ.nat hl) h1) x hx
  have := congrArg σ h2
  simpa [AlgEquiv.mul_apply] using this

lemma inertia_le_gal_of_unramified {F : Fld} {l : ℕ} (h : UnrIn F l) {P : Ideal Zb} (hP : Over l P) : Ine P ≤ Gal F :=
  fun g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => by simpa using h P hP.1 hP.2 g hg 1 x hx

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}

lemma plusField_le_baseField : d2.kp ≤ d2.k := by
  have a : sqrtF (-(d2.q1 : ℚ)) ≤ d2.k := le_sup_left.trans le_sup_left
  have b : sqrtF (-(d2.q2 : ℚ)) ≤ d2.k := le_sup_right.trans le_sup_left
  refine sup_le ?_ le_sup_right
  have := sqrtField_mul_le a b
  rwa [neg_mul_neg] at this

lemma inertia_le_gal_k (d : I3 p d1 d2) {P : Ideal Zb} (hP : Over p P) : Ine P ≤ Gal d2.k :=
  (inertia_le_gal_of_unramified d.unr hP).trans (CharactersWithLocalConditions.Gal_anti (le_sup_left.trans le_sup_right : d2.k ≤ d1.L ⊔ d2.k'))

lemma Ine_le_Gal_kk (d : I7 d6) {P : Ideal Zb} (hP : Over p P) : Ine P ≤ Gal d.kk := by
  intro g hg
  have hk := inertia_le_gal_k d3 hP hg
  have hkp : g ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti plusField_le_baseField hk
  exact AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨hk, AutomorphyLiftingStatement.mem_Gal_sup.2
    ⟨CharactersWithLocalConditions.mem_Gal.2 (d.split2 P hP g ⟨CharactersWithLocalConditions.Ine_le_Dec P hg, hkp⟩), CharactersWithLocalConditions.mem_Gal.2 (d.unr3 P hP g ⟨hg, hkp⟩)⟩⟩

lemma residueCard_kk (d : I7 d6) {P : Ideal Zb} (hP : Over p P) (hv : DworkFamily.St.qN d2.k P = p ^ 2) :
    DworkFamily.St.qN d.kk P = p ^ (2 * d.n0) := by
  have hp : p.Prime := Fact.out
  have := hP.1
  have := CharactersWithLocalConditions.nf ⊥
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob ⊥ P
  have hD : φ ∈ DecompositionGroupAt P := CharactersWithLocalConditions.frob_Dec hφ
  have h2k : φ ^ 2 ∈ Gal d2.k := pow_mem_of_card inferInstance hP.1 hp hP.2 (inertia_le_gal_k d3 hP) hφ hv
  have h2 : φ ^ 2 ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti plusField_le_baseField h2k
  have h1 : φ ∉ Gal d2.kp := fun h => by
    have hk : φ ∈ Gal d2.k := by
      refine AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_, (AutomorphyLiftingStatement.mem_Gal_sup.1 h).2⟩
      simpa using d3.split P hP.1 hP.2 φ hD 1 x hx
    have := card_le_of_mem inferInstance hP.1 hp hP.2 hφ one_pos (by rwa [pow_one])
    rw [show Nat.card _ = p ^ 2 from hv, pow_one] at this
    have := Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by norm_num)
    rw [pow_one] at this
    omega
  have heven : ∀ j : ℕ, φ ^ j ∈ Gal d2.kp → 2 ∣ j := fun j hj => by
    by_contra hne
    obtain ⟨i, rfl⟩ : Odd j := Nat.not_even_iff_odd.1 (fun h => hne (even_iff_two_dvd.1 h))
    rw [pow_succ, pow_mul] at hj
    exact h1 ((Subgroup.mul_mem_cancel_left _ (pow_mem h2 i)).1 hj)
  have hle3 : d2.kp ≤ d.s3 := d.st3.1.1
  have fd2 : FiniteDimensional ℚ d.s2 := d.st2.1.2.1
  have fd3 : FiniteDimensional ℚ d.s3 := d.st3.1.2.1
  have hidx : (Gal d.s3).relIndex (Gal d2.kp) = d.n0 := relIndex_eq inferInstance hle3 d.deg3
  have hgen : ∀ σ ∈ Gal d2.kp, ∃ r : ℕ, ((φ ^ 2) ^ r)⁻¹ * σ ∈ Gal d.s3 := by
    intro σ hσ
    obtain ⟨g, ⟨hgD, hgK⟩, hg⟩ := d.inert3 P hP σ hσ
    obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc (d2.k ⊔ d.s3) bot_le hφ (AutomorphyLiftingStatement.Gal_bot g) hgD
    obtain ⟨hnk, hn3⟩ := AutomorphyLiftingStatement.mem_Gal_sup.1 hn
    have hik : i ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti plusField_le_baseField (inertia_le_gal_k d3 hP hi.1)
    have hnp : n ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti plusField_le_baseField hnk
    have hj : φ ^ j ∈ Gal d2.kp := by
      rw [← Subgroup.mul_mem_cancel_right _ hik, ← Subgroup.mul_mem_cancel_right _ hnp, ← e]
      exact hgK
    obtain ⟨r, rfl⟩ := heven j hj
    refine ⟨r, ?_⟩
    have a : g⁻¹ * σ ∈ Gal d.s3 := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      rw [AlgEquiv.mul_apply, ← hg x hx]
      exact g.symm_apply_apply x
    have b : i * n ∈ Gal d.s3 := mul_mem (CharactersWithLocalConditions.mem_Gal.2 (d.unr3 P hP i ⟨hi.1, hik⟩)) hn3
    have := mul_mem b a
    rw [← pow_mul]
    convert this using 1
    rw [e]
    group
  obtain ⟨hn0, hmin⟩ := order_mod h2 (by rw [hidx]; exact d.n0p.ne_zero) hgen
  rw [hidx] at hn0 hmin
  rw [← pow_mul] at hn0
  have hmk : φ ^ (2 * d.n0) ∈ Gal d.kk := by
    have hk : φ ^ (2 * d.n0) ∈ Gal d2.k := by rw [pow_mul]; exact pow_mem h2k _
    exact AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨hk, AutomorphyLiftingStatement.mem_Gal_sup.2
      ⟨CharactersWithLocalConditions.mem_Gal.2 (d.split2 P hP _ ⟨pow_mem hD _, CharactersWithLocalConditions.Gal_anti plusField_le_baseField hk⟩), hn0⟩⟩
  have fdk : FiniteDimensional ℚ d.kk := AutomorphyLiftingStatement.fd_sup inferInstance (AutomorphyLiftingStatement.fd_sup fd2 fd3)
  refine card_eq fdk hP.1 hp hP.2 (Ine_le_Gal_kk d hP) hφ (Nat.mul_pos two_pos d.n0p.pos) hmk fun j hj hmem => ?_
  obtain ⟨hk, hkk⟩ := AutomorphyLiftingStatement.mem_Gal_sup.1 hmem
  obtain ⟨i, rfl⟩ := heven j (CharactersWithLocalConditions.Gal_anti plusField_le_baseField hk)
  have h3 := (AutomorphyLiftingStatement.mem_Gal_sup.1 hkk).2
  rw [pow_mul] at h3
  exact Nat.mul_le_mul_left 2 (hmin i (by omega) h3)

end ArtinGaloisProofs.RelativeIndexOrder

namespace ArtinGalois.BNodes2
open ArtinGalois.Data

theorem twoStepTowerUnramifiedClaims_holds : TwoStepTowerUnramifiedClaims := by
  intro p _ d1 d2 d3 d4 d5 d6 d7
  refine ⟨ArtinGaloisProofs.RelativeIndexOrder.unrIn_of fun Q hQ hl => ArtinGaloisProofs.RelativeIndexOrder.Ine_le_Gal_kk d7 ⟨hQ, hl⟩, fun v hv P hP hs => ?_⟩
  refine ArtinGaloisProofs.RelativeIndexOrder.residueCard_kk d7 hP ?_
  have e : DworkFamily.St.qN d2.k P = DworkFamily.St.qN d2.k v := congrArg (fun I : Ideal (𝓞 d2.k) => Nat.card (𝓞 d2.k ⧸ I)) hs
  rw [e]
  rcases List.mem_pair.1 hv with rfl | rfl
  · exact d3.deg0
  · exact d3.deg1

end ArtinGalois.BNodes2

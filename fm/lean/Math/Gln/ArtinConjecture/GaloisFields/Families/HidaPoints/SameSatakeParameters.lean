import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangePoints
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ClassicalPointInjectivity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open ArtinGalois.Fam Filter Polynomial ArtinSoluble.Z
open DworkFamily.St (Ql)

theorem esymm_eq {a a' : Multiset ℂ} {N : ℕ} (ha : a.card = N) (ha' : a'.card = N)
    (h : ∀ i, 0 < i → i ≤ N → a.esymm i = a'.esymm i) : a = a' := by
  have e : (a.map fun t => X - C t).prod = (a'.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, ha']
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · rw [h j hj0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rw [← Polynomial.roots_multiset_prod_X_sub_C a, e, Polynomial.roots_multiset_prod_X_sub_C]

theorem q_pos' {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q w :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

section sat
variable {B : Base} {D : Datum B} {c : Coef B}

theorem sat_eq {n : ℕ} {χ χ' : Arith D} {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (h1 : EvF n χ φ f) (h2 : EvF n χ' φ' f) (w : PlaceOutsideLevel D n) {a a' : Multiset ℂ} (ha : HasSatakeParameters₂ w.1 φ a)
    (ha' : HasSatakeParameters₂ w.1 φ' a') (ca : a.card = D.N) (ca' : a'.card = D.N) : a = a' := by
  refine esymm_eq ca ca' fun i hi hiN => ?_
  have e := (h1.2 w i a hi hiN ha).symm.trans (h2.2 w i a' hi hiN ha')
  have e' := B.iC.symm.injective e
  have hq : ((Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ (i * (D.N - i))) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (q_pos' w.1)))
  exact mul_left_cancel₀ hq e'
theorem same_of {n : ℕ} {χ1 χ2 : Arith D} {φ1 φ2 : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (he1 : EvF n χ1 φ1 f) (he2 : EvF n χ2 φ2 f) {K' : DworkFamily.St.Fld} [NumberField K'] (hle : D.K ≤ K')
    {ψ1 ψ2 : RamanujanSelberg.G K' D.N → ℂ} (hb1 : IsCuspidalBaseChange₃ φ1 ψ1) (hb2 : IsCuspidalBaseChange₃ φ2 ψ2) {π1 π2 : Form} (hi1 : ArtinGalois.ZW.IsOf π1 ψ1)
    (hi2 : ArtinGalois.ZW.IsOf π2 ψ2) : ArtinGalois.ZZ.Same π2 π1 := by
  obtain ⟨pos1, cusp1, odd1, sph1, k1, inf1, rfl⟩ := hi1
  obtain ⟨pos2, cusp2, odd2, sph2, k2, inf2, rfl⟩ := hi2
  refine ⟨fun g => by simp [Form.G], ?_⟩
  have hcof : ∀ᶠ w in cofinite, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w ∧ (∃ a, RamanujanSelberg.Sat w φ1 a) ∧ ∃ a, RamanujanSelberg.Sat w φ2 a :=
    (ArtinGaloisProofs.HeckeFractionField.eventually_cofinite_not_in_union_Rn n).and (hb1.2.2.1.and hb2.2.2.1)
  filter_upwards [(ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite D.K).eventually hcof,
    (ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite K').eventually (hb1.2.2.2.2.and hb2.2.2.2.2)] with v ⟨hg, ⟨a, hs1⟩, ⟨a', hs2⟩⟩ ⟨h1, h2⟩
  have e : a = a' := sat_eq he1 he2 ⟨_, hg⟩ (ArtinSoluble.Main.LayerFamilies.satAt hb1.1 hb1.2.2.1 hs1)
    (ArtinSoluble.Main.LayerFamilies.satAt hb2.1 hb2.2.2.1 hs2) hs1.1 hs2.1
  subst e
  have d := ArtinSoluble.Main.LayerFamilies.ovDeg hle v
  have s1 := h1 _ _ _ d hs1
  have s2 := h2 _ _ _ d hs2
  obtain ⟨-, e1, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := ⟨K', ⟨D.N, pos1, ψ1, cusp1⟩, 0, odd1, sph1, k1, inf1⟩) rfl
    (ArtinSoluble.Main.LayerFamilies.satAt hb1.2.1 hb1.2.2.2.1 s1)
  obtain ⟨-, e2, -, -⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt (π := ⟨K', ⟨D.N, pos2, ψ2, cusp2⟩, 0, odd2, sph2, k2, inf2⟩) rfl
    (ArtinSoluble.Main.LayerFamilies.satAt hb2.2.1 hb2.2.2.2.1 s2)
  rw [one_smul]
  exact e1.trans e2.symm
end sat
end ArtinGaloisProofs.IwasawaFiniteOrderFactorization

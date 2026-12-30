import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.SatakeProductUnit
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentOldform
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

variable {B : Base}

theorem coefficients_contain_values_of_baseChange {D D' : Datum B} {c : Coef B} (hS' : WeightRingProperties) (hT : BaseChangeTowerProperties) (hK : D.K ≤ D'.K) (hR : Reach D.K D'.K)
    (hS0p : D'.S0p) {χ : Arith D} (hδ : χ.δ = 1) (hμO : ∀ g, (χ.μ g : Ql B.p) ∈ Oof B c.Ep)
    {χ' : Arith D'} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {y : bT D' c →+* Ql B.p}
    (hlim : LimOf χ' y fun _ => φ') (hy : ∀ t, y t ∈ Oof B c.Ep) (hbc : IsCuspidalBaseChange₃ φ φ')
    (hcoef : ∀ w a i, (B.p : 𝓞 D.K) ∉ w.asIdeal → SatAt w φ a → (hp B a).coeff i ∈ Oof B c.Ep)
    (hU : ∀ n (w : PlaceOutsideLevel D n), ArtinGalois.Aut.Unr w.1 φ) : ContainsEigenvalues c χ φ := by
  refine ⟨fun n f hf t => ?_, hμO⟩
  obtain ⟨-, -, hev, -⟩ := hS' B D c
  obtain ⟨g, hg, -⟩ := (hev χ).1
  have hlev : χ.Lev n := fun x => by rw [hδ, MonoidHom.one_apply]
  have hsat : ∀ w : PlaceOutsideLevel D n, ∃ a, HasSatakeParameters₂ w.1 φ a := fun w => by
    obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hU n w
    exact ⟨a, ψ, hψ, hne, ha⟩
  have hpw : ∀ w : PlaceOutsideLevel D n, (B.p : 𝓞 D.K) ∉ w.1.asIdeal := fun w =>
    ArtinGaloisProofs.OffPSatakeIntegrality.off_p w.1 fun ⟨v, hv, h⟩ => w.2 ⟨v, Or.inl hv, h⟩
  have hes : ∀ (w : PlaceOutsideLevel D n) (a : Multiset ℂ) (i : ℕ), HasSatakeParameters₂ w.1 φ a → B.iC.symm (a.esymm i) ∈ Oof B c.Ep :=
    fun w a i ha => by
      rw [ArtinGaloisProofs.OffPSatakeIntegrality.esymm_hp]
      exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (hcoef w.1 a i (hpw w) ha)
  have hodd : Odd B.p := ⟨B.b, B.hp⟩
  induction t using ArtinGaloisProofs.AnchorFamilyExistence.mk_ind with
  | hs s =>
    rw [show f (algebraMap _ _ s) = _ from ((hev χ).2 n hlev).2 g _ hg hf.1 s]
    exact ArtinGaloisProofs.BaseChangeFamilyExistence.weightPoint_mem_integers hδ hμO hg _
  | ha u v hu hv => rw [map_add]; exact add_mem hu hv
  | hm u x hu =>
    rw [map_mul]
    refine mul_mem hu ?_
    rcases x with ⟨w, j⟩ | w
    · obtain ⟨a, ha⟩ := hsat w
      have ev : Even ((j.val + 1) * (B.p - (j.val + 1))) := by
        rcases Nat.even_or_odd (j.val + 1) with he | he
        · exact he.mul_right _
        · exact (Nat.Odd.sub_odd hodd he).mul_left _
      rw [← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, hf.2 w _ a (Nat.succ_pos _) j.2 ha, map_mul]
      refine mul_mem ?_ (hes w a _ ha)
      rw [RamanujanSelberg.q, ArtinGaloisProofs.OffPSatakeIntegrality.sqrt_pow _ _ ev, map_pow, map_natCast]
      exact pow_mem (natCast_mem _ _) _
    · obtain ⟨a, ha⟩ := hsat w
      have hca : a.card = B.p := by obtain ⟨ψ, -, -, hs⟩ := ha; exact hs.1
      have e := congrArg f (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) w)
      rw [map_mul, map_one, ← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, show (lastIndex₂ D).val + 1 = D.N from Nat.sub_add_cancel B.fp.out.pos,
        hf.2 w _ a B.fp.out.pos le_rfl ha] at e
      rw [eq_inv_of_mul_eq_one_right e, Nat.sub_self, mul_zero, pow_zero, one_mul, esN a hca]
      have hx := hes w a B.p ha
      rw [esN a hca] at hx
      exact prod_inv_mem hT hK hR hS0p hlim hy hbc w.1 (hpw w) a ha hx

end ArtinGaloisProofs.CyclicDescentOldform

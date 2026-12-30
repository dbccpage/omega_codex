import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.DecompositionOnSquareRoots

set_option autoImplicit false

open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.DecompositionGroupSplitting
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup gal_le gal_open complexConjugation_mem_gal_plusField)
open ArtinGaloisProofs.DihedralCocycleKernel (dihedralCocycle_one dihedralCocycle_mul dihedralCocycle_inv dihedralCocycle_pow omega_fix)

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}

abbrev F6 (d2 : I2 d1) : Fld := d2.kp ⊔ sqrtF (d2.l1 : ℚ)

lemma omega_iff {g : AbsGaloisRat} : d2.ω g = 1 ↔ g ∈ Gal (sqrtF (d2.l1 : ℚ)) := by
  rw [mem_gal_sqrtField_iff₃]; unfold I2.ω quad; split_ifs with _h <;> simp [_h]

lemma mem_gal_dihedralField_iff (d : I6 d5) {g : AbsGaloisRat} : g ∈ Gal d.Mt ↔ g ∈ Gal (F6 d2) ∧ d.c g = 0 := by
  rw [d.hMt, gal_sup, omega_iff]; tauto

lemma F_le (d : I6 d5) : F6 d2 ≤ d.Mt := fun x hx =>
  (ArtinGaloisProofs.DihedralCocycleKernel.mem_iff_fix _ x).2 fun _ hh => gal_iff.1 ((mem_gal_dihedralField_iff d).1 hh).1 x hx

lemma finiteDimensional_dihedralField (d : I6 d5) : FiniteDimensional ℚ d.Mt := by
  obtain ⟨F1, fd1, hF1⟩ := d.cont
  rw [← InfiniteGalois.isOpen_iff_finite]
  have ho : IsOpen ((Gal (F6 d2 ⊔ F1) : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := gal_open inferInstance
  refine Subgroup.isOpen_mono (H₂ := Gal d.Mt) (fun g hg => ?_) ho
  rw [gal_sup] at hg
  refine (mem_gal_dihedralField_iff d).2 ⟨hg.1, ?_⟩
  have e := hF1 1 (Gal d2.kp).one_mem g hg.2
  rwa [one_mul, dihedralCocycle_one d.cocyc] at e

def cHom (d : I6 d5) : Gal (F6 d2) →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (d.c x)
  map_one' := by simp [dihedralCocycle_one d.cocyc]
  map_mul' x y := by
    have hx := gal_sup.1 x.2
    simp only [Subgroup.coe_mul]
    rw [dihedralCocycle_mul d.cocyc hx.1 hx.2 (gal_sup.1 y.2).1]; rfl

lemma relIndex_p (d : I6 d5) : (Gal d.Mt).relIndex (Gal (F6 d2)) = p := by
  have e : (Gal d.Mt).subgroupOf (Gal (F6 d2)) = (cHom d).ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, mem_gal_dihedralField_iff, MonoidHom.mem_ker]
    change _ ↔ Multiplicative.ofAdd (d.c x) = 1
    rw [ofAdd_eq_one]
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  unfold Subgroup.relIndex
  rw [e, Subgroup.index_ker]
  have : (cHom d).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    obtain ⟨g, hg, hc, hw⟩ := d.onto (Multiplicative.toAdd y) 1 (Or.inl rfl)
    refine ⟨⟨g, gal_sup.2 ⟨hg, omega_iff.1 hw⟩⟩, ?_⟩
    change Multiplicative.ofAdd (d.c g) = y
    rw [hc]; rfl
  rw [this, Subgroup.card_top]
  change Nat.card (ZMod p) = p
  rw [Nat.card_zmod]

lemma finrank_dihedralField (d : I6 d5) : Module.finrank ℚ d.Mt = p * Module.finrank ℚ (F6 d2) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
  change (Gal d.Mt).index = p * (Gal (F6 d2)).index
  rw [← Subgroup.relIndex_mul_index (gal_le (F_le d)), relIndex_p d]

lemma cc_F {cc : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement cc) : cc ∈ Gal (F6 d2) :=
  gal_sup.2 ⟨complexConjugation_mem_gal_plusField hc, ArtinGaloisProofs.DihedralCocycleKernel.cc_l1 hc⟩

lemma totReal_F : TotReal (F6 d2) := fun _ hc x hx => gal_iff.1 (cc_F hc) x hx

lemma totallyReal_dihedralField (d : I6 d5) : TotReal d.Mt := fun _ hc x hx =>
  gal_iff.1 ((mem_gal_dihedralField_iff d).2 ⟨cc_F hc, ArtinGaloisProofs.DihedralCocycleKernel.c_cc d.cocyc d3.ge7 hc⟩) x hx

lemma stab (d : I6 d5) : ∀ g ∈ Gal (F6 d2), ∀ x ∈ d.Mt, g x ∈ d.Mt := by
  intro g hg x hx
  rw [ArtinGaloisProofs.DihedralCocycleKernel.mem_iff_fix] at hx ⊢
  intro t ht
  have htF := (mem_gal_dihedralField_iff d).1 ht
  have hgi := (Gal (F6 d2)).inv_mem hg
  have h1 : g⁻¹ * t ∈ Gal (F6 d2) := (Gal _).mul_mem hgi htF.1
  have hm : g⁻¹ * t * g ∈ Gal d.Mt := by
    refine (mem_gal_dihedralField_iff d).2 ⟨(Gal _).mul_mem h1 hg, ?_⟩
    have a1 := gal_sup.1 h1
    have a2 := gal_sup.1 hgi
    have a3 := gal_sup.1 hg
    have a4 := gal_sup.1 htF.1
    rw [dihedralCocycle_mul d.cocyc a1.1 a1.2 a3.1, dihedralCocycle_mul d.cocyc a2.1 a2.2 a4.1, dihedralCocycle_inv d.cocyc a3.1 a3.2, htF.2]
    ring
  have e := hx _ hm
  simp only [AlgEquiv.mul_apply] at e
  have e2 := congrArg g e
  simpa using e2

lemma gen (d : I6 d5) : ∃ σ ∈ Gal (F6 d2), ∀ g ∈ Gal (F6 d2), ∃ m : ℕ, ∀ x ∈ d.Mt, g x = (σ ^ m) x := by
  obtain ⟨σ, hσ, hc, hw⟩ := d.onto 1 1 (Or.inl rfl)
  have hσF : σ ∈ Gal (F6 d2) := gal_sup.2 ⟨hσ, omega_iff.1 hw⟩
  refine ⟨σ, hσF, fun g hg => ⟨(d.c g).val, fun x hx => ?_⟩⟩
  have hpow := (Gal (F6 d2)).pow_mem hσF (d.c g).val
  have hi := (Gal (F6 d2)).inv_mem hpow
  have hm : (σ ^ (d.c g).val)⁻¹ * g ∈ Gal d.Mt := by
    refine (mem_gal_dihedralField_iff d).2 ⟨(Gal _).mul_mem hi hg, ?_⟩
    have a1 := gal_sup.1 hi
    have a2 := gal_sup.1 hpow
    rw [dihedralCocycle_mul d.cocyc a1.1 a1.2 (gal_sup.1 hg).1, dihedralCocycle_inv d.cocyc a2.1 a2.2,
      dihedralCocycle_pow d.cocyc hσ (omega_iff.1 hw), hc, mul_one, ZMod.natCast_zmod_val]
    ring
  have e := gal_iff.1 hm x hx
  simp only [AlgEquiv.mul_apply] at e
  have e2 := congrArg (σ ^ (d.c g).val) e
  simpa using e2

lemma splitT (d : I6 d5) : ∀ l ∈ d5.T, ∀ P, Over l P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal (F6 d2), ∀ x ∈ d.Mt, g x = x := by
  intro l hl P hP g hg x hx
  obtain ⟨m, hm⟩ := d.triv l (Or.inl hl) P hP
  have hgF := gal_sup.1 hg.2
  have hc : d.c g = 0 := by rw [hm g ⟨hg.1, hgF.1⟩, omega_fix hgF.2]; simp
  exact gal_iff.1 ((mem_gal_dihedralField_iff d).2 ⟨hg.2, hc⟩) x hx

lemma sq1_mem : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d2.k' := ArtinGaloisProofs.DihedralCocycleKernel.l1_le_k' ArtinGaloisProofs.DihedralCocycleKernel.sq_mem

lemma sqrt_l1_mul_l2_mem : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ d2.k := by
  have : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ d2.k := by unfold I2.k; exact le_sup_right
  exact this ArtinGaloisProofs.DihedralCocycleKernel.sq_mem

lemma sq_l1_mul_l2_mem_kp : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ d2.kp := by
  have : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ d2.kp := by unfold I2.kp; exact le_sup_right
  exact this ArtinGaloisProofs.DihedralCocycleKernel.sq_mem

lemma ramified (d : I6 d5) : ∃ l, New p d5.T d5.T' (d1.L ⊔ d2.k') l ∧ ∃ P, Over l P ∧
    ∃ g ∈ Ine P ⊓ Gal (F6 d2), ∃ x ∈ d.Mt, g x ≠ x := by
  refine ⟨d.l6, d.new, ?_⟩
  obtain ⟨P, hP, hnot⟩ := d.ram
  refine ⟨P, hP, ?_⟩
  by_contra hall
  apply hnot
  refine ⟨0, fun g hg => ?_⟩
  have hω : g ∈ Gal (sqrtF (d2.l1 : ℚ)) := mem_gal_sqrtField_iff₃.2 (by
    have := d.new.2.2.2 P hP.1 hP.2 g hg.1 1 (ArtinGalois.Data.sq (d2.l1 : ℚ))
      (le_sup_left (a := d1.L ⊔ d2.k') ((le_sup_right : d2.k' ≤ d1.L ⊔ d2.k') sq1_mem))
    simpa using this)
  have hgF : g ∈ Gal (F6 d2) := gal_sup.2 ⟨hg.2, hω⟩
  have hM : g ∈ Gal d.Mt := gal_iff.2 fun x hx => by
    by_contra hne
    exact hall ⟨g, ⟨hg.1, hgF⟩, x, hx, hne⟩
  simp only [mul_zero, sub_zero]
  exact ((mem_gal_dihedralField_iff d).1 hM).2

lemma four_dvd {N l : ℕ} (h : (l : ZMod (8 * N)) = 1) : (4 : ℤ) ∣ (l : ℤ) - 1 := by
  have h' : ((l : ℤ) : ZMod (8 * N)) = ((1 : ℤ) : ZMod (8 * N)) := by push_cast; exact h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have : (4 : ℤ) ∣ 1 - l := dvd_trans ⟨2 * N, by push_cast; ring⟩ h'
  exact dvd_sub_comm.1 this

lemma decomposition_fixes_Mt (d : I6 d5) : ∀ P, Over p P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, ∀ x ∈ d.Mt, g x = x := by
  intro P hP g hg x hx
  have h1 := d2.prime.2.2.1
  have h2 := d2.prime.2.2.2
  have h12 : d2.l1 ≠ d2.l2 := by
    have h := d2.distinct
    simp at h
    omega
  have nsqQ : ¬ IsSquare ((d2.l1 : ℚ) * d2.l2) := by
    intro hs
    rw [← Nat.cast_mul, Rat.isSquare_natCast_iff] at hs
    exact ArtinGaloisProofs.b1_i3inf.not_sq_prime_mul h1 (fun h => h12 ((Nat.prime_dvd_prime_iff_eq h1 h2).1 h)) hs
  have hin : ∃ h ∈ DecompositionGroupAt P, h (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) = -ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) := by
    obtain ⟨σ, hσ⟩ : ∃ σ : AbsGaloisRat, σ (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) ≠ ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) := by
      by_contra hc
      push Not at hc
      exact nsqQ (ArtinGaloisProofs.b1_i3inf.isSquare_of_fixed hc (ArtinGaloisProofs.b1_i3inf.sq_sq _))
    obtain ⟨h, hh, hht⟩ := d3.inert.2 P hP.1 hP.2 σ
    refine ⟨h, hh, ?_⟩
    rw [hht _ ArtinGaloisProofs.DihedralCocycleKernel.sq_mem]
    exact (ArtinGaloisProofs.b1_i3inf.apply_sqrt_eq_or_eq_neg σ _).resolve_left hσ
  have hunr : ∀ g ∈ Ine P, g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) ∧
      g (ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) = ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) := by
    intro g hg
    have m1 := (le_sup_right : d2.k' ≤ d1.L ⊔ d2.k') sq1_mem
    have m2 := (le_sup_right : d2.k' ≤ d1.L ⊔ d2.k') (ArtinGaloisProofs.DihedralCocycleKernel.k_le_k' sqrt_l1_mul_l2_mem)
    have e1 := d3.unr P hP.1 hP.2 g hg 1 _ m1
    have e2 := d3.unr P hP.1 hP.2 g hg 1 _ m2
    simp only [AlgEquiv.one_apply] at e1 e2
    exact ⟨e1, e2⟩
  have hω : g ∈ Gal (sqrtF (d2.l1 : ℚ)) := mem_gal_sqrtField_iff₃.2 (split_l1 d3.ge7 h1 h2
    (four_dvd d2.cong.2.2.1) (four_dvd d2.cong.2.2.2) hP.1 hP.2 hunr hin hg.1 (gal_iff.1 hg.2 _ sq_l1_mul_l2_mem_kp))
  obtain ⟨m, hm⟩ := d.triv p (Or.inr rfl) P hP
  have hc : d.c g = 0 := by rw [hm g hg, omega_fix hω]; simp
  exact gal_iff.1 ((mem_gal_dihedralField_iff d).2 ⟨gal_sup.2 ⟨hg.2, hω⟩, hc⟩) x hx

theorem claims (d : I6 d5) : d.Claims := by
  have := finiteDimensional_dihedralField d
  refine ⟨⟨⟨F_le d, finiteDimensional_dihedralField d, totReal_F, totallyReal_dihedralField d, ⟨p, Fact.out, finrank_dihedralField d⟩, stab d, gen d⟩,
    splitT d, ramified d⟩, decomposition_fixes_Mt d, totallyReal_dihedralField d⟩

end ArtinGaloisProofs.DecompositionGroupSplitting

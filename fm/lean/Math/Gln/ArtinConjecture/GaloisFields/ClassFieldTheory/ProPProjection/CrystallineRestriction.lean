import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ProPProjection.PrimeToPIndex

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CharacterProPProjection

open DworkFamily.St

variable {p : ℕ} [Fact p.Prime]

def sc (u : (Ql p)ˣ) : GL (Fin 1) (Ql p) :=
  Units.map (algebraMap (Ql p) (Matrix (Fin 1) (Fin 1) (Ql p))).toMonoidHom u

theorem sc_val (u : (Ql p)ˣ) : (sc u).val 0 0 = (u : Ql p) := by
  simp [sc, Matrix.algebraMap_eq_diagonal]

open Classical in
def cu (m : ℕ) (ν : Rep p 1) (g : AbsGaloisRat) : (Ql p)ˣ :=
  if h : nr m (sa ν g) ≠ 0 then Units.mk0 _ h else 1

theorem coe_nearestRootUnit {m : ℕ} {ν : Rep p 1} {g : AbsGaloisRat} (h : nr m (sa ν g) ≠ 0) :
    (cu m ν g : Ql p) = nr m (sa ν g) := by
  unfold cu; rw [dif_pos h]; rfl

def nearestRootInvChar (m : ℕ) (ν : Rep p 1) : Rep p 1 := fun g => sc (cu m ν g)⁻¹

def proPPartChar (m : ℕ) (ν : Rep p 1) : Rep p 1 := fun g => ν g * nearestRootInvChar m ν g

theorem nearestRootInvChar_val (m : ℕ) (ν : Rep p 1) (g : AbsGaloisRat) : (nearestRootInvChar m ν g).val 0 0 = ((cu m ν g : Ql p))⁻¹ := by
  simp only [nearestRootInvChar]; rw [sc_val]; simp

theorem proPPartChar_val (m : ℕ) (ν : Rep p 1) (g : AbsGaloisRat) :
    (proPPartChar m ν g).val 0 0 = sa ν g * ((cu m ν g : Ql p))⁻¹ := by
  simp only [proPPartChar]; rw [glOne_mul_entry₂, nearestRootInvChar_val]; rfl

structure Hyp (Mf : Fld) (ν : Rep p 1) (m : ℕ) : Prop where
  rep : IsRep Mf ν
  m0 : 0 < m
  mc : Nat.Coprime m p
  mn : ∀ g ∈ Gal Mf, ‖sa ν g ^ m - 1‖ < 1

section
variable {Mf : Fld} {ν : Rep p 1} {m : ℕ} (H : Hyp Mf ν m)
include H

theorem near {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : nr m (sa ν g) ^ m = 1 ∧ ‖sa ν g - nr m (sa ν g)‖ < 1 := by
  obtain ⟨ζ, h1, h2⟩ := exists_near H.m0 (H.mn g hg)
  exact nr_spec h1 h2

theorem nr_ne {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : nr m (sa ν g) ≠ 0 := by
  intro h0
  have := (near H hg).1
  rw [h0, zero_pow H.m0.ne'] at this
  exact zero_ne_one this

theorem cu_pow_eq_one_and_norm_sub_lt_one {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : (cu m ν g : Ql p) ^ m = 1 ∧ ‖sa ν g - cu m ν g‖ < 1 := by
  rw [coe_nearestRootUnit (nr_ne H hg)]; exact near H hg

theorem norm_nearestRootUnit {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : ‖(cu m ν g : Ql p)‖ = 1 := norm_root H.m0 (cu_pow_eq_one_and_norm_sub_lt_one H hg).1

theorem nearestRootUnit_mul {g h : AbsGaloisRat} (hg : g ∈ Gal Mf) (hh : h ∈ Gal Mf) :
    (cu m ν (g * h) : Ql p) = cu m ν g * cu m ν h := by
  have hgh := (Gal Mf).mul_mem hg hh
  rw [coe_nearestRootUnit (nr_ne H hgh), coe_nearestRootUnit (nr_ne H hg), coe_nearestRootUnit (nr_ne H hh), sa_mul H.rep hg hh]
  exact nr_mul H.mc H.m0 (near H hg).1 (near H hg).2 (near H hh).1 (near H hh).2

theorem cu_eq_one_of_mem_UU {g : AbsGaloisRat} (hu : g ∈ CharacterCongruentOneSubgroup H.rep) : (cu m ν g : Ql p) = 1 := by
  rw [coe_nearestRootUnit (nr_ne H hu.1)]; exact nr_one H.mc hu.2

theorem nearestRootInvChar_eq_one_of_mem {g : AbsGaloisRat} (hu : g ∈ CharacterCongruentOneSubgroup H.rep) : nearestRootInvChar m ν g = 1 := by
  apply glOne_ext₂; simp [nearestRootInvChar_val, cu_eq_one_of_mem_UU H hu]

theorem nearestRootInvChar_eq_of_inv_mul_mem {g h : AbsGaloisRat} (hg : g ∈ Gal Mf) (hu : g⁻¹ * h ∈ CharacterCongruentOneSubgroup H.rep) : nearestRootInvChar m ν h = nearestRootInvChar m ν g := by
  have key : (cu m ν h : Ql p) = cu m ν g := by
    calc (cu m ν h : Ql p) = cu m ν (g * (g⁻¹ * h)) := by rw [mul_inv_cancel_left]
      _ = cu m ν g * cu m ν (g⁻¹ * h) := nearestRootUnit_mul H hg hu.1
      _ = cu m ν g := by rw [cu_eq_one_of_mem_UU H hu, mul_one]
  apply glOne_ext₂
  rw [nearestRootInvChar_val, nearestRootInvChar_val, key]

variable [FiniteDimensional ℚ Mf]

theorem continuousOn_nearestRootInvChar : ContinuousOn (fun g => (nearestRootInvChar m ν g).val) (Gal Mf) := by
  intro g hg
  apply ContinuousAt.continuousWithinAt
  have hO : IsOpen {h : AbsGaloisRat | g⁻¹ * h ∈ CharacterCongruentOneSubgroup H.rep} := (isOpen_characterCongruentOneSubgroup H.rep).preimage (continuous_const_mul g⁻¹)
  have hmem : g ∈ {h : AbsGaloisRat | g⁻¹ * h ∈ CharacterCongruentOneSubgroup H.rep} := by
    show g⁻¹ * g ∈ CharacterCongruentOneSubgroup H.rep
    rw [inv_mul_cancel]; exact (CharacterCongruentOneSubgroup H.rep).one_mem
  refine (continuousAt_const (y := (nearestRootInvChar m ν g).val)).congr ?_
  filter_upwards [hO.mem_nhds hmem] with h hh
  rw [nearestRootInvChar_eq_of_inv_mul_mem H hg hh]

theorem isRep_nearestRootInvChar : IsRep Mf (nearestRootInvChar m ν) := by
  refine ⟨fun a ha b hb => ?_, continuousOn_nearestRootInvChar H⟩
  apply glOne_ext₂
  rw [glOne_mul_entry₂, nearestRootInvChar_val, nearestRootInvChar_val, nearestRootInvChar_val, nearestRootUnit_mul H ha hb, mul_inv]

theorem isRep_proPPartChar : IsRep Mf (proPPartChar m ν) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · apply glOne_ext₂
    rw [glOne_mul_entry₂, proPPartChar_val, proPPartChar_val, proPPartChar_val, sa_mul H.rep ha hb, nearestRootUnit_mul H ha hb, mul_inv]
    ring
  · have e : (fun g => (proPPartChar m ν g).val) = fun g => (ν g).val * (nearestRootInvChar m ν g).val := by
      funext g; simp [proPPartChar]
    rw [e]; exact H.rep.2.mul (continuousOn_nearestRootInvChar H)

theorem norm_proPPartChar_sub_one_lt_one {g : AbsGaloisRat} (hg : g ∈ Gal Mf) : ‖(proPPartChar m ν g).val 0 0 - 1‖ < 1 := by
  rw [proPPartChar_val]
  have hc := cu_pow_eq_one_and_norm_sub_lt_one H hg
  have hn := norm_nearestRootUnit H hg
  have h0 : (cu m ν g : Ql p) ≠ 0 := Units.ne_zero _
  have e : sa ν g * (cu m ν g : Ql p)⁻¹ - 1 = (sa ν g - cu m ν g) / cu m ν g := by field_simp
  rw [e, norm_div, hn, div_one]; exact hc.2

theorem proPPartChar_eq_one_of_pow_eq_one {g : AbsGaloisRat} (hg : g ∈ Gal Mf) {n : ℕ} (hnc : Nat.Coprime n p) (hν : ν g ^ n = 1) :
    proPPartChar m ν g = 1 := by
  have ha : sa ν g ^ n = 1 := by
    have h := glOne_pow_entry (ν g) n
    rw [hν] at h
    unfold sa; rw [← h]; simp
  apply glOne_ext₂
  have hp := norm_proPPartChar_sub_one_lt_one H hg
  rw [proPPartChar_val] at hp ⊢
  simp only [Units.val_one, Matrix.one_apply_eq]
  refine uniq (m := n * m) (Nat.Coprime.mul_left hnc H.mc) ?_ hp
  rw [mul_pow, inv_pow, pow_mul, ha, one_pow, one_mul, mul_comm n m, pow_mul, (cu_pow_eq_one_and_norm_sub_lt_one H hg).1, one_pow,
    inv_one]

theorem proPPartChar_conj_eq_inv {g c : AbsGaloisRat} (hg : g ∈ Gal Mf) (hc : ν (c * g * c) = (ν g)⁻¹) :
    proPPartChar m ν (c * g * c) = (proPPartChar m ν g)⁻¹ := by
  have hs : sa ν (c * g * c) = (sa ν g)⁻¹ := by
    unfold sa; rw [hc]; exact eq_inv_of_mul_eq_one_right (glOne_entry_mul_inv_entry₂ (ν g))
  have hnr : nr m (sa ν (c * g * c)) = (nr m (sa ν g))⁻¹ := by
    rw [hs]; exact nr_inv H.mc H.m0 (near H hg).1 (near H hg).2
  have hne : nr m (sa ν (c * g * c)) ≠ 0 := by rw [hnr]; exact inv_ne_zero (nr_ne H hg)
  apply glOne_ext₂
  rw [eq_inv_of_mul_eq_one_right (glOne_entry_mul_inv_entry₂ (proPPartChar m ν g)), proPPartChar_val, proPPartChar_val, coe_nearestRootUnit hne, hnr, hs,
    coe_nearestRootUnit (nr_ne H hg), mul_inv, inv_inv]

end

theorem gal_mono {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun g hg => by
  unfold Gal at hg ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem exists_fld (F' : Fld) [FiniteDimensional ℚ F'] (U : Subgroup AbsGaloisRat) (hU : IsOpen (U : Set AbsGaloisRat)) :
    ∃ F'' : Fld, FiniteDimensional ℚ F'' ∧ Gal F'' = Gal F' ⊓ U := by
  have ho : IsOpen ((Gal F' ⊓ U : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    (IntermediateField.fixingSubgroup_isOpen F').inter hU
  let K : ClosedSubgroup AbsGaloisRat := ⟨Gal F' ⊓ U, Subgroup.isClosed_of_isOpen _ ho⟩
  have e : (IntermediateField.fixedField K.toSubgroup).fixingSubgroup = Gal F' ⊓ U :=
    InfiniteGalois.fixingSubgroup_fixedField K
  refine ⟨IntermediateField.fixedField K.toSubgroup, ?_, e⟩
  apply (InfiniteGalois.isOpen_iff_finite _).1
  show IsOpen (((IntermediateField.fixedField K.toSubgroup).fixingSubgroup : Subgroup AbsGaloisRat) : Set AbsGaloisRat)
  rw [e]; exact ho

theorem res_cont (j : Qb →+* Ql p) : Continuous (res j) := ((PadicHodge.trans p).inj j).2.1

theorem isOpen_localGaloisSubgroup₃ {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} (hj : Ind j P) [FiniteDimensional ℚ k] :
    IsOpen (localGaloisSubgroup j k P : Set (Γ p)) := ((PadicHodge.trans p).op P j k hj inferInstance).1

theorem res_mem_gal_of_mem_localGaloisSubgroup {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} {γ : Γ p} (h : γ ∈ localGaloisSubgroup j k P) :
    res j γ ∈ Gal k := (Subgroup.mem_comap.1 h).2

theorem localGaloisSubgroup_mono {j : Qb →+* Ql p} {k k' : Fld} {P : Ideal Zb} (h : Gal k' ≤ Gal k) :
    localGaloisSubgroup j k' P ≤ localGaloisSubgroup j k P := Subgroup.comap_mono (inf_le_inf_left _ h)

theorem isRepL_pull {Mf : Fld} {ρ : Rep p 1} (hρ : IsRep Mf ρ) {j : Qb →+* Ql p} {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) (hm : ∀ γ ∈ H, res j γ ∈ Gal Mf) : IsContinuousRepOnOpenSubgroup H (pullbackToLocalGalois j ρ) := by
  refine ⟨hH, fun a ha b hb => ?_, ?_⟩
  · simp only [pullbackToLocalGalois, map_mul]; exact hρ.1 _ (hm a ha) _ (hm b hb)
  · exact hρ.2.comp (res_cont j).continuousOn (fun γ hγ => hm γ hγ)

theorem crys_congr' {H : Subgroup (Γ p)} {ρ₁ ρ₂ : LocalGaloisMatrixFunction p 1} (he : ∀ g ∈ H, ρ₁ g = ρ₂ g)
    (h : IsCrystallineRep H ρ₁) : IsCrystallineRep H ρ₂ := by
  obtain ⟨⟨ho, hm, hc⟩, W, hW⟩ := h
  refine ⟨⟨ho, fun a ha b hb => ?_, hc.congr fun g hg => (congrArg Units.val (he g hg)).symm⟩, W, fun g hg => ?_⟩
  · rw [← he _ (H.mul_mem ha hb), ← he a ha, ← he b hb]; exact hm a ha b hb
  · have := hW g hg
    unfold act at this ⊢
    rwa [← he g hg]

theorem crys_res' {H H' : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p 1} (h : IsCrystallineRep H ρ) (hle : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : IsCrystallineRep H' ρ := by
  obtain ⟨⟨_, hm, hc⟩, W, hW⟩ := h
  exact ⟨⟨ho, fun a ha b hb => hm a (hle ha) b (hle hb), hc.mono hle⟩, W, fun g hg => hW g (hle hg)⟩

end ArtinGaloisProofs.CharacterProPProjection

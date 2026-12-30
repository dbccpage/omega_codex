import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.UpperCount
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.AdjointAction
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem gal_of_gen {g : G} {S : Set Qb} (h : ∀ z ∈ S, g z = z) : g ∈ Gal (IntermediateField.adjoin ℚ S) := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hle : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rintro ⟨f, hf⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    show (g ^ k) y = y
    clear hf
    have h1 := h y hy
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h1, ih]
    | pred k ih =>
      rw [zpow_sub_one, AlgEquiv.mul_apply]
      have : g⁻¹ y = y := (AlgEquiv.symm_apply_eq g).2 h1.symm
      rw [this, ih]
  exact (hle hx) ⟨g, Subgroup.mem_zpowers g⟩

theorem frob_cyc {F : Fld} {P : Ideal Zb} {g : G} (m : ℕ) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (hg : DworkFamily.St.IsFrob F P g) (hN : DworkFamily.St.qN F P ≡ 1 [MOD p ^ m]) : g ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m)) := by
  apply gal_of_gen
  intro z hz
  have hz : z ^ p ^ m = 1 := hz
  obtain ⟨l, hl, h⟩ := ArtinGaloisProofs.AdjointCocycleLevel.exists_mem_prime hP
  have hpp : p.Prime := Fact.out
  have hcop : (p ^ m).Coprime l := ((Nat.coprime_primes hpp hl).2 (by rintro rfl; exact hp h)).pow_left m
  rw [LocalLiftingRing.B.pow_fix hP hl h hcop hz hg.2]
  rw [← Nat.mod_add_div (DworkFamily.St.qN F P) (p ^ m), pow_add, pow_mul, hz, one_pow, mul_one, hN]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hz ⊢; rw [hz]
  · rw [Nat.mod_eq_of_lt (Nat.one_lt_pow hm.ne' hpp.one_lt), pow_one]

theorem same_symm {F : Fld} {P P' : Ideal Zb} (h : Same F P P') : Same F P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, (inv_smul_smul g P).symm⟩

section cob
variable {X : Type} [AddCommGroup X] (m : ℕ) (a : G → X →+ X)

theorem orth_congr (H : Subgroup G) {z z' : G → X} (y : G → X →+ ZMod (p ^ m)) (h : ∀ g ∈ H, z g = z' g)
    (ho : Orth p m a H z y) : Orth p m a H z' y := by
  obtain ⟨w, hw, hc⟩ := ho
  exact ⟨w, hw, fun g hg k hk => by rw [← hc g hg k hk]; simp only [ArtinGalois.Sel.cup, h g hg]⟩

def LocalCoboundaries (H : Subgroup G) : AddSubgroup (G → X) :=
  AddMonoidHom.range (AddMonoidHom.mk' (fun x => cut H (fun g => a g x - x)) fun x y => by
    funext g; by_cases h : g ∈ H <;> simp [cut, h]; abel)

theorem localCoboundaries_cocycle_and_coboundary_mem (F : Fld) (H : Subgroup G) (hH : H ≤ Gal F) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) {S : Ideal Zb → Prop} (hac : C1S F S a) :
    (∀ z ∈ LocalCoboundaries a H, Z1 H (fun g => a g) z ∧ IsLocallyConstantOnSubgroup H z ∧ cut H z = z) ∧
      ∀ x, cut H (fun g => a g x - x) ∈ LocalCoboundaries a H := by
  refine ⟨fun z hz => ?_, fun x => ⟨x, rfl⟩⟩
  obtain ⟨x, rfl⟩ := hz
  refine ⟨fun g hg h hh => ?_, ?_, ?_⟩
  · simp only [AddMonoidHom.mk'_apply, cut, if_pos (H.mul_mem hg hh), if_pos hg, if_pos hh, map_sub,
      hmul g (hH hg) h (hH hh)]
    abel
  · obtain ⟨N, hN, hf⟩ := smoothCochain_map (fun f : X →+ X => f x - x) (smooth_of_continuousUnramifiedOutside hH hac)
    refine ⟨N, hN, fun g hg u hu => ?_⟩
    have hgu : g * u ∈ H := H.mul_mem hg (Subgroup.mem_inf.1 hu).1
    simp only [AddMonoidHom.mk'_apply, cut, if_pos hgu, if_pos hg]
    exact hf g hg u hu
  · funext g; by_cases h : g ∈ H <;> simp [cut, h]

theorem cob_orth (F : Fld) (H : Subgroup G) (hH : H ≤ Gal F) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) {S : Ideal Zb → Prop}
    (y : G → X →+ ZMod (p ^ m)) (hy : Z1d p m (Gal F) (fun g => a g) y) (hyc : C1S F S y) (x : X) :
    Orth p m a H (cut H (fun g => a g x - x)) y := by
  refine ⟨fun h => y h x, smoothCochain_map (fun f : X →+ ZMod (p ^ m) => f x) (smooth_of_continuousUnramifiedOutside hH hyc), fun g hg h hh => ?_⟩
  have e1 : a g⁻¹ (a g x - x) = x - a g⁻¹ x := by
    rw [map_sub, ← hmul _ (hH (H.inv_mem hg)) _ (hH hg), inv_mul_cancel, ha1]
  have e2 := hy g (hH hg) h (hH hh) x
  simp only [ArtinGalois.Sel.cup, cut, if_pos hg, e1, map_sub, d1]
  rw [e2]
  ring

end cob

end ArtinGaloisProofs.AdjointSelmerVanishing

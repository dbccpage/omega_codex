import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.Continuity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
set_option autoImplicit false
open Matrix PadicHodge PadicHodge.G

noncomputable section
namespace ArtinGaloisProofs.ExteriorTwistWeilDeligneProof
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def ExteriorPowerRep (i : ℕ) (U : LRep p n) : LRep p (Fintype.card {I : Finset (Fin n) // I.card = i}) :=
  fun g => (lam_unit i (U g)).unit

theorem val_LU_eq_lam (i : ℕ) (U : LRep p n) (g : Γ p) : (ExteriorPowerRep i U g).val = ArtinGalois.AutomorphyLiftingGlobalData.lam i (U g).val := rfl

theorem Wi_val_eq_smul_exteriorPowerRep (κ i : ℕ) (U : LRep p n) (g : Γ p) :
    (ArtinGalois.Data.TwistedExteriorPower κ i U g).val = ((epsL g ^ ((κ * i * (n - i) / 2 : ℕ) : ℤ) : (Qp p)ˣ) : Qp p) • (ExteriorPowerRep i U g).val := by
  have e : ((epsL g ^ ((κ * i * (n - i) / 2 : ℕ) : ℤ) : (Qp p)ˣ) : Qp p) = (epsL g : Qp p) ^ (κ * i * (n - i) / 2) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [e, val_LU_eq_lam]
  have hu : IsUnit ((epsL g : Qp p) ^ (κ * i * (n - i) / 2) • ArtinGalois.AutomorphyLiftingGlobalData.lam i (U g).val) := by
    refine ⟨Units.map (algebraMap (Qp p) (Matrix _ _ (Qp p))).toMonoidHom (epsL g ^ (κ * i * (n - i) / 2)) *
      (lam_unit i (U g)).unit, ?_⟩
    simp [Algebra.smul_def]
  unfold ArtinGalois.Data.TwistedExteriorPower
  dsimp only
  split_ifs with h'
  · exact h'.unit_spec
  · exact (h' hu).elim

theorem isRepL_exteriorPowerRep {H : Subgroup (Γ p)} (i : ℕ) {U : LRep p n} (h : IsRepL H U) : IsRepL H (ExteriorPowerRep i U) :=
  ⟨h.1, fun a ha b hb => Units.ext (by rw [Units.val_mul, val_LU_eq_lam, val_LU_eq_lam, val_LU_eq_lam, h.2.1 a ha b hb, Units.val_mul,
    lam_mul]), (lam_cont i).comp_continuousOn h.2.2⟩

theorem admissible_exteriorPowerRep {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B] {σ : Γ p → B →ₐ[R] B}
    {H : Subgroup (Γ p)} (i : ℕ) {U : LRep p n} (h : Adm σ H U) : Adm σ H (ExteriorPowerRep i U) := by
  obtain ⟨V, hV⟩ := h
  refine ⟨(lam_unit i V).unit, fun g hg => ?_⟩
  simp only [act, IsUnit.unit_spec, val_LU_eq_lam]
  rw [lam_map, lam_map, ← lam_mul]
  exact congrArg (ArtinGalois.AutomorphyLiftingGlobalData.lam i) (hV g hg)

theorem crystalline_exteriorPowerRep {H : Subgroup (Γ p)} (i : ℕ) {U : LRep p n} (h : Crys H U) : Crys H (ExteriorPowerRep i U) :=
  ⟨isRepL_exteriorPowerRep i h.1, admissible_exteriorPowerRep i h.2⟩

theorem Wi_val_eq_smul_of_mem (κ i : ℕ) (U : LRep p n) (H : Subgroup (Γ p)) : ∀ g ∈ H, (ArtinGalois.Data.TwistedExteriorPower κ i U g).val =
    ((epsL g ^ ((κ * i * (n - i) / 2 : ℕ) : ℤ) : (Qp p)ˣ) : Qp p) • (ExteriorPowerRep i U g).val := fun g _ => Wi_val_eq_smul_exteriorPowerRep κ i U g

theorem crystalline_twistedExteriorPower {H : Subgroup (Γ p)} (κ i : ℕ) {U : LRep p n} (h : Crys H U) : Crys H (ArtinGalois.Data.TwistedExteriorPower κ i U) :=
  ((local_admissibility_laws p).twist _ H _ _ _ (Wi_val_eq_smul_of_mem κ i U H)).1 (crystalline_exteriorPowerRep i h)

theorem prod_zpow {ι : Type} (s : Finset ι) {x : ℂ_[p]} (hx : x ≠ 0) (a : ι → ℤ) :
    ∏ l ∈ s, x ^ a l = x ^ ∑ l ∈ s, a l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih => rw [Finset.prod_insert hl, Finset.sum_insert hl, ih, zpow_add₀ hx]

theorem hb_LU_sum_weights (i : ℕ) {U : LRep p n} {δ : Γ p} {a : Fin n → ℤ} (h : W.HasWeightEigenbasis₂ U δ a) :
    W.HasWeightEigenbasis₂ (ExteriorPowerRep i U) δ fun k => ∑ l ∈ (eF n i k).1, a l := by
  obtain ⟨V, A, hV, hA⟩ := h
  refine ⟨V, (lam_unit i A).unit, hV, fun g hg => ?_⟩
  have hd : (Matrix.diagonal fun k => eC g ^ ∑ l ∈ (eF n i k).1, a l) =
      ArtinGalois.AutomorphyLiftingGlobalData.lam i (Matrix.diagonal fun l => eC g ^ a l) := by
    rw [lam_diag]
    exact congrArg Matrix.diagonal (funext fun k => (prod_zpow _ (cyclotomicCharacter_padicComplex_ne_zero g) a).symm)
  rw [hd, val_LU_eq_lam, IsUnit.unit_spec, lam_map, lam_map, ← lam_mul, ← lam_mul, hA g hg]

theorem hasHodgeTate_twistedExteriorPower {H : Subgroup (Γ p)} (κ i : ℕ) (U : LRep p n) (γ : Γ p) (M : Multiset ℤ) (h : HasHT H (ExteriorPowerRep i U) γ M) :
    HasHT H (ArtinGalois.Data.TwistedExteriorPower κ i U) γ (M.map fun x => x - ((κ * i * (n - i) / 2 : ℕ) : ℤ)) := by
  intro j
  rw [((local_admissibility_laws p).twist _ H _ _ _ (Wi_val_eq_smul_of_mem κ i U H)).2.2.2 γ j, ← h (j + ((κ * i * (n - i) / 2 : ℕ) : ℤ))]
  have := Multiset.count_map_eq_count' (fun x => x - ((κ * i * (n - i) / 2 : ℕ) : ℤ)) M
    (fun x y e => by simpa using e) (j + ((κ * i * (n - i) / 2 : ℕ) : ℤ))
  simpa using this

end ArtinGaloisProofs.ExteriorTwistWeilDeligneProof

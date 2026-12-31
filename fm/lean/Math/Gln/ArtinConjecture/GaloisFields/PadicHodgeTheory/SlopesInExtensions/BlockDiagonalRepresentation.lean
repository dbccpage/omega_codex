import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.BlockMatrices
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.W Polynomial Matrix

noncomputable section
namespace ArtinGaloisProofs.SlopesInExtensions
variable {p : ℕ} [Fact p.Prime]

theorem g1 {m : ℕ} {ρ : LRep p m} {U U' : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
    (hU' : IsOpen (U' : Set (Γ p))) (B : GL (Fin m) (TT p)[X]) (hB : ∀ g ∈ U, acT σX ρ g B.val = B.val)
    {γ : Γ p} {f : ℕ} (hd : Deg γ 0 f) (R : Matrix (Fin m) (Fin m) (TT p)[X])
    (hR : (acT σX ρ γ B.val).map (⇑φX)^[f] = B.val * R)
    (Z : Matrix (Fin m) (Fin m) (TT p)[X]) (hZ : ∀ g ∈ U', acT σX ρ g Z = Z) :
    (acT σX ρ γ Z).map (⇑φX)^[f] = B.val * R * B⁻¹.val * Z := by
  have hUU : IsOpen ((U ⊓ U' : Subgroup (Γ p)) : Set (Γ p)) := hU.inter hU'
  obtain ⟨c, hc, hci⟩ := PadicHodge.Z.quot hUU B Z (fun g hg => hB g hg.1) (fun g hg => hZ g hg.2)
  have hf : (c.map (algClosureTensorMap (σT ℤ_[p] γ))).map (⇑(algClosureTensorMap (φT (p := p))))^[f] = c := Matrix.ext fun i j => by
    simp only [Matrix.map_apply]
    exact SemistableCompatibility.GaloisActionAsFrobeniusIterate.tensor_frobenius_iterate_galois_of_invariant hUU (fun u hu => congrFun (congrFun (hci u hu) i) j) hd
  subst hc
  rw [PadicHodge.Z.ac_mul, SemistableCompatibility.WeilDeligneUniqueness.Φ_C, hR, hf]
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem map_iterate_frobenius_one {k f : ℕ} : (1 : Matrix (Fin k) (Fin k) (TT p)[X]).map (⇑φX)^[f] = 1 := by
  rw [← AlgHom.coe_pow]; exact Matrix.map_one _ (map_zero _) (map_one _)
theorem map_iterate_frobenius_zero {k l f : ℕ} : (0 : Matrix (Fin k) (Fin l) (TT p)[X]).map (⇑φX)^[f] = 0 := by
  rw [← AlgHom.coe_pow]; exact Matrix.map_zero _ (map_zero _)
theorem map_iterate_frobenius_mul {k f : ℕ} (A B : Matrix (Fin k) (Fin k) (TT p)[X]) :
    (A * B).map (⇑φX)^[f] = A.map (⇑φX)^[f] * B.map (⇑φX)^[f] := by
  rw [← AlgHom.coe_pow, Matrix.map_mul]

def d2 (k : ℕ) {n : ℕ} (U₂ : LRep p n) : LRep p (k + n) := fun g =>
  ⟨bd 1 0 0 (U₂ g).val, bd 1 0 0 (U₂ g)⁻¹.val, by rw [bd_mul]; simp, by rw [bd_mul]; simp⟩

variable {T : Type} [CommRing T] [Algebra (Qp p) T] {σ : Γ p → T →ₐ[Qp p] T}

theorem act_top {k n : ℕ} {V : LRep p (k + n)} {U₁ : LRep p k} {U₂ : LRep p n} {g : Γ p}
    {c : Matrix (Fin k) (Fin n) (Qp p)} (hc : (V g).val = bd (U₁ g).val c 0 (U₂ g).val)
    (M : Matrix (Fin k) (Fin k) T) :
    acT σ V g (bd M 0 0 0) = bd (acT σ U₁ g M) 0 0 0 := by
  simp only [acT, hc, bd_map, bd_mul, Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

theorem act_bot {k n : ℕ} {V : LRep p (k + n)} {U₁ : LRep p k} {U₂ : LRep p n} {g : Γ p}
    {c : Matrix (Fin k) (Fin n) (Qp p)} (hc : (V g).val = bd (U₁ g).val c 0 (U₂ g).val)
    (Z : Matrix (Fin (k + n)) (Fin (k + n)) T) :
    acT σ (d2 k U₂) g (bd 0 0 0 1 * Z) = bd 0 0 0 1 * acT σ V g Z := by
  simp only [acT, d2, hc, bd_map, Matrix.map_mul, ← Matrix.mul_assoc, bd_mul,
    Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

theorem act_d2 {k n : ℕ} {U₂ : LRep p n} {g : Γ p} (M : Matrix (Fin n) (Fin n) T) :
    acT σ (d2 k U₂) g (bd 1 0 0 M) = bd 1 0 0 (acT σ U₂ g M) := by
  simp only [acT, d2, bd_map, bd_mul, Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

end ArtinGaloisProofs.SlopesInExtensions

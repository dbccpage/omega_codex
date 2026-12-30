import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.BlockDiagonalRepresentation
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.W Polynomial Matrix

noncomputable section
namespace ArtinGaloisProofs.SlopesInExtensions
variable {p : ℕ} [Fact p.Prime]

theorem charpoly_conj_generalLinearGroup {m : ℕ} {R : Type} [CommRing R] (M : GL (Fin m) R) (N : Matrix (Fin m) (Fin m) R) :
    (M.val * N * M⁻¹.val).charpoly = N.charpoly := by
  simpa [Matrix.coe_units_inv] using Matrix.charpoly_units_conj M N

theorem charpoly_ext {k n : ℕ} {H : Subgroup (Γ p)} {V : LRep p (k + n)} {U₁ : LRep p k} {U₂ : LRep p n}
    (hV : ∀ g ∈ H, ∃ c, (V g).val = bd (U₁ g).val c 0 (U₂ g).val)
    {r : Γ p → Matrix (Fin (k + n)) (Fin (k + n)) (Qp p)} {r₁ : Γ p → Matrix (Fin k) (Fin k) (Qp p)}
    {r₂ : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin (k + n)) (Fin (k + n)) (Qp p)}
    {N₁ : Matrix (Fin k) (Fin k) (Qp p)} {N₂ : Matrix (Fin n) (Fin n) (Qp p)}
    (h : IsWeilDeligneRepOf H V r N) (h₁ : IsWeilDeligneRepOf H U₁ r₁ N₁) (h₂ : IsWeilDeligneRepOf H U₂ r₂ N₂)
    {γ : Γ p} (hγ : γ ∈ H) {f : ℕ} (hd : Deg γ 0 f) :
    (r γ).charpoly = (r₁ γ).charpoly * (r₂ γ).charpoly := by
  obtain ⟨H0, Vm, o0, le0, i0, -, w0⟩ := SemistableCompatibility.WeilDeligneFrobeniusIterate.wd_full h
  obtain ⟨H1, V1, o1, le1, i1, -, w1⟩ := SemistableCompatibility.WeilDeligneFrobeniusIterate.wd_full h₁
  obtain ⟨H2, V2, o2, le2, i2, -, w2⟩ := SemistableCompatibility.WeilDeligneFrobeniusIterate.wd_full h₂
  obtain ⟨c, hc⟩ := hV γ hγ
  have f0 := w0 γ hγ 0 f hd
  have f1 := w1 γ hγ 0 f hd
  have f2 := w2 γ hγ 0 f hd
  rw [Function.iterate_zero, Matrix.map_id] at f0 f1 f2
  set rr := (r γ).map (algebraMap (Qp p) (TT p)[X]) with hrr
  set rr1 := (r₁ γ).map (algebraMap (Qp p) (TT p)[X]) with hrr1
  set rr2 := (r₂ γ).map (algebraMap (Qp p) (TT p)[X]) with hrr2
  have hE : ∀ g ∈ H1, acT σX V g (bd V1.val 0 0 0) = bd V1.val 0 0 0 := fun g hg => by
    obtain ⟨c', hc'⟩ := hV g (le1 hg)
    rw [act_top hc', i1 g hg]
  have s1 := g1 o0 o1 Vm i0 hd rr f0 _ hE
  rw [act_top hc, bd_map, map_iterate_frobenius_zero, map_iterate_frobenius_zero, map_iterate_frobenius_zero, f1] at s1
  let G2 : GL (Fin (k + n)) (TT p)[X] := ⟨bd 1 0 0 V2.val, bd 1 0 0 V2⁻¹.val, by rw [bd_mul]; simp,
    by rw [bd_mul]; simp⟩
  have hG : ∀ g ∈ H2, acT σX (d2 k U₂) g G2.val = G2.val := fun g hg => by
    change acT σX (d2 k U₂) g (bd 1 0 0 V2.val) = bd 1 0 0 V2.val
    rw [act_d2, i2 g hg]
  have fG : (acT σX (d2 k U₂) γ G2.val).map (⇑φX)^[f] = G2.val * bd 1 0 0 rr2 := by
    change (acT σX (d2 k U₂) γ (bd 1 0 0 V2.val)).map (⇑φX)^[f] = bd 1 0 0 V2.val * bd 1 0 0 rr2
    rw [act_d2, bd_map, map_iterate_frobenius_one, map_iterate_frobenius_zero, map_iterate_frobenius_zero, f2, bd_mul]; simp
  have hZ : ∀ g ∈ H0, acT σX (d2 k U₂) g (bd 0 0 0 1 * Vm.val) = bd 0 0 0 1 * Vm.val := fun g hg => by
    obtain ⟨c', hc'⟩ := hV g (le0 hg)
    rw [act_bot hc', i0 g hg]
  have s2 := g1 o2 o0 G2 hG hd _ fG _ hZ
  rw [act_bot hc, map_iterate_frobenius_mul, bd_map, map_iterate_frobenius_one, map_iterate_frobenius_zero, map_iterate_frobenius_zero, map_iterate_frobenius_zero, f0] at s2
  obtain ⟨a, b, c2, d, hA⟩ := bd_eta (Vm.val * rr * Vm⁻¹.val)
  have e1 : Vm.val * rr * Vm⁻¹.val * bd V1.val 0 0 0 = bd (V1.val * rr1) 0 0 0 := s1.symm
  rw [hA, bd_mul] at e1
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at e1
  obtain ⟨ea, -, ec, -⟩ := bd_inj e1
  have e2 : bd 0 0 0 1 * (Vm.val * rr * Vm⁻¹.val) = G2.val * bd 1 0 0 rr2 * G2⁻¹.val * bd 0 0 0 1 := by
    have := congrArg (· * Vm⁻¹.val) s2
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    simpa only [Matrix.mul_assoc] using this
  rw [show G2.val = bd 1 0 0 V2.val from rfl, show G2⁻¹.val = bd 1 0 0 V2⁻¹.val from rfl] at e2
  rw [hA, bd_mul, bd_mul, bd_mul, bd_mul] at e2
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_one] at e2
  obtain ⟨-, -, ec2, ed⟩ := bd_inj e2
  have hc0 : c2 = 0 := ec2
  have ha : a = V1.val * rr1 * V1⁻¹.val := by
    rw [← ea, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have key : ((r γ).charpoly).map (algebraMap (Qp p) (TT p)[X]) =
      (((r₁ γ).charpoly) * ((r₂ γ).charpoly)).map (algebraMap (Qp p) (TT p)[X]) := by
    rw [← Matrix.charpoly_map, ← charpoly_conj_generalLinearGroup Vm rr, hA, hc0, charpoly_bd, ha, ed,
      charpoly_conj_generalLinearGroup, charpoly_conj_generalLinearGroup, Polynomial.map_mul, Matrix.charpoly_map,
      Matrix.charpoly_map]
  exact Polynomial.map_injective _ (algebraMap (Qp p) (TT p)[X]).injective key

end ArtinGaloisProofs.SlopesInExtensions

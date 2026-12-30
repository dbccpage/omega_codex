import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.LatticeInvariance

variable {R : Type} [CommRing R] {N : ℕ} {ℓ : ℕ} {u : R}

def base (N : ℕ) (u : R) : AddSubgroup (Fin N → R) :=
  AddSubgroup.closure (Set.range fun p : Fin N × ℕ => Pi.single p.1 (u ^ p.2))

theorem pow_smul_mem {L : AddSubgroup (Fin N → R)} (e : ℕ) {v : Fin N → R}
    (hv : v ∈ L) : (ℓ : R) ^ e • v ∈ L := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact L.nsmul_mem hv _

theorem le_smul_mem {L : AddSubgroup (Fin N → R)} {c c' : ℕ} (h : c ≤ c')
    {v : Fin N → R} (hv : (ℓ : R) ^ c • v ∈ L) :
    (ℓ : R) ^ c' • v ∈ L := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul]
  exact pow_smul_mem e hv

theorem mat_bound (hs : ∀ x : R, ∃ (c : ℕ) (z : ℤ) (m : ℕ), (ℓ : R) ^ c * x = (z : R) * u ^ m)
    (M : Matrix (Fin N) (Fin N) R) : ∃ c : ℕ,
    ∀ v ∈ base N u, (ℓ : R) ^ c • M.mulVec v ∈ base N u := by
  choose f z m hf using fun q : Fin N × Fin N => hs (M q.1 q.2)
  refine ⟨Finset.univ.sup f, fun v hv => ?_⟩
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨⟨i, p⟩, rfl⟩ := hv
    have h : M.mulVec (Pi.single i (u ^ p)) =
        ∑ j, (Pi.single j (M j i * u ^ p) : Fin N → R) := by
      rw [Finset.univ_sum_single]
      ext j
      simp [Matrix.mulVec_single]
    rw [h, Finset.smul_sum]
    refine AddSubgroup.sum_mem _ fun j _ =>
      le_smul_mem (Finset.le_sup (Finset.mem_univ (j, i))) ?_
    have h2 : (ℓ : R) ^ f (j, i) • (Pi.single j (M j i * u ^ p) : Fin N → R) =
        z (j, i) • (Pi.single j (u ^ (m (j, i) + p)) : Fin N → R) := by
      rw [← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, zsmul_eq_mul, ← mul_assoc,
        hf (j, i), pow_add, mul_assoc]
    rw [h2]
    exact AddSubgroup.zsmul_mem (base N u)
      (AddSubgroup.subset_closure (Set.mem_range_self (j, m (j, i) + p))) _
  | zero => simp
  | add v w _ _ hv hw => rw [Matrix.mulVec_add, smul_add]; exact AddSubgroup.add_mem _ hv hw
  | neg v _ hv => rw [Matrix.mulVec_neg, smul_neg]; exact AddSubgroup.neg_mem _ hv

theorem lat_map (hs : ∀ x : R, ∃ (c : ℕ) (z : ℤ) (m : ℕ), (ℓ : R) ^ c * x = (z : R) * u ^ m)
    (n : R) (g : GL (Fin N) R) (L : AddSubgroup (Fin N → R))
    (hdiv : ∀ v : Fin N → R, n • v ∈ L → v ∈ L) (a : ℕ)
    (ha1 : ∀ v ∈ base N u, (ℓ : R) ^ a • v ∈ L)
    (ha2 : ∀ v ∈ L, (ℓ : R) ^ a • v ∈ base N u) :
    let L' := L.map (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) R)).toAddMonoidHom
    (∀ v : Fin N → R, n • v ∈ L' → v ∈ L') ∧
      ∃ b : ℕ, (∀ v ∈ base N u, (ℓ : R) ^ b • v ∈ L') ∧
        ∀ v ∈ L', (ℓ : R) ^ b • v ∈ base N u := by
  intro L'
  have hinv : ∀ w, ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).mulVec
      ((g : Matrix (Fin N) (Fin N) R).mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hmem : ∀ v, ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).mulVec v ∈ L → v ∈ L' :=
    fun v hv => ⟨_, hv, by simp [Matrix.mulVec_mulVec]⟩
  obtain ⟨c, hc⟩ := mat_bound hs (g : Matrix (Fin N) (Fin N) R)
  obtain ⟨d, hd⟩ := mat_bound hs ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)
  refine ⟨fun v hv => ?_, a + c + d, fun v hv => ?_, ?_⟩
  · apply hmem
    apply hdiv
    obtain ⟨w, hw, he⟩ := hv
    have he' : (g : Matrix (Fin N) (Fin N) R).mulVec w = n • v := he
    rw [← Matrix.mulVec_smul, ← he', hinv]
    exact hw
  · apply hmem
    rw [Matrix.mulVec_smul]
    refine le_smul_mem (c := a + d) (by omega) ?_
    rw [pow_add, mul_smul]
    exact ha1 _ (hd v hv)
  · rintro _ ⟨w, hw, rfl⟩
    refine le_smul_mem (c := c + a) (by omega) ?_
    rw [pow_add, mul_smul]
    show (ℓ : R) ^ c • ((ℓ : R) ^ a • (g : Matrix (Fin N) (Fin N) R).mulVec w) ∈ _
    rw [← Matrix.mulVec_smul]
    exact hc _ (ha2 w hw)

theorem surj_form {n k : ℕ} (x : ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) : ∃ (c : ℕ) (z : ℤ) (m : ℕ),
    (ℓ : ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) ^ c * x = (z : ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) * ArtinAllFieldsProofs.Dim.invN n ℓ k ^ m := by
  obtain ⟨m, z, hz⟩ := IsLocalization.Away.surj (((n * ℓ ^ k : ℕ) : ℤ)) x
  refine ⟨k * m, z, m, ?_⟩
  have h1 := IsLocalization.Away.mul_invSelf (S := ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) (((n * ℓ ^ k : ℕ) : ℤ))
  rw [← eq_intCast (algebraMap ℤ (ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k)) z, ← hz, mul_assoc, ArtinAllFieldsProofs.Dim.invN, mul_pow,
    ← pow_mul]
  generalize algebraMap ℤ (ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) ((n * ℓ ^ k : ℕ) : ℤ) = t at h1 ⊢
  generalize (IsLocalization.Away.invSelf ((n * ℓ ^ k : ℕ) : ℤ) : ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) = s at h1 ⊢
  have h2 : t ^ m * s ^ m = 1 := by rw [← mul_pow, h1, one_pow]
  linear_combination (-((ℓ : ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) ^ (k * m) * x)) * h2

end ArtinAllFieldsLemmas.LatticeInvariance

theorem ArtinAllFieldsProofs.Dim.latInv_holds : ArtinAllFieldsProofs.Dim.LatInv := by
  unfold ArtinAllFieldsProofs.Dim.LatInv
  intro N n ℓ k _ _ _ _ g L hL
  obtain ⟨hdiv, a, ha1, ha2⟩ := hL
  exact ArtinAllFieldsLemmas.LatticeInvariance.lat_map ArtinAllFieldsLemmas.LatticeInvariance.surj_form (n : ArtinAllFieldsProofs.Dim.IntLocalizationAway n ℓ k) g L
    hdiv a ha1 ha2

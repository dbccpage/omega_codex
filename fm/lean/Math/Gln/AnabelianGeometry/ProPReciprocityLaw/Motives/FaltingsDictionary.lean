import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Adelic
open Matrix Forms.Siegel Forms.Siegel.Galois

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {g : ℕ} {R S : Type} [CommRing R] [CommRing S] {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def toForms (x : Fin (g + g) → R) : Fin g ⊕ Fin g → R :=
  Sum.elim (fun i => x (Fin.natAdd g i)) fun i => -x (Fin.castAdd g i)

def ofForms : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R ≃ₐ[R] Matrix (Fin (g + g)) (Fin (g + g)) R :=
  (MulSemiringAction.toAlgEquiv R _ (ConjAct.toConjAct
    (Units.mk (J (Fin g) R) (-J (Fin g) R) (by simp [J_squared]) (by simp [J_squared])))).trans
      (reindexAlgEquiv R R finSumFinEquiv)

theorem ofForms_fromBlocks (A B C D : Matrix (Fin g) (Fin g) R) :
    ofForms (fromBlocks A B C D) = reindex finSumFinEquiv finSumFinEquiv (fromBlocks D (-C) (-B) A) :=
  congrArg (reindex finSumFinEquiv finSumFinEquiv) <| show J _ R * _ * -J _ R = _ by
    simp [J, fromBlocks_neg, fromBlocks_multiply]

theorem ofForms_map (f : R →+* S) (u : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) :
    (ofForms u).map f = ofForms (u.map f) := by
  rw [← fromBlocks_toBlocks u]
  simp [ofForms_fromBlocks, ← submatrix_map, fromBlocks_map, Matrix.map_neg]

theorem ofForms_ofInt (U : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    ofForms (ofInt R U) = (ofForms U).map Int.cast := (ofForms_map (Int.castRingHom R) U).symm

theorem toForms_mulVec (u : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (x : Fin (g + g) → R) :
    toForms (ofForms u *ᵥ x) = u *ᵥ toForms x := by
  rw [← fromBlocks_toBlocks u, ofForms_fromBlocks]
  ext (i | i) <;> simp [toForms, mulVec, dotProduct, Fin.sum_univ_add, add_comm, -Fin.natAdd_eq_addNat]

theorem toForms_intCast (m : Fin (g + g) → ℤ) :
    toForms (fun i => (m i : R)) = fun i => ((toForms m i : ℤ) : R) := by
  ext (i | i) <;> simp [toForms]

theorem ofForms_complexStructure (Ω : Matrix (Fin g) (Fin g) ℂ) :
    ofForms (complexStructure Ω) = -Subvarieties.complexStructure Ω := by
  rw [eq_comm, neg_eq_iff_eq_neg, ← map_neg, complexStructure, fromBlocks_neg, ofForms_fromBlocks]
  simp only [Subvarieties.complexStructure, neg_neg, neg_add', neg_sub]

theorem isHom_ofForms (hΩ : Family.IsPeriodMatrix Ω) (hΩ' : Family.IsPeriodMatrix Ω') {A} :
    Family.IsHom Ω Ω' (ofForms A) ↔ IsHom Ω Ω' A := by
  rw [Subvarieties.isHom_iff hΩ hΩ', IsHom, ← ofForms.injective.eq_iff]
  simp only [map_mul, ofForms_complexStructure, ofForms_ofInt, mul_neg, neg_mul, neg_inj]

theorem theta_eq_realTheta (x : Fin (g + g) → ℝ) : Family.theta Ω x = realTheta Ω (toForms x) := by
  refine tsum_congr fun m => congrArg Complex.exp ?_
  simp only [toForms, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_neg, sub_neg_eq_add, mul_add, Pi.add_def]
  congr 1
  · ring
  · simp only [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

def torsionCoord (Ω : Matrix (Fin g) (Fin g) ℂ) (N : ℕ) (m b : Fin g ⊕ Fin g → ℤ) : ℂ :=
  e ((pairing b m : ℤ) / N) *
    ratTheta Ω fun i => ((((32 : ℤ) • m + (N : ℤ) • b) i : ℤ) : ℚ) / (4 * N : ℕ)

variable {N : ℕ} {σ : ℂ ≃+* ℂ} {u : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ProfiniteIntegerRing}

theorem torsionPoint_eq (hN : N ≠ 0) (m : Fin (g + g) → ℤ) (β : Family.Quarter g) :
    Family.torsionPoint Ω N m β = torsionCoord Ω N (toForms m) (toForms fun i => (β i : ℕ)) := by
  rw [Family.torsionPoint, Family.coord, theta_eq_realTheta, torsionCoord, e, ratTheta]
  congr 2
  · have (b x : Fin (g + g) → ℝ) :
        b ⬝ᵥ Family.riemannForm ℝ g *ᵥ x = pairing (toForms b) (toForms x) := by
      simp [Family.riemannForm, pairing, toForms, dotProduct, mulVec, Fin.sum_univ_add, one_apply,
        Finset.sum_add_distrib, add_comm, -Fin.natAdd_eq_addNat]
    simp only [this, pairing, toForms, Sum.elim_inl, Sum.elim_inr]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · ext (i | i) <;> simp only [toForms, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> push_cast <;> field_simp <;> ring

theorem torsionCoord_add (hN : N ≠ 0) (m b k w : Fin g ⊕ Fin g → ℤ) :
    torsionCoord Ω N (fun i => m i + N * k i) (fun i => b i + 32 * w i) =
      e (32 * (pairing m k : ℤ) / N) * torsionCoord Ω N m b := by
  have h := realTheta_add_int Ω (fun i => (32 * m i + N * b i) / (4 * N)) fun i => 8 * (k i + w i)
  have h0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [torsionCoord, ratTheta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [(congrArg (realTheta Ω) (funext fun i => ?_)).trans h, ← mul_assoc, ← mul_assoc, ← e_add, ← e_add]
  · refine congrArg (· * _) (Theta.e_congr
      (pairing b (k + w) + 32 * splitForm (k + w) + pairing (fun i => b i + 32 * w i) k) ?_)
    simp only [pairing, splitForm, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by field_simp; ring
  · simp only [Pi.add_apply]
    push_cast
    field_simp
    ring

theorem map_eq_of_congr {m n : Type} {u : Matrix m n R} {U : Matrix m n ℤ}
    (h : Congr N u (ofInt R U)) (f : R →+* ZMod N) : u.map f = ofInt (ZMod N) U :=
  Matrix.ext fun i j => by simpa [sub_eq_zero] using map_dvd f (h i j)

theorem map_torsionCoord (h : IsConjugate σ Ω Ω' u) (hN : 0 < N) {U}
    (hU : Congr (2 * (4 * N) ^ 2) u (ofInt ProfiniteIntegerRing U)) :
    ∃ κ, ∀ m b, σ (torsionCoord Ω N m b) = κ * torsionCoord Ω' N (U *ᵥ m) (U *ᵥ b) := by
  obtain ⟨κ, -, hκ⟩ := h.eq
  obtain ⟨k, hk⟩ := exists_int (cyclotomic σ) hN
  refine ⟨κ, fun m b => ?_⟩
  rw [torsionCoord, map_mul, hκ, adelicTheta_eq _ (by positivity) _ hU, mulVec_add, mulVec_smul,
    mulVec_smul, mul_left_comm, map_e_div ((cyclotomic_spec hN).2 hk), torsionCoord]
  congr 2
  rw [e_div_eq_iff hN, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  lift N to ℕ+ using hN
  have := h.scales.map (residue N) (fun i => b i) fun i => m i
  rw [map_eq_of_congr (hU.of_dvd ⟨32 * N, by ring⟩), (dvd_sub_iff N).1 hk] at this
  simpa [pairing, mulVec, dotProduct] using this

theorem isTateMatrix (l : ℕ) [hl : Fact l.Prime] (h : IsConjugate σ Ω Ω' u) (hu : Congr 32 u 1) :
    Family.IsTateMatrix σ Ω Ω' (ofForms (u.map (toPadic l))) := by
  intro a m m' hm
  have hN := pow_pos hl.out.pos a
  obtain ⟨U, hU⟩ : ∃ U, Congr (2 * (4 * l ^ a) ^ 2) u (ofInt ProfiniteIntegerRing U) :=
    let ⟨_, hU⟩ := exists_represents u
    ⟨_, hU _ (by positivity)⟩
  obtain ⟨κ, hκ⟩ := map_torsionCoord h hN hU
  have hU₁ : Congr 32 U 1 :=
    congr_ofInt.1 ((hU.of_dvd ⟨(l ^ a) ^ 2, by ring⟩).symm.trans (by simpa using hu))
  replace hm := congrArg toForms hm
  rw [ofForms_map, toForms_mulVec, toForms_intCast, toForms_intCast, map_map, ← RingHom.coe_comp,
    map_eq_of_congr (hU.of_dvd ⟨32 * l ^ a, by ring⟩)] at hm
  have shift (i) : ((l ^ a : ℕ) : ℤ) ∣ (U *ᵥ toForms m) i - toForms m' i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by simpa [mulVec, dotProduct] using congrFun hm i)
  choose k hk using shift
  refine ⟨κ * e (32 * (pairing (toForms m') k : ℤ) / (l ^ a : ℕ)), funext fun β => ?_⟩
  obtain ⟨w, hw⟩ := hU₁.mulVec (toForms fun i => (β i : ℕ))
  rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, torsionPoint_eq hN.ne', torsionPoint_eq hN.ne',
    hκ, mul_assoc, ← torsionCoord_add hN.ne' _ _ k w]
  congr 2 <;> ext i
  · exact sub_eq_iff_eq_add'.1 (hk i)
  · simpa using hw i

theorem map_null (h : IsConjugate σ Ω Ω' u) (hu : Congr 32 u 1) :
    ∃ c : ℂ, σ ∘ Family.null Ω = c • Family.null Ω' := by
  simpa [Family.torsionPoint, Family.null, Pi.zero_def] using
    isTateMatrix 3 h hu 0 0 0 (by ext; simp [mulVec])

end MainClauses.AnabelianReciprocity.ProP.Motives.Adelic

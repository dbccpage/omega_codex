import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.TwistedDiagonalAction
import Mathlib.Analysis.Real.Pi.Irrational
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.TorusLaurentCharacters
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
open scoped Classical

section phi
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem conjEmbedding_involutive (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by ext x; simp [cj]

def restrictEmbedding₃ (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom

def restrictBaseEmbedding : B.E →+* ℂ := j.comp B.E.val.toRingHom

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ restrictEmbedding₃ D ι = restrictBaseEmbedding (B := B) j := by
  constructor
  · intro h; ext y
    have := h (IntermediateField.inclusion D.hEK y) (by rw [IntermediateField.coe_inclusion]; exact y.2)
    simpa [restrictEmbedding₃, restrictBaseEmbedding, IntermediateField.coe_inclusion] using this
  · intro h x hx
    have e1 := RingHom.congr_fun h ⟨(x : DworkFamily.St.Qb), hx⟩
    have e2 : IntermediateField.inclusion D.hEK ⟨(x : DworkFamily.St.Qb), hx⟩ = x := Subtype.ext rfl
    simp only [restrictEmbedding₃, restrictBaseEmbedding, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1
    rw [e2] at e1
    exact e1

theorem restrictEmbedding_conjEmbedding (ι : D.K →+* ℂ) : restrictEmbedding₃ D (cj D ι) = NumberField.ComplexEmbedding.conjugate (restrictEmbedding₃ D ι) := by
  ext y; rfl

theorem phi_xor (ι : D.K →+* ℂ) : Phi D j (cj D ι) ↔ ¬ Phi D j ι := by
  have hnr := NumberField.IsTotallyComplex.complexEmbedding_not_isReal (restrictEmbedding₃ D ι)
  rw [NumberField.ComplexEmbedding.isReal_iff] at hnr
  rw [phi_iff, phi_iff, restrictEmbedding_conjEmbedding]
  constructor
  · intro h1 h2; exact hnr (h1.trans h2.symm)
  · intro h1
    by_contra h2
    have hc : Fintype.card (B.E →+* ℂ) = 2 := by rw [NumberField.Embeddings.card]; exact B.dE
    have h3 : ({restrictEmbedding₃ D ι, NumberField.ComplexEmbedding.conjugate (restrictEmbedding₃ D ι), restrictBaseEmbedding (B := B) j} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hnr e.symm, h1⟩
    have := Finset.card_le_univ ({restrictEmbedding₃ D ι, NumberField.ComplexEmbedding.conjugate (restrictEmbedding₃ D ι), restrictBaseEmbedding (B := B) j} : Finset _)
    omega

def hat (ι : D.K →+* ℂ) : D.K →+* ℂ := if Phi D j ι then ι else cj D ι

def sg (ι : D.K →+* ℂ) : ℤ := if Phi D j ι then -1 else 1

theorem phi_hat (ι : D.K →+* ℂ) : Phi D j (hat D j ι) := by
  unfold hat; split_ifs with h
  · exact h
  · exact (phi_xor D j ι).2 h

theorem hat_conjEmbedding (ι : D.K →+* ℂ) : hat D j (cj D ι) = hat D j ι := by
  unfold hat
  by_cases h : Phi D j ι
  · rw [if_neg ((phi_xor D j ι).1.mt (not_not.2 h)), if_pos h, conjEmbedding_involutive]
  · rw [if_pos ((phi_xor D j ι).2 h), if_neg h]

theorem sign_conjEmbedding (ι : D.K →+* ℂ) : sg D j (cj D ι) = - sg D j ι := by
  unfold sg
  by_cases h : Phi D j ι
  · rw [if_neg ((phi_xor D j ι).1.mt (not_not.2 h)), if_pos h]; norm_num
  · rw [if_pos ((phi_xor D j ι).2 h), if_neg h]
end phi

section tor
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def tU (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (ι : D.K →+* ℂ) (c : Fin D.N) : ℂˣ :=
  if h : (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) c c ≠ 0 then Units.mk0 _ h else 1

variable {D} {k : (D.K →+* ℂ) → GL (Fin D.N) ℂ}

theorem tor_diag (hk : InCompactTorus D k) (ι : D.K →+* ℂ) :
    (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) = diagonal fun c => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) c c := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · rw [diagonal_apply_ne _ h, hk.2 ι a b h]

theorem tor_ne (hk : InCompactTorus D k) (ι : D.K →+* ℂ) (c : Fin D.N) : (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) c c ≠ 0 := by
  have hd := (Matrix.GeneralLinearGroup.det (k ι)).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply, tor_diag hk ι, det_diagonal] at hd
  exact Finset.prod_ne_zero_iff.1 hd c (Finset.mem_univ c)

theorem val_torusCoordinate (hk : InCompactTorus D k) (ι : D.K →+* ℂ) (c : Fin D.N) : ((tU D k ι c : ℂˣ) : ℂ) = (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) c c := by
  simp [tU, tor_ne hk ι c]

theorem tor_eq (hk : InCompactTorus D k) (ι : D.K →+* ℂ) : k ι = dgU (tU D k ι) := by
  apply Units.ext; rw [val_diagonalUnit, tor_diag hk ι]; simp [val_torusCoordinate hk]

theorem tU_cj_of_inCompactTorus (hk : InCompactTorus D k) (ι : D.K →+* ℂ) (c : Fin D.N) : tU D k (cj D ι) c = tU D k ι c := by
  simp [tU, (hk.1 ι).1]

variable (D k)
def uk : (D.K →+* ℂ) × Fin D.N → ℂˣ := fun p => if Phi D j p.1 then (tU D k p.1 p.2)⁻¹ else tU D k p.1 p.2
variable {D k}

theorem Yu_uk_eq_inv (hk : InCompactTorus D k) : TwistedDiagonalPoint D j (uk D j k) = k⁻¹ := by
  funext ι
  rw [Pi.inv_apply, tor_eq hk ι, diagonalUnit_inv₄]
  unfold TwistedDiagonalPoint
  congr 1; funext c
  by_cases h : Phi D j ι <;> simp [wU, uk, h]

theorem zpow_eq_torusCoordinate_zpow_sign_mul (hk : InCompactTorus D k) (ι : D.K →+* ℂ) (c : Fin D.N) (m : ℤ) :
    ((uk D j k (ι, c) : ℂˣ) : ℂ) ^ m = ((tU D k (hat D j ι) c : ℂˣ) : ℂ) ^ (sg D j ι * m) := by
  by_cases h : Phi D j ι
  · simp only [uk, hat, sg, h, if_true, Units.val_inv_eq_inv_val, neg_one_mul, _root_.zpow_neg, _root_.inv_zpow']
  · simp only [uk, hat, sg, h, if_false, one_mul, tU_cj_of_inCompactTorus hk]

theorem compactTorusCharacter_eq_prod (hk : InCompactTorus D k) (e : (D.K →+* ℂ) → Fin D.N → ℤ) :
    CompactTorusCharacter D j e k = ∏ ι ∈ Finset.univ.filter (Phi D j), ∏ c, ((tU D k ι c : ℂˣ) : ℂ) ^ (e ι c) := by
  simp only [CompactTorusCharacter, val_torusCoordinate hk]

theorem zpow_finset_sum₄ {I : Type} (a : ℂ) (ha : a ≠ 0) (s : Finset I) (f : I → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]

theorem prod_places {I : Type} [Fintype I] (h : I → (D.K →+* ℂ)) (hh : ∀ i, Phi D j (h i))
    (a : I → Fin D.N → ℤ) (t : (D.K →+* ℂ) → Fin D.N → ℂˣ) :
    ∏ i, ∏ c, ((t (h i) c : ℂˣ) : ℂ) ^ (a i c) = ∏ ι ∈ Finset.univ.filter (Phi D j), ∏ c,
      ((t ι c : ℂˣ) : ℂ) ^ (∑ i, if h i = ι then a i c else 0) := by
  have e : ∀ ι c, ((t ι c : ℂˣ) : ℂ) ^ (∑ i, if h i = ι then a i c else 0) =
      ∏ i, if h i = ι then ((t ι c : ℂˣ) : ℂ) ^ (a i c) else 1 := by
    intro ι c; rw [zpow_finset_sum₄ _ (t ι c).ne_zero]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp only [e]
  symm
  calc ∏ ι ∈ Finset.univ.filter (Phi D j), ∏ c, ∏ i, (if h i = ι then ((t ι c : ℂˣ) : ℂ) ^ (a i c) else 1)
      = ∏ ι ∈ Finset.univ.filter (Phi D j), ∏ i, ∏ c, (if h i = ι then ((t ι c : ℂˣ) : ℂ) ^ (a i c) else 1) :=
        Finset.prod_congr rfl fun ι _ => Finset.prod_comm
    _ = ∏ i, ∏ ι ∈ Finset.univ.filter (Phi D j), ∏ c, (if h i = ι then ((t ι c : ℂˣ) : ℂ) ^ (a i c) else 1) :=
        Finset.prod_comm
    _ = ∏ i, ∏ c, ∏ ι ∈ Finset.univ.filter (Phi D j), (if h i = ι then ((t ι c : ℂˣ) : ℂ) ^ (a i c) else 1) :=
        Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => by
        rw [Finset.prod_ite_eq]; simp [hh i]
end tor

section inj
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def unitExpI : ℂˣ := Units.mk0 (Complex.exp ((1 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

theorem zU_zpow_injective {a b : ℤ} (h : ((unitExpI : ℂˣ) : ℂ) ^ a = ((unitExpI : ℂˣ) : ℂ) ^ b) : a = b := by
  simp only [unitExpI, Units.val_mk0, ← Complex.exp_int_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hn
  simp at him
  by_cases hn0 : n = 0
  · subst hn0; simp at him; exact_mod_cast him
  · exfalso
    have : Real.pi = ((a - b : ℤ) : ℝ) / ((2 * n : ℤ) : ℝ) := by
      push_cast
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
      field_simp
      linarith
    exact irrational_pi.ne_rational _ _ this

theorem diagonalUnit_mem_unitaryGroup {n : ℕ} (t : Fin n → ℂˣ) (ht : ∀ c, ((t c : ℂˣ) : ℂ) * star ((t c : ℂˣ) : ℂ) = 1) :
    (dgU t).val ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, val_diagonalUnit, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]; congr 1; funext c; exact ht c

theorem eq_of_compactTorusCharacter_eq (e e' : (D.K →+* ℂ) → Fin D.N → ℤ) (h : ∀ k, InCompactTorus D k → CompactTorusCharacter D j e k = CompactTorusCharacter D j e' k)
    (ι0 : D.K →+* ℂ) (h0 : Phi D j ι0) : e ι0 = e' ι0 := by
  funext c0
  set tz : Fin D.N → ℂˣ := Function.update (fun _ => (1 : ℂˣ)) c0 unitExpI with htz
  set kz : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => if ι = ι0 ∨ ι = cj D ι0 then dgU tz else 1 with hkz
  have hc : ∀ ι, (cj D ι = ι0 ∨ cj D ι = cj D ι0) ↔ (ι = ι0 ∨ ι = cj D ι0) := by
    intro ι; constructor
    · rintro (h1 | h1)
      · right; rw [← h1, conjEmbedding_involutive]
      · left; rw [← conjEmbedding_involutive D ι, h1, conjEmbedding_involutive]
    · rintro (h1 | h1)
      · right; rw [h1]
      · left; rw [h1, conjEmbedding_involutive]
  have hunit : ∀ c, ((tz c : ℂˣ) : ℂ) * star ((tz c : ℂˣ) : ℂ) = 1 := by
    intro c
    by_cases hc0 : c = c0
    · subst hc0
      simp only [htz, Function.update_self, unitExpI, Units.val_mk0]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
    · simp [htz, Function.update_of_ne hc0]
  have hk : InCompactTorus D kz := by
    refine ⟨fun ι => ⟨?_, ?_⟩, fun ι a b hab => ?_⟩
    · simp only [hkz]
      by_cases h1 : ι = ι0 ∨ ι = cj D ι0
      · rw [if_pos ((hc ι).2 h1), if_pos h1]
      · rw [if_neg ((hc ι).not.2 h1), if_neg h1]
    · simp only [hkz]; split_ifs
      · exact diagonalUnit_mem_unitaryGroup tz hunit
      · simpa using (Matrix.unitaryGroup (Fin D.N) ℂ).one_mem
    · simp only [hkz]; split_ifs
      · rw [val_diagonalUnit, diagonal_apply_ne _ hab]
      · simp [hab]
  have key : ∀ f : (D.K →+* ℂ) → Fin D.N → ℤ, CompactTorusCharacter D j f kz = ((unitExpI : ℂˣ) : ℂ) ^ (f ι0 c0) := by
    intro f
    unfold CompactTorusCharacter
    rw [Finset.prod_eq_single ι0]
    · simp only [hkz, true_or, if_true, val_diagonalUnit, diagonal_apply_eq]
      rw [Finset.prod_eq_single c0]
      · simp [htz]
      · intro b _ hb; simp [htz, Function.update_of_ne hb]
      · simp
    · intro ι hι hne
      have hph : Phi D j ι := (Finset.mem_filter.1 hι).2
      have h2 : ι ≠ cj D ι0 := fun e2 => (phi_xor D j ι0).1 (e2 ▸ hph) h0
      simp only [hkz]
      rw [if_neg (by tauto)]
      simp
    · intro hn; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩) hn
  have := h kz hk
  rw [key, key] at this
  exact zU_zpow_injective this
end inj

end ArtinGaloisProofs.TorusLaurentCharacters

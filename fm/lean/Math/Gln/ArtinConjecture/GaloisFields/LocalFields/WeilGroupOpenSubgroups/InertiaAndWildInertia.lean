import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.FiniteIndexSubgroups
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TeichmullerLift
import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.WeilGroupDegrees
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

abbrev nK (x : LF) (z : x.Kb) : ℝ := spectralNorm x.K x.Kb z

theorem alg (z : x.Kb) : IsAlgebraic x.K z := Algebra.IsAlgebraic.isAlgebraic z

theorem closureSpectralNorm_mul (a b : x.Kb) : nK x (a * b) = nK x a * nK x b := by
  have := map_mul (spectralMulAlgNorm x.K x.Kb) a b
  simpa only [spectralMulAlgNorm_def] using this

theorem closure_norm_add_le_max (a b : x.Kb) : nK x (a + b) ≤ max (nK x a) (nK x b) := isNonarchimedean_spectralNorm a b

theorem closure_norm_neg (a : x.Kb) : nK x (-a) = nK x a := spectralNorm_neg (alg a)

theorem closure_norm_sub_le_max (a b : x.Kb) : nK x (a - b) ≤ max (nK x a) (nK x b) := by
  rw [sub_eq_add_neg, ← closure_norm_neg b]; exact closure_norm_add_le_max _ _

theorem closure_norm_sub_comm (a b : x.Kb) : nK x (a - b) = nK x (b - a) := by rw [← closure_norm_neg, neg_sub]

theorem closure_norm_algEquiv (σ : x.Kb ≃ₐ[x.K] x.Kb) (z : x.Kb) : nK x (σ z) = nK x z := (spectralNorm_eq_of_equiv σ z).symm

theorem closure_norm_algebraMap (k : x.K) : nK x (algebraMap x.K x.Kb k) = ‖k‖ := spectralNorm_extends k

theorem closure_norm_zero : nK x 0 = 0 := spectralNorm_zero

theorem closure_norm_one : nK x 1 = 1 := spectralNorm_one

theorem closure_norm_nonneg (z : x.Kb) : 0 ≤ nK x z := spectralNorm_nonneg z

theorem closure_norm_pos {z : x.Kb} (h : z ≠ 0) : 0 < nK x z := LocalCorrespondence.ExtensionUniformizerNorm.spec_pos h

theorem closureSpectralNorm_inv {z : x.Kb} (h : z ≠ 0) : nK x z⁻¹ = (nK x z)⁻¹ := LocalCorrespondence.ExtensionUniformizerNorm.spec_inv h

theorem closure_norm_div {a b : x.Kb} (hb : b ≠ 0) : nK x (a / b) = nK x a / nK x b := by
  rw [div_eq_mul_inv, closureSpectralNorm_mul, closureSpectralNorm_inv hb, div_eq_mul_inv]

theorem closure_norm_pow (a : x.Kb) (n : ℕ) : nK x (a ^ n) = nK x a ^ n := by
  induction n with
  | zero => simp [closure_norm_one]
  | succ n ih => rw [pow_succ, closureSpectralNorm_mul, ih, pow_succ]

theorem closure_norm_eq_zero_iff {z : x.Kb} : nK x z = 0 ↔ z = 0 := by
  constructor
  · intro h; by_contra h'; exact (closure_norm_pos h').ne' h
  · rintro rfl; exact closure_norm_zero

theorem closure_norm_add_eq_of_lt {a c : x.Kb} (h : nK x c < nK x a) : nK x (a + c) = nK x a := by
  apply le_antisymm
  · exact (closure_norm_add_le_max a c).trans (max_le le_rfl h.le)
  · have := closure_norm_sub_le_max (a + c) c
    rw [add_sub_cancel_right] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (not_le.2 h)

theorem closure_norm_eq_of_sub_lt {a b : x.Kb} (h : nK x (a - b) < nK x a) : nK x b = nK x a := by
  have := closure_norm_add_eq_of_lt (a := a) (c := -(a - b)) (by rw [closure_norm_neg]; exact h)
  rwa [neg_sub, add_sub_cancel] at this


theorem mul_fst (a b : x.W) (z : x.Kb) : (a * b).1.1 z = a.1.1 (b.1.1 z) := rfl

theorem inv_fst (a : x.W) (z : x.Kb) : (a⁻¹).1.1 z = a.1.1.symm z := rfl

theorem one_fst (z : x.Kb) : (1 : x.W).1.1 z = z := rfl

def Ine (x : LF) : Subgroup x.W where
  carrier := {w | ∀ z, nK x z ≤ 1 → nK x (w.1.1 z - z) < 1}
  one_mem' := fun z _ => by rw [one_fst, sub_self, closure_norm_zero]; exact one_pos
  mul_mem' := fun {a b} ha hb z hz => by
    rw [mul_fst, show a.1.1 (b.1.1 z) - z = (a.1.1 (b.1.1 z) - b.1.1 z) + (b.1.1 z - z) by ring]
    exact lt_of_le_of_lt (closure_norm_add_le_max _ _) (max_lt (ha _ (by rw [closure_norm_algEquiv]; exact hz)) (hb z hz))
  inv_mem' := fun {a} ha z hz => by
    rw [inv_fst]
    have h1 := ha (a.1.1.symm z) (by
      have := closure_norm_algEquiv a.1.1 (a.1.1.symm z); rw [AlgEquiv.apply_symm_apply] at this; rw [← this]; exact hz)
    rw [AlgEquiv.apply_symm_apply, closure_norm_sub_comm] at h1
    exact h1

def Wild (x : LF) : Subgroup x.W where
  carrier := {w | ∀ z, z ≠ 0 → nK x (w.1.1 z - z) < nK x z}
  one_mem' := fun z hz => by rw [one_fst, sub_self, closure_norm_zero]; exact closure_norm_pos hz
  mul_mem' := fun {a b} ha hb z hz => by
    rw [mul_fst, show a.1.1 (b.1.1 z) - z = (a.1.1 (b.1.1 z) - b.1.1 z) + (b.1.1 z - z) by ring]
    have h1 := ha (b.1.1 z) (by simpa using hz)
    rw [closure_norm_algEquiv] at h1
    exact lt_of_le_of_lt (closure_norm_add_le_max _ _) (max_lt h1 (hb z hz))
  inv_mem' := fun {a} ha z hz => by
    rw [inv_fst]
    have hz' : a.1.1.symm z ≠ 0 := by simpa using hz
    have h1 := ha (a.1.1.symm z) hz'
    have h2 := closure_norm_algEquiv a.1.1 (a.1.1.symm z)
    rw [AlgEquiv.apply_symm_apply] at h1 h2
    rw [closure_norm_sub_comm, h2]
    exact h1

theorem conj_fst (g a : x.W) (z : x.Kb) :
    (g * a * g⁻¹).1.1 z - z = g.1.1 (a.1.1 (g.1.1.symm z) - g.1.1.symm z) := by
  rw [map_sub, mul_fst, mul_fst, inv_fst, AlgEquiv.apply_symm_apply]

instance Ine_normal : (Ine x).Normal := ⟨fun a ha g z hz => by
  rw [conj_fst, closure_norm_algEquiv]
  exact ha _ (by
    have := closure_norm_algEquiv g.1.1 (g.1.1.symm z); rw [AlgEquiv.apply_symm_apply] at this; rw [← this]; exact hz)⟩

instance Wild_normal : (Wild x).Normal := ⟨fun a ha g z hz => by
  rw [conj_fst, closure_norm_algEquiv]
  have := closure_norm_algEquiv g.1.1 (g.1.1.symm z)
  rw [AlgEquiv.apply_symm_apply] at this
  rw [this]
  exact ha _ (by simpa using hz)⟩

theorem Wild_le : Wild x ≤ Ine x := fun w hw z hz => by
  by_cases h0 : z = 0
  · rw [h0, map_zero, sub_zero, closure_norm_zero]; exact one_pos
  · exact lt_of_lt_of_le (hw z h0) hz

theorem teich {z : x.Kb} (hz : nK x z ≤ 1) :
    ∃ f : ℕ, 0 < f ∧ ∃ ζ : x.Kb, ζ ^ x.q ^ f = ζ ∧ nK x (z - ζ) < 1 := by
  set L := IntermediateField.adjoin x.K {z} with hLdef
  have : FiniteDimensional x.K L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  obtain ⟨y, e, -, he, -, -⟩ := ext_of L
  obtain ⟨a, ha⟩ := (he z).1 (IntermediateField.mem_adjoin_simple_self x.K z)
  have hsa : spectralNorm y.K y.Kb (e.b z) ≤ 1 := LocalCorrespondence.ExtensionUniformizerNorm.fwd_le e hz
  rw [ha, spectralNorm_extends] at hsa
  obtain ⟨ζ', hζ', hn⟩ := ArtinGaloisProofs.NormCharacterOnUnits.tch hsa
  obtain ⟨f, hf, -⟩ := ArtinGaloisProofs.KrasnerLocalFields.im_ex e
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · have := ArtinGaloisProofs.WeilGroupInducedCharacters.q_two y; rw [hf, h, pow_zero] at this; omega
    · exact h
  refine ⟨f, hf0, e.b.symm (algebraMap y.K y.Kb ζ'), ?_, ?_⟩
  · rw [← map_pow, ← map_pow, ← hf, hζ']
  · apply (LocalCorrespondence.model_extension_aux_holds x y e _).1
    rw [map_sub, ha, RingEquiv.apply_symm_apply, ← map_sub, spectralNorm_extends]
    exact hn

theorem mem_Ine_of_deg {w : x.W} (hw : LF.deg w = 0) : w ∈ Ine x := fun z hz => by
  obtain ⟨f, hf, ζ, hζ, hn⟩ := teich hz
  have h1 := ArtinGaloisProofs.WeilGroupInducedCharacters.act_W x w f hf ζ hζ
  rw [hw, Int.zero_emod] at h1
  simp only [Int.toNat_zero, pow_zero, pow_one] at h1
  rw [show w.1.1 z - z = w.1.1 (z - ζ) - (z - ζ) by rw [map_sub, h1]; ring]
  exact lt_of_le_of_lt (closure_norm_sub_le_max _ _) (max_lt (by rw [closure_norm_algEquiv]; exact hn) hn)

theorem comm_mem_Ine (a b : x.W) : a * b * a⁻¹ * b⁻¹ ∈ Ine x := mem_Ine_of_deg (by
  rw [ArtinGaloisProofs.WeilGroupInducedCharacters.deg_mul, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_mul, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_mul, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_inv, ArtinGaloisProofs.WeilGroupInducedCharacters.deg_inv]; ring)


theorem ratio {g : x.W} (hg : g ∈ Ine x) {z w : x.Kb} (hz : z ≠ 0) (hw : w ≠ 0) (hn : nK x w = nK x z) :
    nK x ((g.1.1 w / w) / (g.1.1 z / z) - 1) < 1 := by
  set u := w / z with hu
  have hu0 : u ≠ 0 := div_ne_zero hw hz
  have hnu : nK x u = 1 := by rw [hu, closure_norm_div hz, hn, div_self (closure_norm_pos hz).ne']
  have hwz : w = u * z := by rw [hu, div_mul_cancel₀ _ hz]
  have hgz : g.1.1 z ≠ 0 := by simpa using hz
  have hgu : g.1.1 u ≠ 0 := by simpa using hu0
  have e1 : (g.1.1 w / w) / (g.1.1 z / z) - 1 = (g.1.1 u - u) / u := by
    rw [hwz, map_mul]
    field_simp
  rw [e1, closure_norm_div hu0, hnu, div_one]
  exact hg u hnu.le

theorem one_of_near {B : x.Kb} (h : nK x (B - 1) < 1) : nK x B = 1 := by
  have := closure_norm_add_eq_of_lt (a := (1 : x.Kb)) (c := B - 1) (by rw [closure_norm_one]; exact h)
  rwa [add_sub_cancel, closure_norm_one] at this

theorem tame {s t : x.W} (hs : s ∈ Ine x) (ht : t ∈ Ine x) : s * t * s⁻¹ * t⁻¹ ∈ Wild x := fun z hz => by
  set z1 := t.1.1.symm z with hz1
  set z2 := s.1.1.symm z1 with hz2
  set z3 := t.1.1 z2 with hz3
  have hcz : (s * t * s⁻¹ * t⁻¹).1.1 z = s.1.1 z3 := by
    rw [mul_fst, mul_fst, mul_fst, inv_fst, inv_fst]
  have e1 : s.1.1 z2 = z1 := by rw [hz2, AlgEquiv.apply_symm_apply]
  have e2 : t.1.1 z1 = z := by rw [hz1, AlgEquiv.apply_symm_apply]
  have h1 : z1 ≠ 0 := by rw [hz1]; simpa using hz
  have h2 : z2 ≠ 0 := by rw [hz2]; simpa using h1
  have h3 : z3 ≠ 0 := by rw [hz3]; simpa using h2
  have n32 : nK x z3 = nK x z2 := by rw [hz3, closure_norm_algEquiv]
  have n21 : nK x z2 = nK x z1 := by
    have := closure_norm_algEquiv s.1.1 z2
    rw [e1] at this
    exact this.symm
  set A := (s.1.1 z3 / z3) / (s.1.1 z2 / z2) with hA
  set B := (t.1.1 z2 / z2) / (t.1.1 z1 / z1) with hB
  have hA1 : nK x (A - 1) < 1 := ratio hs h2 h3 n32
  have hB1 : nK x (B - 1) < 1 := ratio ht h1 h2 n21
  have hB2 : nK x B = 1 := one_of_near hB1
  have key : s.1.1 z3 / z = A * B := by
    rw [hA, hB, e1, e2, ← hz3]
    have hs3 : s.1.1 z3 ≠ 0 := by simpa using h3
    field_simp
  have hAB : nK x (A * B - 1) < 1 := by
    rw [show A * B - 1 = (A - 1) * B + (B - 1) by ring]
    refine lt_of_le_of_lt (closure_norm_add_le_max _ _) (max_lt ?_ hB1)
    rw [closureSpectralNorm_mul, hB2, mul_one]; exact hA1
  rw [hcz, show s.1.1 z3 - z = (s.1.1 z3 / z - 1) * z by field_simp, closureSpectralNorm_mul, key]
  exact mul_lt_of_lt_one_left (closure_norm_pos hz) hAB

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.CharacterBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence

section hilb
variable {F : Type} [Field F] [NumberField F]

def nq (a : Dat F) : ℝ := (ip a a).re

theorem term_zero (b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : term 0 b z p = 0 := by simp [term]

theorem fin_zero : HasFiniteNorm (0 : Dat F) := by
  refine ⟨fun x _ => ?_, 0, fun x _ _ => ?_⟩
  · simp only [term_zero, norm_zero]; exact summable_zero
  · simp [Z, term_zero]

theorem dataInner_zero_left {b : Dat F} (hb : HasFiniteNorm b) : ip 0 b = 0 := by
  have := datumInner_smul_left (0 : ℂ) (fin_zero (F := F)) hb
  rwa [smul_zero, zero_mul] at this

theorem fin_sub {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : HasFiniteNorm (a - b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b]; exact fin_add ha (fin_smul _ hb)

theorem fin_sum {ι : Type} (s : Finset ι) (a : ι → Dat F) (h : ∀ i ∈ s, HasFiniteNorm (a i)) : HasFiniteNorm (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using fin_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact fin_add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem dataInner_add_right {a b c : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) (hc : HasFiniteNorm c) : ip a (b + c) = ip a b + ip a c := by
  rw [datumInner_conj_symm (fin_add hb hc) ha, datumInner_add_left hb hc ha, star_add, ← datumInner_conj_symm hb ha, ← datumInner_conj_symm hc ha]

theorem dataInner_smul_right {a b : Dat F} (z : ℂ) (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip a (z • b) = star z * ip a b := by
  rw [datumInner_conj_symm (fin_smul z hb) ha, datumInner_smul_left z hb ha, star_mul', ← datumInner_conj_symm hb ha]

theorem dataInner_neg_left {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip (-a) b = - ip a b := by
  rw [← neg_one_smul ℂ a, datumInner_smul_left _ ha hb]; ring

theorem dataInner_sub_left {a b c : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) (hc : HasFiniteNorm c) : ip (a - b) c = ip a c - ip b c := by
  rw [sub_eq_add_neg, datumInner_add_left ha (by rw [← neg_one_smul ℂ b]; exact fin_smul _ hb) hc, dataInner_neg_left hb hc]; ring

theorem dataInner_sub_right {a b c : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) (hc : HasFiniteNorm c) : ip a (b - c) = ip a b - ip a c := by
  rw [datumInner_conj_symm (fin_sub hb hc) ha, dataInner_sub_left hb hc ha, star_sub, ← datumInner_conj_symm hb ha, ← datumInner_conj_symm hc ha]

theorem dataInner_sum_left {ι : Type} (s : Finset ι) (a : ι → Dat F) (b : Dat F) (h : ∀ i ∈ s, HasFiniteNorm (a i)) (hb : HasFiniteNorm b) :
    ip (∑ i ∈ s, a i) b = ∑ i ∈ s, ip (a i) b := by
  induction s using Finset.induction_on with
  | empty => simp [dataInner_zero_left hb]
  | insert j s hj ih =>
    have h' : ∀ i ∈ s, HasFiniteNorm (a i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, datumInner_add_left (h j (Finset.mem_insert_self _ _)) (fin_sum s a h') hb, ih h']

theorem dataInner_sum_right {ι : Type} (s : Finset ι) (a : ι → Dat F) (b : Dat F) (h : ∀ i ∈ s, HasFiniteNorm (a i)) (hb : HasFiniteNorm b) :
    ip b (∑ i ∈ s, a i) = ∑ i ∈ s, ip b (a i) := by
  rw [datumInner_conj_symm (fin_sum s a h) hb, dataInner_sum_left s a b h hb, star_sum]
  exact Finset.sum_congr rfl fun i hi => (datumInner_conj_symm (h i hi) hb).symm

theorem nq_nonneg₂ {a : Dat F} (ha : HasFiniteNorm a) : 0 ≤ nq a := (norm_datumInner_self ha).1

theorem norm_dataInner_self {a : Dat F} (ha : HasFiniteNorm a) : ‖ip a a‖ = nq a := (norm_datumInner_self ha).2

theorem ip_self_eq_nq {a : Dat F} (ha : HasFiniteNorm a) : ip a a = (nq a : ℂ) := by
  have h1 : ip a a = star (ip a a) := datumInner_conj_symm ha ha
  apply Complex.ext
  · simp [nq]
  · have := congrArg Complex.im h1
    simp at this; simp; linarith

theorem cs' {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ‖ip a b‖ ≤ √(nq a) * √(nq b) := by
  rw [← Real.sqrt_mul (nq_nonneg₂ ha)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← norm_dataInner_self ha, ← norm_dataInner_self hb]; exact datumInner_cauchy_schwarz ha hb

theorem nq_sub_expand {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) :
    nq (a - b) = nq a - 2 * (ip a b).re + nq b := by
  have e : ip (a - b) (a - b) = ip a a - ip a b - ip b a + ip b b := by
    rw [dataInner_sub_left ha hb (fin_sub ha hb), dataInner_sub_right ha ha hb, dataInner_sub_right hb ha hb]; ring
  have e2 : (ip b a).re = (ip a b).re := by rw [datumInner_conj_symm ha hb]; simp
  unfold nq; rw [e]; simp only [Complex.add_re, Complex.sub_re]; rw [e2]; ring

theorem nq_add_expand {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) :
    nq (a + b) = nq a + 2 * (ip a b).re + nq b := by
  have h := nq_sub_expand ha (fin_smul (-1) hb)
  have e : a - (-1 : ℂ) • b = a + b := by simp
  rw [e] at h; rw [h, dataInner_smul_right _ ha hb]
  have : nq ((-1 : ℂ) • b) = nq b := by
    unfold nq; rw [datumInner_smul_left _ hb (fin_smul _ hb), dataInner_smul_right _ hb hb]; simp
  rw [this]; simp

theorem sqrt_normSq_sub_le {a b : Dat F} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : √(nq (a - b)) ≤ √(nq a) + √(nq b) := by
  rw [Real.sqrt_le_left (by positivity)]
  have := cs' ha hb
  have h2 : -(ip a b).re ≤ ‖ip a b‖ := by
    have := Complex.abs_re_le_norm (ip a b); rw [abs_le] at this; linarith
  rw [nq_sub_expand ha hb]
  nlinarith [Real.sq_sqrt (nq_nonneg₂ ha), Real.sq_sqrt (nq_nonneg₂ hb), Real.sqrt_nonneg (nq a), Real.sqrt_nonneg (nq b)]

theorem abs_normSq_sub_normSq_le {a c : Dat F} (ha : HasFiniteNorm a) (hc : HasFiniteNorm c) :
    |nq a - nq c| ≤ √(nq (a - c)) * (√(nq a) + √(nq c)) := by
  have hac := fin_sub ha hc
  have e : (nq a - nq c : ℂ) = ip (a - c) a + ip c (a - c) := by
    rw [dataInner_sub_left ha hc ha, dataInner_sub_right hc ha hc, ip_self_eq_nq ha, ip_self_eq_nq hc]; ring
  have e' : nq a - nq c = (ip (a - c) a + ip c (a - c)).re := by
    rw [← e]; simp
  rw [e']
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h1 := cs' hac ha
  have h2 := cs' hc hac
  nlinarith [Real.sqrt_nonneg (nq (a - c)), Real.sqrt_nonneg (nq a), Real.sqrt_nonneg (nq c)]

end hilb
end ArtinGaloisProofs.e_core

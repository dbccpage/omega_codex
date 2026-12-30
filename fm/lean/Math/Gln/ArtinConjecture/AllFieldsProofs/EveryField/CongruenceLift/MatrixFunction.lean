import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CongruenceLift.Idempotents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftCore
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy LiftAlg
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R] {𝔫 I I' : Ideal R} {η θ : R}

def fac (hI : I' ≤ I) : Mat n (R ⧸ I') →+* Mat n (R ⧸ I) := (Ideal.Quotient.factor hI).mapMatrix

@[simp] theorem factor_quotientMatrix (hI : I' ≤ I) (a : Mat n R) : fac hI (qm I' a) = qm I a := by ext i k; rfl

theorem ker_mul (hI : I' ≤ I) (h𝔫 : 𝔫 * I ≤ I') {z : Mat n R} (hz : qm 𝔫 z = 1) {k : Mat n (R ⧸ I')} (hk : fac hI k = 0) :
    k * qm I' z = k ∧ qm I' z * k = k := by
  obtain ⟨m, rfl⟩ := matrixQuotientMap_surjective k
  rw [factor_quotientMatrix] at hk
  have hm := mem_smul_top.1 (matrixQuotientMap_eq_zero_iff.1 hk)
  have hz' : ∀ i l, (z - 1) i l ∈ 𝔫 := fun i l => by simpa using quotientMatrix_eq_iff₂.1 (hz.trans (map_one (qm 𝔫)).symm) i l
  constructor
  · rw [← map_mul, quotientMatrix_eq_iff₂]
    intro i l
    rw [← Matrix.sub_apply, show m * z - m = m * (z - 1) by noncomm_ring, Matrix.mul_apply]
    exact sum_mem fun j _ => by rw [mul_comm]; exact h𝔫 (Ideal.mul_mem_mul (hz' j l) (hm i j))
  · rw [← map_mul, quotientMatrix_eq_iff₂]
    intro i l
    rw [← Matrix.sub_apply, show z * m - m = (z - 1) * m by noncomm_ring, Matrix.mul_apply]
    exact sum_mem fun j _ => h𝔫 (Ideal.mul_mem_mul (hz' i j) (hm j l))

omit [Fact p.Prime] in
theorem realise [Finite R] (hI : I' ≤ I) (hI𝔫 : I ≤ 𝔫) (d : Idem (n := n) I I' 𝔫 η θ)
    (x : 𝔾 p → Mat n R) (Hs : Subgroup (𝔾 p)) (res : ∀ g ∈ Hs, qm 𝔫 (x g) = 1)
    (cont : IsLocallyConstant fun g : Hs => x g) (fx : ∀ g ∈ Hs, toAbsoluteGalois p g = 1 → Cong (I • ⊤) (x g) 1)
    (mul : ∀ g ∈ Hs, ∀ h ∈ Hs, Cong (I • ⊤) (x (g * h)) (x g * x h))
    (G : 𝔾 p → Mat n (R ⧸ I')) (Gcont : IsLocallyConstant fun g : Hs => G g)
    (Gfx : ∀ g ∈ Hs, toAbsoluteGalois p g = 1 → G g = 1) (Gx : ∀ g ∈ Hs, fac hI (G g) = qm I (x g))
    (Filtration_mul_mem : ∀ g ∈ Hs, ∀ h ∈ Hs, G (g * h) = G g * G h) :
    ∃ y : 𝔾 p → Mat n R, IsLocallyConstant (fun g : Hs => y g) ∧ (∀ g ∈ Hs, qm I' (y g) = G g) ∧
      (∀ g, η • y g = 0) ∧ (∀ g, (θ - η) • y g = (θ - η) • x g) ∧
      (∀ g ∈ Hs, toAbsoluteGalois p g = 1 → Cong (I' • ⊤) (y g) 1) ∧ (∀ g ∈ Hs, Cong (I • ⊤) (y g) (x g)) ∧
      ∀ g ∈ Hs, ∀ h ∈ Hs, Cong (I' • ⊤) (y (g * h)) (y g * y h) := by
  let s := Function.surjInv (matrixQuotientMap_surjective (n := n) (J := I'))
  have hs : ∀ a, qm I' (s a) = a := Function.surjInv_eq _
  let y : 𝔾 p → Mat n R := fun g => (1 - θ) • s (G g) + (θ - η) • x g
  have qy : ∀ g ∈ Hs, qm I' (y g) = G g := fun g hg => by
    rw [← hs (G g), quotientMatrix_eq_iff₂]
    intro i k
    have hxs : qm I (x g) = qm I (s (G g)) := by rw [← factor_quotientMatrix hI (s (G g)), hs, Gx g hg]
    simp only [y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := sub_mem (d.θI _ (quotientMatrix_eq_iff₂.1 hxs i k)) (I'.mul_mem_right (x g i k) d.ηI')
    convert this using 1; ring
  have ey : ∀ g, η • y g = 0 := fun g => by
    simp only [y, smul_add, smul_smul]
    rw [show η * (1 - θ) = 0 by linear_combination -d.θη, show η * (θ - η) = 0 by linear_combination d.θη - d.ηη]
    simp
  have νν : (θ - η) * (θ - η) = θ - η := by linear_combination d.θθ - 2 * d.θη + d.ηη
  have vy : ∀ g, (θ - η) • y g = (θ - η) • x g := fun g => by
    simp only [y, smul_add, smul_smul, νν]
    rw [show (θ - η) * (1 - θ) = 0 by linear_combination d.θη - d.θθ]
    simp
  have qyI : ∀ g ∈ Hs, qm I (y g) = qm I (x g) := fun g hg => by rw [← factor_quotientMatrix hI, qy g hg, Gx g hg]
  refine ⟨y, cont.comp₂ Gcont fun a b => (1 - θ) • s b + (θ - η) • a, qy, ey, vy, fun g hg h1 => ?_, fun g hg => ?_,
    fun g hg h hh => ?_⟩
  · obtain ⟨u, hu, eu⟩ := fx g hg h1
    exact cong_of d le_rfl (by rw [qy g hg, Gfx g hg h1, map_one]) (map_one _) (ey g) (mem_smul_top.1 hu) (by rw [vy, eu])
  · exact cong_of d hI (qyI g hg) (res g hg) (ey g) (u := 0) (by simp) (by rw [vy, add_zero, one_mul])
  · obtain ⟨u, hu, eu⟩ := mul g hg h hh
    refine cong_of d le_rfl (by rw [qy _ (mul_mem hg hh), map_mul, qy g hg, qy h hh, Filtration_mul_mem g hg h hh]) ?_ (ey _)
      (mem_smul_top.1 hu) ?_
    · rw [map_mul, quotientMatrix_eq_mono hI𝔫 (qyI g hg), quotientMatrix_eq_mono hI𝔫 (qyI h hh), res g hg, res h hh, one_mul]
    · have key : ∀ a b : Mat n R, (θ - η) • (a * b) = ((θ - η) • a) * ((θ - η) • b) := fun a b => by
        rw [smul_mul_smul_comm, νν]
      rw [vy, eu, key (1 + u) (x g * x h), key (1 + u) (y g * y h), key (x g), key (y g), vy, vy]

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftCore

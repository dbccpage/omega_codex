import Gln.ArtinConjecture.GaloisFields.PadicGroups.ColumnAverageIteration.BoxFourierTransform
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5y_x1iter3
open ArtinGalois.EllipticWhittakerLocal

theorem piCongrLeft_const_apply {ι ι' β : Type} (e : ι ≃ ι') (f : ι → β) (a : ι') :
    (Equiv.piCongrLeft (fun _ => β) e f) a = f (e.symm a) := by
  simp [Equiv.piCongrLeft_apply]

theorem mul_one_add {K : Type} [Field K] {n r : ℕ} (M Z : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a l : Fin n, l.val < r → M a l = if a = l then 1 else 0) (hZ : ∀ l b : Fin n, r ≤ l.val → Z l b = 0) :
    M * (1 + Z) = M + Z := by
  rw [Matrix.mul_add, Matrix.mul_one]
  congr 1
  ext a b
  rw [Matrix.mul_apply]
  have : ∀ l, M a l * Z l b = if a = l then Z l b else 0 := by
    intro l
    by_cases hl : l.val < r
    · rw [hM a l hl]; split_ifs <;> simp
    · rw [hZ l b (by omega), mul_zero]; split_ifs <;> rfl
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def eU {XT B : Type} [MeasurableSpace XT] [MeasurableSpace B] [Subsingleton XT] (x0 : XT) : B ≃ᵐ XT × B where
  toFun b := (x0, b)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  measurable_toFun := measurable_const.prodMk measurable_id
  measurable_invFun := measurable_snd

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem upperRightUnipotent_last (m r : ℕ) (z : Fin r × Fin (m + 1 - m - 1) → Q.x.K) : Q.nZ (m + 1) r m z = 1 := by
  ext a b
  simp only [QL.nZ, Matrix.of_apply, Matrix.one_apply]
  rw [dif_neg (by have := b.isLt; omega)]

theorem stabiliserQuotientSection_last (m r : ℕ) (X : Fin (m - r) × Fin r → Q.y.K) (yd : QL.TYd (m + 1) r m → Q.y.K)
    (yk : QL.TYk (m + 1) r m → Q.x.K) (z : Fin r × Fin (m + 1 - m - 1) → Q.x.K) :
    Q.stabiliserQuotientSection (m + 1) r m X yd yk z = Q.uJ (m + 1) r m X yd yk z := by
  have hz : z = fun _ => 0 := funext fun p => absurd p.2.isLt (by omega)
  rw [QL.stabiliserQuotientSection, upperRightUnipotent_last, Matrix.mul_one, hz]

theorem correctedOrbitalIntegral_last (m r : ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.IteratedOrbitalIntegralOnSection (m + 1) r m Φ a = Q.IteratedOrbitalIntegral (m + 1) r m Φ a := by
  unfold QL.IteratedOrbitalIntegralOnSection QL.IteratedOrbitalIntegral
  simp only [stabiliserQuotientSection_last]

def eA (n r : ℕ) (hN : 2 * r < n) : QL.TA n r ≃ QL.TYd n r r :=
  Equiv.subtypeEquivRight fun p => ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩

def eB (n r : ℕ) (hN : 2 * r < n) : QL.UpperTriangularTailIndex n r ≃ QL.TYk n r r :=
  Equiv.subtypeEquivRight fun p => ⟨fun h => ⟨h.1, by omega, by omega⟩, fun h => ⟨h.1, by omega⟩⟩

theorem stabiliserQuotientSection_first (n r : ℕ) (hN : 2 * r < n) (X : Fin (r - r) × Fin r → Q.y.K) (yd : QL.TYd n r r → Q.y.K)
    (yk : QL.TYk n r r → Q.x.K) (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Q.stabiliserQuotientSection n r r X yd yk z = Q.uR n r (fun t => yd (eA n r hN t)) (fun t => yk (eB n r hN t)) z := by
  rw [QL.stabiliserQuotientSection]
  have h1 : Q.nZ n r r z = 1 + (Q.nZ n r r z - 1) := (add_sub_cancel _ _).symm
  have hM : ∀ a l : Fin n, l.val < r → Q.uJ n r r X yd yk (fun _ => 0) a l = if a = l then 1 else 0 := by
    intro a l hl
    by_cases hal : a = l
    · subst hal; simp [QL.uJ]
    · simp only [QL.uJ, Matrix.of_apply, if_neg hal]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hZ : ∀ l b : Fin n, r ≤ l.val → (Q.nZ n r r z - 1) l b = 0 := by
    intro l b hl
    simp only [QL.nZ, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    rw [dif_neg (by omega)]
    split_ifs <;> simp
  rw [h1, mul_one_add _ _ hM hZ]
  ext a b
  simp only [QL.uJ, QL.uR, QL.nZ, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [if_neg hab]
    by_cases h : r ≤ a.val ∧ r ≤ b.val ∧ a.val < b.val
    · have hn : ¬ (a.val < r ∧ r + 1 ≤ b.val) := by omega
      simp only [dif_pos h, dif_neg hn, sub_self, add_zero]
      by_cases h2 : b.val - r < n - 2 * r
      · have h3 : ¬ (r - r ≤ a.val - r ∧ n - 2 * r + (r + r - n) ≤ b.val - r) := by omega
        rw [dif_pos h2, dif_neg h3]
        rfl
      · have h3 : r - r ≤ a.val - r ∧ n - 2 * r + (r + r - n) ≤ b.val - r := by omega
        rw [dif_neg h2, dif_pos h3]
        rfl
    · have hx : ¬ (r ≤ a.val ∧ a.val < r ∧ b.val < r) := by omega
      simp only [dif_neg h, dif_neg hx]
      by_cases h4 : a.val < r ∧ r + 1 ≤ b.val
      · simp only [dif_pos h4, sub_zero, zero_add]
      · simp only [dif_neg h4, sub_zero, add_zero]

theorem orbitalIntegral_eq_correctedOrbitalIntegral_first (n r : ℕ) (hN : 2 * r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (a : Matrix (Fin r) (Fin r) Q.x.K) : Q.OrbitalIntegral₂ n r Φ a = Q.IteratedOrbitalIntegralOnSection n r r Φ a := by
  have := Q.Dx.haar
  have := Q.Dy.haar
  haveI hTe : IsEmpty (QL.Tri (r + r - n + 1)) := ⟨fun p => by
    have h := p.2; have h1 := p.1.1.isLt; have h2 := p.1.2.isLt; rw [Fin.lt_def] at h; omega⟩
  haveI : IsEmpty (Fin (r - r)) := by rw [Nat.sub_self]; infer_instance
  set U0 : QL.Tri (r + r - n + 1) → Q.y.K := fun p => isEmptyElim p
  have key : ∀ f : (QL.Tri (r + r - n + 1) → Q.y.K) → ℂ, ∫ U, f U ∂Measure.pi (fun _ => Q.Dy.dx) = f U0 := by
    intro f
    have hf : f = fun _ => f U0 := funext fun U => by rw [show U = U0 from funext fun p => isEmptyElim p]
    rw [hf, integral_const, Measure.pi_of_empty _ U0]
    simp
  have hpsi : Q.inertBaseUnipotentCharacter U0 = 1 := by simp [QL.inertBaseUnipotentCharacter]
  have hemb : Q.upperLeftEmbed (r + r - n + 1) r (Q.unipotentQuotientRepresentative U0) = 1 := by
    ext i c
    simp only [QL.upperLeftEmbed, QL.unipotentQuotientRepresentative, Matrix.of_apply, Matrix.one_apply]
    by_cases h : i.val < r + r - n + 1 ∧ c.val < r + r - n + 1
    · have hic : i = c := Fin.ext (by omega)
      subst hic
      rw [dif_pos h, if_pos rfl, if_pos rfl]
    · rw [dif_neg h]
  have heJ : Q.eJ n r r = Q.eR n r := by
    funext i c
    simp only [QL.eJ, QL.eR]
    have : r + r - n = 0 := by omega
    simp [this]
  unfold QL.IteratedOrbitalIntegralOnSection
  rw [key, hpsi, map_one, mul_one, hemb, Matrix.one_mul, heJ]
  unfold QL.OrbitalIntegral₂
  set X0 : Fin (r - r) × Fin r → Q.y.K := fun p => isEmptyElim p
  set E := ((MeasurableEquiv.piCongrLeft (fun _ => Q.y.K) (eA n r hN)).prodCongr
    ((MeasurableEquiv.piCongrLeft (fun _ => Q.x.K) (eB n r hN)).prodCongr (MeasurableEquiv.refl _))).trans
    (eU (B := (QL.TYd n r r → Q.y.K) × ((QL.TYk n r r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))) X0)
  have hU : MeasurePreserving (eU (B := (QL.TYd n r r → Q.y.K) × ((QL.TYk n r r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))) X0)
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))) := by
    refine ⟨(eU X0).measurable, ?_⟩
    haveI : SigmaFinite Q.Dx.dx := inferInstance
    haveI : SigmaFinite Q.Dy.dx := inferInstance
    haveI : SigmaFinite ((Measure.pi (fun _ : QL.TYd n r r => Q.Dy.dx)).prod
      ((Measure.pi (fun _ : QL.TYk n r r => Q.Dx.dx)).prod (Measure.pi (fun _ : Fin r × Fin (n - r - 1) => Q.Dx.dx)))) :=
      inferInstance
    rw [Measure.pi_of_empty _ X0, Measure.dirac_prod]
    rfl
  have hP : MeasurePreserving (Prod.map (MeasurableEquiv.piCongrLeft (fun _ => Q.y.K) (eA n r hN))
      (Prod.map (MeasurableEquiv.piCongrLeft (fun _ => Q.x.K) (eB n r hN)) (MeasurableEquiv.refl
        (Fin r × Fin (n - r - 1) → Q.x.K))))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))) :=
    (measurePreserving_piCongrLeft (fun _ => Q.Dy.dx) (eA n r hN)).prod
      ((measurePreserving_piCongrLeft (fun _ => Q.Dx.dx) (eB n r hN)).prod (MeasurePreserving.id _))
  have hE : MeasurePreserving E _ _ := hU.comp hP
  rw [← hE.integral_comp']
  congr 1
  funext p
  have hp : E p = (X0, (Equiv.piCongrLeft (fun _ => Q.y.K) (eA n r hN) p.1,
      (Equiv.piCongrLeft (fun _ => Q.x.K) (eB n r hN) p.2.1, p.2.2))) := rfl
  rw [hp]
  simp only [stabiliserQuotientSection_first Q n r hN, Equiv.piCongrLeft_apply_apply]

end ArtinGaloisProofs.a5y_x1iter3

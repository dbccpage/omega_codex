import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.OneRoot.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRootIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

theorem prod_q {n : ℕ} (Q : ℂ) (hQ : Q ≠ 0) (i j : Fin n) (e : Fin n → ℤ) :
    ∏ l, (if l = i ∨ l = j then Q else 1) ^ e l = Q ^ (if i = j then e i else e i + e j) := by
  by_cases h : i = j
  · subst h
    simp only [or_self, if_true]
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have key : ∀ l, (if l = i ∨ l = j then Q else 1) ^ e l = Q ^ (if l = i then e i else 0) * Q ^ (if l = j then e j else 0) := by
      intro l
      by_cases h1 : l = i
      · subst h1; simp [h]
      · by_cases h2 : l = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [key]
    rw [Finset.prod_mul_distrib, prod_one (fun _ => Q) i _ (e i) (fun _ => rfl), prod_one (fun _ => Q) j _ (e j) (fun _ => rfl),
      if_neg h, zpow_add₀ hQ]

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ} {ε : ℂ} {χ : Fin n → ℂ} {α : RadicalRoot d n}
  {F : SpinorGL (kv v) n → ℂ}

theorem int_scale (hmu : LocalHaarMeasureProperties) (h : kv v → ℂ) (c : (kv v)ˣ) : ∫ y, h (c.val * y) ∂normalizedLocalHaarMeasure v = (q v : ℂ) ^ od c.val * ∫ y, h y ∂normalizedLocalHaarMeasure v := by
  have he : MeasurableEmbedding fun y : kv v => c.val * y := (Homeomorph.mulLeft₀ c.val c.ne_zero).measurableEmbedding
  rw [← he.integral_map, ((hmu k v).2.2.2.1 c).1, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (norm_nonneg _)),
    norm_eq_zpow_neg_order_of_haar hmu, ← _root_.zpow_neg, neg_neg, Complex.real_smul]
  push_cast
  rfl

theorem move (hmt : AllLeviEmbeddingProperties) (hrot : St_rot) (z : (kv v)ˣ) (t : Fin n → (kv v)ˣ) (y : kv v) (g : SpinorGL (kv v) n) :
    nb (Pi.single α y) * (blockScalarDiagonal (2 ^ n) z * lv (dg t) * g) = blockScalarDiagonal (2 ^ n) z * lv (dg t) *
      (nb (Pi.single α ((if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * y)) * g) := by
  have h1 := ((hmt (kv v) n).mem d 1 z).2.2.2.1 (nb (Pi.single α y))
  have h2 := (hrot (kv v) n d).tor t α y
  calc nb (Pi.single α y) * (blockScalarDiagonal (2 ^ n) z * lv (dg t) * g) = (nb (Pi.single α y) * blockScalarDiagonal (2 ^ n) z) * lv (dg t) * g := by
        simp only [mul_assoc]
    _ = blockScalarDiagonal (2 ^ n) z * (nb (Pi.single α y) * lv (dg t)) * g := by rw [← h1]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

theorem Ch_wall_succ_integral_nb_single (hN : UnipotentElementProperties (kv v) n d) (hq1 : NumberFieldPlaces.St_q1) (hmt : AllLeviEmbeddingProperties) (hmu : LocalHaarMeasureProperties) (hrot : St_rot) (hwall : St_wall) (hcomm : St_comm)
    (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) :
    ChamberTransformationLaws d θ ε (fun i => χ i * if i = α.1.1 ∨ i = α.1.2 then (q v : ℂ) else 1) (wall α + 1)
      (fun g => ∫ y, F (nb (Pi.single α y) * g) ∂normalizedLocalHaarMeasure v) := by
  have hq : (q v : ℂ) ≠ 0 := by
    have : (2 : ℝ) ≤ q v := (hq1 k).1 v
    exact_mod_cast (by linarith : q v ≠ 0)
  refine ⟨fun g hg κ hκ r hK => ?_, fun g hg z t => ?_, fun g hg a b y hP => ?_⟩
  · show ∫ y, F (nb (Pi.single α y) * (g * κ)) ∂normalizedLocalHaarMeasure v = ε ^ r * ∫ y, F (nb (Pi.single α y) * g) ∂normalizedLocalHaarMeasure v
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show F (nb (Pi.single α y) * (g * κ)) = ε ^ r * F (nb (Pi.single α y) * g)
    rw [← mul_assoc, hC.rt _ (mul_mem (hN.mem _).2 hg) κ hκ r hK]
  · show ∫ y, F (nb (Pi.single α y) * (blockScalarDiagonal (2 ^ n) z * lv (dg t) * g)) ∂normalizedLocalHaarMeasure v = _ * ∫ y, F (nb (Pi.single α y) * g) ∂normalizedLocalHaarMeasure v
    have e1 : ∀ y, F (nb (Pi.single α y) * (blockScalarDiagonal (2 ^ n) z * lv (dg t) * g)) = ε ^ (2 * od z.val) * (∏ i, χ i ^ od (t i).val) *
        F (nb (Pi.single α ((if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2).val * y)) * g) := fun y => by
      rw [move hmt hrot, hC.tor _ (mul_mem (hN.mem _).2 hg)]
    simp_rw [e1]
    rw [integral_const_mul, int_scale hmu (fun y => F (nb (Pi.single α y) * g))]
    simp_rw [mul_zpow]
    rw [Finset.prod_mul_distrib, prod_q _ hq]
    have e2 : od ((if α.1.1 = α.1.2 then t α.1.1 else t α.1.1 * t α.1.2 : (kv v)ˣ)).val =
        if α.1.1 = α.1.2 then od (t α.1.1).val else od (t α.1.1).val + od (t α.1.2).val := by
      split_ifs
      · rfl
      · exact order_mul_of_haar hmu _ _
    rw [e2]
    ring
  · show ∫ x, F (nb (Pi.single α x) * (ro a b y * g)) ∂normalizedLocalHaarMeasure v = ∫ x, F (nb (Pi.single α x) * g) ∂normalizedLocalHaarMeasure v
    by_cases hP' : IsPositiveRoot d (wall α) a b
    · exact integral_congr_ae (ae_of_all _ fun x => F_wall hN hrot hwall hcomm hC g hg a b y x hP')
    · obtain ⟨y', e⟩ := exists_ro_eq_nb_single hrot hwall a b y hP hP'
      have := (hmu k v).2.1
      rw [e, ← integral_add_right_eq_self (fun x => F (nb (Pi.single α x) * g)) y']
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show F (nb (Pi.single α x) * (nb (Pi.single α y') * g)) = F (nb (Pi.single α (x + y')) * g)
      rw [← mul_assoc, oppositeUnipotent_single_mul_single hN]

end GeneralLinearForms.Proofs₂.OneRootIntegration

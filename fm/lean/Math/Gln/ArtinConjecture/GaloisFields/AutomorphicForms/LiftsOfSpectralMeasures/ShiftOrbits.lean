import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.Boundedness
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralLiftPlaceIndependence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis (zeroCoordsAtPlaces)

variable {k : Fld} [NumberField k] [IsCMField k]

def Rel {m : ℕ} (π : Fin m → Form k) (a b : Fin m) (s : ℝ) : Prop :=
  EqAtAlmostAllPlaces (fun v j => cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-s : ℝ) : ℂ) * I * j)) (cuspFormDatum (π b).out.1)

theorem q_ne (v : RamanujanSelberg.Pl k) : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by
  have h := ArtinGaloisProofs.e_orth.q_one v
  have : (RamanujanSelberg.q v : ℝ) ≠ 0 := by linarith
  exact_mod_cast this

theorem rel_of_near (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) {m : ℕ} (π : Fin m → Form k) {a b : Fin m} {u u' : ℝ}
    (h : Near (twF fo (π a).out.1 (π a).out.2.1 u) (twF fo (π b).out.1 (π b).out.2.1 u')) : Rel π a b (u - u') := by
  have s1 := (twistedForm_spec fo (π a).out.1 (π a).out.2.1 u).2.2
  have s2 := (twistedForm_spec fo (π b).out.1 (π b).out.2.1 u').2.2
  filter_upwards [h, s1, s2] with v e e1 e2 j hj
  have key : cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I * j) =
      cuspFormDatum (π b).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-u' : ℝ) : ℂ) * I * j) := by
    rw [← e1 j hj, ← e2 j hj]; exact e j hj
  calc cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-(u - u') : ℝ) : ℂ) * I * j)
        = (cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I * j)) *
            ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((u' : ℝ) : ℂ) * I * j) := by
          conv_rhs => rw [mul_assoc (ArtinGalois.Pair.cuspFormDatum _ v j), ← Complex.cpow_add _ _ (q_ne v)]
          congr 2; push_cast; ring
    _ = (cuspFormDatum (π b).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-u' : ℝ) : ℂ) * I * j)) *
            ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((u' : ℝ) : ℂ) * I * j) := by rw [key]
    _ = cuspFormDatum (π b).out.1 v j := by
          rw [mul_assoc (ArtinGalois.Pair.cuspFormDatum _ v j), ← Complex.cpow_add _ _ (q_ne v),
            show ((-u' : ℝ) : ℂ) * I * j + (u' : ℂ) * I * j = 0 by push_cast; ring, Complex.cpow_zero, mul_one]

theorem rel_unique {m : ℕ} (π : Fin m → Form k) {a b : Fin m} {s s' : ℝ} (h : Rel π a b s) (h' : Rel π a b s') :
    s = s' := by
  have := tw_rigid (π a).out.1 (π a).out.2.1 (-s) (-s') (by
    filter_upwards [h, h'] with v e e' j hj
    rw [e j hj, e' j hj])
  linarith

def del {m : ℕ} (π : Fin m → Form k) (a b : Fin m) : ℝ := if h : ∃ s, Rel π a b s then h.choose else 0

theorem del_spec {m : ℕ} (π : Fin m → Form k) {a b : Fin m} {s : ℝ} (h : Rel π a b s) : del π a b = s := by
  unfold del; rw [dif_pos ⟨s, h⟩]; exact rel_unique π (⟨s, h⟩ : ∃ s, Rel π a b s).choose_spec h

def Valid {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) : Prop := ∀ a, ∃ s, Rel π a (e a) s

def Ash {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) (t : Fin m → ℝ) : Fin m → ℝ :=
  fun a => t (e a) + del π a (e a)

theorem fiber (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (x : Dat k)
    {t s : Fin m → ℝ} (ht : t ∈ AdmissibleShiftSet Sg π x) (hs : s ∈ AdmissibleShiftSet Sg π x) : ∃ e, Valid π e ∧ t = Ash π e s := by
  obtain ⟨e, he⟩ := rel_of fo Sg π x ht hs
  have hr : ∀ a, Rel π a (e a) (t a - s (e a)) := fun a => rel_of_near fo π (he a)
  refine ⟨e, fun a => ⟨_, hr a⟩, funext fun a => ?_⟩
  simp only [Ash, del_spec π (hr a)]; ring

theorem measurable_Ash {m : ℕ} (π : Fin m → Form k) (e : Equiv.Perm (Fin m)) : Measurable (Ash π e) :=
  measurable_pi_iff.2 fun a => (measurable_pi_apply (e a)).add_const _

def ShiftedDataOffPlaces (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : Dat k := fun v j =>
  if v ∈ Sg ∨ j = 0 then 0 else
    ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j

def DataProjectionOffPlaces (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) : Dat k := fun v j => if v ∈ Sg ∨ j = 0 then 0 else x v j

theorem mem_admissibleShiftSet_iff (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k)
    (hU : ∀ v ∉ Sg, ∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) (x : Dat k) (t : Fin m → ℝ) :
    t ∈ AdmissibleShiftSet Sg π x ↔ ShiftedDataOffPlaces Sg π t = DataProjectionOffPlaces Sg x := by
  constructor
  · intro ht; funext v j; unfold ShiftedDataOffPlaces DataProjectionOffPlaces
    split_ifs with h
    · rfl
    · simp only [not_or] at h; exact ((ht v h.1).2 j (Nat.pos_of_ne_zero h.2)).symm
  · intro h v hv
    refine ⟨hU v hv, fun j hj => ?_⟩
    have := congrFun (congrFun h v) j
    simp only [ShiftedDataOffPlaces, DataProjectionOffPlaces, hv, hj.ne', or_self, if_false] at this
    exact this.symm

theorem Px_Yf_eq_self (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) :
    DataProjectionOffPlaces Sg (ShiftedDataOffPlaces Sg π t) = ShiftedDataOffPlaces Sg π t := by
  funext v j; unfold DataProjectionOffPlaces ShiftedDataOffPlaces; split_ifs <;> rfl

theorem measurable_dataProjectionOffPlaces (Sg : Finset (RamanujanSelberg.Pl k)) : Measurable (DataProjectionOffPlaces Sg : Dat k → Dat k) := by
  refine measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun j => ?_
  by_cases h : v ∈ Sg ∨ j = 0
  · simp only [DataProjectionOffPlaces, if_pos h]; exact measurable_const
  · simp only [DataProjectionOffPlaces, if_neg h]; exact (measurable_pi_apply j).comp (measurable_pi_apply v)

theorem measurable_shiftedDataOffPlaces (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) : Measurable (ShiftedDataOffPlaces Sg π) := by
  refine measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun j => ?_
  by_cases h : v ∈ Sg ∨ j = 0
  · simp only [ShiftedDataOffPlaces, if_pos h]; exact measurable_const
  · simp only [ShiftedDataOffPlaces, if_neg h]
    refine Continuous.measurable (continuous_finset_sum _ fun a _ => ?_)
    refine Continuous.mul (Continuous.const_cpow ?_ (Or.inl (q_ne v))) continuous_const
    fun_prop

end ArtinGaloisProofs.SpectralLiftPlaceIndependence

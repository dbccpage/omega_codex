import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LiftsOfSpectralMeasures.TwistRigidity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.StrongMultiplicityOne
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

def twF (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (u : ℝ) : RamanujanSelberg.Form k :=
  ((fo k f hf).2 (-u)).choose

theorem twistedForm_spec (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (u : ℝ) :
    Sph (twF fo f hf u).φ ∧ (twF fo f hf u).n = f.n ∧ EqAtAlmostAllPlaces (cuspFormDatum (twF fo f hf u))
      fun v j => cuspFormDatum f v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-u : ℝ) : ℂ) * I * j) :=
  ((fo k f hf).2 (-u)).choose_spec

def Sof (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) {m : ℕ} (π : Fin m → Form k) (t : Fin m → ℝ) : RamanujanSelberg.RealIsobaricSum k :=
  ⟨m, fun a => twF fo (π a).out.1 (π a).out.2.1 (t a), fun _ => 0⟩

def AdmissibleShiftSet (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (x : Dat k) : Set (Fin m → ℝ) :=
  {t : Fin m → ℝ | ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j}

theorem eventually_datum_eq_of_mem_admissibleShiftSet (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (x : Dat k)
    {t : Fin m → ℝ} (ht : t ∈ AdmissibleShiftSet Sg π x) :
    ∀ᶠ v in cofinite, ∀ j, 0 < j → isobaricSumDatum (Sof fo π t) v j = x v j := by
  filter_upwards [Sg.eventually_cofinite_notMem, eventually_all.2 fun a => (π a).out.2.1,
    eventually_all.2 fun a => (twistedForm_spec fo (π a).out.1 (π a).out.2.1 (t a)).2.2] with v hv hsph haes j hj
  rw [(ht v hv).2 j hj]
  unfold isobaricSumDatum Sof
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [zero_mul, neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [haes a j hj, mul_comm]
  obtain ⟨b, hb⟩ := hsph a
  have hr : roots (π a).out.1 v = ArtinGalois.Pair.sat (π a).out.1.φ v := by
    unfold ArtinGalois.PW.roots ArtinGalois.Pair.sat; rw [dif_pos ⟨b, hb⟩, dif_pos ⟨b, hb⟩]
  rw [hr]
  congr 1
  push_cast; ring_nf

theorem rel_of (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (x : Dat k)
    {t t' : Fin m → ℝ} (ht : t ∈ AdmissibleShiftSet Sg π x) (ht' : t' ∈ AdmissibleShiftSet Sg π x) :
    ∃ e : Equiv.Perm (Fin m), ∀ a, Near (twF fo (π a).out.1 (π a).out.2.1 (t a))
      (twF fo (π (e a)).out.1 (π (e a)).out.2.1 (t' (e a))) := by
  have hA : EqAtAlmostAllPlaces (isobaricSumDatum (Sof fo π t)) (isobaricSumDatum (Sof fo π t')) :=
    ((eventually_datum_eq_of_mem_admissibleShiftSet fo Sg π x ht).and (eventually_datum_eq_of_mem_admissibleShiftSet fo Sg π x ht')).mono fun v h j hj => (h.1 j hj).trans (h.2 j hj).symm
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric (Sof fo π t) (Sof fo π t')
    (fun a => (twistedForm_spec fo (π a).out.1 (π a).out.2.1 (t a)).1)
    (fun a => (twistedForm_spec fo (π a).out.1 (π a).out.2.1 (t' a)).1) hA
  exact ⟨e, fun a => (he a).2⟩

theorem card_le (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k) (x : Dat k)
    (s : Finset (Fin m → ℝ)) (hs : (s : Set (Fin m → ℝ)) ⊆ AdmissibleShiftSet Sg π x) : s.card ≤ m.factorial := by
  rcases s.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
  · simp [h]
  have h0 : t0 ∈ AdmissibleShiftSet Sg π x := hs ht0
  let E : (Fin m → ℝ) → Equiv.Perm (Fin m) := fun t =>
    if h : t ∈ AdmissibleShiftSet Sg π x then (rel_of fo Sg π x h h0).choose else 1
  have hE : ∀ t (h : t ∈ AdmissibleShiftSet Sg π x), ∀ a, Near (twF fo (π a).out.1 (π a).out.2.1 (t a))
      (twF fo (π (E t a)).out.1 (π (E t a)).out.2.1 (t0 (E t a))) := fun t h a => by
    simp only [E, dif_pos h]; exact (rel_of fo Sg π x h h0).choose_spec a
  have hinj : Set.InjOn E s := by
    intro t ht t' ht' hEt
    funext a
    have h1 := hE t (hs ht) a
    have h2 := hE t' (hs ht') a
    rw [← hEt] at h2
    have s1 := (twistedForm_spec fo (π a).out.1 (π a).out.2.1 (t a)).2.2
    have s2 := (twistedForm_spec fo (π a).out.1 (π a).out.2.1 (t' a)).2.2
    have := tw_rigid (π a).out.1 (π a).out.2.1 (-t a) (-t' a)
      (by
        filter_upwards [h1, h2, s1, s2] with v e1 e2 e3 e4 j hj
        rw [← e3 j hj, ← e4 j hj, e1 j hj, e2 j hj])
    linarith
  calc s.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card :=
        Finset.card_le_card_of_injOn E (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = m.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem lift_bound (tr : Tree) (fo : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (Sg : Finset (RamanujanSelberg.Pl k)) {m : ℕ} (π : Fin m → Form k)
    (F : (Fin m → ℝ) → ℂ) (B : ℝ) (hF : ∀ t, ‖F t‖ ≤ B) (x : Dat k) :
    ‖lift Sg π F x‖ ≤ (m.factorial : ℝ) ^ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF 0)
  have hst : ∀ t : Fin m → ℝ, ‖(Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) * F t‖ ≤
      m.factorial * B := fun t => by
    rw [norm_mul, Complex.norm_natCast]
    have hc : Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} ≤ m.factorial := by
      refine (Finite.card_subtype_le _).trans ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast hc) (hF t) (norm_nonneg _) (by positivity)
  unfold ArtinGalois.SliceCentralCharacter.lift
  change ‖∑ᶠ t ∈ AdmissibleShiftSet Sg π x, (Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) * F t‖ ≤ _
  by_cases hfin : (AdmissibleShiftSet Sg π x ∩ Function.support fun t =>
      (Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) * F t).Finite
  · rw [finsum_mem_eq_sum _ hfin]
    have hcard : hfin.toFinset.card ≤ m.factorial := card_le fo Sg π x _ fun t ht =>
      ((Set.Finite.mem_toFinset hfin).1 ht).1
    calc _ ≤ ∑ t ∈ hfin.toFinset, ‖(Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) * F t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ hfin.toFinset, (m.factorial * B : ℝ) := Finset.sum_le_sum fun t _ => hst t
      _ = hfin.toFinset.card * (m.factorial * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m.factorial * (m.factorial * B) := by gcongr
      _ = (m.factorial : ℝ) ^ 2 * B := by ring
  · rw [finsum_mem_eq_zero_of_infinite hfin, norm_zero]
    positivity

end ArtinGaloisProofs.SpectralLiftPlaceIndependence

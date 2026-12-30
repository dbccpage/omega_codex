import Mathlib.MeasureTheory.Constructions.Pi
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Group.Pointwise
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HessenbergFourierIdentity

section gen
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
variable {S : Type} [Fintype S]

theorem shear_mp (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant]
    (p : S → Prop) (F : (S → G) → (S → G)) (hF : Measurable F)
    (h0 : ∀ v s, ¬ p s → F v s = 0) (hd : ∀ v v', (∀ s, ¬ p s → v s = v' s) → F v = F v') :
    MeasurePreserving (fun v => v + F v) (Measure.pi fun _ : S => ν) (Measure.pi fun _ : S => ν) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S => G) (fun s => ¬ p s)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : S => ν) (fun s => ¬ p s)
  let Gf : ({s // ¬ p s} → G) → ({s // ¬¬ p s} → G) := fun a s => F (e.symm (a, 0)) s
  have hG : Measurable Gf := CompatibilityTheory.measurable_pi_lambda _ fun s =>
    (measurable_pi_apply s.val).comp (hF.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  have hsk : MeasurePreserving (fun q : ({s // ¬ p s} → G) × ({s // ¬¬ p s} → G) => (q.1, q.2 + Gf q.1))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) :=
    (MeasurePreserving.id _).skew_product (g := fun a b => b + Gf a)
      (measurable_snd.add (hG.comp measurable_fst)) (ae_of_all _ fun a => map_add_right_eq_self _ _)
  have key : (fun v => v + F v) = e.symm ∘ (fun q => (q.1, q.2 + Gf q.1)) ∘ e := by
    funext v s
    have hv : F (e.symm ((e v).1, 0)) = F v := hd _ _ fun t ht => by
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, ht]
    by_cases hs : p s
    · have : ¬ ¬ p s := fun h => h hs
      simp [e, Gf, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hs] at hv ⊢
      rw [hv]
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hs, h0 v s hs]
  rw [key]
  exact (MeasurePreserving.symm e he).comp (hsk.comp he)

theorem tri_mp (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant] (r : S → ℕ) :
    ∀ (R : ℕ) (P : S → (S → G) → G), (∀ s, Measurable (P s)) →
    (∀ s v v', (∀ t, r t < r s → v t = v' t) → P s v = P s v') → (∀ s v, R ≤ r s → P s v = 0) →
    MeasurePreserving (fun v s => v s + P s v) (Measure.pi fun _ : S => ν) (Measure.pi fun _ : S => ν)
  | 0, P, _, _, h0 => by
      have : (fun v s => v s + P s v) = id := funext fun v => funext fun s => by simp [h0 s v (Nat.zero_le _)]
      rw [this]; exact MeasurePreserving.id _
  | R + 1, P, hm, hd, h0 => by
      let P' : S → (S → G) → G := fun s v => if r s = R then 0 else P s v
      let F : (S → G) → (S → G) := fun v s => if r s = R then P s v else 0
      have h1 := tri_mp ν r R P' (fun s => by by_cases h : r s = R <;> simp [P', h, hm s])
        (fun s v v' hv => by
          simp only [P']; split_ifs
          · rfl
          · exact hd s v v' hv)
        (fun s v hs => by
          simp only [P']; split_ifs with h
          · rfl
          · exact h0 s v (by omega))
      have h2 := shear_mp ν (fun s => r s = R) F
        (CompatibilityTheory.measurable_pi_lambda _ fun s => by by_cases h : r s = R <;> simp [F, h, hm s])
        (fun v s h => by simp [F, h])
        (fun v v' hv => funext fun s => by
          simp only [F]; split_ifs with h
          · exact hd s v v' fun t ht => hv t (by omega)
          · rfl)
      have e : (fun v s => v s + P s v) = (fun v s => v s + P' s v) ∘ (fun v => v + F v) := by
        funext v s
        simp only [Function.comp, Pi.add_apply, P', F]
        by_cases h : r s = R
        · simp [h]
        · simp only [h, if_false, add_zero]
          congr 1
          by_cases h' : r s < R
          · exact hd s _ _ fun t ht => by simp [show r t ≠ R by omega]
          · rw [h0 s _ (by omega), h0 s _ (by omega)]
      rw [e]; exact h1.comp h2

theorem curry_mp {ι κ : Type} [Fintype ι] [Fintype κ] (ν : Measure G) [SigmaFinite ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ G) (Measure.pi fun _ : ι × κ => ν)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) := by
  refine ⟨(MeasurableEquiv.curry ι κ G).measurable, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set G | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) ?_).symm
  intro s hs
  choose t ht hst using hs
  have hm : ∀ i j, MeasurableSet (t i j) := fun i j => ht i j (Set.mem_univ _)
  rw [MeasurableEquiv.map_apply]
  have : (MeasurableEquiv.curry ι κ G) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ fun p : ι × κ => t p.1 p.2 := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, MeasurableEquiv.coe_curry, Prod.forall]
    constructor
    · intro h i j; have := h i; rw [← hst i] at this; exact this j (Set.mem_univ _)
    · intro h i; rw [← hst i]; exact fun j _ => h i j
  rw [this, Measure.pi_pi]
  simp_rw [← hst, Measure.pi_pi]
  exact Fintype.prod_prod_type _

end gen
end ArtinGaloisProofs.HessenbergFourierIdentity

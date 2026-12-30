import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GindikinKarpelevich.RootCoordinates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

section top
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {d : Bool}
variable {X : Type} [TopologicalSpace X]

theorem sh_cont {f : X → RadicalRoot d n → R} (hf : Continuous f) (i : Fin n) : Continuous fun x => sh (f x) i := by
  unfold sh; split_ifs
  · exact (continuous_apply _).comp hf
  · exact continuous_const

theorem continuous_bracket_rootCoordinates {f g : X → RadicalRoot d n → R} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => br (f x) (g x) :=
  continuous_pi fun _ => ((sh_cont hf _).mul (sh_cont hg _)).sub ((sh_cont hf _).mul (sh_cont hg _))

theorem single_cont (α : RadicalRoot d n) : Continuous fun x : RadicalRoot d n → R => (Pi.single α (x α) : RadicalRoot d n → R) := by
  refine continuous_pi fun β => ?_
  by_cases h : β = α
  · subst h; simp only [Pi.single_eq_same]; exact continuous_apply β
  · simp only [Pi.single_eq_of_ne h]; exact continuous_const

theorem psi_cont (l : List (RadicalRoot d n)) : Continuous fun x : RadicalRoot d n → R => psi x l := by
  induction l with
  | nil => simp only [psi]; exact continuous_const
  | cons α l ih => simp only [psi]; exact ((single_cont α).add ih).add (continuous_bracket_rootCoordinates (single_cont α) ih)

theorem continuous_sS (l : List (RadicalRoot d n)) : Continuous fun x : RadicalRoot d n → R => sS x l := by
  induction l with
  | nil => simp only [sS, List.map_nil, List.sum_nil]; exact continuous_const
  | cons α l ih => simp only [sS, List.map_cons, List.sum_cons] at ih ⊢; exact (single_cont α).add ih

theorem D_cont (l : List (RadicalRoot d n)) : Continuous fun x : RadicalRoot d n → R => D x l := (psi_cont l).sub (continuous_sS l)

end top

section meas
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool}

theorem transport (hmu : LocalHaarMeasureProperties) (hsh : St_shear) (ha : St_act) (hn : St_nn) {m : ℕ} (L : Fin m ≃ RadicalRoot d n)
    (g : SpinorGL (kv v) n) (F : SpinorGL (kv v) n → ℂ) :
    (Integrable (fun x : RadicalRoot d n → kv v => F (nb x * g)) (localProductMeasure v _) ↔
      Integrable (fun y : Fin m → kv v => F ((List.ofFn fun j => nb (Pi.single (L j) (y j))).prod * g)) (localProductMeasure v _)) ∧
    ∫ x : RadicalRoot d n → kv v, F (nb x * g) ∂localProductMeasure v _ = ∫ y : Fin m → kv v, F ((List.ofFn fun j => nb (Pi.single (L j) (y j))).prod * g) ∂localProductMeasure v _ := by
  have := (hmu k v).1
  have := (hmu k v).2.1
  let c : (RadicalRoot d n → kv v) → RadicalRoot d n → kv v := fun x => D x (List.ofFn L)
  have hc : Continuous c := D_cont _
  have h0 : ∀ x α, α.1.1 = α.1.2 → c x α = 0 := fun x α h => D_short _ _ _ h
  have hcc : ∀ x y, (∀ α : RadicalRoot d n, α.1.1 = α.1.2 → x α = y α) → c x = c y := fun x y h => D_congr ha x y h _
  have e1 : ∀ x, c (x + c x) = c x := fun x => hcc _ _ fun α h => by simp [h0 x α h]
  have e2 : ∀ x, c (x - c x) = c x := fun x => hcc _ _ fun α h => by simp [h0 x α h]
  let E : (RadicalRoot d n → kv v) ≃ᵐ (RadicalRoot d n → kv v) :=
    ⟨⟨fun x => x + c x, fun x => x - c x, fun x => by simp only [e1, add_sub_cancel_right],
      fun x => by simp only [e2, sub_add_cancel]⟩, (continuous_id.add hc).measurable, (continuous_id.sub hc).measurable⟩
  have hE : MeasurePreserving E (localProductMeasure v _) (localProductMeasure v _) :=
    hsh (kv v) (RadicalRoot d n) (normalizedLocalHaarMeasure v) (fun α => α.1.1 = α.1.2) c hc.measurable h0 hcc
  let E2 := MeasurableEquiv.piCongrLeft (fun _ : RadicalRoot d n => kv v) L
  have hE2 : MeasurePreserving E2 (localProductMeasure v _) (localProductMeasure v _) :=
    measurePreserving_piCongrLeft (α := fun _ : RadicalRoot d n => kv v) (fun _ => normalizedLocalHaarMeasure v) L
  have hQ : ∀ x : RadicalRoot d n → kv v, nb (E x) = (List.ofFn fun j => nb (Pi.single (L j) (x (L j)))).prod := by
    intro x
    have : E x = psi x (List.ofFn L) := by rw [psi_full]; rfl
    rw [this, ← prod_eq hn, List.map_ofFn]; rfl
  have key : ∀ (y : Fin m → kv v) j, E2 y (L j) = y j := fun y j =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : RadicalRoot d n => kv v) L y j
  let f : (RadicalRoot d n → kv v) → ℂ := fun x => F (nb x * g)
  let f2 : (RadicalRoot d n → kv v) → ℂ := fun x => F ((List.ofFn fun j => nb (Pi.single (L j) (x (L j)))).prod * g)
  have hf : f ∘ E = f2 := funext fun x => by
    show F (nb (E x) * g) = _; rw [hQ]
  have hf2 : f2 ∘ E2 = fun y : Fin m → kv v => F ((List.ofFn fun j => nb (Pi.single (L j) (y j))).prod * g) :=
    funext fun y => by
      show F ((List.ofFn fun j => nb (Pi.single (L j) (E2 y (L j)))).prod * g) = _
      simp only [key]
  have i1 : ∫ x, f2 x ∂localProductMeasure v _ = ∫ x, f x ∂localProductMeasure v _ := by rw [← hf]; exact hE.integral_comp' f
  have i2 : ∫ y, (fun y : Fin m → kv v => F ((List.ofFn fun j => nb (Pi.single (L j) (y j))).prod * g)) y ∂localProductMeasure v _ =
      ∫ x, f2 x ∂localProductMeasure v _ := by rw [← hf2]; exact hE2.integral_comp' f2
  constructor
  · rw [← hf2, hE2.integrable_comp_emb E2.measurableEmbedding, ← hf, hE.integrable_comp_emb E.measurableEmbedding]
  · exact i1.symm.trans i2.symm

end meas

end GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector

import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalFunctionSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cj (A : AdeleComponentProperties k) (v : Pl k) : Continuous (finitePlaceEmbedding v : _ → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin n) (Fin n) (v.adicCompletion k) => (1 + (g - 1).map (ev v) : Matrix (Fin n) (Fin n) (Ad k))
  exact continuous_const.fun_add ((continuous_id.fun_sub continuous_const).matrix_map (A.cont.2.2 v).2))

def red (u u' : Pl k) (g : G k n) : G k n := g * finitePlaceEmbedding u (gv u g)⁻¹ * finitePlaceEmbedding u' (gv u' g)⁻¹

variable {u u' : Pl k}

theorem red_inf (C : AdelicGLComponentProperties k n) (g : G k n) : glInfiniteComponent (red u u' g) = glInfiniteComponent g := by
  simp [red, (C.jF u _).1, (C.jF u' _).1]

theorem red_u (C : AdelicGLComponentProperties k n) (h : u ≠ u') (g : G k n) : gv u (red u u' g) = 1 := by
  simp [red, (C.jF u _).2.1, (C.jF u' _).2.2 u h]

theorem red_u' (C : AdelicGLComponentProperties k n) (h : u ≠ u') (g : G k n) : gv u' (red u u' g) = 1 := by
  simp [red, (C.jF u' _).2.1, (C.jF u _).2.2 u' h.symm]

theorem red_v (C : AdelicGLComponentProperties k n) (g : G k n) (v : Pl k) (h1 : v ≠ u) (h2 : v ≠ u') : gv v (red u u' g) = gv v g := by
  simp [red, (C.jF u _).2.2 v h1, (C.jF u' _).2.2 v h2]

theorem red_1 (C : AdelicGLComponentProperties k n) (h : u ≠ u') (g : G k n) (v : Pl k) (hv : v = u ∨ v = u') : gv v (red u u' g) = 1 := by
  rcases hv with rfl | rfl
  exacts [red_u C h g, red_u' C h g]

theorem red_j (C : AdelicGLComponentProperties k n) (h : u ≠ u') (g : G k n) (v : Pl k) (h1 : v ≠ u) (h2 : v ≠ u') (x) : red u u' (g * finitePlaceEmbedding v x) = red u u' g * finitePlaceEmbedding v x := by
  refine C.ext _ _ ?_ fun w => ?_
  · rw [map_mul, red_inf C, red_inf C, map_mul]
  · by_cases e1 : w = u
    · subst e1; rw [map_mul, red_u C h, red_u C h, (C.jF v x).2.2 w h1.symm, one_mul]
    · by_cases e2 : w = u'
      · subst e2; rw [map_mul, red_u' C h, red_u' C h, (C.jF v x).2.2 w h2.symm, one_mul]
      · rw [map_mul, red_v C _ w e1 e2, red_v C _ w e1 e2, map_mul]

theorem red_y (y g : G k n) (h1 : gv u y = 1) (h2 : gv u' y = 1) : red u u' (y * g) = y * red u u' g := by
  simp only [red, map_mul, h1, h2, one_mul, mul_assoc]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SphericalWhittakerFactorisation → St_spl := by
  intro hB hC hP k _ _ m S u u' a sh hU hu hu' hne hs
  have C := hC k (m + 1)
  obtain ⟨b, hb, hp⟩ := hP k (m + 1) S a sh hU hs
  refine ⟨fun g => sh (red u u' g), fun g => b u (gv u g) * b u' (gv u' g), hs, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g h hh
      refine hs.dep _ _ fun v hv => ?_
      by_cases e1 : v = u
      · subst e1; rw [red_u C hne, red_u C hne]
      · by_cases e2 : v = u'
        · subst e2; rw [red_u' C hne, red_u' C hne]
        · rw [red_v C _ v e1 e2, red_v C _ v e1 e2]
          exact hh v (by simp [e1, e2, hv])
    · intro y g hy hi hv
      show sh (red u u' (y * g)) = _ * sh (red u u' g)
      rw [red_y y g (hv u (by simp)) (hv u' (by simp))]
      exact hs.typ y _ hy hi fun v hv' => hv v (by simp [hv'])
    · intro w hw
      have w1 : w ≠ u := fun e => hw (by simp [e])
      have w2 : w ≠ u' := fun e => hw (by simp [e])
      have w3 : w ∉ S := fun e => hw (by simp [e])
      obtain ⟨⟨s1, s2, s3⟩, s4⟩ := hs.sat w w3
      refine ⟨⟨s1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩, s4⟩
      · show sh (red u u' (g * finitePlaceEmbedding w x)) = sh (red u u' g)
        rw [red_j C hne g w w1 w2]; exact s2 x hx _
      · have := s3 ϖ hϖ i hi (red u u' g)
        unfold hecke at this ⊢
        simp only [red_j C hne g w w1 w2]
        exact this
    · show sh (red u u' 1) = 1
      have : red u u' (1 : G k (m + 1)) = 1 := by simp [red]
      rw [this, hs.one]
    · refine hs.cont.comp ?_
      unfold red
      exact (continuous_id.mul ((cj (hB k) u).comp (C.cont.2.2 u).inv)).mul ((cj (hB k) u').comp (C.cont.2.2 u').inv)
  · intro g
    show sh g = sh (red u u' g) * _
    rw [hp, hp]
    have one : ∀ (v : {v // v ∉ S}) (x), x ∈ KO v.1 (m + 1) → b v.1 x = 1 := fun v x hx => by
      have := (hb v.1 v.2).1.2.2.1 x hx 1
      rw [one_mul] at this; rw [this, (hb v.1 v.2).2]
    have fin : ∀ g : G k (m + 1), (Function.mulSupport fun v : {v // v ∉ S} => b v.1 (gv v.1 g)).Finite := fun g => by
      have h := C.ae g
      rw [Filter.eventually_cofinite] at h
      refine (h.preimage (Subtype.val_injective.injOn)).subset fun v hv hk => hv (one v _ hk)
    set ψ : {v // v ∉ S} → ℂ := fun v => if v.1 = u ∨ v.1 = u' then b v.1 (gv v.1 g) else 1 with hψ
    have sψ : Function.mulSupport ψ ⊆ (({⟨u, hu⟩, ⟨u', hu'⟩} : Finset {v // v ∉ S}) : Set _) := by
      intro v hv
      by_contra hc
      apply hv
      have : ¬ (v.1 = u ∨ v.1 = u') := by
        rintro (e | e)
        · exact hc (by simp [← e])
        · exact hc (by simp [← e])
      simp [hψ, this]
    have e1 : (fun v : {v // v ∉ S} => b v.1 (gv v.1 g)) = fun v => b v.1 (gv v.1 (red u u' g)) * ψ v := by
      funext v
      by_cases e1 : v.1 = u
      · rw [hψ]; simp only [e1, true_or, if_true]
        rw [red_1 C hne g v.1 (Or.inl e1), (hb v.1 v.2).2, one_mul]
      · by_cases e2 : v.1 = u'
        · rw [hψ]; simp only [e2, or_true, if_true]
          rw [red_1 C hne g v.1 (Or.inr e2), (hb v.1 v.2).2, one_mul]
        · rw [hψ]; simp only [e1, e2, or_self, if_false]
          rw [red_v C _ _ e1 e2, mul_one]
    rw [e1, finprod_mul_distrib (fin _) ((Finset.finite_toSet _).subset sψ), finprod_eq_prod_of_mulSupport_subset _ sψ,
      Finset.prod_pair (fun e => hne (congrArg Subtype.val e))]
    simp [hψ]
  · intro g h h1 h2
    show b u (gv u g) * b u' (gv u' g) = b u (gv u h) * b u' (gv u' h)
    rw [h1, h2]

end GeneralLinearForms.Proofs₂.SphericalFunctionSplitting

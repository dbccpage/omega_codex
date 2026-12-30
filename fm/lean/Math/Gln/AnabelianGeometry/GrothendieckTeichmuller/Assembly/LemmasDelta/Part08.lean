import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part09

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open unitInterval

theorem l0_core (Bs : Base) (sq : EquivariantTuples.PartnerSquare) {A T J : Type} [Finite T] [Nontrivial A] (k : A ↪ T) (τ : ℂ → T → ℂ)
    (w v : ℂ → ℂ) (φ : ℂ × ℂ → J → ℂ) (a1 : T → ℂ) (i1 : Function.Injective a1) (a0 : A → ℂ)
    (i0 : Function.Injective a0) (x1 y1 : PuncturedLine ⟨a1, i1⟩) (x0 y0 : PuncturedLine ⟨a0, i0⟩) (l1 : C(PuncturedLine ⟨a1, i1⟩, M J))
    (l0 : C(PuncturedLine ⟨a0, i0⟩, M J)) (z1 z2 : G (M (Option T))) (ρ1 ρ2 : G (M (Option A))) (ρ3 ρ4 : G (M J))
    (aw : Ac k τ w) (av : Ac k τ v)
    (cφ : Continuous φ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ s ∉ Set.range (τ z), Function.Injective (φ (z, s)))
    (b1 : a1 = τ 1) (b2 : a0 = τ 0 ∘ k) (b3 : x1.1 = w 1) (b4 : y1.1 = v 1) (b5 : x0.1 = w 0) (b6 : y0.1 = v 0)
    (hl : Rep l1 (fun s => φ (1, s.1)) ∧ Rep l0 (fun s => φ (0, s.1)))
    (hz : Cv (fun s o => o.elim (w (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s))) z1 ∧ Cv (fun s o => o.elim (v (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s))) z2)
    (hρ : Cv (fun s o => o.elim (w (1 - s)) (τ (1 - s) ∘ k)) ρ1 ∧ Cv (fun s o => o.elim (v (1 - s)) (τ (1 - s) ∘ k)) ρ2 ∧
      Cv (fun s => φ (1 - s, w (1 - s))) ρ3 ∧ Cv (fun s => φ (1 - s, v (1 - s))) ρ4) :
    P x0 y0 ⊆ {q0 | ∃ q ∈ P x1 y1, z2 * profinitePathMap (inc _) q = profinitePathMap (inc _) q * z1 ∧
      profinitePathMap (inc _) q0 * ρ1 = ρ2 * profinitePathMap (fg k.optionMap) (profinitePathMap (inc _) q) ∧ profinitePathMap l0 q0 * ρ3 = ρ4 * profinitePathMap l1 q} := by
  have : Nontrivial T := k.injective.nontrivial
  have e1 : (po (1, 0)).1 = 1 := by change ((1 : ℝ) : ℂ) * unitCirclePoint₂ 0 = 1; simp [unitCirclePoint_zero₂]
  obtain rfl : a1 = τ (po (1, 0)).1 := by rw [e1]; exact b1
  subst b2
  refine P.ind ?_ fun p => ?_
  · have : CompactSpace (P x1 y1) := isCompact_iff_compactSpace.1 (P.compact _ _)
    have := isClosedMap_fst_of_compactSpace {x : G (PuncturedLine ⟨_, i0⟩) × P x1 y1 |
      z2 * profinitePathMap (inc _) x.2.1 = profinitePathMap (inc _) x.2.1 * z1 ∧
      profinitePathMap (inc _) x.1 * ρ1 = ρ2 * profinitePathMap (fg k.optionMap) (profinitePathMap (inc _) x.2.1) ∧ profinitePathMap l0 x.1 * ρ3 = ρ4 * profinitePathMap l1 x.2.1}
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))))
    convert this using 1
    ext q0
    exact ⟨fun ⟨q, hq, h⟩ => ⟨(q0, ⟨q, hq⟩), h, rfl⟩, by rintro ⟨⟨_, q⟩, h, rfl⟩; exact ⟨q.1, q.2, h⟩⟩
  have cτ := aw.ct.1
  have cw := aw.ct.2
  have cv := av.ct.2
  have r0 : ∀ c, c ∉ Set.range (τ 0 ∘ k) → c ∉ Set.range (τ 0) := fun c h ⟨t, e⟩ => by
    obtain ⟨i, hi⟩ := aw.rg t
    exact h ⟨i, hi.symm.trans e⟩
  have off : ∀ {u}, Ac k τ u → ∀ z : AuxiliarySpace, u z.1 ∉ Set.range (τ z.1) := fun {u} h z => by
    by_cases e : z.1 = 0
    · rw [e]; exact r0 _ fun ⟨i, t⟩ => Option.some_ne_none i (h.inj0 (a₁ := some i) (a₂ := none) t)
    · exact fun ⟨i, t⟩ => Option.some_ne_none i (h.inj _ z.2 e (a₁ := some i) (a₂ := none) t)
  let Q : ℂ × I → ℂ := fun x => (p x.2).1 + (1 - (x.2 : ℝ)) * (w x.1 - w 0) + (x.2 : ℝ) * (v x.1 - v 0)
  have cQ : Continuous Q := by have := p.continuous; fun_prop
  have Q0 : ∀ z, Q (z, 0) = w z := fun z => by simp [Q, b5]
  have Q1 : ∀ z, Q (z, 1) = v z := fun z => by simp [Q, b6]
  have Qp : ∀ s, Q (0, s) = (p s).1 := fun s => by simp [Q]
  obtain ⟨ε, ε0, hε⟩ := tube cτ cQ fun s => by rw [Qp]; exact r0 _ (p s).2
  let X := {x : AuxiliarySpace × ℂ // x.2 ∉ Set.range (τ x.1.1)}
  let t : C(SecondAuxiliarySpace, PlaneConfiguration T) := ⟨fun z => ⟨τ z.1.1, fun i j e => Option.some.inj
    (aw.inj _ z.1.2 z.2 (a₁ := some i) (a₂ := some j) e)⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let n : C(PuncturedLineFamily t, X) := ⟨fun x => ⟨(x.1.1.1, x.1.2), x.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let W : C(SecondAuxiliarySpace, PuncturedLineFamily t) := ⟨fun z => ⟨(z, w z.1.1), off aw z.1⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let V : C(SecondAuxiliarySpace, PuncturedLineFamily t) := ⟨fun z => ⟨(z, v z.1.1), off av z.1⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let W' : C(AuxiliarySpace, X) := ⟨fun z => ⟨(z, w z.1), off aw z⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let V' : C(AuxiliarySpace, X) := ⟨fun z => ⟨(z, v z.1), off av z⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let j0 : C(PuncturedLine ⟨_, i0⟩, X) := ⟨fun c => ⟨(⟨0, by simp⟩, c.1), r0 _ c.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have iU : ∀ x : X, Function.Injective fun o : Option A => o.elim x.1.2 (τ x.1.1.1 ∘ k) := fun x =>
    elim_inj ⟨τ x.1.1.1 ∘ k, by
      by_cases e : x.1.1.1 = 0
      · rw [e]; exact i0
      · exact (t ⟨_, e⟩).2.comp k.injective⟩ ⟨x.1.2, fun ⟨i, h⟩ => x.2 ⟨k i, h⟩⟩
  let U : C(X, M (Option A)) := mk.comp ⟨fun x => ⟨_, iU x⟩, Continuous.subtype_mk (continuous_pi fun o => by
    cases o <;> simp only [Option.elim, Function.comp] <;> fun_prop) _⟩
  let Φ : C(X, M J) := mk.comp ⟨fun x => ⟨φ (x.1.1.1, x.1.2), cφ.2 _ x.1.1.2 _ x.2⟩,
    Continuous.subtype_mk (cφ.1.comp (by fun_prop)) _⟩
  have rr : ∀ u : I, σ (σ ε * u) ≠ 0 := fun u e => ε0 (by
    rw [symm_eq_zero] at e
    exact symm_eq_one.1 (le_antisymm le_one' (e ▸ mul_le_left)))
  have cr : Continuous fun u : I => σ (σ ε * u) := by fun_prop
  let o1 : SecondAuxiliarySpace := ⟨po (1, 0), po_ne_zero_of_fst_ne_zero one_ne_zero⟩
  let oe : SecondAuxiliarySpace := ⟨po (ε, 0), po_ne_zero_of_fst_ne_zero ε0⟩
  let rad : C(I, SecondAuxiliarySpace) := ⟨fun u => ⟨po (σ (σ ε * u), 0), po_ne_zero_of_fst_ne_zero (rr u)⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let c1 : C(I, SecondAuxiliarySpace) := ⟨fun u => ⟨po (1, u), po_ne_zero_of_fst_ne_zero one_ne_zero⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let ce : C(I, SecondAuxiliarySpace) := ⟨fun u => ⟨po (ε, u), po_ne_zero_of_fst_ne_zero ε0⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let inn : C(I, AuxiliarySpace) := ⟨fun u => po (ε * σ u, 0), by fun_prop⟩
  let auxiliaryFullCondition : C(I, AuxiliarySpace) := ⟨fun u => po (σ u, 0), by fun_prop⟩
  let sv : C(SecondAuxiliarySpace, AuxiliarySpace) := ⟨Subtype.val, continuous_subtype_val⟩
  let qe : C(I, PuncturedLine (t oe)) := ⟨fun s => ⟨Q (_, s), hε _ s (norm_po_eq_fst _).le⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have sA : curveClass₂ ce * curveClass₂ rad = curveClass₂ rad * curveClass₂ c1 :=
    curveClass_square ⟨fun x => ⟨po (σ (σ ε * x.1), x.2), po_ne_zero_of_fst_ne_zero (rr _)⟩, Continuous.subtype_mk (by fun_prop) _⟩ _ _ _ _
      (fun s => Subtype.ext (by simp [ce])) (fun _ => rfl) (fun s => Subtype.ext (po_one_eq_po_zero _))
      (fun s => Subtype.ext (by simp [c1]))
  have sB : curveClass₂ ((PuncturedLineFamily.fib t oe).comp qe) * curveClass₂ (W.comp ce) = curveClass₂ (V.comp ce) * curveClass₂ ((PuncturedLineFamily.fib t oe).comp qe) :=
    curveClass_square ⟨fun x => ⟨(ce x.1, Q ((ce x.1).1.1, x.2)), hε _ _ (norm_po_eq_fst _).le⟩, Continuous.subtype_mk (by fun_prop) _⟩ _ _ _ _
      (fun s => Subtype.ext (Prod.ext (Subtype.ext (po_one_eq_po_zero _)) (congrArg (fun z : AuxiliarySpace => Q (z.1, s)) (po_one_eq_po_zero _))))
      (fun s => Subtype.ext (Prod.ext rfl (Q0 _))) (fun s => Subtype.ext (Prod.ext rfl (Q1 _))) (fun _ => rfl)
  have i1' : (inn 1).1 = 0 := by simp [inn, po_zero_left_eq_zero]
  have i0' : inn 0 = po (ε, 0) := by simp [inn]
  have sC : curveClass₂ (j0.comp p.toContinuousMap) * curveClass₂ (W'.comp inn) =
      curveClass₂ (V'.comp inn) * curveClass₂ (n.comp ((PuncturedLineFamily.fib t oe).comp qe)) :=
    curveClass_square ⟨fun x => ⟨(inn x.1, Q ((inn x.1).1, x.2)), hε _ _ ((norm_po_eq_fst _).le.trans mul_le_left)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩ _ _ _ _
      (fun s => Subtype.ext (Prod.ext (Subtype.ext i1') ((congrArg (fun z => Q (z, s)) i1').trans (Qp s))))
      (fun s => Subtype.ext (Prod.ext rfl (Q0 _))) (fun s => Subtype.ext (Prod.ext rfl (Q1 _)))
      (fun s => Subtype.ext (Prod.ext i0' (congrArg (fun z : AuxiliarySpace => Q (z.1, s)) i0')))
  have sD : curveClass₂ inn * profinitePathMap sv (curveClass₂ rad) = curveClass₂ auxiliaryFullCondition := by
    have := curveClass_square ⟨fun x : I × I => po (σ (σ ε * x.1) * σ x.2, 0), by fun_prop⟩ inn (sv.comp rad)
      (.const _ (po (0, 0))) auxiliaryFullCondition (fun s => by simp [inn]) (fun s => by simp [sv, rad]) (fun s => by simp)
      (fun s => by simp [auxiliaryFullCondition])
    rw [profinitePathMap_clc, this, show curveClass₂ (ContinuousMap.const I (po (0, 0))) = 1 from cls_refl _, one_mul]
  obtain ⟨q, hq, e⟩ := sq Bs SecondAuxiliarySpace T t W V (fun _ => rfl) (fun _ => rfl) oe o1 (qe 0) (qe 1) x1 y1
    (Subtype.ext (Prod.ext rfl (Q0 _))) (Subtype.ext (Prod.ext rfl (Q1 _)))
    (Subtype.ext (Prod.ext rfl (b3.trans (congrArg w e1.symm))))
    (Subtype.ext (Prod.ext rfl (b4.trans (congrArg v e1.symm)))) _
    (P.inv (clc_mem_P rad (Subtype.ext (by simp [rad, o1])) (Subtype.ext (by simp [rad, oe])))) _ (clc_mem_P qe rfl rfl)
  simp only [← profinitePathMap_clc] at sB sC
  have eq : profinitePathMap (PuncturedLineFamily.fib t oe) (curveClass₂ qe) = profinitePathMap V (curveClass₂ rad) * profinitePathMap (PuncturedLineFamily.fib t o1) q * (profinitePathMap W (curveClass₂ rad))⁻¹ := by
    rw [mul_assoc, ← map_inv, ← e, map_inv]; group
  have ec : ∀ s : I, (c1 s).1.1 = unitCirclePoint₂ s := fun s => by change ((1 : ℝ) : ℂ) * _ = _; simp
  have ef : ∀ s : I, (auxiliaryFullCondition s).1 = 1 - (s : ℝ) := fun s => by change ((1 - s : ℝ) : ℂ) * unitCirclePoint₂ 0 = _; simp [unitCirclePoint_zero₂]
  have fin : profinitePathMap j0 (cls p) * profinitePathMap W' (curveClass₂ auxiliaryFullCondition) = profinitePathMap V' (curveClass₂ auxiliaryFullCondition) * profinitePathMap n (profinitePathMap (PuncturedLineFamily.fib t o1) q) := by
    have nW : profinitePathMap n (profinitePathMap W (curveClass₂ rad)) = profinitePathMap W' (profinitePathMap sv (curveClass₂ rad)) := by rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
    have nV : profinitePathMap n (profinitePathMap V (curveClass₂ rad)) = profinitePathMap V' (profinitePathMap sv (curveClass₂ rad)) := by rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
    rw [← sD, map_mul, map_mul, ← mul_assoc, cls_congr p ⟨p.toContinuousMap, rfl, rfl⟩ fun _ => rfl]
    refine (congrArg (· * _) sC).trans ?_
    rw [eq, map_mul, map_mul, map_inv, nW, nV]; group
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [eq_profinitePathMap_clc_of_cv hz.1 (F := (PuncturedLineFamily.up t).comp W) (fun z => ⟨_, rfl, rfl⟩) c1 fun s => by rw [← ec]; rfl,
      eq_profinitePathMap_clc_of_cv hz.2 (F := (PuncturedLineFamily.up t).comp V) (fun z => ⟨_, rfl, rfl⟩) c1 fun s => by rw [← ec]; rfl,
      profinitePathMap_comp, profinitePathMap_comp, show profinitePathMap (inc ⟨_, i1⟩) q = _ from profinitePathMap_comp (PuncturedLineFamily.up t) (PuncturedLineFamily.fib t o1) q, ← map_mul, ← map_mul]
    congr 1
    rw [eq, eq_mul_inv_of_mul_eq sA] at sB
    simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_left_cancel_iff] at sB
    simp only [← mul_assoc, mul_right_cancel_iff] at sB
    exact sB.symm
  · have := congrArg (profinitePathMap U) fin
    rw [map_mul, map_mul] at this
    simp only [← profinitePathMap_comp] at this
    rw [eq_profinitePathMap_clc_of_cv hρ.1 (F := U.comp W') (fun z => ⟨_, rfl, rfl⟩) auxiliaryFullCondition fun s => by rw [← ef]; rfl,
      eq_profinitePathMap_clc_of_cv hρ.2.1 (F := U.comp V') (fun z => ⟨_, rfl, rfl⟩) auxiliaryFullCondition fun s => by rw [← ef]; rfl]
    have ee : U.comp (n.comp (PuncturedLineFamily.fib t o1)) = (fg k.optionMap).comp (inc (t o1)) :=
      ContinuousMap.ext fun c => congrArg mk (Subtype.ext (funext fun o => by cases o <;> rfl))
    rw [ee, profinitePathMap_comp (fg _)] at this
    exact this
  · have := congrArg (profinitePathMap Φ) fin
    rw [map_mul, map_mul] at this
    simp only [← profinitePathMap_comp] at this
    rw [eq_profinitePathMap_clc_of_cv hρ.2.2.1 (F := Φ.comp W') (fun z => ⟨_, rfl, rfl⟩) auxiliaryFullCondition fun s => by rw [← ef]; rfl,
      eq_profinitePathMap_clc_of_cv hρ.2.2.2 (F := Φ.comp V') (fun z => ⟨_, rfl, rfl⟩) auxiliaryFullCondition fun s => by rw [← ef]; rfl,
      rep_eq hl.2 (l' := Φ.comp j0) fun z => ⟨_, rfl, rfl⟩,
      rep_eq hl.1 (l' := Φ.comp (n.comp (PuncturedLineFamily.fib t o1))) fun z => ⟨_, congrArg (fun c => φ (c, z.1)) e1, rfl⟩]
    exact this

theorem polynomialFamily_l0 : L0 := fun Bs sq _ _ _ _ _ k s _ h =>
  l0_core Bs sq k s.τ s.w s.v s.φ s.a1.1 s.a1.2 s.a0.1 s.a0.2 s.x1 s.y1 s.x0 s.y0 s.l1 s.l0 s.z1 s.z2 s.ρ1 s.ρ2 s.ρ3 s.ρ4
    s.ac.1 s.ac.2 s.cφ s.ha.1 s.ha.2.1 s.ha.2.2.1 s.ha.2.2.2.1 s.ha.2.2.2.2.1 s.ha.2.2.2.2.2 s.hl s.hz s.hρ h

end PadicSections.GrothendieckTeichmullerTheory.X.D

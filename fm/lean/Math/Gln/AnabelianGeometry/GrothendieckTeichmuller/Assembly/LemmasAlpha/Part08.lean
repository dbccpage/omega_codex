import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part03
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
theorem me2 (l : BaseFacts) (xc : DataClosure) (hs : HS) (me : MeridianConjugacyClass) (arc2 : ArcsWithBaseTurns) : MeridianSecondProperty := by
  intro K _ ι d f hd hm hi hn spl D y a typ g u ok hu h hh cm h0 h1
  have HS := (hs K ι d f hd hm hi hn spl D y a typ).2
  have cj := ((me K ι d f hd hm hi hn spl D y a typ g ok.1).2 u hu).2.2.1
  have := ((xc K ι d f hd hm hi hn spl).2 D y typ).2.1
  obtain ⟨t, ε, -, ε0, tube, -⟩ := hu
  obtain ⟨F2, f2, v2⟩ := sd2 a
  let sl : Option D.Pl → ℂ := fun o => o.elim t fun p => ι p.1.1
  let G : Option D.Pl → ℂ[X] := fun o => C (sl o) * X + C (o.elim 0 fun p => p.1.2.eval₂ ι t)
  have Gv : ∀ z : FormSurface ι D.SurfaceFormSet, z.1.1 = t → (F2 z).1 = fun i => (G i).eval z.1.2 := fun z e => by
    ext (_ | i) <;> simp [G, sl, v2, e]
  have εn : (ε : ℂ) ≠ 0 := by exact_mod_cast ε0.ne'
  have z0 := tube.self_of_nhds ε εn (by simp [abs_of_pos ε0])
  have tS := ((inS D ι _ _).1 z0).1
  have Gi : Function.Injective G := fun i j e => (F2 ⟨_, z0⟩).2 (by rw [Gv _ rfl]; simp only [e])
  have Gs : ∀ i j, ∃ c, G i - G j = C (sl i - sl j) * X + C c := fun i j =>
    ⟨_, by simp only [G]; rw [add_sub_add_comm, ← sub_mul, ← C_sub, ← C_sub]⟩
  have Gd : ∀ i j, (G i - G j).natDegree ≤ 1 := fun i j => by
    obtain ⟨c, e⟩ := Gs i j; rw [e]; exact natDegree_linear_le
  let J := {p : D.Pl // p.1.2 = (X - C p.1.1) * g.getD 0}
  let k0 : J ↪ D.S := ⟨fun p => ⟨p.1.1.1, (D.sl _ p.1.2).1⟩, fun p q e => by
    have e : p.1.1.1 = q.1.1.1 := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext (Prod.ext e (by rw [p.2, q.2, e])))⟩
  let k2 : J ↪ D.Pl := .subtype _
  obtain ⟨x, x', xn, hx, hx'⟩ := ok.2.2
  have : Nontrivial J := ⟨⟨⟨_, hx⟩, rfl⟩, ⟨⟨_, hx'⟩, rfl⟩, fun e => xn (congrArg (fun p : J => p.1.1.1) e)⟩
  have key : ∀ v, ModuliFrameLemmas.IsAsymptoticToMonomials (fun w i => (G i).eval (tb ι g t w).2) v → (∀ L : List (Set (Option D.Pl)),
      (∀ A : Set (Option D.Pl), A.Nontrivial → A ≠ Set.univ →
        (A ∈ L ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∉ A, v i k < v i j)) →
      ∃ A, IsChildRepresentative L A k2.optionMap ∧ ∀ i, Sib L A i none → i = none) → h = 1 := by
    intro v asy H
    obtain ⟨e, e0, arc⟩ := arc2 _ _ _ asy
    obtain ⟨ρ, ρ0, ρ1⟩ := exists_between (lt_min ε0 e0)
    have ρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast ρ0.ne'
    let γ : C(unitInterval, FormSurface ι D.SurfaceFormSet) := ⟨fun s => ⟨tb ι g t (ρ * unitCirclePoint₂ s), tube.self_of_nhds _
      (mul_ne_zero ρn (unitCirclePoint_ne_zero₂ _)) (by simpa [norm_unitCirclePoint_eq_one₂, abs_of_pos ρ0] using (lt_min_iff.1 ρ1).1.le)⟩, by
      refine Continuous.subtype_mk (continuous_const.prodMk ?_) _
      cases g
      · exact Continuous.inv₀ (by fun_prop) fun s => mul_ne_zero ρn (unitCirclePoint_ne_zero₂ _)
      · exact continuous_const.add (by fun_prop)⟩
    obtain ⟨π, hπ⟩ : ∃ π, π ∈ P a.b (γ 0) := ⟨_, cls_mem (PathConnectedSpace.somePath a.b (γ 0))⟩
    obtain ⟨c, hc, ec⟩ := (cj _).1 ⟨t, ρ, _, ρ0, tube.mono fun t' H η h0 h1 => H η h0
      (h1.trans (lt_min_iff.1 ρ1).1.le), ⟨γ, γ, fun s => ⟨rfl, rfl⟩, π, hπ, rfl, rfl⟩, rfl⟩
    obtain ⟨o, L, g0, tr, em, -, hL⟩ := arc ρ (F2 (γ 0)) ⟨F2.comp γ, rfl, congrArg F2 (Subtype.ext (by
      change tb ι g t (ρ * unitCirclePoint₂ 1) = tb ι g t (ρ * unitCirclePoint₂ 0); rw [circle_param_zero₂, circle_param_one₂]))⟩ ρn
      (by simpa [abs_of_pos ρ0] using (lt_min_iff.1 ρ1).2) fun s => Gv (γ s) rfl
    rw [cls_eq _ (F2.comp γ) fun _ => rfl, profinitePathMap_clc_eq_clc_comp, ← ContinuousMap.comp_assoc, ← f2, ← profinitePathMap_clc_eq_clc_comp] at em
    have tr' : Tor o L (a.f2 (γ 0)) g0 := f2 ▸ tr
    obtain ⟨A, rp, lf⟩ := H L hL
    have fx := (l.p3.fx _ _ o L _ g0 A _ none tr' rp lf).1 (by
      have := Finite.one_lt_card (α := J)
      rw [Finite.card_option]; omega)
    have c1 : Commute (c * h * c⁻¹).2.2 (a.Φ (π⁻¹ * curveClass₂ γ * π)).2.2 := by
      rw [ec]; exact congrArg (fun z : D.GG => z.2.2) (cm.conj c).eq
    rw [Φ2, map_mul, map_mul, map_inv, em] at c1
    have m := HS _ (a.H.mul_mem (a.H.mul_mem hc hh) (a.H.inv_mem hc))
    have a0 : (c * h * c⁻¹).1 = 1 := by simp [h0]
    have pu := m.2.2.2.2.1 a0 (by simp [h1])
    have fk := m.2.2.2.2.2 J k0 k2 _ ok.1 fun j => Prod.ext rfl j.2
    rw [a0, map_one] at fk
    have p1 := pi_mv pu.1 (P.map a.f2 hπ)
    have p2 : profinitePathMap (fg _) (c * h * c⁻¹).2.2 = 1 := pu.2
    have := fx.injOn (x₂ := 1) ⟨cm_dec l tr' p1 (cm_cj' c1), p1, by
      change profinitePathMap _ _ = 1
      rw [map_mul, map_mul]; erw [p2, mul_one, map_inv]; exact mul_inv_cancel _⟩ (Subgroup.one_mem _) (by rw [map_mul, map_mul, fk]; simp)
    refine Prod.ext h0 (Prod.ext h1 ?_)
    simpa using this
  rcases g with _ | g
  · refine key _ (asymptotic_neg_natDegree G Gi) fun L hL => ⟨Set.univ, ?_⟩
    have n1 : ∀ i j, sl i ≠ sl j → (G i - G j).natDegree = 1 := fun i j e => by
      obtain ⟨c, e'⟩ := Gs i j; rw [e']; exact natDegree_linear (sub_ne_zero.2 e)
    have n0 : ∀ i j, sl i = sl j → (G i - G j).natDegree = 0 := fun i j e => by
      obtain ⟨c, e'⟩ := Gs i j; rw [e', e]; simp
    have sn : ∀ p, sl none ≠ sl (some p) := fun p => tS _ (D.sl _ p.2).1
    have sb : ∀ i j, Sib L Set.univ i j ↔ sl i = sl j := fun i j => by
      by_cases ne : i = j
      · exact ⟨fun _ => ne ▸ rfl, fun _ => Or.inl ne⟩
      constructor
      · rintro (e | ⟨B, hB, hs, hi, hj⟩)
        · exact (ne e).elim
        obtain ⟨m, -, hm⟩ := Set.exists_of_ssubset hs
        have := (hL B ⟨i, hi, j, hj, ne⟩ hs.ne).1 hB i hi j hj ne m hm
        by_contra e
        have := n1 i j e; have := Gd i m; omega
      · intro e
        have nu : {m | sl m = sl i} ≠ Set.univ := fun u =>
          sn ⟨_, hx⟩ ((Set.eq_univ_iff_forall.1 u none).trans (Set.eq_univ_iff_forall.1 u _).symm)
        refine Or.inr ⟨{m | sl m = sl i}, (hL {m | sl m = sl i} ⟨i, rfl, j, e.symm, ne⟩ nu).2 fun p hp q hq _ m hm => ?_,
          Set.ssubset_univ_iff.2 nu, rfl, e.symm⟩
        have := n0 p q (Eq.trans hp (Eq.symm hq))
        have := n1 p m fun e => hm (e.symm.trans hp)
        omega
    simp only [IsChildRepresentative, sb]
    refine ⟨⟨Or.inr trivial, fun _ => trivial, fun i _ => existsUnique_of_exists_of_unique ?_ ?_⟩, ?_⟩
    · rcases i with _ | i
      exacts [⟨none, rfl⟩, ⟨some ⟨⟨_, (D.sl _ i.2).2.1⟩, by simp⟩, rfl⟩]
    · rintro (_ | p) (_ | q) e e'
      exacts [rfl, (sn _ (e.symm.trans e')).elim, (sn _ (e'.symm.trans e)).elim,
        congrArg some (k0.injective (Subtype.ext (ι.injective (e.symm.trans e'))))]
    · rintro (_ | p) e
      exacts [rfl, (sn _ e.symm).elim]
  · refine key _ (asymptotic_rootMultiplicity G Gi (g.eval₂ ι t)) fun L hL => ⟨Set.range k2.optionMap, ?_⟩
    have ins : ∀ i ∈ Set.range k2.optionMap, (G i).eval (g.eval₂ ι t) = t * g.eval₂ ι t := by
      rintro _ ⟨_ | p, rfl⟩
      · simp [G, sl]
      · have : p.1.1.2 = (X - C p.1.1.1) * g := p.2
        change (G (some p.1)).eval _ = _
        simp [G, sl, this]; ring
    have out : ∀ i ∉ Set.range k2.optionMap, (G i).eval (g.eval₂ ι t) ≠ t * g.eval₂ ι t := by
      rintro (_ | p) hp e
      · exact hp ⟨none, rfl⟩
      have Qn : (p.1.2 - (X - C p.1.1) * g).map ι ≠ 0 := by
        rw [Ne, Polynomial.map_eq_zero, sub_eq_zero]; exact fun e => hp ⟨some ⟨p, e⟩, rfl⟩
      obtain ⟨θ, θ1, θ0⟩ := ((low _ Qn t _ le_rfl).and self_mem_nhdsWithin).exists
      generalize hQ : (p.1.2 - (X - C p.1.1) * g).map ι = Q at *
      have Qv : ∀ s, Q.eval s = p.1.2.eval₂ ι s - (s - ι p.1.1) * g.eval₂ ι s := fun s => by
        rw [← hQ]; simp [eval_map]
      have tn : t + 0 - ι p.1.1 ≠ 0 := by rw [add_zero]; exact sub_ne_zero.2 (tS _ (D.sl _ p.2).1)
      have Q0 : Q.eval t = 0 := by rw [Qv]; simp [G, sl] at e; linear_combination e
      have cq := Q.continuous
      have c1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖Q.eval (t + w) / (t + w - ι p.1.1)‖ < ε :=
        ContinuousAt.eventually_lt (ContinuousAt.norm (ContinuousAt.div (by fun_prop) (by fun_prop) tn))
          continuousAt_const (by simpa [Q0] using ε0)
      have c2 : ∀ᶠ w in 𝓝 (0 : ℂ), t + w - ι p.1.1 ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) tn
      have c3 := ((continuous_const_add t).tendsto' 0 t (add_zero t)).eventually tube
      obtain ⟨w, w0, w1, w2, w3⟩ := (θ1.and (mem_nhdsWithin_of_mem_nhds (c1.and (c2.and c3)))).exists
      have qn : Q.eval (t + w) ≠ 0 := norm_pos_iff.1 ((mul_nonneg (le_of_lt θ0) (by positivity)).trans_lt w0)
      refine ((inS D ι _ _).1 (w3 _ (div_ne_zero qn w2) w1.le)).2.2 _ p.2 ?_
      simp only [Option.elim, Qv]; field_simp; ring
    have := flat hL (Set.range k2.optionMap) 1 (fun i hi j hj ne => by
        have n := sub_ne_zero.2 (Gi.ne ne)
        have h1 := (rootMultiplicity_le_natDegree_complex _ n (g.eval₂ ι t)).trans (Gd i j)
        have h2 := (rootMultiplicity_pos n).2 (show (G i - G j).IsRoot (g.eval₂ ι t) by simp [ins i hi, ins j hj])
        omega)
      (fun i hi j hj => by
        rw [rootMultiplicity_eq_zero (by simpa [ins i hi, sub_eq_zero] using (out j hj).symm)]; simp)
      ⟨none, ⟨none, rfl⟩, some ⟨_, hx⟩, ⟨some ⟨_, rfl⟩, rfl⟩, by simp⟩ _ rfl
    exact ⟨this.1, fun i => this.2 i _⟩
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics

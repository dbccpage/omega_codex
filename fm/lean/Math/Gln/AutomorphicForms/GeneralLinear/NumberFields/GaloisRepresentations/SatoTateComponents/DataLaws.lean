import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.DataGroups

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)
open ModelCorollaries.Statement (IsArtin eventually_isConj_artin)

namespace DataB
open DataA
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J] {n : J → ℕ} {α : J → Sys K}

instance lie (G : Subgroup (UnitaryGroupProduct₂ n)) : GaussianFoundations.Lie.IsLie G :=
  have (i : J) : GaussianFoundations.Lie.IsLie (unitaryGroup (Fin (n i)) ℂ) := .unitaryGroup
  have : GaussianFoundations.Lie.IsLie (UnitaryGroupProduct₂ n) := .pi
  .subgroup G

theorem laws (D : Data n α) (z : St_zero K D.G) (j : ∀ (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N], ∃ (H : Subgroup (D.G × Gal(N/K))) (_ : CompactSpace H) (g : Pl K → H),
    Equidistributed g ∧ (∀ v, (g v).1.1 = D.g v) ∧ (∀ᶠ v in cofinite, IsArtin v (g v).1.2) ∧ ∀ y ∈ connectedComponent (1 : D.G), (y, 1) ∈ H) : D.Laws := by
  have o : IsOpen (connectedComponent (1 : D.G)) := GaussianFoundations.Lie.isOpen_component _
  refine ⟨fun μ _ _ N _ _ _ _ σ h F a kh kF c => ?_, fun N _ _ _ _ => ⟨fun s => ?_, fun ⟨ε, p, s⟩ => ?_⟩, fun P => ?_⟩
  · obtain ⟨H, _, g, e, l, r, i⟩ := j N
    borelize ↥H
    obtain ⟨ν, _, _⟩ := ST.exists_haar H
    have k : IsClassFun fun x => F x - ⨍ y in connectedComponent x, F y ∂μ := fun x y => congr($(kF x y) - $(avg_class μ kF x y))
    have c' := c.sub (avg_cont μ (F := F) o)
    have ch : Continuous h := continuous_of_discreteTopology
    rw [← indep μ o H ν i c' k (inner μ) h]
    refine ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (e.law ν _ ((c'.comp (by fun_prop)).mul (by fun_prop)) fun x y => congr($(k x.1.1 y.1.1) * $(kh x.1.2 y.1.2))) ?_
    filter_upwards [eventually_isConj_artin N, a, r] with v t a r
    obtain ⟨u, e⟩ := isConj_iff.1 (t _ _ r a)
    rw [l, ← e, kh]; rfl
  · obtain ⟨ε, p, k⟩ := near D.G o mem_connectedComponent
    refine ⟨ε, p, ?_⟩
    filter_upwards [s, D.roots, D.artin] with v s r a h
    exact s ((D.ker _).2 (k _ fun i => r i ▸ h i) ▸ a :)
  · obtain ⟨H, _, g, e, l, r, i⟩ := j N
    have ch : Continuous fun s : Gal(N/K) => if s = 1 then (0 : ℝ) else 1 := continuous_of_discreteTopology
    have cq := q_cont (n := n)
    have w := vanish e (F := fun x => max 0 (ε - q x.1.1.1) * if x.1.2 = 1 then 0 else 1) ((by fun_prop : Continuous _).mul (ch.comp (by fun_prop)))
      (fun x => by split_ifs <;> positivity) (fun x y => by simp [DataA.q, spec_conj]) (by
        filter_upwards [eventually_isConj_artin N, s, D.roots, r] with v t s ro r
        rcases lt_or_ge (q (D.g v).1) ε with h | h
        · simp [isConj_one_left.1 (t _ _ r (s fun i z m => (le_q (ro i ▸ m :)).trans_lt h))]
        · simp [l, h])
    filter_upwards [eventually_isConj_artin D.M, D.artin, r] with v t a r h
    have := w ((⟨_, i _ ((D.ker _).1 (isConj_one_left.1 (t _ _ a h)))⟩ : H)⁻¹ * g v)
    have u : (g v).1.2 = 1 := by simpa [l, (q_one.trans_lt p).not_ge] using this
    exact (u ▸ r :)
  · have := GaussianFoundations.Lie.normal_component (G := D.G)
    let e := QuotientGroup.liftEquiv (connectedComponentOfOne D.G) (φ := D.κ.1) D.onto (Subgroup.ext fun x => (D.ker x).symm)
    have := z D.g D.equidistributed₂ _ (ev_mem D.G P) fun x y => congr(ev P $(spec_conj x.1 y.1))
    rw [Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank, Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun s => ∀ x, D.κ x = s → ev P (spec x.1) = 0) fun c =>
      forall_congr' fun x => imp_congr_left e.injective.eq_iff.symm)] at this
    exact ModelCorollaries.Statement.SatoTateLaw₂.mean_congr this (D.roots.mono fun v r => by simp only [← r])

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels N K}
theorem flow {S : Type} [Group S] [TopologicalSpace S] [DiscreteTopology S] (γ : Λ.group →ₜ* S) (u : Λ.group) (t : ℝ) (e : u = Z.real t) : γ u = 1 := by
  have cz : Continuous Z.real := (Isometry.of_dist_eq fun s t => (Z.dist_real s t).trans (Real.dist_eq s t).symm).continuous
  have := PreconnectedSpace.constant inferInstance (γ.continuous.comp (cz.subtype_mk fun y => RayClassTheory.real_mem Λ.isOpen y)) (x := t) (y := t + t)
  obtain rfl : u = ⟨_, RayClassTheory.real_mem Λ.isOpen t⟩ := Subtype.ext e
  exact left_eq_mul.1 (this.trans ((congrArg γ (Subtype.ext (Z.real_add t t))).trans (map_mul γ ⟨_, _⟩ ⟨_, _⟩)))
end DataB
open DataA DataB

theorem s_data (z : ∀ (K : Type) [Field K] [NumberField K], ForLie fun Γ _ _ _ => St_zero K Γ) (f : ForLabels fun Λ _ => St_field Λ) : ForLabels fun Λ _ => St_data Λ := by
  intro K _ _ L _ _ Θ Z N ι hE hA hI Λ γ J _ n α σ h
  let φ₀ : Λ.group →ₜ* UnitaryGroupProduct₂ n := ⟨MonoidHom.pi fun i => (σ i).1, continuous_pi fun i => (σ i).continuous⟩
  have fl (u : Λ.group) (t : ℝ) (e : u = Z.real t) : φ₀ u = 1 := funext fun i => (h i).1 u t e
  have := ModelCorollaries.Statement.SatoTateLaw₂.compactSpace_range fl
  obtain ⟨u, fr⟩ := Λ.eventually_exists.choice
  let φ : Λ.group →ₜ* φ₀.range := ⟨φ₀.1.rangeRestrict, φ₀.continuous.subtype_mk _⟩
  have on : Function.Surjective φ.1 := φ₀.1.rangeRestrict_surjective
  have o := GaussianFoundations.Lie.isOpen_component φ₀.range
  have := GaussianFoundations.Lie.normal_component (G := φ₀.range)
  have := GaussianFoundations.Lie.finite_components (G := φ₀.range)
  have := QuotientGroup.discreteTopology o
  obtain ⟨M, _, _, _, _, k⟩ := f K hE hA hI Λ _ (.comp ⟨QuotientGroup.mk' (connectedComponentOfOne φ₀.range), QuotientGroup.continuous_mk⟩ φ)
  obtain ⟨s, k⟩ := k _ (γ M).2
  replace k w : (γ M).1 w = 1 ↔ φ w ∈ connectedComponentOfOne φ₀.range := (k w).trans (QuotientGroup.eq_one_iff _)
  let κ := φ.1.liftOfSurjective on ⟨(γ M).1.1, fun w e => (k w).2 ((e : φ w = 1) ▸ one_mem _)⟩
  have e w : κ (φ w) = (γ M).1 w := φ.1.liftOfRightInverse_comp_apply ..
  have ker x : κ x = 1 ↔ x ∈ connectedComponentOfOne φ₀.range := by obtain ⟨w, rfl⟩ := on x; exact e w ▸ k w
  have c : Continuous κ := continuous_of_continuousAt_one κ <|
    (continuousAt_const (y := 1)).congr (mem_of_superset (o.mem_nhds (one_mem _)) fun x m => ((ker x).2 m).symm)
  have art (M : Type) [Field M] [NumberField M] [Algebra K M] [IsGalois K M] : ∀ᶠ v in cofinite, IsArtin v ((γ M).1 (u v)) := ((γ M).2.and fr).mono fun _ a => a.1 _ a.2
  refine ⟨{ G := φ₀.range, g v := φ (u v), roots := eventually_all.2 fun i => ((h i).2.and fr).mono fun _ k => k.1.2 _ k.2
            equidistributed₂ := (ModelCorollaries.Statement.SatoTateLaw₂.sharp fl (fr.mono fun _ f => ⟨_, f, rfl⟩)).equidistributed
            M := M, κ := ⟨κ, c⟩, onto t := (s t).elim fun w a => ⟨φ w, (e w).trans a⟩, ker := ker, artin := (art M).mono fun v a => ((e (u v)).symm ▸ a :) },
    φ, laws _ (z K _) fun M' _ _ _ _ => ?_, on, fun _ _ => rfl, e⟩
  have fl' (w : Λ.group) (t : ℝ) (e : w = Z.real t) : φ.prod (γ M').1 w = 1 := Prod.ext (Subtype.ext (fl w t e)) (flow _ w t e)
  have cp := ModelCorollaries.Statement.SatoTateLaw₂.compactSpace_range fl'
  exact ⟨(φ.prod (γ M').1).range, cp, fun v => ⟨_, u v, rfl⟩, (ModelCorollaries.Statement.SatoTateLaw₂.sharp fl' (fr.mono fun _ f => ⟨_, f, rfl⟩)).equidistributed, fun _ => rfl, art M',
    fun y => inl_mem φ.1 on (γ M').1.1 (c := cp)⟩

end GeneralLinearForms.Link.SatoTateComponents

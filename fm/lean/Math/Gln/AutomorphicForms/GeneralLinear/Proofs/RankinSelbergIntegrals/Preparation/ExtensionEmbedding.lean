import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ExtensionEmbeddingPropertiesHold := by
  intro hb hc hmat k k' _ _ _ _ _ X m n h
  have hfin : ∀ w v e g, gv w (X.j h g) = up h (GeneralLinearGroup.map (X.loc w v e) (gv v g)) := by
    intro w v e g
    show GeneralLinearGroup.map (pv w) (up h (GeneralLinearGroup.map X.ι g)) =
      up h (GeneralLinearGroup.map (X.loc w v e) (GeneralLinearGroup.map (pv v) g))
    rw [((hmat _ n).map _ (pv w)).2.1 m h, map_map _ _ ((pv w).comp X.ι) (fun _ => rfl),
      map_map _ _ ((pv w).comp X.ι) (fun x => (X.fin w v e x).symm)]
  have hinf : ∀ g, glInfiniteComponent (X.j h g) = up h (GeneralLinearGroup.map X.ιE.toRingHom (glInfiniteComponent g)) := by
    intro g
    show GeneralLinearGroup.map pinf (up h (GeneralLinearGroup.map X.ι g)) =
      up h (GeneralLinearGroup.map X.ιE.toRingHom (GeneralLinearGroup.map pinf g))
    rw [((hmat _ n).map _ pinf).2.1 m h, map_map _ _ (pinf.comp X.ι) (fun _ => rfl),
      map_map _ _ (pinf.comp X.ι) (fun x => (X.inf x).symm)]
  have hko : ∀ w v e, ∀ y ∈ KO v m, up h (GeneralLinearGroup.map (X.loc w v e) y) ∈ KO w n := by
    intro w v e y hy
    exact ((hc k' n).ko w _).2 (up_map_entries_of_entries hmat h _ y (fun x => ‖x‖ ≤ 1) (fun x => ‖x‖ ≤ 1) (by simp) (by simp)
      (fun x hx => (loc_one (hb k) (hb k') X w v e x).2 hx) (((hc k m).ko v y).1 hy))
  exact
  { cont := (cont_up _ h).comp (cont_map X.ι X.cont)
    itg := itg (hb k) (hb k') X
    le := fun w x y => by rw [X.fin w _ rfl, X.fin w _ rfl]; exact loc_le (hb k) (hb k') X w _ rfl _ _
    om := fun C hC o ho => up_map_entries_of_entries hmat h X.ι o (· ∈ box C) (· ∈ box C)
      ⟨by rw [map_zero, norm_zero]; linarith, fun v => by rw [map_zero, norm_zero]; exact zero_le_one⟩
      ⟨by rw [map_one]; exact norm_one_le.trans hC, fun v => by rw [map_one, norm_one]⟩
      (fun x hx => ⟨by rw [X.inf, X.iso]; exact hx.1, (itg (hb k) (hb k') X x).2 hx.2⟩) ho
    rat := fun γ => by
      show up h (GeneralLinearGroup.map X.ι (GeneralLinearGroup.map (algebraMap k (Ad k)) γ)) =
        GeneralLinearGroup.map (algebraMap k' (Ad k')) (up h (GeneralLinearGroup.map (algebraMap k k') γ))
      rw [((hmat _ n).map _ (algebraMap k' (Ad k'))).2.1 m h, map_map _ _ (X.ι.comp (algebraMap k (Ad k))) (fun _ => rfl),
        map_map _ _ (X.ι.comp (algebraMap k (Ad k))) (fun x => (X.alg x).symm)]
    inf := hinf
    fin := hfin
    ko := hko
    near := fun S ε M y hy => by
      obtain ⟨h1, h2, h3⟩ := hy
      refine ⟨?_, ?_, ?_⟩
      · rw [hinf]; exact (norm_upperBlock_map_sub_one_le hmat h _ X.iso _).trans h1
      · intro w hw; rw [hfin w _ rfl, h2 _ hw, map_one, map_one]
      · intro w; rw [hfin w _ rfl]
        refine ⟨hko _ _ _ _ (h3 _).1, fun a b => ?_⟩
        rw [upperBlock_map_val_sub_one_apply hmat]; split_ifs
        · show _ ≤ ‖pv w (X.ι M.val)‖
          rw [X.fin w _ rfl, loc_le (hb k) (hb k')]; exact (h3 _).2 _ _
        · rw [norm_zero]; exact norm_nonneg _
    char := fun η hη => ⟨hη.cont.comp (Continuous.units_map _ X.cont), fun z => hη.abs _, fun x => by
      have : X.ιu (Units.map (algebraMap k (Ad k)).toMonoidHom x) =
          Units.map (algebraMap k' (Ad k')).toMonoidHom (Units.map (algebraMap k k').toMonoidHom x) := Units.ext (X.alg x.val)
      show η (X.ιu _) = 1
      rw [this]; exact hη.triv _⟩ }

end GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension

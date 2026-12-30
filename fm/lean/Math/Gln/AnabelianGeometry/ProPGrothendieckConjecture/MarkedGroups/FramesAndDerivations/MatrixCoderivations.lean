import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.TraceIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {σ n : Type} [Fintype n]
theorem hasGeometricDecay_of_mem_of_isOpen (oO : IsOpen (O : Set X.Q)) {f : X.F} (h : f ∈ kfS O) : HasGeometricDecay f := let ⟨c, a⟩ := h; ((unipotent_an_holds p X).2 O c oO).1 f a
theorem word_coderivation_matrix (w : WordCombination X) (oO : IsOpen (O : Set X.Q)) {κ : Type} [Fintype κ] {U V : κ → X.Q → Matrix n n (PS p σ)} {F} (m : F ∈ evM X σ n (kfS O))
    (a : ∀ j, U j ∈ evM X σ n (kfS O) ∧ V j ∈ evM X σ n (kfS O)) (h : ∀ s t, F (s * t) = ∑ j, U j s * V j t) (s t) :
    cw (ev w) F (s * t) = ∑ j, cw (ev w) (U j) s * V j t + ∑ j, U j s * cw (ev w) (V j) t := by
  classical
  have e (A B : κ → Matrix n n (PS p σ)) (k l I) : (∑ j, A j * B j) k l I = ∑ j : (κ × n) × Finset.HasAntidiagonal.antidiagonal I, A j.1.1 k j.1.2 j.2.1.1 * B j.1.1 j.1.2 l j.2.1.2 := by
    rw [← kf_co (fun j : κ × n => A j.1 k j.2) (fun j => B j.1 j.2 l) I, Fintype.sum_prod_type, Matrix.sum_apply]; rfl
  refine Matrix.ext fun k l => funext fun I => ?_
  have q := ((unipotent_k0_holds p X).2.2.1 w).2.2.2.2 ((κ × n) × Finset.HasAntidiagonal.antidiagonal I) Finset.univ (fun j q => U j.1.1 q k j.1.2 j.2.1.1) (fun j q => V j.1.1 q j.1.2 l j.2.1.2)
    (fun q => F q k l I) (hasGeometricDecay_of_mem_of_isOpen oO (m k l I)) (fun j _ => ⟨hasGeometricDecay_of_mem_of_isOpen oO ((a j.1.1).1 _ _ _), hasGeometricDecay_of_mem_of_isOpen oO ((a j.1.1).2 _ _ _)⟩)
    (fun x y => by simp only [h]; exact e (fun j => U j x) (fun j => V j y) k l I) s t
  rw [Finset.sum_add_distrib] at q
  exact q.trans (congrArg₂ (· + ·) (e (fun j => cw (ev w) (U j) s) (fun j => V j t) k l I) (e (fun j => U j s) (fun j => cw (ev w) (V j) t) k l I)).symm
theorem Pl_apply_of_Nt_Op {w ν} {T : X.F → X.F} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsOperatorOfFamily ν T) (oO : IsOpen (O : Set X.Q)) {c f} (h : IsKilledByIteratedDifferences O c f) : IsKilledByIteratedDifferences O c (T f) := by
  obtain ⟨T', o', a, -⟩ := unipotent_op_holds p X w ν nt
  obtain ⟨d, r, φ, tf, -, b, -⟩ := ((unipotent_an_holds p X).2 O c oO).2.2
  have := (a O c f f oO h h).1
  obtain ⟨x, rfl⟩ := b f h
  rwa [o' _ r φ tf, ← o _ r φ tf] at this
theorem commutatorWordsPairToZero_of_inputs (cc : PairingIsCocycle) (si : SymbolsDifferByInnerDerivations) : CommutatorWordsPairToZero := by
  intro p _ X σ n _ _ _ _ ρ f M ν T nt cm o fi v ⟨w, w', hv⟩
  obtain ⟨O, pl⟩ := (unipotent_rp_holds.2 p X σ n ρ f).2.2.2.1 fi
  have oO := O.isOpen
  have m : ⇑ρ ∈ evM X σ n (kfS O.toSubgroup) := fun k l I => ⟨_, pl k l I⟩
  let A : Fin 3 → X.F → X.F := ![T, ev w, ev w']
  have ev3 {P : (X.F → X.F) → Prop} (a : P T) (b : ∀ u, P (ev u)) (i) : P (A i) := by
    fin_cases i
    exacts [a, b w, b w']
  have mA (i) {F} (h : F ∈ evM X σ n (kfS O.toSubgroup)) : cw (A i) F ∈ evM X σ n (kfS O.toSubgroup) := fun k l I => let ⟨c, a⟩ := h k l I
    ⟨c, ev3 (P := fun B => IsKilledByIteratedDifferences O.toSubgroup c (B fun q => F q k l I)) (Pl_apply_of_Nt_Op nt o oO a) (fun u => ((unipotent_k0_holds p X).2.2.1 u).2.2.2.1 _ c _ oO a) i⟩
  have zA (i) {F} (h : F ∈ evM X σ n (kfS O.toSubgroup)) (c) : cw (A i) F (M.x c) = 0 := Matrix.ext fun k l => funext fun I =>
    ev3 (P := fun B => B (fun q => F q k l I) (M.x c) = 0) (let ⟨d, a⟩ := h k l I; unipotent_kx_holds p X ν T (M.u c) _ d _ _ (M.con.1 c) (fun e => (M.lop e c).1) nt o oO a)
      (fun u => (si p X M).1 u c _ (hasGeometricDecay_of_mem_of_isOpen oO (h k l I))) i
  have co (i) {κ : Type} [Fintype κ] {U V : κ → X.Q → Matrix n n (PS p σ)} {F} (m : F ∈ evM X σ n (kfS O.toSubgroup))
      (a : ∀ j, U j ∈ evM X σ n (kfS O.toSubgroup) ∧ V j ∈ evM X σ n (kfS O.toSubgroup)) (h : ∀ s t, F (s * t) = ∑ j, U j s * V j t) (s t) :
      cw (A i) F (s * t) = ∑ j, cw (A i) (U j) s * V j t + ∑ j, U j s * cw (A i) (V j) t :=
    ev3 (P := fun B => cw B F (s * t) = ∑ j, cw B (U j) s * V j t + ∑ j, U j s * cw B (V j) t) (leibniz_of_eq_sum_mul unipotent_an_holds nt o oO m a h s t) (fun u => word_coderivation_matrix u oO m a h s t) i
  have t0 (i s t) : cw (A i) ρ (s * t) = cw (A i) ρ s * ρ t + ρ s * cw (A i) ρ t := by
    simpa only [Fintype.sum_unique] using co i (κ := Unit) (U := fun _ => ρ) (V := fun _ => ρ) m (fun _ => ⟨m, m⟩) (by simp) s t
  have de (i) : IsFamilyDerivation ρ (cw (A i) ρ) := ⟨fun k l I => (mA i m k l I).choose_spec.1, t0 i⟩
  choose β b1 b2 b3 using fun j k => hasCupProductPrimitive_of_isIntegralFamily f (de j) (de k)
  have mb (j k) := mem_evM_kfS_of_twisted_cocycle (b1 j k) (b3 j k) (fun s a k l => by
    have : ρ (s * 1) k l 0 - ρ 1 k l 0 = 0 := congrFun ((pl k l 0).2 [s] (by simp) (by simpa using a)) 1
    rwa [mul_one, map_one] at this) m (mA k m)
  have key := cc X.Q (PS p σ) n _ M.x ρ (fun i => cw (A i) ρ) (fun i j => cw (A i) (cw (A j) ρ)) β (fun i j k => cw (A i) (β j k)) (fun i j k s t => ⟨t0 i s t, ?_, b3 j k s t, ?_⟩)
    (fun i j k c => ⟨zA i m c, zA i (mb j k) c⟩) (ev3 (P := fun B => cw T (cw B ρ) = cw B (cw T ρ)) rfl fun u => funext fun q => Matrix.ext fun k l => funext fun I =>
      congrFun (unipotent_kb_holds p X ν T _ _ u (fun y e he => M.cen y e (X.geo.2.2.1 he)) nt cm o oO _ (pl k l I)).symm q)
  · have : cw (ev v) ρ = cw (A 1) (cw (A 2) ρ) - cw (A 2) (cw (A 1) ρ) :=
      funext fun q => Matrix.ext fun k l => funext fun I => congrFun (hv _ (hasGeometricDecay_of_mem_of_isOpen oO (m k l I))) q
    rw [this]
    exact key
  · rw [co i (U := ![cw (A j) ρ, ρ]) (V := ![ρ, cw (A j) ρ]) (mA j m) (Fin.forall_fin_two.2 ⟨⟨mA j m, m⟩, m, mA j m⟩) (fun s t => by rw [Fin.sum_univ_two]; exact t0 j s t) s t,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one]
    abel
  · rw [co i (U := ![ρ, cw (A j) ρ, β j k]) (V := ![β j k, cw (A k) ρ, ρ]) (mb j k) (Fin.forall_fin_succ.2 ⟨⟨m, mb j k⟩, Fin.forall_fin_two.2 ⟨⟨mA j m, mA k m⟩, mb j k, m⟩⟩)
      (fun s t => by rw [Fin.sum_univ_three]; exact b3 j k s t) s t, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [cons_val_zero, cons_val_one, cons_val]
    abel
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y

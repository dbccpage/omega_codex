import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.NewtonMethod
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP.Lo Gal
open scoped Classical PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence

theorem jacobson_series {B : Type} [CommRing B] [IsCNL B] (n : ℕ) {r : B} (hr : r ∈ Ring.jacobson B ^ n) :
    algebraMap B B⟦X⟧ r ∈ Ring.jacobson B⟦X⟧ ^ n := by
  have := isCompleteNoetherianLocal_powerSeries B
  have l : (Ring.jacobson B).map (algebraMap B B⟦X⟧) ≤ Ring.jacobson B⟦X⟧ := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, mem_max_series]
    simpa using hb
  have h := Ideal.mem_map_of_mem (algebraMap B B⟦X⟧) hr
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono l n h

theorem isCont_up {T A A' Y : Type} [TopologicalSpace T] [CommRing A] [CommRing A'] [Algebra A A'] [AddCommGroup Y] [Module A Y]
    [Module A' Y] [IsScalarTower A A' Y] (jac : ∀ (n : ℕ) (r : A), r ∈ Ring.jacobson A ^ n → algebraMap A A' r ∈ Ring.jacobson A' ^ n)
    {h : T → Y} (H : ArtinSoluble.IsCont A h) : ArtinSoluble.IsCont A' h := by
  obtain ⟨N, g, m, c⟩ := H
  refine ⟨Submodule.span A' (N : Set Y), ?_, fun t => Submodule.subset_span (m t), fun n t => ?_⟩
  · obtain ⟨s, rfl⟩ := g
    rw [Submodule.span_span_of_tower]
    exact ⟨s, rfl⟩
  · filter_upwards [c n t] with t' a
    refine Submodule.smul_induction_on a (fun r hr x hx => ?_) fun x y hx hy => add_mem hx hy
    ·
      rw [← algebraMap_smul A' r x]
      exact Submodule.smul_mem_smul (jac n r hr) (Submodule.subset_span hx)

theorem isCont_C {T B : Type} [TopologicalSpace T] [CommRing B] [IsCNL B] {h : T → B} (H : ArtinSoluble.IsCont B h) :
    ArtinSoluble.IsCont B⟦X⟧ fun t => PowerSeries.C (h t) :=
  isCont_up (A := B) (A' := B⟦X⟧) (fun n _ hr => jacobson_series n hr) (H.map (Algebra.linearMap B B⟦X⟧))

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {𝔠 : Cond D.K}
  {O B : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [IsCNL B]

theorem exists_line (f₀ : PlainLocalUniversalRing O D Empty n →ₐ[O] B) [IsLocalHom (algebraMap O B)] [IsLocalHom f₀]
    (zz : 𝔠.zero = ∅) (md : ¬ 𝔠.modp)
    (h₀ : conditionLocalIdeal₂ O n { 𝔠 with zero := .univ } ≤ RingHom.ker f₀) (c : Fin n → B) :
    ∃ β : PlainLocalUniversalRing O D Empty n →ₐ[O] B⟦X⟧, IsLocalHom β ∧ conditionLocalIdeal₂ O n 𝔠 ≤ RingHom.ker β ∧
      (∀ r, PowerSeries.constantCoeff (β r) = f₀ r) ∧ (∀ j, β ((uQ O D Empty n).t j) = PowerSeries.C (c j) * PowerSeries.X) ∧
      (∀ v g i k, β (((uQ O D Empty n).c v g).y i k) = PowerSeries.C (f₀ (((uQ O D Empty n).c v g).y i k))) ∧
      ∀ v g i, β ((uQ O D Empty n).δ v g i) = PowerSeries.C (f₀ ((uQ O D Empty n).δ v g i)) := by
  have := isCompleteNoetherianLocal_powerSeries B
  obtain ⟨t, y, hf, hpar, he⟩ := Lo.exists_par_flag_of_ploc_le_ker f₀ h₀
  have ht : ∀ j, t j = 0 := fun j => hf.zero j trivial
  let t' : Fin n → B⟦X⟧ := fun j => PowerSeries.C (c j) * PowerSeries.X
  let y' : TriangularComponentFamily D n B⟦X⟧ := fun v g => (y v g).map PowerSeries.C
  have alg (o : O) : algebraMap O B⟦X⟧ o = PowerSeries.C (algebraMap O B o) := PowerSeries.algebraMap_apply
  have hf' : Flag 𝔠 O B⟦X⟧ t' y' := by
    refine ⟨fun j h => absurd h (by simp [zz]), fun a h => absurd h md, fun v => ?_⟩
    obtain ⟨tri', one, mul, cont, tors, wt, cut, half, tie⟩ := hf.loc v
    refine ⟨fun g => ?_, ?_, fun g h => ?_, fun i k => isCont_C (cont i k), fun g i h => ?_, fun g i h a b => ?_, fun g i k h => ?_,
      fun g i k a b => ?_, fun g i k a => ?_⟩
    · have := tri' g
      intro i k
      simp only [y', Matrix.map_apply]
      intro h
      rw [this i k h, map_zero]
    · simp [y', one]
    · simp [y', mul, Matrix.map_mul]
    · simp [y', tors g i h]
    · simp only [y', Matrix.map_apply, wt g i h a b]; simp [epow, alg]
    · simp [y', cut g i k h]
    · simp [y', half g i k a b]
    · simp [y', tie g i k a]
  have hpar' : par y' = y' := by
    funext v g
    conv_rhs => simp only [y']; rw [← hpar]
    unfold par; split <;> rfl
  have coord (a : LCo D.K n) : PowerSeries.constantCoeff ((flag t' y').co a) = f₀ (Ser.X O (.inl a)) := by
    have e : (flag t y).co a = f₀ (Ser.X O (.inl a)) := by rw [he, uQ, map_of, co_of]
    rw [← e, show t = 0 from funext ht]
    rcases a with ((_ | _) | _) | _ <;> simp [flag, Loc.co, Par.co, y', t']
    rename_i a
    cases a <;> simp [ElementCoordinate.val, Matrix.one_apply] <;> split <;> simp
  have loc : ∀ a : LCo D.K n, f₀ (Ser.X O (.inl a)) ∈ maximalIdeal B := fun a =>
    fun h => Ser.X_mem _ (IsUnit.of_map f₀ _ h)
  have : IsLocalHom (algebraMap O B⟦X⟧) := ⟨fun o h => IsUnit.of_map (algebraMap O B) o (by
    rw [alg, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C] at h; exact h)⟩
  have mem (a : LCo D.K n ⊕ Empty) : Sum.elim (flag t' y').co Empty.elim a ∈ maximalIdeal B⟦X⟧ := by
    rcases a with a | a
    · rw [mem_max_series, Sum.elim_inl, coord]; exact loc a
    · exact a.elim
  let β : PlainLocalUniversalRing O D Empty n →ₐ[O] B⟦X⟧ := Ser.ev O (Sum.elim (flag t' y').co Empty.elim)
  have ev (a) : β (Ser.X O (.inl a)) = (flag t' y').co a := (Ser.ev_X mem _).trans rfl
  have eQ : (uQ O D Empty n).map β = flag t' y' := by
    rw [uQ, map_of]
    simp only [ev, of_co]
  let g : PlainLocalUniversalRing O D Empty n →ₐ[O] B :=
    ⟨PowerSeries.constantCoeff.comp β.toRingHom, fun o => by simp [alg]⟩
  have lb : IsLocalHom β := (Ser.isLocalHom_iff β).2 fun a => by
    rcases a with a | a
    · rw [ev]; exact mem (.inl a)
    · exact a.elim
  have : IsLocalHom g := (Ser.isLocalHom_iff g).2 fun a => by
    rcases a with a | a
    · exact ((congrArg PowerSeries.constantCoeff (ev a)).trans (coord a)).symm ▸ loc a
    · exact a.elim
  have cg (r) : PowerSeries.constantCoeff (β r) = f₀ r :=
    AlgHom.congr_fun (Ser.hom_ext g f₀ fun a => a.rec (fun a => (congrArg _ (ev a)).trans (coord a)) fun a => a.elim) r
  refine ⟨β, lb, sup_le ?_ ((ideal_le_ker β).2 (eQ ▸ hf'.ideal)), cg, fun j => ?_, fun v g i k => ?_, fun v g i => ?_⟩
  · refine (Lo.std.plainLocalIdeal_le β).2 ?_
    rw [eQ, show (fun a : Empty => β (Ser.X O (.inr a))) = Empty.elim from funext fun a => a.elim]
    exact hf'.isPlLoc hpar'
  · exact congrArg (fun P => P.t j) eQ
  · exact (congrArg (fun P => (P.c v g).y i k) eQ).trans (congrArg PowerSeries.C (congrArg (fun P => (P.c v g).y i k) he))
  · exact (congrArg (fun P => P.δ v g i) eQ).trans (congrArg PowerSeries.C (congrArg (fun P => P.δ v g i) he))

end ArtinAllFieldsProofs.ArcExistence

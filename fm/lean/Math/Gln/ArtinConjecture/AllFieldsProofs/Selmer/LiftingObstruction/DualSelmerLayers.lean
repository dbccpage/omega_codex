import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.QuotientLayers
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.ZeroRing
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.FiniteLayers
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerCondition.InductiveStep
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.SolutionMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem dual_layer {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) :
    ∃ u : U c S ⧸ RingHom.ker f, u ≠ 0 ∧ ∀ N : ℕ,
      DualSelmerCondition S ((Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))).map (Ideal.Quotient.mk (Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal (U c S)) ^ N))) S₀.1
        (Ideal.Quotient.mk _ u) := by
  classical
  have hfl : IsLocalHom f := hf.loc
  have hfin : Finite (U c S ⧸ maximalIdeal (U c S)) := by
    have hkill : ∀ a ∈ maximalIdeal L, ((Ideal.Quotient.mk (maximalIdeal (U c S))).comp (algebraMap L (U c S))) a = 0 := by
      intro a ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      haveI := isLocalHom_algebraMap L c S
      exact (mem_maximalIdeal a).mp ha (isUnit_of_map_unit (algebraMap L (U c S)) a hu)
    have hsurj : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (U c S))).comp (algebraMap L (U c S))) := by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ser.const L s, ?_⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq]
      have hmk : IsLocalHom (Ideal.Quotient.mk (solIdeal c S)) :=
        Function.Surjective.isLocalHom (Ideal.Quotient.mk (solIdeal c S)) Ideal.Quotient.mk_surjective
      have h1 := Ser.sub_const_mem_max (O := L) (σ := SolutionCoordinate D.K n) s
      have h2 : Ideal.Quotient.mk (solIdeal c S) (s - algebraMap L (Ser L (SolutionCoordinate D.K n)) (Ser.const L s)) ∈
          maximalIdeal (U c S) := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (mem_maximalIdeal _).mp h1 (isUnit_of_map_unit _ _ hu)
      have h3 := neg_mem h2
      rw [map_sub, neg_sub] at h3
      exact h3
    haveI : Finite (L ⧸ maximalIdeal L) := L.fin
    exact Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (maximalIdeal L) hkill hsurj)
  haveI : Nontrivial (U c S ⧸ RingHom.ker f) := ArtinAllFieldsProofs.DualSelmerFiniteLayers.quot_nontrivial f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_ne_zero, fun N => ?_⟩
    intro z _ _ hsc _ _
    refine ⟨0, fun g M => ?_⟩
    have hM : M = M 0 0 • (1 : Mat 0 _) := by
      ext i j
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      simp
    rw [map_one, one_smul, hM, hsc]
    simp
  have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨g, hgΓ, hg1⟩ := hy.onto (Matrix.single 0 ⟨1, by omega⟩ 1) (Matrix.trace_single_eq_of_ne _ _ _ h01)
  have hgK : g ∈ D.K.G := by
    refine D.mem_K g (Subgroup.mem_inf.mp hgΓ).1 ?_
    have he : eps p g = 1 := (Subgroup.mem_inf.mp hgΓ).2
    rw [he]; simp
  have hgk : g ∈ D.k := ⟨D.K_le_F hgK, D.K.le hgK⟩
  set T := y g 0 ⟨1, by omega⟩ with hT
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    have h := hy.toIsPar.res g hgk 0 ⟨1, by omega⟩
    rw [Matrix.sub_apply, Matrix.one_apply_ne h01, sub_zero, PowerSeries.isUnit_iff_constantCoeff] at h
    by_contra h'
    exact h (Ne.isUnit h')
  have hT1 : PowerSeries.coeff 1 T = 1 := by
    have := congrFun (congrFun hg1 0) ⟨1, by omega⟩
    simpa [Matrix.map_apply] using this
  have hfx : ∀ (h : D.K.G) i k, f ((uSol c S).x h i k) =
      PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (y ↑h i k) := by
    intro h i k
    have := congrFun (congrFun (hf.x h) i) k
    simpa [yb, Matrix.map_apply] using this
  have H := ArtinAllFieldsProofs.DualSelmerFiniteLayers.exists_preimage f T hT0 hT1 _ (hfx ⟨g, hgK⟩ 0 ⟨1, by omega⟩)
  obtain ⟨J, hJ⟩ := ArtinAllFieldsProofs.DualSelmerFiniteLayers.exists_J f H
  obtain ⟨aX, haX⟩ := H PowerSeries.X
  have haX' : f aX = PowerSeries.X := by rw [haX, PowerSeries.map_X]
  obtain ⟨m, hm⟩ := ArtinAllFieldsProofs.DualSelmerFiniteLayers.good_dualSelmerCondition hg
  refine ⟨J PowerSeries.X ^ m, ?_, fun N => ?_⟩
  · intro h
    have := congrArg (RingHom.kerLift f) h
    rw [map_pow, hJ _ aX haX, RingHom.kerLift_mk, haX', map_zero] at this
    exact pow_ne_zero m PowerSeries.X_ne_zero this
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hs : Subsingleton ((U c S ⧸ RingHom.ker f) ⧸
        Ideal.map (Ideal.Quotient.mk (RingHom.ker f)) (maximalIdeal (U c S)) ^ 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.one_eq_top]
    exact ArtinAllFieldsProofs.DualSelmerFiniteLayers.dualSelmerCondition_subsingleton _ _ _ _
  exact ArtinAllFieldsProofs.DualSelmerFiniteLayers.layer_dualSelmerCondition f J hJ aX haX' (uSol c S) hfx m hm N hN

end ArtinAllFieldsProofs.SquareZeroLiftDefects

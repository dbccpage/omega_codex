import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.LimitDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Density.KatzOperatorLinearity
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Cancellation.FiniteModuleAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.StableTowers
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

namespace RigidityDensity
open HomologicalComplex

theorem acts {Q A B M I : Type} {O : Type*} [CommRing Q] [CommRing A] [CommRing B] [AddCommGroup O] [Module Q O] [AddCommGroup M] [Module A M] {x : Q →+* A} (su : Function.Surjective x)
    (ι : A →+* B) {x'} (eq : x' = ι.comp x) (g : B →+* R) {Y : ArtinAllFields.OperatorCalculus.Cx R} (Ψ : O →ₛₗ[x] M) {op : O → (Y ⟶ Y)} (ex : ∃ L : O →ₛₗ[g.comp x'] Y ⟶ Y, ∀ T, L T = op T) {j}
    (kill : ∀ T, Ψ T = 0 → homologyMap (op T) j = 0) (T : I → O) (y G) (e : Finsupp.linearCombination A (fun c => Ψ (T c)) y = Ψ G) :
    ((y.mapRange ι ι.map_zero).sum fun c a => g a • (homologyMap (op (T c)) j).hom) = (homologyMap (op G) j).hom := by
  subst eq
  obtain ⟨L, h⟩ := ex
  choose σ hσ using su
  let H : (Y ⟶ Y) →ₗ[R] Module.End R (Y.homology j) := ⟨⟨fun f => (homologyMap f j).hom, by simp⟩, by simp [RigidityCancellation.homologyMap_smul₇]⟩
  have : H _ = 0 := congrArg ModuleCat.Hom.hom (kill ((y.sum fun c a => σ a • T c) - G) (by simp [← e, Finsupp.linearCombination_apply, Finsupp.sum, hσ]))
  simp only [← h, map_sub, map_finsuppSum, map_smulₛₗ, sub_eq_zero] at this
  rw [Finsupp.sum_mapRange_index (by simp)]
  simp only [h, RingHom.comp_apply, hσ] at this; exact this

theorem factor (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] (f : OO Λ →+* R) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (x : Sh.StageRingProduct (Sh.TruncatedStageRing Λ) →+* A) (ι : A →+* R), f.comp (Sh.lim Λ) = ι.comp x ∧
      Function.Surjective x ∧ Sh.FactorsThroughGerm x ∧ maximalIdeal Λ ≤ (maximalIdeal A).comap (x.comp (algebraMap Λ _)) :=
  ⟨ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ), inferInstance, inferInstance, inferInstance, Sh.lim Λ, f, rfl, (Sh.Tot.isLim Λ).surj, Sh.factorsThroughGerm_of_isLim (Sh.Tot.isLim Λ), fun a m => by
    change ¬ IsUnit (Sh.lim Λ (Sh.red Λ fun _ => a))
    rw [Sh.lim_red]; exact map_nonunit (algebraMap (ArtinSoluble.UltraRing Λ) (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ))) _ (map_nonunit (algebraMap Λ (ArtinSoluble.UltraRing Λ)) a m)⟩

set_option maxHeartbeats 800000 in
theorem exists_read (𝔱 : ComplexChoices W D) (b) (dp : S.IsDeep) (g : 𝕋 (OO W) D.K n →+* R) (un : IsUnit (p : R)) (I : Type) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (x : Sh.StageRingProduct (Sh.TruncatedStageRing (𝔱.fr n S).Λ) →+* A) (ι : A →+* 𝕋 (OO W) D.K n)
      (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M) (Ψ : (𝔱.fr n S).Ops 𝔱.𝔫 →ₛₗ[x] M), (p : A) ∈ maximalIdeal A ∧
      (∀ T T', (∀ᶠ i in StageUltrafilter₃, T i = T' i) → Ψ T = Ψ T') ∧ ∀ (T : I → _) y G, Finsupp.linearCombination A (fun c => Ψ (T c)) y = Ψ G →
        ((y.mapRange ι ι.map_zero).sum fun c a => g a • onTop b g (T c)) = onTop b g G := by
  obtain ⟨st, a, fin⟩ := AdicMatrixCoefficients.steady 𝔱 n b dp .crit
  rw [Test.tower] at st fin
  obtain ⟨A, _, l, no, x, ι, (eq : (𝔱.fr n S).x = _), su, ae, lo⟩ := factor _ (𝔱.fr n S).ι
  obtain ⟨M, _, _, f, Ψ, c, cont, -, kill⟩ := RigidityCancellation.exists_read fin (InductionComplexes.frame_datum_valid_of_isDeep _ dp) st ae lo su (Sh.top (n + 1) 𝔱.𝔫.K)
  refine ⟨A, _, l, no, x, ι, M, _, _, f, Ψ, ?_, fun _ _ => cont.congr, ?_⟩
  · have := @lo p fun u => ArtinSoluble.PComplete.mem_maximalIdeal p W (by simpa using u.map MvPowerSeries.constantCoeff)
    rwa [Ideal.mem_comap, map_natCast] at this
  obtain ⟨e, c⟩ := InductionComplexes.point (𝔫 := 𝔱.𝔫) (S := S) (x := x) (V := (𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (𝔱.crit n b S)) (g.comp ι) (g.comp (𝔱.fr n S).x) (congrArg g.comp eq)
  have k (T z) := RigidityCancellation.homologyMap_eq_zero_of_rankAt_zero₂ (ArtinAllFields.OperatorCalculus.tens (g.comp ι)) e (c T) (kill T z) (by rw [map_pow, map_natCast, Nat.cast_pow]; exact (un.pow _).pow _)
  have := acts (I := I) su ι eq g Ψ (RigidityCancellation.exists_semilinear_op S (g.comp (𝔱.fr n S).x) ⊥ ((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (𝔱.crit n b S))) k
  delta onTop RankInduction₂.Frame.op RankInduction₂.Frame.cx
  exact this

end RigidityDensity

set_option maxHeartbeats 1000000 in
theorem exists_test (𝔷 : ZetaOperatorFamily 𝔱) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) (g : 𝕋 (OO W) D.K n →+* R) (un : IsUnit (p : R)) (s : Bool) :
    let m (z : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup →₀ 𝕋 (OO W) D.K n) := z.sum fun c a => g a • onTop b g (𝔷.op n S ((none, s), ⟨S, c.1, c.2, 0⟩))
    ∃ z : Chr n S 𝔱 → ℕ → _, (∀ χ k, m (z χ k) = onTop b g (χ.Z 𝔷 s k)) ∧ ∀ (k : Type) [Field k] [CharZero k] (x : 𝕋 (OO W) D.K n →+* k),
      let v (F : _ → k) (z : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup →₀ 𝕋 (OO W) D.K n) := z.sum fun c a => x a * F c
      ∀ Z F, (∀ y, m y = 0 → v Z y = 0 ∧ v F y = 0) →
        (∀ χ, v F (z χ 0) ≠ 0 → v F (z χ 1) ≠ 0 → v F (z χ 0) * v Z (z χ 1) = v F (z χ 1) * v Z (z χ 0)) → LinkedModules.IsRigid S Z F := by
  obtain ⟨A, _, _, _, x, ι, M, _, _, _, Ψ, mp, ae, act⟩ := RigidityDensity.exists_read 𝔱 b dp g un (OpenSubgroup S.LevelClassGroup × S.LevelClassGroup)
  have nil (j) := ((InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil
  obtain ⟨j, L, hL⟩ := RigidityDensity.exists_lin 𝔱.𝔫 nil (𝔱.𝔫.kr 𝔷.𝒪) Ψ (ae _ _) fun _ => fl s
  obtain ⟨z, hz, H⟩ := RigidityDensity.test mp L (fun c => Ψ (𝔷.op n S ((none, s), ⟨S, c.1, c.2, 0⟩))) fun U a => by
    have t := MC.Th.cls_terms 𝔱.𝔫 (Classical.epsilon_spec (MC.ThetaCoefficientIndex.exists_terms (MC.Th.fixedField 𝔱.𝔫) ⟨S, U, a, 0⟩))
    have e : 𝔷.op n S ((none, s), ⟨S, U, a, 0⟩) = fun i => fl s (𝔷.op₀ n S ⟨S, U, a, 0⟩ none i) := by
      simp only [ZetaOperatorFamily.op]; generalize 𝔷.op₀ n S _ none = T; clear hL; cases s <;> rfl
    simp only [e, ZetaOperatorFamily.op₀, true_and]
    exact hL _ (RigidityDensity.terms_ind 𝔱.𝔫 _ U a) (Pat.StageUltrafilter₃.of_forall fun j => t.mono fun m h x => if_congr (h x).symm rfl rfl)
  let f (χ : Chr n S 𝔱) : C(S.LevelClassGroup, ℤ_[p]) := ⟨fun g => χ.χ g, by fun_prop⟩
  refine ⟨fun χ k => (z (RigidityDensity.cyc S ^ k * f χ)).mapRange ι ι.map_zero, fun χ k => act _ _ _ ((hz _).trans ?_), fun k _ _ x Z F rel eq => ?_⟩
  · exact hL _ ((RigidityDensity.terms_cyc 𝔱.𝔫 nil).map₂ (g := f χ) ⟨fun i => Pat.cls_comp (χ.cls i) Units.val, χ.lim⟩ (fun _ a b => a ^ k * b) _
      fun _ _ => by rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, map_mul, map_pow]) (.of_forall fun _ _ => rfl)
  have val (F : _ → k) (y : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup →₀ A) : (y.sum fun c a => x.comp ι a * F c) = (y.mapRange ι ι.map_zero).sum fun c a => x a * F c :=
    (Finsupp.sum_mapRange_index (f := ι) (hf := ι.map_zero) (g := y) (h := fun c a => x a * F c) fun _ => by rw [x.map_zero, zero_mul]).symm
  replace H := H k (x.comp ι) Z F
  simp only [val] at H
  refine H (fun y h => rel _ ((act _ y 0 (h.trans Ψ.map_zero.symm)).trans ?_)) fun a m => ?_
  · rw [← act 0 0 0 (by rw [Ψ.map_zero, map_zero]), Finsupp.mapRange_zero, Finsupp.sum_zero_index]
  obtain ⟨χ, st, e, cls, lim⟩ := RigidityDensity.exists_chr 𝔱.𝔫 nil m
  simpa only [show f ⟨χ, st, cls, lim⟩ = a from ContinuousMap.ext e, pow_zero, pow_one, one_mul] using eq ⟨χ, st, cls, lim⟩

end ArtinAllFields.EF.Rat.CompressionRigidity

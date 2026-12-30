import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace DualCharts
open CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K)

include X in
theorem dvd_pow [Algebra ℤ_[p] R] (x : (Af K)ˣ) (j : ℤ) : (p : R) ∣ (eps p .univ R x ^ j)⁻¹.1 - 1 := by
  have e (u : Rˣ) : (p : R) ∣ u.1 - 1 ↔ u ∈ (Units.map (Ideal.Quotient.mk (.span {(p : R)})).toMonoidHom).ker :=
    (Units.ext_iff.trans (Ideal.Quotient.eq.trans Ideal.mem_span_singleton)).symm
  exact (e _).2 (inv_mem (zpow_mem ((e _).1 (ArtinAllFields.Zeta.RankOneMeasure.dvd_eps X _ x)) j))

theorem inv_zero (B : Sh.Blk N 0 K) (A) : B.Inv X A := fun F a b g t h m => by
  rwa [show X.pos F (a * b) = X.pos F a from funext fun v => X.pos_tri F a fun i j l => by
    rw [h.tri v i j l.le fun k => k.1.2.1.not_gt k.1.2.2, Par.ev_nat, if_neg l.ne']]

def atOne {H : Type} [Group H] [Subsingleton H] (𝔅 : Set (GA K 0 × H × R)) (h : ∀ b ∈ 𝔅, b.2.2 = 1) (ne : 𝔅.Nonempty) (V : Rep.{0} R H) : V ≃ₗ[R] (Sh.ind 𝔅).obj V where
  toFun v := ⟨fun _ => v, fun b m _ => by simp [h b m, Subsingleton.elim b.2.1 1], by simp, .univ, isCompact_univ, fun _ k => (k _ ne.some_mem trivial).elim⟩
  invFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  right_inv f := Subtype.ext (funext fun _ => congrArg f.1 (Subsingleton.elim ..))

theorem test_zero {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (δ : ∀ i : StageIndex₂, Fin 0 → (Af K)ˣ →* (R i.1)ˣ) :
    IsTest p ∅ (fun i => one.obj (ps X ∅ (δ i))) ∧ IsSlope p ∅ (p ^ 0) fun i => one.obj (ps X ∅ (δ i)) := by
  have co : IsCompactOpenSubgroupAt ∅ (⊥ : Subgroup (GA K 0)) := ⟨isCompact_singleton, isOpen_discrete _, fun _ _ => Subsingleton.elim ..⟩
  have e {R : Type} [CommRing R] (V : Rep.{0} R (GA K 0)) : V ≅ (compactInductionFunctor R ∅ ⊥).obj (.trivial R _ V) :=
    Rep.mkIso (.mk (atOne {b : _ × (⊥ : Subgroup (GA K 0)) × R | part (∅ : Set (Pl K)) b.1 = b.2.1.1 ∧ b.2.2 = 1} (fun _ m => m.2) ⟨1, Subsingleton.elim .., rfl⟩ (.trivial R _ V)) fun g => by rw [Subsingleton.elim g 1, map_one, map_one]; rfl)
  have c (i k) : Subsingleton ((one.obj (ps X ∅ (δ i))).X k) ∨ Nonempty ((Fin 1 → R i.1) ≃ₗ[R i.1] (one.obj (ps X ∅ (δ i))).X k) := by
    obtain rfl | ne := eq_or_ne k 0
    · exact .inr ⟨(LinearEquiv.funUnique ..).trans (atOne (psRel X ∅ (δ i)) (fun _ ⟨_, _, e⟩ => by simpa [Side.wt] using e) ⟨1, 1, nofun, by simp [Side.wt]⟩ (.trivial _ Unit (R i.1)))⟩
    · exact .inl (subsingleton_of_forall_eq 0 fun v => congr($((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ps X ∅ (δ i)) k ne).eq_of_src (𝟙 _) 0).hom v))
  refine ⟨⟨⟨0, fun _ => ChartFlagComparison.within_one _⟩, _, _, co, co, fun i k => ⟨.trivial _ _ ((one.obj (ps X ∅ (δ i))).X k), fun _ => .of_forall fun _ => rfl, ?_, fun _ _ _ => ⟨0, by simp⟩, ⟨e _⟩⟩⟩,
    fun k => ⟨_, co, fun b => ⟨1, fun i => ⟨.trivial _ _ ((one.obj (ps X ∅ (δ i))).X k), _, 𝟙 _, .of_forall fun _ => ⟨rfl, rfl⟩, ?_, (e _).hom, (e _).inv, 0, 0, by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]; simp⟩⟩⟩⟩
  all_goals obtain s | ⟨⟨a⟩⟩ := c i k
  exacts [.of_subsingleton _ _, .of_equiv a, ⟨0, 0, 0, LinearMap.ext fun _ => s.elim _ _⟩, ⟨a.symm, a, 0, by ext; simp⟩]

end DualCharts

end ArtinAllFields.EF.BlockStep₂

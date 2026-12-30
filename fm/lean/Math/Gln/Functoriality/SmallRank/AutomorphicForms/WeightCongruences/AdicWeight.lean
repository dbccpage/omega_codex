import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Twisting
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} (F : Frame n B C S) (N : ReducedNormProperties n k B) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
include F N in
theorem tauL {A : UnitaryTraceComparison.Arch n (E := k) B} (a : UnitaryBaseChange.HighestWeightDatum A) (lS : ∀ w : Pl k, (l : 𝓞 k) ∈ w.asIdeal → w ∉ S) :
    ∃ τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ, (∀ γ, τ (jG B C γ) = a.ρ γ) ∧
      (∀ g ∈ TrivialComponentsSubgroup B C {w | (l : 𝓞 k) ∈ w.asIdeal}, τ g = 1) ∧ ∀ x y, Continuous fun g => ι.symm (τ g x y) := by
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (tEmb k).1 l
  let t : A.I → (k →+* Ql l) := fun i => ι.symm.toRingHom.comp (A.φ i)
  have pS : ∀ τ, pl τ ∉ S := fun τ => lS _ ((c4 _).2 ⟨τ, rfl⟩)
  choose X hX using fun i : A.I => sn N (A.φ i)
    (complexMatrixEmbedding (F.ψ _ (pS (t i))) (ι.toRingHom.comp (ext (t i)))) (A.ψ i)
    (fun a => by rw [complexMatrixEmbedding_algebraMap]; exact congrArg _ ((congrArg ι (c2 _ a)).trans (ι.apply_symm_apply _)))
    (A.scal i)
  let Y : A.I → GL (Fin n) (Ql l) := fun i => Matrix.GeneralLinearGroup.map ι.symm.toRingHom (X i)
  have hY : ∀ i, Matrix.GeneralLinearGroup.map ι.toRingHom (Y i) = X i := fun i => by
    ext p q; exact ι.apply_symm_apply _
  let al : A.I → (FiniteAdelicUnitaryGroup₄ B C →* GL (Fin n) (Ql l)) := fun i => (MulAut.conj (Y i)).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.map (ext (t i))).comp (splitPlaceProjection C (F.ψ _ (pS (t i)))))
  refine ⟨piHom fun i => (a.ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i)),
    fun γ => ?_, fun g hg => ?_, fun x y => ?_⟩
  · ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (a.ξ i) ?_) _) _
    change Matrix.GeneralLinearGroup.map ι.toRingHom (Y i * _ * (Y i)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hY, mul_inv_eq_iff_eq_mul]
    exact Units.ext (hX i γ).symm
  · rw [← map_one (piHom fun i => (a.ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (al i)))]
    ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (a.ξ i) ?_) _) _
    simp only [al, MonoidHom.comp_apply, (iw_eq_one_iff_prG_eq_one _).2 (mem_trivialComponentsSubgroup_iff.1 hg _ ((c4 _).2 ⟨_, rfl⟩)), map_one]
  · change Continuous fun g => ι.symm (∏ i, a.ξ i (Matrix.GeneralLinearGroup.map ι.toRingHom (al i g)) (x i) (y i))
    simp only [map_prod]
    refine continuous_finsetProd _ fun i _ => continuous_highestWeightRep_entry ι (a.hw i) _ ?_ _ _
    exact (continuous_const.matrix_mul ((Units.continuous_val.comp (F.facts.continuous_splitMatrixComponent _)).matrix_map (c1 _))).matrix_mul
      continuous_const

include N in
theorem v_inv (u : Pl k) (g : FiniteAdelicUnitaryGroup₄ B C) : Valued.v (reducedNorm₂ n (Ew k u) (prG C u g : LocalAlgebraAt B u)) *
    Valued.v (reducedNorm₂ n (Ew k u) (prG C u g⁻¹ : LocalAlgebraAt B u)) = 1 := by
  rw [← map_mul, ← N.mul, ← Units.val_mul, ← map_mul]; simp [N.one]
include N in
theorem mem_KD_iff {u : Pl k} (hu : u ∈ S) (g : FiniteAdelicUnitaryGroup₄ B C) : g ∈ LocalReducedNormUnitSet B n C u ↔ g ∈ F.K ⊓ LocalUnitarySubgroup₂ B C u := by
  have c := v_inv N u g
  refine ⟨fun ⟨h1, h2⟩ => ⟨(F.facts.mem_K _).2 fun w => ?_, h1⟩, fun h => ⟨h.2, ?_⟩⟩
  · by_cases a : w = u
    · subst a; exact (F.O_div _ hu _).2 h2.le
    by_cases b : w = conjPlace k u
    · subst b
      rw [h2, one_mul] at c
      have := F.stab u _ ((F.O_div _ hu (prG C u g⁻¹ : LocalAlgebraAt B u)).2 c.le)
      have e : dag B (adc C) ((g⁻¹ : FiniteAdelicUnitaryGroup₄ B C).1 : Ad k ⊗[k] B) = g.1 := by
        have := (g⁻¹).2
        exact Units.mul_inv_eq_one.1 this
      exact (congrArg (fun z => pr B (conjPlace k u) z ∈ F.O _) e).mp this
    · rw [mem_Gv'.1 h1 w a b]; exact one_mem _
  · have a := (F.O_div u hu _).1 ((F.facts.mem_K _).1 h.1 u)
    have b := (F.O_div u hu _).1 ((F.facts.mem_K _).1 (inv_mem h.1) u)
    exact le_antisymm a (by
      by_contra! h
      exact (mul_lt_one_of_lt_of_le h b).ne c)
include N in
theorem level_inf_localSubgroup_normal {u : Pl k} (hu : u ∈ S) : (F.K ⊓ LocalUnitarySubgroup₂ B C u).Normal := ⟨fun g hg x => by
  rw [← mem_KD_iff F N hu] at hg ⊢
  refine ⟨mem_Gv'.2 fun w a b => by simp [mem_Gv'.1 hg.1 w a b], ?_⟩
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, N.mul, N.mul, map_mul, map_mul, hg.2, mul_one, v_inv N]⟩
include F in
theorem fc (hn : 0 < n) (J : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (h : IsOpen (J : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ k ∈ J, x = γ * a * k := by
  obtain ⟨e, -⟩ := F.cmp
  have : Nonempty (Fin (n ^ 2)) := ⟨⟨0, by positivity⟩⟩
  exact cls_fin e C _ h
theorem fixall {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Γ V} {π : Submodule ℂ V}
    (h : DefiniteUnitaryGroup.Irr ρ π) (J : Subgroup Γ) (hJ : J.Normal) {u} (hu : u ∈ π) (u0 : u ≠ 0) (hf : ∀ g ∈ J, ρ g u = u) :
    ∀ x ∈ π, ∀ g ∈ J, ρ g x = x := by
  rcases h.2.2 (π ⊓ Iso' ρ J 1) inf_le_left (fun g x hx => ⟨h.2.1 g x hx.1, mem_iso1.2 fun a ha => by
    conv_rhs => rw [← mem_iso1.1 hx.2 _ (hJ.conj_mem' a ha g)]
    simp [← Module.End.mul_apply, ← map_mul, mul_assoc]⟩) with e | e
  · exact absurd ((Submodule.eq_bot_iff _).1 e u ⟨hu, mem_iso1.2 hf⟩) u0
  · exact fun x hx => mem_iso1.1 (e.ge hx).2
theorem not_mem_of_split (D : Datum B n C S) (hn : 1 < n) {w : Pl k} (ψ : Spl B n w) : w ∉ S := fun h => by
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp
  have := (D.div w h (ψ.symm (Matrix.single ⟨0, by omega⟩ ⟨1, hn⟩ 1)) fun e => by
    have := congrFun (congrFun ((map_eq_zero_iff _ ψ.symm.injective).1 e) ⟨0, by omega⟩) ⟨1, hn⟩
    simp at this).map ψ
  rw [AlgEquiv.apply_symm_apply] at this
  haveI i0 : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h2 := (this.mul this).ne_zero
  exact h2 (Matrix.single_mul_single_of_ne _ _ _ _ h0.symm _)
theorem mem_Kw_iff₂ {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w) (g : FiniteAdelicUnitaryGroup₄ B C) :
    g ∈ Kw C (F.ψ w hw) ↔ g ∈ F.K ⊓ LocalUnitarySubgroup₂ B C w := by
  obtain ⟨j, h1, h2, h3⟩ := F.exists_j hc (F.ψ w hw) (F.O_spl w hw)
  refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h1.ge h.1
    have := h.2
    rw [h2, ← LocalHeckeLift.mem_kos, LocalHeckeLift.kos_eq] at this
    exact (h3 x).2 this
  · obtain ⟨x, rfl⟩ := h1.ge h.2
    rw [h2, ← LocalHeckeLift.mem_kos, LocalHeckeLift.kos_eq]
    exact (h3 x).1 h.1
end UnitarySimilitudeShimura.Cl

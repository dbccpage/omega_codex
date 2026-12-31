import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
open NumberField Matrix Filter RamanujanSelberg LocalCorrespondence CharactersWithLocalConditions
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.R
namespace ArithmeticFrobeniusContragredient
variable {F : Type} [Field F] [NumberField F]
theorem weil {x : LF} (M : LocalFieldModel x) (p : WeilDeligneTheory.Pt) (h : M.pt = p) (c : p.K ≃+* x.K) (hc : h ▸ M.c = c) (g : G)
    (hg : g ∈ Gal p.k) (hf : ∀ z : Zb, g • z - z ^ x.q ∈ p.P) :
    (∀ a : p.k, M.ι a = algebraMap x.K x.Kb (c (algebraMap p.k p.K a))) ∧
      ∃ w : x.W, LF.deg w = -1 ∧ ∀ z, M.ι (g⁻¹ z) = w.1.1 (M.ι z) := by
  subst h
  subst hc
  have := M.pt.fd
  have := M.pt.max
  have fr : IsFrob M.pt.k M.pt.P g := ⟨hg, fun z => by
    have e : Nat.card (𝓞 M.pt.k ⧸ M.pt.P.under (𝓞 M.pt.k)) = x.q := M.q
    rw [e]; exact hf z⟩
  have hW := WeilDeligneTheory.mem_weilGroup_of_isFrob fr
  refine ⟨M.alg, M.θ.symm ⟨g⁻¹, inv_mem hW⟩, ?_, fun z => ?_⟩
  · rw [← M.deg, M.θ.apply_symm_apply]
    change WeilDeligneTheory.deg _ _ g⁻¹ = _
    rw [WeilDeligneTheory.deg_inv hW, WeilDeligneTheory.deg_frob fr]
  · rw [← M.eq, M.θ.apply_symm_apply]
theorem emb (v : Pl F) (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) : ∃ ι : AlgebraicClosure F →+* (lf v).Kb,
    (∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) ∧ ∃ w : (lf v).W, LF.deg w = -1 ∧
      ∀ z, ι ((Φ.σ : Gal(AlgebraicClosure F/F))⁻¹ z) = w.1.1 (ι z) := by
  obtain ⟨k, j, s, hs⟩ := AlgebraicClosureModel.ex_model F
  have fd : FiniteDimensional ℚ k :=
    Module.Finite.equiv (AlgEquiv.ofRingEquiv (R := ℚ) (f := s) (by simp)).toLinearEquiv
  have : NumberField k := { to_finiteDimensional := fd }
  have := Φ.prime
  have := Φ.lies
  have := v.isMaximal
  have hm : Φ.P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Φ.P v.asIdeal
  let T := AlgebraicClosureModel.T j
  let P : Ideal Zb := Φ.P.comap T.symm
  have hP : ∀ y, T y ∈ P ↔ y ∈ Φ.P := fun y => by simp [P]
  have hov : P.under (𝓞 k) = (AutomorphicRepresentationsGL.plE s.symm v).asIdeal := by
    ext a
    obtain ⟨b, rfl⟩ := (RingOfIntegers.mapRingEquiv s).surjective a
    rw [Ideal.under, Ideal.mem_comap]
    refine Iff.trans ?_ ((AutomorphicRepresentationsGL.over_placeTransport s.symm v).symm b)
    have e := AlgebraicClosureModel.T_alg j s hs b
    refine Iff.trans (iff_of_eq (congrArg (· ∈ P) e.symm)) ?_
    rw [hP, Φ.lies.over]
    rfl
  let p : WeilDeligneTheory.Pt := ⟨k, fd, AutomorphicRepresentationsGL.plE s.symm v, P, Ideal.comap_isMaximal_of_equiv _, hov⟩
  obtain ⟨M, h, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (lf v) p (AutomorphicRepresentationsGL.completionTransportEquiv s.symm v)
    ⟨AutomorphicRepresentationsGL.norm_completionTransportEquiv v, (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s.symm v)).symm⟩
  obtain ⟨g, hg⟩ := AlgebraicClosureModel.Φ_surj j s hs Φ.σ
  obtain ⟨h1, w, hw, h2⟩ := weil M p h _ hc g.1 g.2 fun z => by
    obtain ⟨y, rfl⟩ := T.surjective z
    have := (hP _).2 (Φ.frob y)
    rw [map_sub, map_pow, ← hg, AlgebraicClosureModel.T_smul] at this
    exact this
  refine ⟨M.ι.comp j.toRingHom, fun a => ?_, w, hw, fun z => ?_⟩
  · change M.ι (j _) = _
    rw [← hs]
    refine (h1 (s a)).trans (congrArg _ ?_)
    refine (AutomorphicRepresentationsGL.completionTransportEquiv_toV v (s a)).trans ?_
    rw [s.symm_apply_apply]
    rfl
  · change M.ι (j _) = w.1.1 (M.ι (j z))
    rw [← hg, ← map_inv, AlgebraicClosureModel.Φ_app]
    exact h2 _
theorem conj {n : ℕ} (X : GL (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * X.val = X.val * B) :
    A.charpoly = B.charpoly := by
  have e : A = X.val * (B * (X⁻¹).val) := by
    rw [← mul_assoc, ← h, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.charpoly_mul_comm, mul_assoc, Units.inv_mul, mul_one]
end ArithmeticFrobeniusContragredient
theorem contragredient_arithmetic_frobenius : ContragredientArithFrobenius := by
  intro F _ _ n φ ρ ρ' a hc hd hG hE
  refine ⟨?_, ?_⟩
  · refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · have e : Units.val ∘ ρ' = fun g => (ρ g⁻¹).valᵀ := funext hd
      rw [e]
      exact (Units.continuous_val.comp (hc.comp continuous_inv)).matrix_transpose
    · have e : (fun g => ((ρ' g)⁻¹).val) = fun g => (ρ g).valᵀ := funext fun g => by
        rw [← map_inv, hd, inv_inv]
      rw [e]
      exact (Units.continuous_val.comp hc).matrix_transpose
  · filter_upwards [hE] with v hv Φ
    obtain ⟨ι, hι, w, hw, e⟩ := ArithmeticFrobeniusContragredient.emb v Φ
    obtain ⟨-, X, hX⟩ := hG.1 v ι hι
    rw [← hv.2 w hw, ArithmeticFrobeniusContragredient.conj X _ _ (hX w _ e), hd, Matrix.charpoly_transpose]
end TransferCuspidality.R
end

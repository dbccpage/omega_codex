import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.Statements.AutomorphicForms.SatakeFamilies.Basic
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SolubleGaloisOperations

theorem trace_reindex₂ {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

def kroneckerMatrixHom {G : Type} [Group G] {N N' : ℕ} (ρ : G →* GL (Fin N) ℂ) (ρ' : G →* GL (Fin N') ℂ) :
    G →* Matrix (Fin N × Fin N') (Fin N × Fin N') ℂ where
  toFun g := Matrix.kronecker (ρ g).val (ρ' g).val
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_kronecker_mul]

def kroneckerRepresentation {G : Type} [Group G] {N N' : ℕ} (ρ : G →* GL (Fin N) ℂ) (ρ' : G →* GL (Fin N') ℂ) :
    G →* GL (Fin (N * N')) ℂ :=
  (Units.map (((Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toRingEquiv.toMonoidHom).comp (kroneckerMatrixHom ρ ρ'))).comp
    (toUnits : G ≃* Gˣ).toMonoidHom

theorem trc_kronR_eq_mul {G : Type} [Group G] {N N' : ℕ} (ρ : G →* GL (Fin N) ℂ) (ρ' : G →* GL (Fin N') ℂ) (g : G) :
    trc (kroneckerRepresentation ρ ρ') g = trc ρ g * trc ρ' g := by
  have h : (kroneckerRepresentation ρ ρ' g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kronecker (ρ g).val (ρ' g).val) := rfl
  simp only [trc, h, trace_reindex₂]
  exact Matrix.trace_kronecker _ _

end TransferCuspidality.SolubleGaloisOperations
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SolubleGaloisOperations

theorem galoisSoluble_sing_of_finiteOrder (hR : FiniteOrderCharacterIsGalois) (F : Type) [Field F] [NumberField F] (c : Pl F → ℂ) (hc : IsUnitaryHeckeCharacter₂ c)
    (hf : FinOrd (sing c)) : GalSol (sing c) := by
  obtain ⟨L, i1, i2, i3, χ, hab, hm⟩ := hR F c hc hf
  let ρ : Gal(L/F) →* GL (Fin 1) ℂ := (Units.map (Matrix.scalar (Fin 1) : ℂ →+* _).toMonoidHom).comp χ
  have ht : trc ρ = fun g => (χ g : ℂ) := by
    funext g
    simp [trc, ρ, Matrix.trace]
  refine ⟨L, i1, i2, i3, 1, ρ, hab.toIsGalois, ?_, ?_⟩
  · exact Group.isSolvable_of_comm (fun a b => hab.toIsMulCommutative.is_comm.comm a b)
  · rw [ht]; exact hm

theorem galoisSoluble_of_iso (h0 : ClassFunctionMatching) (F : Type) [Field F] [NumberField F] (a b : Fam F) (hab : Iso a b)
    (ha : GalSol a) : GalSol b := by
  obtain ⟨L, i1, i2, i3, N, ρ, hL, hs, hm⟩ := ha
  exact ⟨L, i1, i2, i3, N, ρ, hL, hs, ((h0 F L hL).uniq _ a b hm).2 hab⟩

theorem exists_solvable_rep_of_galoisSoluble_two (h0 : ClassFunctionMatching) (hF : FiniteLevelGaloisComparison) (F : Type) [Field F] [NumberField F] (α β : Pl F → ℂ)
    (h : GalSol (two α β)) :
    ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) ∧ Group.IsSolvable ρ.range := by
  obtain ⟨L, i1, i2, i3, N, ρ0, hL, hs, hm⟩ := h
  have hd := ((h0 F L hL).du N ρ0 _ hm).2.1
  have hN : N = 2 := by
    by_contra hne
    apply (TransferCuspidality.all_elementary_family_identities F).inf
    filter_upwards [hd] with v hv
    apply hne
    rw [← hv]; simp [two]
  subst hN
  let e : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure F) := e.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  let ρ := ρ0.comp (AlgEquiv.restrictNormalHom L : Gal(AlgebraicClosure F/F) →* Gal(L/F))
  obtain ⟨_, hr, hg⟩ := (hF F 2).2 L ρ ρ0 (fun g => rfl)
  refine ⟨ρ, (hg _).2 hm, ?_⟩
  rw [hr]
  exact Group.isSolvable_of_surjective ρ0.rangeRestrict_surjective

theorem aiL (h1 : MatchingFunctoriality) (hI : InducedRepresentationExists) (hS : SolubleTowerClosure) (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] (hK : IsGalois F K) (hKs : Group.IsSolvable Gal(K/F)) (b : Fam K)
    (hb : GalSol b) : GalSol (automorphicInductionSatake F b) := by
  obtain ⟨L, i1, i2, i3, N, ρ, hL, hs, hm⟩ := hb
  obtain ⟨M, j1, j2, j3, j4, j5, j6, j7, hM, hMs⟩ := hS F K hK hKs L hL hs
  have hKM : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  let ρ1 : Gal(M/K) →* GL (Fin N) ℂ := ρ.comp (AlgEquiv.restrictNormalHom L)
  have hm1 : MatchesFrobeniusPowers (trc ρ1) b := ((h1 K L M hKM).2.2.1 (trc ρ) b).1 hm
  have hcl : ∀ x g, trc ρ1 (x * g * x⁻¹) = trc ρ1 g := by
    intro x g
    simp only [trc, map_mul, map_inv, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  have hm2 := (h1 F K M hM).2.1 (trc ρ1) b hcl hm1
  obtain ⟨ρ', hρ'⟩ := hI Gal(M/F) Gal(M/K) (AlgEquiv.restrictScalarsHom F) N ρ1
    (AlgEquiv.restrictScalarsHom_injective F)
  refine ⟨M, j1, j2, j3, _, ρ', hM, hMs, ?_⟩
  convert hm2 using 1
  funext g
  rw [hρ', IsGalois.card_aut_eq_finrank]
  rfl

end TransferCuspidality.SolubleGaloisOperations
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SolubleGaloisOperations

theorem solubleGaloisType_tensor (h0 : ClassFunctionMatching) (h1 : MatchingFunctoriality) (F : Type) [Field F] [NumberField F] (a b : Fam F)
    (ha : GalSol a) (hb : GalSol b) : GalSol (tensorSatake a b) := by
  obtain ⟨L, i1, i2, i3, N, ρ, hL, hsL, hma⟩ := ha
  obtain ⟨L', k1, k2, k3, N', ρ', hL', hsL', hmb⟩ := hb
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F L
  obtain ⟨q, hqs, hq⟩ := IsGalois.is_separable_splitting_field F L'
  have hpq : p * q ≠ 0 := mul_ne_zero hps.ne_zero hqs.ne_zero
  let M := (p * q).SplittingField
  have : NumberField M := NumberField.of_module_finite F M
  have : Normal F M := Normal.of_isSplittingField (p * q)
  have hM : IsGalois F M := IsGalois.mk
  have hsp : Splits ((p * q).map (algebraMap F M)) := SplittingField.splits (p * q)
  have hmap0 : (p * q).map (algebraMap F M) ≠ 0 := Polynomial.map_ne_zero hpq
  have hpM : Splits (p.map (algebraMap F M)) :=
    hsp.of_dvd hmap0 (by rw [Polynomial.map_mul]; exact dvd_mul_right _ _)
  have hqM : Splits (q.map (algebraMap F M)) :=
    hsp.of_dvd hmap0 (by rw [Polynomial.map_mul]; exact dvd_mul_left _ _)
  let e : L →ₐ[F] M := IsSplittingField.lift L p hpM
  let e' : L' →ₐ[F] M := IsSplittingField.lift L' q hqM
  let : Algebra L M := e.toRingHom.toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  let : Algebra L' M := e'.toRingHom.toAlgebra
  have : IsScalarTower F L' M := IsScalarTower.of_algebraMap_eq (fun x => (e'.commutes x).symm)
  have ha' := ((h1 F L M hM).2.2.1 (trc ρ) a).1 hma
  have hb' := ((h1 F L' M hM).2.2.1 (trc ρ') b).1 hmb
  have hmul := (h0 F M hM).mul _ _ _ _ ha' hb'
  let r1 : Gal(M/F) →* GL (Fin N) ℂ := ρ.comp (AlgEquiv.restrictNormalHom L)
  let r2 : Gal(M/F) →* GL (Fin N') ℂ := ρ'.comp (AlgEquiv.restrictNormalHom L')
  refine ⟨M, inferInstance, inferInstance, inferInstance, N * N', kroneckerRepresentation r1 r2, hM, ?_, ?_⟩
  · have h1s : Group.IsSolvable p.Gal := Group.isSolvable_of_surjective
      (f := (AlgEquiv.autCongr (IsSplittingField.algEquiv L p)).toMonoidHom)
      (AlgEquiv.autCongr (IsSplittingField.algEquiv L p)).surjective
    have h2s : Group.IsSolvable q.Gal := Group.isSolvable_of_surjective
      (f := (AlgEquiv.autCongr (IsSplittingField.algEquiv L' q)).toMonoidHom)
      (AlgEquiv.autCongr (IsSplittingField.algEquiv L' q)).surjective
    exact gal_mul_isSolvable h1s h2s
  · have ht : trc (kroneckerRepresentation r1 r2) = (fun g : Gal(M/F) => trc ρ (g.restrictNormal L)) *
        (fun g : Gal(M/F) => trc ρ' (g.restrictNormal L')) := by
      funext g
      rw [trc_kronR_eq_mul]
      rfl
    rw [ht]
    exact hmul

end TransferCuspidality.SolubleGaloisOperations
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality

theorem solubleGaloisTypeClosure_of_matching : ClassFunctionMatching → MatchingFunctoriality → FiniteOrderCharacterIsGalois → FiniteLevelGaloisComparison → InducedRepresentationExists → SolubleTowerClosure → SolubleGaloisTypeClosure := by
  intro h0 h1 hR hF hI hS
  refine ⟨fun F _ _ => ⟨?_, ?_, ?_, ?_⟩, fun F K _ _ _ _ _ => ?_⟩
  · exact fun c hc hf => SolubleGaloisOperations.galoisSoluble_sing_of_finiteOrder hR F c hc hf
  · exact fun a b ha hb => SolubleGaloisOperations.solubleGaloisType_tensor h0 h1 F a b ha hb
  · exact fun a b hab ha => SolubleGaloisOperations.galoisSoluble_of_iso h0 F a b hab ha
  · exact fun α β h => SolubleGaloisOperations.exists_solvable_rep_of_galoisSoluble_two h0 hF F α β h
  · exact fun hK hKs b hb => SolubleGaloisOperations.aiL h1 hI hS F K hK hKs b hb

end TransferCuspidality

end
end

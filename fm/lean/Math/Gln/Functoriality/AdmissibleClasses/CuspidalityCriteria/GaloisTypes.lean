import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.FiniteOrder
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.InductionMatching
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (CuspidalityInputs ClassFunctionMatching MatchingFunctoriality Ext ad two tensorSatake IsTemperedAutomorphic IsDihedral₂ homPoleOrder triv IsTetrahedral Iso IsOctahedral IsQuasiIcosahedral OfGal projCard MatchesFrobeniusPowers trc IsCuspidalFamily)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.DihedralMatrixCriterion
export _root_.TransferCuspidality.DihedralMatrixCriterion (exists_abelian_index_two_of_dihedral sumOne Irr toEps dihedral_of_character_fixes_trace)
end AdmissibleClasses.P.CuspidalityCriteria₃.DihedralMatrixCriterion
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
def CompositeAdmissible₂ : Prop := Ext fun F K _ _ _ _ _ => SO.Admissible K → ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M),
  i.fieldRange ⊔ j.fieldRange = ⊤ → SO.Admissible M
def PolyhedralTypeCriteria : Prop := GL2 fun _ _ _ _ α β => let A := ad (two α β); let A2 := tensorSatake A A; let A3 := tensorSatake A2 A; let A4 := tensorSatake A3 A
  IsTemperedAutomorphic A ∧ (¬ IsDihedral₂ α β → homPoleOrder triv A = 0 ∧ homPoleOrder triv A2 = 1) ∧
  (IsTetrahedral α β → Iso A3 (A2 + A2 + (A + A + A))) ∧
  (IsOctahedral α β → Iso (A4 + (A + A + A)) (A3 + A3 + A3 + A2) ∧ homPoleOrder triv A3 = 1) ∧
  (IsQuasiIcosahedral α β → Iso (tensorSatake A4 A + (A2 + A2 + A2 + A2 + A2 + (A + A + A))) (A4 + A4 + A4 + (A3 + A3)) ∧ homPoleOrder triv A4 = 3)
def GaloisDihedralCriterion : Prop := GL2 fun F _ _ _ α β => ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) →
  (IsDihedral₂ α β ↔ ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
def GalOrd : Prop := GL2 fun F _ _ _ α β => ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) →
  (IsTetrahedral α β → projCard ρ = 12) ∧ (IsOctahedral α β → projCard ρ = 24) ∧ (IsQuasiIcosahedral α β → projCard ρ = 60)
end CuspidalityCriteria₃
end
end
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
theorem galDih : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.MatchingFunctoriality → TransferCuspidality.FiniteGaloisCharacterReciprocity → TransferCuspidality.FiniteOrderCharacterIsGalois → TransferCuspidality.ArtinGaloisTypePairing → TransferCuspidality.FiniteGroupCharacterTheory₂ → TransferCuspidality.ChebotarevFamilyDeterminesCharacter → TransferCuspidality.FiniteLevelGaloisComparison →
    CuspidalityCriteria₃.GaloisDihedralCriterion := by
  intro K h0 h1 hRF hRC hQ hC hCh hL F _ _ hAdm f α β hf ρ hρ
  obtain ⟨L, hNF, hG, ρ', hρρ'⟩ := (hL F 2).1 ρ hρ.1
  obtain ⟨-, hrange, hof⟩ := (hL F 2).2 L ρ ρ' hρρ'
  have hm : MatchesFrobeniusPowers (trc ρ') (two α β) := (hof _).1 hρ
  have hcu : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  rw [hrange]
  constructor
  · intro hD
    exact DihedralMatrixCriterion.exists_abelian_index_two_of_dihedral K h0 h1 hRC hQ hC hCh F L hG ρ' α β hm hcu hD
  · rintro ⟨H, hH, hc⟩
    let _ : Fintype Gal(L/F) := Fintype.ofFinite _
    have hs := DihedralMatrixCriterion.sumOne K hQ F L hG ρ' _ hm hcu
    have hI : DihedralMatrixCriterion.Irr ρ' := ((hC Gal(L/F) 2 ρ' ρ').1.2 hs).1
    obtain ⟨ε, hne, he⟩ := DihedralMatrixCriterion.toEps ρ' hI H hH hc
    exact DihedralMatrixCriterion.dihedral_of_character_fixes_trace K h0 hRF hCh F L hG ρ' α β hm ε hne he
theorem galType : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.FiniteLevelGaloisComparison → CuspidalityCriteria₃.SymCrit → CuspidalityCriteria₃.GaloisDihedralCriterion → CuspidalityCriteria₃.GalOrd → CuspidalityCriteria₃.GalType := by
  intro K h0 hL hS hGD hGO F _ _ hAdm f α β hf ρ hρ
  have hD := hGD F hAdm f α β hf ρ hρ
  have hO := hGO F hAdm f α β hf ρ hρ
  have hty : IsDihedral₂ α β ∨ IsTetrahedral α β ∨ IsOctahedral α β ∨ IsQuasiIcosahedral α β := by
    obtain ⟨L, hNF, hG, ρ', hρρ'⟩ := (hL F 2).1 ρ hρ.1
    obtain ⟨-, -, hof⟩ := (hL F 2).2 L ρ ρ' hρρ'
    have hm : MatchesFrobeniusPowers (trc ρ') (two α β) := (hof _).1 hρ
    obtain ⟨N, hN, hfin⟩ := ((h0 F L hG).du 2 ρ' _ hm).2.2
    have hB : Bounded f := ⟨N, hN, by
      filter_upwards [hfin, hf] with v hv hv'
      refine ⟨α v, β v, hv', ?_⟩
      rw [hv (α v) (by simp [two]), hv (β v) (by simp [two])]⟩
    have hSC := hS F hAdm f α β hf
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨n1, n2, n3, n4⟩ := hno
    apply (hSC.2.2.2.1.mp ?_).2 hB
    intro k
    exact ((hSC.1 k).2.1).2 ⟨fun h => absurd h n1, fun h => absurd h n2, fun h => absurd h n3,
      fun h => absurd h n4⟩
  refine ⟨hD, fun hnd => ⟨⟨hO.1, fun h12 => ?_⟩, ⟨hO.2.1, fun h24 => ?_⟩, ⟨hO.2.2, fun h60 => ?_⟩⟩, hty⟩
  · rcases hty with h | h | h | h
    · exact absurd h hnd
    · exact h
    · have := hO.2.1 h; omega
    · have := hO.2.2 h; omega
  · rcases hty with h | h | h | h
    · exact absurd h hnd
    · have := hO.1 h; omega
    · exact h
    · have := hO.2.2 h; omega
  · rcases hty with h | h | h | h
    · exact absurd h hnd
    · have := hO.1 h; omega
    · have := hO.2.1 h; omega
    · exact h
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (Based Model CuspidalityInputs MOD BasedRingDictionaryHolds BasedRingBasicLemmas TensorGL2GL2EqualAdjoint Rank)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
open _root_.TransferCuspidality.RamakrishnanTwistCriterion in
open _root_.TransferCuspidality.LowRankTensorCuspidality in
theorem adTwist : CuspidalityInputs → AdmissibleTransfers₂ → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TensorGL2GL2EqualAdjoint → AdTwist := by
  intro K T Mo Di K0 H F _ _ hF f f' a a' pf pf' n2 n2'
  obtain ⟨R, _, ⟨M⟩⟩ := Mo F (T.1 F hF)
  have E : Env M := ⟨K, T.1 F hF, Di F (T.1 F hF) R M, K0 R M.B⟩
  have ra : Rank a 2 := n2 ▸ (K.dec F).rankP f a pf
  have ra' : Rank a' 2 := n2' ▸ (K.dec F).rankP f' a' pf'
  refine ⟨fwd E H ⟨f, pf⟩ ⟨f', pf'⟩ ra ra', ?_⟩
  rintro ⟨c, hc, e⟩
  have nz : ∀ᶠ v in cofinite, c v ≠ 0 :=
    ((K.ops F).2.2 _ hc).2.2.2.mono fun v h hv => h.1 (by simp [hv])
  exact (K.l0 F).symm _ _ ((K.l0 F).trans _ _ _ ((K.l0 F).adI _ _ e) (ad_tw nz))
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (CuspidalityInputs MOD BasedRingDictionaryHolds BasedRingBasicLemmas TowerClebschGordanLaws Core TransfersOverField BasedRingDictionary IsCuspidalFamily two IsTemperedAutomorphic sym IsUnitaryHeckeCharacter₂ ad sing tensorSatake triv Fam homPoleOrder IsDihedral₂)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
open _root_.TransferCuspidality.ENatExtensionality
open _root_.TransferCuspidality.BasedRingAdjointPolynomial
theorem poly : CuspidalityInputs → AdmissibleTransfers₂ → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TowerClebschGordanLaws → Core → SymM → PolyhedralTypeCriteria := by
  intro hk htr hm hd k0 k1 hcore hsym F _ _ adm f α β hf
  have tr : TransfersOverField F := htr.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := hm F tr
  have D : BasedRingDictionary M := hd F tr R M
  have hcu : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have L : M.B.Lem := k0 R M.B
  have TL := k1 R M.B L _ _ _ tow
  have hts : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  obtain ⟨m, c1, -, -, -, -, -, -, d3, d4, d6, -⟩ := hcore R M.B _ _ _ tow
  obtain ⟨m', s1, -, s3, sDih, sTet, sOct, sIco, -⟩ := hsym F adm f α β hf
  have hmm : m = m' := enat_eq fun k => (c1 k).symm.trans ((D.cusp _ (hts k)).trans (s1 k))
  subst hmm
  have hnz : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [(hk.dec F).nz _ ((hk.dec F).ofCusp _ hcu)] with v hv using hv.1
  have hi : IsUnitaryHeckeCharacter₂ (α * β)⁻¹ := ((hk.dec F).chr _ hchr).2.1
  have tA := (D.adj _ hcu hta.2).1
  have ht' := (D.chrT _ hi).2 _ (hts 2)
  have gA : M.g (ad (two α β)) = M.B.θ (M.g (sing (α * β))) * M.g (sym α β 2) := by
    rw [← D.chrI _ hchr, ← ht'.2]
    exact (M.inj _ _ tA ht'.1).2 ((hk.l3 F).adj α β hnz).1
  have tT : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (tensorSatake a b) := fun a b h h' => ((hk.tena F tr).2.1 a b h h').1
  have gadd : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (a + b) ∧ M.g (a + b) = M.g a + M.g b := fun a b h h' =>
    ⟨⟨(hk.dec F).add _ _ h.1 h'.1, ((hk.l0 F).tempered_add_iff a b).2 ⟨h.2, h'.2⟩⟩, M.add a b h h'⟩
  have ttriv : IsTemperedAutomorphic (triv : Fam F) := by
    have := (D.chrT _ (hk.ops F).1).1
    rwa [(hk.l0 F).sing1] at this
  have ip1 : ∀ a, IsTemperedAutomorphic a → (homPoleOrder triv a : ℤ) = M.B.ip 1 (M.g a) := fun a h => by
    rw [← M.ip _ _ ttriv h, M.one]
  intro A A2 A3 A4
  have t2 : IsTemperedAutomorphic A2 := tT _ _ tA tA
  have t3 : IsTemperedAutomorphic A3 := tT _ _ t2 tA
  have t4 : IsTemperedAutomorphic A4 := tT _ _ t3 tA
  have g2 : M.g A2 = M.g A * M.g A := M.mul _ _ tA tA
  have g3 : M.g A3 = M.g A * M.g A * M.g A := by rw [M.mul _ _ t2 tA, g2]
  have g4 : M.g A4 = M.g A * M.g A * M.g A * M.g A := by rw [M.mul _ _ t3 tA, g3]
  have hA : M.g A = M.B.θ (M.g (sing (α * β))) * (fun k => M.g (sym α β k)) 2 := gA
  have bas := basic L tow TL hA
  have hS2 : ¬ IsDihedral₂ α β → M.g (sym α β 2) ∈ M.B.C := by
    intro nd
    have n2 : m ≠ 2 := fun h => nd (sDih.2 h)
    refine (c1 2).2 ?_
    rcases s3 with h | h | h | h | h <;> rw [h] at n2 ⊢ <;>
      first | exact absurd rfl n2 | exact_mod_cast ENat.natCast_lt_top 2 | norm_num
  refine ⟨tA, fun nd => ?_, fun ht => ?_, fun ho => ?_, fun hic => ?_⟩
  · have h2 := hS2 nd
    constructor
    · have := ip1 A tA
      rw [bas.2.1] at this
      exact_mod_cast this
    · have := ip1 A2 t2
      rw [g2, sq1 L tow TL hA h2] at this
      exact_mod_cast this
  · have D3 := d3 (sTet.1 ht)
    have q2 := gadd _ _ tA tA
    have q3 := gadd _ _ q2.1 tA
    have q1 := gadd _ _ t2 t2
    have q4 := gadd _ _ q1.1 q3.1
    refine (M.inj _ _ t3 q4.1).1 ?_
    rw [q4.2, q1.2, q3.2, q2.2, g3, g2]
    exact adjoint_cube_eq_tetrahedral L tow TL hA D3
  · have hm4 := sOct.1 ho
    have h3 : M.g (sym α β 3) ∈ M.B.C := (c1 3).2 (by rw [hm4]; norm_num)
    obtain ⟨e, i⟩ := adjoint_quartic_relation_octahedral L tow TL hA (d4 hm4) h3
    constructor
    · have q2 := gadd _ _ tA tA
      have q3 := gadd _ _ q2.1 tA
      have l := gadd _ _ t4 q3.1
      have r1 := gadd _ _ t3 t3
      have r2 := gadd _ _ r1.1 t3
      have r3 := gadd _ _ r2.1 t2
      refine (M.inj _ _ l.1 r3.1).1 ?_
      rw [l.2, q3.2, q2.2, r3.2, r2.2, r1.2, g4, g3, g2]
      exact e
    · have := ip1 A3 t3
      rw [g3, i] at this
      exact_mod_cast this
  · have hm6 := sIco.1 hic
    have h4 : M.g (sym α β 4) ∈ M.B.C := (c1 4).2 (by rw [hm6]; norm_num)
    obtain ⟨e, i⟩ := ico L tow TL hA (d6 hm6) h4
    constructor
    · have t5 : IsTemperedAutomorphic (tensorSatake A4 A) := tT _ _ t4 tA
      have g5 : M.g (tensorSatake A4 A) = M.g A4 * M.g A := M.mul _ _ t4 tA
      have a1 := gadd _ _ t2 t2
      have a2 := gadd _ _ a1.1 t2
      have a3 := gadd _ _ a2.1 t2
      have a4 := gadd _ _ a3.1 t2
      have q2 := gadd _ _ tA tA
      have q3 := gadd _ _ q2.1 tA
      have a5 := gadd _ _ a4.1 q3.1
      have l := gadd _ _ t5 a5.1
      have b1 := gadd _ _ t4 t4
      have b2 := gadd _ _ b1.1 t4
      have b3 := gadd _ _ t3 t3
      have b4 := gadd _ _ b2.1 b3.1
      refine (M.inj _ _ l.1 b4.1).1 ?_
      rw [l.2, g5, a5.2, a4.2, a3.2, a2.2, a1.2, q3.2, q2.2, b4.2, b2.2, b1.2, b3.2, g4, g3, g2]
      exact e
    · have := ip1 A4 t4
      rw [g4, i] at this
      exact_mod_cast this
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (FiniteLevelGaloisComparison Fam MatchesFrobeniusPowers trc Par extension_family_identities)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.IrreducibleIffStableSubspaces
export _root_.TransferCuspidality.IrreducibleIffStableSubspaces (irr_iff)
end AdmissibleClasses.P.CuspidalityCriteria₃.IrreducibleIffStableSubspaces
namespace AdmissibleClasses.P.CuspidalityCriteria₃.GaloisTypeDescent
export _root_.TransferCuspidality.GaloisTypeDescent (inertia_bot)
end AdmissibleClasses.P.CuspidalityCriteria₃.GaloisTypeDescent
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CuspidalityCriteria₃.GaloisTypeDescent
theorem par_of {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (hS : StrongArtinSolvableImage) (hL : FiniteLevelGaloisComparison) (hAd : SO.Admissible F) (N : ℕ) (ρ : Gal(M/F) →* GL (Fin N) ℂ)
    (hirr : (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧ 0 < N)
    (hsol : Group.IsSolvable Gal(M/F)) (a : Fam F) (hm : MatchesFrobeniusPowers (trc ρ) a) : ∃ f : Form F, Par f a := by
  obtain ⟨φ⟩ : Nonempty (M →ₐ[F] AlgebraicClosure F) := ⟨IsAlgClosed.lift⟩
  let _ : Algebra M (AlgebraicClosure F) := φ.toRingHom.toAlgebra
  have : IsScalarTower F M (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  let ρt : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ := ρ.comp (AlgEquiv.restrictNormalHom M)
  obtain ⟨hcont, hrange, hof⟩ := (hL F N).2 M ρt ρ (fun g => rfl)
  have hsurj : Function.Surjective fun g : Gal(AlgebraicClosure F/F) => g.restrictNormal M :=
    AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := M) (AlgebraicClosure F)
  have hirr' : (ArtinSatoTate.rep ρt).IsIrreducible := by
    rw [IrreducibleIffStableSubspaces.irr_iff ρt (ArtinSatoTate.rep ρt) (fun g y => rfl)]
    refine ⟨fun W hW => hirr.1 W fun g y hy => ?_, hirr.2⟩
    obtain ⟨g', rfl⟩ := hsurj g
    exact hW g' y hy
  have hsol' : Group.IsSolvable ρt.range := by
    rw [hrange]
    exact Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  obtain ⟨⟨f, -, hsat, -⟩, -⟩ := hS F hAd N ρt hcont hirr' hsol'
  obtain ⟨-, hev⟩ := (hof a).2 hm
  refine ⟨f, ?_⟩
  filter_upwards [hev, (extension_family_identities F M).unr] with v hv hu
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
  rw [hv Φ]
  have hPv : Φ.P.under (𝓞 F) = v.asIdeal := Φ.lies.over.symm
  refine hsat v Φ.P Φ.σ Φ.prime hPv (fun s hs => ?_) Φ.frob
  have := Φ.prime
  let Q : Ideal (𝓞 M) := Φ.P.under (𝓞 M)
  have hQv : Q.under (𝓞 F) = v.asIdeal := by
    rw [Ideal.under_under]; exact hPv
  have hQ : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← hQv, h]
    exact Ideal.under_bot (𝓞 F) (𝓞 M)
  let w : Pl M := ⟨Q, Ideal.IsPrime.under _ _, hQ⟩
  have hwv : w.under (𝓞 F) = v := by
    ext1; exact hQv
  have hI := inertia_bot (F := F) w (hu w hwv)
  have hmem : ArtinSatoTate.Inflation₂.res F M (AlgebraicClosure F) s ∈ w.asIdeal.inertia Gal(M/F) := by
    intro y
    show _ ∈ Φ.P.under (𝓞 M)
    rw [Ideal.under_def, Ideal.mem_comap, map_sub, ArtinSatoTate.Inflation₂.res_smul]
    exact hs _
  rw [hI, Subgroup.mem_bot] at hmem
  show ρ (AlgEquiv.restrictNormalHom M s) = 1
  rw [show AlgEquiv.restrictNormalHom M s = ArtinSatoTate.Inflation₂.res F M (AlgebraicClosure F) s from rfl, hmem, map_one]
end CuspidalityCriteria₃.GaloisTypeDescent
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (Fam MatchesFrobeniusPowers trc two IsUnitaryHeckeCharacter₂ IsTemperedAutomorphic triv)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
open _root_.TransferCuspidality.ProjectiveImageCharacters in
open _root_.TransferCuspidality.VirtualCharacterFamilies in
open _root_.TransferCuspidality.ProjectiveImageOrder in
theorem galOrd : TransferCuspidality.CuspidalityInputs → CuspidalityCriteria₃.AdmissibleTransfers₂ → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.ArtinPoleOrderFormula → TransferCuspidality.ChebotarevFamilyDeterminesCharacter → TransferCuspidality.FiniteLevelGaloisComparison → CuspidalityCriteria₃.PolyhedralTypeCriteria → CuspidalityCriteria₃.GalOrd := by
  intro kit tr h0 hP hC hF hPoly F _ _ hAdm f α β hf ρ hρ
  obtain ⟨hTA, hND, hTe, hOc, hIc⟩ := hPoly F hAdm f α β hf
  obtain ⟨L, hN, hG, ρ', hρρ'⟩ := (hF F 2).1 ρ hρ.1
  obtain ⟨-, hrange, hof⟩ := (hF F 2).2 L ρ ρ' hρρ'
  have hm : MatchesFrobeniusPowers (trc ρ') (two α β) := (hof _).1 hρ
  have E : Env F L :=
    { m0 := h0 F L hG, ch := hC F L hG, ap := hP F L hG, l0 := kit.l0 F, dc := kit.dec F, pr := kit.pr F
      tn := fun a b ha hb => ((kit.tena F (tr.1 F hAdm)).2.1 a b ha hb).1 }
  have hCh : IsUnitaryHeckeCharacter₂ (fun _ : Pl F => (1 : ℂ)) := (kit.ops F).1
  have hT : IsTemperedAutomorphic (triv : Fam F) := by
    refine ⟨(kit.dec F).ofCusp _ hCh, ?_⟩
    exact ((kit.dec F).chr _ hCh).1
  have hV := virtualCharacterMatch_ad_two E ρ' ⟨f, hf⟩ hm hTA hT
  rw [projCard_congr ρ ρ' hrange]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact projCard_eq_twelve E hT.1 hV (hND h.1).1 (hND h.1).2 (hTe h)
  · exact projCard_eq_twentyFour E hT.1 hV (hND h.1).1 (hOc h).2 (hOc h).1
  · exact projCard_eq_sixty E hT.1 hV (hND h.1).1 (hND h.1).2 (hIc h).2 (hIc h).1
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (CuspidalityInputs MOD BasedRingDictionaryHolds BasedRingBasicLemmas TowerClebschGordanLaws Core dict TransfersOverField BasedRingDictionary DecompositionFacts IsCuspidalFamily two tensorExtendsToSums_of_operations IsTemperedAutomorphic sym ad sing)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.IcosahedralPartner
export _root_.TransferCuspidality.IcosahedralPartner (pairOf topSix)
end AdmissibleClasses.P.CuspidalityCriteria₃.IcosahedralPartner
namespace AdmissibleClasses.P.CuspidalityCriteria₃.SymPowerDecompositions
export _root_.TransferCuspidality.SymPowerDecompositions (cpow isTemperedAutomorphic_twist class_twistSatakeFamily_eq_mul temperedAutomorphic_add)
end AdmissibleClasses.P.CuspidalityCriteria₃.SymPowerDecompositions
namespace AdmissibleClasses.P.CuspidalityCriteria₃.BasedRingIcosahedralPartner
export _root_.TransferCuspidality.BasedRingIcosahedralPartner (main)
end AdmissibleClasses.P.CuspidalityCriteria₃.BasedRingIcosahedralPartner
namespace AdmissibleClasses.P
section
variable [AdmissibleFieldClass] [ClassCuspidalityHypotheses]
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace CuspidalityCriteria₃
theorem icoPair : CuspidalityInputs → AdmissibleTransfers₂ → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TowerClebschGordanLaws → Core → SymM → SymDec → IcoPair := by
  intro kit trf mod dict k0 k1 _core hsm hsd F _ _ adm f α β hpar hico
  have TR : TransfersOverField F := trf.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := mod F TR
  have D : BasedRingDictionary M := dict F TR R M
  have K : DecompositionFacts F := kit.dec F
  have hL : M.B.Lem := k0 R M.B
  have hC : IsCuspidalFamily (two α β) := ⟨f, hpar⟩
  obtain ⟨hw, ht, tow⟩ := D.tow α β hC
  have hTL := k1 R M.B hL _ _ _ tow
  have tena := kit.tena F TR
  have hs : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => tena.2.2.2.2.2 α β k hC
  obtain ⟨b, hb, hbv, hcad, hct, h5, h6⟩ := (hsd F adm f α β hpar).2.2 hico
  obtain ⟨α', β', rfl, hpr⟩ := IcosahedralPartner.pairOf b hbv
  have hC' : IsCuspidalFamily (two α' β') := hb
  obtain ⟨f', hpar'⟩ := hb
  obtain ⟨-, ht', tow'⟩ := D.tow α' β' hC'
  rw [hpr] at tow'
  have hTL' := k1 R M.B hL _ _ _ tow'
  have hs' : ∀ k, IsTemperedAutomorphic (sym α' β' k) := fun k => tena.2.2.2.2.2 α' β' k hC'
  obtain ⟨tad, hadj⟩ := D.adj _ hC' ht'.2
  have hA' : M.g (ad (two α' β')) ∈ M.B.C := (D.cusp _ tad).2 hcad
  have tpt := (tena.2.1 _ _ ht' ht).1
  have hpπ : M.g (two α' β') * M.g (two α β) ∈ M.B.C := by
    rw [← M.mul _ _ ht' ht]
    exact (D.cusp _ tpt).2 hct
  have hw2 := SymPowerDecompositions.cpow K hw 2
  have hw3 := SymPowerDecompositions.cpow K hw 3
  have tat := (tena.2.1 _ _ tad ht).1
  have g5 : M.g (sym α β 5) = M.g (sing (α * β)) ^ 2 * (M.g (ad (two α' β')) * M.g (two α β)) := by
    rw [(M.inj _ _ (hs 5) (SymPowerDecompositions.isTemperedAutomorphic_twist D hw2 tat)).2 h5, SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hw2 tat, M.mul _ _ tad ht, D.chrP _ 2 hw]
  have g6 : M.g (sym α β 6) = M.g (sing (α * β)) ^ 2 * (M.g (two α' β') * M.g (two α β)) +
      M.g (sing (α * β)) ^ 3 * M.g (ad (two α' β')) := by
    have tz := SymPowerDecompositions.isTemperedAutomorphic_twist D hw2 tpt
    have ty := SymPowerDecompositions.isTemperedAutomorphic_twist D hw3 tad
    rw [(M.inj _ _ (hs 6) (SymPowerDecompositions.temperedAutomorphic_add K (kit.l0 F) tz ty)).2 h6, M.add _ _ tz ty, SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hw2 tpt,
      SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hw3 tad, M.mul _ _ ht' ht, D.chrP _ 2 hw, D.chrP _ 3 hw]
  obtain ⟨m, hm, -, -, -, -, -, hI, -⟩ := hsm F adm f α β hpar
  have hm6 := hI.1 hico
  subst hm6
  have hSC : ∀ k : ℕ, k < 6 → M.g (sym α β k) ∈ M.B.C := fun k hk =>
    (D.cusp _ (hs k)).2 ((hm k).2 (by exact_mod_cast hk))
  obtain ⟨hS3, hlt, hn6, hntw⟩ := BasedRingIcosahedralPartner.main M.B hL tow hTL tow' hTL' (hSC 2 (by norm_num))
    (hSC 3 (by norm_num)) (hSC 4 (by norm_num)) (hSC 5 (by norm_num)) hA' hadj hpπ g5 g6
  refine ⟨α', β', hC', ?_, hpr, (M.inj _ _ (hs' 3) (hs 3)).1 hS3, ?_, h5⟩
  · obtain ⟨m', hm', -, -, -, -, -, hI', -⟩ := hsm F adm f' α' β' hpar'
    refine hI'.2 (IcosahedralPartner.topSix ((hm' 5).1 ((D.cusp _ (hs' 5)).1 (hlt 5 (by norm_num)))) ?_)
    exact fun h => hn6 ((D.cusp _ (hs' 6)).2 ((hm' 6).2 h))
  · rintro ⟨c, hc, hiso⟩
    apply hntw
    refine ⟨M.g (sing c), (D.chr _).2 ⟨c, hc, rfl⟩, ?_⟩
    rw [← SymPowerDecompositions.class_twistSatakeFamily_eq_mul D hc ht]
    exact (M.inj _ _ ht' (SymPowerDecompositions.isTemperedAutomorphic_twist D hc ht)).2 hiso
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P

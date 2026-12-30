import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Basic
import Gln.Functoriality.AdmissibleClasses.CuspidalityCriteria.Dihedral
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.Descent
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.TetrahedralOctahedral
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (Model CuspidalityInputs MOD BasedRingDictionaryHolds Core TransfersOverField BasedRingDictionary IsCuspidalFamily two IsTemperedAutomorphic sym HasChr IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral TrichotomyWithInfinityType DecompositionFacts RankTwoSatakeIdentities Fam IsUnitaryHeckeCharacter₂ HasCuspidalSymmetricPower AdjunctionInExtensions Par Rank BasedRingBasicLemmas TensorGL2GL2Criterion TensorGL2GL3Criterion Ext bc GalSol)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.SelfTwistInduction
export _root_.TransferCuspidality.SelfTwistInduction (abel fwd twPow exists_iso_induction_of_isAI back)
end AdmissibleClasses.P.CuspidalityCriteria₃.SelfTwistInduction
namespace AdmissibleClasses.P.CuspidalityCriteria₃.TensorCuspidalityCriteria
export _root_.TransferCuspidality.TensorCuspidalityCriteria (crit_one any_one)
end AdmissibleClasses.P.CuspidalityCriteria₃.TensorCuspidalityCriteria
namespace AdmissibleClasses.P.CuspidalityCriteria₃.CyclicPrimeTower
export _root_.TransferCuspidality.CyclicPrimeTower (tower_of_prime)
end AdmissibleClasses.P.CuspidalityCriteria₃.CyclicPrimeTower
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
open _root_.TransferCuspidality.FirstNonCuspidalPower
theorem symM : CuspidalityInputs → AdmissibleTransfers₂ → MOD → BasedRingDictionaryHolds → Core → SymM := by
  intro hk htr hm hd hcore F _ _ adm f α β hf
  have tr : TransfersOverField F := htr.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := hm F tr
  have D : BasedRingDictionary M := hd F tr R M
  have hcu : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have hts : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  have core := hcore R M.B _ _ _ tow
  beta_reduce at core
  obtain ⟨m, h1, h2, h3, h4, h5, h6, h7, -, -, h10, l2, l3, l4, l6, lT⟩ := core
  have hset : ∀ j, M.B.ContainsCharacter (M.g (sym α β j)) ↔ HasChr α β j := fun j => D.hasC _ (hts j)
  have hsets : {j | 0 < j ∧ M.B.ContainsCharacter (M.g (sym α β j))} = {j | 0 < j ∧ HasChr α β j} := by
    ext j; exact and_congr_right fun _ => hset j
  rw [hsets] at l2 l3 l4 l6
  have hDih : IsDihedral₂ α β ↔ m = 2 := (D.stw _ hta).symm.trans h4
  have g2 : m ≠ 2 → 2 < m := by
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> intro h <;> first | exact absurd rfl h | exact_mod_cast ENat.natCast_lt_top 2 | norm_num
  have g3 : m ≠ 2 → m ≠ 3 → 3 < m := by
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> intro h h' <;>
      first | exact absurd rfl h | exact absurd rfl h' | exact_mod_cast ENat.natCast_lt_top 3 | norm_num
  have g4 : m ≠ 2 → m ≠ 3 → m ≠ 4 → 4 < m := by
    rcases h3 with rfl | rfl | rfl | rfl | rfl <;> intro h h' h'' <;>
      first | exact absurd rfl h | exact absurd rfl h' | exact absurd rfl h'' | exact_mod_cast ENat.natCast_lt_top 4 | norm_num
  have hSad := selfTwist_ad_iff_selfTwist_sym_two hk D hcu hta.2 hchr (hts 2)
  have hTet : IsTetrahedral α β ↔ m = 3 := by
    constructor
    · rintro ⟨a, b⟩
      have n2 : m ≠ 2 := fun h => a (hDih.2 h)
      exact (h5 (g2 n2)).1 (hSad.1 b)
    · intro h
      have n2 : m ≠ 2 := by rw [h]; norm_num
      exact ⟨fun a => n2 (hDih.1 a), hSad.2 ((h5 (g2 n2)).2 h)⟩
  have hOct : IsOctahedral α β ↔ m = 4 := by
    constructor
    · rintro ⟨a, b, c⟩
      have n2 : m ≠ 2 := fun h => a (hDih.2 h)
      have n3 : m ≠ 3 := fun h => b (hTet.2 h)
      exact (h6 (g3 n2 n3)).1 ((D.stw _ (hts 3)).2 c)
    · intro h
      have n2 : m ≠ 2 := by rw [h]; norm_num
      have n3 : m ≠ 3 := by rw [h]; norm_num
      exact ⟨fun a => n2 (hDih.1 a), fun a => n3 (hTet.1 a), (D.stw _ (hts 3)).1 ((h6 (g3 n2 n3)).2 h)⟩
  have hIco : IsQuasiIcosahedral α β ↔ m = 6 := by
    constructor
    · rintro ⟨a, b, c, d, hd1, hd2, hd3⟩
      have n2 : m ≠ 2 := fun h => a (hDih.2 h)
      have n3 : m ≠ 3 := fun h => b (hTet.2 h)
      have n4 : m ≠ 4 := fun h => c (hOct.2 h)
      exact (h7 (g4 n2 n3 n4)).1 (ico_fwd hk tr D hchr hta (hts 5) hd1 hd2 hd3)
    · intro h
      have n2 : m ≠ 2 := by rw [h]; norm_num
      have n3 : m ≠ 3 := by rw [h]; norm_num
      have n4 : m ≠ 4 := by rw [h]; norm_num
      obtain ⟨p, hp, A, -, hrk, hpA, -, -, hS, -⟩ := h10 h
      exact ⟨fun a => n2 (hDih.1 a), fun a => n3 (hTet.1 a), fun a => n4 (hOct.1 a),
        exists_sym_five_iso_twist_tensor hk tr D hchr hta (hts 5) hp hrk hpA hS⟩
  refine ⟨m, fun k => ?_, fun k => ?_, h3, hDih, hTet, hOct, hIco, l2, l3, l4, l6, ?_⟩
  · exact (D.cusp _ (hts k)).symm.trans (h1 k)
  · rw [← D.cusp _ (hts k), h2 k]
    refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
    have := ip_pow_eq_zero_iff_pole_tw_zero hk D hchr (hts (2 * j)) j
    exact this
  · intro h j hj hch
    exact lT h j hj ((hset j).2 hch)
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
open _root_.TransferCuspidality.SymPowerCuspidalityCriterion
theorem symCrit : CuspidalityInputs → AdmissibleTransfers₂ → TrichotomyWithInfinityType → SymM → SymCrit ∧ SymChr := by
  intro kit trf tri sm
  refine ⟨?_, ?_⟩
  · intro F _ _ adm f α β hp
    have ro : TransfersOverField F := trf.1 F adm
    have D : DecompositionFacts F := kit.dec F
    have L3 : RankTwoSatakeIdentities F := kit.l3 F
    have hops := kit.ops F
    have hu := hops.2.1
    have hdet : ∀ b : Fam F, IsCuspidalFamily b → IsUnitaryHeckeCharacter₂ fun v => (b v).prod := fun b hb => (hops.2.2 b hb).2.1
    have hn : f.n = 2 := D.rankU _ _ _ (D.rankP f _ hp) (two_rank α β)
    obtain ⟨m, hm, hpole, hcase, hD, hT, hO, hI, l2, l3, l4, l6, ltop⟩ := sm F adm f α β hp
    have hX : ∀ k, HasCuspidalSymmetricPower f k ↔ IsCuspidalFamily (sym α β k) := by
      intro k
      constructor
      · rintro ⟨g, -, hg, -⟩
        refine ⟨g, hp.mono fun v hv => ?_⟩
        exact hg v _ _ hv
      · intro hc
        obtain ⟨S, hr, hU, hS, hI'⟩ := ro.2.1 f hn k
        have hae : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (sym α β k v) := hp.mono fun v hv => hS v _ _ hv
        obtain ⟨g, hgn, hg, hgi⟩ := kit.exa F S _ hae hc
        exact ⟨g, hgn.trans hr, fun v x y h => hg v _ (hS v x y h),
          fun τ s t h => hgi τ _ (hI' τ s t h)⟩
    have hAll : (∀ k, IsCuspidalFamily (sym α β k)) ↔ m = ⊤ := by
      constructor
      · intro h; exact top_of_all fun k => (hm k).1 (h k)
      · rintro rfl k; exact (hm k).2 (ENat.natCast_lt_top k)
    have hDd : Dihedral f → IsDihedral₂ α β := of_dihedral hu hp
    refine ⟨fun k => ⟨hX k, ?_, hpole k⟩, ?_, ?_, ?_, ?_⟩
    · exact (hm k).trans (clause hcase hD hT hO hI k)
    · refine ⟨fun h => h 6, fun h => hAll.2 (six_lt hcase ((hm 6).1 h))⟩
    · constructor
      · intro h j hj _
        exact ltop (hAll.1 h) j hj
      · intro h
        apply hAll.2
        rcases hcase with e | e | e | e | e
        · exact absurd (l2 e).1.2 (h 2 (by norm_num) (by norm_num))
        · exact absurd (l3 e).1.2 (h 4 (by norm_num) (by norm_num))
        · exact absurd (l4 e).1.2 (h 6 (by norm_num) (by norm_num))
        · exact absurd (l6 e).1.2 (h 12 (by norm_num) (by norm_num))
        · exact e
    · constructor
      · intro h
        have ht := hAll.1 h
        refine ⟨fun hd => ?_, fun hb => ?_⟩
        · have := hD.1 (hDd hd)
          rw [ht] at this
          exact absurd this (by simp)
        · obtain ⟨j, hj, hc⟩ := hasChr_of_bounded D L3 hu hdet hp h hb
          exact ltop ht j hj hc
      · rintro ⟨h1, h2⟩
        rcases tri F ro f α β hp with h | h | h
        · exact absurd h h1
        · exact absurd h.1 h2
        · exact h
    · intro hnd ⟨τ, s, t, hi, hst⟩ k
      rcases tri F ro f α β hp with h | h | h
      · exact absurd (hDd h) hnd
      · exact absurd (h.2 τ s t hi) hst
      · exact (hX k).2 (h k)
  · intro F _ _ adm f α β hp
    obtain ⟨m, -, -, -, hD, hT, hO, hI, l2, l3, l4, l6, -⟩ := sm F adm f α β hp
    exact ⟨fun h => l2 (hD.1 h), fun h => l3 (hT.1 h), fun h => l4 (hO.1 h), fun h => l6 (hI.1 h)⟩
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
namespace SelfTwistInduction
theorem selfIndF (k : CuspidalityInputs) (hA : AdjunctionInExtensions) (hY : PrimeDegreeTransferCriteria) : SelfInd := by
  intro F _ _ hAdm f a hf
  constructor
  · rintro ⟨c, hc, ht⟩
    have ha : IsCuspidalFamily a := ⟨f, hf⟩
    have aA := (k.dec F).ofCusp _ ha
    have hst := (k.dec F).stw a c f.n aA ((k.dec F).rankP f a hf) ht
    obtain ⟨K, iK, nK, alg, j, hG, hp, hNT, hbc⟩ := k.cf1 F c f.n hc f.pos hst
    obtain ⟨-, h6, hCr, -⟩ := hY F K hAdm hG hp
    have hab := abel hG hp
    have hnc := fwd k (hA F K) h6 hab a ha (c ^ j) hNT hbc (twPow k c a ht j)
    have hU : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := by
      unfold SolubleTowers.IsAlmostEverywhereUnramifiedForm
      filter_upwards [hf] with v hv
      exact ⟨_, hv⟩
    rcases hCr.1 f hU with ⟨⟨g, hg⟩, -⟩ | ⟨⟨g, hg⟩, -⟩
    · exfalso
      apply hnc
      refine ⟨g, ?_⟩
      unfold Par
      filter_upwards [hg, (k.l1 F K).up (fun v => Sat v f.φ (a v)) hf] with w h1 h3
      obtain ⟨a', h1, h2⟩ := h1
      have := (k.ops F).2.1 f _ _ _ h1 h3
      subst this
      exact h2
    · exact ⟨K, iK, nK, alg, g, hG, hp, hg⟩
  · rintro ⟨K, iK, nK, alg, g, hG, hp, hAI⟩
    obtain ⟨b, -, hI⟩ := exists_iso_induction_of_isAI k f a hf g hAI
    obtain ⟨-, h6, -, -⟩ := hY F K hAdm hG hp
    have hab := abel hG hp
    exact back k (hA F K) h6 hp hab a b hI
theorem dihedral_induced_of_selfTwist_induced (k : CuspidalityInputs) (hS : SelfInd) : DihedralIffInduced := by
  intro F _ _ hAdm f α β hf
  unfold IsDihedral₂
  rw [hS F hAdm f _ hf]
  have r2 : Rank (two α β) 2 := Filter.Eventually.of_forall fun v => by simp [two]
  constructor
  · rintro ⟨K, iK, nK, alg, g, hG, hp, hAI⟩
    obtain ⟨b, hb, hI⟩ := exists_iso_induction_of_isAI k f _ hf g hAI
    have r := (k.l0 F).rankI _ _ _ ((k.l0 F).symm _ _ hI)
      ((k.l1 F K).rank_induction b g.n ((k.dec K).rankP g b hb))
    have e := (k.dec F).rankU _ _ _ r r2
    have h2 := hp.two_le
    have hg := g.pos
    have hg1 : g.n = 1 := by
      rcases Nat.lt_or_ge g.n 2 with h | h
      · omega
      · nlinarith
    refine ⟨K, iK, nK, alg, g, ?_, hg1, hAI⟩
    rw [hg1, one_mul] at e
    exact e
  · rintro ⟨K, iK, nK, alg, μ, h2, -, hAI⟩
    have : Algebra.IsQuadraticExtension F K := { toFree := inferInstance, finrank_eq_two' := h2 }
    exact ⟨K, iK, nK, alg, μ, inferInstance, h2 ▸ Nat.prime_two, hAI⟩
end SelfTwistInduction
theorem selfInd : CuspidalityInputs → AdjunctionInExtensions → PrimeDegreeTransferCriteria → SelfInd ∧ DihedralIffInduced := fun k hA hY =>
  ⟨SelfTwistInduction.selfIndF k hA hY, SelfTwistInduction.dihedral_induced_of_selfTwist_induced k (SelfTwistInduction.selfIndF k hA hY)⟩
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
theorem tenCrit : CuspidalityInputs → AdmissibleTransfers₂ → TensorCuspidalityCriterion := by
  intro K T F _ _ hA f f' a a' hf hf' t
  exact TensorCuspidalityCriteria.crit_one K (T.1 F hA) hf hf' t
theorem tenAny : CuspidalityInputs → AdmissibleSecondCondition → TensorProductRepresentative → GeneralTensorCuspCriterion := by
  intro K T I F _ _ hA f f' a a' hf hf'
  exact TensorCuspidalityCriteria.any_one K (T F hA) hf hf' (I F hA f f' a a' hf hf')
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
open _root_.TransferCuspidality.LowRankTensorCuspidality in
theorem rankTwoTensorCuspCriterion_of_tensor_criteria : CuspidalityInputs → AdmissibleTransfers₂ → MOD → BasedRingDictionaryHolds → BasedRingBasicLemmas → TensorGL2GL2Criterion → TensorGL2GL3Criterion → RamakrishnanWangTensorCuspCriterion := by
  intro K T Mo Di K0 H2 H3 F _ _ hF f f' a a' pf pf' n2 hs
  obtain ⟨R, _, ⟨M⟩⟩ := Mo F (T.1 F hF)
  have E : Env M := ⟨K, T.1 F hF, Di F (T.1 F hF) R M, K0 R M.B⟩
  have ra : Rank a 2 := n2 ▸ (K.dec F).rankP f a pf
  refine ⟨fun n' => ?_, fun n' => ?_⟩
  · exact case2 E H2 ⟨f, pf⟩ ⟨f', pf'⟩ ra (n' ▸ (K.dec F).rankP f' a' pf') hs
  · exact case3 E H3 ⟨f, pf⟩ ⟨f', pf'⟩ ra (n' ▸ (K.dec F).rankP f' a' pf') hs
end CuspidalityCriteria₃
end
end
section
open NumberField
open IsDedekindDomain
open Filter
open _root_.RamanujanSelberg
open _root_.CyclicBaseChange
namespace CuspidalityCriteria₃
theorem cyc : SO.BaseChange → CuspidalityCriteria₃.PrimeDegreeTransferCriteria := by
  intro h F K _ _ _ _ _ ha hg hp
  have t : SolubleTowers.IsTower F K :=
    have : FiniteDimensional F K := Module.finite_of_finrank_pos hp.pos
    CyclicPrimeTower.tower_of_prime hp
  have b := h F K ha
  exact ⟨(b.1 t).1, (b.1 t).2, (b.2 hg hp).1, (b.2 hg hp).2⟩
end CuspidalityCriteria₃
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
def StrongArtinSolvableImage : Prop := Adm fun F _ _ => SolubleTowers.ArtinIf F fun _ ρ => Group.IsSolvable ρ.range
def AdmissiblePrimeCyclicExtension : Prop := Ext fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime → SO.Admissible F → SO.Admissible K
def CuspidalDescentPrimeDegree : Prop := Ext fun F K _ _ _ _ _ => SO.Admissible F → IsGalois F K → (Module.finrank F K).Prime →
  ∀ a : Fam F, IsCuspidalFamily a → IsCuspidalFamily (bc K a) → GalSol (bc K a) → GalSol a
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P
namespace AdmissibleClasses.P.CuspidalityCriteria₃
export _root_.TransferCuspidality (Par two IsCuspidalFamily sym IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral CuspidalityInputs TransferCuspidalityCriteria Fam bc IsNontrivialHeckeCharacter Iso tw SolubleGaloisTypeClosure FinOrd GalSol Rank automorphicInductionSatake sing AdjunctionInExtensions)
end AdmissibleClasses.P.CuspidalityCriteria₃
namespace AdmissibleClasses.P.CuspidalityCriteria₃.BaseChangeInductionAdjunction
export _root_.TransferCuspidality.BaseChangeInductionAdjunction (automorphic_baseChange_of_cuspidal)
end AdmissibleClasses.P.CuspidalityCriteria₃.BaseChangeInductionAdjunction
namespace AdmissibleClasses.P.CuspidalityCriteria₃.SelfTwistInduction
export _root_.TransferCuspidality.SelfTwistInduction (abel exists_iso_induction_of_isAI twPow)
end AdmissibleClasses.P.CuspidalityCriteria₃.SelfTwistInduction
namespace AdmissibleClasses.P.CuspidalityCriteria₃.FiniteOrderSolubleArtin
export _root_.TransferCuspidality.FiniteOrderSolubleArtin (finOrd_of_finOrd_induction solv finiteOrder_baseChange baseChangeSatake_two bc_sym_eq_sym_up twSym)
end AdmissibleClasses.P.CuspidalityCriteria₃.FiniteOrderSolubleArtin
namespace AdmissibleClasses.P.CuspidalityCriteria₃.SymPowerCuspidalityCriterion
export _root_.TransferCuspidality.SymPowerCuspidalityCriterion (of_dihedral)
end AdmissibleClasses.P.CuspidalityCriteria₃.SymPowerCuspidalityCriterion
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
namespace FiniteOrderSolubleArtin
section
variable {F : Type} [Field F] [NumberField F]
theorem symIff (hS : SymCrit) (hAdm : SO.Admissible F) {f : Form F} {α β : Pl F → ℂ} (hf : Par f (two α β)) (m : ℕ) :
    IsCuspidalFamily (sym α β m) ↔ (IsDihedral₂ α β → m < 2) ∧ (IsTetrahedral α β → m < 3) ∧ (IsOctahedral α β → m < 4) ∧ (IsQuasiIcosahedral α β → m < 6) :=
  ((hS F hAdm f α β hf).1 m).2.1
end
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
theorem cusp_baseChange_iff_not_selfTwist (k : CuspidalityInputs) (hY : PrimeDegreeTransferCriteria) (hC : TransferCuspidalityCriteria) (hAdm : SO.Admissible F) (hG : IsGalois F K)
    (hp : (Module.finrank F K).Prime) {a : Fam F} (ha : IsCuspidalFamily a) :
    IsCuspidalFamily (bc K a) ↔ ¬ ∃ c, IsNontrivialHeckeCharacter c ∧ Iso (bc K fun v => {c v}) (fun _ => {1}) ∧ Iso (tw c a) a :=
  ((hC F K).1 a ha (BaseChangeInductionAdjunction.automorphic_baseChange_of_cuspidal k (hY F K hAdm hG hp).2.1 a ha)).2 (SelfTwistInduction.abel hG hp)
end
section
variable {F : Type} [Field F] [NumberField F]
theorem solubleGalois_of_dihedral (k : CuspidalityInputs) (hDI : DihedralIffInduced) (hG : SolubleGaloisTypeClosure) (hAdm : SO.Admissible F) {f : Form F} {α β : Pl F → ℂ}
    (hf : Par f (two α β)) (hd : IsDihedral₂ α β) (ho : FinOrd (two α β)) : GalSol (two α β) := by
  obtain ⟨K, iK, nK, alg, μ, h2, h1, hAI⟩ := (hDI F hAdm f α β hf).1 hd
  obtain ⟨b, hb, hI⟩ := SelfTwistInduction.exists_iso_induction_of_isAI k f _ hf μ hAI
  have r : Rank b 1 := h1 ▸ (k.dec K).rankP μ b hb
  obtain ⟨c, hc, hbc⟩ := (k.dec K).rank1 b ((k.dec K).ofCusp b ⟨μ, hb⟩) r
  have L := k.l0 F
  have hI' : Iso (two α β) (automorphicInductionSatake F (sing c)) := L.trans _ _ _ hI ((k.l1 F K).aiI _ _ hbc)
  have hfo : FinOrd (sing c) := by
    apply finOrd_of_finOrd_induction (k.l1 F K)
    obtain ⟨N, hN, he⟩ := ho
    refine ⟨N, hN, ?_⟩
    filter_upwards [he, hI'] with v h3 h4
    rw [← h4]
    exact h3
  have hQ : Algebra.IsQuadraticExtension F K := { toFree := inferInstance, finrank_eq_two' := h2 }
  have hGal : IsGalois F K := inferInstance
  have hs := solv hGal (h2 ▸ Nat.prime_two)
  exact (hG.1 F).2.2.1 _ _ (L.symm _ _ hI') (hG.2 F K hGal hs _ ((hG.1 K).1 c hc hfo))
theorem step (k : CuspidalityInputs) (hY : PrimeDegreeTransferCriteria) (hM : AdmissiblePrimeCyclicExtension) (hC : TransferCuspidalityCriteria) (hD : CuspidalDescentPrimeDegree) (hAdm : SO.Admissible F) {f : Form F}
    {α β : Pl F → ℂ} (hf : Par f (two α β)) (hnd : ¬ IsDihedral₂ α β) (ho : FinOrd (two α β)) (m : ℕ)
    (hcm : IsCuspidalFamily (sym α β m)) {c : Pl F → ℂ} (hc : IsNontrivialHeckeCharacter c) (n : ℕ) (hn : 0 < n) (hcn : ∀ᶠ v in cofinite, c v ^ n = 1)
    (htw : Iso (tw c (sym α β m)) (sym α β m))
    (hK : ∀ (K : Type) [Field K] [NumberField K] (f' : Form K) (α' β' : Pl K → ℂ), SO.Admissible K →
      Par f' (two α' β') → FinOrd (two α' β') → ¬ IsCuspidalFamily (sym α' β' m) → GalSol (two α' β')) :
    GalSol (two α β) := by
  obtain ⟨K, iK, nK, alg, j, hG, hp, hNT, hbc⟩ := k.cf1 F c n hc hn hcn
  have hAK := hM F K hG hp hAdm
  have hc2 : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  have h2 : IsCuspidalFamily (bc K (two α β)) :=
    (cusp_baseChange_iff_not_selfTwist k hY hC hAdm hG hp hc2).2 fun ⟨c', h1, _, h3⟩ => hnd ⟨c', h1, h3⟩
  have hs : ¬ IsCuspidalFamily (bc K (sym α β m)) := fun h =>
    (cusp_baseChange_iff_not_selfTwist k hY hC hAdm hG hp hcm).1 h ⟨c ^ j, hNT, hbc, SelfTwistInduction.twPow k c _ htw j⟩
  have hfo := finiteOrder_baseChange (k.l1 F K) ho
  have hgs : GalSol (bc K (two α β)) := by
    have h2' := h2
    rw [baseChangeSatake_two] at h2' hfo ⊢
    rw [bc_sym_eq_sym_up] at hs
    obtain ⟨f', hf'⟩ := h2'
    exact hK K f' _ _ hAK hf' hfo hs
  exact hD F K hAdm hG hp _ hc2 h2 hgs
theorem solubleGalois_of_tetrahedral (k : CuspidalityInputs) (hY : PrimeDegreeTransferCriteria) (hM : AdmissiblePrimeCyclicExtension) (hS : SymCrit) (hSD : SymDec) (hDI : DihedralIffInduced) (hC : TransferCuspidalityCriteria) (hG : SolubleGaloisTypeClosure)
    (hD : CuspidalDescentPrimeDegree) (hAdm : SO.Admissible F) {f : Form F} {α β : Pl F → ℂ} (hf : Par f (two α β)) (ht : IsTetrahedral α β)
    (ho : FinOrd (two α β)) : GalSol (two α β) := by
  have hnd : ¬ IsDihedral₂ α β := ht.1
  obtain ⟨μ, hμ, h3, hi, -⟩ := (hSD F hAdm f α β hf).1 ht
  have hcm : IsCuspidalFamily (sym α β 2) := (symIff hS hAdm hf 2).2
    ⟨fun h => absurd h hnd, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  refine step k hY hM hC hD hAdm hf hnd ho 2 hcm hμ 3 (by omega) h3 (twSym k ⟨f, hf⟩ hi) ?_
  intro K _ _ f' α' β' hAK hf' ho' hns
  refine solubleGalois_of_dihedral k hDI hG hAK hf' ?_ ho'
  by_contra hn
  exact hns ((symIff hS hAK hf' 2).2
    ⟨fun h => absurd h hn, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)
theorem solubleGalois_of_octahedral (k : CuspidalityInputs) (hY : PrimeDegreeTransferCriteria) (hM : AdmissiblePrimeCyclicExtension) (hS : SymCrit) (hSD : SymDec) (hDI : DihedralIffInduced) (hC : TransferCuspidalityCriteria) (hG : SolubleGaloisTypeClosure)
    (hD : CuspidalDescentPrimeDegree) (hAdm : SO.Admissible F) {f : Form F} {α β : Pl F → ℂ} (hf : Par f (two α β)) (ht : IsOctahedral α β)
    (ho : FinOrd (two α β)) : GalSol (two α β) := by
  have hnd : ¬ IsDihedral₂ α β := ht.1
  have hnt : ¬ IsTetrahedral α β := ht.2.1
  obtain ⟨η, -, hη, h2, hi, -⟩ := (hSD F hAdm f α β hf).2.1 ht
  have hcm : IsCuspidalFamily (sym α β 3) := (symIff hS hAdm hf 3).2
    ⟨fun h => absurd h hnd, fun h => absurd h hnt, fun _ => by omega, fun _ => by omega⟩
  refine step k hY hM hC hD hAdm hf hnd ho 3 hcm hη 2 (by omega) h2 hi ?_
  intro K _ _ f' α' β' hAK hf' ho' hns
  by_cases h1 : IsDihedral₂ α' β'
  · exact solubleGalois_of_dihedral k hDI hG hAK hf' h1 ho'
  by_cases h2' : IsTetrahedral α' β'
  · exact solubleGalois_of_tetrahedral k hY hM hS hSD hDI hC hG hD hAK hf' h2' ho'
  exact absurd ((symIff hS hAK hf' 3).2
    ⟨fun h => absurd h h1, fun h => absurd h h2', fun _ => by omega, fun _ => by omega⟩) hns
theorem finOrd0 (k : CuspidalityInputs) (hS : SymCrit) (hAdm : SO.Admissible F) {f : Form F} {α β : Pl F → ℂ}
    (hf : Par f (two α β)) (ht : IsTetrahedral α β ∨ IsOctahedral α β) {M : ℕ} (hM : 0 < M)
    (he : ∀ᶠ v in cofinite, (α v * β v) ^ M = 1) : FinOrd (two α β) := by
  have hu := (k.ops F).2.1
  have hnd : ¬ IsDihedral₂ α β := ht.elim (fun h => h.1) fun h => h.1
  have hnc : ¬ ∀ m, IsCuspidalFamily (sym α β m) := fun h => by
    rcases ht with ht | ht
    · have := ((symIff hS hAdm hf 3).1 (h 3)).2.1 ht
      omega
    · have := ((symIff hS hAdm hf 4).1 (h 4)).2.2.1 ht
      omega
  have hB : Bounded f := by
    by_contra hb
    exact hnc (((hS F hAdm f α β hf).2.2.2.1).2 ⟨fun h => hnd (SymPowerCuspidalityCriterion.of_dihedral hu hf h), hb⟩)
  obtain ⟨N, hN, hB⟩ := hB
  refine ⟨2 * N * M, by positivity, ?_⟩
  filter_upwards [hB, hf, he] with v ⟨x, y, hs, hxy⟩ hv hev
  have e := hu f v _ _ hs hv
  have hab : α v ^ N = β v ^ N := by
    have e' : ({x, y} : Multiset ℂ) = {α v, β v} := e
    have e2 : x = α v ∧ y = β v ∨ ¬ x = α v ∧ y = α v ∧ β v = x := by
      simpa [Multiset.insert_eq_cons, Multiset.cons_eq_cons] using e'
    rcases e2 with ⟨rfl, rfl⟩ | ⟨-, h1, h2⟩
    · exact hxy
    · rw [← h1, h2]
      exact hxy.symm
  have hm : (α v ^ N * β v ^ N) ^ M = 1 := by
    have : (α v ^ N * β v ^ N) ^ M = ((α v * β v) ^ M) ^ N := by ring
    rw [this, hev, one_pow]
  have ha : α v ^ (2 * N * M) = 1 := by
    have e1 : α v ^ (2 * N * M) = (α v ^ N * α v ^ N) ^ M := by ring
    have e2 : α v ^ N * α v ^ N = α v ^ N * β v ^ N := by rw [hab]
    rw [e1, e2, hm]
  have hb : β v ^ (2 * N * M) = 1 := by
    have e1 : β v ^ (2 * N * M) = (β v ^ N * β v ^ N) ^ M := by ring
    have e2 : β v ^ N * β v ^ N = α v ^ N * β v ^ N := by rw [hab]
    rw [e1, e2, hm]
  intro z hz
  simp only [two, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ha
  · exact hb
end
end FiniteOrderSolubleArtin
theorem finArtin : CuspidalityInputs → AdjunctionInExtensions → PrimeDegreeTransferCriteria → AdmissiblePrimeCyclicExtension → SymCrit → SymDec → DihedralIffInduced → TransferCuspidalityCriteria → SolubleGaloisTypeClosure → CuspidalDescentPrimeDegree → FinArtin := by
  intro k _ hY hM hS hSD hDI hC hG hD F _ _ hAdm f α β hf ht ⟨N, hN, he⟩
  have ho := FiniteOrderSolubleArtin.finOrd0 k hS hAdm hf ht hN he
  have hgs : GalSol (two α β) := ht.elim (fun h => FiniteOrderSolubleArtin.solubleGalois_of_tetrahedral k hY hM hS hSD hDI hC hG hD hAdm hf h ho)
    fun h => FiniteOrderSolubleArtin.solubleGalois_of_octahedral k hY hM hS hSD hDI hC hG hD hAdm hf h ho
  exact (hG.1 F).2.2.2 α β hgs
end CuspidalityCriteria₃
end
end
end
end AdmissibleClasses.P

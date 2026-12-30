import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.TensorReducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Induction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (cf)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.CuspidalInductionTower
open PolarisedDeformation

lemma apM_nodup (N : ℕ) : (apM N 1).Nodup := by
  refine (Multiset.nodup_range N).map fun i j e => ?_
  simpa using e

lemma tower_of_reflTransGen_odd_step {a b : Fld} (h : Relation.ReflTransGen (fun a b => ∃ d, Odd d ∧ Step d a b) a b) : FieldTower₃ a b := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    obtain ⟨d, -, st⟩ := s
    exact ih.tail ⟨d, st⟩

end AutomorphyLifting.CuspidalInductionTower
namespace AutomorphyLifting.T
open PolarisedDeformation AutomorphyLifting.CommutingMatrixReducibility AutomorphyLifting.CuspidalInductionTower

theorem oddAbelianInduction_of_baseChange_exists (I : PolarisedDeformation.IsobaricInputs) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) : AutomorphyLifting.T.OddAbelianInduction := by
  intro l n c e _ L M _ _ σ ι e' w θ W χ A ρ har fil hn hcsd hatt hee hinf hsph irrM irrT
  have S : da.Sp := I.sp
  have tw : FieldTower₃ L M := tower_of_reflTransGen_odd_step har.twr
  have fdL := har.fdL
  have le : L ≤ M := har.le
  have N : da.Nor L M := fun g hg x hx => by
    have := mul_mem (har.comm g hg x (Gal_anti le hx)) hx
    simpa [mul_assoc] using this
  have hAu : A.Unitary := hcsd.1
  have h1 : ∀ j, σ j ∈ Gal L := fun j => (har.mem j).1
  have h2 := har.rep
  obtain ⟨A₁, uA₁, b1⟩ := hBc l n L M ι A e ρ hn tw hAu hatt irrM
  have UA1 := hUp n L M A A₁ fdL tw hAu uA₁ b1
  obtain ⟨bb, hbb⟩ := fil.inf
  have hb1 : ∀ ψ, χ.inf (rsC M ψ) = {bb ψ} := fun ψ => (hbb ψ).1
  have sing : ∀ (h : L ≤ M) (hn : 0 < n) (κ : Hecke M) (B : AutomorphicTensorProduct.Isob L), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      AutomorphicTensorProduct.IsWeakAutomorphicInduction h {cf (A₁.tw κ) hn} B → B.card = 1 := by
    rintro h hn' κ B rfl uB ai
    have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 fil.conjSelfDual₂.1
    have uΨ := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A₁ κ uκ uA₁
    refine card_one S I.desc (cf (A₁.tw κ) hn') (da.unit_one uΨ) tw h N (fun φ => ?_) B uB ai
    obtain ⟨_, -⟩ := fd_cm M har.fdM
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, da.sum_emb h h1 h2]
    have t : ∀ j, BaseChangeAndInduction.isobaricInfinitesimalCharacter {cf (A₁.tw κ) hn'} (rsC M (Φ.comp (σ j : Qb →+* Qb))) =
        multisetSumset (A.inf (rsC L Φ)) {bb (Φ.comp (σ j : Qb →+* Qb))} := fun j => by
      refine ((Multiset.singleton_bind _ _).trans (da.inf_tw A₁ κ _)).trans ?_
      rw [hb1, UA1.2.2.1]
      exact congrArg (multisetSumset · _) (congrArg A.inf (RingHom.ext fun x => congrArg Φ (mem_Gal.1 (h1 j) _ x.2)))
    simp_rw [t]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2, hinf]
    exact apM_nodup _
  obtain ⟨B, -, cB, aB, iB, sB⟩ := aiC S fdL tw N h1 h2 hAu uA₁ fil.conjSelfDual₂.1 b1 sing
  have attB : IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) := by
    have := aB l ι e' θ W fil.att fil.ind fil.rep e ρ hatt
    rwa [hee] at this
  have hwt : B.Wt 0 := by
    refine (kb.weight_zero_iff_arith_progression_one B).2 fun φ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, iB Φ]
    simp_rw [hb1]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2, hinf]
  refine ⟨B, ⟨cB (UA1.2.1 hcsd) fil.conjSelfDual₂, hwt⟩, attB, fun P hP => sB P hP (fil.out P hP (by simp)).2.1 fun g _ => ?_⟩
  have hgP := WeilDeligneTheory.max_smul g hP
  exact ⟨(UA1.2.2.2.2.2.2 _).2.1 (hsph _ hgP), (fil.out _ hgP (by simp)).1⟩

end AutomorphyLifting.T
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.da AutomorphyLifting.CommutingMatrixReducibility AutomorphyLifting.CuspidalInductionTower
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem aiE (S : Sp) {c : ℕ} {σ : Fin c → G} {A₀ : Cusp K (Fin n)} {A : Cusp K' (Fin n)} {χ : Cusp K' (Fin 1)}
    (fK : Fd K) (t : FieldTower₃ K K') (N : Nor K K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (uA₀ : A₀.Unitary) (uA : A.Unitary) (uχ : χ.Unitary) (b : IsWeakBaseChangeOf A₀ A)
    (sg : ∀ (h : K ≤ K') (hn : 0 < n) (κ : Hecke K') (B : Isob K), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      IsWeakAutomorphicInduction h {cf (A.tw κ) hn} B → B.card = 1) :
    ∃ B : Cusp K (Fin (n * c)), B.Unitary ∧ (IsUnitaryConjSelfDual A → IsUnitaryConjSelfDual χ → IsUnitaryConjSelfDual B) ∧
      (∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (e' : ℤ) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)), PolarisedDeformation.IsAttachedIntegerExponent χ ι e' (c1 θ) →
        TensorProductLifting.IsInd K K' σ θ W → IsRep (Gal K) W → ∀ e ρ, IsAttachedHalfExponent A₀ ι e ρ → IsAttachedHalfExponent B ι (e + 2 * e') (tn ρ W)) ∧
      (∀ φ : Qb →+* ℂ, B.inf (rsC K φ) = ∑ j, multisetSumset (A₀.inf (rsC K φ)) (χ.inf (rsC K' (φ.comp (σ j : Qb →+* Qb))))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal K' → (∀ g ∈ Gal K, Sph A (g • P) ∧ Sph χ (g • P)) → Sph B P := by
  obtain ⟨h, hn, b⟩ := b
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 uχ
  have uX := unit_one (hn := hn) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A κ uκ uA)
  have fx := fun g hg => conj_eq_self_of_weakBaseChange S N uA b (g := g) hg
  obtain ⟨B, I⟩ := exists_isAI_of_tower S t h N _ uX
  have R := reps_inv h1 h2
  let κ' := fun j => hcj κ (rs K' (σ j)⁻¹)
  have uκ' : ∀ j, BaseChangeAndInduction.UH (κ' j) := fun j x => uκ _
  have ecj : ∀ j, cjI (rs K' (σ j)⁻¹) {cf (A.tw κ) hn} = {cf (A.tw (κ' j)) hn} := fun j => by
    rw [show cjI _ {cf (A.tw κ) hn} = {cf ((A.tw κ).cj _) hn} from rfl, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, fx _ (inv_mem (h1 j))]
  have bc := I.wbc N R
  simp only [ecj] at bc
  obtain ⟨hB, B, rfl⟩ := one_of (sg h hn κ B rfl I.u I.ai) (N := n * c) (by
    rw [← ((S.wops K K' h B B _ 0).2 bc).2.1, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]; simp [mul_comm])
  have uB : B.Unitary := I.u _ (Multiset.mem_singleton_self _)
  have hc : 0 < c := Nat.pos_of_mul_pos_left hB
  have up := spherical_and_infinitesimal_up_tower S t h _ _ (unit_one uA₀) (unit_one uA) b
  refine ⟨B, uB, csd_of_isWeakInduction S fK uB I.ai, fun l _ ι e' θ W aχ iW rW e ρ aρ => ?_, fun φ => ?_,
    fun P hP i H => ⟨hP, I.sph P hP i (fun g hg Q hQ e π m => ?_) _ (Multiset.mem_singleton_self _)⟩⟩
  · obtain ⟨T, J⟩ := exists_isAI_of_tower S t h N _ (unit_one (hn := one_pos) uχ)
    have f := fr_ind S N h1 h2 iW rW aχ J.ai (J.wbc N R)
    have sa := eventually_satake_induction_eq_tensor S b I.ai J.ai
    obtain ⟨r, -, f'⟩ := HalfExponentBaseChange.isAttachedHalfExponent_iff.1 aρ
    have rt := ka.isRep_tensorRep r rW
    refine HalfExponentBaseChange.isAttachedHalfExponent_iff.2 ⟨rt, ka.sph_AE B, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps _ l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rt) (ka.hasFrobenius_tensorRep f' f)).2.1 _
      ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance sa).mono fun P hP e1 => ?_)⟩
    have e1 : satI _ (pt K P hP).v = AutomorphicTensorProduct.tens (satI _ (pt K P hP).v) (satI T (pt K P hP).v) := e1 hP
    rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at e1
    have := hP
    rw [tI, HalfExponentBaseChange.tF, HalfExponentBaseChange.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, e1, HalfExponentBaseChange.sq_add K hP, HalfExponentBaseChange.sq_two]
  · obtain ⟨_, -⟩ := fd_cm K' (ke.fieldTower_isUnramifiedCMField_and_le t fK).1
    have := I.inf (rsC K φ)
    rw [sum_emb h h1 h2] at this
    refine ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine ((Multiset.singleton_bind _ _).trans (inf_tw A κ _)).trans (congrArg (multisetSumset · _) ?_)
    refine ((Multiset.singleton_bind _ _).symm.trans (up.1 _)).trans ((Multiset.singleton_bind _ _).trans ?_)
    exact congrArg A₀.inf (RingHom.ext fun x => congrArg φ (mem_Gal.1 (h1 j) _ x.2))
  · subst e
    rw [Multiset.mem_singleton.1 m]
    exact (sph_tw (H g hg).1.2 (H g hg).2.2).1

theorem abelianInductionEveryRank_of_inS (I : PolarisedDeformation.IsobaricInputs) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) : AutomorphyLifting.E.T.AbelianInductionEveryRank := by
  intro l n c e' _ L M _ _ σ ι Φ₀ w θ W χ A ρ har fil hn hcsd hatt hee hinf hsph irrM
  have S : da.Sp := I.sp
  have tw : FieldTower₃ L M := har.twr
  have fdL := har.fdL
  have le : L ≤ M := har.le
  have N : da.Nor L M := fun g hg x hx => by
    have := mul_mem (har.comm g hg x (Gal_anti le hx)) hx
    simpa [mul_assoc] using this
  have hAu : A.Unitary := hcsd.1
  have h1 : ∀ j, σ j ∈ Gal L := fun j => (har.mem j).1
  have h2 := har.rep
  obtain ⟨A₁, uA₁, b1⟩ := ((hAt l n L ι A _ ρ).2 hn hAu hatt).2.2.2.2.2.2 M tw irrM
  have UA1 := hUp n L M A A₁ fdL tw hAu uA₁ b1
  obtain ⟨bb, hbb⟩ := fil.inf
  have hb1 : ∀ ψ, χ.inf (rsC M ψ) = {bb ψ} := fun ψ => (hbb ψ).1
  have sing : ∀ (h : L ≤ M) (hn : 0 < n) (κ : Hecke M) (B : AutomorphicTensorProduct.Isob L), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      AutomorphicTensorProduct.IsWeakAutomorphicInduction h {cf (A₁.tw κ) hn} B → B.card = 1 := by
    rintro h hn' κ B rfl uB ai
    have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 fil.conjSelfDual₂.1
    have uΨ := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A₁ κ uκ uA₁
    refine card_one S I.desc (cf (A₁.tw κ) hn') (da.unit_one uΨ) tw h N (fun φ => ?_) B uB ai
    obtain ⟨_, -⟩ := fd_cm M har.fdM
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, da.sum_emb h h1 h2]
    have t : ∀ j, BaseChangeAndInduction.isobaricInfinitesimalCharacter {cf (A₁.tw κ) hn'} (rsC M (Φ.comp (σ j : Qb →+* Qb))) =
        multisetSumset (A.inf (rsC L Φ)) {bb (Φ.comp (σ j : Qb →+* Qb))} := fun j => by
      refine ((Multiset.singleton_bind _ _).trans (da.inf_tw A₁ κ _)).trans ?_
      rw [hb1, UA1.2.2.1]
      exact congrArg (multisetSumset · _) (congrArg A.inf (RingHom.ext fun x => congrArg Φ (mem_Gal.1 (h1 j) _ x.2)))
    simp_rw [t]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2, hinf]
    exact apM_nodup _
  obtain ⟨B, -, cB, aB, iB, sB⟩ := aiE S fdL tw N h1 h2 hAu uA₁ fil.conjSelfDual₂.1 b1 sing
  have attB : IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) := by
    have := aB l ι e' θ W fil.att fil.ind fil.rep _ ρ hatt
    rwa [show hf n + 2 * (e' : ℤ) = hf (n * c) by simp only [hf]; omega] at this
  have hwt : B.Wt 0 := by
    refine (kb.weight_zero_iff_arith_progression_one B).2 fun φ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, iB Φ]
    simp_rw [hb1]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2, hinf]
  refine ⟨B, ⟨cB (UA1.2.1 hcsd) fil.conjSelfDual₂, hwt⟩, attB, fun P hP => sB P hP (fil.out P hP (by simp)).2.1 fun g _ => ?_⟩
  have hgP := WeilDeligneTheory.max_smul g hP
  exact ⟨(UA1.2.2.2.2.2.2 _).2.1 (hsph _ hgP), (fil.out _ hgP (by simp)).1⟩

end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
end
end

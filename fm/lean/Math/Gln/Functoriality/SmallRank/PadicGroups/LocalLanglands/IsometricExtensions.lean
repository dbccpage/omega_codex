import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.tr
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {x y : Pt} {e : x.K →+* y.K}

theorem ex_of (h : x.IsLocalExtension y) (he : x.IsExt y e) : WeilDeligneTheory.F.Ex (WeilDeligneTheory.F.inc h.1) e := (WeilDeligneTheory.F.isExt_iff h.1).1 he

theorem fr_one (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) :
    (letI := e.toAlgebra; Module.finrank x.K y.K) = 1 := by
  rw [WeilDeligneTheory.locDeg h he, hD, Subgroup.relIndex_self]

theorem bij (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) : Function.Bijective e :=
  ⟨e.injective, AutomorphicTensorProduct.surj_of_finrank_one e (fr_one h hD he)⟩

def eqv (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) : x.K ≃+* y.K := RingEquiv.ofBijective e (bij h hD he)
theorem eqv_apply (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (a : x.K) : eqv h hD he a = e a := rfl
theorem eqv_hom (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) : (eqv h hD he).toRingHom = e := RingHom.ext fun _ => rfl

theorem residueCard_eq_of_decomposition_eq₂ (h : x.IsLocalExtension y) (hD : x.D = y.D) : SymplecticTransfer.qv x.v = SymplecticTransfer.qv y.v := by
  have := q_eq h hD
  rw [BaseChangeAndInduction.q_pt, BaseChangeAndInduction.q_pt] at this
  simp only [SymplecticTransfer.qv]; exact_mod_cast this

theorem split_equiv_of_decomposition_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) :
    BaseChangeAndInduction.IsSplitCompletionIso (WeilDeligneTheory.F.inc h.1) x.v y.v (eqv (x := x) (y := y) h hD he) := ex_of h he

theorem tp (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (eqv h hD he) :=
  BaseChangeAndInduction.of_splE (split_equiv_of_decomposition_eq h hD he) (residueCard_eq_of_decomposition_eq₂ h hD)

theorem val_e (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (a : x.K) : Valued.v (e a) = Valued.v a :=
  BaseChangeAndInduction.valuation_isSplitCompletionIso (split_equiv_of_decomposition_eq h hD he) a

theorem tr_e (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (a : x.K) : x.tr y (e a) = a := by
  rw [WeilDeligneTheory.F.tr_eq h.1 (ex_of h he)]
  let _ := e.toAlgebra
  have : e a = algebraMap x.K y.K a := rfl
  rw [this, Algebra.trace_algebraMap, fr_one h hD he, one_smul]

theorem map_localReciprocity (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (w : x.W) (w' : y.W) (hw : (w : G) = w') :
    e (weilReciprocityMap x w : x.K) = weilReciprocityMap y w' := by
  have n := (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).norm x y h w w' hw
  rw [WeilDeligneTheory.F.localNorm_eq₂ h.1 (ex_of h he)] at n
  obtain ⟨a, ha⟩ := (bij h hD he).2 (weilReciprocityMap y w' : y.K)
  let _ := e.toAlgebra
  have : e a = algebraMap x.K y.K a := rfl
  rw [← ha, this, Algebra.norm_algebraMap, fr_one h hD he, pow_one] at n
  rw [n]; exact ha

theorem reciprocityChar_comp_equiv (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (ν : BaseChangeAndInduction.Chr y) :
    chQ x (BaseChangeAndInduction.cU (eqv h hD he) ν) = chQ y ν := by
  have hW := W_eq h hD
  funext g
  by_cases hg : g ∈ x.W
  · have hg' : g ∈ y.W := by change g ∈ WW y.k y.P; rw [← hW]; exact hg
    simp only [chQ, subgroupExtendByZero₃, dif_pos hg, dif_pos hg', MonoidHom.comp_apply]
    congr 2
    exact Units.ext (map_localReciprocity h hD he ⟨g, hg⟩ ⟨g, hg'⟩ rfl)
  · have hg' : g ∉ y.W := by change g ∉ WW y.k y.P; rw [← hW]; exact hg
    simp only [chQ, subgroupExtendByZero₃, dif_neg hg, dif_neg hg']

theorem nPsi_e (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (ψ : AddChar y.K Circle) :
    nPsi x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) = nPsi y ψ := by
  unfold nPsi
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro H b hb
    obtain ⟨a, rfl⟩ := (bij h hD he).2 b
    have := H a (by rwa [← val_e h hD he])
    simpa [AutomorphicRepresentationsGL.Ld.pψ, eqv_apply] using this
  · intro H a ha
    have := H (e a) (by rwa [val_e h hD he])
    simpa [AutomorphicRepresentationsGL.Ld.pψ, eqv_apply] using this

end LocalLanglandsCorrespondence.tr
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.tr
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement MeasureTheory
variable {x y : Pt} {e : x.K →+* y.K}

theorem isEps : IsEps deligneEpsilon := Classical.epsilon_spec ClassFieldsTheory.deligne41.1

theorem inducedChar_self {H H' : Subgroup G} (hH : H = H') (θ : G → ℂ) (hc : ∀ d ∈ H, ∀ g, θ (d * g * d⁻¹) = θ g)
    (h0 : ∀ g ∉ H, θ g = 0) : induceCharacter H H' θ = θ := by
  subst hH
  funext g
  unfold induceCharacter subgroupExtendByZero₃
  split_ifs with hg
  · have : Subsingleton (H ⧸ H.subgroupOf H) := ⟨fun a b => by
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (SetLike.coe_mem _))⟩
    beta_reduce
    rw [finsum_eq_single _ (QuotientGroup.mk (1 : H) : H ⧸ H.subgroupOf H) (fun i hi => absurd (Subsingleton.elim i _) hi)]
    set o := (QuotientGroup.mk (1 : H) : H ⧸ H.subgroupOf H).out
    have := hc ((o : G)⁻¹) (H.inv_mem o.2) g
    simpa [inv_inv] using this
  · exact (h0 g hg).symm

theorem inducedChar_eq_self_of_isChar (h : x.IsLocalExtension y) (hD : x.D = y.D) {n : ℕ} {θ : G → ℂ} (hθ : IsCh y.k y.P n θ) : induceCharacter x.W y.W θ = θ := by
  refine inducedChar_self (W_eq h hD) θ (fun d hd g => ?_) (fun g hg => ?_)
  · have hd' : d ∈ y.W := by change d ∈ WW y.k y.P; rw [← W_eq h hD]; exact hd
    exact character_decomposition.cls y n θ hθ d ((weil.le y).2 hd') g
  · obtain ⟨ρ, -, rfl⟩ := hθ
    have hg' : g ∉ WW y.k y.P := by rw [← W_eq h hD]; exact hg
    simp [ch, subgroupExtendByZero₃, hg']

theorem reciprocityChar_one_eq_trivial (x : Pt) : chQ x 1 = triv x.W := by
  funext g; simp [chQ, triv, subgroupExtendByZero₃]

theorem tate_one (x : Pt) (ψ : AddChar x.K Circle) (G0 : GoodPsi x ψ) :
    tate x 1 ψ (sd x ψ) = ((x.q : ℂ) ^ nPsi x ψ) * (((x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2) : ℝ) : ℂ) := by
  have c0 : cond x 1 = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u _ _ => rfl)
  rw [tate, if_pos c0, (psi'.sd x ψ G0).2]
  simp

variable (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) (ψ : AddChar y.K Circle) (G0 : GoodPsi y ψ)
include h hD he G0

theorem gx : GoodPsi x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) := BaseChangeAndInduction.goodPsi_pull (tp h hD he) G0

theorem eps_triv : deligneEpsilon x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) (sd x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ)) (triv x.W) =
    deligneEpsilon y ψ (sd y ψ) (triv y.W) := by
  have Gx := gx h hD he ψ G0
  rw [← reciprocityChar_one_eq_trivial x, ← reciprocityChar_one_eq_trivial y, isEps.one x _ _ 1 Gx (psi'.sd x _ Gx).1 continuous_const,
    isEps.one y ψ _ 1 G0 (psi'.sd y ψ G0).1 continuous_const, tate_one x _ Gx, tate_one y ψ G0, q_eq h hD,
    nPsi_e h hD he]

omit h hD he G0 in
theorem isCh_nsmul_triv (y : Pt) (m : ℕ) : IsCh y.k y.P m (m • triv y.W) := by
  refine ⟨1, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, ?_⟩
  funext g
  by_cases hg : g ∈ y.W <;> simp [ch, triv, subgroupExtendByZero₃, hg]

omit h hD he G0 in
theorem eps_zero' (x : Pt) (φ : AddChar x.K Circle) (G1 : GoodPsi x φ) :
    deligneEpsilon x φ (sd x φ) 0 = 1 := by
  have h0 : IsCh x.k x.P 0 0 := by simpa using isCh_nsmul_triv x 0
  have hd := (psi'.sd x φ G1).1
  have a := isEps.add x φ (sd x φ) 0 0 0 0 G1 hd h0 h0
  have ne := isEps.ne x φ (sd x φ) 0 0 G1 hd h0
  rw [add_zero] at a
  exact (mul_left_cancel₀ ne ((mul_one _).trans a)).symm

theorem epsilon_nsmul_triv (m : ℕ) : IsCh y.k y.P m (m • triv y.W) ∧
    deligneEpsilon x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) (sd x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ)) (m • triv y.W) =
      deligneEpsilon y ψ (sd y ψ) (m • triv y.W) := by
  have Gx := gx h hD he ψ G0
  have hic : ∀ n θ, IsCh y.k y.P n θ → IsCh x.k x.P n θ := fun n θ k => by rw [isCh_eq_of_le h hD]; exact k
  have et : deligneEpsilon x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) (sd x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ)) (triv y.W) =
      deligneEpsilon y ψ (sd y ψ) (triv y.W) := by
    have := eps_triv h hD he ψ G0
    rwa [show triv x.W = triv y.W from congrArg triv (W_eq h hD)] at this
  induction m with
  | zero => exact ⟨isCh_nsmul_triv y 0, by simp only [zero_smul]; rw [eps_zero' x _ Gx, eps_zero' y ψ G0]⟩
  | succ m ih =>
    obtain ⟨hm, em⟩ := ih
    have ht := WeilDeligneTheory.E.isCh_one_triv y
    refine ⟨isCh_nsmul_triv y (m + 1), ?_⟩
    rw [succ_nsmul, isEps.add x _ _ m 1 _ _ Gx (psi'.sd x _ Gx).1 (hic _ _ hm) (hic _ _ ht),
      isEps.add y ψ _ m 1 _ _ G0 (psi'.sd y ψ G0).1 hm ht, em, et]

theorem eps_e {n : ℕ} {f : G → ℂ} (hf : IsCh y.k y.P n f) :
    deligneEpsilon x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) (sd x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ)) f = deligneEpsilon y ψ (sd y ψ) f := by
  obtain ⟨hT, eT⟩ := epsilon_nsmul_triv h hD he ψ G0 n
  have Gx := gx h hD he ψ G0
  have rel : ∀ b, ψ b = AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ (x.tr y b) := fun b => by
    obtain ⟨a, rfl⟩ := (bij h hD he).2 b
    rw [tr_e h hD he]; rfl
  have hi := isEps.ind x y _ ψ _ _ n f _ h Gx rel (psi'.sd x _ Gx).1 (psi'.sd y ψ G0).1 hf hT
  rw [inducedChar_eq_self_of_isChar h hD hf, inducedChar_eq_self_of_isChar h hD hT, eT] at hi
  have ne := isEps.ne y ψ (sd y ψ) n _ G0 (psi'.sd y ψ G0).1 hT
  exact mul_right_cancel₀ ne (hi.trans (mul_comm _ _))

omit h hD he G0 in
theorem exists_isCh_mul_segG {f : G → ℂ} (hf : IsIrr y.k y.P f) (s : ℂ) : ∃ m, IsCh y.k y.P m (f * abstractSegmentChar (nrm y.k y.P) 0 s) := by
  obtain ⟨m, ρ, hs, -, -, rfl⟩ := hf
  have e1 : abstractSegmentChar (nrm y.k y.P) 0 s = nrm y.k y.P s := by simp [abstractSegmentChar]
  exact ⟨m, twR (weilNormHom weil y s) ρ, WeilDeligneTheory.Smooth.tw weil hs s, by rw [e1, character_twist_weilNormHom weil y ρ s]⟩

theorem gD_eqv_transport : gD x (AutomorphicRepresentationsGL.Ld.pψ (eqv h hD he) ψ) = gD y ψ := by
  funext θ
  rw [deligneGamma_eq_abstract, deligneGamma_eq_abstract, isIrr_eq' h hD, nrm_eq h hD, Phi_eq h hD, inertia_eq_of_decomposition_eq h hD, q_eq h hD]
  refine congrFun (abstractDeligneGamma_congr fun f hf s => ?_) θ
  obtain ⟨m, hm⟩ := exists_isCh_mul_segG hf s
  exact eps_e h hD he ψ G0 hm

end LocalLanglandsCorrespondence.tr
end
end

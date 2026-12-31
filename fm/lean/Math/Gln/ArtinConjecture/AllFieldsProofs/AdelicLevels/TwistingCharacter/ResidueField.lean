import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.MovingElement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.Res
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_pow_lt {a b : PadicHodge.Qp p} (h : ‖a - b‖ < 1) (hb : ‖b‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  have ha : ‖a‖ ≤ 1 := by
    rw [show a = (a - b) + b by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hb)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ih ha
    · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _) h

theorem norm_gal (s : PadicHodge.Γ p) (x : PadicHodge.Qp p) : ‖s x‖ = ‖x‖ :=
  (PadicHodge.isometry_gal s).norm_map_of_map_zero (map_zero _) x

theorem deg_two {a b c : PadicHodge.Γ p} (ha : PadicHodge.Deg a 1 0) (hb : PadicHodge.Deg b 1 0) (hc : PadicHodge.Deg c 0 0) :
    PadicHodge.Deg (a * b * c) 2 0 := fun x hx => by
  have h1 := hc x hx
  simp only [pow_zero, pow_one] at h1
  have h2 := hb x hx
  simp only [pow_zero, pow_one] at h2
  have h3 := ha (x ^ p) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
  simp only [pow_zero, pow_one] at h3
  rw [pow_zero, pow_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, pow_two p, pow_mul,
    show a (b (c x)) - (x ^ p) ^ p = a (b (c x - x)) + a (b x - x ^ p) + (a (x ^ p) - (x ^ p) ^ p) by
      simp only [map_sub]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h3)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_gal, norm_gal]; exact h1
  · rw [norm_gal]; exact h2

theorem exists_frob_two (C : Const p) : ∃ S : PadicHodge.Γ p, PadicHodge.Deg S 2 0 ∧ S (C.B.j C.B.root) = C.B.j C.B.root ∧
    (p : ℤ_[p]) ∣ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL S : ℤ_[p]) - 1 := by
  obtain ⟨a, ha⟩ := PhiModuleTheory.G.FrobeniusAtLevel.ex_frob (p := p)
  have d := PhiModuleTheory.G.FrobeniusDegreeOpen.deg_frob ha
  let v := cyclotomicCharacter (PadicAlgCl p) p (a * a).toRingEquiv
  obtain ⟨g, hg, e⟩ := Cheb.padicCyclotomicCharacter_surjOn_inertia (C.B.toZ.char_inducedPlace 1) v⁻¹
  obtain ⟨s, rfl⟩ := (C.B.toZ.mem_D_inducedPlace 1).1 ((C.B.toZ.inducedPlace 1).I_le_D hg)
  have hs : PadicHodge.Deg s 0 0 := (C.B.toZ.loc_mem_I 1 s).1 hg
  refine ⟨a * a * s, deg_two d d hs, ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, RootFixingElement.fixes_root C.B hs, AlgEquiv.mul_apply]
    obtain ⟨g, -, hg⟩ := C.B.dec₀_spec a
    rcases C.B.root_cases g with r | r
    · rw [← hg, r, ← hg, r]
    · rw [← hg, r, map_neg, map_neg, ← hg, r, map_neg, neg_neg]
  · have e' : cyclotomicCharacter (PadicAlgCl p) p s.toRingEquiv = v⁻¹ := by
      rw [← e, ← C.B.toZ.eps_dec 1 s, C.B.toZ.dec_apply, ArtinSoluble.eps]
      simp
      rfl
    have : ArtinAllFields.EF.EveryFieldAutomorphy.epsL (a * a * s) = 1 := by
      change cyclotomicCharacter (PadicAlgCl p) p (a * a * s).toRingEquiv = 1
      rw [show (a * a * s).toRingEquiv = (a * a).toRingEquiv * s.toRingEquiv from rfl, map_mul, e']
      exact mul_inv_cancel v
    simp [this]

theorem fixed_emb {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (hk : IsGround C k) {S : PadicHodge.Γ p}
    (h : S (C.B.j C.B.root) = C.B.j C.B.root) (he : (p : ℤ_[p]) ∣ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL S : ℤ_[p]) - 1)
    (σ : k →+* PadicHodge.Qp p) (x : k) : S (σ x) = σ x := by
  have := hk.abelian
  have : IsGalois ℚ k := inferInstance
  obtain ⟨g, hg, hS⟩ := C.B.dec₀_spec S
  have m : g ∈ DworkFamily.St.Gal k := by
    have m := (hk.loc 1 S).2 ⟨h, he⟩
    rw [C.B.dec_one, hg] at m
    simp [LimitField.ofField] at m
    exact m
  let φ : k →+* PadicHodge.Qp p := C.B.j.comp (algebraMap k Qb)
  letI : Algebra k (PadicHodge.Qp p) := φ.toAlgebra
  have : IsScalarTower ℚ k (PadicHodge.Qp p) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have e : σ x = φ ((σ.toRatAlgHom.restrictNormal k) x) :=
    (AlgHom.restrictNormal_commutes (σ.toRatAlgHom.comp (AlgHom.id ℚ k)) k x).symm
  rw [e]
  change S (C.B.j _) = C.B.j _
  rw [← hS]
  exact congrArg C.B.j (((IntermediateField.mem_fixingSubgroup_iff _ _).1 m) _ ((σ.toRatAlgHom.restrictNormal k) x).2)

theorem lAt_cong {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (hk : IsGround C k)
    (σ : k →+* PadicHodge.Qp p) (x : WeilDeligneTheory.IdeleGroup₄ k) (n : ‖(WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p)‖ = 1) :
    ‖(WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p) ^ (p ^ 2 - 1) - 1‖ < 1 := by
  obtain ⟨S, d, r, e⟩ := exists_frob_two C
  obtain ⟨v, t, ht⟩ := WeilDeligneTheory.R.exists_ellAdicCharacterLocal σ
  have h2 : WeilDeligneTheory.R.ExtendsEmbeddingToCompletion σ (S.toRingEquiv.toRingHom.comp t) :=
    ⟨(PadicHodge.isometry_gal S).continuous.comp ht.1, RingHom.ext fun y => (congrArg S (DFunLike.congr_fun ht.2 y)).trans (fixed_emb hk r e σ y)⟩
  have fx : S (WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p) = WeilDeligneTheory.R.lAt σ x := by
    conv_lhs => rw [ht.lAt x]
    exact (h2.lAt x).symm
  have := d _ n.le
  rw [fx, pow_zero, pow_one] at this
  have q : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e2 : (WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p) - (WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p) ^ p ^ 2
      = -((WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p) * ((WeilDeligneTheory.R.lAt σ x : PadicHodge.Qp p) ^ (p ^ 2 - 1) - 1)) := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel q]; ring
  rwa [e2, norm_neg, norm_mul, n, one_mul] at this

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.Res

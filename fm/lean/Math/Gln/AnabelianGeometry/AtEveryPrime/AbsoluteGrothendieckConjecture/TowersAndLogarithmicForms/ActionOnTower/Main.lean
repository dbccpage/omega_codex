import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.OpenStabilizers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.CoordinateChange

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_coordinate_of_extended_action_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) {T : PreAtEveryPrime A} {ac : ArithSemidirectProduct₂AtEveryPrime A →* RingAut T.KK} (h : e3_Ext_atEveryPrime T ac) :
    ∃ φ, e3_Crd_atEveryPrime T ac φ := by
  have hfd := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime (V := ⊤) isOpen_univ
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  have hq := Subgroup.quotient_finite_of_isOpen T.D h.opn
  have hfin : (Set.range fun d : X.F => (ac.comp SemidirectProduct.inl) d T.x).Finite := by
    refine (Set.finite_range fun c : X.F ⧸ T.D => ac (SemidirectProduct.inl c.out) T.x).subset ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul T.D d
    refine ⟨(d : X.F ⧸ T.D), ?_⟩
    show ac (SemidirectProduct.inl (d : X.F ⧸ T.D).out) T.x = ac (SemidirectProduct.inl d) T.x
    rw [hu, e3_ac_mul_atEveryPrime, ← towerAction_eq_extended_action_inl_atEveryPrime h u.2]
    congr 1
    exact (T.M ⊤).algebraMap_mem RatFunc.X u ⟨u.2, trivial⟩
  obtain ⟨y, hy, hyf⟩ := e3_fixed_tr (K := Qb p) (ac.comp SemidirectProduct.inl) T.x hx hfin
  have hyM : y ∈ T.M ⊤ := fun d hd => by rw [towerAction_eq_extended_action_inl_atEveryPrime h hd.1]; exact hyf d
  obtain ⟨φ, hφ, hB⟩ := e3_coord (T.M ⊤) y hyM hy
  refine ⟨φ, fun d r => ?_, hB⟩
  have e := ratFunc_ringHom_ext_const_X ((ac (SemidirectProduct.inl d) : T.KK →+* T.KK).comp (φ : RatFunc (Qb p) →+* T.KK))
    (φ : RatFunc (Qb p) →+* T.KK)
    (fun c => by
      show ac (SemidirectProduct.inl d) (φ _) = φ _
      rw [φ.commutes]; exact e3_ac_const_atEveryPrime h d c)
    (by
      show ac (SemidirectProduct.inl d) (φ _) = φ _
      rw [hφ]; exact hyf d)
  exact congrArg (fun ψ : RatFunc (Qb p) →+* T.KK => ψ r) e

variable (p) in
theorem existsFullTower_of_galoisTheory_of_conjugation_atEveryPrime (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p) (hPnt : Pnt_Cut_atEveryPrime p) (hC : Cus_Cut_atEveryPrime p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hOm : DifferentialOfCharacterAtEveryPrime p) (hConj : ConjugationStatementAtEveryPrime p) : ExistsFullTowerAtEveryPrime p := by
  rintro X A ⟨T, hT, hB⟩ h81 h82 h82b
  have H : e3_Hyp_atEveryPrime X A := ⟨hGal, hOm, hConj, h82⟩
  have h : e3_Ext_atEveryPrime T (e3_act_atEveryPrime H T hT hB) :=
    ⟨e3_faith_atEveryPrime H hGi h81 T hT hB, fun f => (e3_ψ_good_atEveryPrime H T hT hB f).1, e3_cont_atEveryPrime H T hT hB,
      fun e z => congrArg (fun ψ : T.KK →+* T.KK => ψ z) (e3_nat_atEveryPrime H T hT hB e), h81 T hT hB⟩
  have hb : e3_B_atEveryPrime T := h82b T hT hB
  obtain ⟨φ, hφ⟩ := exists_coordinate_of_extended_action_atEveryPrime hGal h
  refine ⟨e3_new_atEveryPrime hGi hC h hb hφ, rfl, e3_tower_atEveryPrime hGal hOm hPnt hGi hC h hb hφ hT, fun c t => ?_, fun O => ?_⟩
  · simpa only [e3_new_mv_atEveryPrime h hφ] using existsUnique_place_extended_stabilizer_eq_cyc_atEveryPrime hGi hC h hb c t
  · simpa only [e3_new_mv_atEveryPrime h hφ] using extended_stabilizer_trivial_or_eq_cyc_conj_atEveryPrime hGi hC h hb O

end

end AbsoluteGrothendieck.CrossedProductTowers.E3

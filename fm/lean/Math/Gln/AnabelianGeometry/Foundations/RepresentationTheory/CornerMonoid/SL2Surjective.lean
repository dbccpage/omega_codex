import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.MatrixRepresentations
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CornerTopology

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps Filter

theorem quotient_pow_mk_eq_of_le {W : Type} [CommRing W] (p : W) {m κ : ℕ} (h : κ ≤ m) (x y : W)
    (hxy : Ideal.Quotient.mk (Ideal.span {p ^ m}) x = Ideal.Quotient.mk (Ideal.span {p ^ m}) y) :
    Ideal.Quotient.mk (Ideal.span {p ^ κ}) x = Ideal.Quotient.mk (Ideal.span {p ^ κ}) y := by
  rw [Ideal.Quotient.eq] at hxy ⊢
  exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow p h) hxy

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J) (hT : TgtV Mv)
  [hF : Fact (IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j))]
  [hfin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)]

theorem idempotent_target_mem_wordClosure : FFv Mv (GapLetters X) (fun κ => JointTargetComponent (MinRankIdempotent H j κ) j) :=
  wordClosure_target_component H.hd H.hu H.ht H.hv ch la H.hch H.hla (Slj X j) j (GapLetters X) (fun d hd => hd.1) _
    (minRankIdempotent_spec H j).1

include hT in
theorem finrank_range_targetComponent_eq_two : Module.finrank (PowerQuotientRing W0 (p : W0) 1)
    (LinearMap.range ((fun κ => JointTargetComponent (MinRankIdempotent H j κ) j) 1)) = 2 := by
  haveI : IsLocalRing (PowerQuotientRing W0 (p : W0) 1) := (H.hf0 1 le_rfl).2
  have := idempotentTargetRank_eq_two H j hT
  rw [← this, Module.finrank_eq_card_basis (IdempotentTargetBasis H j 1), Fintype.card_fin]

theorem det_toLin_targetBasisFinTwo_eq_one (s' : Matrix.SpecialLinearGroup (Fin 2) W0) (κ : ℕ) :
    LinearMap.det (Matrix.toLin (TargetBasisFinTwo H j hT κ) (TargetBasisFinTwo H j hT κ)
      ((s' : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})))) = 1 := by
  rw [LinearMap.det_toLin, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.SpecialLinearGroup.det_coe, map_one]

theorem exists_cornerGroup_val_eq_corner_jointWordImage (V : List (LetterTuple X)) (hVne : V ≠ []) (hVS : ∀ d ∈ V, d ∈ Slj X j) :
    ∃ h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j), ∀ κ,
      h.val.val κ = MinRankIdempotent H j κ * JointWordImage H κ V * MinRankIdempotent H j κ := by
  obtain ⟨he, hee, -⟩ := minRankIdempotent_spec H j
  have hG := isMinimalIdempotentFamily_minRankIdempotent H j
  have hz := FinitePowFactorialPeriod.FFa_of_word (JointWordImage H) (Slj X j) V hVne hVS
  have hg'f : FFa (JointWordImage H) (Slj X j) (fun κ => MinRankIdempotent H j κ * JointWordImage H κ V * MinRankIdempotent H j κ) :=
    FinitePowFactorialPeriod.FFa_mul_of_FFa _ _ hG.1 _ _ (FinitePowFactorialPeriod.FFa_mul_of_FFa _ _ hG.1 _ _ he hz) he
  have hg'u : ∀ κ, MinRankIdempotent H j κ * (MinRankIdempotent H j κ * JointWordImage H κ V * MinRankIdempotent H j κ) * MinRankIdempotent H j κ =
      MinRankIdempotent H j κ * JointWordImage H κ V * MinRankIdempotent H j κ := fun κ => by
    rw [show MinRankIdempotent H j κ * (MinRankIdempotent H j κ * JointWordImage H κ V * MinRankIdempotent H j κ) * MinRankIdempotent H j κ =
      (MinRankIdempotent H j κ * MinRankIdempotent H j κ) * JointWordImage H κ V * (MinRankIdempotent H j κ * MinRankIdempotent H j κ) by
        simp only [mul_assoc], hee κ]
  exact ⟨⟨⟨_, wordClosure_mono _ (Set.subset_univ _) _ hg'f, hg'u⟩, hg'f⟩, fun κ => rfl⟩

theorem exists_cornerTargetMatrixHom_map_quotient_eq (s' : Matrix.SpecialLinearGroup (Fin 2) W0) (κ : ℕ) :
    ∃ h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j),
      (CornerTargetMatrixHom H j hT h).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) =
        (s' : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) := by
  obtain ⟨gv, hgv, hgva⟩ := hT.2 _ (idempotent_target_mem_wordClosure H j) (jointTargetComponent_minRankIdempotent_mul_self H j j) (finrank_range_targetComponent_eq_two H j hT) κ _
    (det_toLin_targetBasisFinTwo_eq_one H j hT s' κ)
  obtain ⟨v, hv, hvS, hvE⟩ := hgv κ
  have hVne : v.map (LetterLiftAt j) ≠ [] := by simpa using hv
  have hVS : ∀ d ∈ v.map (LetterLiftAt j), d ∈ Slj X j := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact letterLiftAt_mem j d' (hvS d' hd')
  obtain ⟨h, hh⟩ := exists_cornerGroup_val_eq_corner_jointWordImage H j _ hVne hVS
  refine ⟨h, ?_⟩
  rw [← cornerTargetMatrixHom_spec, ← LinearMap.toMatrix_toLin (TargetBasisFinTwo H j hT κ) (TargetBasisFinTwo H j hT κ)
    ((s' : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})))]
  congr 1
  have hVj : (v.map (LetterLiftAt j)).map (prj X j) = v := by
    rw [List.map_map]
    have : prj X j ∘ LetterLiftAt j = id := funext (letterLiftAt_j j)
    rw [this, List.map_id]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [← hgva x]
  have hx : JointTargetComponent (MinRankIdempotent H j κ) j x = x := by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, ← Module.End.mul_apply, jointTargetComponent_minRankIdempotent_mul_self H j j κ]
  show (JointTargetComponent (MinRankIdempotent H j κ) j * JointTargetComponent (h.val.val κ) j) x = _
  rw [hh κ, jointTargetComponent_mul, jointTargetComponent_mul, Pi.mul_apply, Pi.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, Module.End.mul_apply, hx, ← Module.End.mul_apply (JointTargetComponent (MinRankIdempotent H j κ) j),
    jointTargetComponent_minRankIdempotent_mul_self H j j κ]
  congr 1
  apply Subtype.ext
  rw [hvE κ le_rfl]
  show Mv.ModelWordOperator κ ((v.map (LetterLiftAt j)).map (prj X j)) x = _
  rw [hVj]

theorem cornerTargetMatrixHom_map_quotient_congr (h h' : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) (κ : ℕ)
    (hh : h.val.val κ = h'.val.val κ) :
    (CornerTargetMatrixHom H j hT h).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) =
      (CornerTargetMatrixHom H j hT h').map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) := by
  rw [← cornerTargetMatrixHom_spec H j hT h κ, ← cornerTargetMatrixHom_spec H j hT h' κ]
  simp only [hh]

theorem exists_cornerTargetMatrixHom_eq_specialLinear (s' : Matrix.SpecialLinearGroup (Fin 2) W0) :
    ∃ h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j),
      CornerTargetMatrixHom H j hT h = (s' : Matrix (Fin 2) (Fin 2) W0) := by
  have hl : ∀ κ : ℕ, ∃ h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j),
      (CornerTargetMatrixHom H j hT h).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) =
        (s' : Matrix (Fin 2) (Fin 2) W0).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) :=
    fun κ => exists_cornerTargetMatrixHom_map_quotient_eq H j hT s' κ
  choose hs hspec using hl
  obtain ⟨φ, hφ, h, hev⟩ := cornerGroup_exists_subseq_eventually_eq (ph := JointWordImage H) (Sl := Slj X j) (e := MinRankIdempotent H j)
    (isMinimalIdempotentFamily_minRankIdempotent H j) hs
  refine ⟨h, ?_⟩
  apply matrix_eq_of_forall_map_quotient_pow_eq₂ H.hc0
  intro κ
  obtain ⟨n, hn1, hn2⟩ := ((hev κ).and (eventually_ge_atTop κ)).exists
  have hle : κ ≤ φ n := le_trans hn2 (hφ.id_le n)
  rw [cornerTargetMatrixHom_map_quotient_congr H j hT h (hs (φ n)) κ hn1.symm]
  ext a b
  exact quotient_pow_mk_eq_of_le (p : W0) hle _ _ (congrFun (congrFun (hspec (φ n)) a) b)

end

end Hzk
end G
end PadicSections

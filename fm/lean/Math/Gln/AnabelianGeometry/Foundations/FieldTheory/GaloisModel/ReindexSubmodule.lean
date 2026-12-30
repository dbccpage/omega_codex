import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ReindexWords

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem map_map_comp_equiv_symm_eq {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (u : List (ι → ℕ)) :
    (u.map (fun d j => d (e.symm j))).map (fun d i => d (e i)) = u := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id u]
  refine List.map_congr_left fun d _ => ?_
  funext i
  simp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ist : Idx X.J X.t) (b : ℕ)
  (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (κ : ℕ) [IsLocalRing (Wkk X om (κ + 1))]
  [Algebra (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt]
  (hq : qq X = Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1))))
  (hL : ((IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1)))
      {rd κ (Gt.D (κ + 1)).y} : IntermediateField _ Kt) : Set Kt) =
      (IntermediateField.adjoin X.k {yt} : IntermediateField X.k Kt))
  (D0 : Polynomial (Wkk X om (κ + 1)))

theorem coverLevelData_submodule_eq_reindex (hH : ∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ))
    (n0 : ℕ) (x0 : Idx X.J X.t → ℕ) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).NN n0 (fun j => x0 ((IndexEquivFin X).symm j)) = NNt X om Gt ist κ n0 x0 := by
  have hE := coverLevelData_thetaFixedPoints_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 hH n0 x0
  have hq' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q = qq X := hq.symm
  unfold FrobeniusLevelData.NN NNt
  rw [hE, hq']
  refine congrArg (fun S : Set (Gt.A (κ + 1)) => ThetaFixedPoints X om Gt ist κ n0 x0 ∩
    ((Submodule.span (Wkk X om (κ + 1)) S : Submodule (Wkk X om (κ + 1)) (Gt.A (κ + 1))) :
      Set (Gt.A (κ + 1)))) ?_
  ext z
  constructor
  · rintro ⟨et, het, u, u', hd, hp, hz⟩
    refine ⟨et, het, u.map (fun d i => d (IndexEquivFin X i)), u'.map (fun d i => d (IndexEquivFin X i)),
      ?_, hp.map _, ?_⟩
    · intro d hd' j
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd'
      exact hd d0 hd0 _
    · exact hz.trans (congrArg₂ (· - ·) (coverLevelData_wordOperator_eq_reindex X om Gt Kt yt ist b rd act hu κ hq hL D0 hH u et)
        (coverLevelData_wordOperator_eq_reindex X om Gt Kt yt ist b rd act hu κ hq hL D0 hH u' et))
  · rintro ⟨et, het, u, u', hd, hp, hz⟩
    refine ⟨et, het, u.map (fun d j => d ((IndexEquivFin X).symm j)),
      u'.map (fun d j => d ((IndexEquivFin X).symm j)), ?_, hp.map _, ?_⟩
    · intro d hd' j
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd'
      exact hd d0 hd0 _
    · refine hz.trans ?_
      rw [coverLevelData_wordOperator_eq_reindex X om Gt Kt yt ist b rd act hu κ hq hL D0 hH, coverLevelData_wordOperator_eq_reindex X om Gt Kt yt ist b rd act hu κ hq hL D0 hH]
      exact congrArg₂ (fun v w => TwI X om Gt κ v et - TwI X om Gt κ w et)
        (map_map_comp_equiv_symm_eq (IndexEquivFin X) u).symm (map_map_comp_equiv_symm_eq (IndexEquivFin X) u').symm

end Hzk
end G
end PadicSections

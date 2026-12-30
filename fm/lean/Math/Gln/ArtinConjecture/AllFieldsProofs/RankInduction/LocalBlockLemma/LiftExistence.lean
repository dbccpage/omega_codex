import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.SmallExtensionLift

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.CandidateLiftErased Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n b : ℕ}
variable {B T : Type} [CommRing B] [CommRing T] [IsCNL B] [IsCNL T]
variable {O : Type} [CommRing O] [IsScal p O] [Algebra O B] [Algebra O T]
variable {f : B →+* T} {Pc : Loc D.K n B} {P : Loc D.K n T} (H : BlockCandidateLiftData D n b f Pc P)
  {ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B}
include H

omit H in
theorem across_of_wt {v : WildPrime D.K} {i k : Fin (n + 1)} (o : Out (up v.1) i k)
    (w : (blk D b).wt v i = none ∨ (blk D b).wt v k = none) : Across (Zer D b v) i k := by
  have ne : i.1 ≠ k.1 := by
    have o' := out_iff.1 o
    split_ifs at o' <;> omega
  by_cases hv : v ∈ DistinguishedWildPrimes D
  · have hw : (i.1 < b ∨ b + 2 * D.b < i.1) ∨ (k.1 < b ∨ b + 2 * D.b < k.1) := by
      simp only [ArtinAllFields.EF.RankInduction₂.blk, Const.N] at w
      rcases w with w | w
      · left; by_contra c; rw [if_pos ⟨hv, by omega, by omega⟩] at w; exact Option.some_ne_none _ w
      · right; by_contra c; rw [if_pos ⟨hv, by omega, by omega⟩] at w; exact Option.some_ne_none _ w
    simp only [Zer, if_pos hv]
    by_cases lt : i.1 < k.1
    · by_cases hi : i.1 < b
      · exact ⟨i.1, .inl hi, by omega⟩
      · exact ⟨k.1 - 1, .inr (by omega), by omega⟩
    · by_cases hk : k.1 < b
      · exact ⟨k.1, .inl hk, by omega⟩
      · exact ⟨i.1 - 1, .inr (by omega), by omega⟩
  · simp only [Zer, if_neg hv]
    exact ⟨min i.1 k.1, trivial, by omega⟩

theorem BlockCandidateLiftData.eq_zero_of_blockTri_candidate (r : B) (hr : BlockTri D b (cand Pc ℓ) r) : r = 0 := by
  cases hr with
  | tri v g i k o w => exact H.mat_zero o (across_of_wt o w) g
  | chr v g i w =>
    show mat Pc ℓ v g i i - Pc.δ v g i = 0
    rw [H.mat_diag]; exact H.equation_eq_zero₂ _ (.chr v g i w)
  | tors v g j hg w => exact H.equation_eq_zero₂ _ (.tors v g j hg w)

theorem BlockCandidateLiftData.candidate_coord_mem_maximalIdeal (mPc : ∀ a, Pc.co a ∈ maximalIdeal B) (mP : ∀ a, P.co a ∈ maximalIdeal T)
    (hℓ : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2) (a : LCo D.K n) :
    (cand Pc ℓ).co a ∈ maximalIdeal B := by
  rcases a with a | j | ⟨v, g, ⟨i, k⟩ | j⟩
  · exact mPc (.par a)
  · exact mPc (.t j)
  · exact H.mat_res mP hℓ v g i k
  · exact mPc (.c v g (.e j))

theorem BlockCandidateLiftData.isLoc_map_candidate {C : Type} [CommRing C] [IsCNL C] (φ : B →+* C) (hφ : Function.Surjective φ)
    (h1 : ∀ x, φ (ℓ x 1) = 0) (hc : ∀ x, IsCont B (ℓ x))
    (hU : ∀ (x : Pos D n b) g h, φ (bad Pc ℓ x.1.1 g h x.1.2.1 x.1.2.2) = 0) : IsLoc ((cand Pc ℓ).map φ) := by
  have mn (v : WildPrime D.K) (g) (j : Fin n) : minor Pc.t j (mat Pc ℓ v g) = minor Pc.t j (Pc.c v g).y := by
    rw [← minor_eraseMat_of_blockTri (H.blockTri_mat v g), H.eraseMat_mat, minor_eraseMat_of_blockTri (H.blockTri_c v g)]
  have dfe (v : WildPrime D.K) (g h) (j : Fin n) :
      defect Pc.t j (mat Pc ℓ v g) (mat Pc ℓ v h) = defect Pc.t j (Pc.c v g).y (Pc.c v h).y := by
    rw [← defect_eraseMat_of_blockTri (H.blockTri_mat v g) (H.blockTri_mat v h), H.eraseMat_mat, H.eraseMat_mat,
      defect_eraseMat_of_blockTri (H.blockTri_c v g) (H.blockTri_c v h)]
  have ea (v : WildPrime D.K) (g) (j : Fin n) : El.a Pc.t ((cand Pc ℓ).c v g) j = El.a Pc.t (Pc.c v g) j := by
    simp only [El.a, cand, mn]
  have ed (v : WildPrime D.K) (g) : (toMat Pc.t (mat Pc ℓ v g)).det = (toMat Pc.t (Pc.c v g).y).det := by
    rw [← det_toMat_eraseMat_of_blockTri (H.blockTri_mat v g), H.eraseMat_mat, det_toMat_eraseMat_of_blockTri (H.blockTri_c v g)]
  refine ⟨fun v i => ⟨fun g h => ?_, ?_, fun g hg => ?_⟩, fun v => ⟨?_, fun g h => ?_, ?_⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩
  · exact (congrArg φ ((H.candidateIsLoc.chr v i).mul g h)).trans (map_mul φ _ _)
  · exact isCont_ringHom φ hφ (H.candidateIsLoc.chr v i).cont
  · exact (congrArg φ ((H.candidateIsLoc.chr v i).tors g hg)).trans (map_one φ)
  · refine El.ext ?_ (funext fun j => ?_)
    · ext i k
      show φ (mat Pc ℓ v 1 i k) = (1 : Mat n C) i k
      rw [H.mat_one φ h1]; simp [Matrix.one_apply, apply_ite φ]
    · show φ ((Pc.c v 1).e j) = 0
      rw [(H.candidateIsLoc.comp v).one]; simp
  · show ((cand Pc ℓ).c v (g * h)).map φ = groupLaw₂ (φ ∘ Pc.t) (((cand Pc ℓ).c v g).map φ) (((cand Pc ℓ).c v h).map φ)
    rw [← map_groupMul]
    refine El.ext ?_ (funext fun j => congrArg φ ?_)
    · ext i k
      show φ (mat Pc ℓ v (g * h) i k) = φ (triangularAlgebraMul Pc.t (mat Pc ℓ v g) (mat Pc ℓ v h) i k)
      have := H.bad_mem (U := RingHom.ker φ) hU v g h i k
      rw [bad, Matrix.sub_apply, RingHom.mem_ker, map_sub] at this
      exact (sub_eq_zero.1 this).symm
    · show (Pc.c v (g * h)).e j = _
      rw [(H.candidateIsLoc.comp v).mul]
      simp only [groupLaw₂, cand, dfe, mn]
  · rintro (⟨i, k⟩ | j)
    · have e : (fun g => ElementCoordinate.val (((cand Pc ℓ).map φ).c v g) (.y i k)) =
          fun g => φ (mat Pc ℓ v g i k) + -((1 : Mat n C) i k) := by
        funext g; simp [ElementCoordinate.val, cand, sub_eq_add_neg]
      show IsCont C fun g => ElementCoordinate.val (((cand Pc ℓ).map φ).c v g) (.y i k)
      rw [e]; exact (isCont_ringHom φ hφ (H.cont_mat hc v i k)).add (.const _)
    · exact isCont_ringHom φ hφ ((H.candidateIsLoc.comp v).cont (.e j))
  · show (toMat (φ ∘ Pc.t) ((mat Pc ℓ v g).map φ)).det = 1
    rw [← map_toMat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ed, (H.candidateIsLoc.tors v g hg).1, map_one]
  · show El.a (φ ∘ Pc.t) (((cand Pc ℓ).c v g).map φ) j = 1
    have : φ (El.a Pc.t ((cand Pc ℓ).c v g) j) = El.a (φ ∘ Pc.t) (((cand Pc ℓ).c v g).map φ) j := by
      simp [El.a, map_minor]
    rw [← this, ea, (H.candidateIsLoc.tors v g hg).2 j, map_one]

theorem BlockCandidateLiftData.exists_lift (hp : (p : B) ∈ maximalIdeal B) (mPc : ∀ a, Pc.co a ∈ maximalIdeal B)
    (mP : ∀ a, P.co a ∈ maximalIdeal T) (L : ∀ v : WildPrime D.K, LocBasis v.1) :
    ∃ o : Pos D n b → B, (∀ x, f (o x) = 0) ∧
      ∀ (u0 : Pos D n b → B) (u : ∀ x : Pos D n b, Fin (x.1.1.1.place.locDeg D.K.G + 1) → B),
        (∀ x, f (u0 x) = (P.c x.1.1 (L x.1.1).s).y x.1.2.1 x.1.2.2) →
        (∀ x j, f (u x j) = (P.c x.1.1 ((L x.1.1).g j)).y x.1.2.1 x.1.2.2) →
        ∀ {C : Type} [CommRing C] [IsCNL C] (φ : B →+* C), Function.Surjective φ → (∀ x, φ (o x) = 0) →
          ∃ ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B, IsLoc ((cand Pc ℓ).map φ) ∧
            (∀ a, (cand Pc ℓ).co a ∈ maximalIdeal B) ∧
            ∀ x, ℓ x (L x.1.1).s = u0 x ∧ ∀ j, ℓ x ((L x.1.1).g j) = u x j := by
  classical
  obtain ⟨σ, σ0, fσ, cσ⟩ := exists_section H.surj fun a ha x hx => H.kill ha hx
  let ℓ₀ : ∀ x : Pos D n b, Dec x.1.1.1 → B := fun x g => σ ((P.c x.1.1 g).y x.1.2.1 x.1.2.2)
  have h0 : ∀ x g, f (ℓ₀ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2 := fun x g => fσ _
  have c0 (x : Pos D n b) : IsCont B (ℓ₀ x) := by
    refine isCont_section cσ ?_
    have e : (fun g => (P.c x.1.1 g).y x.1.2.1 x.1.2.2) =
        fun g => ElementCoordinate.val (P.c x.1.1 g) (.y x.1.2.1 x.1.2.2) + (1 : Mat n T) x.1.2.1 x.1.2.2 := by
      funext g; simp [ElementCoordinate.val]
    rw [e]; exact ((H.loc.comp _).cont _).add (.const _)
  have one0 (x : Pos D n b) : ℓ₀ x 1 = 0 := by
    show σ _ = 0
    rw [(H.loc.comp _).one]
    simp [Matrix.one_apply_ne x.2.1, σ0]
  let X := RingHom.ker f
  let : Module (ZMod p) X := AddCommGroup.zmodModule fun y => Subtype.ext <| by
    simpa [nsmul_eq_mul] using H.kill hp y.2
  let d (x : Pos D n b) (g h : Dec x.1.1.1) : X := ⟨bad Pc ℓ₀ x.1.1 g h x.1.2.1 x.1.2.2, H.f_bad h0 _ g h _ _⟩
  have ld (x : Pos D n b) : IsLocallyConstant (Function.uncurry (d x)) :=
    .desc _ Subtype.val (H.lc_bad h0 c0 x.1.1 x.1.2.1 x.1.2.2) Subtype.val_injective
  choose o ho using fun x : Pos D n b => exists_line (L x.1.1) (d x) (ld x) fun g h l =>
    Subtype.ext <| congrArg (fun M : Mat n B => M x.1.2.1 x.1.2.2) (H.bad_rel mP h0 x.1.1 g h l)
  refine ⟨fun x => (o x).1, fun x => (o x).2, fun u0 u e0 e C _ _ φ hφ hφo => ?_⟩
  let U : AddSubgroup X := (φ.toAddMonoidHom.comp (AddSubmonoidClass.subtype X)).ker
  choose w lw ws wg wd using fun x => ho x U (hφo x) ⟨u0 x - ℓ₀ x (L x.1.1).s, by simp [X, e0, h0]⟩
    fun j => ⟨u x j - ℓ₀ x ((L x.1.1).g j), by simp [X, e, h0]⟩
  let ℓ : ∀ x : Pos D n b, Dec x.1.1.1 → B := fun x g => ℓ₀ x g + (w x g).1
  have h1 : ∀ x g, f (ℓ x g) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2 := fun x g => by
    show f (ℓ₀ x g + (w x g).1) = _
    rw [map_add, (w x g).2, h0, add_zero]
  have wd' (x : Pos D n b) (g h) : φ (bad Pc ℓ₀ x.1.1 g h x.1.2.1 x.1.2.2) + φ (w x g).1 + φ (w x h).1 -
      φ (w x (g * h)).1 = 0 := by
    have : φ (d x g h + w x g + w x h - w x (g * h) : X).1 = 0 := wd x g h
    simpa [d] using this
  refine ⟨ℓ, H.isLoc_map_candidate φ hφ (fun x => ?_) (fun x => isCont_add_lc (c0 x) ((lw x).comp Subtype.val))
    (fun x g h => ?_), H.candidate_coord_mem_maximalIdeal mPc mP h1, fun x => ⟨?_, fun j => ?_⟩⟩
  · have z : bad Pc ℓ₀ x.1.1 1 1 = 0 := by
      have one (i k) : mat Pc ℓ₀ x.1.1 1 i k = (1 : Mat n B) i k := H.mat_one (RingHom.id B) one0 _ i k
      have : mat Pc ℓ₀ x.1.1 1 = 1 := Matrix.ext one
      rw [bad, mul_one, this, orderMul_one, sub_self]
    have := wd' x 1 1
    rw [z, mul_one] at this
    show φ (ℓ₀ x 1 + (w x 1).1) = 0
    simpa [one0] using this
  · rw [H.bad_move mP h0 h1]
    simp only [ℓ, add_sub_cancel_left, map_add, map_sub]
    exact wd' x g h
  · show ℓ₀ x _ + (w x _).1 = u0 x
    rw [ws x, add_sub_cancel]
  · show ℓ₀ x _ + (w x _).1 = u x j
    rw [wg x j, add_sub_cancel]

end ArtinAllFieldsProofs.BlockCountTangentBound

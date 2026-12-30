import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.AmbientSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical ArtinAllFields.EF.Smo

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k b₀ : ℕ} {R B : Type} [CommRing R] [CommRing B] [Algebra O B]

variable (O k) in
def DiagonalBlockDefect (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : SquareBlock k (Ser O (LocusLocalCoord D k)) :=
  lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 g).y - upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 g).y - (sgn v.1 * τL O D k) • bW O k v g
variable (O D k) in
def LocusEquationsInAmbient : Set (Ser O (LocusLocalCoord D k)) := {r | (∃ v g i l, r = DiagonalBlockDefect O k v g i l) ∨ ∃ v g i l, l < i ∧ r = bW O k v g i l}

theorem map_diagonalBlockEquation (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) (v g) : (DiagonalBlockDefect O k v g).map f = lowerRightBlock₃ k v.1 (((AmbientLocalData O D k).map f).c v.1 g).y -
    upperLeftBlock₃ k v.1 (((AmbientLocalData O D k).map f).c v.1 g).y - (sgn v.1 * f (τL O D k)) • (bW O k v g).map f := by
  have a := blkV'_map f.toRingHom v.1 ((AmbientLocalData O D k).c v.1 g).y
  have b := upperLeftBlock_map f.toRingHom v.1 ((AmbientLocalData O D k).c v.1 g).y
  have s : f (sgn v.1) = sgn v.1 := sgn_map f.toRingHom v.1
  refine Eq.trans ?_ (congrArg₂ (· - · - _) a b).symm
  ext; simp [DiagonalBlockDefect, s]

theorem ideal_eq : ((blk D b₀).ideal O (uL O D.K (k + k + 1))).map (ιM O D k) = (blk D b₀).ideal O (tautologicalLocalData O k) := by
  rw [Cond.map_ideal, map_ιM, AmbientLocalData, blk_replaceLocalBlocks_eq]

theorem blocks_map_MW (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) (v : DistinguishedWildPrimes D) (g) :
    upperLeftBlock₃ k v.1 (((AmbientLocalData O D k).map f).c v.1 g).y = upperLeftBlock₃ k v.1 (((tautologicalLocalData O k).map f).c v.1 g).y ∧
    lowerRightBlock₃ k v.1 (((AmbientLocalData O D k).map f).c v.1 g).y = lowerRightBlock₃ k v.1 (((tautologicalLocalData O k).map f).c v.1 g).y ∧
    upperRightBlock₆ k v.1 (((AmbientLocalData O D k).map f).c v.1 g).y = (bW O k v g).map f := by
  rw [map_MW_eq_replaceLocalBlocks, replaceLocalBlocks_y, replaceUpperRightBlock_V, replaceUpperRightBlock_V', replaceUpperRightBlock_X]; exact ⟨rfl, rfl, rfl⟩

variable [IsCNL (𝕃 O D.K (k + k + 1) ⧸ (blk D b₀).loc O (k + k + 1))] [IsCNL B] (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) [IsLocalHom f]

theorem le_of_W (l : wLoc O k b₀ ≤ RingHom.ker f) : AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) ≤ RingHom.ker f := by
  have := Rep.local_comp f (ιM O D k)
  have w := (core_le_ker f).1 (le_sup_left.trans l)
  have li := le_sup_right.trans l
  have t (v g) : (((tautologicalLocalData O k).map f).c v g).y ∈ tri _ B (up v.1) := fun i j o => li (Cond.Eqn.tri v g i j o).mem
  have c : Coc ((tautologicalLocalData O k).map f) fun v g => (bW O k v g).map f := fun v g h => by
    have := w.mul v g h
    simp only [tilde, ← w.V, fromBlocks_multiply] at this
    split_ifs at this ⊢ <;> exact (fromBlocks_inj.1 this).2.1
  refine sup_le (IA_le_ker_of_HX _ f (funext₂ w.X) (sup_le ((locs_le_ker_iff_isLoc _).2 ?_) fun x m => li (ideal_eq.le (Ideal.mem_map_of_mem _ m)))) (Ideal.span_le.2 ?_)
  · rw [map_comp, map_MW_eq_replaceLocalBlocks]; exact isLoc_replaceLocalBlocks w.loc t c w.cont
  · rintro _ (⟨v, g, i, j, rfl⟩ | ⟨v, g, i, j, o, rfl⟩)
    · have := map_diagonalBlockEquation f v g
      rw [(blocks_map_MW f v g).1, (blocks_map_MW f v g).2.1, w.V, add_sub_cancel_left, sub_self] at this
      exact congrFun₂ this i j
    · exact w.tri v g i j o

theorem isLoc_and_triangular_ambientLocalData (l : AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ≤ RingHom.ker f) :
    IsLoc ((AmbientLocalData O D k).map f) ∧ ∀ v g, (((AmbientLocalData O D k).map f).c v g).y ∈ tri _ B (up v.1) := by
  have := Rep.local_comp f (ιM O D k)
  have l' : (blk D b₀).loc O (k + k + 1) ≤ RingHom.ker (f.comp (ιM O D k)) := fun x m => l (le_comap_ambientSpaceIdeal _ m)
  rw [← map_comp]
  exact ⟨FlaggedLoci.isLoc l', FlaggedLoci.y_tri l'⟩

theorem W_of_le (l : AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) ≤ RingHom.ker f) : wLoc O k b₀ ≤ RingHom.ker f := by
  have lA := le_sup_left.trans l
  have lE {r} (h : r ∈ LocusEquationsInAmbient O D k) : f r = 0 := l (Ideal.mem_sup_right (Ideal.subset_span h))
  obtain ⟨H, t⟩ := isLoc_and_triangular_ambientLocalData f lA
  have hX := HX_of_IA_le_ker _ lA
  have cX (v : DistinguishedWildPrimes D) (i j) : IsCont B fun g => offDiagonalBlocks ((AmbientLocalData O D k).map f) v g i j := (full_cont H v.1 (.inl i) (.inr j)).congr fun g => full_X ..
  have V (v : DistinguishedWildPrimes D) (g) : lowerRightBlock₃ k v.1 (((tautologicalLocalData O k).map f).c v.1 g).y = upperLeftBlock₃ k v.1 (((tautologicalLocalData O k).map f).c v.1 g).y +
      (sgn v.1 * f (τL O D k)) • (bW O k v g).map f := by
    have := map_diagonalBlockEquation f v g
    rw [(blocks_map_MW f v g).1, (blocks_map_MW f v g).2.1, show (DiagonalBlockDefect O k v g).map f = 0 by ext i j; exact lE (.inl ⟨v, g, i, j, rfl⟩)] at this
    rw [← sub_eq_zero, ← sub_sub, ← this]
  refine sup_le ((core_le_ker f).2 ⟨?_, congrFun₂ hX, V, fun v g i j o => lE (.inr ⟨v, g, i, j, o, rfl⟩), fun v g h => ?_, fun v i j => ?_⟩) ?_
  · rw [hX.loc]
    refine isLoc_replaceLocalBlocks H t (fun v g h => ?_) fun v i j => (IsCont.const _).mul (cX v i j)
    simp only [(loc_blocks H t).1 v g h]
    split_ifs <;> simp
  · have := loc_full H t v.1 g h
    simp only [full_tri _ (t _ _), blocks_map_MW] at this
    simpa only [tilde, ← V] using this
  · exact (cX v i j).congr fun g => congrFun₂ (blocks_map_MW f v g).2.2 i j
  · rw [← ideal_eq, Ideal.map_le_iff_le_comap]
    exact fun x m => lA (le_comap_ambientSpaceIdeal _ (Ideal.mem_sup_right m))

omit f
theorem wLoc_eq {𝔮 : Ideal (Ser O (LocusLocalCoord D k))} (q : 𝔮.IsPrime) (l : AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) ≤ 𝔮) :
    wLoc O k b₀ = AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) := by
  have := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left l q
  have := FlaggedLoci.local_mk (O := O) (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k))
  have a := (W_of_le (b₀ := b₀) (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k))) Ideal.mk_ker.ge).trans Ideal.mk_ker.le
  have := isCompleteNoetherianLocal_locus_quotient (O := O) (D := D) (k := k)
  have : IsCNL (_ ⧸ wLoc O (D := D) k b₀) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left (a.trans l) q
  have := FlaggedLoci.local_mk (O := O) (wLoc O (D := D) k b₀)
  exact a.antisymm ((le_of_W (Ideal.Quotient.mkₐ O (wLoc O (D := D) k b₀)) Ideal.mk_ker.ge).trans Ideal.mk_ker.le)

omit [IsCNL (𝕃 O D.K (k + k + 1) ⧸ (blk D b₀).loc O (k + k + 1))] [IsCNL B] in
theorem tied_blocks {g : 𝕃 O D.K (k + k + 1) →ₐ[O] B} (l : (tied D b₀).loc O (k + k + 1) ≤ RingHom.ker g) (v : DistinguishedWildPrimes D) (x) :
    upperRightBlock₆ k v.1 (((uL O D.K _).map g).c v.1 x).y = 0 ∧ lowerRightBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y = upperLeftBlock₃ k v.1 (((uL O D.K _).map g).c v.1 x).y := by
  have e : (k + k + 1) / 2 = k := by omega
  constructor <;> ext i j
  · rw [← full_X, full_apply]
    have := i.2
    split_ifs
    · exact FlaggedLoci.eqn l (.half v.1 x _ _ v.2 ⟨_, rfl, by rw [val_ee_inl_eq, val_ee_inr_eq_add]; omega⟩)
    · exact FlaggedLoci.eqn l (.half v.1 x _ _ v.2 ⟨_, rfl, by rw [val_ee_inl_eq, val_ee_inr_eq_add]; omega⟩)
  · have s (a b : Fin (k + 1)) := FlaggedLoci.eqn l (.tie v.1 x (a.cast (by omega)) (b.cast (by omega)) v.2)
    have s0 (a : Fin (k + 1)) : (sh 0 (a.cast (by omega) : Fin ((k + k + 1) / 2 + 1)) : Fin (k + k + 1 + 1)) = sh 0 a := rfl
    have s1 (a : Fin (k + 1)) : (sh ((k + k + 1) / 2 + 1) (a.cast (by omega) : Fin ((k + k + 1) / 2 + 1)) : Fin (k + k + 1 + 1)) = sh (k + 1) a := by
      simp only [sh, e, Fin.val_cast]
    simp only [s0, s1, map_sub, sub_eq_zero] at s
    simp only [upperLeftBlock₃, lowerRightBlock₃, hat, of_apply]
    split_ifs
    · exact (s i j).symm
    · exact (s j i).symm

omit [IsCNL (𝕃 O D.K (k + k + 1) ⧸ (blk D b₀).loc O (k + k + 1))] [IsCNL B] in
theorem blk_le_tied : (blk D b₀).loc O (k + k + 1) ≤ (tied D b₀).loc O (k + k + 1) := by
  refine sup_le_sup_left (Ideal.span_mono fun r h => ?_) _
  cases h with
  | w => exact .w
  | tri v g i j h => exact .tri v g i j h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h a b
  | zero j h => exact h.elim
  | cut v g i j h => obtain ⟨_, h, -⟩ := h; exact h.elim
  | half v g i j h => exact h.elim
  | tie v g i j h => exact h.elim
  | modp a h => exact h.elim

omit [IsCNL (𝕃 O D.K (k + k + 1) ⧸ (blk D b₀).loc O (k + k + 1))] [IsCNL B] in
theorem restrL_X (a) : restrL O (D := D) k (Ser.X O a) = Sum.elim (Ser.X O) (fun _ => 0) a :=
  Ser.ev_X (by rintro (a | a); exacts [Ser.X_mem a, zero_mem _]) a

theorem centre_spec (g : 𝕃 O D.K (k + k + 1) →ₐ[O] B) [IsLocalHom g] (l : (tied D b₀).loc O (k + k + 1) ≤ RingHom.ker g) :
    (g.comp (restrL O k)).comp (ιM O D k) = g ∧ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) ≤ RingHom.ker (g.comp (restrL O k)) := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom g
  have := Rep.local_comp g (restrL O k)
  have := Rep.local_comp (g.comp (restrL O k)) (ιM O D k)
  have z (a) : g.comp (restrL O k) (Ser.X O (.inr a)) = 0 := by simp [restrL_X]
  have b (v x) : (bW O k v x).map (g.comp (restrL O k)) = 0 := by ext; exact z _
  have P : (tautologicalLocalData O k).map (g.comp (restrL O k)) = (uL O D.K _).map g := by
    simp only [tautologicalLocalData, uL, Rep.loc_map_of, AlgHom.comp_apply, restrL_X, Sum.elim_inl]
  have X : offDiagonalBlocks ((uL O D.K (k + k + 1)).map g) = fun _ _ => 0 := funext₂ fun v x => (tied_blocks l v x).1
  have e : (g.comp (restrL O k)).comp (ιM O D k) = g := by
    rw [← Loc.hom_map ((g.comp _).comp _), map_comp, map_MW_eq_replaceLocalBlocks, P, funext₂ b, ← X, replaceLocalBlocks_self, Loc.hom_map]
  refine ⟨e, sup_le (IA_le_ker_of_HX _ _ ?_ (by rw [e]; exact blk_le_tied.trans l)) (Ideal.span_le.2 ?_)⟩
  · rw [OffDiagonalBlockEqSmul, P, X]; simp only [b, smul_zero]
  · rintro _ (⟨v, x, i, j, rfl⟩ | ⟨v, x, i, j, o, rfl⟩)
    · have := map_diagonalBlockEquation (g.comp (restrL O k)) v x
      rw [← map_comp, e, b, (tied_blocks l v x).2, smul_zero, sub_self, sub_self] at this
      exact congrFun₂ this i j
    · exact z _

end ArtinAllFieldsProofs.TwoFlagLocus.L

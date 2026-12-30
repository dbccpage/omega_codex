import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.RelativeSmoothness
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.NormalDirections
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

section
variable {R B α : Type} [CommRing R] [CommRing B] [Fintype α] {φ : R →+* B} {IA I : Ideal R} {Λ : R → B} (h : Smo.Fn φ I Λ)
include h
theorem fn_sum (x : α → R) (m : ∀ a, x a ∈ I) : Λ (∑ a, x a) = ∑ a, Λ (x a) := by
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using fn_zero h
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add _ (m a) _ (sum_mem fun a _ => m a), ih]

theorem fn_mat (l : IA ≤ I) (z : ∀ x ∈ IA, Λ x = 0) {W A X Y A' : Matrix α α R} {i j : α} (e : (W - (A * X + Y * A')) i j ∈ IA)
    (hX : ∀ a, X a j ∈ I ∨ A i a ∈ IA) (hY : ∀ a, Y i a ∈ I ∨ A' a j ∈ IA) :
    Λ (W i j) = (A.map φ * X.map Λ + Y.map Λ * A'.map φ) i j := by
  have t {a x : R} (c : x ∈ I ∨ a ∈ IA) : a * x ∈ I ∧ Λ (a * x) = φ a * Λ x := by
    rcases c with c | c
    · exact ⟨I.mul_mem_left _ c, h.mul _ _ c⟩
    · exact ⟨I.mul_mem_right _ (l c), by rw [z _ (IA.mul_mem_right _ c), h.le _ (l c), zero_mul]⟩
  have m1 : ∑ a, A i a * X a j ∈ I := sum_mem fun a _ => (t (hX a)).1
  have m2 : ∑ a, A' a j * Y i a ∈ I := sum_mem fun a _ => (t (hY a)).1
  have : W i j = (∑ a, A i a * X a j + ∑ a, A' a j * Y i a) + (W - (A * X + Y * A')) i j := by
    simp [Matrix.mul_apply, mul_comm]
  rw [this, h.add _ (add_mem m1 m2) _ (l e), z _ e, add_zero, h.add _ m1 _ m2, fn_sum h _ fun a => (t (hX a)).1, fn_sum h _ fun a => (t (hY a)).1]
  simp only [(t (hX _)).2, (t (hY _)).2, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  simp only [mul_comm]
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

theorem gL_X (a) : gL O (D := D) k (Ser.X O a) = match a with
    | .beta => βL O D k | .tau => τL O D k | .t j => ιM O D k ((uL O D.K (k + k + 1)).t j) := by
  rw [gL, Ser.ev_X (by rintro (_ | _ | _) <;> exact Ser.X_mem _)]
  rcases a with _ | _ | j
  exacts [rfl, rfl, (congrArg (·.t j) (map_ιM (O := O) (D := D) (k := k))).symm]

theorem ι_blocks (v : DistinguishedWildPrimes D) (x i j) :
    ιM O D k (upperLeftBlock₃ k v.1 ((uL O D.K _).c v.1 x).y i j) = upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y i j ∧
    ιM O D k (lowerRightBlock₃ k v.1 ((uL O D.K _).c v.1 x).y i j) = lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y i j ∧
    ιM O D k (upperRightBlock₆ k v.1 ((uL O D.K _).c v.1 x).y i j) = bW O k v x i j := by
  have e : upperRightBlock₆ k v.1 ((AmbientLocalData O D k).c v.1 x).y = bW O k v x := congrFun₂ (getX_replaceLocalBlocks (bW O k) (tautologicalLocalData O k)) v x
  rw [← e, ← map_ιM]
  exact ⟨(congrFun₂ (upperLeftBlock_map (ιM O D k).toRingHom v.1 _) i j).symm, (congrFun₂ (blkV'_map (ιM O D k).toRingHom v.1 _) i j).symm,
    (congrFun₂ (upperRightBlock_map (ιM O D k).toRingHom v.1 _) i j).symm⟩

section
variable {b₀ : ℕ} [IsCNL (𝕃 O D.K (k + k + 1) ⧸ (blk D b₀).loc O (k + k + 1))]

theorem ambient_block_laws (v : DistinguishedWildPrimes D) :
    (∀ x i j, j < i → upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ∧
      lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) ∧
    (∀ x y i j, (bW O k v (x * y) - if up v.1.1 then upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y * bW O k v y + bW O k v x * lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 y).y
      else upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 y).y * bW O k v x + bW O k v y * lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y) i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) ∧
    (∀ x y i j, (DiagonalBlockDefect O k v (x * y) - if up v.1.1 then upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y * DiagonalBlockDefect O k v y + DiagonalBlockDefect O k v x * lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 y).y
      else upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 y).y * DiagonalBlockDefect O k v x + DiagonalBlockDefect O k v y * lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y) i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) ∧
    (∀ i j, IsCont (_ ⧸ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) fun x => Ideal.Quotient.mk (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) (bW O k v x i j)) ∧
    ∀ i j, IsCont (_ ⧸ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) fun x => Ideal.Quotient.mk (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) (DiagonalBlockDefect O k v x i j) := by
  have := FlaggedLoci.local_mk (O := O) (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))
  obtain ⟨H, t⟩ := isLoc_and_triangular_ambientLocalData (b₀ := b₀) (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))) Ideal.mk_ker.ge
  have eE := map_diagonalBlockEquation (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))) v
  have eX := fun x => (blocks_map_MW (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))) v x).2.2
  have key {M : SquareBlock k (Ser O (LocusLocalCoord D k))} (h : M.map (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))) = 0) (i j) :
      M i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) := Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ h i j)
  change (∀ x i j, _ → _ ∧ _) ∧ _ ∧ _ ∧ (∀ i j, IsCont _ fun x => (bW O k v x).map (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))) i j) ∧
    ∀ i j, IsCont _ fun x => (DiagonalBlockDefect O k v x).map (Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)))) i j
  simp only [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk O]
  generalize Ideal.Quotient.mkₐ O (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) = w at *
  have eV (x) : upperLeftBlock₃ k v.1 (((AmbientLocalData O D k).map w).c v.1 x).y = (upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y).map w := upperLeftBlock_map w.toRingHom ..
  have eV' (x) : lowerRightBlock₃ k v.1 (((AmbientLocalData O D k).map w).c v.1 x).y = (lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y).map w := blkV'_map w.toRingHom ..
  have cX (i j) : IsCont _ fun x => (bW O k v x).map w i j := (full_cont H v.1 (.inl i) (.inr j)).congr fun x => (full_X ..).trans (congrFun₂ (eX x) i j)
  have mX := (loc_blocks H t).1 v
  have mV := (loc_blocks H t).2 v.1
  simp only [offDiagonalBlocks, eX] at mX
  have ms (A A' : SquareBlock k (Ser O (LocusLocalCoord D k))) : (A - A').map w = A.map w - A'.map w := by ext; simp
  have ma (A A' : SquareBlock k (Ser O (LocusLocalCoord D k))) : (A + A').map w = A.map w + A'.map w := by ext; simp
  have mm (A A' : SquareBlock k (Ser O (LocusLocalCoord D k))) : (A * A').map w = A.map w * A'.map w := Matrix.map_mul
  refine ⟨fun x i j o => ?_, fun x y i j => ?_, fun x y i j => ?_, cX, fun i j => ?_⟩
  · simpa only [eV, eV', Matrix.map_apply] using V_tri v.1 (t v.1 x) i j o
  · refine congrFun₂ (?_ : Matrix.map _ w = 0) i j
    split_ifs with u <;> rw [ms, ma, mm, mm, mX, ← eV, ← eV'] <;> simp [u]
  · refine congrFun₂ (?_ : Matrix.map _ w = 0) i j
    split_ifs with u <;> rw [ms, ma, mm, mm, eE, eE, eE, mX, (mV x y).1, (mV x y).2, ← eV, ← eV'] <;>
      simp only [u, if_true, if_false, Bool.false_eq_true, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add] <;> abel
  · simp only [eE]
    exact (((full_cont H v.1 (.inr i) (.inr j)).congr fun x => full_V' ..).sub ((full_cont H v.1 (.inl i) (.inl j)).congr fun x => full_V ..)).sub
      ((IsCont.const _).mul (cX i j))
end

variable (O D k) in
theorem wLoc_holds : WLocHead O D k := by
  intro b b₀ hb h0 𝔭 q l av hp _
  have lI : (blk D b₀).loc O (k + k + 1) ≤ 𝔭 := blk_le_tied.trans l
  have : IsCNL (_ ⧸ (blk D b₀).loc O (k + k + 1)) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left lI q
  have : IsCNL (_ ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le lI le_rfl q
  have := FlaggedLoci.local_mk (O := O) 𝔭
  obtain ⟨e0, l0⟩ := centre_spec (Ideal.Quotient.mkₐ O 𝔭) (l.trans Ideal.mk_ker.ge)
  have q' : (𝔭.comap (restrL O k)).IsPrime := q.comap _
  have lq : _ ≤ 𝔭.comap (restrL O k) := fun x m => (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭)).1 (l0 m)
  have hι : (𝔭.comap (restrL O k)).comap (ιM O D k) = 𝔭 := Ideal.ext fun x => by
    rw [← Ideal.Quotient.eq_zero_iff_mem (I := 𝔭) (a := x), ← show _ = Ideal.Quotient.mk 𝔭 x from AlgHom.congr_fun e0 x]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭)).symm
  have z (a) : Ser.X O (.inr a) ∈ 𝔭.comap (restrL O k) := by rw [Ideal.mem_comap, restrL_X]; exact zero_mem _
  rw [wLoc_eq q' lq]
  clear e0 l0
  generalize 𝔭.comap (restrL O k) = 𝔮 at *
  have lA := le_sup_left.trans lq
  have : IsCNL (_ ⧸ 𝔮) := Smo.isCompleteNoetherianLocal_quotient_of_le lA le_rfl q'
  have := FlaggedLoci.local_mk (O := O) 𝔮
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom (Ideal.Quotient.mkₐ O 𝔮)
  have := Rep.local_comp (Ideal.Quotient.mkₐ O 𝔮) (ιM O D k)
  have := Rep.local_comp (Ideal.Quotient.mkₐ O 𝔮) (gL O k)
  have kg : RingHom.ker ((Ideal.Quotient.mkₐ O 𝔮).comp (ιM O D k)) = 𝔭 := hι ▸ Ideal.ext fun x => Ideal.Quotient.eq_zero_iff_mem
  have val : (blk D b₀).Valid (k + k + 1) := Cond.Std.valid (b := b₀) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  have S0 := (smoothAt_ambientSpaceIdeal _ q' lA).comp (hι.symm ▸ val.smooth D.f1 q lI av)
  rw [Algebra.comp_ofId, FlaggedLoci.coef_neg (by exact id)] at S0
  have lA' := lA.trans (Ideal.mk_ker (I := 𝔮)).ge
  obtain ⟨s, hs, K⟩ := val.exists_tan D.f1 q lI av
  have S1 : SmoothAt (gL O k) ⊥ (AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1))) 𝔮 := by
    refine smooth_rel S0 (gL O k) (ιM O D k s) (fun m => hs (hι ▸ m)) ?_
    rintro (_ | _ | j)
    · obtain ⟨d, a, b, c, e, eβ, eτ⟩ := exists_tangent_ambientSpaceIdeal _ (Ideal.Quotient.mkₐ O 𝔮) lA' (zero_mem _) (Ideal.Quotient.mk 𝔮 (ιM O D k s)) 0
      exact ⟨d, a, b, c, by rintro (_ | _ | i) <;> simp [gL_X, e, eβ, eτ]⟩
    · obtain ⟨d, a, b, c, e, eβ, eτ⟩ := exists_tangent_ambientSpaceIdeal _ (Ideal.Quotient.mkₐ O 𝔮) lA' (zero_mem _) 0 (Ideal.Quotient.mk 𝔮 (ιM O D k s))
      exact ⟨d, a, b, c, by rintro (_ | _ | i) <;> simp [gL_X, e, eβ, eτ]⟩
    · obtain ⟨d₀, h₀, t₀, -⟩ := K _ (lI.trans kg.ge) (Pi.single j 1) 0
        ⟨fun _ m => m.elim, by simp, fun _ _ => .const 0, by simp, by simp, by simp⟩
      obtain ⟨d, a, b, c, e, eβ, eτ⟩ := exists_tangent_ambientSpaceIdeal _ (Ideal.Quotient.mkₐ O 𝔮) lA' h₀ 0 0
      exact ⟨d, a, b, c, by rintro (_ | _ | i) <;> simp [gL_X, e, eβ, eτ, t₀, Pi.single_apply, eq_comm]⟩
  refine smooth_of_normal' S1 le_sup_left lq fun Λ hΛ hA => ?_
  have mE (v x i j) : DiagonalBlockDefect O k v x i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) :=
    Ideal.mem_sup_right (Ideal.subset_span (.inl ⟨v, x, i, j, rfl⟩))
  have mb (v x i j) (o : j < i) : bW O k v x i j ∈ AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) :=
    Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨v, x, i, j, o, rfl⟩))
  have eV (v : DistinguishedWildPrimes D) (x) : upperLeftBlock₃ k v.1 (((uL O D.K _).map ((Ideal.Quotient.mkₐ O 𝔮).comp (ιM O D k))).c v.1 x).y =
      (upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y).map (Ideal.Quotient.mk 𝔮) := by rw [map_comp]; exact upperLeftBlock_map (Ideal.Quotient.mk 𝔮) ..
  have eV' (v : DistinguishedWildPrimes D) (x) : lowerRightBlock₃ k v.1 (((uL O D.K _).map ((Ideal.Quotient.mkₐ O 𝔮).comp (ιM O D k))).c v.1 x).y =
      (lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y).map (Ideal.Quotient.mk 𝔮) := by rw [map_comp]; exact blkV'_map (Ideal.Quotient.mk 𝔮) ..
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.factor_surjective lA)
  have τ0 (v : DistinguishedWildPrimes D) : Ideal.Quotient.mk 𝔮 (sgn v.1 * τL O D k) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (z _))
  obtain ⟨u, hu, d₀, h₀, t₀, dV, dX⟩ := exists_tan_L (g := (Ideal.Quotient.mkₐ O 𝔮).comp (ιM O D k)) (l.trans kg.ge) (kg.symm ▸ av)
    (fun e => hp (kg.le (by rwa [RingHom.mem_ker, map_natCast]))) hb h0 (fun v x => (DiagonalBlockDefect O k v x).map Λ) (fun v x => (bW O k v x).map Λ)
    (fun v x y => by
      ext i j
      have := (ambient_block_laws (O := O) (k := k) (b₀ := b₀) v).2.2.1 x y i j
      simp only [eV, eV']
      split_ifs at this ⊢ <;> exact fn_mat hΛ le_sup_left hA this (fun _ => .inl (mE _ _ _ _)) fun _ => .inl (mE _ _ _ _))
    (fun v x i j o => by
      obtain ⟨a, b⟩ := (ambient_block_laws (O := O) (k := k) (b₀ := b₀) v).1 x i j o
      have e : DiagonalBlockDefect O k v x i j = -(sgn v.1 * τL O D k) * bW O k v x i j + (lowerRightBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y i j - upperLeftBlock₃ k v.1 ((AmbientLocalData O D k).c v.1 x).y i j) := by
        simp only [DiagonalBlockDefect, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [Matrix.map_apply, e, hΛ.add _ (Ideal.mul_mem_left _ _ (mb v x i j o)) _ (Ideal.mem_sup_left (sub_mem b a)), hA _ (sub_mem b a),
        hΛ.mul _ _ (mb v x i j o), map_neg, τ0, neg_zero, zero_mul, add_zero])
    (fun v i j => fn_cont le_sup_left (Ideal.Quotient.factor lA) hΛ hA (fun x => mE v x i j) ((ambient_block_laws (O := O) (k := k) (b₀ := b₀) v).2.2.2.2 i j))
    (fun v i j o => fn_cont le_sup_left (Ideal.Quotient.factor lA) hΛ hA (fun x => mb v x i j o) ((ambient_block_laws (O := O) (k := k) (b₀ := b₀) v).2.2.2.1 i j))
    (fun v x y i j o => by
      have := (ambient_block_laws (O := O) (k := k) (b₀ := b₀) v).2.1 x y i j
      have t := (ambient_block_laws (O := O) (k := k) (b₀ := b₀) v).1
      rw [eV, eV, eV', eV']
      split_ifs at this ⊢ <;> exact fn_mat hΛ le_sup_left hA this
        (fun a => (lt_or_ge j a).imp (mb _ _ _ _) fun c => (t _ i a (c.trans_lt o)).1) fun a => (lt_or_ge a i).imp (mb _ _ _ _) fun c => (t _ a j (o.trans_le c)).2)
  obtain ⟨d, hd, dA, dO, e, eβ, eτ⟩ := exists_tangent_ambientSpaceIdeal _ (Ideal.Quotient.mkₐ O 𝔮) lA' h₀ 0 0
  obtain ⟨δ, hδ, eδ⟩ := Smo.Der.tan (g := Ideal.Quotient.mkₐ O 𝔮) (s := ∅) hd dO (by simp)
  refine ⟨u, hu, d, hd, dA, fun a => ?_, fun x m => ?_⟩
  · refine (eδ _).symm.trans (Ser.tan_mem _ (SerAux.tan_comp hδ (gL O k)) (I := ⊥) ?_ a)
    rintro (_ | _ | i) <;> simp [gL_X, eδ, e, eβ, eτ, t₀]
  · let G := (hΛ.smul u).sub hd
    suffices AmbientSpaceIdeal ((blk D b₀).loc O (k + k + 1)) ⊔ .span (LocusEquationsInAmbient O D k) ≤ G.ker from (sub_eq_zero.1 (this m).2).symm
    refine sup_le (fun r hr => ⟨Ideal.mem_sup_left hr, by simp [hA r hr, dA r hr]⟩) (Ideal.span_le.2 ?_)
    rintro _ (⟨v, x, i, j, rfl⟩ | ⟨v, x, i, j, o, rfl⟩)
    · refine ⟨mE _ _ _ _, sub_eq_zero.2 ((dV v x i j).symm.trans ?_)⟩
      have b0 : Ideal.Quotient.mkₐ O 𝔮 (bW O k v x i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (z _)
      rw [← e, ← e, (ι_blocks v x i j).1, (ι_blocks v x i j).2.1, ← eδ, ← eδ, ← eδ, DiagonalBlockDefect, Matrix.sub_apply, Matrix.sub_apply, map_sub, map_sub,
        Matrix.smul_apply, smul_eq_mul, hδ.1, b0, show Ideal.Quotient.mkₐ O 𝔮 _ = 0 from τ0 v, zero_mul, zero_mul, add_zero, sub_zero]
    · refine ⟨mb v x i j o, sub_eq_zero.2 ((dX v x i j o).symm.trans ?_)⟩
      rw [← e, (ι_blocks v x i j).2.2]

end ArtinAllFieldsProofs.TwoFlagLocus.L

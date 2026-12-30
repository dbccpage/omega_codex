import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ExchangedPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ} {S : D.K.Lev}
  {B : Type} [CommRing B] [Algebra O B] [IsCNL B] [IsDomain B]

theorem exists_dual' {φ₀ : 𝒰 O D.K (k + k + 1) →ₐ[O] B} [IsLocalHom φ₀] {𝔠 : Ideal (𝒰 O D.K (k + k + 1))} (l : 𝔠 ≤ RingHom.ker φ₀)
    {d} (hd : d ∈ Tan φ₀ 𝔠) (u : B) : ∃ φ : 𝒰 O D.K (k + k + 1) →ₐ[O] DualNumber B, IsLocalHom φ ∧ (∀ r, (φ r).fst = φ₀ r) ∧
      (∀ r, (φ r).snd = u * d r) ∧ 𝔠 ≤ RingHom.ker φ := by
  obtain ⟨φ, a, b, c⟩ := FlaggedLoci.exists_dual (Submodule.smul_mem _ u hd)
  exact ⟨φ, a, b, c, fun r m => TrivSqZeroExt.ext ((b r).trans (l m)) ((c r).trans (by simp [hd.2 r m]))⟩

theorem cont_d {φ₀ : 𝒰 O D.K (k + k + 1) →ₐ[O] B} [IsLocalHom φ₀] {𝔠 : Ideal (𝒰 O D.K (k + k + 1))} (l : 𝔠 ≤ RingHom.ker φ₀)
    (s : sols O _ S ≤ 𝔠) {d} (hd : d ∈ Tan φ₀ 𝔠) (v : WildPrime D.K) (i j) :
    IsCont (DualNumber B) fun g : Dec v.1 => (inr (d (hat k v ((uS O D.K (k + k + 1)).c v g).y i j)) : DualNumber B) := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, a, b, c, m⟩ := exists_dual' l hd 1
  have sol := (sols_le_ker φ).1 (s.trans m)
  have y (i j) : IsCont (DualNumber B) fun g : Dec v.1 => φ (((uS O D.K (k + k + 1)).c v g).y i j) :=
    (((sol.comp v).cont (.y i j)).add (.const ((1 : Mat (k + k + 1) (DualNumber B)) i j))).congr fun g => by simp [ElementCoordinate.val]
  let ρ : DualNumber B →+* DualNumber B := (inlHom B B).comp (fstHom B B B).toRingHom
  have : IsLocalHom ρ := ⟨fun x u => isUnit_iff_isUnit_fst.2 ((isUnit_iff_isUnit_fst (x := ρ x)).1 u)⟩
  have z (i j) : IsCont (DualNumber B) fun g : Dec v.1 => (inr (d (((uS O D.K (k + k + 1)).c v g).y i j)) : DualNumber B) :=
    ((y i j).sub ((y i j).localHom ρ)).congr fun g => by ext <;> simp [ρ, c]
  unfold hat
  split_ifs
  exacts [z i j, z j i]

theorem fst_sgn (v : WildPrime D.K) : (sgn v : DualNumber B).fst = sgn v := by unfold sgn; split_ifs <;> simp
theorem snd_sgn (v : WildPrime D.K) : (sgn v : DualNumber B).snd = 0 := by unfold sgn; split_ifs <;> simp
theorem sgn_sq {R : Type} [CommRing R] (v : WildPrime D.K) : (sgn v : R) * sgn v = 1 := by unfold sgn; split_ifs <;> simp

theorem blk_le_split {n : ℕ} {R : Type} [CommRing R] [Algebra O R] (b j : ℕ) (P : Loc D.K n R) :
    (RankInduction₂.blk D b).ideal O P ≤ (split D b j).ideal O P := by
  apply Ideal.span_mono
  intro r hr
  cases hr with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h hw hI => exact .wt v g i h hw hI
  | zero j hj => exact .zero j hj
  | cut v g i k h => obtain ⟨_, h, -⟩ := h; exact absurd h (Set.notMem_empty _)
  | half v g i k hv _ => exact absurd hv (Set.notMem_empty _)
  | tie v g i k hv => exact absurd hv (Set.notMem_empty _)
  | modp a h hu => exact .modp a h hu

variable (ψ₀ : Ser O (WCo D k) →ₐ[O] B) [IsLocalHom ψ₀]
  (W₀ : WPt k S ((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))) (ψ₀ (βW O k)) (ψ₀ (τW O k))
    fun v g => .of fun i l => ψ₀ (Ser.X O (.inr (.b v g i l))))
  (hτ : ψ₀ (τW O k) ≠ 0)
include W₀

theorem cont_b (v : DistinguishedWildPrimes D) (i l) : IsCont (DualNumber B) fun g : Dec v.1.1 => (inl (ψ₀ (Ser.X O (.inr (.b v g i l)))) : DualNumber B) := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have : IsLocalHom (inlHom B B) := ⟨fun _ => isUnit_iff_isUnit_fst.1⟩
  exact (W₀.cont v i l).localHom (inlHom B B)

include hτ
theorem lift_split (hβ : ψ₀ (βW O k) = 0) {b₀ : ℕ} (l' : (split D b₀ k).all O (k + k + 1) S ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)))
    {d} (hd : d ∈ Tan (ψ₀.comp (solutionInclusion O k)) ((split D b₀ k).all O (k + k + 1) S)) :
    ∃ ψ : Ser O (WCo D k) →ₐ[O] DualNumber B, ∃ u ≠ 0, (∀ x, (ψ x).fst = ψ₀ x) ∧ wAll O k S b₀ ⊔ Ideal.span {βW O k} ≤ RingHom.ker ψ ∧
      ∀ a, (ψ (solutionInclusion O k a)).snd = u * d a := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have := Rep.local_comp ψ₀ (solutionInclusion O k)
  obtain ⟨φ, a, b, c, m⟩ := exists_dual' l' hd (ψ₀ (τW O k))
  have sol := (sols_le_ker φ).1 (le_sup_left.trans m)
  have H := (holds_iff _ φ).1 (le_sup_right.trans m)
  let bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) (DualNumber B) := fun v g => .of fun i l =>
    inl (ψ₀ (Ser.X O (.inr (.b v g i l)))) + sgn v.1 * (inr (d (lowerRightBlock₃ k v.1 ((uS O D.K (k + k + 1)).c v.1 g).y i l)) -
      inr (d (upperLeftBlock₃ k v.1 ((uS O D.K (k + k + 1)).c v.1 g).y i l)))
  have W : WPt k S ((uS O D.K (k + k + 1)).map φ) 0 (inl (ψ₀ (τW O k))) bb := by
    refine locusPoint_of_nonZeroDivisor sol H.tri (reg_dual hτ) (fun v g => ?_) (fun v g => ?_) fun v i l => ?_
    · ext1 i l
      rw [zero_smul, Matrix.zero_apply, upperRightBlock₆, Matrix.of_apply, hat]
      have := i.2; have := l.2
      split_ifs
      · exact H _ (.cut v.1 g _ _ ⟨k, ⟨v.2, rfl⟩, by rw [FlaggedLoci.sh_val _ (by omega), FlaggedLoci.sh_val _ (by omega)]; omega⟩)
      · rw [Matrix.transpose_apply]; exact H _ (.cut v.1 g _ _ ⟨k, ⟨v.2, rfl⟩, by rw [FlaggedLoci.sh_val _ (by omega), FlaggedLoci.sh_val _ (by omega)]; omega⟩)
    · ext1 i l
      have e := congrFun₂ (W₀.V v g) i l
      simp only [upperLeftBlock₃, lowerRightBlock₃, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Sol.map_toLoc, Loc.map_c, El.map_y, hat_map, bb] at e ⊢
      ext
      · simp only [fst_add, fst_mul, b, fst_sgn, fst_inl, fst_sub, fst_inr, e]; ring
      · simp only [snd_add, DualNumber.snd_mul, fst_add, fst_mul, c, fst_sgn, snd_sgn, fst_inl, snd_inl, fst_sub, snd_sub, fst_inr, snd_inr]
        linear_combination (-(ψ₀ (τW O k)) * (d (hat k v.1 ((uS O D.K (k + k + 1)).c v.1 g).y (sh (k + 1) i) (sh (k + 1) l)) -
          d (hat k v.1 ((uS O D.K (k + k + 1)).c v.1 g).y (sh 0 i) (sh 0 l)))) * sgn_sq (R := B) v.1
    · exact (cont_b ψ₀ W₀ v i l).add ((IsCont.const _).mul ((cont_d l' le_sup_left hd v.1 _ _).sub (cont_d l' le_sup_left hd v.1 _ _)))
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_lift ψ₀ φ b (β := 0) hβ.symm rfl (fun v g i l => by simp [bb]) W
    ((blk_le_split b₀ k _).trans (le_sup_right.trans m))
  exact ⟨ψ, _, hτ, h1, sup_le h5 ((Ideal.span_singleton_le_iff_mem _).2 h3), fun a => by rw [h2, c]⟩

theorem lift_flag {σ : ℤ} {e : ℕ} (ha : ψ₀ (aE O k σ e) = 0) {b₀ : ℕ} {𝔠 : Ideal (𝒰 O D.K (k + k + 1))}
    (s : (RankInduction₂.blk D b₀).all O (k + k + 1) S ≤ 𝔠) (l' : 𝔠 ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)))
    (K : ∀ φ : 𝒰 O D.K (k + k + 1) →ₐ[O] DualNumber B, (∀ r, (φ r).fst = ψ₀ (solutionInclusion O k r)) → 𝔠 ≤ RingHom.ker φ →
      ∀ v ∈ DistinguishedWildPrimes D, ∀ g, lowerRightBlock₃ k v (((uS O D.K (k + k + 1)).map φ).c v g).y = upperLeftBlock₃ k v (((uS O D.K (k + k + 1)).map φ).c v g).y +
        (sgn v * ((σ : DualNumber B) * ((p : DualNumber B) ^ (e + 1) * ∏ j, ((uS O D.K (k + k + 1)).map φ).t j))) •
          upperRightBlock₆ k v (((uS O D.K (k + k + 1)).map φ).c v g).y)
    {d} (hd : d ∈ Tan (ψ₀.comp (solutionInclusion O k)) 𝔠) :
    ∃ ψ : Ser O (WCo D k) →ₐ[O] DualNumber B, ∃ u ≠ 0, (∀ x, (ψ x).fst = ψ₀ x) ∧ wAll O k S b₀ ⊔ Ideal.span {aE O k σ e} ≤ RingHom.ker ψ ∧
      ∀ a, (ψ (solutionInclusion O k a)).snd = u * d a := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have := Rep.local_comp ψ₀ (solutionInclusion O k)
  obtain ⟨φ, a, b, c, m⟩ := exists_dual' l' hd (ψ₀ (βW O k))
  have sol := (sols_le_ker φ).1 (le_sup_left.trans (s.trans m))
  have H := (holds_iff _ φ).1 (le_sup_right.trans (s.trans m))
  simp only [aE, zeta, map_sub, map_mul, map_intCast, map_pow, map_natCast, sub_eq_zero] at ha
  have hβ : ψ₀ (βW O k) ≠ 0 := fun z => hτ (by rw [ha, z]; ring)
  let bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) (DualNumber B) := fun v g => .of fun i l =>
    inl (ψ₀ (Ser.X O (.inr (.b v g i l)))) + inr (d (upperRightBlock₆ k v.1 ((uS O D.K (k + k + 1)).c v.1 g).y i l))
  let τ' : DualNumber B := (σ : DualNumber B) * φ (tHat O k) * inl (ψ₀ (βW O k)) * (p : DualNumber B) ^ (e + 1)
  have fτ : τ'.fst = ψ₀ (τW O k) := by simp [τ', ha, b]
  have X (v : DistinguishedWildPrimes D) (g) : upperRightBlock₆ k v.1 (((uS O D.K (k + k + 1)).map φ).c v.1 g).y = (inl (ψ₀ (βW O k)) : DualNumber B) • bb v g := by
    ext1 i l
    have e := congrFun₂ (W₀.X v g) i l
    simp only [upperRightBlock₆, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Sol.map_toLoc, Loc.map_c, El.map_y, hat_map, bb] at e ⊢
    ext
    · simp only [fst_add, fst_mul, b, fst_inl, fst_inr, e]; ring
    · simp only [snd_add, DualNumber.snd_mul, fst_add, c, fst_inl, snd_inl, fst_inr, snd_inr]; ring
  have W : WPt k S ((uS O D.K (k + k + 1)).map φ) (inl (ψ₀ (βW O k))) τ' bb := by
    refine locusPoint_of_nonZeroDivisor sol H.tri (reg_dual (fτ ▸ hτ)) X (fun v g => ?_) fun v i l => ?_
    · rw [K φ b m v.1 v.2 g, X, smul_smul]
      congr 2
      simp only [τ', tHat, map_prod, Sol.map_toLoc, Loc.map_t, Function.comp]; ring
    · exact (cont_b ψ₀ W₀ v i l).add (cont_d l' (le_sup_left.trans s) hd v.1 _ _)
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_lift ψ₀ φ b rfl fτ (fun v g i l => by simp [bb]) W (le_sup_right.trans (s.trans m))
  refine ⟨ψ, _, hβ, h1, sup_le h5 ((Ideal.span_singleton_le_iff_mem _).2 ?_), fun a => by rw [h2, c]⟩
  simp only [RingHom.mem_ker, aE, zeta, map_sub, map_mul, map_intCast, map_pow, map_natCast, h2, h3, h4, τ', sub_self]

omit hτ in
theorem base_V {σ : ℤ} {e : ℕ} (ha : ψ₀ (aE O k σ e) = 0) {v} (hv : v ∈ DistinguishedWildPrimes D) (g) :
    lowerRightBlock₃ k v (((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))).c v g).y = upperLeftBlock₃ k v (((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))).c v g).y +
        (sgn v * ((σ : B) * ((p : B) ^ (e + 1) * ∏ j, ((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))).t j))) •
          upperRightBlock₆ k v (((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))).c v g).y := by
  simp only [aE, zeta, map_sub, map_mul, map_intCast, map_pow, map_natCast, sub_eq_zero] at ha
  rw [W₀.V ⟨v, hv⟩ g, W₀.X ⟨v, hv⟩ g, smul_smul, ha]
  congr 2
  simp only [tHat, map_prod, Sol.map_toLoc, Loc.map_t, Function.comp, AlgHom.comp_apply]; ring

omit hτ in
theorem split_le (hβ : ψ₀ (βW O k) = 0) {b₀ : ℕ} (H : Holds O (RankInduction₂.blk D b₀) ((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))).toLoc) :
    (split D b₀ k).all O (k + k + 1) S ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)) := by
  have := Rep.local_comp ψ₀ (solutionInclusion O k)
  refine sup_le ((sols_le_ker _).2 W₀.sol) ((holds_iff _ _).2 fun r hr => ?_)
  cases hr with
  | w => exact H _ .w
  | tri v g i l o => exact H _ (.tri v g i l o)
  | chr v g i => exact H _ (.chr v g i)
  | tors v g j a => exact H _ (.tors v g j a)
  | wt v g i x a m => exact H _ (.wt v g i x a m)
  | zero j a => exact absurd a (Set.notMem_empty _)
  | half v g i l a _ => exact absurd a (Set.notMem_empty _)
  | tie v g i l a => exact absurd a (Set.notMem_empty _)
  | modp _ a _ => exact absurd a id
  | cut v g i l a =>
    obtain ⟨j, ⟨hv, rfl⟩, a⟩ := a
    have X := W₀.X ⟨v, hv⟩ g
    rw [hβ, zero_smul] at X
    have key (i l : Fin (j + j + 1 + 1)) (a : i.1 ≤ j ↔ j < l.1) :
        hat j v (((uS O D.K (j + j + 1)).map (ψ₀.comp (solutionInclusion O j))).c v g).y i l = 0 := by
      have e := bl_hat_eq_fromBlocks (H.tri v g)
      rw [X] at e
      obtain ⟨i, rfl⟩ := (eqv j).surjective i
      obtain ⟨l, rfl⟩ := (eqv j).surjective l
      refine (congrFun₂ e i l).trans ?_
      rcases i with i | i <;> rcases l with l | l <;> have := i.2 <;> have := l.2 <;> simp only [eqv_inl_val, eqv_inr_val] at a
      · omega
      · rfl
      · rfl
      · omega
    unfold hat at key
    split_ifs at key
    · exact key i l a
    · exact (Matrix.transpose_apply _ l i).symm.trans (key l i (by omega))

end ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth

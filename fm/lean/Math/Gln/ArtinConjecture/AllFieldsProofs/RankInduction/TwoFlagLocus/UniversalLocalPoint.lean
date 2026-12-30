import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.LocalConditionStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : WildPrime D.K) (y : Mat (k + k + 1) R)
theorem hat_map : hat k v (y.map f) = (hat k v y).map f := by unfold hat; split_ifs <;> rfl
theorem upperLeftBlock_map : upperLeftBlock₃ k v (y.map f) = (upperLeftBlock₃ k v y).map f := by ext; simp [upperLeftBlock₃, hat_map]
theorem upperRightBlock_map : upperRightBlock₆ k v (y.map f) = (upperRightBlock₆ k v y).map f := by ext; simp [upperRightBlock₆, hat_map]
theorem blkV'_map : lowerRightBlock₃ k v (y.map f) = (lowerRightBlock₃ k v y).map f := by ext; simp [lowerRightBlock₃, hat_map]
theorem sgn_map : f (sgn v) = sgn v := by unfold sgn; split_ifs <;> simp
theorem tilde_map (V b : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (s : R) :
    tilde k (V.map f) (b.map f) (f s) = (tilde k V b s).map f := by
  ext (i | i) (j | j) <;> simp [tilde]
end

theorem WLocPt.map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (f : R →+* R') [IsLocalHom f]
    {P : Loc D.K (k + k + 1) R} {β τ : R} {bb} (h : WLocPt k P β τ bb) :
    WLocPt k (P.map f) (f β) (f τ) fun v g => (bb v g).map f := by
  have e (v : WildPrime D.K) : sgn v * f τ = f (sgn v * τ) := by rw [map_mul, sgn_map]
  refine ⟨Rep.loc_map f h.loc, fun v g => ?_, fun v g => ?_, fun v g i l o => ?_, fun v g g' => ?_, fun v i l => (h.cont v i l).localHom f⟩
  · change upperRightBlock₆ k v.1 ((P.c v.1 g).y.map f) = _
    rw [upperRightBlock_map, h.X]; ext; simp
  · change lowerRightBlock₃ k v.1 ((P.c v.1 g).y.map f) = upperLeftBlock₃ k v.1 ((P.c v.1 g).y.map f) + _
    rw [blkV'_map, upperLeftBlock_map, h.V, e]; ext; simp
  · simp [h.tri v g i l o]
  · change tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map f)) _ _ = if _ then tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map f)) _ _ * tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map f)) _ _
      else tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map f)) _ _ * tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map f)) _ _
    simp only [upperLeftBlock_map, e, tilde_map, h.mul]
    split_ifs <;> exact Matrix.map_mul

theorem WLocPt.sep {R : Type} [CommRing R] {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] {f : ∀ i, R →+* C i} (s : Rep.Sep f)
    {P : Loc D.K (k + k + 1) R} {β τ : R} {bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    (h : ∀ i, WLocPt k (P.map (f i)) (f i β) (f i τ) fun v g => (bb v g).map (f i)) : WLocPt k P β τ bb := by
  have e (i) (v : WildPrime D.K) : sgn v * f i τ = f i (sgn v * τ) := by rw [map_mul, sgn_map]
  refine ⟨s.loc fun i => (h i).loc, fun v g => ?_, fun v g => ?_, fun v g a l o => s.eq fun i => ?_, fun v g g' => ?_,
    fun v a l => s.cont fun i => (h i).cont v a l⟩
  · ext a l
    refine s.eq fun i => ?_
    have := (h i).X v g
    change upperRightBlock₆ k v.1 ((P.c v.1 g).y.map (f i)) = _ at this
    rw [upperRightBlock_map] at this
    simpa using congrFun₂ this a l
  · ext a l
    refine s.eq fun i => ?_
    have := (h i).V v g
    change lowerRightBlock₃ k v.1 ((P.c v.1 g).y.map (f i)) = upperLeftBlock₃ k v.1 ((P.c v.1 g).y.map (f i)) + _ at this
    rw [blkV'_map, upperLeftBlock_map, e] at this
    simpa using congrFun₂ this a l
  · simpa using (h i).tri v g a l o
  · ext a l
    refine s.eq fun i => ?_
    have := (h i).mul v g g'
    change tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map (f i))) _ _ = if _ then tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map (f i))) _ _ * tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map (f i))) _ _
      else tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map (f i))) _ _ * tilde k (upperLeftBlock₃ k v.1 ((P.c v.1 _).y.map (f i))) _ _ at this
    simp only [upperLeftBlock_map, e, tilde_map, ← Matrix.map_mul] at this
    split_ifs at this ⊢ <;> exact congrFun₂ this a l

variable (O k) in
def bW (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : Matrix (Fin (k + 1)) (Fin (k + 1)) (Ser O (LocusLocalCoord D k)) := .of fun i l => Ser.X O (.inr (.b v g i l))

variable (O k) in
def IsLocusLocalPoint (B : Type) [CommRing B] [Algebra O B] (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) : Prop :=
  WLocPt k ((tautologicalLocalData O k).map f) (f (Ser.X O (.inr .beta))) (f (Ser.X O (.inr .tau))) fun v g => (bW O k v g).map f

theorem blocks_one₂ {R : Type} [CommRing R] (v : WildPrime D.K) : upperLeftBlock₃ k v (1 : Mat (k + k + 1) R) = 1 ∧ lowerRightBlock₃ k v (1 : Mat (k + k + 1) R) = 1 ∧
    upperRightBlock₆ k v (1 : Mat (k + k + 1) R) = 0 := by
  have h : hat k v (1 : Mat (k + k + 1) R) = 1 := by unfold hat; split_ifs <;> simp
  have a (i : Fin (k + 1)) : (sh 0 i : Fin (k + k + 1 + 1)).1 = 0 + i := FlaggedLoci.sh_val i (by omega)
  have b (i : Fin (k + 1)) : (sh (k + 1) i : Fin (k + k + 1 + 1)).1 = k + 1 + i := FlaggedLoci.sh_val i (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> ext i l <;> simp only [upperLeftBlock₃, lowerRightBlock₃, upperRightBlock₆, h, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff, a, b, Matrix.zero_apply]
  · simp
  · simp
  · rw [if_neg (by have := i.2; omega)]

variable (O D k) in
theorem problem_W : Rep.IsProblem p (IsLocusLocalPoint O (D := D) k) where
  map g l h := (WLocPt.map g.toRingHom h :)
  sep g s h := WLocPt.sep s h
  triv {B} _ _ f _ z := by
    have e : (tautologicalLocalData O k).map f = .of fun _ => 0 := by simp only [tautologicalLocalData, Rep.loc_map_of, z]
    have e' (v g) : (bW O k v g).map f = 0 := by ext; simp [bW, z]
    have y (v : WildPrime D.K) (g) : ((Loc.of fun _ : LCo D.K (k + k + 1) => (0 : B)).c v g).y = 1 := by simp [Loc.of, Rep.of_zero]
    simp only [IsLocusLocalPoint, e, e', z]
    refine ⟨Rep.loc_zero, fun v g => ?_, fun v g => ?_, fun _ _ _ _ _ => rfl, fun v g h => ?_, fun _ _ _ => .const _⟩
    · simp [y, blocks_one₂]
    · simp [y, blocks_one₂]
    · simp [y, blocks_one₂, tilde]
  rigid := by
    choose s fin h using fun v : WildPrime D.K => Rep.gens_dec v.1
    obtain ⟨A, r⟩ := Rep.rigid_loc (k + k + 1) D.K
    have fS : (Set.range (fun a : A => (Sum.inl a.1 : LocusLocalCoord D k)) ∪ ({.inr .beta, .inr .tau} ∪
        Set.range fun x : (Σ v : DistinguishedWildPrimes D, s v.1) × Fin (k + 1) × Fin (k + 1) => .inr (.b x.1.1 x.1.2.1 x.2.1 x.2.2))).Finite :=
      (Set.finite_range _).union ((Set.toFinite _).union (Set.finite_range _))
    refine ⟨fS.toFinset, fun B _ _ _ f ch nil m w z => ?_⟩
    simp only [Set.Finite.mem_toFinset] at z
    have co (a) : ((tautologicalLocalData O k).map f).co a = f (Ser.X O (.inl a)) := by simp only [tautologicalLocalData, Rep.loc_map_of, Rep.loc_co_of]
    have l := r B _ ch nil (fun a => (congrArg (· ∈ maximalIdeal B) (co a)).mpr (m (.inl a))) w.loc fun a ha => (co a).trans (z _ (.inl ⟨⟨a, ha⟩, rfl⟩))
    have τ0 : f (Ser.X O (.inr .tau)) = 0 := z _ (.inr (.inl (by simp)))
    have y (v g) : (((tautologicalLocalData O k).map f).c v g).y = 1 := congrArg El.y (Rep.eq_one.2 fun a => l (.c v g a))
    rintro (a | _ | _ | ⟨v, g, i, j⟩)
    · exact (co a).symm.trans (l a)
    · exact z _ (.inr (.inl (by simp)))
    · exact τ0
    · refine Rep.Gens.add ch nil (h v.1) (w.cont v i j) (fun g hg => z _ (.inr (.inr ⟨(⟨v, g, hg⟩, i, j), rfl⟩))) (fun a b => ?_) g
      have := w.mul v a b
      simp only [y, blocks_one₂, τ0, mul_zero, tilde, zero_smul, add_zero, Matrix.fromBlocks_multiply] at this
      split_ifs at this <;> simpa [add_comm] using congrFun₂ this (.inl i) (.inr j)

theorem wLocCore_eq : wLocCore O (D := D) k = Rep.ideal (IsLocusLocalPoint O (D := D) k) := by
  simp only [wLocCore, Ser.cut, Rep.ideal, IsLocusLocalPoint, tautologicalLocalData, Rep.loc_map_of]
  rfl

theorem isCompleteNoetherianLocal_locus_quotient : IsCNL (Ser O (LocusLocalCoord D k) ⧸ wLocCore O (D := D) k) := by
  rw [wLocCore_eq]; exact (problem_W O D k).universal.1

theorem core_le_ker {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O (LocusLocalCoord D k) →ₐ[O] B) [IsLocalHom f] :
    wLocCore O (D := D) k ≤ RingHom.ker f ↔ IsLocusLocalPoint O k B f := by
  rw [wLocCore_eq, (problem_W O D k).le_ker]

end ArtinAllFieldsProofs.TwoFlagLocus.L

import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.LocalConditionStatement
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.W
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (k : ℕ)

section maps
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')

theorem hat_map (v : WildPrime D.K) (y : Mat (k + k + 1) R) : hat k v (y.map f) = (hat k v y).map f := by
  unfold hat; split_ifs <;> simp [Matrix.transpose_map]

theorem upperLeftBlock_map_comm (v : WildPrime D.K) (y : Mat (k + k + 1) R) : upperLeftBlock₃ k v (y.map f) = (upperLeftBlock₃ k v y).map f := by
  ext i l; simp [upperLeftBlock₃, hat_map]
theorem upperRightBlock_map_comm (v : WildPrime D.K) (y : Mat (k + k + 1) R) : upperRightBlock₆ k v (y.map f) = (upperRightBlock₆ k v y).map f := by
  ext i l; simp [upperRightBlock₆, hat_map]
theorem blkV'_map (v : WildPrime D.K) (y : Mat (k + k + 1) R) : lowerRightBlock₃ k v (y.map f) = (lowerRightBlock₃ k v y).map f := by
  ext i l; simp [lowerRightBlock₃, hat_map]
theorem sgn_map (v : WildPrime D.K) : f (sgn (R := R) v) = sgn v := by
  unfold sgn; split_ifs <;> simp
theorem smul_map {m : Type} (r : R) (M : Matrix m m R) : (r • M).map f = f r • M.map f := by
  ext; simp
theorem tilde_map (V b : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (s : R) :
    (tilde k V b s).map f = tilde k (V.map f) (b.map f) (f s) := by
  simp [tilde, Matrix.fromBlocks_map, Matrix.map_add, smul_map]

end maps

structure LocusEquations {R : Type} [CommRing R] (c : ∀ v : WildPrime D.K, Dec v.1 → El (k + k + 1) R) (β τ : R)
    (bb : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Matrix (Fin (k + 1)) (Fin (k + 1)) R) : Prop where
  X : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), upperRightBlock₆ k v.1 (c v.1 g).y = β • bb v g
  V : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1), lowerRightBlock₃ k v.1 (c v.1 g).y = upperLeftBlock₃ k v.1 (c v.1 g).y + (sgn v.1 * τ) • bb v g
  tri : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i l : Fin (k + 1)), l < i → bb v g i l = 0
  mul : ∀ (v : DistinguishedWildPrimes D) (g h : Dec v.1.1),
    tilde k (upperLeftBlock₃ k v.1 (c v.1 (g * h)).y) (bb v (g * h)) (sgn v.1 * τ) =
      if up v.1.1 then tilde k (upperLeftBlock₃ k v.1 (c v.1 g).y) (bb v g) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (c v.1 h).y) (bb v h) (sgn v.1 * τ)
      else tilde k (upperLeftBlock₃ k v.1 (c v.1 h).y) (bb v h) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (c v.1 g).y) (bb v g) (sgn v.1 * τ)
  cont : ∀ (v : DistinguishedWildPrimes D) (i l : Fin (k + 1)), IsCont R fun g : Dec v.1.1 => bb v g i l

theorem wLocPt_iff {R : Type} [CommRing R] (P : Loc D.K (k + k + 1) R) (β τ : R) (bb) :
    WLocPt k P β τ bb ↔ IsLoc P ∧ LocusEquations k P.c β τ bb :=
  ⟨fun h => ⟨h.loc, ⟨h.X, h.V, h.tri, h.mul, h.cont⟩⟩, fun h => ⟨h.1, h.2.X, h.2.V, h.2.tri, h.2.mul, h.2.cont⟩⟩

theorem wPt_iff {R : Type} [CommRing R] (S : D.K.Lev) (P : Sol D.K (k + k + 1) R) (β τ : R) (bb) :
    WPt k S P β τ bb ↔ IsSol S P ∧ LocusEquations k P.c β τ bb :=
  ⟨fun h => ⟨h.sol, ⟨h.X, h.V, h.tri, h.mul, h.cont⟩⟩, fun h => ⟨h.1, h.2.X, h.2.V, h.2.tri, h.2.mul, h.2.cont⟩⟩

theorem LocusEquations.map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (f : R →+* R') [IsLocalHom f]
    {c : ∀ v : WildPrime D.K, Dec v.1 → El (k + k + 1) R} {β τ : R} {bb} (h : LocusEquations k c β τ bb) :
    LocusEquations k (fun v g => (c v g).map f) (f β) (f τ) fun v g => (bb v g).map f := by
  refine ⟨fun v g => ?_, fun v g => ?_, fun v g i l hl => ?_, fun v g g' => ?_, fun v i l => ?_⟩
  · rw [El.map_y, upperRightBlock_map_comm, h.X, smul_map]
  · rw [El.map_y, blkV'_map, upperLeftBlock_map_comm, h.V]; ext a b; simp [sgn_map]
  · show f (bb v g i l) = 0
    rw [h.tri v g i l hl, map_zero]
  · have e := congrArg (fun M => M.map f) (h.mul v g g')
    simp only [tilde_map, map_mul, sgn_map] at e
    simp only [El.map_y, upperLeftBlock_map_comm]
    rw [e]; split_ifs <;> simp [Matrix.map_mul, tilde_map, map_mul, sgn_map]
  · simpa using (h.cont v i l).localHom f

theorem LocusEquations.sep {B : Type} [CommRing B] {ι : Type 1} {C : ι → Type} [∀ i, CommRing (C i)] {g : ∀ i, B →+* C i}
    (s : Rep.Sep g) {c : ∀ v : WildPrime D.K, Dec v.1 → El (k + k + 1) B} {β τ : B} {bb}
    (h : ∀ i, LocusEquations k (fun v x => (c v x).map (g i)) (g i β) (g i τ) fun v x => (bb v x).map (g i)) : LocusEquations k c β τ bb := by
  refine ⟨fun v x => Matrix.ext fun a b => s.eq fun i => ?_, fun v x => Matrix.ext fun a b => s.eq fun i => ?_,
    fun v x a b hl => s.eq fun i => ?_, fun v x y => ?_, fun v a b => s.cont fun i => by simpa using (h i).cont v a b⟩
  · have := congrFun₂ ((h i).X v x) a b
    simp only [El.map_y, upperRightBlock_map_comm, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp [this]
  · have := congrFun₂ ((h i).V v x) a b
    simp only [El.map_y, blkV'_map, upperLeftBlock_map_comm, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp [this, sgn_map]
  · have := (h i).tri v x a b hl
    simpa using this
  · have e : ∀ i, (tilde k (upperLeftBlock₃ k v.1 (c v.1 (x * y)).y) (bb v (x * y)) (sgn v.1 * τ)).map (g i) =
        (if up v.1.1 then tilde k (upperLeftBlock₃ k v.1 (c v.1 x).y) (bb v x) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (c v.1 y).y) (bb v y) (sgn v.1 * τ)
        else tilde k (upperLeftBlock₃ k v.1 (c v.1 y).y) (bb v y) (sgn v.1 * τ) * tilde k (upperLeftBlock₃ k v.1 (c v.1 x).y) (bb v x) (sgn v.1 * τ)).map (g i) := by
      intro i
      have e := (h i).mul v x y
      simp only [El.map_y, upperLeftBlock_map_comm] at e
      rw [show sgn v.1 * g i τ = g i (sgn v.1 * τ) by rw [map_mul, sgn_map]] at e
      simp only [← tilde_map] at e
      rw [e]; split_ifs <;> simp [Matrix.map_mul]
    exact Matrix.ext fun a b => s.eq fun i => congrFun₂ (e i) a b

theorem sh_ne (i l : Fin (k + 1)) : (sh 0 i : Fin (k + k + 1 + 1)) ≠ sh (k + 1) l := fun e => by
  have := congrArg Fin.val e
  rw [FlaggedLoci.sh_val i (by omega), FlaggedLoci.sh_val l (by omega)] at this
  omega

theorem sh_inj (c : ℕ) (hc : c ≤ k + 1) {i l : Fin (k + 1)} (e : (sh c i : Fin (k + k + 1 + 1)) = sh c l) : i = l := by
  have := congrArg Fin.val e
  rw [FlaggedLoci.sh_val i (by omega), FlaggedLoci.sh_val l (by omega)] at this
  exact Fin.ext (by omega)

theorem hat_one (v : WildPrime D.K) {R : Type} [CommRing R] : hat k v (1 : Mat (k + k + 1) R) = 1 := by
  unfold hat; split_ifs <;> simp

theorem upperLeftBlock_one_eq_one₂ (v : WildPrime D.K) {R : Type} [CommRing R] : upperLeftBlock₃ k v (1 : Mat (k + k + 1) R) = 1 := by
  ext i l; simp only [upperLeftBlock₃, hat_one, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = l
  · simp [h]
  · simp only [h, if_false]
    exact if_neg fun e => h (sh_inj k 0 (by omega) e)

theorem blkV'_one (v : WildPrime D.K) {R : Type} [CommRing R] : lowerRightBlock₃ k v (1 : Mat (k + k + 1) R) = 1 := by
  ext i l; simp only [lowerRightBlock₃, hat_one, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = l
  · simp [h]
  · simp only [h, if_false]
    exact if_neg fun e => h (sh_inj k (k + 1) le_rfl e)

theorem upperRightBlock_one_eq_zero₂ (v : WildPrime D.K) {R : Type} [CommRing R] : upperRightBlock₆ k v (1 : Mat (k + k + 1) R) = 0 := by
  ext i l; simp [upperRightBlock₆, hat_one, sh_ne]

theorem tilde_one {R : Type} [CommRing R] (b b' : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    tilde k 1 b 0 * tilde k 1 b' 0 = tilde k 1 (b + b') 0 := by
  simp [tilde, Matrix.fromBlocks_multiply, add_comm]

theorem tilde_inj {R : Type} [CommRing R] {b b' : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (e : tilde k 1 b 0 = tilde k 1 b' 0) : b = b' :=
  (Matrix.fromBlocks_inj.1 e).2.1

theorem LocusEquations.one {R : Type} [CommRing R] : LocusEquations k (D := D) (fun _ _ => (1 : El (k + k + 1) R)) 0 0 fun _ _ => 0 := by
  refine ⟨fun v g => by simp [upperRightBlock_one_eq_zero₂], fun v g => by simp [upperLeftBlock_one_eq_one₂, blkV'_one], fun _ _ _ _ _ => rfl, fun v g h => ?_,
    fun _ _ _ => .const _⟩
  simp only [El.one_y, upperLeftBlock_one_eq_one₂, mul_zero]
  have : tilde k (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) 0 0 = 1 := by simp [tilde, Matrix.fromBlocks_one]
  rw [this]; split_ifs <;> simp

theorem LocusEquations.add_of_one {R : Type} [CommRing R] {β : R} {bb} (h : LocusEquations k (D := D) (fun _ _ => (1 : El (k + k + 1) R)) β 0 bb)
    (v : DistinguishedWildPrimes D) (i l : Fin (k + 1)) (g g' : Dec v.1.1) : bb v (g * g') i l = bb v g i l + bb v g' i l := by
  have e := h.mul v g g'
  simp only [El.one_y, upperLeftBlock_one_eq_one₂, mul_zero, tilde_one] at e
  split_ifs at e
  · rw [tilde_inj k e]; rfl
  · rw [tilde_inj k e, Matrix.add_apply, add_comm]

section problems
variable (O : Type) [CommRing O] [IsScal p O]

def ΦL : ∀ (B : Type) [CommRing B] [Algebra O B], (Ser O (LocusLocalCoord D k) →ₐ[O] B) → Prop :=
  fun _ _ _ f => WLocPt k (Loc.of fun s => f (Ser.X O (.inl s))) (f (Ser.X O (.inr .beta))) (f (Ser.X O (.inr .tau)))
    fun v g => .of fun i l => f (Ser.X O (.inr (.b v g i l)))

def ΦW (S : D.K.Lev) : ∀ (B : Type) [CommRing B] [Algebra O B], (Ser O (WCo D k) →ₐ[O] B) → Prop :=
  fun _ _ _ f => WPt k S (Sol.of fun s => f (Ser.X O (.inl s))) (f (Ser.X O (.inr .beta))) (f (Ser.X O (.inr .tau)))
    fun v g => .of fun i l => f (Ser.X O (.inr (.b v g i l)))

theorem wLocCore_eq : wLocCore O k (D := D) = Rep.ideal (ΦL k O) := rfl
theorem wCore_eq (S : D.K.Lev) : wCore O k S = Rep.ideal (ΦW k O S) := rfl

theorem loc_c_of {B : Type} [CommRing B] (c : LCo D.K (k + k + 1) → B) (h : ∀ a, c a = 0) (v : WildPrime D.K) (g : Dec v.1) :
    (Loc.of c).c v g = 1 := by
  have : c = fun _ => 0 := funext h
  subst this
  exact Rep.of_zero

theorem sol_c_of {B : Type} [CommRing B] (c : SCo D.K (k + k + 1) → B) (h : ∀ a, c a = 0) (v : WildPrime D.K) (g : Dec v.1) :
    (Sol.of c).c v g = 1 := by
  have : c = fun _ => 0 := funext h
  subst this
  exact Rep.of_zero

theorem problem_localDescMorphism : Rep.IsProblem p (ΦL k O (D := D)) where
  map {B C} _ _ _ _ _ _ {f} g l h := by
    have := l
    rw [ΦL, wLocPt_iff] at h ⊢
    have e : (Loc.of fun s => g (f (Ser.X O (.inl s)))) = (Loc.of fun s => f (Ser.X O (.inl s))).map g :=
      (Rep.loc_map_of g _).symm
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    simp only [AlgHom.comp_apply]
    rw [e]
    exact ⟨Rep.loc_map g.toRingHom h.1, h.2.map k g.toRingHom⟩
  sep {B} _ _ {ι C} _ _ {f} g s h := by
    rw [ΦL, wLocPt_iff]
    have h' := fun i => (wLocPt_iff k _ _ _ _).1 (h i)
    simp only [AlgHom.comp_apply] at h'
    have e : ∀ i, (Loc.of fun s => g i (f (Ser.X O (.inl s)))) = (Loc.of fun s => f (Ser.X O (.inl s))).map (g i) :=
      fun i => (Rep.loc_map_of (g i) _).symm
    simp only [e] at h'
    exact ⟨s.loc fun i => (h' i).1, LocusEquations.sep k s fun i => (h' i).2⟩
  triv {B} _ _ f _ z := by
    rw [ΦL, wLocPt_iff]
    simp only [z]
    refine ⟨Rep.loc_zero, ?_⟩
    have : (Loc.of fun _ : LCo D.K (k + k + 1) => (0 : B)).c = fun _ _ => 1 :=
      funext fun v => funext fun g => loc_c_of k _ (fun _ => rfl) v g
    rw [this]
    convert LocusEquations.one k (D := D) (R := B) using 2
    funext g; ext; rfl
  rigid := by
    classical
    obtain ⟨A, r⟩ := Rep.rigid_loc (k + k + 1) D.K
    choose s hs h using fun v : DistinguishedWildPrimes D => Rep.gens_dec (F := D.K) v.1.1
    have : Fintype (DistinguishedWildPrimes D) := Fintype.ofFinite _
    let bs : Finset (LocusLocalCoord D k) := Finset.univ.biUnion fun v : DistinguishedWildPrimes D =>
      ((Set.toFinite (s v)).toFinset ×ˢ (Finset.univ ×ˢ Finset.univ)).image fun x => Sum.inr (LocusNewCoordinate.b v x.1 x.2.1 x.2.2)
    refine ⟨A.image Sum.inl ∪ {Sum.inr .beta, Sum.inr .tau} ∪ bs, fun B _ _ _ f ch nil m hΦ z => ?_⟩
    rw [ΦL, wLocPt_iff] at hΦ
    have zl : ∀ a, f (Ser.X O (.inl a)) = 0 := fun a => by
      have := r B (Loc.of fun s => f (Ser.X O (.inl s))) ch nil (fun a => by dsimp only; rw [Rep.loc_co_of]; exact m _) hΦ.1
        (fun a ha => by dsimp only; rw [Rep.loc_co_of]; exact z _ (by simp [ha])) a
      dsimp only at this
      rwa [Rep.loc_co_of] at this
    have zβ : f (Ser.X O (.inr .beta)) = 0 := z _ (by simp)
    have zτ : f (Ser.X O (.inr .tau)) = 0 := z _ (by simp)
    have hc := loc_c_of k _ zl
    have hW := hΦ.2
    rw [show (Loc.of fun s => f (Ser.X O (.inl s))).c = fun _ _ => 1 from funext fun v => funext fun g => hc v g, zτ] at hW
    rintro (a | ⟨⟩ | ⟨⟩ | ⟨v, g, i, l⟩)
    · exact zl a
    · exact zβ
    · exact zτ
    · refine Rep.Gens.add ch nil (h v) (u := fun g => f (Ser.X O (.inr (.b v g i l)))) (hW.cont v i l) (fun g hg => z _ ?_)
        (fun g g' => hW.add_of_one k v i l g g') g
      simp only [Finset.mem_union, bs, Finset.mem_biUnion, Finset.mem_image]
      exact Or.inr ⟨v, Finset.mem_univ _, ⟨g, i, l⟩, by simp [hg], rfl⟩

theorem problem_w (S : D.K.Lev) : Rep.IsProblem p (ΦW k O S) where
  map {B C} _ _ _ _ _ _ {f} g l h := by
    have := l
    rw [ΦW, wPt_iff] at h ⊢
    have e : (Sol.of fun s => g (f (Ser.X O (.inl s)))) = (Sol.of fun s => f (Ser.X O (.inl s))).map g :=
      (Rep.sol_map_of g _).symm
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    simp only [AlgHom.comp_apply]
    rw [e]
    exact ⟨Rep.sol_map g.toRingHom h.1, h.2.map k g.toRingHom⟩
  sep {B} _ _ {ι C} _ _ {f} g s h := by
    rw [ΦW, wPt_iff]
    have h' := fun i => (wPt_iff k S _ _ _ _).1 (h i)
    simp only [AlgHom.comp_apply] at h'
    have e : ∀ i, (Sol.of fun s => g i (f (Ser.X O (.inl s)))) = (Sol.of fun s => f (Ser.X O (.inl s))).map (g i) :=
      fun i => (Rep.sol_map_of (g i) _).symm
    simp only [e] at h'
    exact ⟨s.sol fun i => (h' i).1, LocusEquations.sep k s fun i => (h' i).2⟩
  triv {B} _ _ f _ z := by
    rw [ΦW, wPt_iff]
    simp only [z]
    refine ⟨Rep.sol_zero, ?_⟩
    have : (Sol.of fun _ : SCo D.K (k + k + 1) => (0 : B)).c = fun _ _ => 1 :=
      funext fun v => funext fun g => sol_c_of k _ (fun _ => rfl) v g
    rw [this]
    convert LocusEquations.one k (D := D) (R := B) using 2
    funext g; ext; rfl
  rigid := by
    classical
    obtain ⟨A, r⟩ := Rep.rigid_sol (k + k + 1) D.K S
    choose s hs h using fun v : DistinguishedWildPrimes D => Rep.gens_dec (F := D.K) v.1.1
    have : Fintype (DistinguishedWildPrimes D) := Fintype.ofFinite _
    let bs : Finset (WCo D k) := Finset.univ.biUnion fun v : DistinguishedWildPrimes D =>
      ((Set.toFinite (s v)).toFinset ×ˢ (Finset.univ ×ˢ Finset.univ)).image fun x => Sum.inr (LocusNewCoordinate.b v x.1 x.2.1 x.2.2)
    refine ⟨A.image Sum.inl ∪ {Sum.inr .beta, Sum.inr .tau} ∪ bs, fun B _ _ _ f ch nil m hΦ z => ?_⟩
    rw [ΦW, wPt_iff] at hΦ
    have zl : ∀ a, f (Ser.X O (.inl a)) = 0 := fun a => by
      have := r B (Sol.of fun s => f (Ser.X O (.inl s))) ch nil (fun a => by dsimp only; rw [Rep.sol_co_of]; exact m _) hΦ.1
        (fun a ha => by dsimp only; rw [Rep.sol_co_of]; exact z _ (by simp [ha])) a
      dsimp only at this
      rwa [Rep.sol_co_of] at this
    have zβ : f (Ser.X O (.inr .beta)) = 0 := z _ (by simp)
    have zτ : f (Ser.X O (.inr .tau)) = 0 := z _ (by simp)
    have hc := sol_c_of k _ zl
    have hW := hΦ.2
    rw [show (Sol.of fun s => f (Ser.X O (.inl s))).c = fun _ _ => 1 from funext fun v => funext fun g => hc v g, zτ] at hW
    rintro (a | ⟨⟩ | ⟨⟩ | ⟨v, g, i, l⟩)
    · exact zl a
    · exact zβ
    · exact zτ
    · refine Rep.Gens.add ch nil (h v) (u := fun g => f (Ser.X O (.inr (.b v g i l)))) (hW.cont v i l) (fun g hg => z _ ?_)
        (fun g g' => hW.add_of_one k v i l g g') g
      simp only [Finset.mem_union, bs, Finset.mem_biUnion, Finset.mem_image]
      exact Or.inr ⟨v, Finset.mem_univ _, ⟨g, i, l⟩, by simp [hg], rfl⟩

end problems

end ArtinAllFieldsProofs.TwoFlagLocus.W

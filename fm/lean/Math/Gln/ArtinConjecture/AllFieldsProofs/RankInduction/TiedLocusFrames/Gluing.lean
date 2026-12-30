import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LinkedSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TiedLocalLift.GluedLocalLift
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
open ArtinAllFields.Gal

section Aux
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : ArtinAllFields.Fld E}

def solOf {n : ℕ} {R : Type} [CommRing R] (P : Loc F n R) : Sol F n R := ⟨P, fun _ => 1, fun _ _ => 0, fun _ => 1⟩

theorem loc_sub_map {n c k : ℕ} {R R' H : Type} [CommRing R] [CommRing R'] [FunLike H R R'] [RingHomClass H R R'] (f : H)
    [IsLocalHom f] (P : Loc F n R) :
    (P.sub c k).map f = (P.map f).sub c k :=
  congrArg Sol.toLoc (Summands₂.sub_map f (solOf P) (c := c) (k := k))

theorem loc_map_map {n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (f : R → R') (f' : R' → R'') (P : Loc F n R) :
    (P.map f).map f' = P.map (f' ∘ f) := rfl

theorem hom_comp {n : ℕ} {B B' : Type} [CommRing B] [Algebra O B] [IsLocalRing B] [AnalyticLocalRing O B] [CommRing B'] [Algebra O B']
    [IsLocalRing B'] [AnalyticLocalRing O B'] (φ : B →ₐ[O] B') [IsLocalHom φ] {P : Loc F n B} (m : ∀ a, P.co a ∈ maximalIdeal B) :
    φ.comp (Loc.hom O P) = Loc.hom O (P.map φ) := by
  have : IsLocalHom (Loc.hom O P) := (Ser.isLocalHom_iff _).2 fun a => by rw [Loc.hom, Ser.ev_X m]; exact m a
  have : IsLocalHom (φ.comp (Loc.hom O P)) := Rep.local_comp φ (Loc.hom O P)
  refine (Loc.hom_map (φ.comp (Loc.hom O P))).symm.trans (congrArg (Loc.hom O) ?_)
  rw [AlgHom.coe_comp, ← loc_map_map, Loc.map_hom m]
end Aux

section K
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem solOf_mem {n : ℕ} {B : Type} [CommRing B] [IsLocalRing B] {P : Loc D.K n B} (m : ∀ a, P.co a ∈ maximalIdeal B) (a) :
    (solOf P).co a ∈ maximalIdeal B := by
  cases a with
  | loc a => exact m a
  | x g a => cases a <;> simp [solOf, Sol.co, ElementCoordinate.val]
  | η v i => simp [solOf, Sol.co]
  | j v a => cases a <;> simp [solOf, Sol.co, ElementCoordinate.val]

theorem univLocal_coord_mem_max {n : ℕ} (a) : (uL O D.K n).co a ∈ maximalIdeal (𝕃 O D.K n) := by
  rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem sub_univLocal_coord_mem_maximalIdeal {n c k : ℕ} (hc : c + k ≤ n) (a) : ((uL O D.K n).sub c k).co a ∈ maximalIdeal (𝕃 O D.K n) :=
  Summands₂.sub_mem (P := solOf (uL O D.K n)) (solOf_mem univLocal_coord_mem_max) hc (.loc a)

theorem subMap_toLoc {n c k : ℕ} (hc : c + k ≤ n) :
    (subMap O D.K n c k).comp (toLoc O D.K k) = (toLoc O D.K n).comp (Loc.hom O ((uL O D.K n).sub c k)) := by
  rw [toLoc, hom_comp _ (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a)), hom_comp _ (sub_univLocal_coord_mem_maximalIdeal hc), ← Sol.map_toLoc, map_subMap hc]
  congr 1
  change (uS O D.K n).toLoc.sub c k = _
  rw [← map_toLoc]
  exact (loc_sub_map (toLoc O D.K n : 𝕃 O D.K n →+* 𝒰 O D.K n) (uL O D.K n)).symm
end K

section KE
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

open scoped Classical in
noncomputable def eraseLoc (n : ℕ) (Z : WildPrime D.K → Set ℕ) : Loc D.K n (𝕃 O D.K n) := { uL O D.K n with
  c := fun v g => ⟨.of fun i k => if Across (Z v) i k then 0 else ((uL O D.K n).c v g).y i k, ((uL O D.K n).c v g).e⟩ }

omit [IsScal p O] in
theorem erase_eq (n : ℕ) (Z : WildPrime D.K → Set ℕ) : erase O n Z = Loc.hom O (eraseLoc (O := O) n Z) := rfl

theorem eraseLoc_mem (n : ℕ) (Z : WildPrime D.K → Set ℕ) (a) : (eraseLoc (O := O) n Z).co a ∈ maximalIdeal (𝕃 O D.K n) := by
  rcases a with a | j | ⟨v, g, ⟨i, l⟩ | j⟩
  · exact univLocal_coord_mem_max (.par a)
  · exact univLocal_coord_mem_max (.t j)
  · by_cases h : Across (Z v) i l
    · have : i ≠ l := fun e => FlaggedLoci.across_ne h (by rw [e])
      simp [eraseLoc, Loc.co, ElementCoordinate.val, h, Matrix.one_apply_ne this]
    · have := univLocal_coord_mem_max (O := O) (D := D) (n := n) (.c v g (.y i l))
      simpa [eraseLoc, Loc.co, ElementCoordinate.val, h] using this
  · exact univLocal_coord_mem_max (.c v g (.e j))

omit [IsScal p O] in
theorem eraseLoc_sub (k c : ℕ) (hc : c = 0 ∨ c = k + 1) :
    (eraseLoc (O := O) (D := D) (k + k + 1) (fun _ => {k})).sub c k = (uL O D.K (k + k + 1)).sub c k := by
  have hck : c + k ≤ k + k + 1 := by omega
  have na (i l : Fin (k + 1)) : ¬ Across {k} (sh c i : Fin (k + k + 1 + 1)).1 (sh c l : Fin (k + k + 1 + 1)).1 := by
    rw [Summands₂.sh_val hck, Summands₂.sh_val hck]; simp only [Across, Set.mem_singleton_iff, exists_eq_left]; omega
  refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ (funext fun j => ?_))
  · ext i l; simp [Loc.sub, submatrixElement, eraseLoc, na]
  · simp only [Loc.sub, submatrixElement, eraseLoc]
    congr 1
    split_ifs with h
    · rw [minor, minor]
      congr 1; congr 1
      ext i l
      have : ¬ Across {k} i.1.1 l.1.1 := by
        have hi : c + k < i.1.1 := i.2
        have hl : c + k < l.1.1 := l.2
        simp only [Across, Set.mem_singleton_iff, exists_eq_left]; omega
      simp [ArtinAllFields.Gal.blk, toMat, this]
    · rfl

theorem erase_comp_sub (k c : ℕ) (hc : c = 0 ∨ c = k + 1) :
    (erase O (k + k + 1) (fun _ : WildPrime D.K => {k})).comp (Loc.hom O ((uL O D.K (k + k + 1)).sub c k)) =
      Loc.hom O ((uL O D.K (k + k + 1)).sub c k) := by
  have hck : c + k ≤ k + k + 1 := by omega
  have : IsLocalHom (erase O (k + k + 1) (fun _ : WildPrime D.K => {k})) := (Ser.isLocalHom_iff _).2 fun a => by
    rw [erase_eq, Loc.hom, Ser.ev_X (eraseLoc_mem _ _)]; exact eraseLoc_mem _ _ a
  rw [hom_comp _ (sub_univLocal_coord_mem_maximalIdeal hck), show (⇑(erase O (k + k + 1) (fun _ : WildPrime D.K => {k})) : _ → _) =
    ⇑((erase O (k + k + 1) (fun _ : WildPrime D.K => {k}) : _ →ₐ[O] _) : _ →+* _) from rfl, loc_sub_map]
  congr 1
  change ((uL O D.K (k + k + 1)).map (erase O (k + k + 1) (fun _ : WildPrime D.K => {k}))).sub c k = _
  rw [erase_eq, Loc.map_hom (eraseLoc_mem _ _), eraseLoc_sub k c hc]
end KE

section Glue
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {k : ℕ} {T : Type} [CommRing T]

def idx (k : ℕ) : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (k + k + 1 + 1) := finSumFinEquiv.trans (finCongr (by omega))
@[simp] theorem idx_inl (i : Fin (k + 1)) : (idx k (.inl i)).1 = i.1 := rfl
@[simp] theorem idx_inr (i : Fin (k + 1)) : (idx k (.inr i)).1 = k + 1 + i.1 := rfl

def gV (a : Fin k → T) (m : T) (b : Fin k → T) (j : Fin (k + k + 1)) : T :=
  if h : j.1 < k then a ⟨j.1, h⟩ else if h' : j.1 = k then m else b ⟨j.1 - (k + 1), by have := j.2; omega⟩
def gD (a b : Fin (k + 1) → T) (i : Fin (k + k + 1 + 1)) : T := Sum.elim a b ((idx k).symm i)
def gM (A B : Mat k T) : Mat (k + k + 1) T := Matrix.reindex (idx k) (idx k) (Matrix.fromBlocks A 0 0 B)

omit [CommRing T] in
theorem gluedDiagonal_inl (a b : Fin (k + 1) → T) (i) : gD a b (idx k (.inl i)) = a i := by simp [gD]
omit [CommRing T] in
theorem gluedDiagonal_inr (a b : Fin (k + 1) → T) (i) : gD a b (idx k (.inr i)) = b i := by simp [gD]
theorem gM_apply (A B : Mat k T) (x y) : gM A B (idx k x) (idx k y) = Matrix.fromBlocks A 0 0 B x y := by simp [gM]
theorem gM_mul (A B A' B' : Mat k T) : gM A B * gM A' B' = gM (A * A') (B * B') := by
  simp [gM, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
theorem gM_one : gM (1 : Mat k T) 1 = 1 := by simp [gM, Matrix.fromBlocks_one]
omit [CommRing T] in
theorem gluedVector_of_lt (a : Fin k → T) (m b) (j : Fin (k + k + 1)) (h : j.1 < k) : gV a m b j = a ⟨j.1, h⟩ := dif_pos h
omit [CommRing T] in
theorem gluedVector_of_eq (a : Fin k → T) (m b) (j : Fin (k + k + 1)) (h : j.1 = k) : gV a m b j = m := by
  rw [gV, dif_neg (by omega), dif_pos h]
omit [CommRing T] in
theorem gluedVector_of_gt (a : Fin k → T) (m b) (j : Fin (k + k + 1)) (h : k < j.1) : gV a m b j = b ⟨j.1 - (k + 1), by have := j.2; omega⟩ := by
  rw [gV, dif_neg (by omega), dif_neg (by omega)]

omit [CommRing T] in
theorem idx_surj (i : Fin (k + k + 1 + 1)) : ∃ x, idx k x = i := ⟨(idx k).symm i, by simp⟩

omit [CommRing T] in
theorem out_idx {up : Bool} (x y : Fin (k + 1)) : (Out up (idx k (.inl x)) (idx k (.inl y)) ↔ Out up x y) ∧
    (Out up (idx k (.inr x)) (idx k (.inr y)) ↔ Out up x y) := by
  cases up
  · simp only [Out, Bool.false_eq_true, if_false, Fin.lt_def, idx_inl, idx_inr, Nat.add_lt_add_iff_left, and_self]
  · simp only [Out, if_true, Fin.lt_def, idx_inl, idx_inr, Nat.add_lt_add_iff_left, and_self]

theorem gM_tri {up : Bool} {A B : Mat k T} (hA : A ∈ tri k T up) (hB : B ∈ tri k T up) : gM A B ∈ tri (k + k + 1) T up := by
  intro i l o
  obtain ⟨x, rfl⟩ := idx_surj i
  obtain ⟨y, rfl⟩ := idx_surj l
  rw [gM_apply]
  rcases x with x | x <;> rcases y with y | y
  · exact hA x y ((out_idx x y).1.1 o)
  · rfl
  · rfl
  · exact hB x y ((out_idx x y).2.1 o)

theorem prod_idx (φ : Fin (k + k + 1 + 1) → T) : ∏ i, φ i = (∏ x, φ (idx k (.inl x))) * ∏ x, φ (idx k (.inr x)) := by
  rw [← Fintype.prod_sum_type (fun x => φ (idx k x))]; exact (Equiv.prod_comp (idx k) φ).symm
end Glue

section Glue2
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {k : ℕ} {T : Type} [CommRing T]

theorem diag_mul_tri {n : ℕ} {up : Bool} {M N : Mat n T} (hM : M ∈ tri n T up) (hN : N ∈ tri n T up) (i) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · cases up
      · rw [hN m i (by simp [Out, h]), mul_zero]
      · rw [hM i m (by simp [Out, h]), zero_mul]
    · cases up
      · rw [hM i m (by simp [Out, h]), zero_mul]
      · rw [hN m i (by simp [Out, h]), mul_zero]
  · simp

def mB (B : Loc F k T) (v : WildPrime F) (g : Dec v.1) : T := ∏ i, (B.c v g).y i i

def glue (A B : Loc F k T) (ε : ∀ v : WildPrime F, Dec v.1 → T) : Loc F (k + k + 1) T :=
  ⟨⟨A.w, fun v g => gD (A.δ v g) (B.δ v g)⟩, gV A.t 0 B.t,
    fun v g => ⟨gM (A.c v g).y (B.c v g).y, gV (fun j => (A.c v g).e j * mB B v g) (ε v g) (B.c v g).e⟩⟩

theorem minor_gM (t : Fin (k + k + 1) → T) {up : Bool} {Ay By : Mat k T} (hA : Ay ∈ tri k T up) (hB : By ∈ tri k T up)
    (j : Fin (k + k + 1)) : minor t j (gM Ay By) =
      (∏ x : Fin (k + 1), if j.1 < x.1 then Ay x x else 1) * ∏ x : Fin (k + 1), if j.1 < k + 1 + x.1 then By x x else 1 := by
  rw [minor_tri t (gM_tri hA hB) j, Finset.prod_filter, prod_idx]
  simp [gM_apply]

theorem minor_A (t : Fin k → T) {up : Bool} {Ay : Mat k T} (hA : Ay ∈ tri k T up) (j : Fin k) :
    minor t j Ay = ∏ x : Fin (k + 1), if j.1 < x.1 then Ay x x else 1 := by
  rw [minor_tri t hA j, Finset.prod_filter]

omit [CommRing T] in
theorem P1 {M : Type} [CommMonoid M] (f : Fin (k + 1) → M) {j : ℕ} (h : j < k + 1) :
    (∏ x : Fin (k + 1), if j < k + 1 + x.1 then f x else 1) = ∏ x, f x :=
  Finset.prod_congr rfl fun x _ => if_pos (by omega)
omit [CommRing T] in
theorem P2 {M : Type} [CommMonoid M] (f : Fin (k + 1) → M) {j : ℕ} (h : k ≤ j) :
    (∏ x : Fin (k + 1), if j < x.1 then f x else 1) = 1 :=
  Finset.prod_eq_one fun x _ => if_neg (by have := x.2; omega)
omit [CommRing T] in
theorem P3 {M : Type} [CommMonoid M] (f : Fin (k + 1) → M) {j : ℕ} (h : k < j) :
    (∏ x : Fin (k + 1), if j < k + 1 + x.1 then f x else 1) = ∏ x : Fin (k + 1), if j - (k + 1) < x.1 then f x else 1 :=
  Finset.prod_congr rfl fun x _ => if_congr (by omega) rfl rfl

theorem mB_mul_of_tri {B : Loc F k T} (hB : IsLoc B) (tB : ∀ v g, (B.c v g).y ∈ tri k T (up v.1)) (v g h) :
    mB B v (g * h) = mB B v g * mB B v h := by
  simp only [mB, (hB.comp v).mul, groupLaw₂, triangularAlgebraMul_eq_mul_of_triangular _ (tB v g) (tB v h), diag_mul_tri (tB v g) (tB v h), Finset.prod_mul_distrib]

theorem isCont_mB {B : Loc F k T} (hB : IsLoc B) (v) : IsCont T (mB B v) :=
  IsCont.prod _ fun x _ => (((hB.comp v).cont (.y x x)).add (.const 1)).congr fun g => by simp [ElementCoordinate.val]

theorem mB_eq_one_of_mem_tors {B : Loc F k T} (hB : IsLoc B) (tB : ∀ v g, (B.c v g).y ∈ tri k T (up v.1)) (v g) (hg : ↑g ∈ Tors v.1) :
    mB B v g = 1 := by
  rw [mB, ← FlaggedLoci.det_tri B.t (tB v g)]; exact (hB.tors v g hg).1

theorem isLoc_glue {A B : Loc F k T} {ε : ∀ v : WildPrime F, Dec v.1 → T} (hA : IsLoc A) (hB : IsLoc B)
    (tA : ∀ v g, (A.c v g).y ∈ tri k T (up v.1)) (tB : ∀ v g, (B.c v g).y ∈ tri k T (up v.1))
    (ε1 : ∀ v, ε v 1 = 0) (εm : ∀ v g h, ε v (g * h) = mB B v g * ε v h + ε v g * mB B v h) (εc : ∀ v, IsCont T (ε v)) :
    IsLoc (glue A B ε) := by
  have tG (v g) : ((glue A B ε).c v g).y ∈ tri (k + k + 1) T (up v.1) := gM_tri (tA v g) (tB v g)
  refine ⟨fun v i => ?_, fun v => ⟨?_, fun g h => ?_, ?_⟩, fun v g hg => ?_⟩
  · obtain ⟨x, rfl⟩ := idx_surj i
    rcases x with x | x
    · simpa [glue, gluedDiagonal_inl] using hA.chr v x
    · simpa [glue, gluedDiagonal_inr] using hB.chr v x
  · refine El.ext ?_ (funext fun j => ?_)
    · simp [glue, (hA.comp v).one, (hB.comp v).one, gM_one]
    · simp only [glue, (hA.comp v).one, (hB.comp v).one, ε1]
      simp [gV]
  · refine El.ext ?_ (funext fun j => ?_)
    · simp only [glue, groupLaw₂, (hA.comp v).mul g h, (hB.comp v).mul g h]
      rw [triangularAlgebraMul_eq_mul_of_triangular _ (tA v g) (tA v h), triangularAlgebraMul_eq_mul_of_triangular _ (tB v g) (tB v h),
        triangularAlgebraMul_eq_mul_of_triangular _ (gM_tri (tA v g) (tB v g)) (gM_tri (tA v h) (tB v h)), gM_mul]
    · have hm := mB_mul_of_tri hB tB v g h
      simp only [glue, groupLaw₂]
      rw [defect_tri _ (gM_tri (tA v g) (tB v g)) (gM_tri (tA v h) (tB v h)), minor_gM _ (tA v g) (tB v g),
        minor_gM _ (tA v h) (tB v h)]
      rcases lt_trichotomy j.1 k with hj | hj | hj
      · simp only [gluedVector_of_lt _ _ _ j hj, (hA.comp v).mul g h, groupLaw₂, defect_tri _ (tA v g) (tA v h), minor_A _ (tA v g),
          minor_A _ (tA v h), hm, P1 _ (show j.1 < k + 1 by omega)]
        simp only [mB]
        ring
      · simp only [gluedVector_of_eq _ _ _ j hj, εm, P2 _ hj.ge, P1 _ (show j.1 < k + 1 by omega)]
        simp only [mB]
        ring
      · simp only [gluedVector_of_gt _ _ _ j hj, (hB.comp v).mul g h, groupLaw₂, defect_tri _ (tB v g) (tB v h), minor_A _ (tB v g),
          minor_A _ (tB v h), P2 _ hj.le, P3 _ hj]
        ring
  · rintro (⟨i, l⟩ | j)
    · obtain ⟨x, rfl⟩ := idx_surj i
      obtain ⟨y, rfl⟩ := idx_surj l
      rcases x with x | x <;> rcases y with y | y
      · exact ((hA.comp v).cont (.y x y)).congr fun g => by simp [ElementCoordinate.val, glue, gM_apply, Matrix.one_apply]
      · exact (IsCont.const (A := T) (0 : T)).congr fun g => by simp [ElementCoordinate.val, glue, gM_apply]
      · exact (IsCont.const (A := T) (0 : T)).congr fun g => by simp [ElementCoordinate.val, glue, gM_apply]
      · exact ((hB.comp v).cont (.y x y)).congr fun g => by simp [ElementCoordinate.val, glue, gM_apply, Matrix.one_apply]
    · rcases lt_trichotomy j.1 k with hj | hj | hj
      · exact (((hA.comp v).cont (.e ⟨j, hj⟩)).mul (isCont_mB hB v)).congr fun g => by simp [ElementCoordinate.val, glue, gluedVector_of_lt _ _ _ j hj]
      · exact (εc v).congr fun g => by simp [ElementCoordinate.val, glue, gluedVector_of_eq _ _ _ j hj]
      · exact ((hB.comp v).cont (.e ⟨j.1 - (k + 1), by have := j.2; omega⟩)).congr fun g => by
          simp [ElementCoordinate.val, glue, gluedVector_of_gt _ _ _ j hj]
  · have mb := mB_eq_one_of_mem_tors hB tB v g hg
    simp only [mB] at mb
    refine ⟨?_, fun j => ?_⟩
    · rw [FlaggedLoci.det_tri _ (tG v g), prod_idx]
      simp only [glue, gM_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      rw [← FlaggedLoci.det_tri A.t (tA v g), (hA.tors v g hg).1, mb, one_mul]
    · simp only [El.a, glue]
      rw [minor_gM _ (tA v g) (tB v g)]
      rcases lt_trichotomy j.1 k with hj | hj | hj
      · have := (hA.tors v g hg).2 ⟨j, hj⟩
        simp only [El.a, minor_A _ (tA v g)] at this
        simp only [gluedVector_of_lt _ _ _ j hj, P1 _ (show j.1 < k + 1 by omega), mB]
        linear_combination (∏ x, (B.c v g).y x x) * this + mb
      · simp only [gluedVector_of_eq _ _ _ j hj, P2 _ hj.ge, P1 _ (show j.1 < k + 1 by omega)]
        linear_combination mb
      · have := (hB.tors v g hg).2 ⟨j.1 - (k + 1), by have := j.2; omega⟩
        simp only [El.a, minor_A _ (tB v g)] at this
        simp only [gluedVector_of_gt _ _ _ j hj, P2 _ hj.le, P3 _ hj]
        linear_combination this
end Glue2

section Glue3
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {k : ℕ} {T : Type} [CommRing T]

omit [CommRing T] in
theorem sh_zero (i : Fin (k + 1)) : (sh 0 i : Fin (k + k + 1 + 1)) = idx k (.inl i) :=
  Fin.ext (by rw [Summands₂.sh_val (show 0 + k ≤ k + k + 1 by omega), idx_inl, zero_add])
omit [CommRing T] in
theorem sh_succ (i : Fin (k + 1)) : (sh (k + 1) i : Fin (k + k + 1 + 1)) = idx k (.inr i) :=
  Fin.ext (by rw [Summands₂.sh_val (show k + 1 + k ≤ k + k + 1 by omega), idx_inr])

theorem glue_sub_zero {A B : Loc F k T} {ε : ∀ v : WildPrime F, Dec v.1 → T}
    (tA : ∀ v g, (A.c v g).y ∈ tri k T (up v.1)) (tB : ∀ v g, (B.c v g).y ∈ tri k T (up v.1))
    (u : ∀ v g, IsUnit (mB B v g)) : (glue A B ε).sub 0 k = A := by
  have h : 0 + k ≤ k + k + 1 := by omega
  refine Loc.ext rfl (funext₃ fun v g i => ?_) (funext fun j => ?_) (funext₂ fun v g => El.ext ?_ (funext fun j => ?_))
  · simp [Loc.sub, Par.sub, glue, sh_zero, gluedDiagonal_inl]
  · simp only [Loc.sub, glue]
    rw [Summands₂.blockParameter_eq h, gluedVector_of_lt _ _ _ _ (by simp only [Summands₂.ed_val_eq_add]; omega)]
    congr 1; ext; simp
  · ext i l; simp [Loc.sub, submatrixElement, glue, sh_zero, gM_apply]
  · simp only [Loc.sub, submatrixElement, glue]
    rw [Summands₂.blockParameter_eq h, gluedVector_of_lt _ _ _ _ (by simp only [Summands₂.ed_val_eq_add]; omega), dif_pos (by omega), minor_gM _ (tA v g) (tB v g),
      P2 _ (by simp), P1 _ (by simp), one_mul]
    have : (⟨(Summands₂.ed h j).1, by simp only [Summands₂.ed_val_eq_add]; omega⟩ : Fin k) = j := Fin.ext (by simp)
    rw [this, mul_assoc, show (∏ x, (B.c v g).y x x) = mB B v g from rfl, Ring.mul_inverse_cancel _ (u v g), mul_one]

theorem glue_sub_succ {A B : Loc F k T} {ε : ∀ v : WildPrime F, Dec v.1 → T} (hw : A.w = B.w) : (glue A B ε).sub (k + 1) k = B := by
  have h : k + 1 + k ≤ k + k + 1 := by omega
  refine Loc.ext hw (funext₃ fun v g i => ?_) (funext fun j => ?_) (funext₂ fun v g => El.ext ?_ (funext fun j => ?_))
  · simp [Loc.sub, Par.sub, glue, sh_succ, gluedDiagonal_inr]
  · simp only [Loc.sub, glue]
    rw [Summands₂.blockParameter_eq h, gluedVector_of_gt _ _ _ _ (by simp only [Summands₂.ed_val_eq_add]; omega)]
    congr 1; ext; simp
  · ext i l; simp [Loc.sub, submatrixElement, glue, sh_succ, gM_apply]
  · simp only [Loc.sub, submatrixElement, glue]
    rw [Summands₂.blockParameter_eq h, gluedVector_of_gt _ _ _ _ (by simp only [Summands₂.ed_val_eq_add]; omega), dif_neg (by omega), mul_one]
    congr 1; ext; simp

theorem glue_map {T' H : Type} [CommRing T'] [FunLike H T T'] [RingHomClass H T T'] (φ : H) (A B : Loc F k T) (ε : ∀ v : WildPrime F, Dec v.1 → T) :
    (glue A B ε).map φ = glue (A.map φ) (B.map φ) (fun v g => φ (ε v g)) := by
  have hV (a : Fin k → T) (m b) (j) : φ (gV a m b j) = gV (φ ∘ a) (φ m) (φ ∘ b) j := by
    unfold gV; split_ifs <;> rfl
  refine Loc.ext rfl (funext₃ fun v g i => ?_) (funext fun j => ?_) (funext₂ fun v g => El.ext ?_ (funext fun j => ?_))
  · obtain ⟨x, rfl⟩ := idx_surj i
    rcases x with x | x <;> simp [glue, gluedDiagonal_inl, gluedDiagonal_inr]
  · simp only [glue, Loc.map_t, Function.comp_apply, hV, map_zero]; rfl
  · ext i l
    obtain ⟨x, rfl⟩ := idx_surj i
    obtain ⟨y, rfl⟩ := idx_surj l
    rcases x with x | x <;> rcases y with y | y <;> simp [glue, gM_apply]
  · simp only [glue, Loc.map_c, El.map_e, Function.comp_apply, hV]
    congr 1
    ext j
    simp [mB, map_prod]
end Glue3

section Glue4
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {k : ℕ} {R : Type} [CommRing R]

theorem loc_co_map {n : ℕ} {R' H : Type} [CommRing R'] [FunLike H R R'] [RingHomClass H R R'] (φ : H) (P : Loc F n R) (a) :
    (P.map φ).co a = φ (P.co a) := by
  rw [← Rep.loc_of_co P, Rep.loc_map_of, Rep.loc_co_of, Rep.loc_co_of]

open scoped Classical in
noncomputable def cutLoc (P : Loc F (k + k + 1) R) : Loc F (k + k + 1) R :=
  { P with c := fun v g => ⟨.of fun i l => if Across {k} i l then 0 else (P.c v g).y i l, (P.c v g).e⟩ }

theorem mB_sub_eq_minor {P : Loc F (k + k + 1) R} (tP : ∀ v g, (P.c v g).y ∈ tri (k + k + 1) R (up v.1)) (v g) :
    mB (P.sub (k + 1) k) v g = minor P.t ⟨k, by omega⟩ (P.c v g).y := by
  rw [minor_tri _ (tP v g), Finset.prod_filter, prod_idx, mB, Finset.prod_eq_one (fun x _ => if_neg (by simp; omega)), one_mul]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [if_pos (by simp; omega), Loc.sub]
  simp [submatrixElement, sh_succ]

theorem cut_glue {P : Loc F (k + k + 1) R} (tP : ∀ v g, (P.c v g).y ∈ tri (k + k + 1) R (up v.1))
    (t0 : P.t ⟨k, by omega⟩ = 0) (u : ∀ v g, IsUnit (minor P.t ⟨k, by omega⟩ (P.c v g).y)) :
    cutLoc P = glue (P.sub 0 k) (P.sub (k + 1) k) (fun v g => (P.c v g).e ⟨k, by omega⟩) := by
  have h0 : 0 + k ≤ k + k + 1 := by omega
  have h1 : k + 1 + k ≤ k + k + 1 := by omega
  refine Loc.ext rfl (funext₃ fun v g i => ?_) (funext fun j => ?_) (funext₂ fun v g => El.ext ?_ (funext fun j => ?_))
  · obtain ⟨x, rfl⟩ := idx_surj i
    rcases x with x | x <;> simp [cutLoc, glue, gluedDiagonal_inl, gluedDiagonal_inr, Loc.sub, Par.sub, sh_zero, sh_succ]
  · simp only [cutLoc, glue, Loc.sub]
    rcases lt_trichotomy j.1 k with hj | hj | hj
    · rw [gluedVector_of_lt _ _ _ _ hj, Summands₂.blockParameter_eq h0]; congr 1; ext; simp
    · rw [gluedVector_of_eq _ _ _ _ hj, ← t0]; congr 1; ext; exact hj
    · rw [gluedVector_of_gt _ _ _ _ hj, Summands₂.blockParameter_eq h1]; congr 1; ext; simp; omega
  · ext i l
    obtain ⟨x, rfl⟩ := idx_surj i
    obtain ⟨y, rfl⟩ := idx_surj l
    have ac (a b : ℕ) : Across {k} a b ↔ (a ≤ k ↔ k < b) := by simp [Across]
    rcases x with x | x <;> rcases y with y | y
    · have : ¬ Across {k} x.1 y.1 := by rw [ac]; omega
      simp [cutLoc, glue, gM_apply, Loc.sub, submatrixElement, sh_zero, this]
    · have : Across {k} x.1 (k + 1 + y.1) := by rw [ac]; omega
      simp [cutLoc, glue, gM_apply, this]
    · have : Across {k} (k + 1 + x.1) y.1 := by rw [ac]; omega
      simp [cutLoc, glue, gM_apply, this]
    · have : ¬ Across {k} (k + 1 + x.1) (k + 1 + y.1) := by rw [ac]; omega
      simp [cutLoc, glue, gM_apply, Loc.sub, submatrixElement, sh_succ, this]
  · simp only [cutLoc, glue]
    rcases lt_trichotomy j.1 k with hj | hj | hj
    · rw [gluedVector_of_lt _ _ _ _ hj, mB_sub_eq_minor tP]
      simp only [Loc.sub, submatrixElement]
      rw [Summands₂.blockParameter_eq h0, dif_pos (by omega), mul_assoc]
      simp only [zero_add]
      rw [Ring.inverse_mul_cancel _ (u v g), mul_one]
      congr 1; ext; simp
    · rw [gluedVector_of_eq _ _ _ _ hj]; congr 1; ext; exact hj
    · rw [gluedVector_of_gt _ _ _ _ hj]
      simp only [Loc.sub, submatrixElement]
      rw [Summands₂.blockParameter_eq h1, dif_neg (by omega), mul_one]
      congr 1; ext; simp; omega
end Glue4

section Seed
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ}

omit [IsScal p O] in
theorem erase_map {R : Type} [CommRing R] [Algebra O R] (φ : 𝕃 O D.K (k + k + 1) →ₐ[O] R) :
    (eraseLoc (O := O) (k + k + 1) (fun _ : WildPrime D.K => {k})).map φ = cutLoc ((uL O D.K (k + k + 1)).map φ) := by
  refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ rfl)
  ext i l; by_cases hA : Across {k} i.1 l.1 <;> simp [eraseLoc, cutLoc, hA]

theorem summand_le {𝔏 : Ideal (𝒰 O D.K (k + k + 1))} (hS : sols O (k + k + 1) S ≤ 𝔏)
    (ht : (uS O D.K (k + k + 1)).t ⟨k, by omega⟩ ∈ 𝔏) (c : ℕ) (hc : c = 0 ∨ c = k + 1) :
    sols O k S ≤ summand 𝔏 c k := by
  refine (sols_le_summand (by omega)).trans (Ideal.comap_mono (sup_le hS (Ideal.span_le.2 ?_)))
  rintro _ ⟨j, hj, rfl⟩
  have : j = ⟨k, by omega⟩ := by
    have := j.2
    change j.1 + 1 = c ∨ j.1 = c + k at hj
    ext; simp only; omega
  rw [this]; exact ht

theorem sub_mk {n c : ℕ} (hc : c + k ≤ n) {R : Type} [CommRing R] [Algebra O R] (φ : 𝒰 O D.K n →ₐ[O] R) [IsLocalHom φ] :
    (uS O D.K k).toLoc.map (φ.comp (subMap O D.K n c k)) = ((uS O D.K n).toLoc.map φ).sub c k := by
  rw [AlgHom.coe_comp, ← loc_map_map, show (uS O D.K k).toLoc.map (subMap O D.K n c k) = ((uS O D.K k).map (subMap O D.K n c k)).toLoc from rfl,
    map_subMap hc]
  exact loc_sub_map (φ : 𝒰 O D.K n →+* R) _
end Seed

section Tan
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem tan_of_loc {n : ℕ} {R : Type} [CommRing R] [Algebra O R] [IsCNL R] [AnalyticLocalRing O R] {Q : Loc D.K n (DualNumber R)}
    {Pe : Loc D.K n R} (hQ : IsLoc Q) (hfst : Q.map (TrivSqZeroExt.fstHom O R R) = Pe) (mPe : ∀ a, Pe.co a ∈ maximalIdeal R)
    {𝔠 : Cond D.K} (eq0 : ∀ r, Cond.Eqn O 𝔠 Q r → r = 0) :
    ∃ d ∈ Tan (Loc.hom O Pe) ((Cond.loc O n 𝔠 : Ideal _) : Set _),
      ∀ (c k' : ℕ), c + k' ≤ n → ∀ a, d (Loc.hom O ((uL O D.K n).sub c k') a) = (Loc.hom O (Q.sub c k') a).snd := by
  have := FlaggedLoci.isCNL_dualNumber (B := R)
  have lP : IsLocalHom (Loc.hom O Pe) := (Ser.isLocalHom_iff _).2 fun a => by rw [Loc.hom, Ser.ev_X mPe]; exact mPe a
  have lι : IsLocalHom (TrivSqZeroExt.inlAlgHom O R R) := ⟨fun _ u => TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u⟩
  have : IsLocalHom ((TrivSqZeroExt.inlAlgHom O R R).comp (Loc.hom O Pe)) := Rep.local_comp _ _
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom ((TrivSqZeroExt.inlAlgHom O R R).comp (Loc.hom O Pe))
  have memQ (a) : Q.co a ∈ maximalIdeal (DualNumber R) := by
    have e : TrivSqZeroExt.fstHom O R R (Q.co a) = Pe.co a := by rw [← loc_co_map, hfst]
    refine (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun u => ?_)
    have u' := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u
    rw [show TrivSqZeroExt.fst (Q.co a) = _ from e] at u'
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (mPe a))) u'
  have lΨ : IsLocalHom (Loc.hom O Q) := (Ser.isLocalHom_iff _).2 fun a => by rw [Loc.hom, Ser.ev_X memQ]; exact memQ a
  have : IsLocalHom (TrivSqZeroExt.fstHom O R R) := ⟨fun _ u => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 u⟩
  have hG : (TrivSqZeroExt.fstHom O R R).comp (Loc.hom O Q) = Loc.hom O Pe := by
    rw [hom_comp _ memQ, hfst]
  have ker : Cond.loc O n 𝔠 ≤ RingHom.ker (Loc.hom O Q) := by
    refine sup_le ((locs_le_ker_iff_isLoc _).2 (by rw [Loc.map_hom memQ]; exact hQ)) ?_
    rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, Loc.map_hom memQ, Cond.ideal, Ideal.span_eq_bot]
    exact fun r h => eq0 r h
  refine ⟨⟨⟨fun r => (Loc.hom O Q r).snd, fun a b => by simp⟩, fun c a => by simp⟩, ⟨fun a b => ?_, fun r hr => ?_⟩,
    fun c k' hc a => ?_⟩
  · have e (x) : Loc.hom O Pe x = (Loc.hom O Q x).fst := by rw [← hG]; rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, e, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  · show (Loc.hom O Q r).snd = 0
    rw [ker hr]; rfl
  · show (Loc.hom O Q (Loc.hom O ((uL O D.K n).sub c k') a)).snd = _
    have := congrArg (fun φ : 𝕃 O D.K k' →ₐ[O] DualNumber R => φ a) (hom_comp (Loc.hom O Q) (sub_univLocal_coord_mem_maximalIdeal (O := O) (D := D) hc))
    simp only [AlgHom.comp_apply] at this
    rw [this, loc_sub_map, Loc.map_hom memQ]
end Tan

section Eqn
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k b : ℕ}

theorem glue_eqn {T : Type} [CommRing T] [Algebra O T] {A B : Loc D.K k T} {ε : ∀ v : WildPrime D.K, Dec v.1 → T}
    (h : b + 2 * D.b ≤ k) (wA : A.w = 0)
    (tA : ∀ v g, (A.c v g).y ∈ tri k T (up v.1)) (tB : ∀ v g, (B.c v g).y ∈ tri k T (up v.1))
    (chrA : ∀ v g i, (A.c v g).y i i = A.δ v g i) (chrB : ∀ v g i, (B.c v g).y i i = B.δ v g i)
    (torsA : ∀ v g j, ↑g ∈ Tors v.1 → (A.c v g).e j = 0) (torsB : ∀ v g j, ↑g ∈ Tors v.1 → (B.c v g).e j = 0)
    (torsε : ∀ v g, ↑g ∈ Tors v.1 → ε v g = 0)
    (wtA : ∀ v g (i : Fin (k + 1)) x, (tied₀ D b k).wt v i = some x → ↑↑g ∈ v.1.place.I → A.δ v g i = epow O g.1 x)
    (tie : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, (A.c v g).y = (B.c v g).y) (r : T)
    (hr : Cond.Eqn O { tied₀ D b k with cut := (tied₀ D b k).cut ⊔ fun _ : WildPrime D.K => {k} } (glue A B ε) r) : r = 0 := by
  have ac (a c : ℕ) : Across {k} a c ↔ (a ≤ k ↔ k < c) := by simp [Across]
  have off (v g) (i l : Fin (k + k + 1 + 1)) (hc : Across {k} i l) : ((glue A B ε).c v g).y i l = 0 := by
    obtain ⟨x, rfl⟩ := idx_surj i
    obtain ⟨y, rfl⟩ := idx_surj l
    rcases x with x | x <;> rcases y with y | y
    · rw [ac, idx_inl, idx_inl] at hc; omega
    · simp [glue, gM_apply]
    · simp [glue, gM_apply]
    · rw [ac, idx_inr, idx_inr] at hc; omega
  cases hr with
  | w => exact wA
  | tri v g i l o => exact gM_tri (tA v g) (tB v g) i l o
  | chr v g i =>
    obtain ⟨x, rfl⟩ := idx_surj i
    rcases x with x | x
    · simp only [glue, gM_apply, Matrix.fromBlocks_apply₁₁, gluedDiagonal_inl, chrA, sub_self]
    · simp only [glue, gM_apply, Matrix.fromBlocks_apply₂₂, gluedDiagonal_inr, chrB, sub_self]
  | tors v g j hg =>
    simp only [glue]
    rcases lt_trichotomy j.1 k with hj | hj | hj
    · rw [gluedVector_of_lt _ _ _ _ hj, torsA _ _ _ hg, zero_mul]
    · rw [gluedVector_of_eq _ _ _ _ hj, torsε _ _ hg]
    · rw [gluedVector_of_gt _ _ _ _ hj, torsB _ _ _ hg]
  | wt v g i x hx hg =>
    have hi := ((FlaggedLoci.blk_wt (D := D) (b := b)).1 hx).1.2.2
    obtain ⟨y, rfl⟩ : ∃ y : Fin (k + 1), idx k (.inl y) = i := ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
    simp only [glue, gluedDiagonal_inl]
    rw [wtA v g y x hx hg, sub_self]
  | zero j hj =>
    simp only [glue]
    exact gluedVector_of_eq _ _ _ _ hj
  | cut v g i l hc =>
    refine off v g i l ?_
    simpa [tied₀, ArtinAllFields.EF.RankInduction₂.blk] using hc
  | half v g i l _ hc =>
    refine off v g i l ?_
    rwa [show (k + k + 1) / 2 = k by omega] at hc
  | tie v g i l hv =>
    have hn : (k + k + 1) / 2 = k := by omega
    have e0 (i : Fin ((k + k + 1) / 2 + 1)) : (sh 0 i : Fin (k + k + 1 + 1)) = idx k (.inl ⟨i.1, i.2.trans_eq (by rw [hn])⟩) :=
      Fin.ext (by rw [Summands₂.sh_val (show 0 + (k + k + 1) / 2 ≤ k + k + 1 by rw [hn]; omega), idx_inl]; simp)
    have e1 (i : Fin ((k + k + 1) / 2 + 1)) :
        (sh ((k + k + 1) / 2 + 1) i : Fin (k + k + 1 + 1)) = idx k (.inr ⟨i.1, i.2.trans_eq (by rw [hn])⟩) := by
      apply Fin.ext
      rw [Summands₂.sh_val (show (k + k + 1) / 2 + 1 + (k + k + 1) / 2 ≤ k + k + 1 by rw [hn]; omega), idx_inr]
      show (k + k + 1) / 2 + 1 + i.1 = k + 1 + i.1
      exact congrArg (fun m => m + 1 + i.1) hn
    simp only [glue, e0, e1, gM_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, tie v hv g, sub_self]
  | modp a hm _ => exact hm.elim
end Eqn

end ArtinAllFieldsProofs.TiedLocalLift.GluedLocalLift

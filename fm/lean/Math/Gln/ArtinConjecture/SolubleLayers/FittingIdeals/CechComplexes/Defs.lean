import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.TwoTermComplexes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Sections
noncomputable section
namespace ArtinSoluble.R.Glue
open Function Cx ArtinSoluble.Cech Bundle
variable {R : Type} [CommRing R] {P G : Type} [Group G] {u : R} {f : Fin 5 → R}

variable (u f P G) in
structure Datum where
  W : Bundle u P G
  N : Subgroup G
  Q : Fin 5 → Finset P
  A : Fin 5 → Set P
  sub : ∀ i, ∀ q ∈ Q i, q ∈ A i
  enlarge : ∀ (I : Face) (Q₁ Q₂ : Finset P), (∃ i ∈ I.set, Q i ⊆ Q₁) → Q₁ ⊆ Q₂ →
    (∀ q ∈ Q₂, ∃ i ∈ I.set, q ∈ A i) → W.EnlargeOn N Q₁ Q₂ (mon f I)

structure Datum.DatumLe (a b : Datum P G u f) : Prop where
  W : a.W ≤ b.W
  N : b.N ≤ a.N
  Q : a.Q ≤ b.Q
  A : b.A ≤ a.A

instance : Preorder (Datum P G u f) where
  le := Datum.DatumLe
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.W.trans k.W, k.N.trans h.N, h.Q.trans k.Q, k.A.trans h.A⟩

variable {a b c : Datum P G u f} {I J K : Face}

open Classical in
def Datum.faceIndexUnion (a : Datum P G u f) (I : Face) : Finset P := I.set.biUnion a.Q

theorem Datum.mem_faceIndexUnion {q} : q ∈ a.faceIndexUnion I ↔ ∃ i ∈ I.set, q ∈ a.Q i := by simp [Datum.faceIndexUnion]
theorem Datum.probes_of_eq_Q (i) : a.faceIndexUnion (.of i) = a.Q i := by simp [Datum.faceIndexUnion]

theorem probes_subset_of_le (h : a ≤ b) (k : I ≤ J) : a.faceIndexUnion I ⊆ b.faceIndexUnion J := fun _ hq =>
  Datum.mem_faceIndexUnion.2 ((Datum.mem_faceIndexUnion.1 hq).imp fun i hi => ⟨k hi.1, h.Q i hi.2⟩)

theorem enlargeOn (h : a ≤ b) (h' : b ≤ c) (k : I ≤ J) : a.W.EnlargeOn a.N (b.faceIndexUnion I) (c.faceIndexUnion J) (mon f J) :=
  a.enlarge _ _ _ (I.nonempty.imp fun i hi => ⟨k hi, fun _ hq => Datum.mem_faceIndexUnion.2 ⟨i, hi, h.Q i hq⟩⟩) (probes_subset_of_le h' k)
    fun _ hq => (Datum.mem_faceIndexUnion.1 hq).imp fun i hi => ⟨hi.1, (h.trans h').A i (c.sub _ _ hi.2)⟩

variable {S : Type} [CommRing S] [Algebra R S]

section Local
variable {M M' M'' : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  [AddCommGroup M''] [Module R M''] [Module S M''] [IsScalarTower R S M'']

variable (a I S M) in
def Datum.s : a.W.completeSections S a.N (a.faceIndexUnion I) M →ₗ[S] fn S a.N (a.faceIndexUnion I) M where
  toFun v := ⟨v.1 ∘ Sum.inl, IsFn.inl v.2.isFn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Datum.s_apply (v q g) : (a.s I S M v).1 q g = v.1 (.inl q) g := rfl

variable (h : a ≤ b) (k : I ≤ J) (g : G) (φ : M →ₗ[S] M') (hM : CLives u M' (mon f J))

def fnMap : fn S a.N (a.faceIndexUnion I) M →ₗ[S] fn S b.N (b.faceIndexUnion J) M' where
  toFun v := ⟨push φ (act g v.1), ((IsFn.act v.2 g).push (map_zero φ)).mono h.N (probes_subset_of_le h k)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem fnMap_apply (v q x) : (fnMap h k g φ v).1 q x = φ (v.1 q (g⁻¹ * x)) := rfl

include h k hM in
theorem exists_secMap : ∃ F : a.W.completeSections S a.N (a.faceIndexUnion I) M →ₗ[S] b.W.completeSections S b.N (b.faceIndexUnion J) M',
    ∀ v, a.W.IsAdicSection a.N (b.faceIndexUnion J) (F v).1 ∧ Agree (a.faceIndexUnion I) (push φ (act g v.1)) (F v).1 := by
  have E := enlargeOn le_rfl h k
  choose F hF aF using fun v : a.W.completeSections S a.N (a.faceIndexUnion I) M =>
    E.exists_agree hM ((IsAdicSection.act v.2 g).push (φ.restrictScalars R))
  refine ⟨⟨⟨fun v => ⟨F v, (hF v).mono h.W h.N⟩, fun v w => Subtype.ext ?_⟩, fun s v => Subtype.ext ?_⟩,
    fun v => ⟨hF v, aF v⟩⟩
  · exact E.agree_unique hM (hF _) ((a.W.completeSections S _ _ M').add_mem (hF v) (hF w)) (aF _)
      ⟨by simp [(aF _).inl], by simp +contextual [(aF _).inr]⟩
  · exact E.agree_unique hM (hF _) ((a.W.completeSections S _ _ M').smul_mem s (hF v)) (aF _)
      ⟨by simp [(aF _).inl], by simp +contextual [(aF _).inr]⟩

def secMap : a.W.completeSections S a.N (a.faceIndexUnion I) M →ₗ[S] b.W.completeSections S b.N (b.faceIndexUnion J) M' := (exists_secMap h k g φ hM).choose

theorem secMap_mem (v) : a.W.IsAdicSection a.N (b.faceIndexUnion J) (secMap h k g φ hM v).1 := ((exists_secMap h k g φ hM).choose_spec v).1

theorem secMap_agree (v) : Agree (a.faceIndexUnion I) (push φ (act g v.1)) (secMap h k g φ hM v).1 :=
  ((exists_secMap h k g φ hM).choose_spec v).2

theorem secMap_eq (v) {w} (hw : a.W.IsAdicSection a.N (b.faceIndexUnion J) w) (e : Agree (a.faceIndexUnion I) (push φ (act g v.1)) w) :
    (secMap h k g φ hM v).1 = w :=
  (enlargeOn le_rfl h k).agree_unique hM (secMap_mem ..) hw (secMap_agree ..) e

theorem secMap_same (e : a.faceIndexUnion I = b.faceIndexUnion J) (v) : (secMap h k g φ hM v).1 = push φ (act g v.1) :=
  secMap_eq h k g φ hM v (e ▸ (IsAdicSection.act v.2 g).push (φ.restrictScalars R)) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

def pieceMap : Hom (two (a.s I S M)) (two (b.s J S M')) :=
  twoMap (secMap h k g φ hM) (fnMap h k g φ) fun v => Subtype.ext (funext₂ (secMap_agree h k g φ hM v).inl)

theorem secMap_secMap (h' : b ≤ c) (k' : J ≤ K) (g' : G) (φ' : M' →ₗ[S] M'') (hM' : CLives u M'' (mon f K)) (v) :
    secMap h' k' g' φ' hM' (secMap h k g φ hM v) = secMap (h.trans h') (k.trans k') (g' * g) (φ' ∘ₗ φ) hM' v := by
  obtain ⟨w, hw, e⟩ := (enlargeOn h h' k').exists_agree hM'
    (((secMap_mem h k g φ hM v).act g').push (φ'.restrictScalars R))
  refine Subtype.ext ((secMap_eq h' k' g' φ' hM' _ (hw.mono h.W h.N) e).trans (secMap_eq _ _ _ _ _ _ hw ?_).symm)
  convert (((secMap_agree h k g φ hM v).act g').push φ').trans e (probes_subset_of_le h k) using 1
  ext; simp [mul_assoc]

theorem pieceMap_pieceMap (h' : b ≤ c) (k' : J ≤ K) (g' : G) (φ' : M' →ₗ[S] M'') (hM' : CLives u M'' (mon f K)) :
    ∀ n v, (pieceMap h' k' g' φ' hM').f n ((pieceMap h k g φ hM).f n v) =
      (pieceMap (h.trans h') (k.trans k') (g' * g) (φ' ∘ₗ φ) hM').f n v
  | 0, _ | _ + 3, _ => rfl
  | 1, v => secMap_secMap h k g φ hM h' k' g' φ' hM' v
  | 2, v => Subtype.ext (funext₂ fun q x => congrArg (fun x => φ' (φ (v.1 q x))) (by simp [mul_assoc]))

theorem pieceMap_id (hM : CLives u M (mon f I)) : ∀ n v, (pieceMap (le_refl a) le_rfl 1 (.id (R := S)) hM).f n v = v
  | 0, _ | _ + 3, _ => rfl
  | 1, v => Subtype.ext ((secMap_same le_rfl le_rfl 1 .id hM rfl v).trans (by ext; simp))
  | 2, v => Subtype.ext (funext₂ fun q x => congrArg (v.1 q) (by simp))

end Local

variable (u f S) in
structure Coeff where
  M : Face → Type
  [grp : ∀ I, AddCommGroup (M I)]
  [modS : ∀ I, Module S (M I)]
  [modR : ∀ I, Module R (M I)]
  [tower : ∀ I, IsScalarTower R S (M I)]
  res : ∀ {I J}, I ≤ J → M I →ₗ[S] M J
  res_res : ∀ {I J K} (h : I ≤ J) (h' : J ≤ K), res h' ∘ₗ res h = res (h.trans h')
  lives : ∀ I, CLives u (M I) (mon f I)

attribute [instance] Coeff.grp Coeff.modS Coeff.modR Coeff.tower

@[ext] structure Coeff.Hom (A B : Coeff u f S) where
  app : ∀ I, A.M I →ₗ[S] B.M I
  nat : ∀ {I J} (h : I ≤ J), B.res h ∘ₗ app I = app J ∘ₗ A.res h

variable {A B C : Coeff u f S}

protected def Coeff.id (A : Coeff u f S) : A.Hom A := ⟨fun _ => .id, fun _ => rfl⟩
def Coeff.Hom.comp (ψ : B.Hom C) (φ : A.Hom B) : A.Hom C :=
  ⟨fun I => ψ.app I ∘ₗ φ.app I, fun h => by rw [← LinearMap.comp_assoc, ψ.nat, LinearMap.comp_assoc, φ.nat]; rfl⟩
@[simp] theorem Coeff.id_comp (φ : A.Hom B) : B.id.comp φ = φ := rfl
@[simp] theorem Coeff.comp_id (φ : A.Hom B) : φ.comp A.id = φ := rfl

variable (f S) in
abbrev Loc (M : Type) [AddCommGroup M] [Module S M] (I : Face) : Type := LocalizedModule (mon (algebraMap R S ∘ f) I) M

theorem Loc.bij {M : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (t) (ht : t ∈ mon f I) :
    Bijective fun x : Loc f S M I => t • x := by
  simpa only [algebraMap_smul] using smul_bijective (A := M)
    (show algebraMap R S t ∈ mon (algebraMap R S ∘ f) I by rw [mon_map]; exact ⟨t, ht, rfl⟩)

theorem Loc.lives {M : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] {m}
    (h : ∀ x : M, u ^ m • x = 0) : Lives u m (mon f I) (Loc f S M I) :=
  ⟨fun x => by
    induction x using LocalizedModule.induction_on
    rw [← algebraMap_smul S, LocalizedModule.smul'_mk, algebraMap_smul, h, LocalizedModule.zero_mk], Loc.bij⟩

variable (f S) in
@[reducible] def Coeff.loc (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] {m : ℕ}
    (h : ∀ x : M, u ^ m • x = 0) : Coeff u f S where
  M := Loc f S M
  res := locRes M _
  res_res h h' := LinearMap.ext (locRes_locRes _ h h')
  lives _ := (Loc.lives h).completeLives_of_lives

theorem kill_bar (x : S ⧸ Ideal.span {algebraMap R S u}) : u ^ 1 • x = 0 := by
  rw [pow_one, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_singleton_self, zero_mul]

variable (u f S) in
abbrev Coeff.bar : Coeff u f S := .loc f S (S ⧸ Ideal.span {algebraMap R S u}) kill_bar

def Datum.cube (a : Datum P G u f) (A : Coeff u f S) : Cube S Face where
  obj I := two (a.s I S (A.M I))
  res h := pieceMap le_rfl h 1 (A.res h) (A.lives _)
  res_res h h' n x := by rw [pieceMap_pieceMap, A.res_res, one_mul]

def cubeMap (h : a ≤ b) (g : G) (φ : A.Hom B) : Map (a.cube A) (b.cube B) where
  app I := pieceMap h le_rfl g (φ.app I) (B.lives I)
  nat k n x := (pieceMap_pieceMap h le_rfl g _ (B.lives _) le_rfl k 1 _ (B.lives _) n x).trans
    (Eq.trans (by rw [φ.nat, one_mul, mul_one]) (pieceMap_pieceMap le_rfl k 1 _ (A.lives _) h le_rfl g _ (B.lives _) n x).symm)

abbrev Datum.cx (a : Datum P G u f) (A : Coeff u f S) : Cx S := cech (a.cube A)

def cxMap (h : a ≤ b) (g : G) (φ : A.Hom B) : Hom (a.cx A) (b.cx B) := (cubeMap h g φ).cech

@[simp] theorem cxMap_cxMap (h : a ≤ b) (g : G) (φ : A.Hom B) (h' : b ≤ c) (g' : G) (φ' : B.Hom C) (n x) :
    (cxMap h' g' φ').f n ((cxMap h g φ).f n x) = (cxMap (h.trans h') (g' * g) (φ'.comp φ)).f n x :=
  cech_tri (fun I => pieceMap_pieceMap h le_rfl g _ (B.lives I) h' le_rfl g' _ (C.lives I)) x

@[simp] theorem cxMap_id (n x) : (cxMap (le_refl a) 1 A.id).f n x = x := cech_id (fun I => pieceMap_id (A.lives I)) x

end ArtinSoluble.R.Glue

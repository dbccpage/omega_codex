import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.KoszulCones
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
noncomputable section
namespace ArtinAllFields.EF.An.SmallSlope
open CategoryTheory CochainComplex Sh KosBC RankInduction₂.InductionComplexes
variable {R G ι : Type} [CommRing R] [Group G] {A B C : RepCochainComplex R G} {u v : R} {f : A ⟶ B} {X Y : Kos ι (Rep.{0} R G)}

def KillsCohomology₄ (u : R) (C : RepCochainComplex R G) : Prop := ∀ i (y : C.X (i + 1)), (C.d _ (i + 1 + 1)).hom y = 0 → ∃ x, u • y = (C.d i _).hom x

theorem d_f (f : A ⟶ B) (i j x) : (B.d i j).hom ((f.f i).hom x) = (f.f j).hom ((A.d i j).hom x) := ap (f.comm i j) x
theorem inv_f {g : B ⟶ A} (h : f ≫ g = 𝟙 _) (i x) : (g.f i).hom ((f.f i).hom x) = x := ap (HomologicalComplex.congr_hom h i) x

theorem KillsCohomology₄.iso (e : X ≅ Y) (h : KillsCohomology₄ u X.C) : KillsCohomology₄ u Y.C := fun i y z => by
  obtain ⟨x, k⟩ := h i ((e.inv.1.f _).hom y) (by rw [d_f, z, map_zero])
  exact ⟨(e.hom.1.f _).hom x, by rw [d_f, ← k, map_smul, inv_f (f := e.inv.1) (g := e.hom.1) (congrArg Subtype.val e.inv_hom_id)]⟩

theorem ac_cone : KillsCohomology₄ u (mappingCone f) ↔ ∀ i x y, (A.d (i + 1 + 1) (i + 1 + 1 + 1)).hom x = 0 → (f.f _).hom x + (B.d (i + 1) _).hom y = 0 →
    ∃ a b, u • x = -(A.d (i + 1) _).hom a ∧ u • y = (f.f _).hom a + (B.d i _).hom b := forall_congr' fun i => by
  simp only [(E f (i + 1)).surjective.forall, (E f i).surjective.exists, d_E, ← LinearEquiv.map_smul, LinearEquiv.map_eq_zero_iff, (E f _).injective.eq_iff,
    Prod.forall, Prod.exists, Prod.mk_eq_zero, neg_eq_zero, and_imp, Prod.smul_mk, Prod.mk.injEq]

theorem KillsCohomology₄.cone (h : KillsCohomology₄ u A) (k : KillsCohomology₄ v B) (f : A ⟶ B) : KillsCohomology₄ (v * u) (mappingCone f) := ac_cone.2 fun i x y s t => by
  obtain ⟨a, e⟩ := h _ x s
  obtain ⟨b, e'⟩ := k i ((f.f _).hom a + u • y) (by rw [map_add, d_f, ← e, map_smul, map_smul, ← smul_add, t, smul_zero])
  refine ⟨(-v) • a, b, ?_, ?_⟩ <;> simp only [map_smul, ← e, ← e'] <;> module

theorem KillsCohomology₄.qIsog (h : KillsCohomology₄ u (mappingCone f)) : IsIsogenyQuasiIsoUpToScalar u f := fun i => by
  generalize e : i - 1 = j
  obtain rfl : i = j + 1 := by omega
  intro x y s t
  obtain ⟨a, b, e, e'⟩ := ac_cone.1 h j (-x) y (by simp [s]) (by simp [t])
  exact ⟨a, b, by simpa using e, e'⟩

theorem qIsog_comp {g : B ⟶ C} (h : IsIsogenyQuasiIsoUpToScalar u f) (k : IsIsogenyQuasiIsoUpToScalar v g) : IsIsogenyQuasiIsoUpToScalar (u * v) (f ≫ g) := fun i x z s t => by
  obtain ⟨b, c, e, e'⟩ := k i ((f.f _).hom x) z (by rw [d_f, s, map_zero]) t
  obtain ⟨a, b', l, l'⟩ := h i (v • x) b (by rw [map_smul, s, smul_zero]) (by rwa [map_smul])
  refine ⟨a, (g.f _).hom b' + u • c, by rwa [mul_smul], ?_⟩
  rw [mul_smul, e', smul_add, ← map_smul, l', map_add, map_add, d_f, map_smul, add_assoc]; rfl

theorem qIsog_inv {g : B ⟶ A} (h : f ≫ g = 𝟙 _) (k : g ≫ f = 𝟙 _) : IsIsogenyQuasiIsoUpToScalar (1 : R) f := fun i x y _ t =>
  ⟨(g.f _).hom y, 0, by rw [d_f, ← t, inv_f h, one_smul], by rw [inv_f k]; simp⟩

theorem ac_kos [Fintype ι] (a : ι) (h : KillsCohomology₄ u (mappingCone (X.U a))) : KillsCohomology₄ (u ^ 2 ^ (Fintype.card ι - 1)) (kos.obj X) := by
  classical
  have key (l : List ι) : KillsCohomology₄ (u ^ 2 ^ l.length) ((Kos.cones (l ++ [a])).obj X).C := by
    induction l with
    | nil => rw [List.length_nil, pow_zero, pow_one]; exact h
    | cons b l ih => rw [List.length_cons, pow_succ, pow_mul, pow_two]; exact ih.cone ih _
  have m : a ∈ Finset.univ.toList := by simp
  obtain ⟨e⟩ := PatchedBaseChange.cones_perm (𝒞 := Rep.{0} R G) ((List.perm_append_singleton _ _).trans (List.perm_cons_erase m).symm)
  have := KillsCohomology₄.iso (e.app X) (key _)
  rwa [List.length_erase_of_mem m, Finset.length_toList] at this

structure Inv {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (u : R) (f : M → M') (U : M' → M') : Prop where
  inj : ∀ x, f x = 0 → u • x = 0
  onto : ∀ y, ∃ a b, u • y = f a + U b
  ker : ∀ a b, f a = U b → ∃ x, u • b = f x

theorem ac_square {a b} (h : f ≫ b = a ≫ f) (zA : ∀ i j x, (A.d i j).hom x = 0) (zB : ∀ i j x, (B.d i j).hom x = 0) (I : ∀ i, Inv u (f.f i).hom (b.f i).hom) :
    KillsCohomology₄ (u * u) (mappingCone (mappingCone.map f f a b h)) := ac_cone.2 fun i s t => by
  obtain ⟨⟨x, y⟩, rfl⟩ := (E f _).surjective s
  obtain ⟨⟨z, w⟩, rfl⟩ := (E f _).surjective t
  simp only [d_E, map_E, ← LinearEquiv.map_add, LinearEquiv.map_eq_zero_iff, zA, zB, neg_zero, add_zero, Prod.mk_add_mk, Prod.mk_eq_zero]
  rintro ⟨-, s⟩ ⟨-, t⟩
  obtain ⟨x', e⟩ := (I _).ker (-z) y (by rw [map_neg, neg_eq_of_add_eq_zero_left t])
  obtain ⟨z', y', e'⟩ := (I _).onto (u • w)
  have c : (b.f _).hom ((f.f _).hom x') = (f.f _).hom ((a.f _).hom x') := ap (HomologicalComplex.congr_hom h _) x'
  have k := (I _).inj ((a.f _).hom x' + u • z) (by rw [map_add, ← c, ← e, map_smul, map_smul, ← smul_add, t, smul_zero])
  refine ⟨E f _ (-(u • x'), y'), E f _ (z', 0), ?_, ?_⟩
  · rw [d_E, ← map_smul, ← map_neg]
    exact congrArg _ (by simp [zA, zB, mul_smul, (I _).inj x s, e])
  · rw [d_E, map_E, ← map_smul, ← map_add]
    rw [smul_add] at k
    exact congrArg _ (by simp [zA, mul_smul, e', neg_eq_of_add_eq_zero_right k, add_comm])

variable {U V : Rep.{0} R G}

theorem one_d (i j x) : ((Sh.one.obj U).d i j).hom x = 0 := rfl

theorem Inv.one {f : U ⟶ V} {b : V ⟶ V} (h : Inv u f.hom b.hom) (i) : Inv u ((Sh.one.map f).f i).hom ((Sh.one.map b).f i).hom := by
  obtain rfl | n := eq_or_ne i 0
  · rw [one_map, one_map]; exact h
  have := subsingleton U n
  have := subsingleton V n
  exact ⟨fun _ _ => Subsingleton.elim .., fun _ => ⟨0, 0, Subsingleton.elim ..⟩, fun _ _ _ => ⟨0, Subsingleton.elim ..⟩⟩

theorem Inv.kos [Fintype ι] {f : U ⟶ V} {b : V ⟶ V} (h : Inv u f.hom b.hom) {s t} (F : Kos.of (ι := ι) (Sh.one.obj U) s ⟶ Kos.of (Sh.one.obj V) t) (a : ι)
    (e : F.1 = Sh.one.map f) (e' : (Kos.of (Sh.one.obj V) t).U a = Sh.one.map b) : IsIsogenyQuasiIsoUpToScalar ((u * u) ^ 2 ^ (Fintype.card ι - 1)) (kos.map F) :=
  KillsCohomology₄.qIsog <| .iso (cones_coneOf F _).some <| ac_kos (X := coneOf F) a <| ac_square (F.2 a).symm one_d one_d (by rw [e, e']; exact h.one)

theorem ac_line {b : V ⟶ V} (inj : ∀ x, b.hom x = 0 → u • x = 0) (onto : ∀ y, ∃ x, u • y = b.hom x) : KillsCohomology₄ u (mappingCone (Sh.one.map b)) := by
  have k (i x) : (((Sh.one.map b).f i).hom x = 0 → u • x = 0) ∧ ∃ y, u • x = ((Sh.one.map b).f i).hom y := by
    obtain rfl | n := eq_or_ne i 0
    · rw [one_map]; exact ⟨inj x, onto x⟩
    have := subsingleton V n
    exact ⟨fun _ => Subsingleton.elim .., 0, Subsingleton.elim ..⟩
  refine ac_cone.2 fun i x y _ => ?_
  simp only [one_d, add_zero, neg_zero]
  exact fun h => (k _ y).2.imp fun _ e => ⟨0, (k _ x).1 h, e⟩

def IsNullHomotopicOperator (X : Kos ι (Rep.{0} R G)) (a : ι) : Prop := Nonempty (Homotopy (X.U a) 0)

theorem IsNullHomotopicOperator.iso {a} (e : X ≅ Y) : IsNullHomotopicOperator X a → IsNullHomotopicOperator Y a := fun ⟨h⟩ => by
  have k : e.inv.1 ≫ e.hom.1 = 𝟙 _ := congrArg Subtype.val e.inv_hom_id
  exact ⟨by simpa [e.hom.2 a, reassoc_of% k] using (h.compRight e.hom.1).compLeft e.inv.1⟩

theorem isNullHomotopicOperator_koszul_cones [Fintype ι] (a : ι) : IsNullHomotopicOperator ((Kos.cones Finset.univ.toList).obj X) a := by
  classical
  obtain ⟨e⟩ := PatchedBaseChange.cones_perm (𝒞 := Rep.{0} R G) (List.perm_cons_erase (by simp : a ∈ Finset.univ.toList)).symm
  have key {A : RepCochainComplex R G} (u : A ⟶ A) : Homotopy (mappingCone.map u u u u rfl) 0 :=
    mappingCone.descHomotopy u _ _ 0 (mappingCone.inl u) (by simp [mappingCone.map]) (by simp [mappingCone.map])
  exact .iso (e.app X) ⟨key _⟩

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] {P Q : 𝒞} (c : ι → R)

def word (U : ι → (P ⟶ P)) : List ι → (P ⟶ P)
  | [] => 𝟙 _
  | a :: l => (U a + c a • 𝟙 _) ≫ word U l

theorem word_comp {U U'} {f : P ⟶ Q} (h : ∀ a, U a ≫ f = f ≫ U' a) (l) : word c U l ≫ f = f ≫ word c U' l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, ih, reassoc_of% h a]

theorem word_replicate {U : ι → (P ⟶ P)} {a} {m : ℕ} {t : P ⟶ P} (T : ℕ → (P ⟶ P)) (h : U a = m • t - c a • 𝟙 _) (z : T 0 = 𝟙 _) (s : ∀ n, T (n + 1) = t ≫ T n) (n l) :
    word c U (.replicate n a ++ l) = (m : R) ^ n • (T n ≫ word c U l) := by
  induction n with
  | zero => simp [z]
  | succ n ih => simp [List.replicate_succ, word, ih, h, s, pow_succ, mul_smul, Nat.cast_smul_eq_nsmul]

theorem word_htpy (l : List ι) (h : ∀ a ∈ l, IsNullHomotopicOperator X a) : ∃ f : X.C ⟶ X.C, Nonempty (Homotopy ((l.map c).prod • 𝟙 _) f) ∧ ∀ k, f.f k = word c (fun a => (X.U a).f k) l := by
  induction l with
  | nil => exact ⟨𝟙 _, ⟨.ofEq (one_smul ..)⟩, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨⟨t⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨f, ⟨s⟩, e⟩ := ih h
    exact ⟨_, ⟨.trans (.ofEq (by simp [smul_smul, mul_comm])) ((t.symm.add (.refl (c a • 𝟙 _))).comp s)⟩, fun k => by rw [word, ← e]; rfl⟩

end ArtinAllFields.EF.An.SmallSlope

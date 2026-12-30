import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open Sh
variable {k H H' ι : Type} {κ κ' : Type*} [Field k] [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H'] {A B : Set (κ × k)}

section
open FreeAlgebra (algebraMapInv)
variable {ρ : κ → Module.End k H} {ρ' : κ → Module.End k H'} {f : H →ₗ[k] H'}

variable (ρ A) in
def rels : Submodule k H := ⨆ a ∈ A, (ρ a.1 - a.2 • 1).range

theorem rels_le {N} : rels A ρ ≤ N ↔ ∀ a ∈ A, ∀ v, ρ a.1 v - a.2 • v ∈ N := iSup₂_le_iff.trans (forall₂_congr fun _ _ => Set.range_subset_iff)
theorem mem_rels {a} (h : a ∈ A) (v) : ρ a.1 v - a.2 • v ∈ rels A ρ := rels_le.1 le_rfl a h v
theorem rels_map (h : ∀ a ∈ A, ∀ v, f (ρ a.1 v) = ρ' a.1 (f v)) : rels A ρ ≤ (rels A ρ').comap f :=
  rels_le.2 fun a m v => by simpa [h a m] using mem_rels m (f v)

variable (ρ A) in
def word : FreeAlgebra k A →ₐ[k] Module.End k H := FreeAlgebra.lift k fun a => ρ a.1.1 - a.1.2 • 1

theorem word_map (h : ∀ a ∈ A, ∀ v, f (ρ a.1 v) = ρ' a.1 (f v)) (r v) : f (word A ρ r v) = word A ρ' r (f v) := by
  induction r generalizing v with
  | grade0 => simp
  | grade1 a => simp [word, h a a.2]
  | mul _ _ a b | add _ _ a b => simp [a, b]

theorem word_mem {r} (e : algebraMapInv r = 1) {v} : word A ρ r v ∈ rels A ρ ↔ v ∈ rels A ρ := by
  suffices Submodule.Quotient.mk (p := rels A ρ) (word A ρ r v) = algebraMapInv r • Submodule.Quotient.mk v by
    rw [← Submodule.Quotient.mk_eq_zero, this, e, one_smul, Submodule.Quotient.mk_eq_zero]
  clear e
  induction r generalizing v with
  | grade0 => simp
  | grade1 a => simpa [word, algebraMapInv] using (Submodule.Quotient.mk_eq_zero _).2 (mem_rels (ρ := ρ) a.2 v)
  | mul _ _ a b => simp [a, b, mul_smul]
  | add _ _ a b => simp [a, b, add_smul]

theorem exists_comm {R : Type*} {E : Type} [Ring R] [Algebra k R] [Ring E] [Algebra k E] (g : R →ₐ[k] E) (c : ∀ a b, g a * g b = g b * g a) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra k T) (j : T →ₐ[k] E) (f : R →ₐ[k] T), Function.Surjective f ∧ ∀ r, j (f r) = g r :=
  ⟨g.range, { mul_comm := g.rangeRestrict_surjective.forall₂.2 fun a b => Subtype.ext (c a b) }, g.range.algebra, g.range.val, _, g.rangeRestrict_surjective, fun _ => rfl⟩

theorem nakayama (_ : FiniteDimensional k H) (c : ∀ a ∈ A, ∀ b ∈ A, ∀ v, ρ a.1 (ρ b.1 v) = ρ b.1 (ρ a.1 v)) (h : rels A ρ = ⊤) :
    ∃ r, algebraMapInv r = 1 ∧ word A ρ r = 0 := by
  obtain ⟨T, _, _, j, f, sur, e⟩ := exists_comm (word A ρ) fun s r => LinearMap.ext <|
    word_map (f := word A ρ s) (fun a h v => (word_map (ρ := ρ) (ρ' := ρ) (c a h) s v).symm) r
  let := Module.compHom H j.toRingHom
  have : IsScalarTower k T H := .of_algebraMap_smul fun c => LinearMap.congr_fun (j.commutes c)
  replace e (r v) : f r • v = word A ρ r v := LinearMap.congr_fun (e r) v
  let I := (RingHom.ker (algebraMapInv (R := k) (X := A))).map f
  obtain ⟨r, m, z⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I _ (Module.Finite.of_restrictScalars_finite k T H).1 fun v _ => by
    refine (rels_le (N := (I • ⊤ : Submodule T H).restrictScalars k)).2 (fun a m v => ?_) (h.ge trivial)
    have : f (FreeAlgebra.ι k ⟨a, m⟩) • v ∈ (I • ⊤ : Submodule T H) := Submodule.smul_mem_smul (Ideal.mem_map_of_mem f (by simp [algebraMapInv])) trivial
    simpa [e, word] using this
  obtain ⟨r, m', rfl⟩ := (Ideal.mem_map_iff_of_surjective f sur).1 m
  exact ⟨1 - r, by simpa using m', LinearMap.ext fun v => by simp [← e r, z]⟩

theorem mem_of_map (c : ∀ a ∈ A, ∀ b ∈ A, ∀ v, ρ' a.1 (ρ' b.1 v) = ρ' b.1 (ρ' a.1 v)) (h : ∀ a ∈ A, ∀ v, f (ρ a.1 v) = ρ' a.1 (f v)) (le : f.ker ≤ rels A ρ)
    {r} (e : algebraMapInv r = 1) (sur : ∀ y, ∃ x, f x = word A ρ' r y) {v} (m : f v ∈ rels A ρ') : v ∈ rels A ρ := by
  rw [← word_mem e, ← Submodule.comap_map_eq_self le, Submodule.mem_comap, word_map h]
  refine (rels_le (N := ((rels A ρ).map f).comap (word A ρ' r))).2 (fun a m y => ?_) m
  obtain ⟨x, q⟩ := sur y
  exact ⟨_, mem_rels m x, by simp [h a m, q, word_map (ρ := ρ') (ρ' := ρ') (c a m)]⟩
end

open CategoryTheory HomologicalComplex CochainComplex
variable {X Y : ArtinAllFields.OperatorCalculus.Cx k} {op : κ → (X ⟶ X)} {d : ℤ}

variable (A op d) in
abbrev homologyRelations : Submodule k (X.homology d) := rels A fun T => (homologyMap (op T) d).hom

variable (A B op d) in
structure Last : Prop where
  next : homologyRelations A op (d + 1) = ⊤
  ne : homologyRelations A op d ≠ ⊤
  le : homologyRelations B op d ≤ homologyRelations A op d

theorem hsq {f : X ⟶ Y} {a b} (h : a ≫ f = f ≫ b) (v) : (homologyMap f d).hom ((homologyMap a d).hom v) = (homologyMap b d).hom ((homologyMap f d).hom v) := by
  simpa [homologyMap_comp] using congr((homologyMap $h d).hom v)

theorem hsmul (c : k) (f : X ⟶ Y) : homologyMap (c • f) d = c • homologyMap f d := ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ d).map f) c

open HomComplex mappingCone in
theorem cone_null (u : X ⟶ X) : homologyMap (mappingCone.map u u u u rfl) d = 0 := by
  refine (Homotopy.homologyMap_eq ((Cochain.equivHomotopy _ 0).symm ⟨(snd u).comp (inl u) (zero_add _), ?_⟩) d).trans (homologyMap_zero ..)
  rw [δ_zero_cochain_comp _ _ _ (neg_add_cancel 1), ext_cochain_from_iff _ (-1) 0 (neg_add_cancel 1)]
  simp [mappingCone.map, Cochain.ofHom_comp]

namespace Last

theorem congr (h : Last A B op d) {op' : κ' → (X ⟶ X)} {A' B'} (a : ∀ d, homologyRelations A op d = homologyRelations A' op' d) (b : homologyRelations B op d = homologyRelations B' op' d) : Last A' B' op' d :=
  ⟨a _ ▸ h.next, a _ ▸ h.ne, a _ ▸ b ▸ h.le⟩

theorem he (h : Last A B op d) {f : X ⟶ Y} (e : IsHomotopyEquivalence f) {op'} (c : Carries f op op') : Last A B op' d := by
  obtain ⟨e, rfl⟩ := e
  have this (A d) : homologyRelations A op' d = (homologyRelations A op d).map (e.toHomologyIso d).toLinearEquiv.toLinearMap := by
    refine le_antisymm (rels_le.2 fun a m => (e.toHomologyIso d).toLinearEquiv.surjective.forall.2 fun v => ⟨_, mem_rels m v, ?_⟩)
      (Submodule.map_le_iff_le_comap.2 (rels_map fun a _ => hsq (c a.1)))
    rw [map_sub, map_smul]; exact congrArg (· - _) (hsq (c a.1) v)
  constructor <;> simp only [this, ne_eq, Submodule.map_eq_top_iff]
  exacts [h.next, h.ne, Submodule.map_mono h.le]

theorem cone {r} (be : Betti 1 X r) {u : κ} (e : ∀ T, op u ≫ op T = op T ≫ op u) (m : (u, 0) ∈ A) (c : ∀ a ∈ A, ∀ b ∈ A, op b.1 ≫ op a.1 = op a.1 ≫ op b.1)
    (h : Last A B (fun T => mappingCone.map _ _ _ _ (e T)) d) : Last A B op d := by
  have := HasDerivedCategory.standard (ModuleCat.{0} k)
  have tr := DerivedCategory.mappingCone_triangle_distinguished (op u)
  let o (T) := mappingCone.map _ _ _ _ (e T)
  let α (d) := (homologyMap (mappingCone.inr (op u)) d).hom
  obtain ⟨β, hβ, ex⟩ : ∃ β : _ →ₗ[k] X.homology (d + 1), (∀ a ∈ A, ∀ v, β ((homologyMap (o a.1) d).hom v) = (homologyMap (op a.1) _).hom (β v)) ∧ (α d).range = β.ker := by
    have nat {T : Pretriangulated.Triangle (ArtinAllFields.OperatorCalculus.Cx k)} (φ : T ⟶ T) :
        homologyMap φ.hom₃ d ≫ homologyδOfTriangle T d _ rfl = homologyδOfTriangle T d _ rfl ≫ homologyMap φ.hom₁ _ := by
      have := congrArg ((homologyFunctor (ModuleCat.{0} k) (.up ℤ) 0).shiftMap · d (d + 1) (add_comm _ _)) φ.comm₃
      simp only [Functor.shiftMap_comp] at this
      exact (this.trans (Functor.shiftMap_comp' ..)).symm
    exact ⟨(homologyδOfTriangle (mappingCone.triangle (op u)) d _ rfl).hom, fun a _ v => congr($(nat (mappingCone.triangleMap _ _ _ _ (e a.1))).hom v),
      (homologyMap_exact₃_of_distTriang _ tr d _ rfl).moduleCat_range_eq_ker⟩
  have c' (d) (a) (ha : a ∈ A) (b) (hb : b ∈ A) := hsq (d := d) (show o b.1 ≫ o a.1 = o a.1 ≫ o b.1 by simp only [o, ← mappingCone.map_comp, c a ha b hb])
  have hα (d) (a) (_ : a ∈ A) : ∀ v, α d ((homologyMap (op a.1) d).hom v) = (homologyMap (o a.1) d).hom (α d v) := hsq (mappingCone.triangleMap _ _ _ _ (e a.1)).comm₂.symm
  have ker (d) : (α d).ker ≤ homologyRelations A op d := fun v z => by
    obtain ⟨v, rfl⟩ : v ∈ (homologyMap (op u) d).hom.range := (homologyMap_exact₂_of_distTriang _ tr d).moduleCat_range_eq_ker.ge z
    simpa using mem_rels (ρ := fun T => (homologyMap (op T) d).hom) m v
  have key (d) {r} (one sur v) := mem_of_map (ρ := fun T => (homologyMap (op T) d).hom) (ρ' := fun T => (homologyMap (o T) d).hom) (c' d) (hα d) (ker d) (r := r) one sur (v := v)
  obtain ⟨r, one, z⟩ := nakayama (ρ := fun T => (homologyMap (o T) (d + 1)).hom) (HomotopyMultiplicities.finite_homology (be.cone be _) one_ne_zero _).1 (c' _) h.next
  have next : homologyRelations A op (d + 1) = ⊤ := top_unique fun v _ => key _ one (fun _ => ⟨0, by rw [z, map_zero]; rfl⟩) v (h.next.ge trivial)
  obtain ⟨r, one, z⟩ := nakayama (HomotopyMultiplicities.finite_homology be one_ne_zero _).1 (fun a ha b hb => by exact hsq (c a ha b hb)) next
  have sur (y) : ∃ x, α d x = word A (fun T => (homologyMap (o T) d).hom) r y :=
    ex.ge ((word_map (ρ' := fun T => (homologyMap (op T) (d + 1)).hom) hβ r y).trans (LinearMap.congr_fun z _))
  refine ⟨next, fun t => h.ne (top_unique fun y _ => (word_mem one).1 ?_), fun v m => key d one sur v (h.le ?_)⟩
  · obtain ⟨x, q⟩ := sur y
    exact Set.mem_of_eq_of_mem q.symm (rels_map (ρ' := fun T => (homologyMap (o T) d).hom) (f := α d) (by exact hα d) (t.ge trivial))
  · exact rels_map (ρ' := fun T => (homologyMap (o T) d).hom) (f := α d) (fun a _ => by exact hsq (mappingCone.triangleMap _ _ _ _ (e a.1)).comm₂.symm) m

variable {K : Kos ι (ModuleCat.{0} k)}

theorem cones (be : ∃ r, Betti 1 K.C r) {u : ι → (K ⟶ K)} (hu : ∀ i, (u i).1 = K.U i) (l : List ι) {A B : Set ((K ⟶ K) × k)} (c : ∀ a ∈ A, ∀ b ∈ A, b.1 ≫ a.1 = a.1 ≫ b.1)
    (h : Last A B (fun T => ((Kos.cones l).map T).1) d) : Last (A ∪ (fun i => (u i, 0)) '' {i | i ∈ l}) B (·.1) d := by
  induction l generalizing A with
  | nil => simp only [List.not_mem_nil, Set.setOf_false, Set.image_empty, Set.union_empty]; exact h
  | cons i l ih =>
    have cu (T) : u i ≫ T = T ≫ u i := Subtype.ext (show (u i).1 ≫ T.1 = T.1 ≫ (u i).1 by rw [hu]; exact T.2 i)
    replace c : ∀ a ∈ insert (u i, 0) A, ∀ b ∈ insert (u i, 0) A, b.1 ≫ a.1 = a.1 ≫ b.1 := by
      rintro a (rfl | ha) b (rfl | hb); exacts [rfl, (cu _).symm, cu _, c a ha b hb]
    have eu (l) : ((Kos.cones l).map (u i)).1 = ((Kos.cones l).obj K).U i := by
      induction l with
      | nil => exact hu i
      | cons j l ih =>
        exact (show ∀ {X : ArtinAllFields.OperatorCalculus.Cx k} (f a b : X ⟶ X) h k, a = b → mappingCone.map f f a a h = mappingCone.map f f b b k by rintro _ _ _ _ _ _ rfl; rfl) _ _ _
          (((Kos.cones l).map (u i)).2 j) (((Kos.cones l).obj K).comm j i) ih
    rw [show {j | j ∈ i :: l} = insert i {j | j ∈ l} by ext; simp, Set.image_insert_eq, Set.union_insert, ← Set.insert_union]
    obtain ⟨r, be⟩ := HomotopyMultiplicities.betti_cones be l
    obtain ⟨f, rfl, e, h⟩ : ∃ f, ((Kos.cones l).map (u i)).1 = f ∧ ∃ e : ∀ T : K ⟶ K, f ≫ ((Kos.cones l).map T).1 = ((Kos.cones l).map T).1 ≫ f,
      Last A B (fun T => mappingCone.map _ _ _ _ (e T)) d := ⟨_, eu l, fun T => ((Kos.cones l).map T).2 i, h⟩
    refine ih c (cone (u := u i) be e (Set.mem_insert ..) (fun a ha b hb => ?_) (h.congr (fun d => ?_) rfl))
    · have := congrArg (Kos.cones l).map (c a ha b hb)
      rw [Functor.map_comp, Functor.map_comp] at this; exact congrArg Subtype.val this
    · simp only [homologyRelations, rels, iSup_insert, cone_null]; simp

theorem kos [Fintype ι] (h : Last A B op d) {op' : κ' → (Y ⟶ Y)} {s : κ → κ'} (u : ι → κ') (ε σ : ι → k)
    (lv : ∃ comm, let Z : Kos ι (ModuleCat.{0} k) := ⟨Y, fun a => ε a • op' (u a) - σ a • 𝟙 _, comm⟩
      ∃ e : X ≅ kos.obj Z, ∀ T, ∃ t : Z ⟶ Z, t.1 = op' (s T) ∧ op T ≫ e.hom = e.hom ≫ kos.map t) (ne : ∀ a, ε a ≠ 0) (be : ∃ r, Betti ((1 : ℕ) : k) Y r)
    (c : ∀ a ∈ A, ∀ b ∈ A, op' (s b.1) ≫ op' (s a.1) = op' (s a.1) ≫ op' (s b.1)) :
    Last (Prod.map s id '' A ∪ .range fun a => (u a, σ a / ε a)) (Prod.map s id '' B) op' d := by
  obtain ⟨comm, lv⟩ := lv
  extract_lets Z at lv
  obtain ⟨e, lv⟩ := lv
  choose t ht car using lv
  rw [Nat.cast_one] at be
  replace h : Last (Prod.map t id '' A) (Prod.map t id '' B) Sh.kos.map d := by
    refine (h.he ⟨.ofIso e, rfl⟩ car).congr (fun d => ?_) ?_ <;> simp only [homologyRelations, rels, iSup_image] <;> rfl
  have im (A : Set (κ × k)) (d) : homologyRelations (Prod.map t id '' A) (·.1) d = homologyRelations (Prod.map s id '' A) op' d := by
    simp only [homologyRelations, rels, iSup_image, Prod.map_fst, ht]; rfl
  refine (cones (K := Z) be (u := fun i => ⟨Z.U i, fun j => Z.comm j i⟩) (fun _ => rfl) _ ?_ h).congr (fun d => ?_) (im B d)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have := c a ha b hb
    rw [← ht, ← ht] at this; exact Subtype.ext this
  refine iSup_union.trans (.trans (congrArg₂ _ (im A d) (iSup_image.trans (.trans (iSup_congr fun a => ?_) iSup_range.symm))) iSup_union.symm)
  refine (iSup_pos (by simp)).trans (.trans (congrArg _ ?_) (LinearMap.range_smul _ _ (ne a)))
  simp [Z, homologyMap_sub, hsmul, smul_sub, smul_smul, mul_div_cancel₀ _ (ne a), Module.End.one_eq_id]

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine.Last

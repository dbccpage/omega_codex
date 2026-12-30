import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Ladders.Homology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
open Ch
variable {m : ℕ} {I J R : Type} [SmallCategory I] [SmallCategory J] [CommRing R] {i : ℤ} {X : Cx m J} {F G : J ⥤ ModuleCat.{0} R}

lemma IsHomologyDiagram.comap (h : IsHomologyDiagram X i F) (u : I ⥤ J) : IsHomologyDiagram (X.comap u) i (u ⋙ F) :=
  let ⟨e, a, b, c⟩ := h
  ⟨fun x => e (u.obj x), fun _ => a _, fun _ => b _, fun _ _ φ => c _ _ (u.map φ)⟩

lemma IsHomologyDiagram.map (h : IsHomologyDiagram X i F) (f : F ⟶ G) (hf : ∀ c, IsIso (f.app c)) : IsHomologyDiagram X i G := by
  obtain ⟨e, e1, e2, e3⟩ := h
  have b (c) := ConcreteCategory.bijective_of_isIso (f.app c)
  exact ⟨fun c => (f.app c).hom.toAddMonoidHom.comp (e c), fun c => (b c).2.comp (e1 c),
    fun c x => (map_eq_zero_iff (f.app c).hom (b c).1).trans (e2 c x),
    fun c c' φ x => (NatTrans.naturality_apply f φ (e c x)).symm.trans (congrArg (f.app c') (e3 _ _ φ x))⟩

theorem IsHomologyDiagram.colim {E : Cx m (J × ℕ)} {F : J × ℕ ⥤ ModuleCat.{0} R} (h : IsHomologyDiagram E i F) (C : IsColim E X) (u : ∀ c l, F.obj (c, l) ⟶ G.obj c)
    (nat : ∀ c c' l l' (φ : c ⟶ c') (h : l ≤ l'), F.map (X := (c, l)) (Y := (c', l')) (φ, homOfLE h) ≫ u c' l' = u c l ≫ G.map φ)
    (col : ∀ c, (∀ y, ∃ l x, u c l x = y) ∧ ∀ l x, u c l x = 0 →
      ∃ (l' : ℕ) (h : l ≤ l'), F.map (X := (c, l)) (Y := (c, l')) (𝟙 c, homOfLE h) x = 0) : IsHomologyDiagram X i G := by
  obtain ⟨e, e1, e2, e3⟩ := h
  let ar {c c' : J} {l l' : ℕ} (φ : c ⟶ c') (h : l ≤ l') : (c, l) ⟶ (c', l') := (φ, homOfLE h)
  have n {c c' l l'} (φ : c ⟶ c') (h : l ≤ l') (x) : u c' l' (e _ (cyclesMap₂ (E.isHom (ar φ h)) i x)) = G.map φ (u c l (e _ x)) := by
    rw [← e3]; exact ConcreteCategory.congr_hom (nat _ _ _ _ φ h) _
  have ι1 (c) {l l'} (h : l ≤ l') (x) : C.ι c l' (E.map (ar (𝟙 c) h) x) = C.ι c l x := (C.nat _ h x).trans (X.map_id _ _)
  have up {c l l'} (h : l ≤ l') (x : cycles (E.M (c, l)) i) : ∃ y : cycles (E.M (c, l')) i, C.ι c l' y = C.ι c l x ∧
      u c l' (e _ y) = u c l (e _ x) := ⟨cyclesMap₂ (E.isHom (ar (𝟙 c) h)) i x, ι1 c h x, by rw [n, G.map_id]; rfl⟩
  have ker {c l} (x : cycles (E.M (c, l)) i) : u c l (e _ x) = 0 ↔ ∃ y, d y = C.ι c l x := by
    refine ⟨fun z => ?_, fun ⟨y, z⟩ => ?_⟩
    · obtain ⟨l', h, z⟩ := (col c).2 _ _ z
      obtain ⟨y, z⟩ := (e2 _ _).1 ((e3 _ _ (ar (𝟙 c) h) x).symm.trans z)
      exact ⟨C.ι c l' y, by rw [(C.isHom _ _).comm, z, cyclesMap_val, ι1]⟩
    · obtain ⟨l', y, rfl⟩ := C.surj c y
      obtain ⟨x', a, b⟩ := up (le_max_left l l') x
      rw [← a, ← ι1 c (le_max_right l l'), (C.isHom _ _).comm, ← sub_eq_zero, ← map_sub] at z
      obtain ⟨k, h, z⟩ := C.ker _ _ _ z
      rw [map_sub, sub_eq_zero, ← (E.isHom _).comm] at z
      have := n (𝟙 c) h x'
      rw [(e2 _ (cyclesMap₂ _ _ _)).2 ⟨_, z⟩, map_zero, G.map_id, b] at this
      exact this.symm
  have sur (c) (y : cycles (X.M c) i) : ∃ (l : ℕ) (x : cycles (E.M (c, l)) i), C.ι c l x = y := by
    obtain ⟨l, x, a⟩ := C.surj c y
    have b := (C.isHom c l).deg.map_part (E.isDG _) (X.isDG _) i x
    rw [a, add_zero, (X.isDG c).part_self y.2.1] at b
    obtain ⟨k, h, z⟩ := C.ker c l (d ((E.isDG _).part i x)) (by rw [← (C.isHom _ _).comm, b]; exact y.2.2)
    exact ⟨k, ⟨_, by simpa using (E.isHom (ar (𝟙 c) h)).deg ((E.isDG _).part_mem i x), ((E.isHom _).comm _).trans z⟩, (ι1 c h _).trans b⟩
  choose L s hs using sur
  have key {c l} (x : cycles (E.M (c, l)) i) (y : cycles (X.M c) i) (h : C.ι c l x = y) : u c _ (e _ (s c y)) = u c l (e _ x) := by
    obtain ⟨x', a, b⟩ := up (le_max_left l (L c y)) x
    obtain ⟨y', a', b'⟩ := up (le_max_right l (L c y)) (s c y)
    rw [← b, ← b', ← sub_eq_zero, ← map_sub, ← map_sub, ker]
    exact ⟨0, by simp [a, a', h, hs]⟩
  refine ⟨fun c => .mk' (fun y => u c _ (e _ (s c y))) fun x y => ?_, fun c v => ?_, fun c y => (ker _).trans (by rw [hs]), fun c c' φ y => ?_⟩
  · obtain ⟨x', a, b⟩ := up (le_max_left (L c x) (L c y)) (s c x)
    obtain ⟨y', a', b'⟩ := up (le_max_right (L c x) (L c y)) (s c y)
    rw [← b, ← b', ← map_add, ← map_add]
    exact key _ _ (by simp [a, a', hs])
  · obtain ⟨l, v, rfl⟩ := (col c).1 v
    obtain ⟨x, rfl⟩ := e1 _ v
    exact ⟨cyclesMap₂ (C.isHom c l) i x, key x _ rfl⟩
  · exact (n φ le_rfl (s c y)).symm.trans (key _ _ ((C.nat φ le_rfl _).trans (congrArg (X.map φ) (hs c y)))).symm

end ArtinAllFields.SphereSpectrum.Pat.PatchedLadders

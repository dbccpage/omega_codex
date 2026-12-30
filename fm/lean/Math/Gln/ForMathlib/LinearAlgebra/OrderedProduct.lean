import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

variable (K : Type*) {ι A : Type*} [CommRing K] [Fintype ι] [Ring A] [Algebra K A]

noncomputable def orderedProduct : MultilinearMap K (fun _ : ι ↦ A) A :=
  (MultilinearMap.mkPiAlgebraFin K _ A).domDomCongr (Fintype.equivFin ι).symm

@[simp] theorem orderedProduct_one : orderedProduct K (fun _ : ι => (1 : A)) = 1 := by
  simp [orderedProduct]

variable {K}

theorem orderedProduct_apply_mem {W : Type*} [AddCommGroup W] [Module K W] {f : ι → Module.End K W}
    {C D : Submodule K W} (i : ι) (keeps : ∀ j ≠ i, C ≤ C.comap (f j) ∧ D ≤ D.comap (f j))
    (maps : C ≤ D.comap (f i)) : C ≤ D.comap (orderedProduct K f) := by
  have stable {E : Submodule K W} {l : List ι} (each : ∀ j ∈ l, E ≤ E.comap (f j)) :
      E ≤ E.comap (l.map f).prod :=
    List.prod_induction (fun g ↦ E ≤ E.comap g) (fun _ _ hg hh _ hv ↦ hg (hh hv)) le_rfl (by simpa)
  let e := (Fintype.equivFin ι).symm
  obtain ⟨l, l', split⟩ := List.append_of_mem (List.mem_ofFn.2 (e.surjective i))
  have nodup : (l ++ i :: l').Nodup := split ▸ List.nodup_ofFn.2 e.injective
  have eq : orderedProduct K f = (l.map f).prod * (f i * (l'.map f).prod) := by
    simpa [List.map_ofFn] using! congr((List.map f $split).prod)
  have before : D ≤ D.comap (l.map f).prod := stable fun j hj ↦ (keeps j (by grind)).2
  have after : C ≤ C.comap (l'.map f).prod := stable fun j hj ↦ (keeps j (by grind)).1
  exact eq ▸ fun v hv ↦ before (maps (after hv))

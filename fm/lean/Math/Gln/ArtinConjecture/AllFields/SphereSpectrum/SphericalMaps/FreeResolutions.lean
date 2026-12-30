import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeDiagramCells
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {u : I ⥤ J} {v : J ⥤ K} {P : Cx p I} {X : Cx p J} {Y : Cx p K} {e e' n : ℤ}

theorem Cx.nonempty_res (X : Cx p J) : Nonempty X.Res := (FreeDiagramCells.exists_res X).nonempty

def Cx.res (X : Cx p J) : X.Res := X.nonempty_res.some

theorem Cx.Free.exists_lift {g} {h : ∀ i, P.M i → Y.M (v.obj (u.obj i))} (fr : P.Free) (hg : IsMap v X Y e' g) (q : ∀ j, IsQuasiIsomorphism (g j)) (hh : IsMap (u ⋙ v) P Y n h) (s : e + e' = n := by omega) :
    ∃ f, IsMap u P X e f ∧ Null (u ⋙ v) P Y n fun i x => h i x - g _ (f i x) := by
  have hn i j (φ : i ⟶ j) x : h j (P.map φ x) = Y.map (v.map (u.map φ)) (h i x) := hh.nat φ x
  have hc i x : d (h i x) = h i (d x) := hh.comm i x
  obtain ⟨H, nat, k⟩ := fr.recurse (FreeDiagramCells.prod (FreeDiagramCells.dg (X.comap u)) (FreeDiagramCells.dg ((Y.comap v).comap u)))
    (fun i m y a a' => a.1 ∈ DifferentialGrading.X (m + e) ∧ a.2 ∈ DifferentialGrading.X (m + (n + 1)) ∧ d a.1 = a'.1 ∧ h i y = g _ a.1 + (d a.2 + a'.2))
    (by simp [hh.map_zero, hg.map_zero])
    (fun _ _ _ _ _ _ _ _ a b => ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by simp [a, b], by simp [a, b, hh.add, hg.add]; abel⟩)
    (fun _ _ φ _ _ _ _ a => ⟨FreeDiagramCells.map_mem X _ a.1, FreeDiagramCells.map_mem Y _ a.2.1, by simp [Cx.d_map, a], by simp [Cx.d_map, a, hn, hg.nat]⟩)
    fun i m y hy a k => by
      obtain ⟨z, hz, w, hw, h₁, h₂⟩ := FreeDiagramCells.cone_fill hg (q _) (m + e) a.1 (h i y - a.2) (FreeDiagramCells.mem_cast k.1)
        (sub_mem (FreeDiagramCells.mem_cast (hh.deg i hy)) (FreeDiagramCells.mem_cast k.2.1)) k.2.2.1 (by rw [map_sub, hc]; simp [k])
      exact ⟨(z, -w), hz, neg_mem (FreeDiagramCells.mem_cast hw), h₁, by simp [h₂]⟩
  refine ⟨fun i x => (H i x).1, ⟨⟨by simp, fun i m x hx => (k i m x hx).1, by simp [nat]⟩,
    fun i => (P.isDG i).induct (fun m x hx => (k i m x hx).2.2.1) (by simp +contextual)⟩,
    fun i x => (H i x).2, ⟨by simp, fun i m x hx => (k i m x hx).2.1, by simp [nat]⟩, fun i => ?_⟩
  show ∀ x, h i x - g _ (H i x).1 = d (H i x).2 + (H i (d x)).2
  simp only [sub_eq_iff_eq_add']
  exact (P.isDG i).induct (fun m x hx => (k i m x hx).2.2.2) fun _ _ a b => by simp [a, b, hh.add, hg.add]; abel

theorem Cx.Free.null_of_comp {g f} (fr : P.Free) (hg : IsMap v X Y e' g) (q : ∀ j, IsQuasiIsomorphism (g j)) (hf : IsMap u P X e f)
    (h : Null (u ⋙ v) P Y n fun i x => g _ (f i x)) (s : e + e' = n := by omega) : Null u P X e f := by
  obtain ⟨(l : ∀ i, P.M i → Y.M (v.obj (u.obj i))), hl, h⟩ := h
  replace h : ∀ i x, g _ (f i x) = d (l i x) + l i (d x) := h
  obtain ⟨H, nat, k⟩ := fr.recurse (FreeDiagramCells.prod (FreeDiagramCells.dg (X.comap u)) (FreeDiagramCells.dg ((Y.comap v).comap u)))
    (fun i m y a a' => a.1 ∈ DifferentialGrading.X (m + (e + 1)) ∧ a.2 ∈ DifferentialGrading.X (m + (n + 2)) ∧ f i y = d a.1 + a'.1 ∧ g _ a.1 = l i y - a'.2 + d a.2)
    (by simp [hf.map_zero, hl.map_zero, hg.map_zero])
    (fun _ _ _ _ _ _ _ _ a b => ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by simp [a, b, hf.add]; abel, by simp [a, b, hl.add, hg.add]; abel⟩)
    (fun _ _ φ _ _ _ _ a => ⟨FreeDiagramCells.map_mem X _ a.1, FreeDiagramCells.map_mem Y _ a.2.1, by simp [Cx.d_map, a, hf.nat],
      by simp [Cx.d_map, a, hl.nat, hg.nat]⟩)
    fun i m y hy a k => by
      obtain ⟨z, hz, w, hw, h₁, h₂⟩ := FreeDiagramCells.cone_fill hg (q _) (m + (e + 1)) (f i y - a.1) (l i y - a.2)
        (sub_mem (FreeDiagramCells.mem_cast (hf.deg i hy)) (FreeDiagramCells.mem_cast k.1)) (sub_mem (FreeDiagramCells.mem_cast (hl.deg i hy)) (FreeDiagramCells.mem_cast k.2.1))
        (by simp [hf.comm, k]) (by simp [hg.map_sub, h, k]; abel)
      exact ⟨(z, w), hz, FreeDiagramCells.mem_cast hw, by simp [h₁], h₂⟩
  exact ⟨fun i x => (H i x).1, ⟨by simp, fun i m x hx => (k i m x hx).1, by simp [nat]⟩,
    fun i => (P.isDG i).induct (fun m x hx => (k i m x hx).2.2.1) fun _ _ a b => by simp [a, b, hf.add]; abel⟩

end ArtinAllFields.SphereSpectrum

import Gln.GaussianModel.Arakelov.CycleClasses.SubvarietyClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.SubvarietyCycleClass
open CategoryTheory MonoidalCategory CartesianMonoidalCategory RamanujanBound GaussianFoundations.Laurent GaussianCohomology GaussianVarieties GaussianVarieties.Weil GaussianVarieties.Statement Super Function
variable {U V W A B : Obj} {X Y : Factor} {C : Set V.var.Point} {u : V.Pt} {v : W.Pt}

def point (f : V ⟶ W) (v : V.Pt) := f.map.pt v.pt

@[simp] theorem pt_point (f : V ⟶ W) (g : W ⟶ A) : g.map.pt (point f u) = point (f ≫ g) u := (Variety.Map.pt_comp ..).symm

theorem point_id : point (𝟙 V) u = u.pt := (u.pt_map _).symm

theorem le_of_forms {X : Variety Qbar} {x y : X.Point} (h : ∀ g, ∀ p ∈ X.deg g, p ∈ x.ideal → p ∈ y.ideal) : x ≤ y :=
  fun _ m => y.homog.out.mem_iff.2 fun g => h g _ (SetLike.coe_mem _) (x.homog.out g m)

theorem image_of_pt {u v : (obj X).Pt} (h : u.pt = v.pt) : image (𝟙 _) u = image (𝟙 _) v := by
  obtain ⟨χ, h⟩ := Variety.Coords.pt_eq_iff.1 h
  exact image_eq ((on_image (𝟙 _) v).mul (χ (degree (𝟙 _))) fun j => h _ _ (form_mem (𝟙 _) j))

theorem exists_smul_degree (g : (obj X).var.G) : ∃ n : ℤ, g = n • degree (𝟙 (obj X)) := ⟨g (), funext fun _ => (mul_one (g ())).symm⟩

theorem pt_of_image {u v : (obj X).Pt} (h : image (𝟙 _) u = image (𝟙 _) v) : u.pt = v.pt := by
  obtain ⟨c, hc⟩ := on_image (𝟙 _) u
  obtain ⟨c', hc'⟩ := (on_image (𝟙 _) v).rep (exists_value _ v)
  refine v.isMax_pt.eq_of_ge (le_of_forms fun g p m z => ?_)
  rw [Variety.Coords.mem_pt _ m] at z ⊢
  obtain ⟨n, rfl⟩ := exists_smul_degree g
  obtain ⟨f, d, -, rfl⟩ := exists_poly m
  rw [MvPolynomial.comp_aeval_apply] at z ⊢
  simp only [eval_form (𝟙 (obj X)), hc, h, hc', ← mul_assoc] at z ⊢
  rw [aeval_smul d, z, mul_zero]

theorem point_eq_image {a : V ⟶ obj X} {b : W ⟶ obj X} : point a u = point b v ↔ image a u = image b v := by
  simpa [point] using Iff.intro image_of_pt (pt_of_image (u := u.map a.map) (v := v.map b.map))

theorem point_eq_pair {a : V ⟶ A ⊗ B} {b : W ⟶ A ⊗ B} :
    point a u = point b v ↔ point (a ≫ fst ..) u = point (b ≫ fst ..) v ∧ point (a ≫ snd ..) u = point (b ≫ snd ..) v := by
  refine ⟨fun h => by simp only [← pt_point, h, and_self], ?_⟩
  simp only [point, ← Variety.Coords.pt_map, Variety.Coords.pt_eq_iff]
  rintro ⟨⟨χ, h⟩, ψ, k⟩
  refine ⟨χ.compAddMonoidHom (.fst A.var.G B.var.G) * ψ.compAddMonoidHom (.snd A.var.G B.var.G), fun g p mem => (Submodule.map₂_le (f := TensorProduct.mk Qbar _ _) (p := A.var.deg g.1) (q := B.var.deg g.2)
    (r := LinearMap.eqLocus (u.map a.map).eval.toLinearMap ((χ g.1 * ψ g.2) • (v.map b.map).eval.toLinearMap))).2 (fun x m y n => ?_) mem⟩
  have e (w : (A ⊗ B).Pt) : w.eval (x ⊗ₜ y) = (w.map (fst A B).map).eval x * (w.map (snd A B).map).eval y := (congrArg _ (fst_mul_snd x y).symm).trans (map_mul ..)
  exact (e (u.map a.map)).trans (congr($(h _ x m) * $(k _ y n)).trans ((mul_mul_mul_comm ..).trans (congrArg _ (e (v.map b.map)).symm)))

theorem mem_of_points (c : IsClosed C) {z} (h : ∀ v : V.Pt, z ≤ v.pt → v.pt ∈ C) : z ∈ C := by_contra fun n => by
  obtain ⟨y, l, m, n⟩ := z.exists_isMax_mem c.isOpen_compl n
  obtain ⟨v, rfl⟩ := y.exists_coords m
  exact n (h v l)

theorem pt_mem_image (c : IsClosed C) {a : V ⟶ A} {b : W ⟶ A} : point b v ∈ a.map.pt '' C ↔ ∃ u : V.Pt, u.pt ∈ C ∧ point a u = point b v := by
  refine ⟨fun ⟨z, m, e⟩ => ?_, fun ⟨u, h⟩ => ⟨_, h⟩⟩
  obtain ⟨u, l, -⟩ := z.exists_coords_ne z.ideal.one_notMem
  exact ⟨u, Variety.Point.mem_of_isClosed c m l, (b.map.isMax_pt v.isMax_pt).eq_of_ge (e.ge.trans (a.map.pt_mono l))⟩

theorem exists_lift (c : IsClosed C) (f : V ⟶ W) {z} (h : ∀ v : W.Pt, z ≤ v.pt → ∃ u : V.Pt, u.pt ∈ C ∧ point f u = point (𝟙 _) v) :
    ∃ y ∈ C, f.map.pt y = z ∧ y.dim = z.dim := by
  obtain ⟨y, m, e⟩ := mem_of_points (f.map.isClosedMap _ c) fun v l => point_id (u := v) ▸ (pt_mem_image c).2 (h v l)
  exact (f.map.exists_dim_eq e.le).imp fun _ => .imp_left (Variety.Point.mem_of_isClosed c m)

theorem exists_pair (a : A.Pt) (b : B.Pt) : ∃ v : (A ⊗ B).Pt, (∀ {X} (f : _ ⟶ obj X), image (fst .. ≫ f) v = image f a) ∧ ∀ {X} (f : _ ⟶ obj X), image (snd .. ≫ f) v = image f b :=
  (exists_pair_pt a b).imp fun v h => by simp [← h.1, ← h.2]

theorem exists_images (x : X.points Qbar) (y : Y.points Qbar) : ∃ v, image (fst ..) v = x ∧ image (snd ..) v = y := by
  obtain ⟨a, rfl⟩ := image_surjective x
  obtain ⟨b, rfl⟩ := image_surjective y
  exact (exists_pair a b).imp fun _ h => ⟨h.1 (𝟙 _), h.2 (𝟙 _)⟩

def graph (f : Morphism Y X) : Set (obj Y ⊗ obj X).var.Point := (matrix f ▷ _).map.pt ⁻¹' ((lift (seg _ X) (snd ..)).map.pt '' .univ)

theorem isClosed_graph (f : Morphism Y X) : IsClosed (graph f) := (Variety.Map.isClosedMap _ _ isClosed_univ).preimage (Variety.Map.continuous_pt _)

theorem exists_seg_iff {P : Factor} {s x} : (∃ u, image (seg P X) u = s ∧ image (snd ..) u = x) ↔ right P X s = x := by
  obtain ⟨⟨p, y⟩, rfl⟩ := (pointsEquiv P X).surjective s
  have := exists_images p y
  simp only [image_seg, Equiv.apply_eq_iff_eq, right_pair]; grind

theorem mem_graph {f : Morphism Y X} {a : W ⟶ _} : point a v ∈ graph f ↔ f (image (a ≫ fst ..) v) = image (a ≫ snd ..) v := by
  rw [graph, Set.mem_preimage, pt_point, pt_mem_image isClosed_univ, ← right_matrix, ← exists_seg_iff]
  exact exists_congr fun u => by rw [point_eq_pair, point_eq_image, point_eq_image]; simp

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

def along (z : W.var.Point) : (super γ).H W →ₗ[ℂ] ℂ := H.chi ∘ₗ .mulLeft ℂ (toH γ (cycle γ z))

theorem over_pull (f : V ⟶ W) (z) : ∃ r : ℕ, (0 < r ↔ (f.map.pt z).dim = z.dim) ∧ ∀ y, along γ z (H.pull f y) = r * along γ (f.map.pt z) y :=
  (push_cycle γ f z).imp fun r => .imp_right fun e y => (chi_push_mul ..).symm.trans (by rw [e, map_nsmul, smul_mul_assoc, map_nsmul, nsmul_eq_mul]; rfl)

theorem over_graph {f : Morphism Y X} (a : W ⟶ _) {z} (h : a.map.pt z ∈ graph f) (y w) :
    along γ z (H.pull (a ≫ fst ..) (pull γ f y) * w) = along γ z (H.pull (a ≫ snd ..) y * w) := by
  let i := lift (𝟙 W) (a ≫ matrix f ▷ _)
  let j := W ◁ lift (seg (space (rows f)) X) (snd ..)
  obtain ⟨x, -, e⟩ : i.map.pt z ∈ j.map.pt '' .univ := mem_of_points ((j.map.isClosedMap _ isClosed_univ).preimage i.map.continuous_pt) fun v l => by
    obtain ⟨u, -, e⟩ := (pt_mem_image isClosed_univ).1 (Set.mem_of_eq_of_mem (pt_point a _).symm (Set.mem_preimage.1 (Variety.Point.mem_of_isClosed (isClosed_graph f) h (a.map.pt_mono l))))
    obtain ⟨t, rfl, rfl⟩ := exists_pair_pt v u
    refine (pt_mem_image isClosed_univ).2 ⟨t, trivial, point_eq_pair.2 ⟨?_, ?_⟩⟩
    · rw [whiskerLeft_fst, lift_fst, point_id, t.pt_map, point]
    · rw [whiskerLeft_snd, lift_snd, ← e, ← pt_point, point, point, t.pt_map]
  obtain ⟨x, -, e, d⟩ := j.map.exists_dim_eq e.le
  obtain ⟨r, p, hr⟩ := over_pull γ j x
  obtain ⟨s, -, hs⟩ := over_pull γ i z
  rw [e] at p hr
  specialize hr ((H.pull (snd .. ≫ fst ..) (pullRight γ _ X y) - H.pull (snd .. ≫ snd ..) y) * H.pull (fst ..) w)
  have := (hs _).trans (mul_eq_zero_of_right _ ((mul_eq_zero.1 (hr.symm.trans (by simp [j]; simp only [← H.pull_pull, seg_pullRight, sub_self, zero_mul, map_zero]))).resolve_left (mod_cast (p.2 d.symm).ne')))
  simpa [i, sub_mul, sub_eq_zero, pull_apply] using this

theorem cycle_component (c : (obj X).var.Component) : c.1.dim = X.d ∧ γ.LimCl (fun _ => ClassSpace.ord R c.1.sheaf) (cycle γ c.1) := by
  have d : c.1.dim = X.d := ((obj X).e.smooth.2 _ c.2).trans (by simp [Blocks.dim])
  refine ⟨d, ?_⟩
  convert lead_cycle γ c.1 using 2 with i
  rw [d, Blocks.volAt, (obj X).vol]; simp [(γ.pos i).ne']

theorem chi_eq_sum (y : (super γ).H (obj X)) : y.chi = ∑ c : (obj X).var.Component, along γ c.1 y := by
  have : ∑ c : (obj X).var.Component, cycle γ c.1 = 1 := tendsto_nhds_unique (tendsto_finsetSum _ fun c _ => (cycle_component γ c).2)
    (by simpa only [← map_sum, (ClassSpace.idempotents_components (obj X).var R).complete] using! Germs.LimCl.one)
  simp only [along, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_sum, ← Finset.sum_mul, this, map_one, one_mul]

theorem exists_section {f : Morphism Y X} (s : Surjective f) : ∃ v, ∀ y, (toH γ v * pull γ f y).chi = y.chi := by
  suffices ∀ z, ∃ v, ∀ y, (toH γ v * pull γ f y).chi = along γ z y by
    choose v h using this
    exact ⟨∑ c : (obj X).var.Component, v c.1, fun y => by simp only [map_sum, Finset.sum_mul, h]; exact (chi_eq_sum γ y).symm⟩
  intro z
  obtain ⟨z, m, rfl, d⟩ := exists_lift (isClosed_graph f) (snd ..) (z := z) fun v _ => (s (image (𝟙 _) v)).elim fun y e =>
    (exists_images y (f y)).imp fun u h => by rw [← point_id, point_eq_image]; simp [mem_graph, h, e]
  obtain ⟨r, p, h⟩ := over_pull γ (snd ..) z
  refine ⟨(r : ℝ)⁻¹ • Λ.push (fst (obj Y) (obj X)).map (cycle γ z), fun y => ?_⟩
  have := over_graph γ (f := f) (𝟙 _) (z := z) (Set.mem_of_eq_of_mem (Variety.Map.pt_id ..) m) y 1
  rw [mul_one, mul_one, Category.id_comp, Category.id_comp, h] at this
  rw [map_smul, smul_mul_assoc, LinearMap.map_smul_of_tower, chi_push_mul, inv_smul_eq_iff₀ (mod_cast (p.2 d.symm).ne')]
  exact this.trans (by simp)

theorem pull_injective {f : Morphism Y X} (s : Surjective f) : Injective (pull γ f) := (injective_iff_map_eq_zero _).2 fun y z =>
  H.eq_zero fun x => (exists_section γ s).elim fun v h => by simp [← h, z]

end Arakelov.SubvarietyCycleClass

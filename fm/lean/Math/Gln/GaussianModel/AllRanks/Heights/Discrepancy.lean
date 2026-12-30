import Gln.GaussianModel.AllRanks.Heights.Size
import Gln.GaussianModel.AllRanks.Heights.Matrix
import Gln.GaussianModel.AllRanks.Heights.BoundedFamilies

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {L : Lin} [World L] {a b : Auto L} {X Y Z X' Y' : InvertibleMatrixClass L} {s t δ ε Λ : ℝ} {I β : Type*} {l : Filter I}

namespace InvertibleMatrixClass

def Size (X : InvertibleMatrixClass L) (s δ : ℝ) : Prop := HasSize X.graph s δ

def tilt (X : InvertibleMatrixClass L) (Λ : ℝ) : ℝ := tiltHt Λ X.graph

theorem size_matrixClass : (matrixClass a).Size s δ ↔ HasSize a.1.graph s δ := by obtain ⟨g, e⟩ := exists_perm a; rw [Size, ← e, hasSize_perm]

theorem tilt_matrixClass (a : Auto L) (Λ : ℝ) : (matrixClass a).tilt Λ = tiltHt Λ a.1.graph := by obtain ⟨g, e⟩ := exists_perm a; rw [tilt, ← e, tiltHt_perm]

theorem tilt_nonneg (X : InvertibleMatrixClass L) (p : 0 ≤ Λ) : 0 ≤ X.tilt Λ := tiltHt_nonneg p _

theorem exists_size (X : InvertibleMatrixClass L) (p : 0 < δ) : ∃ s, X.Size s δ := exists_hasSize _ p

theorem exists_tilt (X : InvertibleMatrixClass L) (p : 0 ≤ Λ) : ∃ s δ, X.Size s δ ∧ s + Λ * δ = X.tilt Λ :=
  have ⟨B, b, _, e⟩ := exists_tiltHt' p X.graph
  ⟨_, _, ⟨B, b, le_rfl, le_rfl⟩, e⟩

namespace Size

theorem mono (h : X.Size s δ) (le : s ≤ t) (le' : δ ≤ ε) : X.Size t ε := HasSize.mono h le le'

theorem tilt_le (h : X.Size s δ) (p : 0 ≤ Λ) : X.tilt Λ ≤ s + Λ * δ := HasSize.tiltHt_le h p

protected theorem one : (1 : InvertibleMatrixClass L).Size 0 0 := size_matrixClass.2 (.of_neutral (Auto.one_mem _))

theorem comp (h : (matrixClass a).Size s δ) (k : (matrixClass b).Size t ε) : (matrixClass (a * b)).Size (s + t) (δ + ε) := size_matrixClass.2 ((size_matrixClass.1 h).comp (size_matrixClass.1 k))

protected theorem mul (h : X.Size s δ) (k : Y.Size t ε) : (X * Y).Size (s + t) (δ + ε) := by
  obtain ⟨a, b, i, rfl, rfl⟩ := exists_pair X Y; exact matrixClass_mul_of_indep i ▸ h.comp k

protected theorem inv (h : X.Size s δ) : X⁻¹.Size s δ := size_matrixClass.2 (Auto.graph_inv X.rep ▸ HasSize.relSymm h)

protected theorem div (h : X.Size s δ) (k : Y.Size t ε) : (X / Y).Size (s + t) (δ + ε) := h.mul k.inv

protected theorem prod {A : Finset β} {X : β → InvertibleMatrixClass L} {s δ : β → ℝ} (h : ∀ a ∈ A, (X a).Size (s a) (δ a)) :
    (∏ a ∈ A, X a).Size (∑ a ∈ A, s a) (∑ a ∈ A, δ a) := by
  induction A using Finset.cons_induction with
  | empty => exact .one
  | cons a A _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons, Finset.sum_cons] using h.1.mul (ih h.2)

protected theorem pow (h : X.Size s δ) (m : ℕ) : (X ^ m).Size (m * s) (m * δ) := by simpa using Size.prod (A := .range m) fun _ _ => h

theorem comp_mul (h : (matrixClass a * X).Size s δ) (k : (matrixClass b * Y).Size t ε) : (matrixClass (a * b) * (X * Y)).Size (s + t) (δ + ε) := by
  obtain ⟨x, i, j, rfl⟩ := X.exists_indep a b
  obtain ⟨S, c, oa, ob, ox⟩ := Site.exists_large ((eventually_on a.1.graph).and ((eventually_on b.1.graph).and (eventually_on x.1.graph)))
  obtain ⟨y, o, rfl⟩ := Y.exists_off c
  rw [← matrixClass_mul_of_indep i] at h; rw [← matrixClass_mul_of_indep ⟨S, ob, o⟩] at k
  rw [← mul_assoc, ← matrixClass_mul_of_indep (Auto.indep_mul i j), ← matrixClass_mul_of_indep ⟨S, Auto.mul_mem (Auto.mul_mem oa ob) ox, o⟩, mul_assoc a b, Auto.commute j]
  simpa only [mul_assoc] using h.comp k

protected theorem trans (h : (X / Y).Size s δ) (k : (Y / Z).Size t ε) : (X / Z).Size (s + t) (δ + ε) := by
  obtain ⟨b, rfl⟩ := Y.exists_rep
  rw [div_eq_inv_mul, ← matrixClass_inv] at h
  simpa [div_eq_mul_inv] using h.comp_mul k

theorem move (h : (matrixClass a * X).Size s δ) (d : dist a.1.graph b.1.graph ≤ ε) : (matrixClass b * X).Size s (δ + ε) := by
  obtain ⟨x, i, j, rfl⟩ := X.exists_indep a b
  rw [← matrixClass_mul_of_indep i, size_matrixClass] at h; rw [← matrixClass_mul_of_indep j, size_matrixClass]
  refine h.move (le_trans ?_ d)
  rw [Lin.Map.dist_graph, Lin.Map.dist_graph, Units.val_mul, Units.val_mul, ← sub_mul, Lin.Map.mul_eq_comp]
  simp only [Lin.Map.range, Lin.Map.image_comp]
  gcongr; exact le_top

end Size

variable (L) in
def sizes : Sizes (InvertibleMatrixClass L) where
  Has := Size
  size_nonneg := HasSize.size_nonneg
  error_nonneg := HasSize.error_nonneg
  mono := Size.mono
  one := .one
  mul h k := (h.mul k).mono (by linarith [mul_nonneg h.size_nonneg k.error_nonneg, mul_nonneg k.size_nonneg h.error_nonneg])
    (by linarith [mul_nonneg h.error_nonneg k.error_nonneg])

@[simp] theorem sizes_apply : sizes L X s δ ↔ X.Size s δ := .rfl

instance : (sizes L).Cancels := ⟨Size.mul, Size.inv, Size.trans⟩

theorem tilt_le_add (p : 0 ≤ Λ) (h : ∀ {s δ t ε}, X.Size s δ → Y.Size t ε → Z.Size (s + t) (δ + ε)) : Z.tilt Λ ≤ X.tilt Λ + Y.tilt Λ := by
  obtain ⟨s, δ, x, e⟩ := X.exists_tilt p
  obtain ⟨t, ε, y, f⟩ := Y.exists_tilt p
  linarith [(h x y).tilt_le p]

theorem tilt_mul_le (p : 0 ≤ Λ) (X Y : InvertibleMatrixClass L) : (X * Y).tilt Λ ≤ X.tilt Λ + Y.tilt Λ := tilt_le_add p Size.mul

theorem tilt_inv (p : 0 ≤ Λ) (X : InvertibleMatrixClass L) : X⁻¹.tilt Λ = X.tilt Λ := by
  have key (X : InvertibleMatrixClass L) : X⁻¹.tilt Λ ≤ X.tilt Λ := have ⟨_, _, x, e⟩ := X.exists_tilt p; e ▸ x.inv.tilt_le p
  exact (key X).antisymm (by simpa using key X⁻¹)

theorem tilt_one (p : 0 ≤ Λ) : (1 : InvertibleMatrixClass L).tilt Λ = 0 := (tilt_nonneg _ p).antisymm' (by simpa using (Size.one (L := L)).tilt_le p)

end InvertibleMatrixClass

def disc (X Y : InvertibleMatrixClass L) : ℝ := (X / Y).tilt 1

@[simp] theorem disc_nonneg (X Y : InvertibleMatrixClass L) : 0 ≤ disc X Y := InvertibleMatrixClass.tilt_nonneg _ zero_le_one

theorem InvertibleMatrixClass.Size.disc_le (h : (X / Y).Size s δ) : disc X Y ≤ s + δ := by simpa [disc] using h.tilt_le zero_le_one

theorem InvertibleMatrixClass.Size.disc_one_le (h : X.Size s δ) : disc X 1 ≤ s + δ := disc_le (by simpa)

theorem size_of_disc (h : disc X Y ≤ ε) : (X / Y).Size ε ε := by simpa [InvertibleMatrixClass.Size] using hasSize_tiltHt one_pos h

theorem disc_le_one (X Y : InvertibleMatrixClass L) : disc X Y ≤ 1 :=
  (tiltHt_le_dist zero_le_one Neutral.bot _).trans (by simp [dist_of_le, InvertibleMatrixClass.graph, rk_bot])

theorem disc_comm (X Y : InvertibleMatrixClass L) : disc X Y = disc Y X := by rw [disc, ← InvertibleMatrixClass.tilt_inv zero_le_one, inv_div, disc]

theorem disc_triangle (X Y Z : InvertibleMatrixClass L) : disc X Z ≤ disc X Y + disc Y Z := InvertibleMatrixClass.tilt_le_add zero_le_one InvertibleMatrixClass.Size.trans

@[simp] theorem disc_one : disc (1 : InvertibleMatrixClass L) 1 = 0 := by simpa [disc] using InvertibleMatrixClass.tilt_one (L := L) zero_le_one

@[simp] theorem disc_inv (X Y : InvertibleMatrixClass L) : disc X⁻¹ Y⁻¹ = disc X Y := by rw [disc, inv_div_inv, ← disc, disc_comm]

theorem disc_mul (X Y X' Y' : InvertibleMatrixClass L) : disc (X * X') (Y * Y') ≤ disc X Y + disc X' Y' := by
  rw [disc, mul_div_mul_comm]; exact InvertibleMatrixClass.tilt_mul_le zero_le_one ..

theorem disc_div (X Y X' Y' : InvertibleMatrixClass L) : disc (X / X') (Y / Y') ≤ disc X Y + disc X' Y' := by simpa [div_eq_mul_inv] using disc_mul X Y X'⁻¹ Y'⁻¹

theorem disc_prod (A : Finset β) (X Y : β → InvertibleMatrixClass L) : disc (∏ a ∈ A, X a) (∏ a ∈ A, Y a) ≤ ∑ a ∈ A, disc (X a) (Y a) := by
  induction A using Finset.cons_induction with
  | empty => simp
  | cons a A _ ih => rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]; exact (disc_mul ..).trans (by gcongr)

theorem disc_pow (X Y : InvertibleMatrixClass L) (m : ℕ) : disc (X ^ m) (Y ^ m) ≤ m * disc X Y := by simpa using disc_prod (.range m) (fun _ => X) fun _ => Y

theorem disc_comp (a b : Auto L) (X Y : InvertibleMatrixClass L) : disc (matrixClass (a * b)) (X * Y) ≤ disc (matrixClass a) X + disc (matrixClass b) Y := by
  simp only [disc, div_eq_mul_inv, mul_inv]; exact InvertibleMatrixClass.tilt_le_add zero_le_one InvertibleMatrixClass.Size.comp_mul

theorem disc_move (a b : Auto L) (X : InvertibleMatrixClass L) : disc (matrixClass b) X ≤ disc (matrixClass a) X + dist a.1.graph b.1.graph := by
  obtain ⟨s, δ, h, e⟩ := (matrixClass a / X).exists_tilt zero_le_one
  have : disc (matrixClass b) X ≤ _ := InvertibleMatrixClass.Size.disc_le (h.move le_rfl)
  rw [← disc] at e; linarith

theorem InvertibleMatrixClass.Size.of_disc (h : Y.Size s δ) (d : disc X Y ≤ ε) : X.Size (s + ε) (δ + ε) := by
  rw [add_comm s, add_comm δ, ← div_one X]; exact (size_of_disc d).trans (by rwa [div_one])

theorem agree_iff {X Y : I → InvertibleMatrixClass L} : (InvertibleMatrixClass.sizes L).Agree l X Y ↔ Tendsto (fun i => disc (X i) (Y i)) l (𝓝 0) := by
  refine ⟨fun h => tendsto_order.2 ⟨fun a p => .of_forall fun _ => p.trans_le (by simp), fun ε p => ?_⟩,
    fun h ε p => (h.eventually_le_const p).mono fun _ => size_of_disc⟩
  filter_upwards [h (ε / 3) (by positivity)] with i h
  linarith [InvertibleMatrixClass.Size.disc_le h]

def relDisc (G : L.Sub (Unit ⊕ Unit)) (Y : InvertibleMatrixClass L) : ℝ := ⨅ a : Auto L, dist a.1.graph G + disc (matrixClass a) Y

variable (G H : L.Sub (Unit ⊕ Unit))

theorem relDisc_le (a : Auto L) (Y : InvertibleMatrixClass L) : relDisc G Y ≤ dist a.1.graph G + disc (matrixClass a) Y :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg dist_nonneg (disc_nonneg ..)⟩ a

@[simp] theorem relDisc_nonneg (Y : InvertibleMatrixClass L) : 0 ≤ relDisc G Y := le_ciInf fun _ => add_nonneg dist_nonneg (disc_nonneg ..)

theorem exists_relDisc_lt {G} (h : relDisc G Y < ε) : ∃ a : Auto L, dist a.1.graph G + disc (matrixClass a) Y < ε := exists_lt_of_ciInf_lt h

@[simp] theorem relDisc_graph (a : Auto L) (Y : InvertibleMatrixClass L) : relDisc a.1.graph Y = disc (matrixClass a) Y :=
  le_antisymm (by simpa using relDisc_le a.1.graph a Y) (le_ciInf fun b => by linarith [disc_move b a Y])

theorem relDisc_move (Y : InvertibleMatrixClass L) : relDisc G Y ≤ relDisc H Y + dist G H := sub_le_iff_le_add.1 <|
  le_ciInf fun a => by linarith [relDisc_le G a Y, dist_triangle_right a.1.graph G H]

theorem relDisc_triangle (Y Z : InvertibleMatrixClass L) : relDisc G Z ≤ relDisc G Y + disc Y Z := sub_le_iff_le_add.1 <|
  le_ciInf fun a => by linarith [relDisc_le G a Z, disc_triangle (matrixClass a) Y Z]

theorem dist_relComp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Ω : Lin} [Ranked Ω] (S S' : Ω.Sub (κ ⊕ μ)) (R R' : Ω.Sub (ι ⊕ κ)) :
    dist (S.relComp R) (S'.relComp R') ≤ dist S S' + dist R R' :=
  (dist_map_le ..).trans ((dist_inf_inf ..).trans ((add_le_add (dist_comap_le ..) ((dist_comap_le ..).trans (dist_comap_le ..))).trans_eq (add_comm ..)))

theorem relDisc_comp (X Y : InvertibleMatrixClass L) : relDisc (G.relComp H) (X * Y) ≤ relDisc G X + relDisc H Y := le_ciInf_add_ciInf fun a b => by
  linarith [Auto.graph_mul a b ▸ relDisc_le (G.relComp H) (a * b) (X * Y), disc_comp a b X Y, dist_relComp a.1.graph G b.1.graph H]

theorem relDisc_symm (Y : InvertibleMatrixClass L) : relDisc G.relSymm Y⁻¹ = relDisc G Y := by
  have key (G : L.Sub (Unit ⊕ Unit)) Y : relDisc G.relSymm Y⁻¹ ≤ relDisc G Y :=
    le_ciInf fun a => (relDisc_le _ a⁻¹ _).trans (by rw [Auto.graph_inv, matrixClass_inv, disc_inv]; gcongr; exact dist_comap_le ..)
  exact (key G Y).antisymm (by simpa using key G.relSymm Y⁻¹)

@[fun_prop] theorem continuous_relDisc (Y : InvertibleMatrixClass L) : Continuous (relDisc · Y) := (LipschitzWith.of_le_add fun G H => relDisc_move G H Y).continuous

@[simp] theorem relDisc_perm (g) (Y : InvertibleMatrixClass L) : relDisc (perm g G) Y = relDisc G Y := by
  have key g G : relDisc (perm g G) Y ≤ relDisc G Y :=
    le_ciInf fun a => (relDisc_le _ (Auto.copy g a) Y).trans (by rw [Auto.graph_copy, Emb.dist_eq, matrixClass_copy])
  exact (key g G).antisymm (by simpa using key g⁻¹ (perm g G))

end Grand

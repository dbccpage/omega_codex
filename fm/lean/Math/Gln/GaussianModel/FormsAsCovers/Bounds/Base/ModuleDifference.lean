import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.RankDependence
import Gln.GaussianModel.FormsAsCovers.Sheaf.RationalSheaves

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Bound.Base
open CategoryTheory Limits RamanujanBound Hall Flat
open scoped Freyd

attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

theorem exists_pair {P : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] (A : Formula P) : ∃ (X Y Z : P) (f : X ⟶ Y) (g : Y ⟶ Z),
    ∀ [SemiLength (Formula P)], len A + len (kernel ((Formula.of P).map (f ≫ g))) = len (kernel ((Formula.of P).map f)) + len (kernel ((Formula.of P).map g)) := by
  let X : Freyd (Freyd.Ker P) := A
  let G : Freyd.Ker P ⥤ Formula P := Freyd.of _
  let i (K : Freyd.Ker P) : G.obj K ⟶ (Formula.of P).obj K.unop.G.unop := G.map K.unop.π.op
  have ker (K : Freyd.Ker P) : ∃ e : G.obj K ≅ kernel ((Formula.of P).map K.unop.rel.unop), e.hom ≫ kernel.ι _ = i K :=
    ⟨(isLimitForkMapOfIsLimit' (Freyd.of (Freyd.Ker P)) _ (CokernelCofork.IsColimit.ofπOp _ _ K.unop.isColimitπ)).conePointUniqueUpToIso (limit.isLimit _),
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero⟩
  obtain ⟨u, comm⟩ : ∃ u, G.map X.rel ≫ i _ = i _ ≫ (Formula.of P).map u := by
    obtain ⟨g, h, e⟩ := Freyd.exists_homMk X.rel.unop
    refine ⟨g.unop, (G.map_comp ..).symm.trans (Eq.trans (congrArg G.map (Quiver.Hom.unop_inj ?_)) (G.map_comp _ ((Freyd.of Pᵒᵖ).map g).op))⟩
    simp only [unop_comp, Quiver.Hom.unop_op]
    rw [← e]
    exact (Freyd.homMk_comp ..).trans (Eq.trans (by congr 1; exact (Category.id_comp g).trans (Category.comp_id g).symm) (Freyd.homMk_comp ..).symm)
  obtain ⟨⟨e₀, c₀⟩, e₁, c₁⟩ := And.intro (ker X.G) (ker X.R)
  rw [← c₀, ← c₁] at comm
  refine ⟨_, _, _, biprod.lift u X.R.unop.rel.unop, biprod.map X.G.unop.rel.unop (𝟙 _), ?_⟩
  intro _
  have a : len (G.obj X.G) = rank (G.map X.rel) + len A :=
    (len_of_exact (C := Formula P) X.exact_π).trans (congrArg _ (@rank_of_epi (Formula P) _ _ _ _ _ X.π (inferInstanceAs (Epi X.π))))
  have b := congrArg rank comm
  have c := congrArg rank (comm =≫ (Formula.of P).map X.G.unop.rel.unop)
  simp only [Category.assoc, kernel.condition, comp_zero, rank_zero] at b c
  have := e₁.isIso_hom.epi_of_iso
  have := e₀.isIso_hom.mono_of_iso
  rw [@rank_epi_comp _ _ _ _ _ _ _ e₁.hom ‹_›] at b c
  rw [← Category.assoc, @rank_comp_mono _ _ _ _ _ _ _ _ (kernel.ι _) equalizer.ι_mono, @rank_comp_mono _ _ _ _ _ _ _ _ e₀.hom ‹_›] at b
  replace b := b.trans (rank_subformula (Formula.of P) u _)
  rw [← Functor.map_comp] at c
  replace c := c.trans (rank_subformula (Formula.of P) _ _)
  have d {U V : P} (f : U ⟶ V) (W : P) : len (kernel ((Formula.of P).map (biprod.map f (𝟙 W)))) = len (kernel ((Formula.of P).map f)) := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (Formula.of P)
    have r := rank_congr (f := (Formula.of P).map (biprod.map f (𝟙 W))) (g := biprod.map ((Formula.of P).map f) (𝟙 _)) ((Formula.of P).mapBiprod ..)
      ((Formula.of P).mapBiprod ..) (by ext <;> simp [← Functor.map_comp])
    simp [len_kernel, r, len_congr ((Formula.of P).mapBiprod U W)]
  rw [d, ← len_congr e₀, len_kernel, len_kernel,
    show biprod.lift u X.R.unop.rel.unop ≫ biprod.map X.G.unop.rel.unop (𝟙 _) = biprod.lift (u ≫ X.G.unop.rel.unop) X.R.unop.rel.unop by ext <;> simp]
  linarith

variable {Λ : Type} [Ring Λ] {V : Values}

def gap (v : Λ → ℝ) (a m c : Λ) : ℝ := v (a * m) + v (m * c) - v (a * m * c) - v m

theorem exists_gap (s : HasSpectators Λ) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (f : Matrix κ ι Λ) (g : Matrix μ κ Λ) :
    ∃ (n : ℕ) (a m c : Λ), ∀ {V} (W : Flat.Mod Λ V),
      len (⨁ fun _ : κ => W.toAct.X) + rank (mat W.toAct.ρ (g * f)) - rank (mat W.toAct.ρ f) - rank (mat W.toAct.ρ g) = n * gap W.corank a m c := by
  classical
  obtain ⟨e, mul, sum, c⟩ := s (Option (ι ⊕ κ ⊕ μ)) (Sum.elim (Function.uncurry f) (Function.uncurry g))
  let z {α β : Type} [Fintype α] [Fintype β] (s : α ↪ _) (t : β ↪ _) (b : Matrix β α Λ) := ∑ i, ∑ j, e (t j) (s i) * b j i
  let Good {α β : Type} (b : Matrix β α Λ) := ∀ k l j i, b j i * e k l = e k l * b j i
  have cf : Good f := fun k l j i => c k l (.inl (j, i))
  have cg : Good g := fun k l j i => c k l (.inr (j, i))
  have c1 : Good (1 : Matrix κ κ Λ) := fun k l j i => by simp [Matrix.one_apply]
  have cgf : Good (g * f) := fun k l j i => Commute.sum_left _ _ _ fun x _ => Commute.mul_left (cg ..) (cf ..)
  have m (i j k l) (x : Λ) : e i j * (e k l * x) = if j = k then e i l * x else 0 := by simp [← mul_assoc, mul]
  have comp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (s t u) {a : Matrix γ β Λ} (h : Good a) (b : Matrix β α Λ) :
      z t u a * z s t b = z s u (a * b) := by
    have k (k l j i x) : a j i * (e k l * x) = e k l * (a j i * x) := Commute.left_comm (h k l j i) x
    simp [z, Finset.mul_sum, Finset.sum_mul, mul_assoc, k, m, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  let p : ι ↪ Option (ι ⊕ κ ⊕ μ) := .trans .inl .some
  let q : κ ↪ Option (ι ⊕ κ ⊕ μ) := .trans (.trans .inl .inr) .some
  let r : μ ↪ Option (ι ⊕ κ ⊕ μ) := .trans (.trans .inr .inr) .some
  refine ⟨Fintype.card (Option (ι ⊕ κ ⊕ μ)), z q r g, z q q 1, z p q f, fun W => ?_⟩
  have rk {α β : Type} [Fintype α] [Fintype β] (s t) {b : Matrix β α Λ} (h : Good b) :
      rank (mat W.toAct.ρ b) = Fintype.card (Option (ι ⊕ κ ⊕ μ)) * W.dim (W.im (z s t b)) := by rw [rank_mat_eq _ mul sum s t b h, Flat.Mod.rank_toAct]
  rw [← rank_id, show 𝟙 _ = mat W.toAct.ρ (1 : Matrix κ κ Λ) from biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
    by_cases h : i = j <;> simp [mat, h, Ne.symm], rk q q c1, rk p q cf, rk q r cg, rk p r cgf, gap, comp _ _ _ cg, Matrix.mul_one, comp _ _ _ cg, comp _ _ _ c1, Matrix.one_mul]
  simp only [Flat.Mod.corank]; ring

def matrices (W : Flat.Mod Λ V) : Mat_ (SingleObj Λ) ⥤ (BigLength.finite V.R).FullSubcategory :=
  let F : SingleObj Λ ⥤ _ := ⟨fun _ => W.toAct.X, act W.toAct.ρ, fun _ => act_one _, fun a b => (act_comp _ b a).symm⟩
  have : F.Additive := ⟨map_add (act W.toAct.ρ) _ _⟩
  Freyd.matLift F

theorem matrices_map (W : Flat.Mod Λ V) {X Y} (f : X ⟶ Y) : (matrices W).map f = mat W.toAct.ρ (.of fun j i => f i j) := rfl

instance (W : Flat.Mod Λ V) : (matrices W).Additive :=
  ⟨fun {_ _ _ _} => biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [matrices_map, mat]; try exact map_add ..⟩

def size (W : Flat.Mod Λ V) (A : Formula (Mat_ (SingleObj Λ))) : ℝ := len ((Formula.lift (matrices W)).obj A)

theorem exists_size (s : HasSpectators Λ) (A) : ∃ (n : ℕ) (a m c : Λ), ∀ {V} (W : Flat.Mod Λ V), size W A = n * gap W.corank a m c := by
  obtain ⟨X, Y, Z, f, g, e⟩ := exists_pair A
  obtain ⟨n, a, m, c, h⟩ := exists_gap s (.of fun j i => f i j) (.of fun j i => g i j)
  refine ⟨n, a, m, c, fun W => ?_⟩
  replace e : size W A + size W _ = size W _ + size W _ := @e ⟨size W, fun _ => len_nonneg _, Sheaf.isAdditive_lift _⟩
  simp only [size, Sheaf.len_lift_kernel] at e
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id, rank_id] at e
  rw [← h, mat_mul, ← matrices_map, ← matrices_map, size]
  change _ = len ((matrices W).obj Y) + _ - _ - _
  linarith

theorem _root_.FormsAsCovers.Bound.Flat.Band.IsGeneric.le {𝔹 : Band Λ} {b v} (h : 𝔹.IsGeneric b v) (f g : (ℕ → Λ → ℝ) → ℝ)
    (k : ∀ ⦃V⦄ (W : Flat.Mod Λ V), 𝔹.Depth b W → f (𝔹.weight W) ≤ g (𝔹.weight W)) (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) :
    f v ≤ g v := closure_minimal (by rintro _ ⟨_, W, d, rfl⟩; exact k W d) (isClosed_le c c') h.mem

theorem _root_.FormsAsCovers.Bound.Flat.Band.IsGeneric.eq {𝔹 : Band Λ} {b v} (h : 𝔹.IsGeneric b v) (f g : (ℕ → Λ → ℝ) → ℝ)
    (k : ∀ ⦃V⦄ (W : Flat.Mod Λ V), 𝔹.Depth b W → f (𝔹.weight W) = g (𝔹.weight W)) (c : Continuous f := by fun_prop) (c' : Continuous g := by fun_prop) :
    f v = g v := (h.le f g (fun _ W d => (k W d).le) c c').antisymm (h.le g f (fun _ W d => (k W d).ge) c' c)

theorem exists_sub [Algebra ℚ Λ] (sp : HasSpectators Λ) {𝔹 : Band Λ} {b v w} {s t : ℝ} (p : 𝔹.IsGeneric b v) (q : 𝔹.IsGeneric b w)
    (le : ∀ a m c, s * gap (v b) a m c ≤ t * gap (w b) a m c) : ∃ (V : Values) (W : Flat.Mod Λ V), W.act (𝔹.y ^ b) = 0 ∧ 𝔹.weight W = t • w - s • v := by
  choose n a m c e using exists_size sp
  let ν (v : ℕ → Λ → ℝ) (A) := n A * gap (v b) (a A) (m A) (c A)
  have cont (A) : Continuous (ν · A) := by simp only [ν, gap]; fun_prop
  have val {V} {W : Flat.Mod Λ V} (d : 𝔹.Depth b W) (A) : ν (𝔹.weight W) A = size W A := by simp only [ν, d.weight_eq, e]
  have add {v} (p : 𝔹.IsGeneric b v) : IsAdditive (ν v) := fun S x =>
    p.eq (ν · _) (fun v => ν v _ + ν v _) (fun _ W d => by simp only [val d]; exact Sheaf.isAdditive_lift _ S x) (cont _) ((cont _).add (cont _))
  let : SemiLength (Formula (Mat_ (SingleObj Λ))) := ⟨fun A => t * ν w A + -s * ν v A,
    fun A => by simp only [ν]; linarith [mul_le_mul_of_nonneg_left (le (a A) (m A) (c A)) (n A).cast_nonneg], ((add q).const_mul t).add ((add p).const_mul _)⟩
  let : Linear ℚ (Mat_ (SingleObj Λ)) :=
    { homModule M N := (inferInstance : Module ℚ (M.ι → N.ι → Λ))
      smul_comp _ _ _ k (f : _ → _ → Λ) (g : _ → _ → Λ) := funext₂ fun i l => show ∑ j, g j l * k • f i j = k • ∑ j, g j l * f i j by simp [Finset.smul_sum]
      comp_smul _ _ _ (f : _ → _ → Λ) k (g : _ → _ → Λ) := funext₂ fun i l => show ∑ j, k • g j l * f i j = k • ∑ j, g j l * f i j by simp [Finset.smul_sum] }
  let E := Mat_.embedding (SingleObj Λ)
  let ρ : Λ →+* End (E.obj (SingleObj.star Λ)) := .mk' ((E.mapEnd _).comp (SingleObj.toEnd Λ).toMonoidHom) fun _ _ => E.map_add
  let ρ' : Λ →+* End ((Formula.of _).obj (E.obj (SingleObj.star Λ))) := (RingHom.mk' ((Formula.of _).mapEnd _) fun _ _ => (Formula.of _).map_add).comp ρ
  obtain ⟨V, W, rk, zero, -⟩ := Act.exists_modules_rank_act_and_short fun _ : Unit => ⟨_, ρ'⟩
  have ker {v} (p : 𝔹.IsGeneric b v) (x) : ν v (kernel ((Formula.of _).map (ρ x).asHom)) = v b x := p.eq (ν · _) (· b x) (c := cont _) fun _ W d => by
    have r (x) : rank ((matrices W).map (ρ x).asHom) = W.dim (W.im x) := by
      rw [show (matrices W).map (ρ x).asHom = biproduct.map fun _ : PUnit => act W.toAct.ρ x from
        biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
          obtain rfl : i = j := rfl
          simp [matrices_map, mat]; exact ((_ ≫= biproduct.ι_π_self (fun _ : PUnit.{1} => W.toAct.X) i).trans (Category.comp_id _)).symm]
      exact (by simp [Flat.Mod.rank_toAct] : rank (biproduct.map fun _ : PUnit.{1} => act W.toAct.ρ x) = W.dim (W.im x))
    rw [val d, size, Sheaf.len_lift_kernel, show 𝟙 _ = (ρ 1).asHom from ρ.map_one.symm, r, r, d.weight_eq]; simp [Flat.Mod.corank]
  have cork (x) : (W ()).corank x = t * w b x - s * v b x := by
    have k : t * ν w _ + -s * ν v _ = _ := len_kernel ((Formula.of _).map (ρ x).asHom)
    have one := rk () 1
    rw [act_one, rank_id, Flat.Mod.im_one, Flat.Mod.dim_top] at one
    rw [ker p, ker q] at k
    rw [Flat.Mod.corank, one, ← Flat.Mod.im, rk]; exact k.symm.trans (by ring)
  have dim {V} (W : Flat.Mod Λ V) (x) : W.dim (W.im x) = W.corank 0 - W.corank x := by rw [W.corank_zero, Flat.Mod.corank]; ring
  refine ⟨V, W (), zero _ _ ?_, funext₂ fun k x => ?_⟩
  · have z {v} (p : 𝔹.IsGeneric b v) := p.eq (· b (𝔹.y ^ b)) (· b 0) fun _ W d => by simp only [d.weight_eq, W.corank_of_zero d.zero, W.corank_zero]
    rw [← rk, dim, cork, cork, z p, z q, sub_self]
  · obtain ⟨z, top⟩ := Flat.Mod.exists_top_eq sp (𝔹.y ^ k) x
    replace top {V} (W : Flat.Mod Λ V) : 𝔹.weight W k x = 2 * W.corank z - W.corank 0 := (top W).trans (by rw [dim, dim, W.corank_one]; ring)
    have h {v} (p : 𝔹.IsGeneric b v) := p.eq (· k x) (fun v => 2 * v b z - v b 0) fun _ W d => by simp only [top, d.weight_eq]
    simp only [top, cork, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h p, h q]; ring

end FormsAsCovers.Bound.Base

import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Types
import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.RankDependence

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat CategoryTheory Limits RamanujanBound Hall
open scoped ModuleCat.Algebra

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G Λ ι κ I : Type} [Ring Λ] [Fintype ι] [Fintype κ] {V V' : Values} {D : Type*} [Category D] [Abelian D] [SemiLength D] {X P Q : D}

def typeOf (ω : G → End X) (p : System G) : ℝ := rank (solved (FreeRing.lift ω) p.a (.of p.b))

open Classical in
variable (ι X P) in
structure Copies where
  inj : ι → (X ⟶ P)
  proj : ι → (P ⟶ X)
  eq (i j) : inj i ≫ proj j = if i = j then 𝟙 X else 0

theorem Copies.rank_mat (p : Copies ι X P) (q : Copies κ X Q) (ρ : Λ →+* End X) (b : Matrix κ ι Λ) :
    rank (mat ρ b) = rank (∑ k, ∑ i, p.proj i ≫ act ρ (b k i) ≫ q.inj k) := by
  have le {A B C E : D} (f : A ⟶ B) {g : B ⟶ C} (h : C ⟶ E) {k} (e : k = f ≫ g ≫ h) : rank k ≤ rank g := e ▸ (rank_comp_le_right ..).trans (rank_comp_le_left ..)
  refine le_antisymm (le (biproduct.desc p.inj) (biproduct.lift q.proj) ?_) (le (biproduct.lift p.proj) (biproduct.desc q.inj) ?_)
  · classical
    ext k i
    simp only [mat, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.matrix_π, biproduct.ι_desc]
    simp [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% p.eq, q.eq, ite_comp, comp_ite]
  · simp only [mat, biproduct.lift_matrix_assoc, biproduct.lift_desc, Preadditive.sum_comp, Category.assoc]

theorem rank_hom (W W' : Mod ℤ V) (f : W.toAct.X ⟶ W'.toAct.X) : rank f = W'.dim f.hom.hom.range := BigLength.rank_eq _

theorem rank_sum (W W' : Mod ℤ V) (f : κ → ι → (W.toAct.X ⟶ W'.toAct.X)) : rank (∑ k, ∑ i, f k i) = W'.dim (∑ k, ∑ i, (f k i).hom.hom).range := by
  let φ : (W.toAct.X ⟶ W'.toAct.X) →+ W.M →ₗ[V.R] W'.M := .mk' (·.hom.hom) fun _ _ => rfl
  refine (rank_hom W W' _).trans (congrArg (fun f : W.M →ₗ[V.R] W'.M => W'.dim f.range) (?_ : φ _ = ∑ k, ∑ i, φ _))
  simp only [map_sum]

theorem typeOf_map {E : Type*} [Category E] [Abelian E] [SemiLength E] (F : D ⥤ E) [F.Additive] {c : ℝ} (h : ∀ ⦃X Y⦄ (f : X ⟶ Y), rank (F.map f) = c * rank f)
    (ω : G → End X) : typeOf (X := F.obj X) (fun g => F.map (ω g)) = c • typeOf ω := by
  classical
  let p (ι : Type) [Fintype ι] : Copies ι X (⨁ fun _ : ι => X) := ⟨biproduct.ι fun _ => X, biproduct.π fun _ => X, fun _ _ => by simp [biproduct.ι_π]⟩
  let q (ι : Type) [Fintype ι] : Copies ι (F.obj X) _ := ⟨(F.map <| (p ι).inj ·), (F.map <| (p ι).proj ·), fun _ _ => by rw [← F.map_comp, (p ι).eq]; split_ifs <;> simp⟩
  have e : FreeRing.lift (R := End (F.obj X)) (fun g => F.map (ω g)) = mapAction (FreeRing.lift ω) F :=
    FreeRing.hom_ext fun g => (FreeRing.lift_of ..).trans (congrArg F.map (FreeRing.lift_of ω g).symm)
  ext f
  simp only [typeOf, rank_solved, Pi.smul_apply, smul_eq_mul, mul_sub, (p _).rank_mat (p _), (q _).rank_mat (q _), ← h, e, F.map_sum, F.map_comp, act_mapAction]
  rfl

theorem finite_power (W : Mod ℤ V) (ι : Type) [Fintype ι] : moduleLength V.R (ι → W.M) ≠ ⊤ :=
  ((BigLength.finite V.R).prop_of_iso ((BigLength.finite V.R).ι.mapBiproduct (fun _ : ι => W.toAct.X) ≪≫ ModuleCat.biproductIsoPi _) (⨁ fun _ : ι => W.toAct.X).2).ne

abbrev power (W : Mod ℤ V) (ι : Type) [Fintype ι] : Mod ℤ V := ⟨ι → W.M, finite_power W ι, Int.castRingHom _⟩

theorem Ops.type_eq (X : Ops G V) (p : System G) : X.type p = rank (Hall.solved X.tuple.X.toAct.ρ p.a (.of p.b)) := by
  classical
  let W := power X.space
  let c (ι : Type) [Fintype ι] : Copies ι X.tuple.X.toAct.X (W ι).toAct.X :=
    ⟨fun i => ObjectProperty.homMk (ModuleCat.ofHom (.single V.R (fun _ => X.M) i)), fun i => ObjectProperty.homMk (ModuleCat.ofHom (.proj (φ := fun _ => X.M) i)), fun i j => by
      split_ifs with e <;> ext v
      exacts [e ▸ Pi.single_eq_same (M := fun _ => X.M) i v, Pi.single_eq_of_ne' (M := fun _ => X.M) e v]⟩
  have rk {κ : Type} [Fintype κ] (b : κ → p.ι → FreeRing G) : rank (mat X.tuple.X.toAct.ρ (.of b)) = (W p.ι).len - (W p.ι).dim (⨅ k, (X.row (b k)).ker) := by
    have := (W p.ι).module_length_map (.pi fun k => X.row (b k)) ⊤
    rw [Submodule.map_top, top_inf_eq, LinearMap.ker_pi, Mod.dim_top] at this
    rw [(c _).rank_mat (c _), ← this]
    refine (rank_sum (W p.ι) (W κ) _).trans (congrArg (fun f : (p.ι → X.M) →ₗ[V.R] κ → X.M => (moduleLength V.R f.range).toReal) ?_)
    change ∑ k, ∑ i, LinearMap.single V.R (fun _ => X.M) k ∘ₗ X.act (b k i) ∘ₗ .proj (φ := fun _ => X.M) i = _
    exact LinearMap.ext fun v => funext fun k => by simp [row, Pi.single_apply]
  rw [rank_solved, rk, rk, type, solved, Mod.dim_map (A := W p.ι), iInf_option, inf_comm]
  simp

variable (V) in
structure ModuleRealisation (X : I → D) where
  obj : I → Mod ℤ V
  Rel ⦃i j : I⦄ : (X i ⟶ X j) → ((obj i).M →ₗ[V.R] (obj j).M) → Prop
  id (i) : Rel (𝟙 (X i)) 1
  comp {i j k} {f : X i ⟶ X j} {g : X j ⟶ X k} {u v} : Rel f u → Rel g v → Rel (f ≫ g) (v ∘ₗ u)
  sub {i j} {f g : X i ⟶ X j} {u v} : Rel f u → Rel g v → Rel (f - g) (u - v)
  zero (i j) : Rel (0 : X i ⟶ X j) 0
  rank {i j} {f : X i ⟶ X j} {u} : Rel f u → (obj j).dim u.range = rank f

namespace ModuleRealisation

variable {X : I → D} (h : ModuleRealisation V X) {i j : I}

theorem add {f g : X i ⟶ X j} {u v} (a : h.Rel f u) (b : h.Rel g v) : h.Rel (f + g) (u + v) := by simpa using h.sub a (h.sub (h.zero i j) b)

theorem sum {f : ι → (X i ⟶ X j)} {u : ι → _} (a : ∀ k, h.Rel (f k) (u k)) : h.Rel (∑ k, f k) (∑ k, u k) :=
  Finset.sum_hom_rel (h.zero i j) fun _ _ _ => h.add (a _)

theorem unique {f : X i ⟶ X j} {u v} (a : h.Rel f u) (b : h.Rel f v) : (h.obj j).dim (u - v).range = 0 := by simpa using h.rank (h.sub a b)

theorem act {ω : G → End (X i)} {ω'} (a : ∀ g, h.Rel (i := i) (j := i) (ω g) (ω' g)) (y) : h.Rel (Hall.act (FreeRing.lift ω) y) (Ops.act ⟨_, ω'⟩ y) := by
  induction y with
  | neg_one => simpa using h.sub (h.zero i i) (h.id i)
  | of g => rw [Ops.act_of, show Hall.act (FreeRing.lift ω) (.of g) = ω g from FreeRing.lift_of ω g]; exact a g
  | add _ _ a b => simpa using h.add a b
  | mul _ _ a b => simpa [Module.End.mul_eq_comp] using h.comp b a

end ModuleRealisation

theorem exists_copy_with_same_types [Linear ℚ D] {J : Type} {X : I → D} (φ : J → Σ i j, X i ⟶ X j) : ∃ (V : Values) (h : ModuleRealisation V X), (∀ x, ∃ u, h.Rel (φ x).2.2 u) ∧
    (∀ {i j} {f : X i ⟶ X j} {u v}, h.Rel f u → h.Rel f v → u = v) ∧
    (∀ {i j k} {f : X i ⟶ X j} {g : X j ⟶ X k} {u v} (w), h.Rel f u → h.Rel g v → (ShortComplex.mk f g w).Exact → Function.Exact u v) ∧
    ∀ {G : Type} {i} {ω : G → End (X i)} {ω'}, (∀ g, h.Rel (i := i) (j := i) (ω g) (ω' g)) → Ops.type ⟨_, ω'⟩ = typeOf ω := by
  classical
  let Z : I ⊕ I × ℕ → D := Sum.elim X fun x => ⨁ fun _ : Fin x.2 => X x.1
  obtain ⟨C, Y, R, all, one, comp, sub, rk⟩ := Act.exists_copies (X := Z) (Sum.elim (Sum.elim (fun x => ⟨.inl _, .inl _, (φ x).2.2⟩) fun x : _ × _ => ⟨x.1, x.2, 0⟩)
    (Sum.elim (fun x : Σ x : I × ℕ, Fin x.2 => ⟨.inl x.1.1, .inr x.1, biproduct.ι (fun _ => X x.1.1) x.2⟩)
      fun x : Σ x : I × ℕ, Fin x.2 => ⟨.inr x.1, .inl x.1.1, biproduct.π (fun _ => X x.1.1) x.2⟩))
  have eq {i j} {f : Z i ⟶ Z j} {u v} (a : R f u) (b : R f v) : u = v := sub_eq_zero.1 (rank_eq_zero_iff.1 (by simpa using rk (sub a b)))
  have zero (i j) : R (0 : Z i ⟶ Z j) 0 := let ⟨_, a⟩ := all (.inl (.inr (i, j))); by simpa using sub a a
  let E := C.enlarge
  let h : ModuleRealisation ⟨E.R⟩ Z :=
    { obj i := ⟨E.F.obj (Y i), (E.elen_obj _).trans_ne ENNReal.ofReal_ne_top, Int.castRingHom _⟩
      Rel _ _ f u := ∃ v, R f v ∧ (E.F.map v).hom = u
      id i := ⟨_, one i, by rw [E.F.map_id]; rfl⟩
      comp := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, comp a c, by simp [b, d]⟩
      sub := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, sub a c, by simp [b, d]⟩
      zero i j := ⟨_, zero i j, by simp⟩
      rank := fun ⟨v, a, b⟩ => b ▸ (by rw [E.erank_map, ENNReal.toReal_ofReal (rank_nonneg _), rk a] : (erank (E.F.map v)).toReal = _) }
  have same {i j} {f : Z i ⟶ Z j} {u v} : h.Rel f u → h.Rel f v → u = v := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => by rw [← b, ← d, eq a c]
  refine ⟨_, ⟨fun i => h.obj (.inl i), fun i j => h.Rel (i := .inl i) (j := .inl j), fun _ => h.id (.inl _), h.comp (i := .inl _) (j := .inl _) (k := .inl _),
    h.sub (i := .inl _) (j := .inl _), fun _ _ => h.zero (.inl _) (.inl _), h.rank (i := .inl _) (j := .inl _)⟩, fun x => let ⟨_, a⟩ := all (.inl (.inl x)); ⟨_, _, a, rfl⟩,
    same (i := .inl _) (j := .inl _), ?_, fun {G i ω ω'} rel => funext fun p => ?_⟩
  · rintro i j k f g _ _ w ⟨u, a, rfl⟩ ⟨v, b, rfl⟩ e
    have len : RamanujanBound.len (Y (.inl j)) = RamanujanBound.len (X j) := by simpa using! rk (one (.inl j))
    have t : (ShortComplex.mk u v (eq (w ▸ comp a b) (zero (.inl i) (.inl k)))).Exact := by simpa only [exact_iff_len, rk a, rk b, len] using! len_of_exact e
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (t.map E.F)
  let W : Ops G ⟨E.R⟩ := ⟨h.obj (.inl i), ω'⟩
  have copies (ι : Type) [Fintype ι] : ∃ (j : _) (c : Copies ι (X i) (Z j)) (d : Copies ι W.tuple.X.toAct.X (h.obj j).toAct.X),
      ∀ k, h.Rel (i := .inl i) (c.inj k) (d.inj k).hom.hom ∧ h.Rel (j := .inl i) (c.proj k) (d.proj k).hom.hom := by
    let e := Fintype.equivFin ι
    let j : I ⊕ I × ℕ := .inr (i, Fintype.card ι)
    let c : Copies ι (X i) (Z j) := ⟨fun k => biproduct.ι (fun _ => X i) (e k), fun k => biproduct.π (fun _ => X i) (e k), fun _ _ => (biproduct.ι_π ..).trans (by simp)⟩
    choose u a using show ∀ k, ∃ u, h.Rel (i := .inl i) (c.inj k) u from fun k => let ⟨_, a⟩ := all (.inr (.inl ⟨(i, _), e k⟩)); ⟨_, _, a, rfl⟩
    choose v b using show ∀ k, ∃ u, h.Rel (j := .inl i) (c.proj k) u from fun k => let ⟨_, a⟩ := all (.inr (.inr ⟨(i, _), e k⟩)); ⟨_, _, a, rfl⟩
    refine ⟨j, c, ⟨fun k => ObjectProperty.homMk (ModuleCat.ofHom (u k)), fun k => ObjectProperty.homMk (ModuleCat.ofHom (v k)), fun k l => ?_⟩, fun k => ⟨a k, b k⟩⟩
    have := c.eq k l ▸ h.comp (a k) (b l)
    split_ifs at this ⊢ <;> ext : 2
    exacts [same this (h.id (.inl i)), same this (h.zero (.inl i) (.inl i))]
  have key {κ : Type} [Fintype κ] (b : Matrix κ p.ι _) : rank (mat W.tuple.X.toAct.ρ b) = rank (mat (FreeRing.lift ω) b) := by
    obtain ⟨⟨_, c, d, x⟩, _, c', d', y⟩ := And.intro (copies p.ι) (copies κ)
    rw [c.rank_mat c', d.rank_mat d']
    rw [rank_sum]
    exact h.rank (h.sum fun k => h.sum fun l => h.comp (x l).2 (h.comp (h.act (i := .inl i) rel _) (y k).1))
  exact (W.type_eq p).trans (by rw [typeOf, rank_solved, rank_solved, key, key])

theorem rank_mat_smul [Algebra ℚ Λ] (ρ : Λ →+* End X) (b : Matrix κ ι Λ) {n : ℕ} (p : n ≠ 0) : rank (mat ρ (n • b)) = rank (mat ρ b) := by
  classical
  have le (q : ℚ) (b : Matrix κ ι Λ) : rank (mat ρ (q • b)) ≤ rank (mat ρ b) := by
    rw [show q • b = (q • 1 : Matrix κ κ Λ) * b * (1 : Matrix ι ι Λ) by simp]; exact rank_mat_le ρ _ b _
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact (le _ _).antisymm ((congrArg (rank <| mat ρ ·) (inv_smul_smul₀ ((Nat.cast_ne_zero (R := ℚ)).2 p) b)).ge.trans (le _ _))

theorem rank_solved_eq [Algebra ℚ Λ] (ρ : Λ →+* End X) (j : FreeRing G →+* Λ) {ω} (h : ∀ g, ρ (j (.of g)) = ω g) {a : ι → Λ} {b : Matrix κ ι Λ} {a' : ι → _} {b' : κ → ι → _}
    {n : ℕ} (p : n ≠ 0) (x : ∀ i, j (a' i) = n • a i) (y : ∀ k i, j (b' k i) = n • b k i) : rank (Hall.solved ρ a b) = typeOf ω ⟨a', b'⟩ := by
  have rk {κ : Type} [Fintype κ] (b : Matrix κ ι Λ) (b' : Matrix κ ι (FreeRing G)) (e : ∀ k i, j (b' k i) = n • b k i) :
      rank (mat ρ b) = rank (mat (FreeRing.lift ω) b') := by
    rw [show FreeRing.lift ω = ρ.comp j from FreeRing.hom_ext (by simp [h]), ← rank_mat_smul ρ b p, ← show b'.map j = n • b from Matrix.ext e]; rfl
  rw [typeOf, rank_solved, rank_solved]
  exact congrArg₂ _ (rk _ _ fun | none => x | some k => y k) (rk _ _ y)

theorem exists_glued.{u, v} {C C' : Type u} [Category.{v} C] [Abelian C] [SemiLength C] [Linear ℚ C] [Category.{v} C'] [Abelian C'] [SemiLength C'] [Linear ℚ C']
    {X : C} {Y : C'} (ω : G → End X) (ω' : G → End Y) {η : ℝ} (le : ∀ p, typeOf ω p ≤ typeOf ω' p + η) :
    ∃ (g : Common.{max 1 u v} ℚ C C') (τ : g.J.obj X ⟶ g.J'.obj Y), (∀ s, g.J.map (ω s) ≫ τ = τ ≫ g.J'.map (ω' s)) ∧ len X - η ≤ rank τ := by
  classical
  let j := FreeRing.lift (FreeAlgebra.ι ℚ (X := G))
  let ρ {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] {X : C} (ω : G → End X) : FreeAlgebra ℚ G →+* End X := (FreeAlgebra.lift ℚ ω).toRingHom
  have clear (b : FreeAlgebra ℚ G) : ∀ᶠ n : ℕ in .atTop, ∃ y, j y = n.factorial • b := by
    obtain ⟨k, p, y, e⟩ : ∃ k > 0, ∃ y, j y = k • b := by
      induction b with
      | grade0 q => exact ⟨q.den, q.pos, q.num, by rw [← map_nsmul]; simp⟩
      | grade1 g => exact ⟨1, one_pos, .of g, by simp [j]⟩
      | mul _ _ a b => obtain ⟨⟨m, p, x, a⟩, n, q, y, b⟩ := And.intro a b; exact ⟨m * n, by positivity, x * y, by rw [map_mul, a, b, smul_mul_smul_comm]⟩
      | add _ _ a b =>
        obtain ⟨⟨m, p, x, a⟩, n, q, y, b⟩ := And.intro a b
        exact ⟨m * n, by positivity, n • x + m • y, by rw [map_add, map_nsmul, map_nsmul, a, b]; module⟩
    refine (Filter.eventually_ge_atTop k).mono fun n l => ⟨(n.factorial / k) • y, ?_⟩
    rw [map_nsmul, e, smul_smul, Nat.div_mul_cancel (Nat.dvd_factorial p l)]
  obtain ⟨g, τ, gen⟩ := exists_genericMap (ρ ω) (ρ ω') ℚ (FreeAlgebra.lift ℚ ω).commutes (FreeAlgebra.lift ℚ ω').commutes
  refine ⟨g, τ, fun s => ?_, gen.le fun {ι κ _ _} a b => ?_⟩
  · rw [← FreeAlgebra.lift_ι_apply (R := ℚ) ω, ← FreeAlgebra.lift_ι_apply (R := ℚ) ω']; exact gen.comm _
  obtain ⟨n, x, y⟩ := ((Filter.eventually_all.2 (clear <| a ·)).and (Filter.eventually_all.2 fun k => Filter.eventually_all.2 (clear <| b k ·))).exists
  choose a' x using x
  choose b' y using y
  rw [rank_solved_eq (ρ ω) j (ω := ω) (by simp [ρ, j]) n.factorial_ne_zero x y, rank_solved_eq (ρ ω') j (ω := ω') (by simp [ρ, j]) n.factorial_ne_zero x y]
  linarith [le ⟨a', b'⟩]

abbrev Ops.ends (X : Ops G V) (g : G) : End X.tuple.X.toAct.X := X.tuple.X.toAct.ρ (.of g)

theorem Ops.lift_ends (X : Ops G V) : FreeRing.lift X.ends = X.tuple.X.toAct.ρ := FreeRing.hom_ext (FreeRing.lift_of _)

@[simp] theorem Ops.typeOf_ends (X : Ops G V) : typeOf X.ends = X.type := funext fun p => by rw [typeOf, X.type_eq, rank_solved, rank_solved, lift_ends]

theorem Ops.exists_scale (X : Ops G V) {r : ℝ} (p : 0 ≤ r) : ∃ (V' : Values) (Y : Ops G V'), Y.Like r X := by
  let b : BigLength V.R :=
    { elen M := .ofReal r * V.big.elen M
      elength_zero z := by rw [V.big.elength_zero z, mul_zero]
      elength_add S e := by rw [V.big.elength_add S e, mul_add]
      elength_le_iSup_fg M := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_fg M) _
      elength_pi_le M := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_pi_le M) _
      elength_le_iSup_quot M N a z := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_quot M N a z) _
      elength_limOne_le M f := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_limOne_le M f) _ }
  exact ⟨{ V with big := b }, ⟨@FormsAsCovers.Bound.Flat.Mod.mk _ _ _ X.M X.space.group X.space.module (ENNReal.mul_ne_top ENNReal.ofReal_ne_top X.space.finite) X.space.act, X.op⟩,
    funext fun _ => ENNReal.toReal_ofReal_mul _ _ p, fun _ => id⟩

end FormsAsCovers.Summit.Far.Words

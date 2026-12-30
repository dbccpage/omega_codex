import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
noncomputable section
namespace ArtinAllFields.OperatorCalculus.Mod
open CategoryTheory Filter HomologicalComplex

variable {R : Type} [CommRing R] {J : Ideal R}

section
variable {H M : Type} [AddCommGroup H] [Module R H] [AddCommGroup M] [Module R M]

variable (J) in
abbrev Sm (x : H) : Prop := x ∈ J • (⊤ : Submodule R H)

theorem Sm.map {x : H} (h : Sm J x) (f : H →ₗ[R] M) : Sm J (f x) := Submodule.smul_top_le_comap_smul_top J f h

theorem solve [IsAdicComplete J H] (T : ℕ → H →ₗ[R] H) (h : ∀ᶠ n in atTop, ∀ x, Sm J (T n x)) (c : ℕ → H) :
    ∃! x : ℕ → H, ∀ n, x n = c n + T n (x (n + 1)) := by
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  let G (x : ℕ → H) (n) := c n + T n (x (n + 1))
  have hG (x y n) : G x n - G y n = T n (x (n + 1) - y (n + 1)) := by simp [G]
  have key (x y) (m) : ∀ n k, k + (N - n) ≤ m → Sm (J ^ k) (G^[m] x n - G^[m] y n) := by
    induction m with
    | zero => intro n k l; simp [show k = 0 by omega, Sm]
    | succ m ih =>
      rintro n (_ | k) l
      · simp [Sm]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG]
      rcases lt_or_ge n N with a | a
      · exact (ih _ _ (by omega)).map _
      refine (Submodule.smul_le (P := (J ^ (k + 1) • ⊤ : Submodule R H).comap (T n))).2 (fun r hr x _ => ?_) (ih (n + 1) k (by omega))
      rw [Submodule.mem_comap, map_smul, pow_succ, Submodule.mul_smul]
      exact Submodule.smul_mem_smul hr (h n a x)
  replace key (x y n k) := SModEq.sub_mem.2 (key x y (N + k) n k (by omega))
  choose x hx using fun n => IsPrecomplete.prec' (I := J) (fun k => G^[N + k] 0 n) fun {a b} l => by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [← add_assoc, Function.iterate_add_apply G _ b]
    exact key _ _ _ _
  have fix (n) : x n = G x n := (IsHausdorff.eq_iff_smodEq (I := J)).2 fun k => (hx n k).symm.trans ((key 0 (G 0) n k).trans (by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', SModEq.sub_mem, hG]
    exact Sm.map (SModEq.sub_mem.1 (hx _ _)) _))
  refine ⟨x, fix, fun y hy => funext fun n => (IsHausdorff.eq_iff_smodEq (I := J)).2 fun k => ?_⟩
  have := key y x n k
  rwa [Function.iterate_fixed (f := G) (x := y) (funext hy).symm, Function.iterate_fixed (funext fix).symm] at this

end

section
variable {M N P : ModuleCat.{0} R} {f : M ⟶ N}

theorem Sm.left (h : Sm J f) (g : P ⟶ M) : Sm J (g ≫ f) := h.map (Linear.leftComp R N g)

theorem Sm.right (h : Sm J f) (g : N ⟶ P) : Sm J (f ≫ g) := h.map (Linear.rightComp R M g)

theorem Sm.app (h : Sm J f) (y : M) : Sm J (f.hom y) := h.map ⟨⟨fun f : M ⟶ N => f.hom y, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem Sm.isIso [IsAdicComplete J M] {f : M ⟶ M} (h : Sm J (𝟙 M - f)) : IsIso f := by
  refine (ConcreteCategory.isIso_iff_bijective f).2 ((Function.bijective_iff_existsUnique _).2 fun c => ?_)
  obtain ⟨x, e, u⟩ := solve (J := J) (fun _ => (𝟙 M - f).hom) (.of_forall fun _ => h.app) fun _ => c
  have a : x 0 = c + (x 1 - f (x 1)) := e 0
  rw [show x 1 = x 0 from congrFun (u (fun n => x (n + 1)) fun n => e _) 0] at a
  exact ⟨x 0, by beta_reduce; linear_combination (norm := abel) a, fun y hy => congrFun (u (fun _ => y) fun _ => by simp [← hy]) 0⟩

variable (J M N) in
theorem complete_hom [IsNoetherianRing R] [IsAdicComplete J N] : IsAdicComplete J (M ⟶ N) where
  haus' f h := ModuleCat.hom_ext (LinearMap.ext fun y => IsHausdorff.haus' (I := J) _ fun n => SModEq.zero.2 (Sm.app (SModEq.zero.1 (h n)) y))
  toIsPrecomplete := by
    suffices h : ∀ I : Ideal R, Submodule.FG I → I ≤ J → IsPrecomplete I (M ⟶ N) from h J (IsNoetherian.noetherian _) le_rfl
    intro I fg
    induction I, fg using Submodule.fg_induction with
    | sup I I' _ _ a b =>
      intro l
      have := a (le_sup_left.trans l)
      have := b (le_sup_right.trans l)
      exact ArtinSoluble.Iwasawa.Adic.isPrecomplete_sup I I'
    | singleton r =>
      refine fun l => ArtinSoluble.Iwasawa.Adic.isPrecomplete_of_sum 0 fun a => ?_
      simp only [zero_add, one_mul, Ideal.submodule_span_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
      intro h
      choose c hc using h
      let Φ : (ℕ → N) ≃ₗ[R] (ℕ → N) := .ofBijective (.id - r • LinearMap.funLeft R N (· + 1)) ((Function.bijective_iff_existsUnique _).2 fun c => by
        simpa [funext_iff, sub_eq_iff_eq_add] using solve (J := J) (fun _ => r • .id)
          (.of_forall fun _ x => Submodule.smul_mem_smul (l (Submodule.mem_span_singleton_self r)) (Submodule.mem_top (x := x))) c)
      obtain ⟨x, e⟩ : ∃ x : ℕ → (M ⟶ N), ∀ n, x n - r • x (n + 1) = c n :=
        ⟨fun n => ModuleCat.ofHom (.proj n ∘ₗ Φ.symm.toLinearMap ∘ₗ .pi fun n => (c n).hom), fun n =>
          ModuleCat.hom_ext (LinearMap.ext fun y => congrFun (Φ.apply_symm_apply fun n => (c n).hom y) n)⟩
      refine ⟨x 0, fun n => ⟨-x n, ?_⟩⟩
      simp only [← hc, ← e, smul_sub, smul_smul, ← pow_succ]
      rw [Finset.sum_range_sub' fun n => r ^ n • x n]
      simp

end

variable {Y Z : Cx R}

def bd (h : ∀ i j, Y.X i ⟶ Z.X j) : Y ⟶ Z := Homotopy.nullHomotopicMap' fun i j _ => h i j

theorem bd_f (h : ∀ i j, Y.X i ⟶ Z.X j) (i : ℤ) : (bd h).f i = Y.d i (i + 1) ≫ h (i + 1) i + h i (i - 1) ≫ Z.d (i - 1) i :=
  Homotopy.nullHomotopicMap'_f (by simp) (by simp) _

variable (R) in
abbrev ho := HomotopyCategory.quotient (ModuleCat.{0} R) (.up ℤ)

theorem htpy_iff {f g : Y ⟶ Z} : Htpy f g ↔ (ho R).map f = (ho R).map g :=
  ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

theorem equiv_iff {f : Y ⟶ Z} : homotopyEquivalences _ _ f ↔ IsIso ((ho R).map f) := by
  refine ⟨HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ f, fun ⟨g, a, b⟩ => ?_⟩
  obtain ⟨g, rfl⟩ := (ho R).map_surjective g
  exact ⟨⟨f, g, HomotopyCategory.homotopyOfEq _ _ a, HomotopyCategory.homotopyOfEq _ _ b⟩, rfl⟩

@[simp] theorem ho_bd (h : ∀ i j, Y.X i ⟶ Z.X j) : (ho R).map (bd h) = 0 :=
  (HomotopyCategory.quotient_map_eq_zero_iff _).2 ⟨Homotopy.nullHomotopy' _⟩

theorem exists_sq (w : Z ⟶ Z) (a : ∀ i, Z.X i ⟶ Z.X (i - 1)) (b : ∀ i, Z.X (i + 1) ⟶ Z.X i) : ∃ v : Z ⟶ Z, Htpy v (w ≫ w) ∧
    ∀ i, ∃ α β, v.f i = (w.f i - a i ≫ Z.d _ _ - Z.d _ _ ≫ b i) ≫ α + β ≫ (w.f i - a i ≫ Z.d _ _ - Z.d _ _ ≫ b i) := by
  obtain ⟨A, hA⟩ : ∃ A : ∀ i j, Z.X i ⟶ Z.X j, ∀ i, A i (i - 1) = a i := ⟨fun i => Pi.single (i - 1) (a i), by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : ∀ i j, Z.X j ⟶ Z.X i, ∀ i, B i (i + 1) = b i := ⟨fun i => Pi.single (i + 1) (b i), by simp⟩
  refine ⟨(w - bd fun i j => B j i) ≫ (w - bd A), by simp [htpy_iff], fun i => ⟨(w - bd A).f i, (a i - B (i - 1) i) ≫ Z.d _ _, ?_⟩⟩
  simp only [comp_f, sub_f_apply, bd_f, hA, hB, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp, Preadditive.comp_add,
    Category.assoc, d_comp_d_assoc, Limits.zero_comp, Limits.comp_zero]
  abel

variable (J) in
def Tiny (w : ℕ → (Z ⟶ Z)) : Prop := ∀ i, ∀ᶠ n in atTop, Sm J ((w n).f i)

variable [IsNoetherianRing R] [∀ i, IsAdicComplete J (Z.X i)] {a : ℕ → (Y ⟶ Y)} {b : ℕ → (Z ⟶ Z)} (t : Tiny J a ∨ Tiny J b)
include t

theorem solve_hom (i j : ℤ) (c : ℕ → (Y.X i ⟶ Z.X j)) :
    ∃! x : ℕ → (Y.X i ⟶ Z.X j), ∀ n, x n = c n + (a n).f i ≫ x (n + 1) ≫ (b n).f j := by
  have := complete_hom J (Y.X i) (Z.X j)
  refine solve (J := J) (fun n => Linear.leftComp R _ ((a n).f i) ∘ₗ Linear.rightComp R _ ((b n).f j)) ?_ c
  rcases t with t | t
  · exact (t i).mono fun n h x => h.right _
  · exact (t j).mono fun n h x => (h.left x).left _

theorem solve_chain (c : ℕ → (Y ⟶ Z)) : ∃! x : ℕ → (Y ⟶ Z), ∀ n, x n = c n + a n ≫ x (n + 1) ≫ b n := by
  choose x e u using fun i => solve_hom t i i fun n => (c n).f i
  have comm (i j) : (fun n => x i n ≫ Z.d i j) = fun n => Y.d i j ≫ x j n :=
    (solve_hom t i j fun n => Y.d i j ≫ (c n).f j).unique (fun n => by rw [e i n]; simp) fun n => by rw [e j n]; simp
  exact ⟨fun n => ⟨fun i => x i n, fun i j _ => congrFun (comm i j) n⟩, fun n => hom_ext _ _ fun i => e i n,
    fun y h => funext fun n => hom_ext _ _ fun i => congrFun (u i (fun n => (y n).f i) fun n => congr($(h n).f i)) n⟩

theorem solve_zero (x : ℕ → ((ho R).obj Y ⟶ (ho R).obj Z)) (h : ∀ n, x n = (ho R).map (a n) ≫ x (n + 1) ≫ (ho R).map (b n)) (n : ℕ) :
    x n = 0 := by
  obtain ⟨x, rfl⟩ := (ho R).map_surjective.comp_left x
  have H (n) := HomotopyCategory.homotopyOfEq (x n) (a n ≫ x (n + 1) ≫ b n) (h n)
  choose y e _ using fun i j => solve_hom t i j fun n => (H n).hom i j
  have : x = fun n => bd fun i j => y i j n := (solve_chain t fun n => bd (H n).hom).unique
    (fun n => hom_ext _ _ fun i => by
      rw [(H n).comm i, dNext_eq (i' := i + 1) _ (by simp), prevD_eq (j' := i - 1) _ (by simp), add_f_apply, bd_f])
    fun n => hom_ext _ _ fun i => by
      rw [bd_f, e _ i n, e i _ n]
      simp [bd_f]
      abel
  exact (congrArg (ho R).map (congrFun this n)).trans (ho_bd _)

end ArtinAllFields.OperatorCalculus.Mod

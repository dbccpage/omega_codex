import Gln.GaussianModel.ArthurParameters.Tower.Matching.Modules
import Gln.GaussianModel.ArthurParameters.Tower.Matching.FormalSections

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety GrMod Spectator Preadditive

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {r m : ℕ} {𝔏 ℜ : (base k r).Alg} {A B : Type*} [Category A] [Abelian A] [Linear K A]
  [Category B] [Abelian B] [Linear K B]

variable (k) in
@[reducible] def power (n : ℕ) (i : Fin (r + 1)) : (base k r).Form := ⟨(n : ℤ), MvPolynomial.X i ^ n, by
  convert! (MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) i).pow n using 0
  rw [nsmul_one]; rfl⟩

theorem coord_pow (ℜ : (base k r).Alg) (i) (n : ℕ) : coord ℜ i ^ n = algebraMap _ _ (power k n i).val := (map_pow (algebraMap (base k r).A ℜ.B) ..).symm

theorem coord_mem (i) {n : ℕ} {a b : ℤ} (e : a + n = b) : coord ℜ i ^ n ∈ ℜ.deg (b - a : ℤ) := by
  rw [coord_pow, ← e, add_sub_cancel_left]; exact ℜ.algebraMap_mem (power k n i).mem

structure Whole (M : GrMod ℜ.deg A) : Prop where
  scalar (c : k) (j) : M.act j j (algebraMap k _ c) = algebraMap k K c • 𝟙 _
  glued (j n : ℕ) : GluedAt (coord ℜ · ^ n) (j : ℤ) (j + n : ℤ) (j + n + n : ℤ) M

variable {K} in
theorem Whole.map {M : GrMod ℜ.deg A} (h : Whole K M) (F : A ⥤ B) [F.Additive] [F.Linear K] [PreservesFiniteLimits F] : Whole K (M.map F) :=
  ⟨fun c j => (F.congr_map (h.scalar c j)).trans (by simp), fun j n => (h.glued j n).map F⟩

variable {K} in
theorem Whole.full {X : Variety k} {D : LenCat K} {M : GrMod ℜ.deg (X.Sheaf D)} (h : Whole K M) (s : ∀ j, Average.Scalar K (M.obj j)) : Full M :=
  ⟨fun c j g => (GrMod.congr_app (h.scalar c j) g).trans (s j g c).symm, h.glued⟩

section

variable {G : Type} [Fintype G] {S S' : G → A} {T : A}

variable (m S) in
@[reducible] def copies : A := ⨁ fun x : G × Fin m => S x.1

variable (S) in
def pr (g) (μ : Fin m) : copies m S ⟶ S g := biproduct.π (fun x : G × Fin m => S x.1) (g, μ)

variable (m S) in
theorem isSum_proj₂ : IsSum fun x : G × Fin m => pr S x.1 x.2 := isSum_biproduct _

def tuple (f : ∀ g, Fin m → (T ⟶ S g)) : T ⟶ copies m S := biproduct.lift fun x => f x.1 x.2

@[reassoc (attr := simp)] theorem tuple_proj₂ (f : ∀ g, Fin m → (T ⟶ S g)) (g μ) : tuple f ≫ pr S g μ = f g μ := biproduct.lift_π ..

theorem copies_ext {u v : T ⟶ copies m S} (h : ∀ g μ, u ≫ pr S g μ = v ≫ pr S g μ) : u = v := (isSum_proj₂ m S).ext fun _ => h ..

variable (ρ : G → ℜ.B →ₐ[k] Matrix (Fin m) (Fin m) k)

variable (S) in
@[reducible] def matrix (x : ℜ.B) : copies m S ⟶ copies m S := tuple fun g μ => ∑ ν, algebraMap k K (ρ g x μ ν) • pr S g ν

theorem matrix_scalar {x} (c : k) (h : ∀ g, ρ g x = algebraMap k _ c) : matrix K S ρ x = algebraMap k K c • 𝟙 _ :=
  copies_ext (by simp [h, Matrix.algebraMap_matrix_apply, apply_ite (algebraMap k K)])

theorem matrix_mul (x y) : matrix K S ρ (y * x) = matrix K S ρ x ≫ matrix K S ρ y := copies_ext fun g μ => by
  simp only [tuple_proj₂, Category.assoc, comp_sum, Linear.comp_smul, map_mul, Matrix.mul_apply, map_sum, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

variable (S) in
@[reducible] def mat : GrMod ℜ.deg A := .mk' (fun _ => copies m S) (fun _ _ x _ => matrix K S ρ x)
  (fun _ _ _ _ _ _ => copies_ext (by simp [add_smul, Finset.sum_add_distrib])) (fun _ _ => (matrix_scalar K ρ 1 (by simp)).trans (by simp))
  fun _ _ _ _ _ _ _ _ => matrix_mul ..

@[reducible] def matMap (f : ∀ g, S g ⟶ S' g) : mat K S ρ ⟶ mat K S' ρ :=
  ⟨fun _ => tuple fun g μ => pr S g μ ≫ f g, fun _ _ _ => copies_ext (by simp [comp_sum, sum_comp])⟩

theorem whole_mat (one : ∀ g, ρ g (coord ℜ 0) = 1) : Whole K (mat K S ρ) := by
  refine ⟨fun c j => (mk'_act (by simpa using SetLike.algebraMap_mem_graded ℜ.deg c)).trans (matrix_scalar K ρ c (by simp)), fun j n => ?_⟩
  have act (a : ℤ) (i) : (mat K S ρ).act a (a + n : ℤ) (coord ℜ i ^ n) = matrix K S ρ (coord ℜ i ^ n) := mk'_act (G := (base k r).G) (coord_mem i rfl)
  have unit : matrix K S ρ (coord ℜ 0 ^ n) = 𝟙 _ := (matrix_scalar K ρ 1 (by simp [one])).trans (by simp)
  refine (congrArg₂ Glued (funext (act _)) (funext (act _))).mpr ⟨fun i j => ?_, fun e => by simpa only [unit, Category.comp_id] using e 0,
    fun y e => ⟨y 0, fun i => by simpa only [unit, Category.comp_id] using e i 0⟩⟩
  exact (matrix_mul ..).symm.trans (.trans (by rw [coord_pow, Algebra.commutes]) (matrix_mul ..))

end

theorem sheaf_glues (N : Spectator.Sheaf 𝔏) (a n : ℕ) : (∀ x ∈ N.mod.deg (a : ℤ), (∀ i : Fin (r + 1), (power k n i).val • x = 0) → x = 0) ∧
    ∀ y : Fin (r + 1) → N.mod, (∀ i, y i ∈ N.mod.deg ((n + a : ℕ) : ℤ)) → (∀ i j, (power k n i).val • y j = (power k n j).val • y i) →
      ∃ x ∈ N.mod.deg (a : ℤ), ∀ i : Fin (r + 1), (power k n i).val • x = y i := by
  have av : (base k r).Avoids .univ (power k n) := fun x _ => by
    by_contra! h
    exact x.relevant ((Ideal.le_radical.trans (ordinary_space k _).irr.le).trans
      (x.isPrime.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => x.isPrime.mem_of_pow_mem n (h i)))))
  have sat : (base k r).SaturatedOn .univ (N.mod.H 0) := saturated_H N.mod
  refine ⟨fun x m z => (N.good a).bijOn.injOn m (zero_mem _) (sat.cancel av fun i => ?_), fun y m e => ?_⟩
  · exact (N.mod.toH.hom.map_smul ..).symm.trans (.trans (by rw [z, smul_zero]) (N.mod.toH.hom.map_smul _ 0))
  obtain ⟨x, q⟩ := sat.glue (power k n) (N.mod.toH.hom <| y ·) av fun i j => by rw [← map_smul, e, map_smul]
  obtain ⟨x, d, rfl⟩ := (N.good a).bijOn.surjOn (sat.mem_deg (p := x) (g := (a : ℤ)) fun z t => let ⟨i, o⟩ := av z t; ⟨_, o, q i ▸ N.mod.toH.map_mem (m i)⟩)
  exact ⟨x, d, fun i => (N.good (n + a)).bijOn.injOn (N.mod.smul_mem (power k n i).mem d) (m i) ((N.mod.toH.hom.map_smul ..).trans (q i))⟩

variable {N : BimoduleSheaf 𝔏 ℜ} (nonneg : ∀ j < (0 : ℤ), ℜ.deg j = ⊥) (F : Spectator.Sheaf 𝔏 ⥤ B) [F.Additive]
  (scalar : ∀ N (c : k), F.map (c • 𝟙 N) = algebraMap k K c • 𝟙 _)
include scalar

theorem whole_family (exact : ∀ {L M N} {u : L ⟶ M} {v : M ⟶ N}, Sheaf.LeftExact .univ u v → Mono (F.map u) ∧ Lift.Exact (F.map u) (F.map v)) :
    Whole K ((N.toRight nonneg).family.map F) := by
  have act {a b : ℕ} {x} (h : algebraMap (base k r).A _ x ∈ ℜ.deg (b - a : ℤ)) (y) :
      ((N.toRight nonneg).family.act (a : ℤ) (b : ℤ) (algebraMap _ _ x)).hom y = x • (show N.mod from y) :=
    congr($((N.toRight nonneg).family_act a b h).hom y).trans (N.right_algebraMap x y)
  refine ⟨fun c j => (F.congr_map ?_).trans (scalar _ c), fun j n => (glued_iff F).2 ?_⟩
  · obtain j | j := j
    · rw [IsScalarTower.algebraMap_apply k (base k r).A]
      exact Sheaf.hom_ext fun y => (act (a := j) (b := j) (by rw [sub_self]; exact ℜ.algebraMap_mem (MvPolynomial.isWeightedHomogeneous_C _ c)) y).trans
        (algebraMap_smul (base k r).A c (show N.mod from y))
    · exact (Sheaf.isZero_twists (Int.negSucc_lt_zero j)).eq_of_src ..
  have key (u : Fin (r + 1) → (N.twist j ⟶ N.twist (j + n))) (v : _ → (N.twist (j + n) ⟶ N.twist (j + n + n)))
      (hu : ∀ i (y : N.mod), (u i).hom y = (power k n i).val • y) (hv : ∀ i (y : N.mod), (v i).hom y = (power k n i).val • y) :=
    have eq (y z : N.mod) (a b : Fin (r + 1)) : (v a).hom y + -(v b).hom z = 0 ↔ (power k n a).val • y = (power k n b).val • z :=
      add_neg_eq_zero.trans (Eq.congr (hv ..) (hv ..))
    solves_map F exact (fun a (x : _ × _) => cond a x.2 x.1) u (fun a x => cond a (v x.1) (-v x.2))
      (fun x i => (Fintype.sum_bool _).trans ((eq ..).2 ((congrArg _ (hu ..)).trans ((smul_comm ..).trans (congrArg _ (hu ..).symm)))))
      (fun a _ x d z => (sheaf_glues N.toSheaf (a + j) n).1 x d fun i => (hu ..).symm.trans (z i))
      fun a _ y d z => ((sheaf_glues N.toSheaf (a + j) n).2 y (fun i => Mod.mem_of_eq N.mod (d i) (show (a + (j + n : ℕ) : ℤ) = (n + (a + j) : ℕ) by omega))
        fun i i' => (eq ..).1 ((Fintype.sum_bool _).symm.trans (z (i, i')))).imp fun x e => ⟨e.1, fun i => (hu ..).trans (e.2 i)⟩
  have pow (a : ℕ) (i) (y : N.mod) : ((N.toRight nonneg).family.act (a : ℤ) ((a + n : ℕ) : ℤ) (coord ℜ i ^ n)).hom y = (power k n i).val • y := by
    rw [coord_pow]; exact act (coord_pow ℜ i n ▸ coord_mem i rfl) y
  exact key _ _ (pow j) (pow (j + n))

theorem exists_jet {b l s} (W : Network N b l m s) (U : A ⥤ B) [U.Additive] [U.Linear K] {S : W.G → A} (τ : ∀ g, F.obj ((W.J g).twist 0) ⟶ U.obj (S g)) :
    ∃ (jet : (N.toRight nonneg).family.map F ⟶ (mat K S W.ρ).map U) (u : ∀ j, Fin m → ∀ g, N.twists j ⟶ (W.J g).twist 0),
      (∀ j g μ, jet.app j ≫ U.map (pr S g μ) = F.map (u j μ g) ≫ τ g) ∧ ∀ (j : ℕ) μ g, u j μ g = (W.jet j μ g).twist j 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ∀ j, Fin m → ∀ g, N.twists j ⟶ (W.J g).twist 0, ∀ (j : ℕ) μ g, u j μ g = (W.jet j μ g).twist j 0 :=
    ⟨fun | (j : ℕ), μ, g => (W.jet j μ g).twist j 0 | .negSucc _, _, _ => 0, fun _ _ _ => rfl⟩
  have comm (a b : ℤ) {x} (h : x ∈ ℜ.deg (b - a : ℤ)) (μ g) : (N.toRight nonneg).family.act a b x ≫ u b μ g = ∑ ν, W.ρ g x μ ν • u a ν g := by
    obtain l | l := lt_or_ge a 0
    · exact (Sheaf.isZero_twists l).eq_of_src ..
    obtain l' | l' := lt_or_ge (b - a) 0
    · rw [show x = 0 from (nonneg _ l').le h, map_zero]; simp
    lift a to ℕ using l
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, b = (i + a : ℕ) := ⟨(b - a).toNat, by omega⟩
    refine Sheaf.hom_ext fun y => ?_
    rw [Sheaf.sum_hom, LinearMap.sum_apply, Sheaf.Right.family_act _ _ _ h]
    simp only [hu]
    exact W.jet_right a μ g y (by simpa using h)
  choose jet e using fun j => ((isSum_proj₂ m S).map U).lift fun x => F.map (u j x.2 x.1) ≫ τ x.1
  replace e (j g μ) : jet j ≫ U.map (pr S g μ) = F.map (u j μ g) ≫ τ g := e j (g, μ)
  have smul {M N} (f : M ⟶ N) (c : k) : F.map (c • f) = algebraMap k K c • F.map f := by simpa [scalar] using F.map_comp (c • 𝟙 M) f
  have key (a b : ℤ) {x} (h : x ∈ ℜ.deg (b - a : ℤ)) : F.map ((N.toRight nonneg).family.act a b x) ≫ jet b = jet a ≫ U.map (matrix K S W.ρ x) :=
    ((isSum_proj₂ m S).map U).ext fun i => by
      rw [Category.assoc, Category.assoc, e, ← F.map_comp_assoc, comm a b h, ← U.map_comp]; simp [smul, comp_sum, sum_comp, e]
  exact ⟨homMk jet fun a b x h => (key a b h).trans (_ ≫= U.congr_map (mk'_act (G := (base k r).G) h : (mat K S W.ρ).act a b x = _).symm), u, e, hu⟩

end

end ArthurParameters.Tower.Match

import Gln.ArtinConjecture.AllFields.GammaSpaces.DayConvolution.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Flat
open CategoryTheory TensorProduct
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open FinPt

namespace DayConvolution₂
variable {X Y Z X' Y' : GammaSet₂} {a b c a' b' K L : FinPt}

lemma weak_pullback (h : GammaSet₂.Flat X) {u : a ⟶ c} {v : b ⟶ c} {x y} (e : X.map u x = X.map v y) :
    ∃ (N : FinPt) (z : X.obj N) (s : N ⟶ a) (t : N ⟶ b), X.map s z = x ∧ X.map t z = y ∧ s ≫ u = t ≫ v := by
  obtain ⟨N, z, s, t, rfl, rfl⟩ := h.exists_span x y (by simpa using congrArg (GammaSet₂.base X) e)
  obtain ⟨N', z, w, rfl, hw⟩ := h.exists_eq (s ≫ u) (t ≫ v) z (by simpa using e)
  exact ⟨N', z, w ≫ s, w ≫ t, by simp, by simp, by simpa using hw⟩

theorem _root_.ArtinAllFields.GammaSpaceModel.GammaSet₂.Flat.day (hX : GammaSet₂.Flat X) (hY : GammaSet₂.Flat Y) : GammaSet₂.Flat (day X Y) := by
  refine .of_elements (fun z z' e => ?_) fun f g z e => ?_
  · obtain ⟨a, b, x, y, f, rfl⟩ := exists_pair z
    obtain ⟨a', b', x', y', f', rfl⟩ := exists_pair z'
    obtain ⟨ψ, h⟩ := exists_lift (K := nil) (fun _ _ x y _ => (GammaSet₂.base X x, GammaSet₂.base Y y)) fun _ _ _ _ _ _ _ _ _ => by simp
    replace e := congrArg ψ e
    rw [GammaSet₂.base_map, GammaSet₂.base_map, GammaSet₂.base, GammaSet₂.base, h, h] at e
    obtain ⟨M, x, s, s', rfl, rfl⟩ := hX.exists_span x x' (congrArg Prod.fst e)
    obtain ⟨N, y, t, t', rfl, rfl⟩ := hY.exists_span y y' (congrArg Prod.snd e)
    simp only [pair_map, map_map]
    exact ⟨_, _, _, _, rfl, rfl⟩
  · obtain ⟨a₀, b₀, x₀, y₀, k, rfl⟩ := exists_pair z
    obtain ⟨ψ, h⟩ := exists_lift (X := X) (Y := Y) (fun a b x y f => ∃ (M N : FinPt) (m : X.obj M) (n : Y.obj N) (s : M ⟶ a) (t : N ⟶ b)
        (s₀ : M ⟶ a₀) (t₀ : N ⟶ b₀), X.map s m = x ∧ Y.map t n = y ∧ X.map s₀ m = x₀ ∧ Y.map t₀ n = y₀ ∧
        smashMap s t ≫ f = smashMap s₀ t₀ ≫ k ≫ g) fun _ _ _ _ u v x y f => by
      refine propext ⟨?_, ?_⟩
      · rintro ⟨M, N, m, n, s, t, s₀, t₀, h1, h2, h3, h4, h5⟩
        obtain ⟨M', m', i, i', rfl, rfl, hi⟩ := weak_pullback hX h1
        obtain ⟨N', n', j, j', rfl, rfl, hj⟩ := weak_pullback hY h2
        refine ⟨M', N', m', n', i', j', i ≫ s₀, j ≫ t₀, rfl, rfl, by simpa using h3, by simpa using h4, ?_⟩
        rw [← Category.assoc, ← smashMap_comp, ← hi, ← hj]
        simp only [smashMap_comp, Category.assoc, h5]
      · rintro ⟨M, N, m, n, s, t, s₀, t₀, rfl, rfl, h3, h4, h5⟩
        exact ⟨M, N, m, n, s ≫ u, t ≫ v, s₀, t₀, by simp, by simp, h3, h4, by simpa [smashMap_comp] using h5⟩
    replace e := congrArg ψ e
    rw [map_map, map_map, h, h] at e
    obtain ⟨M, N, m, n, s, t, s₀, t₀, h1, h2, h3, h4, h5⟩ := e.mpr ⟨_, _, x₀, y₀, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, by simp⟩
    clear e h
    obtain ⟨M', m, i, rfl, hi⟩ := hX.exists_eq s s₀ m (h1.trans h3.symm)
    obtain ⟨N', n, j, rfl, hj⟩ := hY.exists_eq t t₀ n (h2.trans h4.symm)
    refine ⟨_, pair m n, smashMap (i ≫ s) (j ≫ t) ≫ k, by simp [← pair_map, h1, h2], ?_⟩
    conv_rhs => rw [hi, hj]
    simp only [smashMap_comp, Category.assoc, h5]

variable (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

def Splits (f g h : K ⟶ one) : Prop := ∀ k, (f.fn k = g.fn k ∧ h.fn k = none) ∨ (f.fn k = h.fn k ∧ g.fn k = none)

lemma linMk_split {f g h : K ⟶ one} (s : Splits f g h) (x : X.obj K) :
    linMk R (X.map f x) = linMk R (X.map g x) + linMk R (X.map h x) := by
  let u : K ⟶ of Bool := hom fun k => (f.fn k).map fun _ => (g.fn k).isSome
  have e : u ≫ ind .univ = f ∧ u ≫ ind (K := of Bool) {true} = g ∧ u ≫ ind (K := of Bool) {false} = h := by
    refine ⟨?_, ?_, ?_⟩ <;> refine hom_ext fun k => ?_ <;> have := s k <;>
      cases h1 : f.fn k <;> cases h2 : g.fn k <;> cases h3 : h.fn k <;> simp [u, ind, h1, h2, h3] at this ⊢
  refine (Submodule.Quotient.eq (linRel R X)).2 (Submodule.subset_span ⟨X.map u x, ?_⟩)
  simp only [map_map, e, sub_sub]

lemma exists_lin (μ : X.obj one → M) (h : ∀ (K : FinPt) (f g k : K ⟶ one), Splits f g k → ∀ x, μ (X.map f x) = μ (X.map g x) + μ (X.map k x)) :
    ∃ φ : (lin R).obj X →ₗ[R] M, ∀ x, φ (linMk R x) = μ x := by
  refine ⟨(linRel R X).liftQ (Finsupp.linearCombination R μ) (Submodule.span_le.2 ?_), fun x =>
    (Finsupp.linearCombination_single R (v := μ) 1 x).trans (one_smul _ _)⟩
  rintro _ ⟨x, rfl⟩
  simp [-Bool.univ_eq, h (of Bool) (ind .univ) (ind (K := of Bool) {true}) (ind (K := of Bool) {false}) (by rintro (_ | _) <;> simp [ind]) x]

lemma lin_ext {f g : (lin R).obj X →ₗ[R] M} (h : ∀ x, f (linMk R x) = g (linMk R x)) : f = g :=
  Submodule.linearMap_qext (linRel R X) (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x))

@[elab_as_elim] lemma lin_ind {P : (lin R).obj X → Prop} (z) (zero : P 0) (add : ∀ (r : R) x z, P z → P (r • linMk R x + z)) : P z := by
  obtain ⟨z⟩ := z
  induction z using Finsupp.induction with
  | zero => exact zero
  | single_add x r z _ _ ih => rw [← Finsupp.smul_single_one]; exact add r x _ ih

lemma lin_map_mk (f : X ⟶ Y) (x) : (lin R).map f (linMk R x) = linMk R (f.app _ x) :=
  congrArg (Submodule.Quotient.mk (p := linRel R Y)) Finsupp.mapDomain_single

def all (K : FinPt) : K ⟶ one := hom fun _ => some ()

def dot (x : X.obj one) (y : Y.obj one) : (day X Y).obj one := (day X Y).map (all _) (pair x y)

@[simp] lemma map_dot (f : X ⟶ X') (g : Y ⟶ Y') (x y) : (map f g).app _ (dot x y) = dot (f.app _ x) (g.app _ y) := by simp [dot]
@[simp] lemma swap_dot (x y) : (swap X Y).app _ (dot x y) = dot y x := by simp only [dot, app_map, swap_pair, map_map]; rfl
@[simp] lemma assoc_dot (x y z) : (assoc X Y Z).app _ (dot (dot x y) z) = dot x (dot y z) := by
  simp only [dot, pair_left, pair_right, app_map, assoc_pair, map_map]; rfl

def pt : GammaSet₂.unit.obj one := some ()

@[simp] lemma unit_dot (x) : (unit X).app _ (dot pt x) = x := by
  simp only [dot, app_map, unit_pair, map_map]; exact map_eq_self _ rfl

lemma exists_mul (X Y : GammaSet₂) : ∃ m : (lin R).obj X →ₗ[R] (lin R).obj Y →ₗ[R] (lin R).obj (day X Y),
    ∀ x y, m (linMk R x) (linMk R y) = linMk R (dot x y) := by
  choose φ hφ using fun x : X.obj one => exists_lin R (X := Y) (fun y => linMk R (dot x y)) fun K f g k s y => by
    simp only [dot, pair_right, map_map]
    exact linMk_split R (fun i => by rcases s i.2 with h | h <;> simp [smashMap, h]) _
  obtain ⟨m, h⟩ := exists_lin R φ fun K f g k s x => lin_ext R fun y => by
    simp only [LinearMap.add_apply, hφ, dot, pair_left, map_map]
    exact linMk_split R (fun i => by rcases s i.1 with h | h <;> simp [smashMap, h]) _
  exact ⟨m, fun x y => by rw [h, hφ]⟩

def mul (X Y : GammaSet₂) : (lin R).obj X →ₗ[R] (lin R).obj Y →ₗ[R] (lin R).obj (day X Y) := (exists_mul R X Y).choose

@[simp] lemma mul_mk (x y) : mul R X Y (linMk R x) (linMk R y) = linMk R (dot x y) := (exists_mul R X Y).choose_spec ..

attribute [local simp] lin_map_mk

lemma map_mul (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    (lin R).map (map f g) (mul R X Y x y) = mul R X' Y' ((lin R).map f x) ((lin R).map g y) :=
  LinearMap.congr_fun₂ (f := (mul R X Y).compr₂ ((lin R).map (map f g)).hom)
    (g := (mul R X' Y').compl₁₂ ((lin R).map f).hom ((lin R).map g).hom) (lin_ext R fun _ => lin_ext R fun _ => by simp) x y

lemma swap_mul (x y) : (lin R).map (swap X Y) (mul R X Y x y) = mul R Y X y x :=
  LinearMap.congr_fun₂ (f := (mul R X Y).compr₂ ((lin R).map (swap X Y)).hom) (g := (mul R Y X).flip)
    (lin_ext R fun _ => lin_ext R fun _ => by simp) x y

lemma unit_mul (x) : (lin R).map (unit X) (mul R _ X (linMk R pt) x) = x := by
  induction x using lin_ind <;> simp [*]

lemma assoc_mul (x y z) : (lin R).map (assoc X Y Z) (mul R _ _ (mul R _ _ x y) z) = mul R _ _ x (mul R _ _ y z) := by
  refine LinearMap.congr_fun₂ (f := (mul R X Y).compr₂ (((lin R).map (assoc X Y Z)).hom ∘ₗ (mul R _ _).flip z))
    (g := (mul R _ _).compl₂ ((mul R _ _).flip z)) (lin_ext R fun x => lin_ext R fun y => ?_) x y
  change (lin R).map (assoc X Y Z) (mul R _ _ (mul R _ _ (linMk R x) (linMk R y)) z) = mul R _ _ (linMk R x) (mul R _ _ (linMk R y) z)
  rw [mul_mk]
  induction z using lin_ind <;> simp [*]

def coord (x : X.obj K) (k : K) : (lin R).obj X := linMk R (X.map (ind {k}) x)

lemma linMk_sum [Fintype K] (f : K ⟶ one) (x : X.obj K) : linMk R (X.map f x) = ∑ k, (f.fn k).elim 0 fun _ => coord R x k := by
  classical
  have (s : Finset K) : linMk R (X.map (ind (s : Set K)) x) = ∑ k ∈ s, coord R x k := by
    induction s using Finset.induction with
    | empty => exact left_eq_add.1 (linMk_split R (f := f) (fun k => by simp [ind]) x)
    | insert a s n ih =>
      rw [Finset.sum_insert n, ← ih]
      exact linMk_split R (fun k => by by_cases k = a <;> simp [ind, *]) x
  convert this (Finset.univ.filter fun k => (f.fn k).isSome) using 1
  · congr 4; exact hom_ext fun k => by cases h : f.fn k <;> simp [ind, h]
  · rw [Finset.sum_filter]; congr 1; ext k; cases f.fn k <;> rfl

lemma sum_coord [Fintype K] [Fintype L] (w : L → (lin R).obj X →ₗ[R] M) (u : K ⟶ L) (x : X.obj K) :
    ∑ l, w l (coord R (X.map u x) l) = ∑ k, (u.fn k).elim 0 fun l => w l (coord R x k) := by
  conv_lhs => enter [2, l]; rw [coord, map_map, linMk_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases h : u.fn k with _ | l
  · simp [h]
  · rw [Fintype.sum_eq_single l fun l' n => by simp [h, ind, n.symm]]; simp [h, ind]

theorem isTensorProduct (X Y : GammaSet₂) : IsTensorProduct (mul R X Y) := by
  let fin (K : FinPt) : Fintype K := .ofFinite _
  obtain ⟨μ, hμ⟩ := exists_lift (X := X) (Y := Y) (K := one)
    (fun a b x y f => ∑ i : a, ∑ j : b, ((f.fn (i, j)).elim 0 fun _ => (1 : R)) • (coord R x i ⊗ₜ[R] coord R y j))
    fun a b a' b' u v x y f => by
      dsimp only
      simp only [← tmul_smul, ← tmul_sum]
      refine (sum_coord R (fun i => (TensorProduct.mk R _ _).flip _) u x).trans (Finset.sum_congr rfl fun i _ => ?_)
      rcases h : u.fn i with _ | i'
      · simp [smashMap, h]
      refine congrArg (coord R x i ⊗ₜ[R] ·) ((sum_coord R (fun j => ((f.fn (i', j)).elim 0 fun _ => (1 : R)) • LinearMap.id) v y).trans
        (Finset.sum_congr rfl fun j _ => ?_))
      cases h' : v.fn j <;> simp [smashMap, h, h']
  obtain ⟨φ, hφ⟩ := exists_lin R μ fun K f g k s z => by
    obtain ⟨a, b, x, y, u, rfl⟩ := exists_pair z
    simp only [map_map, hμ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases h : u.fn (i, j) with _ | l
    · simp [h]
    · rcases s l with h' | h' <;> simp [h, h']
  have c1 (X : GammaSet₂) (x : X.obj one) (i) : coord R x i = linMk R x := congrArg _ (map_eq_self _ (hom_ext fun k => by simp [ind]))
  refine (LinearEquiv.ofLinear (re₁₂ := .ids) (re₂₁ := .ids) (lift (mul R X Y)) φ (lin_ext R fun z => ?_)
    (TensorProduct.ext (lin_ext R fun x => lin_ext R fun y => ?_))).bijective
  · obtain ⟨a, b, x, y, u, rfl⟩ := exists_pair z
    rw [LinearMap.comp_apply, hφ, hμ, LinearMap.id_apply, @linMk_sum _ (smash a b) R _ (instFintypeProd a b), Fintype.sum_prod_type]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases u.fn (i, j)
    · simp
    simp only [Option.elim, one_smul, lift.tmul, coord, mul_mk, dot, pair_map, map_map]
    congr 4
    exact hom_ext fun ⟨k, l⟩ => by by_cases h : k = i <;> by_cases h' : l = j <;> simp [ind, smashMap, all, h, h']
  · change φ (mul R X Y (linMk R x) (linMk R y)) = linMk R x ⊗ₜ linMk R y
    rw [mul_mk, hφ, dot, hμ]
    simp [all, c1]

end DayConvolution₂
end ArtinAllFields.GammaSpaceModel

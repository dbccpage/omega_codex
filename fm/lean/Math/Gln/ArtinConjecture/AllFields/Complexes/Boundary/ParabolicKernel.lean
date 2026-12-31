import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.ParabolicFibresLattices
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Bd
open Matrix Ch ArtinAllFields.Cx Lc
open Zeta (homSpaceRep homVertex kernel)
open Zeta.RankOneMeasure (toMat toMat_act)
open Kron (IsTest IsDist kuhn act sumVec directSumGL sumLinearVertex stable)
open ArtinSoluble.Z.K (cob_map)
attribute [-simp] coe_units_inv
variable {p n N₁ N₂ : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)

namespace Loc

def matrixHomeomorph : (Fin N₂ × Fin N₁ → Af K) ≃ₜ Mat K N₁ N₂ := ⟨⟨toMat, fun y i => y i.1 i.2, fun _ => rfl, fun _ => rfl⟩,
  continuous_matrix fun i j => continuous_apply (i, j), continuous_pi fun i => continuous_id.matrix_elem i.1 i.2⟩

theorem matrixHomeomorph_symm_apply (y : Mat K N₁ N₂) (i) : matrixHomeomorph.symm y i = y i.1 i.2 := rfl

theorem matrixHomeomorph_symm_mvMat (γ) (y : Mat K N₁ N₂) : matrixHomeomorph.symm (X.mvMat γ y) = act X.P (homSpaceRep γ) (matrixHomeomorph.symm y) :=
  matrixHomeomorph.symm_apply_eq.2 (toMat_act X γ (matrixHomeomorph.symm y)).symm

theorem homeo_mvMat (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) : IsHomeomorph (X.mvMat γ) := by
  rw [show X.mvMat γ = (matrixHomeomorph.symm.trans (Kron.actHomeo X.P (homSpaceRep γ))).trans matrixHomeomorph from funext fun y => (toMat_act X γ (matrixHomeomorph.symm y)).symm]
  exact Homeomorph.isHomeomorph _

theorem chi_det_homGL_eq_orientation (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) : chi R X (homSpaceRep γ).det = X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) := by
  simp [Side.orientationGenerator, Zeta.RankOneMeasure.det_homSpaceRep, X.cls_emb]

theorem homGL_apply (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (i j) : (homSpaceRep γ).val i j = γ.2.val i.1 j.1 * γ.1⁻¹.val j.2 i.2 := rfl

theorem filtered_iff {V A B : Type} [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] {E : Submodule K V}
    (f : V →ₗ[K] A) (g : V →ₗ[K] B) (L : V → V) (L₁ : A → A) (L₂ : B → B) (st : ∀ x ∈ E, L x ∈ E) {F : Submodule K V × Submodule K V}
    (c : F ≤ (E, E) ∨ (E, E) ≤ F) (hf : ∀ x ∈ E, f x = 0 → x = 0) (hg : ∀ x, g x = 0 ↔ x ∈ E) (h₁ : ∀ x ∈ E, L₁ (f x) = f (L x))
    (h₂ : ∀ x, L₂ (g x) = g (L x)) :
    (∀ x ∈ F.1, L x ∈ F.2) ↔ (∀ x ∈ (F.1 ⊓ E).map f, L₁ x ∈ (F.2 ⊓ E).map f) ∧ ∀ x ∈ (F.1 ⊓ ⊤).map g, L₂ x ∈ (F.2 ⊓ ⊤).map g := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h x m => c.elim (fun c => ?_) fun c => ?_⟩
  · rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨h x m.1, st x m.2⟩, (h₁ x m.2).symm⟩
  · rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨h x m.1, trivial⟩, (h₂ x).symm⟩
  · obtain ⟨y, k, e⟩ := h.1 _ ⟨x, ⟨m, c.1 m⟩, rfl⟩
    exact sub_eq_zero.1 (hf _ (sub_mem k.2 (st x (c.1 m))) (by simp [e, h₁ x (c.1 m)])) ▸ k.1
  · obtain ⟨y, k, e⟩ := h.2 _ ⟨x, ⟨m, trivial⟩, rfl⟩
    exact (F.2.sub_mem_iff_left k.1).1 (c.2 ((hg _).1 (by simp [e, h₂])))

open Kron.AffineCocycles in
theorem stable_of_sum {V J J₁ J₂ : Type} [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] (e : J₁ ⊕ J₂ ≃ J)
    {P : Set (Pl K)} {s : List V} (F F') {y y'} (h : y ∈ stable P (s.map F)) (h' : y' ∈ stable P (s.map F')) :
    sumVec e (y, y') ∈ stable P (s.map fun v => Kron.AffineCocycles.sumSub e (F v) (F' v)) := by
  refine ⟨fun f k => ?_, fun f k => ?_⟩ <;> obtain ⟨a, b, rfl⟩ := exists_sumVec e f <;>
    rw [pair_sum, split_sumVec, mul_add] <;> rw [List.forall_mem_map] at k
  · simp only [mem_sumSub] at k
    rw [h.1 a (List.forall_mem_map.2 fun v m => (k v m).1), h'.1 b (List.forall_mem_map.2 fun v m => (k v m).2), add_zero]
  · replace k (v m x y hx hy) := (dot_sum e _ _).symm.trans (k v m (sumVec e (x, y)) ((mem_sumSub e).2 ⟨hx, hy⟩))
    rw [h.2 a (List.forall_mem_map.2 fun v m x hx => by simpa using k v m x 0 hx (zero_mem _)),
      h'.2 b (List.forall_mem_map.2 fun v m x hx => by simpa using k v m 0 x (zero_mem _) hx), add_zero]

variable (n) in
abbrev Diag : Type := Fin n × Fin n ⊕ Fin 1 × Fin 1

variable (n) in
@[simps apply] def quad : Diag n ⊕ Bool × Fin n ≃ Fin (n + 1) × Fin (n + 1) where
  toFun := Sum.elim (Sum.elim (fun i => (i.1.castSucc, i.2.castSucc)) fun _ => (.last n, .last n))
    fun i => bif i.1 then (i.2.castSucc, .last n) else (.last n, i.2.castSucc)
  invFun x := x.1.lastCases (x.2.lastCases (.inl (.inr (0, 0))) fun j => .inr (false, j)) fun i => x.2.lastCases (.inr (true, i)) fun j => .inl (.inl (i, j))
  left_inv := by simp [LeftInverse]
  right_inv := by simp [Function.RightInverse, LeftInverse, Fin.forall_fin_succ']

def vec (y : LeviMatrix₅ n K) : Diag n → Af K := sumVec (.refl _) (matrixHomeomorph.symm y.1, matrixHomeomorph.symm y.2)

theorem homeo_vec : IsHomeomorph (vec : LeviMatrix₅ n K → _) := (homeo_sumVec K _).comp (matrixHomeomorph.symm.prodCongr matrixHomeomorph.symm).isHomeomorph

variable (X) in
def off : (Fin n → Af K) →+ Bool × Fin n → Af K := .mk' (fun z i => idem (if i.1 = b then X.Pᶜ else X.P) * z i.2) fun _ _ => funext fun _ => mul_add ..

theorem sum_vec (y : LeviMatrix₅ n K) (z) : sumVec (quad n) (vec y, off X b z) = matrixHomeomorph.symm (blockMat X b y z) := by
  refine sum_ext (quad n) (y := fun i => blockMat X b y z i.1 i.2) ?_ ?_ <;> simp only [sumVec_inl, sumVec_inr]
  · simp [vec, sumVec, matrixHomeomorph_symm_apply]
  · cases b <;> simp [off]

section
variable {b} (γ δ : par (endSub n K b))

def lv₁ := ((Sol.toLevi b γ).1, (Sol.toLevi b δ).1)
def lv₂ := ((Sol.toLevi b γ).2, (Sol.toLevi b δ).2)

theorem entries : (∀ i j : Fin n, γ.1.val i.castSucc j.castSucc = (Sol.toLevi b γ).1.val i j) ∧ γ.1.val (.last n) (.last n) = (Sol.toLevi b γ).2.val 0 0 ∧
    ∀ i : Fin n, (if b then γ.1.val (.last n) i.castSucc else γ.1.val i.castSucc (.last n)) = 0 := by
  obtain ⟨w, m, rfl⟩ := Sol.exists_mk γ
  rw [Sol.toLevi_mk]; cases b <;> simp [Sol.mk, mul_apply, Fin.sum_univ_castSucc]

theorem isTri : IsTri (quad n) {i | i.1 = b} (homSpaceRep (γ.1, δ.1)) (directSumGL (.refl _) (homSpaceRep (lv₁ γ δ)) (homSpaceRep (lv₂ γ δ))) := by
  have x := entries γ⁻¹
  have y := entries δ
  constructor
  · refine (quad n).surjective.forall₂.2 ?_
    simp only [Sum.forall, wt_inl, wt_inr]
    cases b <;> simp at x y <;> simp [homGL_apply, x, y]
  · simp only [map_inv, Subgroup.coe_inv] at x
    simp [homGL_apply, Kron.AffineCocycles.directSumGL_val, x.1, x.2.1, y.1, y.2.1, lv₁, lv₂]
    cases b <;> simp at x y <;> simp [x, y]

theorem leviPairVertex_map (v : Kx (n + 1) (n + 1) K) : leviPairVertex b (v.map ((γ.1, δ.1) * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move δ.1))) =
    (leviPairVertex b v).map (Vx.map (lv₁ γ δ * ·) ((CoordSubspace.move (lv₁ γ δ).1).prodMap (CoordSubspace.move (lv₁ γ δ).2)))
      (Vx.map (lv₂ γ δ * ·) ((CoordSubspace.move (lv₂ γ δ).1).prodMap (CoordSubspace.move (lv₂ γ δ).2))) := by
  refine Prod.ext ?_ ?_ <;> refine Vx.ext (by simp [leviPairVertex, Sol.frame_mul, lv₁, lv₂]) (Set.image_comm fun F => Prod.ext ?_ ?_)
  exacts [(Sol.part₁ b).eqv γ _, (Sol.part₁ b).eqv δ _, (Sol.part₂ b).eqv γ _, (Sol.part₂ b).eqv δ _]
end

theorem vec_mv (γ δ) (y : LeviMatrix₅ n K) : vec (X.mvMat γ y.1, X.mvMat δ y.2) = act X.P (directSumGL (.refl _) (homSpaceRep γ) (homSpaceRep δ)) (vec y) := by
  simp only [vec, matrixHomeomorph_symm_mvMat, Kron.AffineCocycles.act_sum]

def diagonalLeviVertex (v : Kx n n K × Kx 1 1 K) : Kron.LVx K (Diag n) := sumLinearVertex (.refl _) (homVertex v.1, homVertex v.2)

theorem infl_diag {v : Kx (n + 1) (n + 1) K} (m : (endSub n K b, endSub n K b) ∈ v.fl) : infl (quad n) {i | i.1 = b} (diagonalLeviVertex (leviPairVertex b v)).2 = (homVertex v).2 := by
  ext l
  let l₁ (i) := l (quad n (.inl (.inl i)))
  let l₂ (i) := l (quad n (.inl (.inr i)))
  show (l₁ ∈ (homVertex (leviPairVertex b v).1).2 ∧ l₂ ∈ (homVertex (leviPairVertex b v).2).2) ∧ (∀ i : Bool × Fin n, i.1 ≠ b → l (quad n (.inr i)) = 0) ↔ _
  have st : (∀ x ∈ endSub n K b, toMat l *ᵥ x ∈ endSub n K b) ↔ ∀ i : Bool × Fin n, i.1 ≠ b → l (quad n (.inr i)) = 0 := by
    refine ⟨fun h => ?_, by cases b <;> simp +contextual [mem_endSub, toMat, mulVec, dotProduct, Fin.sum_univ_castSucc]⟩
    cases b
    · simpa [mem_endSub, toMat] using h (Pi.single (.last n) 1)
    · simpa [mem_endSub, toMat] using fun i : Fin n => h (Pi.single i.castSucc 1)
  simp only [Zeta.RankOneMeasure.mem_homVertex, leviPairVertex, Vx.map_fl, Set.forall_mem_image]
  refine .trans (and_congr_left fun z => ?_) (and_iff_left_of_imp fun h => st.1 (h _ m))
  refine forall₂_and.symm.trans (forall₂_congr fun F hF => .symm ?_)
  have s := st.2 z
  cases b <;> simp at z
  · refine (filtered_iff (LinearMap.funLeft K K fun _ => Fin.last n) (LinearMap.funLeft K K Fin.castSucc) _ (toMat l₂).mulVec (toMat l₁).mulVec s
      (v.chain.total hF m) ?_ ?_ ?_ ?_).trans and_comm <;>
      simp +contextual [mem_endSub, funext_iff, Fin.forall_fin_succ', toMat, mulVec, dotProduct, Fin.sum_univ_castSucc, l₁, l₂, z]
  · refine filtered_iff (LinearMap.funLeft K K Fin.castSucc) (LinearMap.funLeft K K fun _ => Fin.last n) _ (toMat l₁).mulVec (toMat l₂).mulVec s
      (v.chain.total hF m) ?_ ?_ ?_ ?_ <;>
      simp +contextual [mem_endSub, funext_iff, Fin.forall_fin_succ', toMat, mulVec, dotProduct, Fin.sum_univ_castSucc, l₁, l₂, z]

def triFr (g : GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) := homSpaceRep ((ret (par (endSub n K b)) g.1).1, (ret (par (endSub n K b)) g.2).1)

theorem triFr_mul (γ δ : par (endSub n K b)) (g) : triFr b ((γ.1, δ.1) * g) = homSpaceRep (γ.1, δ.1) * triFr b g := by simp [triFr, ret_mul, ← map_mul]

variable (n R X) in
theorem mor : Kron.AffineCocycles.Mor (parSite n R X b) (triSite X.P (chi R X) (quad n) {i | i.1 = b}) (fun v => (homSpaceRep v.g, triFr b v.g, diagonalLeviVertex (leviPairVertex b v))) matrixHomeomorph where
  homeo := matrixHomeomorph.isHomeomorph
  dom := subset_rfl
  allowed _ := List.forall_mem_map.2 fun _ _ => (isTri _ _).tri
  supp {s} a _ z m F := Zeta.RankOneMeasure.stable_of X (by rw [← List.map_congr_left fun v m => infl_diag b (a v m)]; simpa only [triSite, List.map_map, comp_def] using m)
  sym := by
    rintro _ ⟨⟨γ, δ⟩, ⟨hγ, hδ⟩, rfl⟩
    lift γ to par (endSub n K b) using hγ
    lift δ to par (endSub n K b) using hδ
    refine ⟨_, ⟨_, _, isTri γ δ, rfl⟩, (chi_det_homGL_eq_orientation _).symm, toMat_act X _, fun v => ?_⟩
    simp only [Vx.map_g, map_mul, triFr_mul, leviPairVertex_map, diagonalLeviVertex, Prod.map_fst, Prod.map_snd, Zeta.RankOneMeasure.homVertex_map, Kron.AffineCocycles.actVx_sum]

variable {T : List (GL (Fin (n + 1) × Fin (n + 1)) K) → (Diag n → Af K) → Set (Fin n → Af K) → R}

theorem alongFib_vec (s U y) : alongFib (quad n) (off X b) T s (matrixHomeomorph ⁻¹' U) (vec y) = T s (vec y) (blockMat X b y ⁻¹' U) := by
  simp only [alongFib, sum_vec]; rfl

theorem isRadTrace (h : IsFibTrace p X.P (chi R X) (quad n) {i | i.1 = b} (2 * (deg K * n)) (off X b) T) (u : ℤˣ) :
    IsRadTrace X b fun s y V => (u : ℤ) * T (s.map (triFr b)) (vec y) V where
  deg s l := by rw [h.deg _ (by simpa)]; ext; simp
  dist _ _ := (h.dist _ _).const_mul _
  smooth _ V t := ((h.smooth _ V t).comp_continuous homeo_vec.continuous).comp (_ * ·)
  closed s y V t := by rw [ArtinSoluble.Z.K.cob_mul, ← cob_map _ (T · _ V), h.closed _ _ V t, mul_zero]
  tame s y V z t k := by
    rw [h.tame _ _ V z t (funext fun i => (mul_left_comm ..).trans (mul_eq_zero_of_right _ (congrFun k i.2)))]
    congr 2; exact funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
  eqv γ hγ δ hδ s y U t := by
    lift γ to par (endSub n K b) using hγ
    lift δ to par (endSub n K b) using hδ
    have := h.eqv _ _ (isTri γ δ) (s.map (triFr b)) (vec y) _ (List.forall_mem_map.2 fun _ _ => (isTri _ _).tri) (test_pre matrixHomeomorph.isClosedEmbedding t)
    rw [← vec_mv, Kron.AffineCocycles.det_sum, map_mul, show act X.P (homSpaceRep (γ.1, δ.1)) '' (matrixHomeomorph ⁻¹' U) = matrixHomeomorph ⁻¹' (X.mvMat (γ.1, δ.1) '' U) by
      simp only [← Homeomorph.image_symm, Set.image_image, matrixHomeomorph_symm_mvMat]] at this
    simp only [chi_det_homGL_eq_orientation, alongFib_vec, alongRad, List.map_map, comp_def, triFr_mul, mul_left_comm _ ((u : ℤ) : R)] at this ⊢
    exact congrArg (_ * ·) this
  monic := by
    let σ := DistribSMul.toAddMonoidHom (Fin n → Af K) (idem X.P - idem X.Pᶜ)
    have i : Involutive σ := fun z => by simp [σ, smul_smul, mul_sub, sub_mul]
    have fr (w : Fin n → K) : triFr b (rad b w, 1) = homSpaceRep (rad b w, 1) := by
      rw [triFr, ret_val ⟨_, rad_mem_par b w⟩, ret_val (L := par _) ⟨1, one_mem _⟩]
    obtain ⟨t, V, lat, mem, dv⟩ := h.monic _ (σ.comp ArtinSoluble.Z.K.Ad.diag) (fun w => homSpaceRep (rad b w, 1)) (vec 1)
      (i.surjective.denseRange.comp ArtinSoluble.Z.K.Ad.dense_diag (continuous_const_smul (idem X.P - idem X.Pᶜ)))
      (fun w => (quad n).surjective.forall₂.2 (by
        simp only [Sum.forall, wt_inl, wt_inr, homGL_apply, ← rad_neg]
        cases b <;> simp [one_apply, (Fin.castSucc_ne_last _).symm] <;> grind)) (fun w => by
      rw [← (off X b).map_zero, sum_vec, sum_vec, ← matrixHomeomorph_symm_mvMat, Side.mvMat, ← map_inv, ← rad_neg]
      rw [show blockMat X b (1 : LeviMatrix₅ n K) 0 = 1 by simp [blockMat, Md.radMat_eq], map_one, Units.val_one, one_mul, one_mul]
      refine congrArg _ (mat_ext fun v => ?_)
      rw [map_emb, ← rad_neg, show σ.comp ArtinSoluble.Z.K.Ad.diag w = fun i => (idem X.P - idem X.Pᶜ) * algebraMap K _ (w i) from rfl]
      by_cases m : v ∈ X.P <;> cases b <;>
        simp [← Matrix.ext_iff, Fin.forall_fin_succ', m, ArtinSoluble.Z.K.Ad.ev_idem, ev_alg, one_apply, eq_comm]) u
    refine ⟨t, V, lat, mem, ?_⟩
    simp only [Kron.kuhn_const_mul, Kron.kuhn_map _ _ (T · (vec 1) V), fr]
    convert dv.mul_left ((u : ℤ) : R) using 1
    rcases Int.units_eq_one_or u with rfl | rfl <;> push_cast <;> ring

variable (n) in
theorem diag_prod (κ : X.KroneckerData R) : ∃ (u : ℤˣ) (h : LeviKernel₃ n K R), h [] = 0 ∧ (∀ s, IsDist .univ (h s)) ∧
    (∀ s W, s ≠ [] → IsTest .univ W → (∀ y ∈ W, vec y ∉ stable X.P (s.map fun v => (diagonalLeviVertex v).2)) → h s W = 0) ∧
    (∀ (γ : GeneralLinearOver K n × GeneralLinearOver K n) (δ : GeneralLinearOver K 1 × GeneralLinearOver K 1) s W, IsTest .univ W → X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) * X.orientationGenerator R (X.emb δ.1) (X.emb δ.2) *
      h (List.map (Prod.map (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2))) (Vx.map (δ * ·) ((CoordSubspace.move δ.1).prodMap (CoordSubspace.move δ.2)))) s)
        (Prod.map (X.mvMat γ) (X.mvMat δ) '' W) = h s W) ∧
    ∀ s W, IsTest .univ W → κ.c _ (List.map (diagonalLeviVertex ·, 0) s) (vec '' W) = (u : ℤ) * prodKer (kernel κ n n) (kernel κ 1 1) s W + cob (h · W) s := by
  obtain ⟨u, h, co, eq⟩ := κ.prod _ _ (Diag n) (.refl _)
  let S := (Kron.aff (Fin n × Fin n) X.P (chi R X)).prod (Kron.aff (Fin 1 × Fin 1) X.P (chi R X))
  let φ (v : Kx n n K × Kx 1 1 K) : Kron.Vx K _ × Kron.Vx K _ := ((homVertex v.1, 0), (homVertex v.2, 0))
  let o : LeviMatrix₅ n K ≃ₜ _ := matrixHomeomorph.symm.prodCongr matrixHomeomorph.symm
  have al' {φ : Kx n n K × Kx 1 1 K → Kron.Vx K _ × Kron.Vx K _} (s : List _) (a : ∀ v, (φ v).1.2 = 0 ∧ (φ v).2.2 = 0) : S.allowed (s.map φ) := by
    constructor <;> rw [List.map_map] <;> exact allowed_map (fun u v => by simp only [Function.comp_apply, a, Kron.AffineCocycles.along_zero]) s
  have al (s) := al' (φ := φ) s fun _ => ⟨rfl, rfl⟩
  have te {W} (t : IsTest .univ W) : IsTest S.dom W := t.of_sub fun _ _ => ⟨trivial, trivial⟩
  have dh (s : List _) := dist_image o.isHomeomorph ((co.dist _ (al s)).mono fun _ _ => ⟨trivial, trivial⟩)
  refine ⟨u, fun s W => h (s.map φ) (o '' W), funext fun _ => congrFun co.nil _, dh, fun s W ne t z => ?_, fun γ δ s W t => ?_, fun s W t => ?_⟩
  · refine co.supp _ _ (al s) (te (test_image o.isHomeomorph t)) (Set.disjoint_left.2 ?_)
    rintro _ ⟨y, m, rfl⟩ ⟨a, b⟩
    rw [List.map_map] at a b
    exact z y m (stable_of_sum _ _ _ (supp_map (φ := Prod.fst ∘ φ) (fun _ _ => Kron.AffineCocycles.along_zero) ne a)
      (supp_map (φ := Prod.snd ∘ φ) (fun _ _ => Kron.AffineCocycles.along_zero) ne b))
  · have t₀ := test_image o.isHomeomorph t
    have t₁ := test_image (e := Prod.map (act X.P (homSpaceRep γ)) id) ((Kron.actHomeo _ _).isHomeomorph.prodMap .id) t₀
    refine .trans (.trans ?_ (congrArg (_ * ·) (co.sym _ (.inr ⟨_, .inl ⟨homSpaceRep δ, rfl⟩, rfl⟩) _ _ ?_ (te t₁))))
      (co.sym _ (.inl ⟨_, .inl ⟨homSpaceRep γ, rfl⟩, rfl⟩) _ _ (al s) (te t₀))
    · simp only [Set.image_image, List.map_map, ← chi_det_homGL_eq_orientation, ← mul_assoc]
      refine congrArg _ (congrArg₂ h (List.map_congr_left fun v _ => ?_) (Set.image_congr' fun y => Prod.ext (matrixHomeomorph_symm_mvMat γ y.1) (matrixHomeomorph_symm_mvMat δ y.2)))
      simp [φ, Zeta.RankOneMeasure.homVertex_map]
    · rw [List.map_map]; exact al' s (by simp [φ])
  have k (N) := Zeta.RankOneMeasure.kernel_cocycle (N₁ := N) (N₂ := N) X κ
  refine fibrewiseCupProduct_of_rect (dimX K 1) (n := deg K * n * n) (c := fun s => kernel κ n n (s.map Prod.fst)) (c' := fun s => kernel κ 1 1 (s.map Prod.snd)) _
    (fun _ => (k n).dist _ trivial) (fun _ => (k 1).dist _ trivial) (fun _ _ => (k n).deg _ (by simpa)) (fun _ _ => (k 1).deg _ (by rwa [List.length_map]))
    (dist_image homeo_vec ((κ.cocycle _).dist _ (allowed_map (fun _ _ => Kron.AffineCocycles.along_zero) s))) dh (fun U U' a b => ?_) t
  have := eq _ _ _ (al s) (test_pre matrixHomeomorph.isClosedEmbedding a) (test_pre matrixHomeomorph.isClosedEmbedding b)
  rw [show (matrixHomeomorph ⁻¹' U) ×ˢ (matrixHomeomorph ⁻¹' U') = o '' U ×ˢ U' from (o.image_eq_preimage_symm (U ×ˢ U')).symm, Set.image_image,
    show Fintype.card (Fin n × Fin n) * deg K = deg K * n * n by simp; ring] at this
  simp only [cob_map, ← List.map_take, ← List.map_drop, List.map_map,
    show Kron.sumVertex (.refl _) ∘ φ = (diagonalLeviVertex ·, 0) from funext fun _ => Prod.ext rfl (Kron.AffineCocycles.sumRat_zero _), kernel] at this ⊢
  exact this

end Loc
open Loc

theorem exists_radTrace [NeZero n] (κ : X.KroneckerData R) (nil : IsNilpotent (p : R)) : ∃ T, IsRadTrace X b T ∧
    (parSite n R X b).IsExact (kernel κ _ _ - inflKer X b T (prodKer (kernel κ n n) (kernel κ 1 1))) := by
  obtain ⟨T, hT, ex⟩ := locality (g := 2 * (deg K * n)) κ nil (quad n) {i | i.1 = b} (by simp; ring) (off X b)
    (LeftInverse.isEmbedding (f := fun x i => x (true, i) + x (false, i)) (fun z => funext fun i => by cases b <;> simp [off, ← add_mul, idem_compl])
      (by fun_prop) (continuous_pi fun i => continuous_const.mul (continuous_apply i.2)))
    (subset_antisymm (Set.range_subset_iff.2 fun z => (mem_fibre _).2 fun i => by by_cases e : i.1 = b <;> simp [off, ← mul_assoc, e]) fun x m =>
      ⟨fun i => x (true, i) + x (false, i), funext fun ⟨c, i⟩ => by
        refine .trans ?_ ((mem_fibre _).1 m _)
        have := And.intro (m.1 (b, i) rfl) (m.2 (!b, i) (by simp))
        cases b <;> cases c <;> simp at this <;> simp [off, mul_add, this]⟩)
  obtain ⟨u, h, h₀, dh, supp, sym, eq⟩ := diag_prod n κ
  have rt := isRadTrace b hT u
  have key (s U y) : alongFib (quad n) (off X b) T (List.map (triFr b) s) (matrixHomeomorph ⁻¹' U) (Loc.vec y) =
      ((u : ℤ) : R) • alongRad X b (fun s y V => (u : ℤ) * T (s.map (triFr b)) (Loc.vec y) V) s U y := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [alongFib_vec, alongRad]
  generalize (fun s y V => (u : ℤ) * T (List.map (triFr b) s) (Loc.vec y) V) = T' at rt key
  let k (s : List (Kx (n + 1) (n + 1) K)) := alongRad X b T' (s.map Vx.g)
  have ce := Md.isClosedEmbedding_blockMat (n := n) (X := X) (b := b)
  have sch (s U) (t : IsTest .univ U) : IsSch .univ (k s U) := isSchwartz_measure_fibre (fun _ => (rt.dist _ _).empty) (rt.smooth _) (test_pre ce t)
  have co : (parSite n R X b).IsCochain (fibrewiseCupProduct (2 * (deg K * n)) (fun s => h (s.map (leviPairVertex b))) k) := by
    refine fibrewiseCupProduct_cochain _ rfl (fun s t a le v m => a v (le m)) h₀ (fun _ => dh _) sch (fun s y => dist_pre ce (dist_slice (rt.dist _ y) y))
      (fun s a t le ne r U W _ j w sub => supp _ W (by simpa) w fun y m st => sub m ?_) ?_
    · refine (congrArg (T' _ y) (Set.eq_empty_of_forall_notMem (s := blockMat X b y ⁻¹' U) fun z m => Set.disjoint_left.1 j m fun F sh => ?_)).trans (rt.dist _ y).empty
      refine (mor n R X b).supp (s := t) (fun v m => a v (le m)) ne (matrixHomeomorph.symm (blockMat X b y z)) ?_ F fun v m => sh v (le m)
      rw [← sum_vec]
      simp only [triSite, List.map_map] at st ⊢
      exact sum_mem_stable _ ne _ st ((mem_fibre _).2 fun i => by by_cases e : i.1 = b <;> simp [off, ← mul_assoc, e])
    · rintro _ ⟨⟨γ, δ⟩, ⟨hγ, hδ⟩, rfl⟩
      lift γ to par (endSub n K b) using hγ
      lift δ to par (endSub n K b) using hδ
      refine ⟨homeo_mvMat _, _, X.orientationGenerator R (X.emb (lv₁ γ δ).1) (X.emb (lv₁ γ δ).2) * X.orientationGenerator R (X.emb (lv₂ γ δ).1) (X.emb (lv₂ γ δ).2),
        (homeo_mvMat (X := X) (lv₁ γ δ)).prodMap (homeo_mvMat (X := X) (lv₂ γ δ)), fun s W w => ?_, fun s U y _ t => ?_⟩
      · simpa only [List.map_map, comp_def, leviPairVertex_map] using sym (lv₁ γ δ) (lv₂ γ δ) (s.map (leviPairVertex b)) W w
      · have := rt.eqv γ γ.2 δ δ.2 (s.map Vx.g) y U t
        simp only [k, List.map_map] at this ⊢
        exact this
  refine ⟨T', rt, exact_comb (exact_pull (mor n R X b) ex) ⟨_, co, fun _ _ _ _ => rfl⟩ 1 (u : ℤ) fun s U a t => ?_⟩
  have dL (s : List (Kx n n K × Kx 1 1 K)) : IsDist .univ fun W => κ.c _ (s.map (diagonalLeviVertex ·, 0)) (Loc.vec '' W) :=
    dist_image homeo_vec ((κ.cocycle _).dist _ (allowed_map (fun _ _ => Kron.AffineCocycles.along_zero) s))
  have z (N s) := ((Zeta.RankOneMeasure.kernel_cocycle (N₁ := N) (N₂ := N) X κ).dist s trivial).empty
  have l := fibrewiseCupProduct_left (s := s) (k := k) (c := fun s W => κ.c _ ((s.map (leviPairVertex b)).map (diagonalLeviVertex ·, 0)) (Loc.vec '' W)) (h := fun s => h (s.map (leviPairVertex b)))
    (c' := fun s => prodKer (kernel κ n n) (kernel κ 1 1) (s.map (leviPairVertex b))) (2 * (deg K * n)) (u : ℤ) h₀ (fun _ => dh _)
    (fun _ => by simp [prodKer, cup, z, integ_zero]) (sch · U t)
    (fun s y => (cob_map _ (T' · y _) s).symm.trans (rt.closed _ y _ (test_slice (test_pre ce t) y))) fun s W w => by rw [eq _ W w, cob_map]
  have uu : ((u : ℤ) : R) * (u : ℤ) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have fin {x y i c D : R} (l : y = (u : ℤ) * i + c) (d : D = x - ((u : ℤ) : R) • y) : x - i = 1 * D + (u : ℤ) * c := by
    rw [d, l, smul_eq_mul]; linear_combination i * uu
  refine fin l (congrArg₂ (· - ·) (congrArg (κ.c _ · _) ?_) ?_)
  · exact List.map_map.trans (List.map_congr_left fun v m => Prod.ext (Prod.ext rfl (infl_diag b (a v m))) rfl)
  · rw [fibrewiseCupProduct, ← integ_smul (dL _) (sch _ U t), cup, ← integ_image homeo_vec.surjective]
    simp only [k, ← key, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]
    rfl

end ArtinAllFields.Bd

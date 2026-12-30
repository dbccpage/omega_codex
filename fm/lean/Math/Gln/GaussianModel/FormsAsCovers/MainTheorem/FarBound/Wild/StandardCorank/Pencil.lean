import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.RankDescent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SubmoduleHull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GradedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.HallTypes

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Transport.Frame FormsAsCovers.Language Finset
open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R P Q κ : Type} [Ring R] [BigLength R] [Fintype P] [Fintype Q]

variable (R) in
abbrev pts : Spaces R ⥤ ModuleCat.{0} R := (isFinite R).ι ⋙ points R

theorem rk_matrix {S : P → Spaces R} {T : Q → Spaces R} (u : ∀ p q, S p ⟶ T q) (e : κ ≃ Q) : (rk fun p k => (pts R).map (u p (e k))).toReal = rank (biproduct.matrix u) := by
  have t {P : Type} [Fintype P] (S : P → Spaces R) (v) : ∑ p, (pts R).map (biproduct.ι S p) ((pts R).map (biproduct.π S p) v) = v := by
    have := congrArg (pts R).map (biproduct.total (f := S))
    rw [Functor.map_sum, (pts R).map_id] at this; simp only [Functor.map_comp] at this
    simpa using congr($this v)
  have x : ⨆ p, ((pts R).map (biproduct.ι S p)).hom.range = ⊤ := top_unique fun v _ => t S v ▸ Submodule.sum_mem_iSup fun _ => ⟨_, rfl⟩
  have y : ⨅ k, ((pts R).map (biproduct.π T (e k))).hom.ker = ⊥ := bot_unique fun v m => t T v ▸ sum_eq_zero <|
    e.surjective.forall.2 fun k _ => (congrArg _ ((Submodule.mem_iInf _).1 m k)).trans (map_zero _)
  rw [rk_eq (fun p => ((pts R).map (biproduct.matrix u)).hom ∘ₗ ((pts R).map (biproduct.ι S p)).hom) (fun k => ((pts R).map (biproduct.π T (e k))).hom) fun p k v => by
    rw [← biproduct.matrix_components u p, biproduct.components, Functor.map_comp, Functor.map_comp]; rfl]
  simp only [LinearMap.range_comp, ← Submodule.map_iSup]
  rw [x, y, Submodule.map_top, ← erank_eq]
  exact (congrArg _ (erank_points _)).trans (ENNReal.toReal_ofReal (rank_nonneg _))

theorem matrix_near {S S' : P → Spaces R} {T T' : Q → Spaces R} (u : ∀ p q, S p ⟶ T q) (i : ∀ p, S' p ⟶ S p) (o : ∀ q, T q ⟶ T' q) {w : ∀ p q, S' p ⟶ T' q} {e : ℝ}
    (a : ∀ p, len (S p) ≤ rank (i p) + e) (b : ∀ q, len (T q) ≤ rank (o q) + e) (eq : ∀ p q, i p ≫ u p q ≫ o q = w p q) :
    |rank (biproduct.matrix u) - rank (biproduct.matrix w)| ≤ (Fintype.card P + Fintype.card Q) * e := by
  rw [show biproduct.matrix w = biproduct.map i ≫ biproduct.matrix u ≫ biproduct.map o by simp [biproduct.matrix_map, biproduct.map_matrix, eq]]
  have x := rank_frobenius (biproduct.map i) (𝟙 _) (biproduct.matrix u ≫ biproduct.map o)
  have y := rank_frobenius (biproduct.matrix u) (𝟙 _) (biproduct.map o)
  have a := sum_le_sum (s := univ) fun p _ => a p; have b := sum_le_sum (s := univ) fun q _ => b q
  simp only [Category.comp_id, Category.id_comp, rank_of_epi (𝟙 _), rank_biproduct_map, len_biproduct, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at x y a b
  rw [abs_of_nonneg (sub_nonneg.2 ((rank_comp_le_right ..).trans (rank_comp_le_left ..)))]; linarith

theorem mat_mem {I : Type*} {Γ : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {X : ∀ i, Spaces (R i)} {ω : ∀ i, Γ → End (X i)} {𝒲 : Submodule ℝ (I → ℝ)}
    (h : ∀ p, (fun i => Words.typeOf (ω i) p) ∈ 𝒲) : ∀ b : Matrix Q P (FreeRing Γ), (fun i => rank (Hall.mat (FreeRing.lift (ω i)) b)) ∈ 𝒲 := by
  refine Fintype.induction_empty_option (P := fun Q _ => ∀ b : Matrix Q P _, (fun i => rank (Hall.mat (FreeRing.lift (ω i)) b)) ∈ 𝒲) (fun Q _ _ e k b => ?_) (fun b => ?_) (fun Q _ k b => ?_) Q
  · let _ := Fintype.ofEquiv _ e.symm
    convert k (b <| e ·) using 2
    exact (rk_matrix _ e).symm.trans (rk_matrix (fun p q => Hall.act _ (b (e q) p)) (.refl _))
  · convert 𝒲.zero_mem with i
    rw [show Hall.mat _ b = 0 from biproduct.hom_ext _ _ nofun]; simp
  convert add_mem (h ⟨b none, (b <| some ·)⟩) (k (b <| some ·)) using 2 with i
  refine sub_eq_iff_eq_add.1 (.trans ?_ (Hall.rank_solved ..).symm)
  congr; ext (_ | _) <;> rfl

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

theorem block_near {α : Type} {M : α → GrMod 𝒜 (Spaces R)} (φ : ∀ u v, M u ⟶ M v) {X T : Spaces R} {row : X ⟶ X} {snd : X ⟶ T} {a b : G} {e : ℝ} (fix : row ≫ snd = snd)
    (inj : rank row ≤ rank snd + e) (i : ∀ v, X ⟶ (M v).obj a) (o : ∀ v, (M v).obj b ⟶ T) (hi : ∀ v, len ((M v).obj a) ≤ rank (i v) + e)
    (ho : ∀ v, len ((M v).obj b) ≤ rank (o v) + e) (u : P → α) (v : Q → α) (y mem) (w : P → Q → (X ⟶ X))
    (eq : ∀ p q, i _ ≫ ((M (u p)).act a b (y p q) ≫ (φ _ (v q)).app b) ≫ o _ = w p q ≫ snd) :
    |(Block.rank (M := fun v => (rowModuleFunctor R 𝒜).obj (M v)) ⟨(u ·, a), (v ·, b), y, mem⟩ fun u v => (rowModuleFunctor R 𝒜).map (φ u v)).toReal - rank (biproduct.matrix (w · · ≫ row))| ≤
      2 * ((Fintype.card P + Fintype.card Q) * e) := by
  have pos : 0 ≤ e := by linarith [fix ▸ rank_comp_le_left row snd]
  have h₁ := matrix_near (w · · ≫ factorThruImage row) (fun _ => 𝟙 _) (fun _ => Limits.image.ι _) (w := (w · · ≫ row)) (e := 0) (by simp [rank_of_mono]) (by simp [rank_of_mono]) (by simp)
  have h₂ := matrix_near (w · · ≫ factorThruImage row) (fun _ => 𝟙 _) (fun _ => Limits.image.ι _ ≫ snd) (w := (w · · ≫ snd)) (e := e) (by simp [rank_of_mono, pos])
    (fun _ => by rwa [← rank_of_mono (Limits.image.ι _), ← rank_epi_comp (factorThruImage _), ← rank_epi_comp (factorThruImage _) (_ ≫ snd), Limits.image.fac_assoc,
      Limits.image.fac, fix]) (by simp [fix])
  have h₃ := matrix_near _ (i <| u ·) (o <| v ·) (fun _ => hi _) (fun _ => ho _) eq
  rw [← rk_matrix _ (.refl Q)] at h₃
  simp only [(pts R).map_comp] at h₃
  rw [abs_sub_comm] at h₂
  exact (dist_triangle4 (α := ℝ) ..).trans ((add_le_add_three h₃ h₂ h₁).trans (by linarith))

open MvPolynomial Robustness.Ranks in
theorem span_le (M : GrMod 𝒜 (Spaces R)) (c : G) {a b} (ha : (r : ℤ) • 𝔸.h + c = a) (hb : (r + 1 : ℤ) • 𝔸.h + c = b) :
    𝔤 ⊤ (⨆ k, (((rowModuleFunctor R 𝒜).obj M).act a b (𝔸.x k)).hom.range) ≤ .ofReal (koszulHomologyLength₃ 𝔸 M c) := by
  have mem (k : Fin (r + 1)) : X k ∈ spaceDeg r (r + 1 - r) := by simpa using! (space r).mem k
  suffices ∀ N : GrMod (spaceDeg r) (ModuleCat.{0} R), 𝔤 ⊤ (⨆ k, (N.act r (r + 1) (X k)).hom.range) ≤ tot N (r + 1) by
    subst ha hb
    refine le_of_eq_of_le (congrArg _ (iSup_congr fun k => congrArg LinearMap.range (congrArg ModuleCat.Hom.hom ?_))) ((this (onRay 𝔸 c |>.obj M)).trans tot_onRay.le)
    exact .symm (((((rowModuleFunctor R 𝒜).obj M).twist c).restrict_act _ _ 𝔸.toSpace.mem (mem k)).trans (congrArg _ (by simp [toSpace, Axes.cen])))
  intro N
  set W := ⨆ k, (N.act r (r + 1) (X k)).hom.range
  let Z : Products.GradedSubmodules N := ⟨fun n => ⨅ y, W.comap (N.act n (r + 1) y).hom, fun a b x v m => by
    induction x using DirectSum.Decomposition.inductionOn (spaceDeg r) with
    | zero => simp
    | add _ _ p q => exact Submodule.mem_comap.2 (by rw [map_add]; exact add_mem (Submodule.mem_comap.1 p) q)
    | @homogeneous d x =>
      obtain rfl | ne := eq_or_ne d (b - a)
      · exact (Submodule.mem_iInf _).2 fun y => by simpa [← N.act_comp x.2] using (Submodule.mem_iInf _).1 m (y * x)
      · simp [N.act_of_ne (a := a) (b := b) x.2 (by omega)]⟩
  have top : Z.1 r = ⊤ := top_unique <| le_iInf fun y v _ => by
    induction y using MvPolynomial.induction_on with
    | C a => rw [N.act_of_ne (isWeightedHomogeneous_C _ a : _ ∈ spaceDeg r 0) (by omega)]; simp
    | add _ _ p q => exact Submodule.mem_comap.2 (by rw [map_add]; exact W.add_mem p q)
    | mul_X _ k _ => rw [mul_comm, ← N.act_comp' (mem k)]; exact Submodule.mem_iSup_of_mem k ⟨_, rfl⟩
  have := erank_app_succ_le (M := N) (N := Products.GradedSubmodules.quot Z) ⟨fun n => ModuleCat.ofHom (Z.1 n).mkQ, fun _ _ _ => rfl⟩
  have e n : erank (ModuleCat.ofHom (Z.1 n).mkQ) = 𝔤 ⊤ (Z.1 n) := by erw [erank_eq, QuaternionForms.Gauge.range_left]; exact congrArg _ (Z.1 n).ker_mkQ
  erw [e, e, top] at this
  exact le_trans (QuaternionForms.Gauge.anti_right _ (Y' := Z.1 (r + 1)) (iInf_le_of_le 1 (by simp))) (by simpa using this)

theorem exists_boundary [Module ℝ G] (A : Rich 𝔸) {n : ℕ} (l : r ≤ n) {x} (m : x ∈ 𝒜 (n • 𝔸.h + 𝔸.h)) :
    ∃ w : FormsAsCovers.Sheaf.KoszulIndex r → B, (∀ T, w T ∈ 𝒜 (n • 𝔸.h)) ∧ ∀ T, ∑ j ∈ T, Koszul.sign j T • (𝔸.x j * w (T.erase j)) = if T = univ then x else 0 := by
  obtain ⟨w, e⟩ := (FormsAsCovers.Sheaf.kos_exact (𝔸 := 𝔸) (M := Grand.selfMod 𝒜) (g := 0) (n := n) (a := n • 𝔸.h) (fun k => A.good (by simpa using nsmul_mem A.mem k))
    (by omega) (by simp) rfl rfl (Pi.single univ ⟨x, m⟩)).1 <|
    funext fun T => by simp only [FormsAsCovers.Sheaf.kos_apply, fun j => Pi.single_eq_of_ne (M := fun _ => 𝒜 (n • 𝔸.h + 𝔸.h)) (ne_of_mem_of_not_mem' (mem_univ j) (T.notMem_erase j)).symm]
                       exact sum_eq_zero fun _ _ => (congrArg _ (map_zero _)).trans (smul_zero _)
  refine ⟨(w · |>.1), (w · |>.2), fun T => ?_⟩
  have := congrArg Subtype.val (congrFun e T)
  rw [FormsAsCovers.Sheaf.kos_apply, AddSubmonoidClass.coe_finsetSum, Pi.single_apply, apply_ite Subtype.val] at this
  exact (sum_congr rfl fun j _ => congrArg (Koszul.sign j T • ·) (Grand.selfMod_act (by simpa using 𝔸.mem j) _).symm).trans this

end FormsAsCovers.Summit.Far.Standard

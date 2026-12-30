import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.ScalarVariables
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Independence
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

namespace FormsAsCovers.Cover.Model
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Function Filter Topology Finset
open Submodule (span subset_span)
open FormsAsCovers.Powers (IsFree)
open scoped Pointwise ENNReal
variable {F G G' E ι : Type} [OpField F] [OpField G] [OpField G'] [Fintype ι] {j : F →ₒ G} {j' : F →ₒ G'}

def Independent (j : F →ₒ G) (x : E → G) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃e : ι → E⦄, Injective e → ∀ y (c : Matrix ι ι F),
  (∀ b, y ∣ ∑ a, x (e a) * j (c a b)) → Mx.rk c ≤ Fintype.card ι * ‖y‖

theorem Independent.Rk_le {x : E → G} (h : Independent j x) {S : Finset E} {y} {Z : Submodule Fᵐᵒᵖ (S → F)} (l : ∀ v ∈ Z, y ∣ ∑ a : S, x a * j (v a)) :
    Rk Z ⊥ ≤ .ofReal (#S * ‖y‖) := Rk.le_of_fg fun _ le g => by
  obtain ⟨c, rfl⟩ := Mx.exists_eq_img g
  grw [Mx.Rk_img, h Subtype.val_injective y c fun b => l _ (le (Mx.col_mem c b)), Fintype.card_coe]

theorem isFree_iff [Consts F G] {x : E → G} : IsFree F x ↔ Independent (emb F G) x := by
  classical
  refine ⟨fun h ι _ e inj y c d => ?_, fun h S a y => ?_⟩
  · have a := h (univ.image e) 1 y
    have b := Rk_le_of_relations (K := F) (V := x ∘ e) (Y := ideal F y) (c := c) fun b => mem_ideal.2 (d b)
    simp only [Pi.one_apply, map_one, mul_one, norm_one, sum_const, card_image_of_injective _ inj, coe_image, coe_univ, Set.image_univ, ← Set.range_comp] at a
    have le : Mx.rk c ≤ Fintype.card ι := by simpa [Rk_top_pi] using show Rk (Mx.img c) ⊥ ≤ Rk ⊤ ⊥ from Rk.mono_left le_top
    grw [b, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add (sub_nonneg.2 le) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (sub_nonneg.2 le) (by positivity))] at a
    simp only [card_univ, nsmul_eq_mul] at a; linarith
  let L := comb F fun k : S => x k
  refine le_trans (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg, S.sum_attach fun k => ‖a k‖ₑ]) <|
    (Rk.triangle (.pi .univ fun k : S => img (a k)) ((ideal F y).comap L) ⊥).trans (add_le_add ?_ ((h.Rk_le (y := y) fun _ m => by exact m).trans (by simp)))
  rw [← Rk.map_left, ← Submodule.iSup_map_single]
  exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.2
    (img_le.2 (Submodule.mem_comap.2 (Submodule.mem_comap.2 (subset_span ⟨k, k.2, by simp [L, Pi.single_apply, apply_ite]⟩))))))

variable [AddCommGroup E] [Module ℚ E]

theorem exists_folner (A : Finset E) {c : ℝ} (l : 1 < c) : ∃ T S : Finset E, (0 : ℝ) < #T ∧ #S ≤ c * #T ∧ ∀ a ∈ A, ∀ t ∈ T, a + t ∈ S := by
  classical
  let f (a : A) : span ℚ (A : Set E) := ⟨a, subset_span a.2⟩
  obtain ⟨g, mem⟩ := exists_grid (univ.image f)
  obtain ⟨a, m⟩ := (eventually_all.2 fun a => g.mem (mem (f a) (by simp))).exists
  obtain ⟨J, le⟩ := ((g.tendsto a 0).eventually_le_const l).exists
  refine ⟨(g.box J).map (.subtype _), (g.box (a + J)).map (.subtype _), by rw [card_map]; exact g.card_pos J, by simpa using (div_le_iff₀ (g.card_pos _)).1 le,
    fun b i => forall_mem_map.2 fun t k => mem_map_of_mem _ (g.add (m ⟨b, i⟩) k)⟩

theorem Independent.norm_le {x : AddChar E G} {x' : AddChar E G'} (h : Independent j x) (h' : Independent j' x') (c : ∀ k s, Commute (x k) s)
    (c' : ∀ k s, Commute (x' k) s) (p : E →₀ F) : ‖p.sum fun k a => j' a * x' k‖ ≤ ‖p.sum fun k a => j a * x k‖ := by
  classical
  refine (le_iff_forall_one_lt_le_mul₀ (norm_nonneg _)).2 fun r l => ?_
  obtain ⟨T, S, pos, le, sub⟩ := exists_folner p.support l
  let L : (T → F) →ₗ[Fᵐᵒᵖ] S → F := .pi fun s => comb F fun t : T => p (s - t)
  have eq {G : Type} [OpField G] (j : F →ₒ G) {x : AddChar E G} (c : ∀ k s, Commute (x k) s) (v) :
      ∑ s : S, x s * j (L v s) = (p.sum fun k a => j a * x k) * ∑ t : T, x t * j (v t) := by
    simp only [show ∀ s, L v s = ∑ t : T, p (s - t) * v t from fun _ => rfl, map_sum, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun t _ => ?_)
    rw [S.sum_coe_sort fun s => x s * j (p (s - t) * v t), Finsupp.sum, sum_mul]
    exact (sum_of_injOn (· + t.1) (add_left_injective _).injOn (sub · · t t.2) (fun s _ n => by simp_all [← sub_eq_add_neg])
      fun k _ => by simp [AddChar.map_add_eq_mul, mul_assoc, (c _ (j _)).left_comm]).symm
  generalize e : (p.sum fun k a => j' a * x' k) = q
  obtain ⟨w, reg⟩ := OpField.regular q
  have a := h.Rk_le (Z := L.range) (by rintro _ ⟨v, rfl⟩; exact ⟨_, eq j c v⟩)
  have b := h'.Rk_le (Z := L.ker) (y := 1 - w * q) fun v (z : L v = 0) => ⟨∑ t : T, x' t * j' (v t), by rw [sub_mul, mul_assoc, ← e, ← eq j' c', z]; simp⟩
  have := (Rk.triangle ⊤ L.ker ⊥).trans (add_le_add ((Rk.range_left ..).ge.trans a) b)
  have n : ‖w * q‖ = ‖q‖ := (rank_mul_le_right ..).antisymm (by simpa [← mul_assoc, reg] using rank_mul_le_right q (w * q))
  rw [Rk_top_pi, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    rank_one_sub (by rw [mul_assoc, ← mul_assoc q, reg]), n, Fintype.card_coe] at this
  grw [le] at this
  exact le_of_mul_le_mul_left (by linarith) pos

variable (K : Type) [OpField K] [Consts K F] (F E)

structure Scalars where
  G : Type
  [field : OpField G]
  [consts : Consts K G]
  [consts' : Consts F G]
  [points : HasPoints K G]
  x : AddChar E G
  scalar (g : 𝔖) (φ) : g • x φ = x φ
  adjoins : Adjoins K F x
  ext {φ ψ : G →ₒ G} : (∀ a, φ (emb F G a) = ψ (emb F G a)) → (∀ k, φ (x k) = ψ (x k)) → φ = ψ
  lift (σ : F →ₒ F) {f : E →+ E} : Injective f → ∃ φ : G →ₒ G, (∀ a, φ (emb F G a) = emb F G (σ a)) ∧ ∀ k, φ (x k) = x (f k)

attribute [instance] Scalars.field Scalars.consts Scalars.consts' Scalars.points

instance [HasPoints K F] [Algebra ℚ F] : Nonempty (Scalars F E K) := by
  obtain ⟨R, _, _, _, y, pts, tower, scalar, free⟩ := exists_many K F E
  choose s eq using fun φ => exists_scalar (scalar · φ)
  obtain ⟨G, _, k, t, i, gen, old, new⟩ := exists_adjoin (emb F R) s
  replace old (a) : i (k a) = emb F R a := DFunLike.congr_fun old a
  replace new (φ) : i (algebraMap _ G (t φ)) = y φ := by rw [← OpHom.algebraMap_scalar, new, eq]
  let x : AddChar E G := ⟨(algebraMap _ G <| t ·), i.injective (by simp [new]), fun _ _ => i.injective (by simp [new, AddChar.map_add_eq_mul])⟩
  have comm (φ s) : Commute (x φ) s := Algebra.commutes (t φ) s
  have fix (g : 𝔖) (φ) : g • x φ = x φ := smul_scalar ..
  replace new (φ) : i (x φ) = y φ := new φ
  replace gen : GaussianFoundations.Laurent.Generates (Sum.elim k x) := gen
  clear_value x
  replace free : Independent k x := fun ι _ e inj z c d => by simpa using isFree_iff.1 free inj (i z) c fun b => by simpa [old, new] using map_dvd i (d b)
  let _ : Consts F G := ⟨k⟩
  let _ : Consts K G := ⟨k.comp (emb K F)⟩
  have const (a) : i (emb K G a) = emb K R a := (old _).trans (tower a)
  have : Serves K G := ⟨fun g T z c h => (pts.out g T (i <| z ·) c h).imp fun θ => .imp_right <| .imp_right fun e n =>
    i.injective (show i (emb K G θ * _) = i (_ * emb K G θ) by simp only [map_mul, const, map_smul]; exact e n)⟩
  have : HasPoints K G := .of_power ((Power.diag late).comp i) fun a => congrArg (Power.diag late) (const a)
  refine ⟨G, x, fix, ⟨fun _ => rfl, isFree_iff.2 free⟩, fun a b => GaussianFoundations.Laurent.Generates.ext gen (Sum.forall.2 ⟨a, b⟩), fun σ f inj => ?_⟩
  let val (j : F →ₒ G) (f : E →+ E) : AddMonoidAlgebra F E →+* G := AddMonoidAlgebra.liftNCRingHom j.toRingHom (x.compAddMonoidHom f).toMonoidHom fun _ _ => (comm ..).symm
  have single (j f φ a) : val j f (.single φ a) = j a * x (f φ) := AddMonoidAlgebra.liftNC_single ..
  obtain ⟨φ, e⟩ := GaussianFoundations.Laurent.Generates.extend (a := val k (.id E))
    (fun φ N h => gen φ N (Sum.forall.2 ⟨fun a => by simpa [single] using h (.single 0 a), fun k => by simpa [single] using h (.single k 1)⟩))
    (val (k.comp σ) f) AddMonoidAlgebra.singleZeroRingHom k (k.comp σ) (by simp [single]) (fun p => by
      have other : Independent (k.comp σ) (x.compAddMonoidHom f) := fun ι _ e a z c d => Mx.rk_map (φ := σ) σ.rank_map c ▸ free (inj.comp a) z (c.map σ) d
      exact (free.norm_le other comm (fun _ => comm _) p.coeff).antisymm (other.norm_le free (fun _ => comm _) comm p.coeff)) fun g p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ a b => obtain ⟨⟨p, a⟩, q, b⟩ := a, b; exact ⟨p + q, by simp [a, b]⟩
      | single φ a => exact ⟨.single φ (g • a), by simp [single, fix]⟩
  exact ⟨φ, fun a => by simpa [single] using! e (.single 0 a), fun k => by simpa [single] using e (.single k 1)⟩

end FormsAsCovers.Cover.Model

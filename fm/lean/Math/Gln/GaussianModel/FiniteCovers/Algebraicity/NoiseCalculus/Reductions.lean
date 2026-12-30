import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Rank
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Defs

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Index Model Model.Noise

variable {I : Index} {X : Primes} {A B C : Carrier I} {S : Type*} [Plots I S] {n : I.N}

def Carrier.Hom.sumOfComponentHoms (n : I.N) (f : I.N → A.Hom B) : (A.pow n).Hom B := .sum n fun j => (f j).comp (.eval A n j)

theorem Carrier.Hom.sumOfComponentHoms_single {F : Elements I} [F.Separated] {f : I.N → A.Hom B} {j} (lt : j < n) (x : F.E A)
    (hf : Internal f := by fun_prop) : sumOfComponentHoms n f (single A n j x) = f j x := by
  rw [sumOfComponentHoms, Hom.sum, comp_app, ← total_single lt (f j x)]
  refine congrArg _ (pow_ext fun k h => ?_)
  rw [eval_pi h _]
  by_cases e : k = j <;> simp [e, lt]

theorem Model.Noise.map_sumOfComponentHoms {M : Model I} {Y : I.N → M.Noise A} {f : I.N → A.Hom B} (hY : Internal Y := by fun_prop)
    (hf : Internal f := by fun_prop) : (pi n Y).map (.sumOfComponentHoms n f) = Noise.iSup n fun j => (Y j).map (f j) :=
  (Noise.map_iSup _).trans <| eq_of_forall_ge_iff fun _ => by
    rw [Noise.iSup_le_iff, Noise.iSup_le_iff]
    exact forall₂_congr fun j lt => by simp [le_iff, Hom.sumOfComponentHoms_single lt _ hf]

theorem Carrier.Widths.exists_frame (w : A.Widths) (t : I.K) : ∃ (n : I.N) (v : I.N → I.K) (f : A.Hom ((int I).pow n))
    (g : ((int I).pow n).Hom A), Internal v ∧ (∀ (F : Elements I) (y : F.E _), f (g y) = y) ∧
    ∀ M : Model I, M.box w t = (Noise.pi n fun j => M.β (v j)).map g := by
  obtain ⟨n, c, f, g, hc, gf, fg, e, all⟩ := A.exists_frame
  have hv : Internal fun k => w.val (c k) := (hc.map fun i j => j.elim 0 (w.out i)).internal_of_is fun _ => w.is_val _
  refine ⟨n, fun k => w.val (c k) + t, f, g, hv.add (internal_const t), fg, fun M => Noise.ext fun x => ?_⟩
  have : x ∈ M.box w t ↔ f x ∈ Noise.pi n fun k => M.β (w.val (c k) + t) := by
    rw [mem_box_iff, Noise.mem_pi (hv.add (internal_const t)).β]
    refine ⟨fun h k lt => e k lt _ x ▸ h _, fun h j => ?_⟩
    obtain o | ⟨k, lt, o⟩ := all j
    · rw [Hom.proj_none o]; exact zero_mem _
    · rw [← (w.is_val (c k)).unique (w.is_val j) (o.mono fun i o => by rw [o]),
        ← Hom.app_congr (f := .proj A (c k)) (o.mono fun i o x => by rw [Hom.proj_out, Hom.proj_out, o]), ← e k lt]
      exact h k lt
  exact this.trans ⟨fun h => Noise.mem_map.2 ⟨_, h, gf _ x⟩, fun h => by obtain ⟨y, m, rfl⟩ := Noise.mem_map.1 h; rwa [fg]⟩

namespace Internal
variable {T : Reductions I X} {p : S → I.P} {δ : S → I.K} {γ : Option X.G}

@[fun_prop] theorem hat {Y : S → T.gen.Noise A} (h : Internal Y) : Internal fun x => T.hat (Y x) :=
  T.internal_hat.comp h
@[fun_prop] theorem internal_mrk_dim {Y : S → T.loc.Noise A} (hp : Internal p) (hδ : Internal δ) (h : Internal Y) :
    Internal fun x => (T.marking₂ (p x) γ (δ x)).dim (Y x) := (T.internal_reductionRank γ).comp₂ hp (hδ.prodMk h)
@[fun_prop] theorem internal_mrk_gap {Y Z : S → T.loc.Noise A} (hp : Internal p) (hδ : Internal δ) (h : Internal Y) (k : Internal Z) :
    Internal fun x => (T.marking₂ (p x) γ (δ x)).gap (Y x) (Z x) := (hp.internal_mrk_dim hδ (h.noise_internal_sup₂ k)).sub (hp.internal_mrk_dim hδ k)

end Internal

namespace Pretheory
variable (T : Pretheory I X)

def loss (p : I.P) (γ : Option X.G) (δ : I.K) (f : A.Hom B) (Y : T.gen.Noise A) (Z : T.gen.Noise B) : I.K :=
  T.rk.dim (Y.map f ⊔ Z) - (T.marking₂ p γ δ).dim ((T.hat Y).map f ⊔ T.hat Z)

class IsImage (Z : T.loc.Noise B) : Prop where
  out : ∃ (A : Carrier I) (f : A.Hom B) (Y : T.gen.Noise A), Z = (T.hat Y).map f

end Pretheory

@[fun_prop] theorem Internal.loss {T : Reductions I X} {p : S → I.P} {γ} {δ : S → I.K} {f : S → A.Hom B} {Y : S → T.gen.Noise A}
    {Z : S → T.gen.Noise B} (hp : Internal p) (hδ : Internal δ) (hf : Internal f) (h : Internal Y) (k : Internal Z) :
    Internal fun x => T.loss (p x) γ (δ x) (f x) (Y x) (Z x) := by unfold Pretheory.loss; fun_prop

namespace Reductions
variable (T : Reductions I X)

instance : T.gen.Faithful := ⟨fun h => T.rk_faithful (h _)⟩
instance : T.loc.Faithful := ⟨fun h => T.reductionRank_faithful fun _ _ _ => h _⟩

section
variable {Y Z : T.gen.Noise A}

theorem le_iff_gap : Y ≤ Z ↔ T.rk.gap Y Z ≤ 0 :=
  ⟨fun h => (T.rk.gap_of_le h).le, fun h => T.rk_faithful (h.antisymm (T.rk.gap_nonneg ..))⟩
theorem eq_of_dim_le (h : Y ≤ Z) (k : T.rk.dim Z ≤ T.rk.dim Y) : Y = Z :=
  h.antisymm (T.le_iff_gap.2 (by rwa [T.rk.gap_of_ge h, sub_nonpos]))
theorem eq_of_le_of_mrk_dim_le {Y Z : T.loc.Noise A} (h : Y ≤ Z) (k : ∀ p γ δ, (T.marking₂ p γ δ).dim Z ≤ (T.marking₂ p γ δ).dim Y) : Y = Z :=
  h.antisymm (T.reductionRank_faithful fun p γ δ => (Rank.gap_nonneg ..).antisymm' (by rw [Rank.gap_of_ge _ h, sub_nonpos]; exact k p γ δ))
@[gcongr] theorem hat_mono (h : Y ≤ Z) : T.hat Y ≤ T.hat Z := by simpa using T.hat_map (f := .id A) (map_id.trans_le h)
theorem hat_le_β {Y : T.gen.Noise (int I)} {w} (h : Y ≤ T.gen.β w) : T.hat Y ≤ T.loc.β w := (T.hat_mono h).trans_eq (T.hat_β w)
theorem smul_hat_le {N : I.Z} (h : N • Y ≤ Z) : N • T.hat Y ≤ T.hat Z := T.hat_map h

end

section
variable (p : I.P) (γ : Option X.G) (δ : I.K) (f : A.Hom B) (Y Y' : T.gen.Noise A) (Z : T.gen.Noise B)

@[simp] theorem dim_hat : (T.marking₂ p γ δ).dim (T.hat Y) = T.rk.dim Y := T.reductionRank_hat p γ δ Y
@[simp] theorem hat_beta (w) : T.hat (T.gen.β w) = T.loc.β w := T.hat_β w
theorem map_hat_le : (T.hat Y).map f ≤ T.hat (Y.map f) := T.hat_map le_rfl
@[simp] theorem hat_bot : T.hat (⊥ : T.gen.Noise A) = ⊥ := (T.eq_of_le_of_mrk_dim_le bot_le (by simp)).symm

@[simp] theorem hat_smul (N : I.Z) : T.hat (N • Y) = N • T.hat Y := by
  by_cases h : N = 0
  · simp [h]
  · exact (T.eq_of_le_of_mrk_dim_le (T.smul_hat_le le_rfl) (by simp [Rank.dim_smul _ _ h])).symm

@[simp] theorem hat_prod : T.hat (Y.prod Z) = (T.hat Y).prod (T.hat Z) :=
  (T.eq_of_le_of_mrk_dim_le (Y := Noise.prod _ _) (Z := T.hat (Y.prod Z))
    (sup_le (T.hat_map le_sup_left) (T.hat_map le_sup_right)) (by simp)).symm

theorem hat_pi {Y : I.N → T.gen.Noise A} (hY : Internal Y := by fun_prop) : T.hat (.pi n Y) = .pi n fun j => T.hat (Y j) := by
  refine (T.eq_of_le_of_mrk_dim_le ?_ fun p γ δ => ?_).symm
  · exact Noise.iSup_le fun j lt => T.hat_map (Noise.le_iSup (fun j => (Y j).map (.single A n j)) lt)
  · rw [dim_hat, Rank.dim_pi _ _ _, Rank.dim_pi _ _ _]; simp

theorem app_eq_on_hat {Y : T.gen.Noise A} {f g : A.Hom B} (h : ∀ x ∈ Y, f x = g x) : ∀ x ∈ T.hat Y, f x = g x := by
  simpa [sub_eq_zero] using map_le_iff.1 (T.hat_map (f := f - g) (Y := Y) (Z := ⊥) (map_le_iff.2 (by simpa [sub_eq_zero])))

theorem hat_map_of_inverse (g : B.Hom A) (h : ∀ x ∈ Y, g (f x) = x) : T.hat (Y.map f) = (T.hat Y).map f := by
  have k := T.app_eq_on_hat (Y := Y) (f := g.comp f) (g := .id A) (by simpa)
  refine (T.eq_of_le_of_mrk_dim_le (T.map_hat_le f Y) fun p γ δ => ?_).symm
  rw [dim_hat, Rank.dim_map_of_injective _ fun x m e => by simpa [e] using (h x m).symm,
    Rank.dim_map_of_injective _ fun x m e => by simpa [e] using (k x m).symm, dim_hat]

@[simp] theorem hat_box (w : A.Widths) (t) : T.hat (T.gen.box w t) = T.loc.box w t := by
  obtain ⟨n, v, f, g, hv, inv, e⟩ := w.exists_frame t
  rw [e, e, T.hat_map_of_inverse g _ f fun x _ => inv _ x, T.hat_pi]; simp

theorem le_hat_sup : T.hat Y ⊔ T.hat Y' ≤ T.hat (Y ⊔ Y') := sup_le (T.hat_mono le_sup_left) (T.hat_mono le_sup_right)
theorem hat_inf_le : T.hat (Y ⊓ Y') ≤ T.hat Y ⊓ T.hat Y' := le_inf (T.hat_mono inf_le_left) (T.hat_mono inf_le_right)
theorem hat_pull_le : T.hat (Y.pull f Z) ≤ (T.hat Y).pull f (T.hat Z) :=
  le_pull_iff.2 ⟨T.hat_mono pull_le, T.hat_map (le_pull_iff.1 le_rfl).2⟩

theorem gap_hat_le : (T.marking₂ p γ δ).gap (T.hat Y) (T.hat Y') ≤ T.rk.gap Y Y' := by
  simpa [Rank.gap] using (T.marking₂ p γ δ).mono (T.le_hat_sup Y Y')
theorem gap_map_hat_le : (T.marking₂ p γ δ).gap ((T.hat Y).map f) (T.hat Z) ≤ T.rk.gap (Y.map f) Z :=
  (Rank.gap_mono _ (T.map_hat_le f Y) le_rfl).trans (T.gap_hat_le ..)

theorem gap_none (Y Z : T.loc.Noise A) :
    Fintype.card X.G * (T.marking₂ p none δ).gap Y Z = ∑ γ, (T.marking₂ p (some γ) δ).gap Y Z := by
  simp only [Rank.gap, mul_sub, T.reductionRank_none, Finset.sum_sub_distrib]
theorem gap_le_none (Y Z : T.loc.Noise A) : (T.marking₂ p γ δ).gap Y Z ≤ Fintype.card X.G * (T.marking₂ p none δ).gap Y Z := by
  rcases γ with _ | γ
  · exact le_mul_of_one_le_left (Rank.gap_nonneg ..) (by exact_mod_cast Fintype.card_pos)
  · rw [gap_none]; exact Finset.single_le_sum (f := fun γ => (T.marking₂ p (some γ) δ).gap Y Z) (fun _ _ => Rank.gap_nonneg ..) (by simp)

theorem defect_eq (s) : T.defect s δ f Y Z = s.family.mean fun p => T.loss p none δ f Y Z := by
  unfold Pretheory.defect Pretheory.loss; rw [Family.mean_sub _, Family.mean_const]
theorem loss_eq_gap : T.loss p γ δ f Y Z = T.rk.gap (Y.map f) Z - (T.marking₂ p γ δ).gap ((T.hat Y).map f) (T.hat Z) := by
  simp [Pretheory.loss, Rank.gap]
theorem loss_eq_sup : T.loss p γ δ f Y Z = (T.marking₂ p γ δ).gap (T.hat (Y.map f ⊔ Z)) ((T.hat Y).map f ⊔ T.hat Z) := by
  rw [Rank.gap_of_ge _ (sup_le (T.hat_map le_sup_left) (T.hat_mono le_sup_right)), dim_hat, Pretheory.loss]
theorem loss_eq_pull : T.loss p γ δ f Y Z = (T.marking₂ p γ δ).gap ((T.hat Y).pull f (T.hat Z)) (T.hat (Y.pull f Z)) := by
  simp [loss_eq_gap, Rank.gap_map_eq, Rank.gap_of_ge _ (T.hat_pull_le f Y Z)]
theorem loss_nonneg : 0 ≤ T.loss p γ δ f Y Z := by rw [loss_eq_sup]; apply Rank.gap_nonneg
theorem defect_nonneg (s) : 0 ≤ T.defect s δ f Y Z := by
  rw [defect_eq]; exact Family.mean_nonneg _ fun _ _ => T.loss_nonneg ..
theorem loss_le_none : T.loss p γ δ f Y Z ≤ Fintype.card X.G * T.loss p none δ f Y Z := by
  simp only [loss_eq_sup]; apply gap_le_none
theorem loss_anti : Antitone fun δ => T.loss p γ δ f Y Z := fun δ δ' h => sub_le_sub_left
  (by simpa [map_coprod] using T.reductionRank_mono p γ (f.coprod (.id B)) (Y.prod Z) h) _

end

instance (Y : T.gen.Noise A) : T.IsImage (T.hat Y) := ⟨_, .id A, Y, map_id.symm⟩
instance (w) : T.IsImage (T.loc.β w) := T.hat_β w ▸ inferInstance
instance : T.IsImage (⊥ : T.loc.Noise A) := T.hat_bot (A := A) ▸ inferInstance
instance (Z : T.loc.Noise A) (f : A.Hom B) [T.IsImage Z] : T.IsImage (Z.map f) :=
  let ⟨_, g, Y, e⟩ := ‹T.IsImage Z›; ⟨_, f.comp g, Y, by rw [e, map_map]⟩
instance (Z : T.loc.Noise A) (N : I.Z) [T.IsImage Z] : T.IsImage (N • Z) := by rw [Noise.smul_def]; infer_instance
instance (Z Z' : T.loc.Noise A) [T.IsImage Z] [T.IsImage Z'] : T.IsImage (Z ⊔ Z') :=
  let ⟨_, g, Y, e⟩ := ‹T.IsImage Z›; let ⟨_, g', Y', e'⟩ := ‹T.IsImage Z'›
  ⟨_, g.coprod g', Y.prod Y', by rw [hat_prod, map_coprod, e, e']⟩
instance (Z : T.loc.Noise A) (Z' : T.loc.Noise B) [T.IsImage Z] [T.IsImage Z'] : T.IsImage (Z.prod Z') := by
  unfold Noise.prod; infer_instance

theorem isImage_iSup {Y : I.N → T.gen.Noise A} {f : I.N → A.Hom B} (hY : Internal Y := by fun_prop)
    (hf : Internal f := by fun_prop) : T.IsImage (.iSup n fun j => (T.hat (Y j)).map (f j)) :=
  ⟨_, .sumOfComponentHoms n f, .pi n Y, by rw [T.hat_pi, map_sumOfComponentHoms]⟩

section
variable (p : I.P) (γ : Option X.G) {δ δ' : I.K} (Z : T.loc.Noise A) [T.IsImage Z]

theorem dim_mono_depth (h : δ ≤ δ') : (T.marking₂ p γ δ).dim Z ≤ (T.marking₂ p γ δ').dim Z := by
  obtain ⟨_, f, Y, rfl⟩ := ‹T.IsImage Z›
  exact T.reductionRank_mono p γ f Y h

theorem image_mono (K : T.gen.Noise A) (h : δ ≤ δ') : (T.marking₂ p γ δ).gap Z (T.hat K) ≤ (T.marking₂ p γ δ').gap Z (T.hat K) := by
  simpa [Rank.gap] using T.dim_mono_depth p γ (Z ⊔ T.hat K) h

theorem coker_anti {Y : T.gen.Noise A} (le : Z ≤ T.hat Y) (h : δ ≤ δ') :
    (T.marking₂ p γ δ').gap (T.hat Y) Z ≤ (T.marking₂ p γ δ).gap (T.hat Y) Z := by
  simpa only [Rank.gap_of_ge _ le, dim_hat, sub_le_sub_iff_left] using T.dim_mono_depth p γ Z h

end
end Reductions
end FiniteCoverTheory.DivisibilityMarkings

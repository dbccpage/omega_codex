import Gln.GaussianModel.AllRanks.Variety.Systems
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Submodule MulOpposite
open scoped ENNReal

variable {K R V W ι κ : Type} [OpField K] [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem gauge_range (G : Gauge R) (fin : G (⊤ : Submodule R V) ⊥ ≠ ∞) (φ : K →+* Module.End R V) (x : K) :
    G (LinearMap.range (φ x)) ⊥ = .ofReal ‖x‖ * G (⊤ : Submodule R V) ⊥ := by
  have f (X : Submodule R V) : G X ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (G.mono_left le_top)
  have left (x y) : LinearMap.range (φ (x * y)) ≤ LinearMap.range (φ x) := map_mul φ x y ▸ LinearMap.range_comp_le_range ..
  have := RamanujanBound.rank_unique (r := fun x => (G (LinearMap.range (φ x)) ⊥).toReal) (fun x y => ENNReal.toReal_mono (f _) (G.mono_left (left x y)))
    (fun x y => ENNReal.toReal_mono (f _) (by simpa [Module.End.mul_eq_comp, LinearMap.range_comp] using G.map_le (φ x) (LinearMap.range (φ y)) ⊥))
    (fun {a b} i j p q => by
      have s : LinearMap.range (φ (a + b)) = LinearMap.range (φ a) ⊔ LinearMap.range (φ b) := le_antisymm (map_add φ a b ▸ LinearMap.range_add_le ..)
        (sup_le (by simpa only [add_mul, i, q, add_zero] using left (a + b) a) (by simpa only [add_mul, j, p, zero_add] using left (a + b) b))
      have t : LinearMap.range (φ a) ⊓ LinearMap.range (φ b) = ⊥ := bot_unique fun v ⟨⟨y, e⟩, z, k⟩ => by
        rw [mem_bot, ← e, ← i, map_mul, Module.End.mul_apply, e, ← k, ← Module.End.mul_apply, ← map_mul, p]; simp
      rw [← ENNReal.toReal_add (f _) (f _), ← G.sup_add_inf bot_le, s, t]; simp) x
  rw [← ENNReal.ofReal_toReal (f (LinearMap.range _)), this, mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal (f _), map_one,
    Module.End.one_eq_id, LinearMap.range_id]

theorem gauge_map (G : Gauge R) {X : Submodule R V} (fin : G X ⊥ ≠ ∞) (φ : K →+* Module.End R V) (h : ∀ a, ∀ v ∈ X, φ a v ∈ X) (x : K) :
    G (X.map (φ x)) ⊥ = .ofReal ‖x‖ * G X ⊥ := by
  have := gauge_range (V := X) G (by simpa) (.mk' ⟨⟨fun a => (φ a).restrict (h a), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp) x
  rw [Gauge.top_bot_subtype, ← G.map_eq X.injective_subtype, Submodule.map_bot] at this
  rw [← this]; congr 1
  exact Submodule.ext fun _ => ⟨fun ⟨v, m, e⟩ => ⟨_, ⟨⟨v, m⟩, rfl⟩, e⟩, by rintro ⟨_, ⟨v, rfl⟩, e⟩; exact ⟨v, v.2, e⟩⟩

theorem exists_quasi {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module Kᵐᵒᵖ M] [Module Kᵐᵒᵖ N] [Module.Finite Kᵐᵒᵖ M] [IsLat K N]
    (f : M →ₗ[Kᵐᵒᵖ] N) : ∃ g : N →ₗ[Kᵐᵒᵖ] M, ∀ x, f (g (f x)) = f x := by
  have fg : (LinearMap.range f).FG := fg_range f
  obtain ⟨C, c, -⟩ := (saturated_iff_fg.2 fg).exists_isCompl
  have := IsLat.of_fg fg
  obtain ⟨g, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨g ∘ₗ projectionOnto _ _ c.symm, fun x => ?_⟩
  rw [LinearMap.comp_apply, projectionOnto_apply_left c.symm ⟨f x, x, rfl⟩]; exact congr(($e ⟨f x, x, rfl⟩).1)

variable {N N' : Submodule Kᵐᵒᵖ (ι → K)} {F : Finset ι}

def Seen (N : Submodule Kᵐᵒᵖ (ι → K)) (F : Finset ι) : Prop := ∀ ξ ∈ N, (∀ i ∈ F, ξ i = 0) → ξ = 0

theorem Seen.mono (h : Seen N F) (l : N' ≤ N) : Seen N' F := fun ξ m => h ξ (l m)

theorem exists_cols [Fintype κ] (f : (κ → K) →ₗ[Kᵐᵒᵖ] ι → K) : ∃ w : κ → ι → K, (∀ k, w k ∈ LinearMap.range f) ∧ ∀ ξ i, ∑ k, w k i * ξ k = f ξ i := by
  obtain ⟨a, rfl⟩ := Mx.exists_lin f
  exact ⟨fun k i => a i k, Mx.col_mem a, fun _ _ => rfl⟩

theorem Seen.exists_section (h : Seen N F) (g : N.FG) : ∃ s : (F → K) →ₗ[Kᵐᵒᵖ] ι → K, (∀ x, s x ∈ N) ∧ ∀ ξ ∈ N, s (ξ ·) = ξ := by
  have := Module.Finite.iff_fg.2 g
  obtain ⟨s, e⟩ := exists_quasi (LinearMap.funLeft Kᵐᵒᵖ K (Subtype.val : F → ι) ∘ₗ N.subtype)
  exact ⟨N.subtype ∘ₗ s, fun _ => (s _).2, fun ξ m => sub_eq_zero.1 (h _ (sub_mem (s _).2 m) fun i k => sub_eq_zero.2 (congrFun (e ⟨ξ, m⟩) ⟨i, k⟩))⟩

theorem Seen.exists_frame (h : Seen N F) (g : N.FG) : ∃ w : F → ι → K, (∀ k, w k ∈ N) ∧ ∀ ξ ∈ N, ∀ i, ∑ k, w k i * ξ k = ξ i := by
  obtain ⟨s, m, e⟩ := h.exists_section g
  obtain ⟨w, r, k⟩ := exists_cols s
  exact ⟨w, fun i => (r i).elim fun _ e => e ▸ m _, fun ξ n i => by rw [k, e ξ n]⟩

variable (φ : K →+* Module.End R V)

def vec (ξ : ι → K) : V →ₗ[R] ι → V := .pi fun i => φ (ξ i)

@[simp] theorem vec_apply (ξ : ι → K) (v i) : vec φ ξ v i = φ (ξ i) v := rfl

def moduleProduct (N : Submodule Kᵐᵒᵖ (ι → K)) : Submodule R (ι → V) := ⨆ ξ ∈ N, LinearMap.range (vec φ ξ)

def moduleProductPullback (Y : Submodule R (ι → V)) : Submodule Kᵐᵒᵖ (ι → K) where
  carrier := {ξ | ∀ v, vec φ ξ v ∈ Y}
  zero_mem' _ := by convert Y.zero_mem; ext; simp
  add_mem' a b v := by convert add_mem (a v) (b v); ext; simp
  smul_mem' c _ a v := by convert a (φ c.unop v) using 1; ext; simp

theorem gc_moduleProduct : GaloisConnection (moduleProduct (ι := ι) φ) (moduleProductPullback φ) := fun _ _ =>
  iSup₂_le_iff.trans ⟨fun h ξ m v => h ξ m ⟨v, rfl⟩, fun h _ m _ ⟨v, e⟩ => e ▸ h m v⟩

variable {φ}

theorem vec_mem {ξ} (m : ξ ∈ N) (v) : vec φ ξ v ∈ moduleProduct φ N := (gc_moduleProduct φ).le_u_l N m v

theorem moduleProduct_le_iff {Y} : moduleProduct φ N ≤ Y ↔ ∀ ξ ∈ N, ∀ v, vec φ ξ v ∈ Y := gc_moduleProduct φ N Y

theorem moduleProduct_span_le_iff {s : Set (ι → K)} {Y} : moduleProduct φ (span _ s) ≤ Y ↔ ∀ ξ ∈ s, ∀ v, vec φ ξ v ∈ Y := (gc_moduleProduct φ _ Y).trans span_le

theorem moduleProduct_ext (f g : (ι → V) →ₗ[R] W) {y} (m : y ∈ moduleProduct φ N) (h : ∀ ξ ∈ N, ∀ v, f (vec φ ξ v) = g (vec φ ξ v)) : f y = g y :=
  moduleProduct_le_iff (Y := LinearMap.eqLocus f g).2 h m

theorem sum_vec_eq_of_mem_moduleProduct {w : F → ι → K} (h : ∀ ξ ∈ N, ∀ i, ∑ k, w k i * ξ k = ξ i) {y} (m : y ∈ moduleProduct φ N) : ∑ k, vec φ (w k) (y k) = y := by
  simpa using moduleProduct_ext (∑ k, vec φ (w k) ∘ₗ .proj k.1) .id m fun ξ m v => funext fun i => by simpa using congr(φ $(h ξ m i) v)

theorem Seen.eq_zero (h : Seen N F) (g : N.FG) {y} (m : y ∈ moduleProduct φ N) (z : ∀ i ∈ F, y i = 0) : y = 0 := by
  obtain ⟨w, -, e⟩ := h.exists_frame g
  rw [← sum_vec_eq_of_mem_moduleProduct e m]; simp [z]

variable (φ) in
theorem exists_on [Fintype κ] (f : (κ → K) →ₗ[Kᵐᵒᵖ] ι → K) : ∃ g : (κ → V) →ₗ[R] ι → V, ∀ ξ v, g (vec φ ξ v) = vec φ (f ξ) v := by
  obtain ⟨w, -, e⟩ := exists_cols f
  exact ⟨∑ k, vec φ (w k) ∘ₗ .proj k, fun ξ v => by ext; simp [← e]⟩

theorem Seen.mem_moduleProduct_inf_ker [Fintype κ] (h : Seen N F) (fg : N.FG) (f : (ι → K) →ₗ[Kᵐᵒᵖ] κ → K) (g : (ι → V) →ₗ[R] κ → V)
    (e : ∀ ξ v, g (vec φ ξ v) = vec φ (f ξ) v) {y} (m : y ∈ moduleProduct φ N) (z : g y = 0) : y ∈ moduleProduct φ (N ⊓ LinearMap.ker f) := by
  obtain ⟨s, mem, sec⟩ := h.exists_section fg
  obtain ⟨t, q⟩ := exists_quasi (f ∘ₗ s)
  obtain ⟨u, k⟩ := exists_on φ (s ∘ₗ t)
  suffices moduleProduct φ N ≤ (moduleProduct φ (N ⊓ LinearMap.ker f)).comap (.id - u ∘ₗ g) by simpa [z] using this m
  refine moduleProduct_le_iff.2 fun ξ m v => mem_comap.2 ?_
  convert vec_mem (φ := φ) (N := N ⊓ LinearMap.ker f) (ξ := ξ - s (t (f ξ))) ⟨sub_mem m (mem _), by simpa [sec ξ m, sub_eq_zero] using (q (ξ ·)).symm⟩ v
  ext; simp [e, k]

theorem Seen.moduleProduct_inf (h : Seen (N ⊔ N') F) (a : N.FG) (b : N'.FG) : moduleProduct φ N ⊓ moduleProduct φ N' ≤ moduleProduct φ (N ⊓ N') := fun y m => by
  obtain ⟨s, mem, sec⟩ := (h.mono le_sup_right).exists_section b
  let r := LinearMap.funLeft Kᵐᵒᵖ K (Subtype.val : F → ι)
  obtain ⟨g, e⟩ := exists_on φ (.id - r ∘ₗ s)
  have k (ξ v) : (g ∘ₗ .funLeft R V Subtype.val) (vec φ ξ v) = vec φ (((.id - r ∘ₗ s) ∘ₗ r) ξ) v := e (r ξ) v
  have := (h.mono le_sup_left).mem_moduleProduct_inf_ker a _ _ k m.1 (moduleProduct_ext _ 0 m.2 fun ξ n v => by rw [k]; ext; simp [show s (r ξ) = ξ from sec ξ n])
  refine (gc_moduleProduct φ).monotone_l (le_inf inf_le_left fun ξ n => ?_) this
  rw [sub_eq_zero.1 (h (ξ - s (r ξ)) (sub_mem (mem_sup_left n.1) (mem_sup_right (mem _))) fun i k => congrFun n.2 ⟨i, k⟩)]; exact mem _

variable (G : Gauge R) (fin : G (⊤ : Submodule R V) ⊥ ≠ ∞)
include fin

theorem gauge_moduleProduct_le (N N' : Submodule Kᵐᵒᵖ (ι → K)) : G (moduleProduct φ N) (moduleProduct φ N') ≤ G (⊤ : Submodule R V) ⊥ * Rk N N' := by
  rw [show N = ⨆ ξ : N, Kᵐᵒᵖ ∙ ξ.1 by rw [← span_range_eq_iSup]; simp, (gc_moduleProduct φ).l_iSup, ← one_mul (G (⨆ _, _) _)]
  refine Variety.gauge_compare fun ξ t => ?_
  rw [show t.sup (fun ξ => moduleProduct φ (Kᵐᵒᵖ ∙ ξ.1)) ⊔ moduleProduct φ N' = moduleProduct φ (t.sup (Kᵐᵒᵖ ∙ ·.1) ⊔ N') by
    simp only [Finset.sup_eq_iSup, (gc_moduleProduct φ).l_iSup, (gc_moduleProduct φ).l_sup]]
  generalize _ ⊔ N' = Y
  have : Nonempty {a : K // op a • ξ.1 ∈ Y} := ⟨0, by simp⟩
  rw [one_mul, Rk_span, iInf_subtype', ENNReal.mul_iInf (by simp [fin])]
  refine le_iInf fun ⟨a, m⟩ => ?_
  calc _ ≤ G (LinearMap.range (vec φ ξ.1)) (moduleProduct φ Y) := G.mono_left (moduleProduct_span_le_iff.2 (by simp))
    _ ≤ G ⊤ (LinearMap.range (φ a)) := (G.range_left ..).trans_le (G.anti_right (by
      rintro _ ⟨v, rfl⟩; rw [mem_comap]; convert vec_mem (φ := φ) m v using 1; ext; simp))
    _ = _ := (ENNReal.add_left_inj (ne_top_of_le_ne_top fin (G.mono_left (le_top (a := LinearMap.range (φ a)))))).1 <| by
      rw [G.add_of_le le_top bot_le, gauge_range G fin, mul_comm (ENNReal.ofReal _), ← mul_add, ← ENNReal.ofReal_add (sub_nonneg.2 (rkOf_le_one _)) (by simp),
        show rkOf a = ‖a‖ from rfl]; simp

theorem Seen.gauge_moduleProduct_bot (h : Seen N F) (g : N.FG) : G (moduleProduct φ N) ⊥ = G (⊤ : Submodule R V) ⊥ * Rk N ⊥ := by
  classical
  refine le_antisymm (by simpa [(gc_moduleProduct φ).l_bot] using gauge_moduleProduct_le (φ := φ) G fin N ⊥) ?_
  let A := N.map (LinearMap.funLeft Kᵐᵒᵖ K (Subtype.val : F → ι))
  have a : Rk A ⊥ = Rk N ⊥ := by
    rw [Gauge.map_bot, ← Gauge.self_inf]; exact congrArg _ (bot_unique fun ξ m => h ξ m.1 fun i k => congrFun m.2 ⟨i, k⟩)
  have b : G (moduleProduct φ A) ⊥ ≤ G (moduleProduct φ N) ⊥ := le_trans (G.mono (moduleProduct_le_iff.2 (by rintro _ ⟨ξ, m, rfl⟩ v; exact ⟨_, vec_mem m v, rfl⟩)) (by simp))
    (G.map_le (.funLeft R V (Subtype.val : F → ι)) _ _)
  have c : moduleProduct φ (⊤ : Submodule Kᵐᵒᵖ (F → K)) = ⊤ := top_unique fun y _ => by
    convert sum_mem (t := .univ) fun k _ => vec_mem (φ := φ) (mem_top (x := Pi.single k (1 : K))) (y k)
    ext i; rw [Finset.sum_apply, Fintype.sum_eq_single i (by simp +contextual)]; simp
  have d : G (⊤ : Submodule R (F → V)) ⊥ = G (⊤ : Submodule R V) ⊥ * Rk (⊤ : Submodule Kᵐᵒᵖ (F → K)) ⊥ := by
    simpa [mul_comm] using G.pi (fun _ : F => (⊤ : Submodule R V)) fun _ => ⊥
  rw [← a, ← ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top fin (Rk_ne_top Module.Finite.fg_top A)), ← mul_add, Gauge.add_of_le _ le_top bot_le, ← d,
    ← G.add_of_le (le_top (a := moduleProduct φ A)) bot_le]
  exact add_le_add (c ▸ gauge_moduleProduct_le G fin ⊤ A) b

end Grand.Lift

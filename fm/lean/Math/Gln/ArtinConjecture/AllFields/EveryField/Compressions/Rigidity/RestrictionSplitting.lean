import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowPresentation
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
open Topology Filter Function
variable {W : Type} [AddCommGroup W] [Module R W] {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

theorem conj_near {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {C : Set G} (c : IsCompact C) {P : G → Prop} (h : ∀ᶠ x in 𝓝 1, P x) :
    ∀ᶠ x in 𝓝 1, ∀ v ∈ C, P (v * x * v⁻¹) := c.eventually_forall_of_forall_eventually fun v _ =>
  (Continuous.tendsto' (f := fun z : G × G => z.2 * z.1 * z.2⁻¹) (by fun_prop) (1, v) 1 (by simp)).eventually h

theorem exists_stationary {𝒮 N : Submodule R W} {V : ℕ → Submodule R W} (T : ℕ → Module.End R W) (mem : ∀ k, ∀ f ∈ 𝒮, T k f ∈ 𝒮) (eq : ∀ k f, T k f - f ∈ N)
    (van : ∀ k, ∀ f ∈ V (k + 1), T k f ∈ V k) (ev : ∀ f ∈ 𝒮, ∀ᶠ k in atTop, T k f = f ∧ (f ∈ N → f ∈ V k)) :
    ∃ P : W → W, LinOn 𝒮 P ∧ ∀ f ∈ 𝒮, P f ∈ 𝒮 ∧ P f - f ∈ N ∧ (f ∈ N → P f ∈ V 0) := by
  obtain ⟨Q, z, s⟩ : ∃ Q : ℕ → Module.End R W, (∀ f, Q 0 f = f) ∧ ∀ k f, Q (k + 1) f = Q k (T k f) :=
    ⟨fun k => k.rec 1 fun k Q => Q * T k, fun _ => rfl, fun _ _ => rfl⟩
  have hQ (k) : ∀ f ∈ 𝒮, Q k f ∈ 𝒮 ∧ Q k f - f ∈ N ∧ (f ∈ V k → Q k f ∈ V 0) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      intro f m
      obtain ⟨a, b, c⟩ := ih _ (mem k f m)
      rw [s]; exact ⟨a, by simpa using add_mem b (eq k f), fun h => c (van k f h)⟩
  have (f) (m : f ∈ 𝒮) : ∃ g, ∀ᶠ k in atTop, g = Q k f := by
    obtain ⟨k, h⟩ := eventually_atTop.1 (ev f m)
    exact ⟨Q k f, eventually_atTop.2 ⟨k, Nat.le_induction rfl fun l le ih => by rw [s, (h l le).1, ih]⟩⟩
  choose! P h using this
  refine ⟨P, ⟨fun f a g b => ?_, fun r f a => ?_⟩, fun f m => ?_⟩
  · obtain ⟨k, x, y, z⟩ := ((h f a).and ((h g b).and (h _ (add_mem a b)))).exists
    rw [x, y, z, _root_.map_add]
  · obtain ⟨k, x, y⟩ := ((h f a).and (h _ (𝒮.smul_mem r a))).exists
    rw [x, y, _root_.map_smul]
  obtain ⟨k, x, y⟩ := ((h f m).and (ev f m)).exists
  rw [x]; exact (hQ k f m).imp_right (.imp_right (· ∘ y.2))

theorem exists_section {Γ I : Type} [Group Γ] [Inhabited I] {Φ Ψ : Sys R Γ I W} (m : Φ.IsMap Ψ id id id) (v : Φ.Valid) (w : Ψ.Valid)
    (h : ∀ s, ∃ P : W → W, LinOn (Ψ.sub s) P ∧ ∀ f ∈ Ψ.sub s, P f ∈ Φ.sub s ∧ P f - f ∈ Ψ.null s ∧ (f ∈ Ψ.null s → P f = 0)) :
    ∃ σ : Ψ.Ch →ₗ[R] Φ.Ch, Deg 0 σ ∧ ∀ x, Φ.map Ψ id id (σ x) = x := by
  choose P lin h using h
  obtain ⟨fr, hf⟩ := w.exists_coord
  let η (γ) (s : List I) (f) := Φ.of (s.map (Ψ.act γ)) (P (s.map (Ψ.act γ)) (Ψ.ρ γ f))
  have c : Ψ.IsCo fun s => η (fr s.headI)⁻¹ s := by
    refine ⟨fun _ => Φ.isCo_of.nil _, fun s => ⟨fun f a g b => ?_, fun r f a => ?_⟩, fun s f a z => ?_, fun γ s f _ _ => ?_⟩ <;> simp only [η]
    · rw [(w.lin _).1, (lin _).1 _ (w.sub_act _ _ _ a) _ (w.sub_act _ _ _ b)]
      exact (Φ.isCo_of.lin _).1 _ (h _ _ (w.sub_act _ _ _ a)).1 _ (h _ _ (w.sub_act _ _ _ b)).1
    · rw [(w.lin _).2, (lin _).2 _ _ (w.sub_act _ _ _ a)]
      exact (Φ.isCo_of.lin _).2 _ _ (h _ _ (w.sub_act _ _ _ a)).1
    · rw [(h _ _ (w.sub_act _ _ _ a)).2.2 (w.null_act _ _ _ z), Sys.of_zero]
    · cases s <;> simp [Φ.isCo_of.nil, hf, comp_def, ← w.act_mul, ← w.ρ_mul]
  obtain ⟨σ, e⟩ : ∃ σ : Ψ.Ch →ₗ[R] Φ.Ch, Φ.map Ψ id id ∘ₗ σ = .id := ⟨Ψ.desc fun s => η (fr s.headI)⁻¹ s, Sys.hom_ext fun s ne f a => by
    have b := w.sub_act (fr s.headI)⁻¹ _ _ a
    rw [LinearMap.comp_apply, c.desc_of a, m.map_of (h _ _ b).1, List.map_id]
    exact (Cx.End.of_congr (by simpa using m.sub _ (by simpa) _ (h _ _ b).1) b (h _ _ b).2.1).trans (Ψ.isCo_of.inv _ s f a b)⟩
  obtain ⟨G, k⟩ := PatchedKunneth.Row.exists_val_map w.isDifferentialGraded₂ fun i => v.isDifferentialGraded₂.val i ∘ₗ PatchedKunneth.Row.pr v.isDifferentialGraded₂ i ∘ₗ σ ∘ₗ w.isDifferentialGraded₂.val i
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.id_apply] at e k
  refine ⟨G, fun i x a => ?_, ExactFreeChains.val_ind w.isDifferentialGraded₂ (fun i x => ?_) fun _ _ a b => by simp only [_root_.map_add, a, b]⟩
  · obtain ⟨i, y, rfl, rfl⟩ := ExactFreeChains.exists_val w.isDifferentialGraded₂ a
    rw [k, add_zero]; exact v.isDifferentialGraded₂.val_mem _
  · rw [k, PatchedKunneth.Row.map_pr _ w.isDifferentialGraded₂ _ (m.isHom v w).deg, e, PatchedKunneth.Row.degreeProjection_val]

variable (h : X.IsStep S π χ 𝓘) (e : 𝓘.all = ∅)
include h e
open Cx.End Lc

set_option maxHeartbeats 400000 in
theorem moved_mem {f} (hf : f ∈ coef S (cong p K _) (X.ind S π χ)) {v : GA K (n + 1) → GA K (n + 1)} {C} (c : IsCompact C) (m : ∀ a, v a ∈ C)
    (r : ∀ g, Keeps X S 𝓘 g → ∀ a, v (a * g) = v a) (l : ∀ᶠ x in 𝓝 1, ∀ a, v (x * a) = v a) : (fun a => f (v a * a)) ∈ coef S (cong p K _) (X.ind S π χ) := by
  obtain ⟨i, u, sm, C', c', z⟩ := hf
  refine ⟨(ind_iff (f := fun a => f (v a * a))).2 fun a => ?_, fun x hx a => ?_, ?_, _, (c.image (continuous_part Sᶜ)).inv.mul c', fun a k => z _ fun t => k ?_⟩
  · have r₁ (w) := r _ (keeps_part (g := rad true w) (tri_succ (fun i j l => by simp [l.ne']) (by simp))) a
    have r₂ (k) := r _ (keeps_part (g := levi (1, k)) (tri_succ (fun i j l => by simp [l.ne']) (by simp))) a
    have r₃ (g) : v (a * part S (levi (g, 1))) = v a := by rw [part_levi, _root_.map_one]; exact r _ (keeps_levi h.lev e _) a
    simp only [r₁, r₂, r₃, ← mul_assoc]
    exact ind_iff.1 i (v a * a)
  · simp only [← mul_assoc, u x hx, r (part Sᶜ x) (keeps_tri fun v hv => by simpa [hv] using Matrix.blockTriangular_one)]
  · filter_upwards [l, conj_near c sm] with x l k a
    rw [l, ← k _ (m a) (v a * a)]; simp only [mul_assoc, inv_mul_cancel_left]
  · have := Set.mul_mem_mul (Set.inv_mem_inv.2 (Set.mem_image_of_mem (part Sᶜ) (m a))) t
    rwa [MonoidHom.map_mul, inv_mul_cancel_left] at this

theorem exists_extend {Z : Set (GA K (n + 1))} (r : ∀ g, Keeps X S 𝓘 g → ∀ a, a * g ∈ Z ↔ a ∈ Z) :
    ∃ P : _ → GA K (n + 1) → W, LinOn (coef S (cong p K _) (X.ind S π χ)) P ∧ ∀ f ∈ coef S (cong p K _) (X.ind S π χ),
      P f ∈ coef S (cong p K _) (X.ind S π χ) ∧ P f - f ∈ vanish R W Z ∧ (f ∈ vanish R W Z → P f = 0) := by
  obtain ⟨U, t⟩ : ∃ U : ℕ → Subgroup (GA K (n + 1)), Ind.Tower U := ⟨_, BorelIwasawa.tower⟩
  let N (k) : Set (GA K (n + 1)) := {a | ∃ u ∈ U k, u * a ∈ Z}
  have le (k) : Z ⊆ N k := fun a m => ⟨1, one_mem _, by rwa [one_mul]⟩
  have rN (k g) (m : Keeps X S 𝓘 g) (a) : a * g ∈ N k ↔ a ∈ N k := exists_congr fun u => by rw [← mul_assoc, r g m]
  have lN (k x) (m : x ∈ U k) (a) : x * a ∈ N k ↔ a ∈ N k := (Equiv.mulRight x).exists_congr fun u => by
    simp only [Equiv.coe_mulRight, mul_mem_cancel_right m, mul_assoc]
  have (k) (s : U k → Prop) : ∃ v, (s 1 → v = 1) ∧ ∀ u, s u → s v := if o : s 1 then ⟨1, fun _ => rfl, fun _ _ => o⟩ else
    ⟨Classical.epsilon s, o.elim, fun u m => Classical.epsilon_spec ⟨u, m⟩⟩
  choose v one hv using this
  have := exists_stationary (𝒮 := coef S (cong p K _) (X.ind S π χ)) (N := vanish R W Z) (V := fun k => vanish R W (N k))
    (fun k => LinearMap.funLeft R W fun a => (v k fun u => u.1 * a ∈ N (k + 1)).1 * a) (fun k f m => ?_) (fun k f a m => ?_) (fun k f z a ⟨u, m, i⟩ => ?_) fun f m => ?_
  · obtain ⟨P, lin, H⟩ := this
    refine ⟨fun f => (N 0).indicator (P f), ⟨fun f a g b => ?_, fun c f a => ?_⟩, fun f m => ⟨h.indicator_mem (H f m).1 (rN 0) ((t.nhds 0).mono (lN 0)),
      fun a i => ?_, fun z => funext fun a => Set.indicator_apply_eq_zero.2 ((H f m).2.2 z a)⟩⟩
    · simp only [lin.1 f a g b, Set.indicator_add']
    · simp only [lin.2 c f a]; exact Set.indicator_const_smul (N 0) c (P f)
    · simp only [Pi.sub_apply, Set.indicator_of_mem (le 0 i)]; exact (H f m).2.1 a i
  · refine moved_mem h e m (t.isCompact k) (fun a => (v k fun u => u.1 * a ∈ N (k + 1)).2) (fun g m a => by simp only [← mul_assoc, rN _ g m]) ?_
    filter_upwards [conj_near (t.isCompact k) (t.nhds (k + 1))] with x m a
    refine congrArg (fun s => (v k s).1) (funext fun u => ?_)
    rw [← lN _ _ (m _ u.2) (u.1 * a)]; simp only [mul_assoc, inv_mul_cancel_left]
  · simp [one k (fun u => u.1 * a ∈ N (k + 1)) (le _ (by simpa))]
  · exact z _ (hv k (fun u => u.1 * a ∈ N (k + 1)) ⟨u, m⟩ (le _ i))
  obtain ⟨k, s⟩ := t.small _ m.2.2.1
  exact eventually_atTop.2 ⟨k, fun l le => ⟨funext fun a => s _ (t.anti le (v _ _).2) a, fun z a ⟨u, m, i⟩ => (s u (t.anti le m) a).symm.trans (z _ i)⟩⟩

omit h e in
theorem isMap_res (E) : (X.high S π χ 𝓘 .univ).IsMap (X.high S π χ 𝓘 E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id,
    fun _ _ _ _ z a m => z a (Cx.End.support_step_mono (Set.subset_univ E) (by rwa [List.map_id] at m))⟩

theorem exists_split (E) : ∃ σ : (X.high S π χ 𝓘 E).Ch →ₗ[R] (X.high S π χ 𝓘 .univ).Ch, Deg 0 σ ∧ ∀ x, Sys.map _ _ id id (σ x) = x :=
  exists_section (isMap_res E) X.valid_sys X.valid_sys fun s =>
    exists_extend h e (Z := X.alive (X.allow S (step n 𝓘 E)) s) fun _ k a => forall₂_congr fun F _ => k E F a

end ArtinAllFields.EF.Rat.CompressionRigidity

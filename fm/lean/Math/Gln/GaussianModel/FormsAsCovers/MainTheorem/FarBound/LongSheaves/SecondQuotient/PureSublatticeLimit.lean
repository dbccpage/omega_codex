import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Ultrapower

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Native
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "I" => ℕ × ℕ × ℕ

section
variable {R N J : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (x : J → Module.End R N) {Y Y' : J → Submodule R N} {U V W : Submodule R N} {ε : ℝ≥0∞}

abbrev images (Y : J → Submodule R N) : Submodule R N := ⨆ k, (Y k).map (x k)

theorem images_mono (l : Y ≤ Y') : images x Y ≤ images x Y' := iSup_mono fun k => Submodule.map_mono (l k)

theorem gauge_images [Fintype J] : G (images x Y) (images x Y') ≤ ∑ k, G (Y k) (Y' k) :=
  (G.iSup_le_sum ..).trans (Finset.sum_le_sum fun k _ => (G.anti_right (le_iSup_of_le k le_rfl)).trans (G.map_le ..))

theorem length_images [Fintype J] : G (images x Y) U ≤ ∑ k, G (Y k) ⊥ := (G.anti_right (by simp)).trans (gauge_images G x (Y' := fun _ => ⊥))

theorem inf_le_of_length (fin : G U ⊥ ≠ ∞) (le : V ≤ W) (h : G U ⊥ ≤ G U W + G V ⊥ + ε) : G (U ⊓ W) V ≤ G V U + ε := by
  have split (A B : Submodule R N) : G A ⊥ = G A B + G (A ⊓ B) ⊥ := by simpa using G.inf_right A B ⊥
  refine (G.anti_right (inf_le_right (a := U))).trans (ENNReal.le_of_add_le_add_right (a := G (U ⊓ V) ⊥ + G U W) (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top fin (G.mono_left inf_le_left), ne_top_of_le_ne_top fin (G.anti_right bot_le)⟩) ?_)
  rw [← add_assoc, G.add_of_le (inf_le_inf_left _ le) bot_le, add_comm, ← split]
  exact h.trans_eq (by rw [split V U, inf_comm]; ring)

theorem lifts_le (f : Module.End R N) (S : Submodule R N) : G (U ⊓ (S ⊔ W).comap f) (S.comap f ⊔ V) ≤ G (W ⊓ (U.map f ⊔ S)) (V.map f ⊔ S) := by
  refine (G.anti_right (Y' := (V.map f ⊔ S).comap f) fun v m => ?_).trans ?_
  · obtain ⟨_, ⟨w, a, rfl⟩, s, b, e⟩ := Submodule.mem_sup.1 m
    exact Submodule.mem_sup.2 ⟨v - w, by simpa [← e] using b, w, a, sub_add_cancel ..⟩
  rw [← G.map_left]
  refine (G.mono_left (X' := S ⊔ W ⊓ (U.map f ⊔ S)) ?_).trans ((G.sup_le_add ..).trans_eq (by rw [G.eq_zero le_sup_right, zero_add]))
  rw [← sup_inf_assoc_of_le _ le_sup_right]
  rintro _ ⟨v, m, rfl⟩; exact ⟨m.2, Submodule.mem_sup_left ⟨v, m.1, rfl⟩⟩

end

variable {P J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {A : Native X}

local notation "𝔽" => X.self.Fn

class LosProperty (L : A.Limit) : Prop where
  out {J K : Type} [Fintype J] {U : J → A.Sub} {V : K → A.Sub} {x : J → I → 𝔽} {y : K → I → 𝔽} {r : ℝ≥0∞} {δ : ℝ} : (∀ k, 𝔤 (U k) ⊥ ≠ ∞) → 0 < δ →
    𝔤 (images (L.w <| mk₃ <| x ·) (L.lim <| U ·)) (images (L.w <| mk₃ <| y ·) (L.lim <| V ·)) < r →
    ∀ᶠ q in tripleUltrafilter, ∃ s, ‖s‖ < δ ∧ 𝔤 (images (A.y <| x · q) U) (images (A.y <| y · q) V ⊔ (A.y s).range) < r

theorem exists_stage {R N T : Type} [Ring R] [AddCommGroup N] [Module R N] (G : QuaternionForms.Gauge R) {U V : Submodule R N} {Z : T → Submodule R N} (o : T) (up : Directed (· ≤ ·) Z)
    (fin : G U ⊥ ≠ ∞) {r} (l : G U (V ⊔ G.closure (⨆ k, Z k)) < r) : ∃ k, G U (V ⊔ Z k) < r := by
  rw [← iInf_lt_iff, ← Gauge.iSup_right (Y := fun k : T => V ⊔ Z k) (i := o) G (fun a b => (up a b).imp fun _ => .imp (sup_le_sup_left · V) (sup_le_sup_left · V))
    (ne_top_of_le_ne_top fin (G.anti_right bot_le)), ← G.closure_right]
  have first : V ≤ ⨆ k, V ⊔ Z k := le_sup_left.trans (le_iSup (fun k => V ⊔ Z k) o)
  exact (G.anti_right (sup_le (first.trans (G.le_closure _)) (G.closure_mono (iSup_mono fun _ => le_sup_right)))).trans_lt l

theorem eventually_faint {R : Type} [Ring R] [BigLength R] {M : Tests.Limit.Fam fun _ : I => R} {L : Tests.Limit.Lim (fun _ : I => R) tripleUltrafilter fun _ => 1⁻¹} (sees : Sees L M)
    {U V : ∀ q, Submodule R (M q)} {ω : ∀ q, Submodule R (M q) → ℝ≥0∞} (bot : ∀ q, ω q ⊥ = 0) (sup : ∀ q a b, ω q (a ⊔ b) ≤ ω q a + ω q b) {m : ℝ≥0} {r δ : ℝ≥0∞}
    (bound : ∀ q W, 𝔤 (U q) W ≤ m) (pos : 0 < δ) (l : 𝔤 (PartialClassEmbedding.lim L U) (PartialClassEmbedding.lim L V ⊔ (𝔤).closure (faint L ω)) < r) : ∀ᶠ q in tripleUltrafilter, ∃ Z, ω q Z < δ ∧ 𝔤 (U q) (V q ⊔ Z) < r := by
  have one (x : ℝ≥0∞) : (1⁻¹ : ℝ≥0) * x = x := by simp
  have each (W : ∀ q, Submodule R (M q)) : ∀ᶠ q in tripleUltrafilter, (1⁻¹ : ℝ≥0) * 𝔤 (U q) (W q) ≤ m := .of_forall fun q => (one _).trans_le (bound ..)
  rw [faint] at l
  have up : Directed (· ≤ ·) fun Z : {Z : ∀ q, Submodule R (M q) // Tendsto (fun q => ω q (Z q)) tripleUltrafilter (𝓝 0)} => PartialClassEmbedding.lim L Z.1 := fun a b => by
    have z := a.2.add b.2; rw [add_zero] at z
    exact ⟨⟨fun q => a.1 q ⊔ b.1 q, tendsto_nhds_bot_mono' z fun q => sup q _ _⟩, sup_le_iff.1 (lim_sup L a.1 b.1).ge⟩
  obtain ⟨Z, l⟩ := exists_stage _ (by exact ⟨fun _ => ⊥, tendsto_const_nhds.congr fun q => (bot q).symm⟩) up
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (sees.le_bot (Z := U) (each fun _ => ⊥))) l
  rw [← lim_sup] at l
  filter_upwards [(sees.tendsto (Z := U) (each fun q => V q ⊔ Z.1 q)).eventually_lt_const l, Z.2.eventually_lt_const pos] with q a b using ⟨_, b, (one _).ge.trans_lt a⟩

variable (A) in
theorem exists_limit : ∃ L : A.Limit, LosProperty L ∧ (∀ Γ, A.Full Γ → 𝔤 Γ ⊥ ≠ ∞ → L.Keeps Γ) ∧ ∀ π, (∀ s, Commute π (A.y s)) → L.Lifts π := by
  obtain ⟨L, sees, has⟩ := A.eventually_keeps.exists
  obtain ⟨w, e⟩ := exists_terms A.y L
  have map (s Z) : (limit A.y L Z).map (w (mk₃ s)) = (PartialClassEmbedding.lim (V := A.copies) L fun q => Z.map (A.y (s q))).map (nulls A.y L).mkQ := by
    rw [limit, ← Submodule.map_comp, e, Submodule.map_comp, map_onEnd]
  refine ⟨⟨_, _, w, _, has.tends e sees (j := id) (fun _ => rfl) fun _ => rfl⟩, ⟨fun {J K _ U V x y _ _} fin pos l => ?_⟩,
    fun _ full fin _ => le_limit sees (gauge_nulls sees X.self.C full fin) fin, fun _ => exists_lift e⟩
  refine (eventually_faint sees (U := fun q => images (A.y <| x · q) U) (V := fun q => images (A.y <| y · q) V) (ω := fun _ => Native.share A.y) (fun _ => share_bot A.y)
    (fun _ => share_sup A.y) (fun _ _ => (length_images ..).trans (ENNReal.coe_toNNReal (ENNReal.sum_ne_top.2 fun k _ => fin k)).ge) (ENNReal.ofReal_pos.2 pos) (lt_of_le_of_lt ?_ l)).mono
    fun q ⟨Z, a, b⟩ => let ⟨s, a⟩ := iInf_lt_iff.1 a; ⟨s, by rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff pos] at a, (Gauge.anti_right _ (sup_le_sup_left s.2 _)).trans_lt b⟩
  refine ((Gauge.map_map _ (f := (nulls A.y L).mkQ) ..).trans (congrArg (𝔤 _ <| _ ⊔ ·) (Submodule.ker_mkQ _))).ge.trans (Gauge.mono _ ?_ ?_)
  · simp only [images, map, ← Finset.sup_univ_eq_iSup]
    induction (Finset.univ : Finset J) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp only [Finset.sup_cons]; rw [lim_sup, Submodule.map_sup]; exact sup_le_sup_left ih _
  exact iSup_le fun k => (map ..).trans_le (Submodule.map_mono (lim_mono L fun _ => le_iSup_of_le k le_rfl))

variable (A) in
def IsPure (U : A.Sub) (Y Z : J → A.Sub) (ε : ℝ≥0∞) : Prop := ∃ δ > 0, ∀ (x : J → 𝔽) s, ‖s‖ < δ →
  𝔤 U ⊥ ≤ 𝔤 U (images (A.y <| x ·) Y ⊔ (A.y s).range) + 𝔤 (images (A.y <| x ·) Z) (A.y s).range + ε

theorem IsPure.limit [Fintype J] {U Y Z ε} (h : IsPure (J := J) A U Y Z ε) (L : A.Limit) [LosProperty L] (top : 𝔤 U ⊥ ≠ ∞) (fin : ∀ k, 𝔤 (Z k) ⊥ ≠ ∞) (le : Z ≤ Y) (x : J → X.self.flat.Fn) :
    letI V := images (L.w <| x ·) (L.lim <| Z ·); 𝔤 (L.lim U ⊓ images (L.w <| x ·) (L.lim <| Y ·)) V ≤ 𝔤 V (L.lim U) + ε := by
  obtain ⟨δ, pos, h⟩ := h
  obtain ⟨x, rfl⟩ := (mk₃_surjective (R := 𝔽)).comp_left x
  refine inf_le_of_length _ (ne_top_of_le_ne_top top (L.gauge_bot U)) (images_mono _ fun k => L.mono (le k)) ((L.gauge_bot U).trans ?_)
  refine tsub_le_iff_right.1 (le_of_forall_gt fun c l => ?_)
  obtain ⟨a, u, b, v, l⟩ := ENNReal.exists_add_lt_of_add_lt l
  have first := LosProperty.out (L := L) (U := fun _ : Unit => U) (V := Y) (x := fun _ => 1) (y := x) (r := a) (fun _ => top) (half_pos pos) (by simpa [images, Module.End.one_eq_id] using u)
  have second := LosProperty.out (L := L) (V := fun _ : Unit => ⊥) (x := x) (y := 1) (r := b) fin (half_pos pos) ((Gauge.anti_right _ bot_le).trans_lt v)
  obtain ⟨q, ⟨s, p, u⟩, t, p', v⟩ := (first.and second).exists
  obtain ⟨z, i, j, norm⟩ := exists_dvd_both s t
  refine (tsub_le_iff_right.2 (h (x · q) z (by linarith))).trans_lt (lt_of_le_of_lt (add_le_add (le_trans ?_ u.le) (le_trans ?_ v.le)) l)
  · exact Gauge.mono _ (by simp [images, Module.End.one_eq_id]) (sup_le_sup_left (range_le_of_dvd _ i) _)
  exact Gauge.anti_right _ (sup_le (by simp) (range_le_of_dvd _ j))

end FormsAsCovers.Summit.Far.Second

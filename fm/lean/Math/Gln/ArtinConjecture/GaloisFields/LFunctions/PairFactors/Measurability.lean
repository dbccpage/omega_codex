import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.DerivativeLowerBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorSameGroup
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem prod_meas {α β : Type} [MeasurableSpace β] (l : List α) (f : α → β → ℂ) (h : ∀ a ∈ l, Measurable (f a)) :
    Measurable fun v => (l.map fun a => f a v).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

abbrev V (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

theorem comp_meas {m : ℕ} {f : ℂ → ℂ} {S : Set ℂ} (hf : AnalyticOnNhd ℂ f S) {z : V m → ℂ} (hz : Continuous z)
    (h : ∀ v, z v ∈ S) : Measurable fun v => f (z v) :=
  (hf.continuousOn.comp_continuous hz h).measurable

theorem measurable_DL_comp (hW : W.Ax c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {m : ℕ} {z : V m → ℂ}
    (hz : Continuous z) (hre : ∀ v, -c.ϑ ≤ (z v).re) : Measurable fun v => W.DL π π' (z v) := by
  have hd := comp_meas (hW.a4.hol π π' h h') hz hre
  unfold TowerWithFamilies.DL
  split_ifs with he
  · subst he
    exact (hd.mul (hz.measurable.add_const 1)).div hz.measurable
  · exact hd

def MembersInShiftedBand (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (κ : Kind B) (s : ℂ) : Prop :=
  ∀ a ∈ kindPointMembers (κ, 0), W.Pool c i a.1 ∧ W.ι i ≤ (a.2 + s).re ∧ (a.2 + s).re ≤ 3 / 2 * W.ι i + c.y

theorem band_pt_add (hW : W.Ax c) (hB : Big W c i) {M : Set B.Form} {κ : Kind B} (hk : IsAdmissibleKind W c i M κ) (t x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ c.y) : MembersInShiftedBand W c i κ ((pt W i M κ t).2 + x) := by
  intro a ha
  have h := mem_pt hW hB hk t (a.1, a.2 + (pt W i M κ t).2) ?_
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re] at * <;> linarith
  · have : pt W i M κ t = (κ, 0 + (pt W i M κ t).2) := by rw [zero_add]; rfl
    rw [this, mems_add_eq_map]
    simp only [zero_add, List.mem_map]
    exact ⟨a, ha, rfl⟩

theorem mems_eq_map_mems_zero (κ : Kind B) (s : ℂ) : kindPointMembers (κ, s) = (kindPointMembers (κ, 0)).map fun a => (a.1, a.2 + s) := by
  rw [← mems_add_eq_map, zero_add]

theorem measurable_groupPairFactor_of_band (hW : W.Ax c) (hB : Big W c i) {m : ℕ} (κ κ₁ : Kind B) {s s₁ γ : V m → ℂ} (hs : Continuous s)
    (hs₁ : Continuous s₁) (hγ : Continuous γ) (hb : ∀ v, MembersInShiftedBand W c i κ (s v)) (hb₁ : ∀ v, MembersInShiftedBand W c i κ₁ (s₁ v))
    (hg : ∀ v, -(2 * c.y) ≤ (γ v).re) : Measurable fun v => pfG W (γ v) (κ, s v) (κ₁, s₁ v) := by
  have e : (fun v => pfG W (γ v) (κ, s v) (κ₁, s₁ v)) = fun v =>
      ((kindPointMembers (κ, 0)).map fun a => ((kindPointMembers (κ₁, 0)).map fun b => W.pf (γ v) (a.1, a.2 + s v) (b.1, b.2 + s₁ v)).prod).prod := by
    funext v
    simp only [pfG, mems_eq_map_mems_zero κ (s v), mems_eq_map_mems_zero κ₁ (s₁ v), List.map_map, Function.comp_def]
  rw [e]
  refine prod_meas _ _ fun a ha => prod_meas _ _ fun b hb' => ?_
  have hp : B.rank a.1 ≤ c.R := (hb 0 a ha).1.1
  have hp' : B.rank b.1 ≤ c.R := (hb₁ 0 b hb').1.1
  have hps : B.rank (B.star a.1) ≤ c.R := by rw [(hW.a4.star _).2.1]; exact hp
  have hps' : B.rank (B.star b.1) ≤ c.R := by rw [(hW.a4.star _).2.1]; exact hp'
  have := hB.ιpos; have := hB.ιy; have := hB.th; have := hB.ypos
  have r : ∀ v, W.ι i ≤ a.2.re + (s v).re ∧ a.2.re + (s v).re ≤ 3 / 2 * W.ι i + c.y ∧
      W.ι i ≤ b.2.re + (s₁ v).re ∧ b.2.re + (s₁ v).re ≤ 3 / 2 * W.ι i + c.y ∧ -(2 * c.y) ≤ (γ v).re := fun v => by
    obtain ⟨-, x1, x2⟩ := hb v a ha
    obtain ⟨-, x3, x4⟩ := hb₁ v b hb'
    simp only [Complex.add_re] at x1 x2 x3 x4
    exact ⟨x1, x2, x3, x4, hg v⟩
  simp only [TowerWithFamilies.pf]
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) (Measurable.inv ?_)) (Measurable.inv ?_)
  · refine measurable_DL_comp hW hps hp' (by fun_prop) fun v => ?_
    have := r v; simp only [Complex.add_re, Complex.sub_re]; linarith
  · refine measurable_DL_comp hW hp hps' (by fun_prop) fun v => ?_
    have := r v; simp only [Complex.add_re]; linarith
  · refine measurable_DL_comp hW hp hp' (by fun_prop) fun v => ?_
    have := r v; simp only [Complex.add_re, Complex.sub_re]; linarith
  · refine measurable_DL_comp hW hp' hp (by fun_prop) fun v => ?_
    have := r v; simp only [Complex.add_re, Complex.sub_re]; linarith

theorem wt_meas (hW : W.Ax c) (hB : Big W c i) (hχ : Differentiable ℂ (W.χ c i)) {m : ℕ} (κ : Kind B) {s : V m → ℂ}
    (hs : Continuous s) (hb : ∀ v, MembersInShiftedBand W c i κ (s v)) : Measurable fun v => wt W c i (κ, s v) := by
  have := hB.ιpos; have := hB.ιy; have := hB.th; have := hB.ypos
  have hwx : ∀ a ∈ kindPointMembers (κ, 0), ∀ z : V m → ℂ, Continuous z → (∀ v, z v = a.2 + s v) →
      Measurable fun v => W.ω i a.1 (z v) * W.χ c i (z v) := by
    intro a ha z hz hzv
    refine (comp_meas (hW.a5.ωhol i a.1 (hb 0 a ha).1.1) hz fun v => ?_).mul (hχ.continuous.comp hz).measurable
    obtain ⟨-, x1, x2⟩ := hb v a ha
    rw [hzv]
    exact ⟨by linarith, by linarith⟩
  rcases κ with π | ⟨π, π', z⟩
  · simpa only [wt] using hwx (π, 0) (by simp [kindPointMembers]) s hs fun v => by simp
  · have m1 : (π, (0:ℂ)) ∈ kindPointMembers (Sum.inr (π, π', z), 0) := by simp [kindPointMembers]
    have m2 : (π', (0:ℂ) - z) ∈ kindPointMembers (Sum.inr (π, π', z), 0) := by simp [kindPointMembers]
    have hp := (hb 0 _ m1).1.1
    have hp' := (hb 0 _ m2).1.1
    have r : ∀ v, W.ι i ≤ (s v).re ∧ (s v).re ≤ 3 / 2 * W.ι i + c.y ∧ W.ι i ≤ -z.re + (s v).re ∧
        -z.re + (s v).re ≤ 3 / 2 * W.ι i + c.y := fun v => by
      obtain ⟨-, x1, x2⟩ := hb v _ m1
      obtain ⟨-, x3, x4⟩ := hb v _ m2
      simp at x1 x2 x3 x4
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    simp only [wt]
    refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_) measurable_const) measurable_const
    · exact hwx _ m1 s hs fun v => by simp
    · exact hwx _ m2 (fun v => s v - z) (by fun_prop) fun v => by simp; ring
    · refine measurable_DL_comp hW (by rw [(hW.a4.star _).2.1]; exact hp) hp' (by fun_prop) fun v => ?_
      have := r v; simp only [Complex.neg_re, Complex.sub_re]; linarith
    · refine measurable_DL_comp hW hp (by rw [(hW.a4.star _).2.1]; exact hp') (by fun_prop) fun v => ?_
      have := r v; simp only [Complex.add_re, Complex.sub_re]; linarith

theorem sum_chg (l : List (Ptc B)) (f : Ptc B → B.P → ℂ) (p : B.P) :
    (l.map f).sum p = (l.map fun a => f a p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

theorem continuous_list_map_sum {α β : Type} [TopologicalSpace β] (l : List α) (f : α → β → ℂ) (h : ∀ a ∈ l, Continuous (f a)) :
    Continuous fun v => (l.map fun a => f a v).sum := by
  induction l with
  | nil => simpa using continuous_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem sum_bd {α : Type} (l : List α) (f : α → ℂ) {b : ℝ} (hb : 0 ≤ b) (hn : l.length ≤ 2) (h : ∀ a ∈ l, ‖f a‖ ≤ b) :
    ‖(l.map f).sum‖ ≤ 2 * b := by
  match l, hn with
  | [], _ => simp; linarith
  | [a], _ => simpa using (h a (by simp)).trans (by linarith)
  | [a, a'], _ => simpa [two_mul] using (norm_add_le _ _).trans (add_le_add (h a (by simp)) (h a' (by simp)))

theorem shift_chG_apply (κ : Kind B) (s α : ℂ) (p : B.P) : sh (chG W (κ, s)) α p =
    ((kindPointMembers (κ, 0)).map fun a => W.dat (B.star a.1) p * (nm p : ℂ) ^ (a.2 + s) -
      W.dat a.1 p * (nm p : ℂ) ^ (-(a.2 + s))).sum * (nm p : ℂ) ^ (-α) := by
  simp only [sh, chG, TowerWithFamilies.J, mems_eq_map_mems_zero κ s, List.map_map]
  rw [sum_chg]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  simp [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh]

theorem norm_pos_of_world_ax (hW : W.Ax c) (p : B.P) : 0 < nm p := pow_pos (by linarith [hW.pl.1 (pl p)]) _

theorem continuous_sh_chG (hW : W.Ax c) {m : ℕ} (κ : Kind B) {s α : V m → ℂ} (hs : Continuous s) (hα : Continuous α) (p : B.P) :
    Continuous fun v => sh (chG W (κ, s v)) (α v) p := by
  simp only [shift_chG_apply]
  have h0 : (nm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (norm_pos_of_world_ax hW p).ne'
  refine (continuous_list_map_sum _ _ fun a _ => ?_).mul (Continuous.const_cpow hα.neg (Or.inl h0))
  exact (continuous_const.mul (Continuous.const_cpow (continuous_const.add hs) (Or.inl h0))).sub
    (continuous_const.mul (Continuous.const_cpow (continuous_const.add hs).neg (Or.inl h0)))

theorem exists_norm_shift_chG_le (hW : W.Ax c) (hB : Big W c i) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : Kind B) (s α : ℂ), MembersInShiftedBand W c i κ s → -c.y ≤ α.re →
    ∀ p, ‖sh (chG W (κ, s)) α p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  obtain ⟨K, hK, -⟩ := hW.a4.b41
  refine ⟨4 * max K 0, by positivity, fun κ s α hb hα p => ?_⟩
  have := hB.ιpos; have := hB.ιy; have := hB.th; have := hB.ypos
  have hn0 := norm_pos_of_world_ax hW p
  have hn1 : (1 : ℝ) ≤ nm p := by exact_mod_cast hn0
  have hdat : ∀ π, B.rank π ≤ c.R → ‖W.dat π p‖ ≤ max K 0 * (nm p : ℝ) ^ (-c.ϑ) := fun π h => by
    unfold TowerWithFamilies.dat off
    split_ifs
    · simp only [norm_zero]; positivity
    · exact (hK π h p).trans (by gcongr; exact le_max_left _ _)
  rw [shift_chG_apply, norm_mul, Complex.norm_natCast_cpow_of_pos hn0]
  have hterm : ∀ a ∈ kindPointMembers (κ, 0), ‖W.dat (B.star a.1) p * (nm p : ℂ) ^ (a.2 + s) - W.dat a.1 p * (nm p : ℂ) ^ (-(a.2 + s))‖
      ≤ 2 * (max K 0 * (nm p : ℝ) ^ (-c.ϑ + 2 * c.y)) := by
    intro a ha
    obtain ⟨hp, x1, x2⟩ := hb a ha
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul (max K 0 * _)]
    apply add_le_add <;> rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0, Real.rpow_add (by linarith), ← mul_assoc]
    · exact mul_le_mul (hdat _ (by rw [(hW.a4.star _).2.1]; exact hp.1))
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity) (by positivity)
    · exact mul_le_mul (hdat _ hp.1)
        (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [Complex.neg_re]; linarith)) (by positivity) (by positivity)
  refine (mul_le_mul (sum_bd _ _ (by positivity) (members_length_le_two (κ, 0)) hterm)
    (Real.rpow_le_rpow_of_exponent_le hn1 (show (-α).re ≤ c.y by rw [Complex.neg_re]; linarith))
    (by positivity) (by positivity)).trans ?_
  rw [show 2 * (2 * (max K 0 * (nm p : ℝ) ^ (-c.ϑ + 2 * c.y))) * (nm p : ℝ) ^ c.y =
    4 * max K 0 * ((nm p : ℝ) ^ (-c.ϑ + 2 * c.y) * (nm p : ℝ) ^ c.y) by ring, ← Real.rpow_add (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)

theorem kinds (hW : W.Ax c) {M : Set B.Form} (hu : ∀ π π₁ π₂ z₁ z₂, Couple W c i π π₁ z₁ → Couple W c i π π₂ z₂ →
      π₁ = π₂ ∧ z₁ = z₂ ∧ Couple W c i π₁ π (conj z₁)) (hH : 1 ≤ W.H c i) :
    {κ | IsAdmissibleKind W c i M κ}.Finite ∧ ({κ | IsAdmissibleKind W c i M κ}.ncard) ≤ 2 * {π | W.Pool c i π}.ncard := by
  obtain ⟨K, hK⟩ := hW.a4.count
  have hfin : {π | W.Pool c i π}.Finite := (hK _ hH).1
  let f : Kind B → B.Form ⊕ B.Form := fun κ => match κ with | .inl π => .inl π | .inr (π, _, _) => .inr π
  have hinj : Set.InjOn f {κ | IsAdmissibleKind W c i M κ} := by
    rintro (π | ⟨π, π', z⟩) h (π₁ | ⟨π₁, π₁', z₁⟩) h₁ he <;> simp [f] at he
    · rw [he]
    · subst he
      obtain ⟨e1, e2, -⟩ := hu π π' π₁' z z₁ h.1 h₁.1
      rw [e1, e2]
  have hsub : f '' {κ | IsAdmissibleKind W c i M κ} ⊆ Sum.inl '' {π | W.Pool c i π} ∪ Sum.inr '' {π | W.Pool c i π} := by
    rintro _ ⟨π | ⟨π, π', z⟩, h, rfl⟩
    · exact Or.inl ⟨π, h, rfl⟩
    · exact Or.inr ⟨π, h.1.2.1, rfl⟩
  have hf2 := (hfin.image (Sum.inl (β := B.Form))).union (hfin.image (Sum.inr (α := B.Form)))
  refine ⟨Set.Finite.of_finite_image (hf2.subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  refine ((Set.ncard_le_ncard hsub hf2).trans (Set.ncard_union_le _ _)).trans ?_
  rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]
  omega

theorem fMeasN_core : ArtinGalois.FactorConvergenceClaims.FMeasN := by
  intro hT hCh hR c
  obtain ⟨hApi, -, -, -, -, h61, -⟩ := id hT
  obtain ⟨hMono, -, -, -, hMeanStatement, hNu, hPt⟩ := hApi
  refine ⟨c.C₁ * c.C, fun B W hW => ?_⟩
  obtain ⟨_, T₃, -, h₃⟩ := hCh B c W hW
  obtain ⟨T₄, h₄⟩ := big_ev hW
  obtain ⟨K, hK⟩ := hW.a4.count
  refine ⟨2 * max K 0 + 1, T₃ ⊔ T₄, by positivity, fun i hi M hM => ?_⟩
  obtain ⟨t3, t4⟩ := sup_le_iff.1 hi
  have hB := h₄ i t4
  have hT0 : 0 < W.T i := by linarith [hB.T1]
  obtain ⟨hfin, hcard⟩ := kinds hW (M := M) (h₃ i t3).2 hB.H1
  refine ⟨hfin, ?_, fun ξ hξ => ?_, ?_⟩
  · have h1 : ({π | W.Pool c i π}.ncard : ℝ) ≤ K * W.H c i ^ c.C := (hK _ hB.H1).2
    rw [TowerWithFamilies.H, ← Real.rpow_mul hT0.le] at h1
    calc ({κ | IsAdmissibleKind W c i M κ}.ncard : ℝ) ≤ 2 * ({π | W.Pool c i π}.ncard : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * (max K 0 * W.T i ^ (c.C₁ * c.C)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (by norm_num)
      _ ≤ _ := by nlinarith [Real.rpow_nonneg hT0.le (c.C₁ * c.C)]
  · have hm := members_bounds_of_onC hW hB hξ
    refine ⟨fun a ha => ?_, ?_, fun a ha => ⟨(hm a ha).2.1, (hm a ha).2.2.2⟩⟩
    · obtain ⟨h1, h2, h3, -⟩ := hm a ha
      exact ⟨h1, by rw [abs_of_nonneg (by linarith [hB.ιpos])]; exact h3⟩
    · rcases ξ.1 with π | ⟨π, π', z⟩
      · exact (hW.a4.rank π).1
      · exact le_add_right (hW.a4.rank π).1
  intro nB e₁ m r n a₀ med lg d κ ρ x hm hLg hκ hρ
  obtain ⟨-, -, ⟨ha₀, ha₀'⟩, hmed, hlg⟩ := hLg
  have hF := fun (Y : ℝ) (κ κ₁ : Kind B) (hY : 0 < Y) => hR hT B W hW.pl Y κ κ₁ hY
  have hY : 0 < W.T i ^ e₁ := by positivity
  obtain ⟨-, hfinp, -⟩ := hMono B.toPlaces hW.pl
  have fa₀ : (Function.support a₀).Finite := ((hfinp (W.T i ^ e₁)).1).subset fun p hp =>
    le_of_not_gt fun h => hp (ha₀' p h)
  have finite_support_medium : ∀ k, (Function.support (med k)).Finite := fun k =>
    ((hfinp (W.X i ^ (1 / 2 : ℝ))).1).subset fun p hp => ((hmed (med k) (List.mem_ofFn.2 ⟨k, rfl⟩)).2 p hp).2
  have flg : ∀ k, (Function.support (lg k)).Finite := fun k =>
    ((hfinp (W.X i ^ c.A)).1).subset fun p hp => ((hlg k).2 p hp).2
  obtain ⟨o₀, hΓ, -⟩ := hPt B c W hW i
  obtain ⟨-, hχ, -⟩ := hNu B c W hW i
  let α : Fin m → V m → ℂ := fun a v => (ρ a : ℂ) + v.1 a * I
  let s : Fin m → V m → ℂ := fun a v => (pt W i M (κ a) (v.2 a)).2 + x a
  have cα : ∀ a, Continuous (α a) := fun a => by simp only [α]; fun_prop
  have cs : ∀ a, Continuous (s a) := fun a => by simp only [s, pt]; fun_prop
  have hb : ∀ a v, MembersInShiftedBand W c i (κ a) (s a v) := fun a v => band_pt_add hW hB (hκ a) _ _ (hρ a).2.1 (hρ a).2.2
  have hαre : ∀ a v, -c.y ≤ (α a v).re := fun a v => by simpa [α] using (hρ a).1
  change Measurable fun v => diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, s a v)) fun a => α a v
  unfold diagramIntegrand
  simp only [hΓ, Finset.prod_const_one]
  refine Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_) ?_) ?_) measurable_const
  · refine Finset.measurable_prod _ fun a _ => Finset.measurable_prod _ fun b _ => ?_
    by_cases hab : a < b
    swap
    · simp only [if_neg hab]; exact measurable_const
    simp only [if_pos hab]
    let γ : V m → ℂ := fun v => if d.g a = d.g b then 0 else α a v + α b v
    have cγ : Continuous γ := by
      by_cases h : d.g a = d.g b <;> simp only [γ, h, if_true, if_false]
      · exact continuous_const
      · exact (cα a).add (cα b)
    have hγ : ∀ v, -(2 * c.y) ≤ (γ v).re := fun v => by
      by_cases h : d.g a = d.g b <;> simp only [γ, h, if_true, if_false]
      · simp; linarith [hB.ypos]
      · rw [Complex.add_re]; linarith [hαre a v, hαre b v]
    have hreg : Measurable fun v => regularPairFactor W (W.T i ^ e₁) (γ v) (κ a, s a v) (κ b, s b v) :=
      ((hF _ (κ a) (κ b) hY).1.continuous.comp (cγ.prodMk ((cs a).prodMk (cs b)))).measurable
    by_cases he : (a, b) ∈ d.Edges₂ <;> simp only [he, if_true, if_false]
    · exact (measurable_groupPairFactor_of_band hW hB _ _ (cs a) (cs b) cγ (hb a) (hb b) hγ).sub hreg
    · exact hreg
  · refine Finset.measurable_prod _ fun a _ => ?_
    obtain ⟨h1, h2, -⟩ := (hF _ (κ a) (κ a) hY).2 a₀ fa₀
    have hreg : Measurable fun v => srcReg W (W.T i ^ e₁) a₀ (α a v) (κ a, s a v) :=
      (h1.continuous.comp ((cα a).prodMk (cs a))).measurable
    by_cases he : a ∈ d.MarkedVertices <;> simp only [he, if_true, if_false]
    · exact (h2.continuous.comp ((cα a).prodMk (cs a))).measurable.sub hreg
    · exact hreg
  · refine Finset.measurable_prod _ fun l _ => ?_
    obtain ⟨-, -, h3⟩ := (hF _ (κ (d.cL l)) (κ (d.cL l)) hY).2 (lg l) (flg l)
    by_cases he : l ∈ d.s
    · simp only [if_pos he]
      exact (h3.continuous.comp (Continuous.prodMk (continuous_const (y := (0:ℂ))) (cs _))).measurable
    · simp only [if_neg he]
      exact (h3.continuous.comp (Continuous.prodMk (cα _) (cs _))).measurable
  · refine Finset.measurable_prod _ fun k _ => ?_
    obtain ⟨-, -, h3⟩ := (hF _ (κ (d.cM k)) (κ (d.cM k)) hY).2 (med k) (finite_support_medium k)
    exact (h3.continuous.comp ((cα _).prodMk (cs _))).measurable
  · exact Finset.measurable_prod _ fun a _ => wt_meas hW hB hχ _ (cs a) (hb a)
  · obtain ⟨hϑ, hme⟩ := hMeanStatement B c W hW.pl hW.a3
    have hone : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
      Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩
    obtain ⟨-, -, -, hc, -⟩ := hme i 1 le_rfl 1 hone
    obtain ⟨⟨K₀, hK₀⟩, -⟩ := h61 B c W hW nB
    obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_shift_chG_le hW hB
    refine Continuous.measurable (continuousOn_univ.1 (hc (V m) Set.univ
      (fun v => a₀ + ∑ a, sh (chG W (κ a, s a v)) (α a v)) (max K₀ 0 + ∑ _a : Fin m, K₁) (fun p => ?_) fun v _ p => ?_))
    · simp only [Pi.add_apply, Finset.sum_apply]
      exact (continuous_const.add (continuous_finsetSum _ fun a _ => continuous_sh_chG hW _ (cs a) (cα a) p)).continuousOn
    · simp only [Pi.add_apply, Finset.sum_apply]
      rw [add_mul, Finset.sum_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a _ => hK₁ _ _ _ (hb a v) (hαre a v) p)))
      refine (hK₀ i a₀ ha₀ p).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast norm_pos_of_world_ax hW p) (by linarith)

end ArtinGaloisProofs.FactorSameGroup

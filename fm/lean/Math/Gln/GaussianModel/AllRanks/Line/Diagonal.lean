import Gln.GaussianModel.AllRanks.Line.ProductFrames

noncomputable section
namespace Grand.Line
open GaussianFoundations Maass Filter Polynomial Finset
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped TensorProduct

variable {σ : Scale} {R : (σ → Qbar) → Prop} {Q Q' : Width σ} {m n : σ → ℕ} {H H' : σ → Qbar[X]} {a b b' : Qbar} {μ μ' t v w w' ε ε' : ℝ}
  {α β : Type} {S : Finset α} {S' : Finset β} {c : α → Qbar} {c' : β → Qbar} {ψ : α → ℝ} {ψ' : β → ℝ}
  {k : Lin} [Tensor k] {𝓜 : Ordinary R k} {F : 𝓜.Frame Q} {F' : 𝓜.Frame Q'} {x : Unit → k.M} {Y Z : k.Sub Unit}

local notation "𝐍" => Width.N σ

theorem mem_ker {f : k.Map Unit Unit} : x ∈ f.ker ↔ f x = 0 := by simp

theorem image_le {f : k.Map Unit Unit} (h : ∀ x ∈ Y, f x ∈ Z) : f.image Y ≤ Z := fun _ m => let ⟨x, m, e⟩ := Lin.Map.mem_image.1 m; e ▸ h x m

theorem ratio_sub (h : Q.Ratio m v) (h' : Q.Ratio n w) (l : w ≤ v) : Q.Ratio (fun i => m i - n i) (v - w) :=
  (min_eq_right l ▸ h.sub (ratio_min h h')).congr fun i => by rw [← sub_div, ← Nat.cast_sub (min_le_left ..), tsub_min]

theorem le_of_ratio (h : Q.Ratio m v) (h' : Q.Ratio n w) (l : v < w) : ∀ᶠ i in σ.𝒰, m i ≤ n i :=
  (h.eventually_lt h' l).mono fun i l => by simpa using (div_le_div_iff_of_pos_right (Q.cast_pos i)).1 l.le

theorem le_finsetInf_sup {U : Set Site} {K : α → k.Sub Unit} (o : ∀ t ∈ S, On U (K t)) (o' : On Uᶜ Y) (h : ∀ t ∈ S, Z ≤ K t ⊔ Y) : Z ≤ S.inf K ⊔ Y :=
  (inf_induction (p := fun K => On U K ∧ Z ≤ K ⊔ Y) (by simp) (fun A a B b => ⟨(On U).inf a.1 b.1, (le_inf a.2 b.2).trans_eq <| by
    simpa [show Y.pow Unit = Y by ext; simp] using (inf_sup_pow (On.indep_compl a.1 o') (On.indep_compl b.1 o')).symm⟩) fun t m => ⟨o t m, h t m⟩).2

variable [Q.Linear] [Q'.Linear]

theorem exists_ratio_sub_add_le (h : (𝐍).Ratio m μ) (l : μ < w) (l' : w ≤ Q.scale) : ∃ n, (𝐍).Ratio n (w - μ) ∧ ∀ᶠ i in σ.𝒰, n i + m i ≤ Q i := by
  have r := ratio_min ((𝐍).ratio_len (((𝐍).ratio_nonneg h).trans l.le)) Q.ratio_scale
  rw [min_eq_left l'] at r
  exact ⟨_, ratio_sub r h l.le, (le_of_ratio h r l).mono fun _ _ => by omega⟩

theorem ratio_N (p : 0 < Q.scale) (h : (𝐍).Ratio n t) : Q.Ratio n (t / Q.scale) :=
  (h.div Q.ratio_scale p.ne').congr fun i => div_div_div_cancel_right₀ ((𝐍).cast_pos i).ne' ..

theorem monic_N (p : 0 < Q.scale) (h : IsMonic R 𝐍 H t) : IsMonic R Q H (t / Q.scale) := ⟨h.monic, h.poly, h.quo, ratio_N p h.ratio⟩

variable [PolyClosed R]

variable (F) in
theorem on_kernel (h : Powers R b) (v ε) : On F.sites (F.kernel Unit v b ε) := (On _).inf F.on_polys ((F.on_oper (.jet h _)).preimage (On _).bot)

variable (F) in
theorem rk_polys (p : 0 < Q.scale) (l : w ≤ Q.scale) : rk (F.polys Unit (w / Q.scale)) = max w 0 / Q.scale := by
  rw [← Pair.multiples_one, F.rk_multiples_eq .one, min_eq_left ((div_le_one p).2 l), ← max_div_div_right p.le]; simp

theorem pos_of_mem (h : x ∈ F.polys Unit (w / Q.scale)) (n : x ≠ 0) : 0 < w := not_le.1 fun l =>
  n (by simpa using F.polys_mono (div_nonpos_of_nonpos_of_nonneg l Q.scale_nonneg) h)

theorem mem_kernel (p : 0 < Q.scale) (h : Powers R b) (z : 0 ≤ ε) : x ∈ F.kernel Unit 1 b (ε / Q.scale) ↔ F.rem Unit ((𝐍).root b ε) x = 0 := by
  rw [F.kernel_eq h (by positivity), F.mem_multiples_iff, ← F.rem_pow h (ratio_N p ((𝐍).ratio_len z)), F.polys_eq_top (by simp)]
  exact and_iff_right trivial

theorem model_eq (p : 0 < Q.scale) (h : ∀ t ∈ S, Powers R (c t)) (z : ∀ t ∈ S, 0 ≤ ψ t) :
    F.model v S c (ψ · / Q.scale) = F.multiples Unit v ((𝐍).equation S c ψ) := by
  have z' (t m) := div_nonneg (z t m) p.le
  have q := IsMonic.prod fun t m => .pow (h t m) (min_self (ψ t / Q.scale) ▸ ratio_min (Q.ratio_len (z' t m)) (ratio_N p ((𝐍).ratio_len (z t m))))
  exact (F.multiples_eq_of_dvd (.equation h z') q (.of_forall fun _ => prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (min_le_left ..))).trans
    (F.multiples_eq_of_dvd (sum_div S ψ _ ▸ monic_N p (.equation h z)) q (.of_forall fun _ => prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (min_le_right ..))).symm

namespace Pair
variable (P : Pair F F')
include P

theorem rk_inf (p : 0 < Q.scale) (p' : 0 < Q'.scale) (l : w ≤ Q.scale) (l' : w' ≤ Q'.scale) :
    rk (F.polys Unit (w / Q.scale) ⊓ F'.polys Unit (w' / Q'.scale)) = max w 0 * max w' 0 / (Q.scale * Q'.scale) := by
  rw [(On.indep F.on_polys F'.on_polys P.disjoint).rk_inf, rk_polys F p l, rk_polys F' p' l', div_mul_div_comm]

theorem rem_rem_eq_zero (q : IsMonic R 𝐍 H μ) (q' : IsMonic R Q' H' μ') : F.rem Unit H (F'.rem Unit H' x) = 0 ↔ x ∈ (F.rem Unit H).ker ⊔ (F'.rem Unit H').ker := by
  refine ⟨fun h => Lin.Sub.mem_sup.2 ⟨F'.rem Unit H' x, by simpa, x - F'.rem Unit H' x, by simp [F'.rem_rem q' q' (by simp)], by simp⟩, fun h => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Lin.Sub.mem_sup.1 h
  have := (P.within_top y).oper_oper (.map (e := fun _ => .id) (e' := fun i => modByMonicHom (H' i)) .id q'.rem)
    (.map (e := fun i => modByMonicHom (H i)) (e' := fun _ => .id) q.rem .id)
    (.of_forall fun _ _ m => Submodule.mem_comap.2 (map_mem_rect m (fun _ => degree_modByMonic_le_left.trans_lt) fun _ => id))
  rw [P.oper_left q.rem, show F.oper Unit Unit (fun i => modByMonicHom (H i)) y = 0 from mem_ker.1 hy, map_zero] at this
  simp only [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id] at this
  rw [map_add, mem_ker.1 hz, add_zero, ← P.oper_rem q q', this]

theorem le_model_sup (h : ∀ t ∈ S, Powers R (c t)) (h' : ∀ t ∈ S', Powers R (c' t)) (d : (S : Set α).Pairwise fun t u => Distinct R (c t) (c u))
    (d' : (S' : Set β).Pairwise fun t u => Distinct R (c' t) (c' u)) (l : ∀ t ∈ S, ∀ u ∈ S', Z ≤ F.kernel Unit 1 (c t) (ψ t) ⊔ F'.kernel Unit 1 (c' u) (ψ' u)) :
    Z ≤ F.model 1 S c ψ ⊔ F'.model 1 S' c' ψ' := by
  rw [F.model_eq_finsetInf h d, F'.model_eq_finsetInf h' d', F.polys_eq_top (by simp), F'.polys_eq_top (by simp), top_inf_eq, top_inf_eq]
  refine le_finsetInf_sup (fun t m => on_kernel F (h t m) _ _) (On.compl ((On _).finsetInf fun t m => on_kernel F' (h' t m) _ _) P.disjoint) fun t m => ?_
  rw [sup_comm]
  exact le_finsetInf_sup (fun t m => on_kernel F' (h' t m) _ _) (On.compl (on_kernel F (h t m) _ _) P.disjoint.symm)
    fun u n => (l t m u n).trans_eq (sup_comm ..)

abbrev mul (a : Qbar) (H : σ → Qbar[X]) : k.Map Unit Unit := P.oper fun i => .mulLeft Qbar (shear (-a) (H i ⊗ₜ 1))

def diag (a : Qbar) (H : σ → Qbar[X]) (μ w w' : ℝ) : k.Sub Unit := (P.mul a H).image (F.polys Unit ((w - μ) / Q.scale) ⊓ F'.polys Unit ((w' - μ) / Q'.scale))

variable (p : 0 < Q.scale) (p' : 0 < Q'.scale) (l : w ≤ Q.scale) (l' : w' ≤ Q'.scale)
include p p' l l'

theorem exists_degrees (q : IsMonic R 𝐍 H μ) (m : x ∈ F.polys Unit ((w - μ) / Q.scale) ⊓ F'.polys Unit ((w' - μ) / Q'.scale)) : x = 0 ∨ μ < w ∧ ∃ n n',
    (𝐍).Ratio n (w - μ) ∧ (𝐍).Ratio n' (w' - μ) ∧ P.Within (fun i => rect 1 1 (n i) (n' i)) x ∧ (∀ᶠ i in σ.𝒰, n i + (H i).natDegree ≤ Q i) ∧
      ∀ a : Qbar, ∀ᶠ i in σ.𝒰, rect 1 1 (n i) (n' i) ≤ (rect 1 1 (Q i) (Q' i)).comap (.mulLeft Qbar (shear a (H i ⊗ₜ 1))) := by
  refine or_iff_not_imp_left.2 fun z => ⟨sub_pos.1 (pos_of_mem m.1 z), ?_⟩
  obtain ⟨n, r, f⟩ := exists_ratio_sub_add_le q.ratio (sub_pos.1 (pos_of_mem m.1 z)) l
  obtain ⟨n', r', f'⟩ := exists_ratio_sub_add_le q.ratio (sub_pos.1 (pos_of_mem m.2 z)) l'
  exact ⟨n, n', r, r', P.within_polys (ratio_N p r) (ratio_N p' r') m, f, fun _ => (f.and f').mono fun _ f _ m => rect_mono f.1 f.2 (shear_mul_mem_rect m)⟩

variable (ha : Powers R a)
include ha

section
variable (q : IsMonic R (.N σ) H μ)
include q

theorem diag_le : P.diag a H μ w w' ≤ F.polys Unit (w / Q.scale) ⊓ F'.polys Unit (w' / Q'.scale) := image_le fun x m => by
  obtain rfl | ⟨-, n, n', r, r', W, -, f⟩ := P.exists_degrees p p' l l' q m
  · simp
  simpa only [sub_add_cancel] using W.mem_polys (.mul ha.neg q.poly) (f _) (ratio_N p ((𝐍).ratio_add r q.ratio)) (ratio_N p' ((𝐍).ratio_add r' q.ratio))
    (.of_forall fun _ _ m => shear_mul_mem_rect m)

theorem rk_diag : rk (P.diag a H μ w w') = max (w - μ) 0 * max (w' - μ) 0 / (Q.scale * Q'.scale) := by
  have := q.nonneg
  rw [← P.rk_inf p p' (by linarith) (by linarith)]
  rw [← (P.mul a H).rk_exact (X := _ ⊓ _), diag, right_eq_add, rk_eq_zero, eq_bot_iff]
  intro x ⟨m, z⟩
  replace z := mem_ker.1 z
  obtain rfl | ⟨-, n, n', r, r', W, -, f⟩ := P.exists_degrees p p' l l' q m
  · rfl
  have o := (IsOper₂.shear ha.neg).comp ((IsOper₂.map (e := fun i => (q.quo.linear i).mk') (e' := fun _ => .id) q.quo .id).comp (.shear ha))
  have e := W.oper_oper o (.mul ha.neg q.poly) (f _)
  rw [z, map_zero, P.oper_congr (S := fun _ => TensorProduct.map .id .id) (o.comp (.mul ha.neg q.poly)) (.of_forall fun i g => ?_), P.oper_left .id] at e
  · exact (e.trans congr($(F.oper_id) x)).symm
  have (g : Poly₂ Qbar) : TensorProduct.map (q.quo.linear i).mk' .id (H i ⊗ₜ 1 * g) = g := by
    induction g using TensorProduct.inductionOn with
    | add f g h k => simp only [mul_add, map_add, h, k]
    | tmul r s => simp [mul_divByMonic_cancel_left r (q.monic i)]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, shear_shear_neg, this, shear_neg_shear, TensorProduct.map_id, LinearMap.id_apply]

theorem diag_le_polys (z : 0 ≤ ε) (z' : 0 ≤ ε') (e : ε + ε' ≤ μ) : P.diag a H μ w w' ≤ F.polys Unit ((w - ε) / Q.scale) ⊔ F'.polys Unit ((w' - ε') / Q'.scale) := image_le fun x m => by
  obtain rfl | ⟨-, n, n', r, r', W, -, f⟩ := P.exists_degrees p p' l l' q m
  · simp
  have c (n : σ → ℕ) : IsOper R fun i => ⇑(.id - modByMonicHom (X ^ n i) : Qbar[X] →ₗ[Qbar] Qbar[X]) := IsOper.id.sub (.cut n)
  have cut {Q : Width σ} [Q.Linear] (F : 𝓜.Frame Q) {n v} (r : Q.Ratio n v) (y) :
      F.oper Unit Unit (fun i => ⇑(.id - modByMonicHom (X ^ n i) : Qbar[X] →ₗ[Qbar] Qbar[X])) y = y - F.cut Unit v y := by
    rw [← F.rem_X_pow r]; exact congr($((F.oper_sub .id (.cut n)).trans (congrArg (· - _) F.oper_id)) y)
  have s := (𝐍).ratio_len z
  have h := W.oper_eq_zero (.mul ha.neg q.poly) (f _) (.map (c fun i => n i + ((H i).natDegree - (𝐍).len ε i)) (c fun i => n' i + (𝐍).len ε i)) <|
    .of_forall fun i => rect_le fun f g _ _ d d' => by
      rw [LinearMap.ker_comp, Submodule.mem_comap]
      refine shear_mul_mem fun r s l => ?_
      obtain k | k := le_total s.natDegree ((𝐍).len ε i)
      · simp [cut_eq_self (degree_mul_lt (p := s) d' (Nat.add_le_add_left k _))]
      · simp [cut_eq_self (degree_mul_lt (p := r) (m := n i + ((H i).natDegree - (𝐍).len ε i)) d (by omega))]
  rw [P.oper_map (c _) (c _), cut F (ratio_N p ((𝐍).ratio_add r (ratio_sub q.ratio s (by linarith)))), cut F' (ratio_N p' ((𝐍).ratio_add r' s)), sub_eq_zero,
    sub_add_sub_cancel] at h
  exact Lin.Sub.mem_sup.2 ⟨_, F.mem_polys.2 h.symm, _, F'.polys_mono (by gcongr ?_ / _; linarith) (F'.jet_mem_polys .zero ..), sub_add_cancel ..⟩

theorem diag_le_kernel (hb : Powers R b) (hb' : Powers R b') (z : 0 ≤ ε) (z' : 0 ≤ ε') (e : ε + ε' ≤ t) (d : ∀ i, (𝐍).root (b - a * b') t i ∣ H i) :
    P.diag a H μ w w' ≤ F.kernel Unit 1 b (ε / Q.scale) ⊔ F'.kernel Unit 1 b' (ε' / Q'.scale) := image_le fun x m => by
  obtain rfl | ⟨-, n, n', -, -, W, -, f⟩ := P.exists_degrees p p' l l' q m
  · simp
  have r : IsMonic R 𝐍 _ _ := .root hb z
  have r' : IsMonic R 𝐍 _ _ := .root hb' z'
  refine sup_le_sup (fun _ h => (mem_kernel p hb z).2 (mem_ker.1 h)) (fun _ h => (mem_kernel p' hb' z').2 (mem_ker.1 h)) (α := k.Sub Unit) <|
    (P.rem_rem_eq_zero r (monic_N p' r')).1 <| (P.oper_rem r r' _).symm.trans <| W.oper_eq_zero (.mul ha.neg q.poly) (f _) (.rem r r') <|
      .of_forall fun i g _ => rem₂_shear (.trans ?_ (d i)) g
  rw [neg_mul, ← sub_eq_add_neg]
  exact pow_dvd_pow _ (Nat.le_floor (by push_cast [Width.len]; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), ← add_mul, e]))

theorem diag_le_shear : P.diag a H μ w (w' - 2 * w) ≤
    (P.oper fun _ => (shear (-a)).toLinearMap).image (F.multiples Unit (w / Q.scale) H ⊓ F'.polys Unit ((w' - w) / Q'.scale)) := image_le fun x m => by
  obtain rfl | z := eq_or_ne x 0
  · rw [map_zero]; exact zero_mem _
  have := q.nonneg; have := pos_of_mem m.1 z
  obtain ⟨-, n, n', r, r', W, f, -⟩ := (P.exists_degrees p p' l (by linarith) q m).resolve_left z
  have o := (IsOper₂.shear ha).comp (.mul ha.neg q.poly)
  have h (i) : rect 1 1 (n i) (n' i) ≤ (rect (H i) 1 (n i + (H i).natDegree) (n i + n' i)).comap ((shear a).toLinearMap ∘ₗ .mulLeft Qbar (shear (-a) (H i ⊗ₜ 1))) :=
    rect_le fun f g _ _ d d' => by simpa using tmul_mul_mem_rect (shear_mem_rect d d')
  have fit := (f.and (le_of_ratio ((𝐍).ratio_add r r') Q'.ratio_scale (by linarith))).mono fun i f => (h i).trans (Submodule.comap_mono (rect_mono f.1 f.2))
  have mem := W.mem_multiples o fit (monic_N p q) (ratio_N p ((𝐍).ratio_add r q.ratio)) (ratio_N p' ((𝐍).ratio_add r r')) (.of_forall h)
  rw [sub_add_cancel] at mem
  exact Lin.Map.mem_image.2 ⟨_, ⟨mem.1, F'.polys_mono (by gcongr ?_ / _; linarith) mem.2⟩, (W.oper_oper (.shear ha.neg) o fit).trans
    congr($(P.oper_congr ((IsOper₂.shear ha.neg).comp o) (.of_forall fun _ _ => shear_neg_shear _)) x)⟩

theorem shear_le_diag : (P.oper fun _ => (shear (-a)).toLinearMap).image (F.multiples Unit (w / Q.scale) H ⊓ F'.polys Unit ((w' - w) / Q'.scale)) ≤
    P.diag a H μ w w' := image_le fun x m => by
  obtain rfl | z := eq_or_ne x 0
  · rw [map_zero]; exact zero_mem _
  obtain ⟨n, r, f⟩ := exists_ratio_sub_add_le q.ratio (not_le.1 fun h => z (by simpa [F.multiples_eq_bot (monic_N p q) (div_le_div_of_nonneg_right h p.le)] using m.1)) l
  have s := sub_add_cancel w μ ▸ (𝐍).ratio_add r q.ratio
  obtain ⟨n', r', f'⟩ := exists_ratio_sub_add_le s (sub_pos.1 (pos_of_mem m.2 z)) l'
  have W := P.within_rect (monic_N p q) .one (ratio_N p s) (ratio_N p' r') m.1 (multiples_one (F := F') ▸ m.2)
  have o := (IsOper₂.shear ha.neg).comp (IsOper₂.map (e := fun i => (q.quo.linear i).mk') (e' := fun _ => .id) q.quo .id)
  have h (i) : rect (H i) 1 (n i + (H i).natDegree) (n' i) ≤ (rect 1 1 (n i) (n i + n' i)).comap ((shear (-a)).toLinearMap ∘ₗ TensorProduct.map (q.quo.linear i).mk' .id) :=
    rect_le <| by
      rintro _ g ⟨f, rfl⟩ - d d'
      rw [mul_comm, (q.monic i).degree_mul, degree_eq_natDegree (q.monic i).ne_zero, Nat.cast_add] at d
      simpa [mul_divByMonic_cancel_left f (q.monic i)] using shear_mem_rect (lt_of_add_lt_add_right d) d'
  have fit := (f.and f').mono fun i f => (h i).trans (Submodule.comap_mono (rect_mono (m := Q i) (m' := Q' i) (by omega) (by omega)))
  refine Lin.Map.mem_image.2 ⟨_, sub_add_sub_cancel' w μ w' ▸ W.mem_polys o fit (ratio_N p r) (ratio_N p' ((𝐍).ratio_add r r')) (.of_forall h),
    (W.oper_oper (.mul ha.neg q.poly) o fit).trans <| W.congr ((IsOper₂.mul ha.neg q.poly).comp o) (.shear ha.neg) <| .of_forall fun i => rect_le ?_⟩
  rintro _ g ⟨f, rfl⟩ - - -
  simp [mul_divByMonic_cancel_left f (q.monic i), ← map_mul]

end

theorem rk_diag_sup (h : ∀ t ∈ S, Powers R (c t)) (h' : ∀ t ∈ S', Powers R (c' t)) (z : ∀ t ∈ S, 0 ≤ ψ t) (z' : ∀ t ∈ S', 0 ≤ ψ' t)
    (d : (S : Set α).Pairwise fun t u => Distinct R (c t) (c u)) (d' : (S' : Set β).Pairwise fun t u => Distinct R (c' t) (c' u)) (m : ∑ t ∈ S, ψ t < w)
    (m' : ∑ t ∈ S', ψ' t < w') (y : ∀ t ∈ S, ∀ u ∈ S', Y ≤ F.kernel Unit 1 (c t + a * c' u) ((ψ t + ψ' u) / Q.scale)) :
    rk (P.diag a ((𝐍).equation S c ψ) (∑ t ∈ S, ψ t) w w' ⊔ (Y ⊔ F'.model 1 S' c' (ψ' · / Q'.scale)) ⊓ (F.polys Unit (w / Q.scale) ⊓ F'.polys Unit (w' / Q'.scale))) ≤
      (w * w' - (∑ t ∈ S, ψ t) * ∑ t ∈ S', ψ' t) / (Q.scale * Q'.scale) := by
  have q : IsMonic R 𝐍 _ _ := .equation h z
  have q' : IsMonic R 𝐍 _ _ := .equation h' z'
  have o := (IsOper₂.rem q q').comp (.shear ha)
  have fit : ∀ᶠ i in σ.𝒰, ∀ g, rem₂ ((𝐍).equation S c ψ i) ((𝐍).equation S' c' ψ' i) g ∈ rect 1 1 (Q i) (Q' i) := by
    filter_upwards [le_of_ratio q.ratio Q.ratio_scale (m.trans_le l), le_of_ratio q'.ratio Q'.ratio_scale (m'.trans_le l')] with i f f' g
    exact rect_mono f f' (rem₂_mem_rect (q.monic i) (q'.monic i) g)
  set π := P.oper fun i => rem₂ ((𝐍).equation S c ψ i) ((𝐍).equation S' c' ψ' i) ∘ₗ (shear a).toLinearMap
  have onto : F.polys Unit ((∑ t ∈ S, ψ t) / Q.scale) ⊓ F'.polys Unit ((∑ t ∈ S', ψ' t) / Q'.scale) ≤ π.image (F.polys Unit (w / Q.scale) ⊓ F'.polys Unit (w' / Q'.scale)) := by
    intro x n
    have s := (IsOper₂.map (e := fun _ => .id) (e' := fun i => modByMonicHom ((𝐍).equation S' c' ψ' i)) .id q'.rem).comp (.shear ha.neg)
    have W := P.within_polys (ratio_N p q.ratio) (ratio_N p' q'.ratio) n
    have into (i) : rect 1 1 ((𝐍).equation S c ψ i).natDegree ((𝐍).equation S' c' ψ' i).natDegree ≤ (rect 1 1 ((𝐍).equation S c ψ i).natDegree
        ((𝐍).equation S' c' ψ' i).natDegree).comap (TensorProduct.map .id (modByMonicHom ((𝐍).equation S' c' ψ' i)) ∘ₗ (shear (-a)).toLinearMap) :=
      rect_le fun _ _ _ _ d d' => Submodule.mem_comap.2 (map_mem_rect (shear_mem_rect d d') (fun _ => id) fun p _ => degree_rem_lt (q'.monic i) p)
    have f := ((le_of_ratio q.ratio Q.ratio_scale (m.trans_le l)).and (le_of_ratio q'.ratio Q'.ratio_scale (m'.trans_le l'))).mono fun i f =>
      (into i).trans (Submodule.comap_mono (rect_mono f.1 f.2))
    have mem := W.mem_polys s f (ratio_N p q.ratio) (ratio_N p' q'.ratio) (.of_forall into)
    refine Lin.Map.mem_image.2 ⟨_, ⟨F.polys_mono (by gcongr) mem.1, F'.polys_mono (by gcongr) mem.2⟩, ?_⟩
    rw [W.oper_oper o s f, P.oper_congr (S := fun i => rem₂ ((𝐍).equation S c ψ i) ((𝐍).equation S' c' ψ' i)) (o.comp s)
      (.of_forall fun i g => (rem₂_shear_rem (q'.monic i) _).trans (congrArg _ (shear_shear_neg g))), P.oper_rem q q', F'.rem_of_mem (monic_N p' q') n.2,
      F.rem_of_mem (monic_N p q) n.1]
  have first : Y ≤ π.ker := fun x n => by
    have key {H H' μ μ'} (r : IsMonic R 𝐍 H μ) (r' : IsMonic R 𝐍 H' μ') (d : ∀ i, H i ∣ (𝐍).equation S c ψ i) (d' : ∀ i, H' i ∣ (𝐍).equation S' c' ψ' i) (x) :
        F.rem Unit H (F'.rem Unit H' (π x)) = P.oper (fun i => rem₂ (H i) (H' i) ∘ₗ (shear a).toLinearMap) x := by
      rw [← P.oper_rem r r', (P.within_top x).oper_oper (.rem r r') o (fit.mono fun _ f _ _ => f _)]
      exact congr($(P.oper_congr ((IsOper₂.rem r r').comp o) (.of_forall fun i _ => rem₂_rem₂ (r.monic i) (r'.monic i) (d i) (d' i) _)) x)
    have : π.image Y ≤ F.model 1 S c (ψ · / Q.scale) ⊔ F'.model 1 S' c' (ψ' · / Q'.scale) := P.le_model_sup h h' d d' fun t mt u mu => image_le fun x n => by
      have r : IsMonic R 𝐍 _ _ := .root (h t mt) (z t mt)
      have r' : IsMonic R 𝐍 _ _ := .root (h' u mu) (z' u mu)
      have b := (h t mt).add (ha.mul (h' u mu))
      have e := ratio_N p ((𝐍).ratio_add ((𝐍).ratio_len (z t mt)) ((𝐍).ratio_len (z' u mu)))
      have n := y t mt u mu n
      rw [F.kernel_eq b (Q.ratio_nonneg e), F.mem_multiples_iff, ← F.rem_pow b e, ← F.mem_multiples_iff] at n
      refine sup_le_sup (fun _ n => (mem_kernel p (h t mt) (z t mt)).2 (mem_ker.1 n)) (fun _ n => (mem_kernel p' (h' u mu) (z' u mu)).2 (mem_ker.1 n)) (α := k.Sub Unit) <|
        (P.rem_rem_eq_zero r (monic_N p' r')).1 <| (key r r' (fun _ => dvd_prod_of_mem _ mt) (fun _ => dvd_prod_of_mem _ mu) x).trans <|
          (P.within_rect (.pow b e) .one Q.ratio_self Q'.ratio_self n (by simp [multiples_one, F'.polys_eq_top])).eq_zero ((IsOper₂.rem r r').comp (.shear ha)) <|
            .of_forall fun i => rect_le fun f g d _ _ _ => ?_
      exact (congrArg _ shear_split).trans (rem₂_shear d _)
    rw [model_eq p h z, model_eq p' h' z'] at this
    exact mem_ker.2 ((key q q' (fun _ => dvd_rfl) (fun _ => dvd_rfl) x).symm.trans ((P.rem_rem_eq_zero q (monic_N p' q')).2
      ((this.trans (sup_le_sup inf_le_right inf_le_right)) (Lin.Map.mem_image.2 ⟨x, n, rfl⟩))))
  have second : F'.model 1 S' c' (ψ' · / Q'.scale) ≤ π.ker := fun x n => mem_ker.2 <|
    (P.within_rect .one (monic_N p' q') Q.ratio_self Q'.ratio_self (by simp [multiples_one, F.polys_eq_top]) (model_eq (F := F') p' h' z' ▸ n)).eq_zero o <|
      .of_forall fun i => rect_le fun _ _ _ d _ _ => rem₂_shear_right (q'.monic i) d
  have third : P.diag a ((𝐍).equation S c ψ) (∑ t ∈ S, ψ t) w w' ≤ π.ker := image_le fun x n => by
    obtain rfl | ⟨-, n, n', -, -, W, -, f⟩ := P.exists_degrees p p' l l' q n
    · simp
    refine mem_ker.2 (W.oper_eq_zero (.mul ha.neg q.poly) (f _) o (.of_forall fun i g _ => ?_))
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, shear_shear_neg]
    rw [mul_comm, rem₂_mul_left (q.monic i) dvd_rfl]
  have e := π.rk_exact (X := F.polys Unit (w / Q.scale) ⊓ F'.polys Unit (w' / Q'.scale))
  have b := rk_mono onto
  rw [P.rk_inf p p' l l', max_eq_left (q.nonneg.trans m.le), max_eq_left (q'.nonneg.trans m'.le)] at e
  rw [P.rk_inf p p' (m.le.trans l) (m'.le.trans l'), max_eq_left q.nonneg, max_eq_left q'.nonneg] at b
  refine (rk_mono (sup_le (le_inf (P.diag_le p p' l l' ha q) third) (le_inf inf_le_right (inf_le_of_left_le (sup_le first second))))).trans ?_
  rw [sub_div]; linarith

end Pair
end Grand.Line

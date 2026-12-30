import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.CommutingMatrix
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.NearlySurjective

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open Submodule (span)
open Free (κ pad vec FreeAmbientModule)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

section
variable {K α β : Type} [OpField K] [Fintype α] [Fintype β]

def lim : (I → K) →+* UltraPower (UltraPower (UltraPower K late) late) late := (MulSemiringAction.toRingHom 𝔖 _ regroup).comp mk₃

def limitMatrix₂ (W : I → Matrix α β K) := Matrix.of fun i j => lim (W · i j)

theorem tendsto_rank_limitMatrix (W : I → Matrix α β K) : Tendsto (Mx.rk <| W ·) tripleUltrafilter (𝓝 (Mx.rk (limitMatrix₂ W))) :=
  (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 _ regroup) (by simp) (limitMatrix W) ▸ tendsto_limitMatrix W :)

theorem ofReal_rk (W : Matrix α β K) : .ofReal (Mx.rk W) = Rk (Mx.img W) ⊥ := ENNReal.ofReal_toReal (Rk.ne_top _ _)

theorem span_columns (v : β → α → K) : span Kᵐᵒᵖ (range v) = Mx.img (.of fun i j => v j i) :=
  (Free.range_comb v).symm.trans (congrArg LinearMap.range (LinearMap.ext fun _ => funext fun _ => by simp [mulVec, dotProduct]))

theorem Rk_le_map {U V : Type} [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup V] [Module Kᵐᵒᵖ V] (f : U →ₗ[Kᵐᵒᵖ] V) {Z W : Submodule Kᵐᵒᵖ U} (l : Z ≤ W) :
    Rk Z ⊥ ≤ Rk (Z.map f) ⊥ + Rk (W ⊓ f.ker) ⊥ := (Rk.map_add_ker f Z).ge.trans (add_le_add le_rfl (Rk.mono_left (inf_le_inf_right _ l)))

end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} (R : Matrices Y.all 𝕋.base.C n)
  {a b c h u : Deg H} {s : Y.Ring} {ε η ρ : ℝ}

abbrev row (a : Deg H) := Mx.img (R.act a a 1)

def Thick (u : Deg H) (ρ η : ℝ) (a : Deg H) : Prop := ∀ ⦃s⦄, s ∈ Y.all.sec u → 1 - ρ ≤ ‖Y.fn s‖ →
  Rk (row R a ⊓ (Mx.lin (R.act a (a + u) s)).ker) ⊥ ≤ .ofReal η ∧ Rk (row R (a + u)) (Mx.img (R.act a (a + u) s)) ≤ .ofReal η

def Commutes (ξ : Fin (n h) → 𝕋.base.C) : Prop := ∀ c, R.act h h (Y.const c) *ᵥ ξ = op (ev (𝕋.change.j (.mk late c))) • ξ

theorem act_act (m : s ∈ Y.all.sec ↑(b - a)) {t} (k : t ∈ Y.all.sec ↑(c - b)) (v) : R.act b c t *ᵥ R.act a b s *ᵥ v = R.act a c (t * s) *ᵥ v := by
  rw [mulVec_mulVec, R.mul m k]

def actHom (a b : Deg H) : Y.all.sec ↑(b - a) →+ Matrix (Fin (n b)) (Fin (n a)) 𝕋.base.C := .mk' (R.act a b ·) fun s t => R.add s.2 t.2

@[simp] theorem act_zero : R.act a b 0 = 0 := (actHom R a b).map_zero

theorem mem_row (m : s ∈ Y.all.sec ↑(b - a)) (v) : R.act a b s *ᵥ v ∈ row R b := ⟨R.act a b s *ᵥ v, by simp [R.one_mul m]⟩

variable {R}

theorem Commutes.exists_comb [Fintype ι] {ξ} (o : Commutes R (h := h) ξ) {s : ι → Y.Ring} (m : ∀ j, s j ∈ Y.all.sec ↑(b - h)) (c : ι → Y.C) : ∃ t ∈ Y.all.sec ↑(b - h),
    Y.fn t = Free.comb (Y.fn <| s ·) c ∧ R.act h b t *ᵥ ξ = Free.comb (fun j => R.act h b (s j) *ᵥ ξ) fun j => ev (𝕋.change.j (c j)) := by
  obtain ⟨a, rfl⟩ := (UltraPower.mk_surjective late).comp_left c
  let t j : Y.all.sec ↑(b - h) := ⟨_, Y.all.mul_mem_sub (const_mem_sub (a j) h) (m j)⟩
  refine ⟨_, (∑ j, t j).2, by simp only [AddSubgroup.val_finsetSum, t, map_sum, map_mul, fn_const]; rfl, (congrArg (· *ᵥ ξ) (map_sum (actHom R h b) ..)).trans ?_⟩
  rw [sum_mulVec]
  exact Finset.sum_congr rfl fun j _ => (act_act R (const_mem_sub ..) (m j) ξ).symm.trans ((congrArg _ (o _)).trans ((Mx.lin (R.act h b (s j))).map_smul ..))

theorem exists_shared (big : X.IsBig u) (r : 0 < ρ) (p : 0 < η) (kh : Thick R u ρ η h) (kb : Thick R u ρ η b) : ∃ δ > 0, ∀ y, ‖y‖ ≤ δ → ∀ {ι : Type} [Fintype ι] (s : ι → Y.Ring),
    (∀ j, s j ∈ Y.all.sec ↑(b - h) ∧ y ∣ Y.fn (s j)) → Rk (⨆ j, Mx.img (R.act h b (s j))) ⊥ ≤ 3 * .ofReal η := by
  obtain ⟨D, c, le⟩ := exists_convex_ge (b - h)
  refine (exists_annihilator (Y := Y) c big.convex big.pos r).imp fun δ => .imp_right fun ann y l ι _ s m => ?_
  let G := Y.all.sec ↑(b - h) ⊓ (ideal Y.C y).toAddSubgroup.comap (Y.fn : Y.Ring →+ Y.Fn)
  obtain ⟨ε, q, few⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card ι) (by simp) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨⟨β, mβ, _, (dvd : Y.fn β = _)⟩, best⟩ := Free.exists_greatest (C := 𝕋.base.C) (G := G) (Rk.ne_top _ _)
    (.mk' (fun s : G => Mx.lin (R.act (h + u) (b + u) s.1)) fun s t => LinearMap.ext fun _ => by simp [R.add (mem_shift s.2.1 u) (mem_shift t.2.1 u), add_mulVec])
    (ε := ε) (mod_cast q.ne')
  simp only [AddMonoidHom.mk'_apply] at best
  obtain ⟨τ, mτ, large, zero⟩ := ann β (Y.sec_le le mβ) (dvd ▸ (Laurent.rank_mul_le_left ..).trans l)
  obtain ⟨θ, comm⟩ := exists_commuting τ s
  have m₁ : τ * Y.const ↑θ⁻¹ ∈ Y.all.sec u := by simpa only [add_zero] using Y.all.mul mτ (Y.const_mem_sec ↑θ⁻¹)
  have m₂ : Y.const θ * τ * Y.const ↑θ⁻¹ ∈ Y.all.sec u := by simpa only [zero_add, mul_assoc] using Y.all.mul (Y.const_mem_sec θ) m₁
  have ker {t} (m : t ∈ Y.all.sec u) (e : β * t = 0) : Mx.img (R.act h (h + u) t) ≤ (Mx.lin (R.act (h + u) (b + u) β)).ker := by
    rintro _ ⟨v, rfl⟩; simp [R.mul (mem_step m h) (mem_shift mβ u), e]
  have small : Rk (Mx.img (R.act (h + u) (b + u) β)) ⊥ ≤ .ofReal η := le_trans (Rk.mono_left <| by
    rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, by simp [R.mul_one (mem_shift mβ u)]⟩) ((Rk.map_bot ..).trans_le ((Rk.anti_right (ker mτ zero)).trans (kh mτ large).2))
  grw [Rk_le_map (Mx.lin (R.act b (b + u) (Y.const θ * τ * Y.const ↑θ⁻¹))) (W := row R b) (iSup_le fun j => by rintro _ ⟨v, rfl⟩; exact mem_row R (m j).1 v),
    (kb m₂ (by rwa [map_mul, map_mul, rank_mul_unit ((θ⁻¹.isUnit.map Y.const).map Y.fn), rank_unit_mul ((θ.isUnit.map Y.const).map Y.fn)])).1,
    Rk.triangle _ (Mx.img (R.act (h + u) (b + u) β)), small, Submodule.map_iSup,
    (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (ε : ℝ≥0∞) fun j _ => ?_).trans ((nsmul_eq_mul' ..).trans_le few.le))]
  · exact le_of_eq (by ring)
  have m₃ : s j * Y.const θ ∈ Y.all.sec ↑(b - h) := Y.all.mul_mem_sub (const_mem_sub _ h) (m j).1
  refine (Rk.mono_left ?_).trans (best ⟨_, m₃, (m j).2.trans (map_dvd Y.fn (dvd_mul_right (s j) (Y.const θ)))⟩)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨_, ker m₁ (by rw [← mul_assoc, zero, zero_mul]) ⟨v, rfl⟩, (act_act R (mem_step m₁ h) (mem_shift m₃ u) v).trans (.trans ?_ (act_act R (m j).1 (mem_step m₂ b) v).symm)⟩
  rw [(comm j).eq]; simp only [mul_assoc]

variable (R) in
structure Seed (h : Deg H) {r : ℝ} (pos : 0 < r) where
  ξ : I → Fin (n h) → 𝕋.base.C
  odd (q : I) : Commutes R (ξ q)
  small (q : I) : op (od (corner 𝕋.base.C (κ 𝕋.base pos q))) • ξ q = ξ q

namespace Seed
variable {r : ℝ} {pos : 0 < r} (t : Seed R h pos) {q : I}

abbrev pair (q : I) (b : Deg H) (s : Y.all.sec ↑(b - h)) := (ev (𝕋.change.hom (Y.fn s)), R.act h b s *ᵥ t.ξ q)

def graph (q : I) (b : Deg H) := span 𝕋.base.Cᵐᵒᵖ (range (t.pair q b))

theorem exists_small (big : X.IsBig u) (r : 0 < ρ) (p : 0 < η) (kh : Thick R u ρ η h) (kb : Thick R u ρ η b) : ∃ δ > 0, ∀ q y, ‖y‖ ≤ δ → ∀ {ι : Type} [Fintype ι] (x : ι → _),
    (∀ j, x j ∈ t.graph q b ∧ ev (𝕋.change.hom y) ∣ (x j).1) → Rk (span 𝕋.base.Cᵐᵒᵖ (range (x · |>.2))) ⊥ ≤ 4 * .ofReal η := by
  classical
  obtain ⟨δ, z, shared⟩ := exists_shared big r p kh kb
  refine ⟨_, half_pos z, fun q y l ι _ x m => ?_⟩
  choose k e using fun j => Finsupp.mem_span_range_iff_exists_finsupp.1 (m j).1
  let S := Finset.univ.sup (k · |>.support)
  replace e j : x j = ∑ s : S, k j s • t.pair q b s := (e j).symm.trans
    ((Finsupp.sum_of_support_subset _ (Finset.le_sup (f := (k · |>.support)) (Finset.mem_univ j)) (fun s x => x • t.pair q b s) fun _ _ => zero_smul ..).trans (S.sum_coe_sort _).symm)
  obtain ⟨w, small, near⟩ := exists_relations_nearly_spanned 𝕋.change (fun s : S => Y.fn s.1) y (lt_min p (half_pos z))
  let f := Free.comb (C := 𝕋.base.C) fun s : S => R.act h b s.1 *ᵥ t.ξ q
  let W := ⨆ s : {s // s ∈ Y.all.sec ↑(b - h) ∧ w ∣ Y.fn s}, Mx.img (R.act h b s)
  have few : Rk W ⊥ ≤ _ := Free.Rk_iSup_le fun t => shared w (by linarith [min_le_right η (δ / 2)]) (fun s : t => s.1.1) (·.1.2)
  refine (Rk.triangle _ W _).trans ((add_le_add (b := .ofReal η) ?_ few).trans_eq (by ring))
  refine le_trans (Rk.mono (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_)) (Submodule.map_le_iff_le_comap.2 ?_))
    ((Rk.map_le f ..).trans ((Rk_push_le ev ..).trans (near.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))))
  · have dvd := (m j).2
    rw [e, Prod.fst_sum] at dvd
    exact ⟨_, Submodule.span_mono (image_mono fun c m => by simpa using m)
      (Free.mem_span_ev (s := fun s : S => 𝕋.change.hom (Y.fn s.1)) (x := (k j · |>.unop)) dvd), by rw [e, Prod.snd_sum]; rfl⟩
  refine Submodule.span_le.2 (forall_mem_image.2 fun x m => Submodule.span_le.2 ?_
    (map_mem_span ev ((ev : 𝕋.base.C →+* _).toAddMonoidHom.compLeft _) (fun _ _ => funext fun _ => map_mul ev ..) m))
  rintro _ ⟨_, ⟨c, dvd, rfl⟩, rfl⟩
  obtain ⟨s, sec, val, eq⟩ := (t.odd q).exists_comb (fun s : S => s.1.2) c
  exact Submodule.mem_iSup_of_mem ⟨s, sec, by simpa [val] using dvd⟩ ⟨_, eq⟩

theorem cut_mem {x} (m : x ∈ t.graph q b) : (cut 𝕋.base.C 𝕋.base.Fn (κ 𝕋.base pos q) * x.1, x.2) ∈ t.graph q b := by
  refine (Submodule.span_le (p := (t.graph q b).comap ((lmul _ _).prodMap .id))).2 ?_ m
  rintro _ ⟨s, rfl⟩
  refine (congrArg (· ∈ t.graph q b) ?_).mpr ((t.graph q b).smul_mem (op (od (corner _ (κ 𝕋.base pos q)))) (Submodule.subset_span ⟨s, rfl⟩))
  exact Prod.ext ((commute_evenEmbedding_oddEmbedding ..).eq.symm.trans (congrArg _ (map_oddEmbedding (emb 𝕋.base.C 𝕋.base.Fn) _).symm))
    ((congrArg _ (t.small q).symm).trans ((Mx.lin (R.act h b s)).map_smul ..))

def nulls (b : Deg H) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (Fin (n b) → 𝕋.base.flat.C) :=
  ⨆ x : {x : I → _ // (∀ᶠ q in tripleUltrafilter, x q ∈ t.graph q b) ∧ IsNullModuloBase 𝕋.change (κ 𝕋.base pos) (x · |>.1)}, _ ∙ fun i => lim (x.1 · |>.2 i)

theorem nulls_le (big : X.IsBig u) (r : 0 < ρ) (p : 0 < η) (kh : Thick R u ρ η h) (kb : Thick R u ρ η b) : Rk (t.nulls b) ⊥ ≤ .ofReal (5 * η) := Free.Rk_iSup_le fun S => by
  classical
  obtain ⟨δ, z, small⟩ := t.exists_small big r p kh kb
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt (lt_min z p) (Fintype.card S)
  rw [← Submodule.span_range_eq_iSup, span_columns, ← ofReal_rk]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto (tendsto_rank_limitMatrix fun q => .of fun i (x : S) => (x.1.1 q).2 i) ?_)
  filter_upwards [eventually_all.2 fun x : S => x.1.2.1, eventually_all.2 fun x : S => x.1.2.2 ε ε0] with q mem null
  choose y k ly lk dvd using null
  obtain ⟨w, l, gcd⟩ : ∃ w, ‖w‖ ≤ (.univ : Finset S).card * ε ∧ ∀ j ∈ Finset.univ, w ∣ y j := by
    induction (.univ : Finset S) using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert j s o i =>
      obtain ⟨w, l, i⟩ := i
      obtain ⟨v, a, b, m⟩ := Variety.exists_gcd (y j) w
      exact ⟨v, by push_cast [Finset.card_insert_of_notMem o]; linarith [ly j], Finset.forall_mem_insert .. |>.2 ⟨⟨_, a.symm⟩, fun j m => dvd_trans ⟨_, b.symm⟩ (i j m)⟩⟩
  have few := small q w (l.trans (lt_min_iff.1 lt).1.le) _ fun j => ⟨Submodule.smul_mem _ (op (1 - k j)) (t.cut_mem (mem j)),
    (map_dvd ev (map_dvd 𝕋.change.hom (gcd j (by simp)))).trans (dvd j)⟩
  have rest : Rk (⨆ j : S, (img (k j)).map (Mx.lin (replicateCol Unit (j.1.1 q).2) ∘ₗ .pi fun _ => .id)) ⊥ ≤ .ofReal η :=
    (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal ε) fun j _ => by
      grw [Rk.map_bot, Rk.anti_right bot_le, Rk_img]; exact ENNReal.ofReal_le_ofReal (lk j)).trans
      (by rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]; exact ENNReal.ofReal_le_ofReal (lt_min_iff.1 lt).2.le))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_rk, ← span_columns, ENNReal.ofReal_mul' p.le]
  refine le_trans (Rk.mono_left (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) ((Rk.sup_le_add ..).trans ((add_le_add few rest).trans_eq (by simp; ring)))
  exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨j, rfl⟩, _, Submodule.mem_iSup_of_mem j ⟨k j, Submodule.mem_span_singleton_self _, rfl⟩,
    by ext; simp [mulVec, dotProduct, mul_sub]⟩

end Seed

end FormsAsCovers.Summit.Far.Tame

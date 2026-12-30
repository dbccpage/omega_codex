import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.Continuity
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {h : ℕ}
variable {CL CR : BracketCopyData B.toPlaces h} {M M1 L ι Y : ℝ} {F : W.K → ℂ} {l nF Kb K3 j Z : ℝ} {G : ℂ → ℂ} {KG y' : ℝ}
  (x : Ctx W c i CL CR M M1 L ι Y F l nF Kb K3 j Z G KG y') (vdm : Bool)

lemma σl_z (zv aL aR : ℝ) (a : Fin h) : σl (h := h) zv aL aR (Sum.inl (Sum.inl a)) = zv ∧
    σl (h := h) zv aL aR (Sum.inr (Sum.inl a)) = zv := ⟨rfl, rfl⟩
lemma σl_a (zv aL aR : ℝ) : σl (h := h) zv aL aR (Sum.inl (Sum.inr 0)) = aL ∧
    σl (h := h) zv aL aR (Sum.inr (Sum.inr 0)) = aR := ⟨rfl, rfl⟩

lemma reg_between {zmax : ℝ} {σ lo hi : K2 h → ℝ} (hlo : Reg c ι y' zmax lo) (hhi : Reg c ι y' zmax hi)
    (hσ : σ ∈ Icc lo hi) : Reg c ι y' zmax σ := by
  obtain ⟨hz, ⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := hlo
  obtain ⟨hz', ⟨-, a2, -⟩, ⟨-, b2, -⟩⟩ := hhi
  refine ⟨fun a => ⟨(hz a).1.trans (hσ.1 _), (hσ.2 _).trans (hz' a).2.1, (hz a).2.2.1.trans (hσ.1 _),
      (hσ.2 _).trans (hz' a).2.2.2⟩,
    ⟨a1.trans (hσ.1 _), (hσ.2 _).trans a2, a3.imp id fun h => h.trans (hσ.1 _)⟩,
    ⟨b1.trans (hσ.1 _), (hσ.2 _).trans b2, b3.imp id fun h => h.trans (hσ.1 _)⟩⟩

lemma reg_σl {zmax zv aL aR : ℝ} (hz : 2 * ι ≤ zv) (hz' : zv ≤ zmax) (hL : -(c.ϑ / 20) ≤ aL) (hL' : aL ≤ c.ϑ)
    (hL3 : y' = 0 ∨ 3 * y' ≤ aL) (hR : -(c.ϑ / 20) ≤ aR) (hR' : aR ≤ c.ϑ) (hR3 : y' = 0 ∨ 3 * y' ≤ aR) :
    Reg c ι y' zmax (σl (h := h) zv aL aR) :=
  ⟨fun _ => ⟨hz, hz', hz, hz'⟩, ⟨hL, hL', hL3⟩, ⟨hR, hR', hR3⟩⟩

include x

lemma x_le : y' ≤ c.ϑ / 20 ∧ 0 ≤ y' ∧ 0 < ι ∧ ι ≤ c.ϑ / 20 ∧ 0 < c.ϑ :=
  ⟨x.yy, x.y0, x.env.ι0, x.env.ιy, x.env.ϑ⟩

lemma differentiableAt_Br_update_of_reg {zmax : ℝ} {q : K2 h → ℂ} (hq : Reg c ι y' zmax (reP q)) (k : K2 h) :
    DifferentiableAt ℂ (fun z => Br W i CL CR Y F (Function.update q k z)) (q k) := by
  have hw := exponentsAtLeast_of_region x hq
  refine differentiableAt_Br_update_of_Wr x.env q k ?_ ?_ <;> rw [Function.update_eq_self]
  · exact hw.1
  · exact hw.2

omit x in
lemma differentiableAt_comp_update₂ {f : (K2 h → ℂ) → ℂ} {q : K2 h → ℂ} (hf : DifferentiableAt ℂ f q) (k : K2 h) :
    DifferentiableAt ℂ (fun z => f (Function.update q k z)) (q k) := by
  refine DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun z => Function.update q k z) (x := q k) ?_
    (differentiableAt_pi.2 fun m => ?_)
  · simpa using hf
  · by_cases hm : m = k
    · subst hm; simp
    · simp [hm]

lemma differentiableAt_comp_update (q : K2 h → ℂ) (k k' : K2 h) : DifferentiableAt ℂ (fun z => G (Function.update q k z k')) (q k) := by
  refine DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun z => Function.update q k z k') (x := q k) (x.Gd _) ?_
  by_cases hm : k' = k
  · subst hm; simp
  · simp [hm]

lemma differentiableAt_div_comp_update {q : K2 h → ℂ} (k k' : K2 h) (hk : q k' ≠ 0) :
    DifferentiableAt ℂ (fun z => G (Function.update q k z k') / Function.update q k z k') (q k) := by
  refine (differentiableAt_comp_update x q k k').div ?_ (by simpa using hk)
  by_cases hm : k' = k
  · subst hm; simp
  · simp [hm]

lemma shift_z {a : ℝ} (ha : 0 < a) (ha' : a ≤ c.ϑ) (ha3 : y' = 0 ∨ 3 * y' ≤ a) {z₁ : ℝ} (hz : 2 * ι ≤ z₁) :
    ∫ s, I0 W i CL CR vdm j Z Y F G (ln (σl (h := h) (2 * ι) a a) s) =
      ∫ s, I0 W i CL CR vdm j Z Y F G (ln (σl z₁ a a) s) := by
  obtain ⟨-, -, hι, hιy, hϑ⟩ := x_le x
  have hl : Reg c ι y' z₁ (σl (h := h) (2 * ι) a a) := reg_σl le_rfl hz (by linarith) ha' ha3 (by linarith) ha' ha3
  have hh : Reg c ι y' z₁ (σl (h := h) z₁ a a) := reg_σl hz le_rfl (by linarith) ha' ha3 (by linarith) ha' ha3
  have hal : ∀ σ ∈ Icc (σl (h := h) (2 * ι) a a) (σl z₁ a a),
      σ (Sum.inl (Sum.inr 0)) = a ∧ σ (Sum.inr (Sum.inr 0)) = a := fun σ hσ =>
    ⟨le_antisymm (hσ.2 (Sum.inl (Sum.inr 0))) (hσ.1 (Sum.inl (Sum.inr 0))),
      le_antisymm (hσ.2 (Sum.inr (Sum.inr 0))) (hσ.1 (Sum.inr (Sum.inr 0)))⟩
  refine Box.shift (F := I0 W i CL CR vdm j Z Y F G) ⟨fun σ hσ _ => ?_, fun q hq k _ => ?_, ⟨PBd h j L Z z₁ a a * (KG * KG * (|a|⁻¹ * |a|⁻¹)) *
      BBd h c L l nF Kb K3 Y, fun σ hσ s => ?_⟩⟩ ?_
  · obtain ⟨e1, e2⟩ := hal σ hσ
    exact (I0_cont x vdm (reg_between hl hh hσ) (e1 ▸ ha.ne') (e2 ▸ ha.ne')).aestronglyMeasurable
  · obtain ⟨e1, e2⟩ := hal _ hq
    have hr := reg_between hl hh hq
    have n1 : q (Sum.inl (Sum.inr 0)) ≠ 0 := fun h => ha.ne' (by rw [← e1]; simp [reP, h])
    have n2 : q (Sum.inr (Sum.inr 0)) ≠ 0 := fun h => ha.ne' (by rw [← e2]; simp [reP, h])
    simp only [I0, qα, qL, qR]
    refine DifferentiableAt.congr_of_eventuallyEq ((((differentiableAt_comp_update₂ (differentiableAt_Pk x vdm hr) k).mul (differentiableAt_div_comp_update x k (Sum.inl (Sum.inr 0)) n1)).mul
      (differentiableAt_div_comp_update x k (Sum.inr (Sum.inr 0)) n2)).mul (differentiableAt_Br_update_of_reg x hr k)) (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply]
    congr!
  · obtain ⟨e1, e2⟩ := hal σ hσ
    simpa [e1, e2] using I0_bd x vdm (reg_between hl hh hσ) (e1 ▸ ha.ne') (e2 ▸ ha.ne') s
  · rintro ((a | a) | (a | a)) <;> simp [σl, hz]

set_option maxHeartbeats 800000 in
lemma shift_gen (hy : y' = 0) (k k' : K2 h)
    (hk2 : k = Sum.inl (Sum.inr 0) ∧ k' = Sum.inr (Sum.inr 0) ∨ k = Sum.inr (Sum.inr 0) ∧ k' = Sum.inl (Sum.inr 0))
    (lo hi : K2 h → ℝ) (hl : Reg c ι y' (2 * ι) lo) (hh : Reg c ι y' (2 * ι) hi) (hk : ∀ m ≠ k, lo m = hi m)
    (ha : lo k < 0) (hb : 0 < hi k) {o : ℝ} (ho : o ≠ 0) (hok : lo k' = o) (hok' : hi k' = o) :
    ∫ s, I0 W i CL CR vdm j Z Y F G (ln lo s) = ∫ s, I0 W i CL CR vdm j Z Y F G (ln hi s) := by
  obtain ⟨-, -, hι, hιy, hϑ⟩ := x_le x
  have hko : ∀ σ ∈ Icc lo hi, σ k' = o := fun σ hσ =>
    le_antisymm (hok' ▸ hσ.2 k') (hok ▸ hσ.1 k')
  set R : (K2 h → ℂ) → ℂ := fun q => KernelProduct CL CR vdm j Z q * (G (q k) * (G (q k') / q k')) with hR
  have hI : ∀ q, I0 W i CL CR vdm j Z Y F G q = R q * (Br W i CL CR Y F q / q k) := fun q => by
    rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [I0, hR, qα, qL, qR] <;> ring
  have hG : ∀ σ ∈ Icc lo hi, ∀ s, ‖G (ln σ s k)‖ ≤ KG * w1 (s k) ∧ ‖G (ln σ s k')‖ ≤ KG * w1 (s k') := fun σ hσ s => by
    obtain ⟨g1, g2⟩ := G_bd x (reg_between hl hh hσ) s
    rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g1, g2⟩
    · exact ⟨g2, g1⟩
  simp only [hI]
  refine cross (Bf := Br W i CL CR Y F) (R := R) (MB := BBd h c L l nF Kb K3 Y) (CR := PBd h j L Z (2 * ι) 0 0 * (Z ^ (c.ϑ : ℝ) + Z ^ (-c.ϑ)) ^ 2 * (KG * KG * |o|⁻¹))
    lo hi k hk ha hb (fun q hq => Br_eq_zero₂ x.env ?_)
    (fun q hq => by convert differentiableAt_Br_update_of_reg x (reg_between hl hh hq) k using 3; congr!) (fun q hq => ?_) (fun q hq => ?_) (fun σ hσ s => ?_) ?_ ?_
  · rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hq
    · exact Or.inr hq
  · have hw := exponentsAtLeast_of_region x (reg_between hl hh hq)
    exact norm_Br_le_BBd x.env hw.1 hw.2
  · have n : q k' ≠ 0 := fun h => ho (by rw [← hko _ hq]; simp [reP, h])
    refine DifferentiableAt.congr_of_eventuallyEq
      ((differentiableAt_comp_update₂ (differentiableAt_Pk x vdm (reg_between hl hh hq)) k).mul ((differentiableAt_comp_update x q k k).mul (differentiableAt_div_comp_update x k k' n)))
      (Eventually.of_forall fun z => ?_)
    simp only [hR, Pi.mul_apply]
    congr!
  · have hr := reg_between hl hh hσ
    have hP := Pk_bound_prod_weights x vdm hr s
    obtain ⟨g1, g2⟩ := hG σ hσ s
    have hn := inv_norm_verticalLine_le σ s k' (hko σ hσ ▸ ho)
    rw [hko σ hσ] at hn
    have hZ : ∀ a : ℝ, -c.ϑ ≤ a → a ≤ c.ϑ → Z ^ a ≤ Z ^ (c.ϑ : ℝ) + Z ^ (-c.ϑ) := fun a h1 h2 => by
      rcases le_total 1 Z with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans (le_add_of_nonneg_right (Real.rpow_nonneg x.Z0.le _))
      · exact (Real.rpow_le_rpow_of_exponent_ge x.Z0 h h1).trans (le_add_of_nonneg_left (Real.rpow_nonneg x.Z0.le _))
    have hzz : Z ^ σ (Sum.inl (Sum.inr 0)) * Z ^ σ (Sum.inr (Sum.inr 0)) ≤ (Z ^ (c.ϑ : ℝ) + Z ^ (-c.ϑ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hZ _ (by linarith [hr.2.1.1]) hr.2.1.2.1) (hZ _ (by linarith [hr.2.2.1]) hr.2.2.2.1)
        (Real.rpow_nonneg x.Z0.le _) (by have := x.Z0; positivity)
    have e0 : wP s = ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a)))) *
        (w1 (s k) * w1 (s k')) := by
      rw [productWeight_eq_prod_mul_prod]; rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hW : 0 ≤ ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a)))) :=
      mul_nonneg (Finset.prod_nonneg fun a _ => w1_nonneg _) (Finset.prod_nonneg fun a _ => w1_nonneg _)
    have hP' : ‖KernelProduct CL CR vdm j Z (ln σ s)‖ ≤ PBd h j L Z (2 * ι) 0 0 * (Z ^ (c.ϑ : ℝ) + Z ^ (-c.ϑ)) ^ 2 *
        ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a)))) := by
      refine hP.trans (mul_le_mul_of_nonneg_right ?_ hW)
      simp only [PBd, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left hzz (sq_nonneg _)
    have i2 : ‖G (ln σ s k')‖ * ‖ln σ s k'‖⁻¹ ≤ KG * w1 (s k') * |o|⁻¹ :=
      mul_le_mul g2 hn (inv_nonneg.2 (norm_nonneg _)) (le_trans (norm_nonneg _) g2)
    have i1 := mul_le_mul g1 i2 (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))) (le_trans (norm_nonneg _) g1)
    rw [e0]
    simp only [hR, norm_mul, norm_div, div_eq_mul_inv, norm_inv]
    refine (mul_le_mul hP' i1 (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))))
      (le_trans (norm_nonneg _) hP')).trans (le_of_eq ?_)
    ring
  all_goals
    simp only [← hI]
  · exact (I0_cont x vdm hl (by rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact ha.ne | exact hok ▸ ho)
      (by rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact ha.ne | exact hok ▸ ho))
  · exact (I0_cont x vdm hh (by rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hb.ne' | exact hok' ▸ ho)
      (by rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact hb.ne' | exact hok' ▸ ho))


lemma I0_int {σ : K2 h → ℝ} {zmax : ℝ} (hσ : Reg c ι y' zmax σ) (hl : σ (Sum.inl (Sum.inr 0)) ≠ 0)
    (hr : σ (Sum.inr (Sum.inr 0)) ≠ 0) :
    ‖∫ s, I0 W i CL CR vdm j Z Y F G (ln σ s)‖ ≤
      PBd h j L Z zmax (σ (Sum.inl (Sum.inr 0))) (σ (Sum.inr (Sum.inr 0))) *
        (KG * KG * (|σ (Sum.inl (Sum.inr 0))|⁻¹ * |σ (Sum.inr (Sum.inr 0))|⁻¹)) *
        BBd h c L l nF Kb K3 Y * ∫ s : K2 h → ℝ, wP s := by
  refine (norm_integral_le_of_norm_le (integrable_productWeight.const_mul _)
    (Eventually.of_forall (I0_bd x vdm hσ hl hr))).trans (le_of_eq ?_)
  rw [integral_const_mul]

theorem main_b (hy : y' = c.ϑ / 20) :
    ‖∫ s, I0 W i CL CR vdm j Z Y F G (ln (σl (h := h) (2 * y' + 2 * ι) (3 * y' + ι) (3 * y' + ι)) s)‖ ≤
      PBd h j L Z (2 * ι) (3 * y' + ι) (3 * y' + ι) * (KG * KG * ((3 * y')⁻¹ * (3 * y')⁻¹)) *
        BBd h c L l nF Kb K3 Y * ∫ s : K2 h → ℝ, wP s := by
  obtain ⟨hyy, hy0, hι, hιy, hϑ⟩ := x_le x
  have ha : 0 < 3 * y' + ι := by linarith
  rw [← shift_z x vdm ha (by linarith) (Or.inr (by linarith)) (by linarith : 2 * ι ≤ 2 * y' + 2 * ι)]
  have hr : Reg c ι y' (2 * ι) (σl (h := h) (2 * ι) (3 * y' + ι) (3 * y' + ι)) :=
    reg_σl le_rfl le_rfl (by linarith) (by linarith) (Or.inr (by linarith)) (by linarith) (by linarith) (Or.inr (by linarith))
  refine (I0_int x vdm hr ha.ne' ha.ne').trans ?_
  simp only [σl_a, abs_of_pos ha]
  have hi : (3 * y' + ι)⁻¹ ≤ (3 * y')⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hw := exponentsAtLeast_of_region x (q := ln (σl (h := h) (2 * ι) (3 * y' + ι) (3 * y' + ι)) 0) (zmax := 2 * ι) (by rwa [realPart_verticalLine])
  have hB : 0 ≤ BBd h c L l nF Kb K3 Y := le_trans (norm_nonneg _) (norm_Br_le_BBd x.env hw.1 hw.2)
  have hP : 0 ≤ PBd h j L Z (2 * ι) (3 * y' + ι) (3 * y' + ι) := by
    have := x.Z0; unfold PBd; positivity
  have hW : 0 ≤ ∫ s : K2 h → ℝ, wP s := integral_nonneg productWeight_nonneg
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul hi hi (inv_nonneg.2 ha.le) (inv_nonneg.2 (by linarith))) ?_) hP) hB) hW
  exact mul_self_nonneg _

theorem main_0 (hy : y' = 0) :
    ‖∫ s, I0 W i CL CR vdm j Z Y F G (ln (σl (h := h) (2 * y' + 2 * ι) (3 * y' + ι) (3 * y' + ι)) s)‖ ≤
      PBd h j L Z (2 * ι) (-(c.ϑ / 20)) (-(c.ϑ / 20)) * (KG * KG * ((c.ϑ / 20)⁻¹ * (c.ϑ / 20)⁻¹)) *
        BBd h c L l nF Kb K3 Y * ∫ s : K2 h → ℝ, wP s := by
  obtain ⟨-, -, hι, hιy, hϑ⟩ := x_le x
  have hy20 : -(c.ϑ / 20) < 0 := by linarith
  have hreg : ∀ p q : ℝ, -(c.ϑ / 20) ≤ p → p ≤ ι → -(c.ϑ / 20) ≤ q → q ≤ ι → Reg c ι y' (2 * ι) (σl (h := h) (2 * ι) p q) :=
    fun p q h1 h2 h3 h4 => reg_σl le_rfl le_rfl h1 (by linarith) (Or.inl hy) h3 (by linarith) (Or.inl hy)
  have hkL : ∀ (p p' q : ℝ) (m : K2 h), m ≠ Sum.inl (Sum.inr 0) → σl (2 * ι) p q m = σl (2 * ι) p' q m := by
    intro p p' q m hm
    rcases m with (a | a) | (a | a) <;> first | rfl | exact absurd (by rw [Fin.fin_one_eq_zero a]) hm
  have hkR : ∀ (p q q' : ℝ) (m : K2 h), m ≠ Sum.inr (Sum.inr 0) → σl (2 * ι) p q m = σl (2 * ι) p q' m := by
    intro p q q' m hm
    rcases m with (a | a) | (a | a) <;> first | rfl | exact absurd (by rw [Fin.fin_one_eq_zero a]) hm
  have h1 := shift_gen x vdm hy _ _ (Or.inl ⟨rfl, rfl⟩) (σl (h := h) (2 * ι) (-(c.ϑ / 20)) ι) (σl (2 * ι) ι ι)
    (hreg _ _ le_rfl (by linarith) (by linarith) le_rfl) (hreg _ _ (by linarith) le_rfl (by linarith) le_rfl)
    (hkL _ _ _) hy20 hι hι.ne' rfl rfl
  have h2 := shift_gen x vdm hy _ _ (Or.inr ⟨rfl, rfl⟩) (σl (h := h) (2 * ι) (-(c.ϑ / 20)) (-(c.ϑ / 20)))
    (σl (2 * ι) (-(c.ϑ / 20)) ι) (hreg _ _ le_rfl (by linarith) le_rfl (by linarith))
    (hreg _ _ le_rfl (by linarith) (by linarith) le_rfl) (hkR _ _ _) hy20 hι hy20.ne rfl rfl
  rw [hy]
  norm_num only [mul_zero, zero_add]
  rw [← h1, ← h2]
  have hr : Reg c ι y' (2 * ι) (σl (h := h) (2 * ι) (-(c.ϑ / 20)) (-(c.ϑ / 20))) :=
    reg_σl le_rfl le_rfl le_rfl (by linarith) (Or.inl hy) le_rfl (by linarith) (Or.inl hy)
  refine (I0_int x vdm hr ?_ ?_).trans (le_of_eq ?_)
  · simp [σl, hϑ.ne']
  · simp [σl, hϑ.ne']
  · simp only [σl_a, abs_neg, abs_of_pos (by linarith : 0 < c.ϑ / 20)]

end ArtinGaloisProofs.EmptyConfigurationTerm

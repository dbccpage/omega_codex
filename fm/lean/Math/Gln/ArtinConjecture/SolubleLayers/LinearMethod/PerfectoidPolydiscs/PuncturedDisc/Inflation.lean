import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.FunctionAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.PolarParts
noncomputable section
open Filter Topology
open PadicHodge (Cfl Qp)
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec hiding deg Emb
open Blk Blk.Tilt Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F) {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [NormedAlgebra ℂ_[p] S] [IsScalarTower (PadicAlgCl p) ℂ_[p] S]
set_option linter.unusedSectionVars false
variable (δ : Kˣ →ₜ* Rˣ)

theorem exists_lim {x : ℕ → Blk.Per p R} (h : ∀ J, Tendsto (fun n => Per.res J (x (n + 1) - x n)) atTop (𝓝 0)) : ∃ y, Tendsto x atTop (𝓝 y) := by
  simp only [map_sub] at h
  choose y t using fun J => cauchySeq_tendsto_of_complete (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero (f := fun n => Per.res J (x n)) (h J))
  obtain ⟨z, e⟩ := Per.exists_of_compatible y fun J J' k => tendsto_nhds_unique (((Ann.continuous_res k).tendsto _).comp (t J))
    (by simpa [Function.comp_def] using t J')
  exact ⟨z, tendsto_per.2 fun J => e J ▸ t J⟩

theorem exists_ker_cob {z : reciprocityKer K → Blk.Per p R} (c : Continuous z) (m : ∀ g h, z (g * h) = z g + g.1 • z h) : ∃ x, ∀ g, z g + (g.1 • x - x) = 0 := by
  obtain ⟨E, e, mono, e0, H⟩ := exists_interval_exhaustion
  let P (n) (x : Blk.Per p R) := ∀ g, ‖Per.res (E n) (z g + (g.1 • x - x))‖ ≤ e n
  have step (n x) : ∃ y, P (n + 1) (x + y) ∧ (P n x → ‖Per.res (E n) y‖ ≤ 2 * e n) := by
    obtain ⟨μ⟩ := Tate.haar R (E (n + 1)) (reciprocityKer_le_cycKer K) one_lt_two
    obtain ⟨f, cf, hf⟩ : ∃ f : reciprocityKer K → _, Continuous f ∧ ∀ g, f g = Per.res (E (n + 1)) (z g + (g.1 • x - x)) :=
      ⟨_, (Per.continuous_res _).comp (c.add ((continuous_subtype_val.smul continuous_const).sub continuous_const)), fun _ => rfl⟩
    obtain ⟨y, hy⟩ := Ann.dense_res.exists_dist_lt (μ.mean f) (lt_min (e0 (n + 1)) (mul_pos two_pos (e0 n)))
    rw [dist_eq_norm', lt_min_iff] at hy
    refine ⟨y, fun g => ?_, fun h => ?_⟩
    · have := μ.cocycle cf (Ann.ia (R := R) (J := E (n + 1)) g.1) (Ann.continuous_annulusAction _) g (fun _ _ => map_mul _ _ _) fun h => by
        rw [hf, hf, hf, annulusAction_res_of_mem_reciprocityKer g.2, ← map_add]; congr 1
        simp only [m, smul_add, smul_sub, Subgroup.coe_mul, mul_smul]; ring
      refine ultrametric_norm_le_of_eq_add ((Ann.norm_annulusAction_le g.1 _).trans hy.1.le) ((norm_neg _).trans_le hy.1.le) ?_
      simp only [hf, map_add, map_sub, smul_add, annulusAction_res_of_mem_reciprocityKer g.2] at this ⊢
      linear_combination this
    · have le : E n ≤ E (n + 1) := mono n.le_succ
      have b (x : Ann p R _) : ‖Ann.res le x‖ ≤ ‖x‖ := Ann.norm_mor_le _ _ _
      refine ultrametric_norm_le_of_eq_add ((b _).trans hy.2.le) (b := Ann.res le (μ.mean f)) ?_ (by simp)
      rw [← μ.mean_map (σ' := fun g x => Ann.ia g.1 x) (Ann.res le).toRingHom b (fun _ _ => Ann.res_annulusAction _ _ _) cf (Ann.res (p := p) (R := R) le)
        (Ann.continuous_res _) fun _ _ => map_mul _ _ _]
      exact Haar.norm_mean_le _ ((Ann.continuous_res _).comp' cf) fun g => by rw [hf, Ann.res_res]; exact h g
  choose y y1 y2 using step
  obtain ⟨x, s⟩ : ∃ x : ℕ → Blk.Per p R, ∀ n, x (n + 1) = x n + y n (x n) := ⟨Nat.rec 0 fun n x => x + y n x, fun _ => rfl⟩
  have ev : ∀ᶠ n in atTop, P n (x n) := eventually_atTop.2 ⟨1, fun | n + 1, _ => s n ▸ y1 _ _⟩
  obtain ⟨l, t⟩ := exists_lim (x := x) fun J => NormedAddGroup.tendsto_nhds_zero.2 fun ε h => by
    filter_upwards [ev, H J _ (half_pos h)] with n a b
    rw [s, add_sub_cancel_left]; exact ((norm_res_le b.1 _).trans (y2 _ _ a)).trans_lt (by linarith only [b.2])
  refine ⟨l, fun g => tendsto_nhds_unique (((t.const_smul g.1).sub t).const_add (z g)) (tendsto_per.2 fun J => ?_)⟩
  rw [map_zero]
  exact NormedAddGroup.tendsto_nhds_zero.2 fun ε h => (ev.and (H J ε h)).mono fun n a => ((norm_res_le a.2.1 _).trans (a.1 g)).trans_lt a.2.2

theorem exists_descent {b : weil K → Blk.Per p R} (c : Continuous b) (m : ∀ v w, recip v = 1 ∨ recip w = 1 → b (v * w) = b v + tp δ v (b w)) :
    ∃ x, ∃ a : Kˣ → Fn Λ R, Continuous a ∧ ∀ w, toPer (a (recip w)) = b w + (tp δ w x - x) := by
  have T {w} (h : recip w = 1) (x) : tp δ w x = w.1 • x := by simp [characterTwist_apply, h]
  obtain ⟨x, z⟩ := exists_ker_cob (K := K) (z := fun g => b ⟨g, (reciprocityKer_le_inertia g.2).1⟩) (c.comp (continuous_subtype_val.subtype_mk _)) (by
    rintro ⟨_, v, h, rfl⟩ ⟨_, w, _, rfl⟩; exact (m v w (.inl h)).trans (congrArg _ (T h _)))
  use x
  obtain ⟨B, e⟩ : ∃ B : weil K → _, ∀ w, B w = b w + (tp δ w x - x) := ⟨_, fun _ => rfl⟩
  have cB : Continuous B := (c.add (continuous_pi_iff.1 (cob_mem (ofChar δ) fun _ => x).1 ())).congr (by simp [e, cob_apply])
  have M (v w : weil K) (h : recip v = 1 ∨ recip w = 1) : B (v * w) = B v + tp δ v (B w) := by simp only [e, m v w h, characterTwist_mul, map_add, map_sub]; ring
  have Z (w : weil K) (h : recip w = 1) : B w = 0 := by rw [e, T h]; exact z ⟨w, mem_reciprocityKer h⟩
  have E (v w : weil K) (h : recip v = recip w) : B w = B v := by
    have k : recip (v⁻¹ * w) = 1 := by simp [h]
    simpa [Z _ k] using M v _ (.inr k)
  choose a ha using fun w => (mem_inv_iff Λ (x := B w)).1 (mem_inv.2 fun v h =>
    .trans (by rw [M _ _ (.inl h), Z v h, T h, zero_add]) (E w (v * w) (by simp [h])))
  choose s hs using recip_surjective (K := K)
  have k (w) : toPer (a (s (recip w))) = B w := (ha _).trans (E _ _ (hs _).symm)
  exact ⟨a ∘ s, (quot_recip K).continuous_comp_iff.1 ((isEmbedding_toPer Λ R).continuous_iff.2 (cB.congr fun w => (k w).symm)), fun w => (k w).trans (e w)⟩

@[simp] theorem toPer_tw (w) (f : Fn Λ R) : toPer (Fn.tw δ (recip w) f) = tp δ w (toPer f) := by
  rw [Fn.tw_apply, map_smul, toPer_eq (smul_mem w (toPer_mem f)) (by simp [val_smul _ (toPer_mem f)]), characterTwist_apply]

def infl : Fn.Z1 Λ δ →ₗ[R] Blk.Z1 (ofChar δ) where
  toFun b := ⟨fun w _ => toPer (b.1 (recip w)), continuous_pi fun _ => continuous_toPer.comp (b.2.1.comp recip.continuous),
    fun v w => funext fun _ => by simp [b.2.2]⟩
  map_add' _ _ := Subtype.ext (funext₂ fun _ _ => map_add toPer _ _)
  map_smul' r _ := Subtype.ext (funext₂ fun _ _ => map_smul toPer r _)
@[simp] theorem infl_apply (b w i) : (infl Λ δ b).1 w i = toPer (b.1 (recip w)) := rfl

def cl : Fn.Z1 Λ δ →ₗ[R] Blk.H δ := Coh.mk _ ∘ₗ infl Λ δ
theorem cl_apply (b) : cl Λ δ b = cls _ (infl Λ δ b).1 := (cls_eq (infl Λ δ b).2).symm

theorem exists_infl {z} (h : z ∈ Blk.Z1 (ofChar δ)) : ∃ x, ∃ b : Fn.Z1 Λ δ, ∀ w, toPer (b.1 (recip w)) = z w () + (tp δ w x - x) := by
  obtain ⟨x, a, c, e⟩ := exists_descent Λ δ (continuous_pi_iff.1 h.1 ()) (by simp [h.2])
  refine ⟨x, ⟨a, c, recip_surjective.forall₂.2 fun v w => toPer_inj ?_⟩, e⟩
  rw [← map_mul, e]; simp [e, h.2, characterTwist_mul]; ring

theorem cl_surjective : Function.Surjective (cl Λ δ) := fun x => by
  obtain ⟨z, h, rfl⟩ := Coh.exists_cls x
  obtain ⟨x, b, e⟩ := exists_infl Λ δ h
  exact ⟨b, (cl_apply ..).trans ((cls_eq_iff (infl Λ δ b).2 h).2 ⟨fun _ => x, funext₂ fun w () => by simp [cob_apply, e]⟩)⟩

variable {Λ δ}
theorem exists_of_cob (b : Kˣ → Fn Λ R) (x) (h : ∀ w, toPer (b (recip w)) = tp δ w x - x) : ∃ f, toPer f = x ∧ ∀ u, b u = Fn.tw δ u f - f := by
  obtain ⟨f, rfl⟩ := (mem_inv_iff Λ (x := x)).1 (mem_inv.2 fun w e => by
    have := (h w).symm
    rw [e, ← map_one recip, h] at this
    simpa [characterTwist_apply, e, sub_eq_zero] using this)
  exact ⟨f, rfl, recip_surjective.forall.2 fun w => toPer_inj (by simp [h])⟩

theorem cl_eq_zero {b} : cl Λ δ b = 0 ↔ ∃ f, ∀ u, b.1 u = Fn.tw δ u f - f := by
  rw [cl_apply, cls_eq_zero (infl Λ δ b).2]
  exact ⟨fun ⟨x, e⟩ => (exists_of_cob b.1 (x ()) fun w => by simpa [cob_apply] using congr($e w ()).symm).imp fun _ => And.right,
    fun ⟨f, e⟩ => ⟨fun _ => toPer f, funext₂ fun _ _ => by simp [cob_apply, e]⟩⟩

theorem map_cl (φ : R →A[ℂ_[p]] S) {η} (h : Spec φ.toRingHom δ η) {b : Fn.Z1 Λ δ} {b' : Fn.Z1 Λ η} (e : ∀ u, Fn.map φ (b.1 u) = b'.1 u) :
    h.map (cl Λ δ b) = cl Λ η b' := by
  rw [cl_apply, cl_apply, Spec.map, h.over.map_cls (infl Λ δ b).2]
  refine congrArg _ (funext₂ fun w _ => .symm ?_)
  rw [infl_apply, infl_apply, ← e]
  exact toPer_eq (fun g k => by rw [← Per.map_act, toPer_mem _ g k]) fun y => by rw [val_map _ _ (toPer_mem _), val_toPer, Fn.ev_map]

theorem killsH2 {g : R} (h : ∀ c : weil K → weil K → Unit → Blk.Per p R, Continuous ↿c →
    (∀ u v w, c (u * v) w + c u v = Blk.tw (ofChar δ) u (c v w) + c u (v * w)) →
    ∃ b : weil K → Unit → Blk.Per p R, Continuous b ∧ ∀ u v, g • c u v = Blk.tw (ofChar δ) u (b v) - b (u * v) + b u) : Fn.KillsH2 Λ δ g := fun c cc m => by
  obtain ⟨b, cb, e⟩ := h (fun v w _ => toPer (c (recip v) (recip w)))
    (continuous_toPer.comp (cc.comp (recip.continuous.prodMap recip.continuous.fst')))
    fun u v w => funext fun _ => by simpa using congrArg toPer (m (recip u) (recip v) (recip w))
  replace e (u v) := congrFun (e u v) ()
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, tw_eq] at e
  obtain ⟨x, a, ca, k⟩ := exists_descent Λ δ (b := fun w => b w () - g • toPer (c 1 1)) ((continuous_pi_iff.1 cb ()).sub continuous_const) fun v w h => by
    have : c (recip v) (recip w) = Fn.tw δ (recip v) (c 1 1) := by
      obtain h | h := h
      · simpa [h] using (m 1 1 (recip w)).symm
      · simpa [h] using m (recip v) 1 1
    have e := e v w
    rw [this, toPer_tw] at e
    rw [map_sub, map_smul]; linear_combination e
  refine ⟨fun u => a u + g • c 1 1, ca.add continuous_const, recip_surjective.forall₂.2 fun v w => toPer_inj ?_⟩
  simp only [← map_mul, map_add, map_sub, map_smul, toPer_tw, k, e, characterTwist_mul]; ring

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂

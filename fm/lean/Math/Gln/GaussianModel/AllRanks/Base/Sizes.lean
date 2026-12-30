import Gln.GaussianModel.AllRanks.Base.Thick
import Gln.GaussianModel.AllRanks.Theta.Defs
import Gln.GaussianModel.AllRanks.Theta.DivisorProperties

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {ι : Type} [Finite ι] {I J : Type*} {H : General v L} {c w s t δ ε Λ : ℝ} {l : Filter I} {T : I → Frame Ω G P} {𝓑 : Set (Ω.Sub ι)}
  {ψ ψ' : Profile G} {x y : P}

theorem General.size_of_tilt {X : Ω.Sub ι} (x : v.field X) (p : 0 < Λ) (h : H.Le (H.tilt Λ X) s) : H.Size X s (s / Λ) :=
  H.size_of_mean x h (div_eq_inv_mul s Λ ▸ h.mul (inv_nonneg.2 p.le)) (.of_forall fun _ => div_eq_inv_mul (H.tilt Λ X _) Λ ▸ hasSize_tiltHt p le_rfl)

theorem IsEquation.shift {F F' : Auto Ω} {B} (h : IsEquation v x ψ ψ' F B ε) (f : v.field F.1.graph) {τ : v.Hom v (.refl G)}
    (k : τ.Takes x y) (g) (e : F'.1.graph = perm g (τ.emb F.1.graph)) : IsEquation v y ψ ψ' F' (perm g (τ.emb B)) ε := by
  have b := h.bdl.1
  refine ⟨k.rational, h.mass_eq, by simpa [τ.subbundle_emb_iff b] using h.bdl, fun {S} o => ?_, by simpa [e, τ.emb.dist_eq b f] using h.dist_le, ?_,
    by simpa [τ.ht_eq b, τ.emb.rk_eq b] using h.ht_near, fun {X} x => ?_⟩
  · rw [e, on_perm, Base.on_emb_iff τ.emb f] at o
    exact on_perm.2 (τ.emb.on b (h.on o))
  · obtain ⟨B', -, l, d⟩ := ((h.hasDiv.hom_refl k b).perm g).exists_bundle_divisorHeight_le
    rwa [dist_le_zero.1 d] at l
  · have p : 0 ≤ ψ.mass + ε := add_nonneg ψ.mass_nonneg h.nonneg
    have := Base.least_hom τ b (a := 2 * (ψ.mass + ε)) (b := -(ψ.mass + ε)) (c := v.ht B - (ψ.mass + ε) * rk B) (by positivity)
      (fun X x => by linarith [dist_eq_two_mul_excess X B ▸ h.least x]) (X := perm g⁻¹ X) (by simpa)
    rw [← (perm g⁻¹).dist_eq, perm_inv_perm, dist_eq_two_mul_excess, v.ht_perm, τ.ht_eq b, τ.emb.rk_eq b, HaarGroup.Level.scale_refl]
    rw [v.ht_perm] at this
    linarith

namespace IsBase
variable (h : IsBase H c w l T)
include h

omit [IsRich Ω] in
theorem comp {l' : Filter J} {f : J → I} (k : Tendsto f l' l) : IsBase H c w l' fun j => T (f j) :=
  ⟨h.pos, h.one_le, k.eventually h.frame, fun u a b d => k.eventually (h.tilt u a b d)⟩

theorem move (g : I → Equiv.Perm Site) : IsBase H c w l fun i => (T i).move (g i) := by
  refine ⟨h.pos, h.one_le, h.frame.mono fun i f => ⟨v.move_mem f.1 _, f.2.1, by simp [f.2.2]⟩, fun u a b d => ?_⟩
  filter_upwards [h.tilt u.copies a b d] with i k B m s o t z
  have := k _ ⟨B, m, t.1, (g i)⁻¹, rfl⟩ s (on_perm.2 (On.mono o (by simp [Set.subset_def, Set.mem_image_equiv]))) (t.perm _)
    (z.mono (H.rational.mono fun y r => by
      rw [General.tilt, (v.val y).map_perm _ t.1.1, H.emb.map_perm _ (v.const_val r t.1.1), tiltHt_perm]; rfl))
  rw [← perm_perm_inv (g i) B, v.Γ_move, H.emb.map_perm _ (v.const_Γ ..)]
  simpa using this

theorem size (u : UniformlyNearlyConstantOnCells v 𝓑) (t1 : 1 ≤ t) (s δ : ℝ) (p : 0 < ε) : ∀ᶠ i in l, ∀ B ∈ 𝓑, On (T i).sitesᶜ B → TargetLe v B (t * w) →
    w * Nat.card ι ≤ s → H.Size B s δ → HasSize (H.emb (v.Γ (T i) B)) (4 * c * t * s + ε) (2 * c * t * δ + ε) := by
  by_cases z : 0 ≤ s ∧ 0 ≤ δ
  swap
  · exact .of_forall fun _ _ _ _ _ _ k => (z ⟨k.size_nonneg, k.error_nonneg⟩).elim
  obtain ⟨s0, δ0⟩ := z
  have c0 := one_pos.trans_le h.one_le
  have t0 := one_pos.trans_le t1
  obtain ⟨Λ, q, e⟩ : ∃ Λ > 0, Λ * (2 * c * t * δ + ε) = 4 * c * t * s + ε := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  filter_upwards [h.tilt u t1 q (half_pos p)] with i k B m o a b z
  refine (hasSize_tiltHt q ((k B m _ o a (z.le Λ q.le)).trans ?_)).mono le_rfl ((div_le_iff₀' q).2 e.ge)
  linarith [mul_le_mul_of_nonneg_left b (mul_pos c0 t0).le, mul_pos q p]

theorem tilt_K (t1 : 1 ≤ t) (lt : ψ.mass < t * w) (q : 0 < Λ) (p : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ (F : Auto Ω) x B, v.field F.1.graph →
    IsEquation v x ψ ψ' F B η → ∀ᶠ i in l, ∀ (τ : v.Hom v (.refl G)) y s, τ.Takes x y → H.Le (H.tilt Λ (τ.emb F.1.graph)) s →
      tiltHt Λ (H.emb ((T i).K (ψ.about y))) ≤ c * t * (s + 2 * w) + ε := by
  have w0 := h.pos
  have c0 := mul_pos (one_pos.trans_le h.one_le) (one_pos.trans_le t1)
  have small (a) {b : ℝ} (z : 0 < b) : ∀ᶠ η in 𝓝[>] (0 : ℝ), a * η ≤ b :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (mul_zero a)).eventually_le_const z)
  filter_upwards [small 1 (sub_pos.2 lt), small (c * t * Λ + Λ * (w⁻¹ * (3 + 2 * w))) (half_pos p)] with η η₁ η₂ F x B f e
  filter_upwards [h.frame, h.tilt (.shifts e.bdl) t1 q (half_pos p)] with i ⟨m, ew, top⟩ k τ y s xy z
  obtain big | le := le_total (T i).width ψ.mass
  · have := z.nonneg fun _ => tiltHt_nonneg q.le _
    rw [(T i).K_eq_bot.2 (by simpa), H.emb.map_bot, tiltHt_neutral q.le (Class.bot _)]; positivity
  obtain ⟨g, o⟩ := exists_on_compl (T i).countable (τ.emb F.1.graph)
  obtain ⟨F', eF⟩ : ∃ F' : Auto Ω, F'.1.graph = perm g (τ.emb F.1.graph) :=
    ⟨Auto.copy g (Auto.map τ.emb.toPHom F), by rw [Auto.graph_copy, Auto.graph_map _ f]⟩
  replace e := e.shift f xy g eF
  rw [← eF] at o
  have d := (e.dist_Γ_le m o le).2
  have u : (T i).unit = w⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [top, ew, w0.le] using ((T i).rk_K 0).symm)
  rw [u, ew, ← H.emb.dist_eq (v.const.map (v.const_Γ ..)) (v.const_K m (xy.rational.div ψ)), H.emb.map_map _ (v.const_Γ ..), dist_comm] at d
  replace k := k _ ⟨τ, g, rfl⟩ (s + Λ * η) (e.on o) (TargetLe.mono ⟨e.bdl, fun _ => e.target⟩ (by linarith))
    ((z.add_const _).mono (H.rational.mono fun y r => by
      have f' := τ.field f
      have f'' : v.field F'.1.graph := eF ▸ v.field.perm_mem g f'
      refine (tiltHt_le_add q.le _ (H.emb (v.val y F'.1.graph))).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ q.le))
      · rw [eF, (v.val y).map_perm _ f', H.emb.map_perm _ (v.const_val r f'), tiltHt_perm]; rfl
      · rw [H.emb.dist_eq (v.const_val r e.bdl.1) (v.const_val r f'')]; exact ((v.val y).dist_le e.bdl.1 f'').trans e.dist_le))
  refine (tiltHt_le_add q.le _ _).trans ((add_le_add ((Theta.tiltHt_le_of_size q.le (·.map _)).trans k) (mul_le_mul_of_nonneg_left d q.le)).trans ?_)
  rw [show (Nat.card (Unit ⊕ Unit) : ℝ) = 2 by simp]
  linarith

variable {l' : Filter J} [l'.NeBot] {F : J → Auto Ω}

theorem size_K (j : Disjoint (ψ.about x) (ψ'.about x)) (d : HasDivisor v x (⇑ψ - ⇑ψ') l' F) (z : ∀ δ > 0, ∀ᶠ j in l', H.Size (F j).1.graph s δ)
    (p : 0 < δ) : ∀ᶠ i in l, HasSize (H.emb ((T i).K (ψ.about x))) (6 * c * (s + w)) δ := by
  have w0 := h.pos
  have c0 := one_pos.trans_le h.one_le
  have s0 := (z 1 one_pos).exists.choose_spec.size_nonneg
  obtain big | le := le_total w ψ.mass
  · filter_upwards [h.frame] with i f
    rw [(T i).K_eq_bot.2 (by simpa [f.2.1]), H.emb.map_bot]
    exact (HasSize.of_neutral (Class.bot _)).mono (by positivity) p.le
  obtain ⟨Λ, q, e⟩ : ∃ Λ > 0, Λ * δ = 6 * c * (s + w) := ⟨_, by positivity, div_mul_cancel₀ _ p.ne'⟩
  obtain ⟨η, k, η0⟩ := ((h.tilt_K (ψ := ψ) (ψ' := ψ') one_le_two (by linarith) q (mul_pos c0 w0)).and self_mem_nhdsWithin).exists
  obtain ⟨n, ⟨B, b⟩, z⟩ := ((d.isEquation j η0).and (z (w / 2 / Λ) (by positivity))).exists
  filter_upwards [k _ x B z.field b] with i k
  refine (hasSize_tiltHt q ((k (.ofLe (.refl _) rfl) x _ ⟨b.rational, fun _ _ => rfl⟩ (z.le Λ q.le)).trans ?_)).mono le_rfl ((div_le_iff₀' q).2 e.ge)
  rw [mul_div_cancel₀ _ q.ne']; linarith [mul_nonneg c0.le s0]

end IsBase

theorem General.HasShifts.size_generic (shifts : H.HasShifts) : ∃ k ≥ 0, ∀ {I : Type*} {J : Type} {c w s δ : ℝ} {l : Filter I} {T} {l' : Filter J} [l'.NeBot]
    {F : J → Auto Ω} {ψ ψ' : Profile G}, IsBase H c w l T → Disjoint (ψ.about v.base) (ψ'.about v.base) → HasDivisor v v.base (⇑ψ - ⇑ψ') l' F →
    (∀ δ > 0, ∀ᶠ j in l', H.Size (F j).1.graph s δ) → 0 < δ → ∀ᶠ i in l, H.Size ((T i).K (ψ.about v.pt)) (6 * c * (k * s + w)) δ := by
  obtain ⟨f, k, mean, shifts⟩ := shifts
  replace mean := mean.trans (le_max_left k 1)
  have k0 : 0 < max k 1 := by positivity
  generalize max k 1 = k at mean k0
  refine ⟨k, k0.le, fun {I J c w s δ l T l' _ F ψ ψ'} h j d z p => ?_⟩
  have w0 := h.pos
  have c0 := one_pos.trans_le h.one_le
  have s0 := (z 1 one_pos).exists.choose_spec.size_nonneg
  obtain big | le := le_total w ψ.mass
  · filter_upwards [h.frame] with i f
    rw [(T i).K_eq_bot.2 (by simpa [f.2.1])]
    exact (General.Size.neutral (Class.bot _) (by simp)).mono (by positivity) p.le
  obtain ⟨Λ, q, e⟩ : ∃ Λ > 0, Λ * δ = 6 * c * (k * s + w) := ⟨_, by positivity, div_mul_cancel₀ _ p.ne'⟩
  obtain ⟨η, K, η0⟩ := ((h.tilt_K (ψ := ψ) (ψ' := ψ') one_le_two (by linarith) q (mul_pos c0 w0)).and self_mem_nhdsWithin).exists
  obtain ⟨n, ⟨B, b⟩, z⟩ := ((d.isEquation j η0).and (z (w / 2 / k / Λ) (by positivity))).exists
  filter_upwards [K _ _ B z.field b, h.frame] with i K m
  refine (H.size_of_tilt (v.field_K m.1 ψ) q (Mean.Le.trans (((mean.mul (c := c * 2 * (s + w / 2 / k)) (by positivity)).add_const (5 * c * w)).mono ?_)
    ?_)).mono le_rfl ((div_le_iff₀' q).2 e.ge)
  · filter_upwards [shifts, H.rational] with y ⟨τ, t⟩ r
    have := K τ y _ ⟨r, fun A a => ((t (X := A)).2.1 a).trans ((t (X := _)).1 (v.const_val v.rational_base a)).symm⟩ (((t (X := _)).2.2 z).le Λ q.le)
    rw [mul_left_comm Λ, mul_div_cancel₀ _ q.ne'] at this
    rw [General.tilt, v.val_K y m.1]; linarith
  · linear_combination 2 * c * (mul_div_cancel₀ (w / 2) k0.ne' + 2 * k * s0)
end Grand

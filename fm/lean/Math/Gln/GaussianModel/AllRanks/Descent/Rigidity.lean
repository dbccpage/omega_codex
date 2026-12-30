import Gln.GaussianModel.AllRanks.Descent.Main

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology Far Grand.Descent HaarGroup

variable {τ : Scale} {L k₀ k Ω Ω' : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {ι P P' : Type} [Finite ι] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor k]
  [Complete k] [IsRich k] [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  [MulAction (FarGroup n) P'] [Points (FarGroup n) P'] {C : Maass.Curve Ω (FarGroup n) P} {C' : Maass.Curve Ω' (FarGroup n) P'} {v : C.Var} {v' : C'.Var} {A : Ω.Sub ι}

namespace Descent.IsOver
variable {D₀ : Maass.Curve k₀ (FarGroup n) (Fin n → 𝔸)} {D : Maass.Curve k (FarGroup n) (Fin n → 𝔸)}

theorem exists_hom_ext {e : D₀.Ext C} {e' : D.Ext C'} (h : IsOver e v) (h' : IsOver e' v') (i : D₀.Ext D) (z : i.pt 0 = 0) : ∃ ρ : v.Hom v' (.refl _),
    (∀ {ι : Type} [Finite ι] (X : k₀.Sub ι), ρ.emb (e.emb X) = e'.emb (i.emb X)) ∧
    ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v.field A → ∀ u, v'.val (e'.pt u) (ρ.emb A) = ρ.emb (v.val (e.pt u) A) := by
  obtain ⟨ρ, c, val⟩ := h.exists_hom h' i.hom (a := .refl _) (p := one_pos) rfl 0
  exact ⟨ρ, c, fun a u => by simpa [z] using val a (shift u)⟩

theorem exists_function {e : D.Ext C} {e' : D.Ext C'} (h : IsOver e v) (h' : IsOver e' v') (b : v.Subbundle₃ A) {Y : _ → k.Sub ι} {l}
    (t : Tendsto (fun u => dist (v.val (e.pt u) A) (e.emb (Y u))) l (𝓝 0)) : ∃ A', v'.Subbundle₃ A' ∧ Tendsto (fun u => dist (v'.val (e'.pt u) A') (e'.emb (Y u))) l (𝓝 0) := by
  obtain ⟨ρ, c, val⟩ := h.exists_hom_ext h' (.refl D) rfl
  exact ⟨_, (ρ.subbundle_emb_iff b.1).2 b, t.congr fun u => by
    rw [val b.1, ← ρ.emb.dist_eq (v.const_le (v.const_val (h.rational u) b.1)) (v.const_le (h.const _)), c]; rfl⟩

end Descent.IsOver

namespace IsGeneric
variable [IsRich L] [HasCopies L] [Motives.HasReadings L] {j : SitedFieldEmbedding (Const L) k} {T : FarModel k n} (h : IsGeneric W j T) {σ : SitedFieldEmbedding (Sht W n) k}

theorem eq_emb (c : σ.comp (Sht.const W n) = j)
    (frames : ∀ U ∈ (Sht.line W n).frames, ∃ U' ∈ h.line.frames, U'.width = U.width ∧ ∀ E, U'.K E = σ (U.K E)) : σ = h.emb := by
  subst c
  have mem {U} (m : U ∈ (Sht.line W n).frames) : U.map σ ∈ h.line.frames :=
    let ⟨U', m', w, K⟩ := frames U m; h.isFull_line _ m' _ (.of_near w.symm fun _ _ p => ⟨U', .refl _, by simp [K, p.le]⟩)
  let e : (Sht.line W n).Ext h.line := { Curve.Ext.ofMap (Sht.line W n) σ with mem }
  refine SitedFieldEmbedding.ext fun _ _ X => ?_
  rw [h.emb_alike X ((Sht.isGeneric W n).map σ) fun w => alike_of_turn fun s _ p => ?_, (Sht.isGeneric W n).emb_map, Sht.emb_model, SitedFieldEmbedding.id_apply]
  have m := (Sht.isGeneric W n).frame_mem w
  have l (l : Cond n) : h.line.labels (((Sht.isGeneric W n).frame w).map σ) l = σ ((Sht.line W n).labels ((Sht.isGeneric W n).frame w) l) := by
    rw [Curve.labels, Curve.labels, Hom.map_inf]; exact congrArg _ (e.kernelAtInfinity_frame_eq_emb m _)
  simpa only [l, labels_frame] using exists_turn_labels (h.frame_mem w) (mem m) (by simp) (h.frame_K_zero w) (by simp [frame_K_zero]) s p

theorem eq_emb_flow_act {ξ : ℝ} {g : GL (Fin n) 𝔸} (lin : g ∈ linearGL n) (c : σ.comp (Sht.const W n) = j) (frames : ∀ U ∈ (Sht.line W n).frames, ∃ U' ∈ h.line.frames,
    U'.width = Real.exp ξ * 𝔸.absDet g * U.width ∧ ∀ E, U'.K (Real.exp ξ • (E.divisorProfile.move g).div) = σ (U.K E)) (X : (Sht W n).Sub ι) :
    σ X = h.emb (Sht.flow W n ξ (Sht.act W g X)) := by
  rw [← h.eq_emb (σ := σ.comp ((Sht.act W g⁻¹).comp (Sht.flow W n (-ξ)))) (c ▸ SitedFieldEmbedding.ext (by simp)) fun U m => ?_]
  · simp [Sht.flow_flow]
  obtain ⟨U₁, m, w₁, -, K₁⟩ := Sht.exists_frame_flow (-ξ) m
  obtain ⟨U₂, m, w₂, -, K₂⟩ := Sht.exists_frame_act (inv_mem lin) m
  obtain ⟨U', m, w, K⟩ := frames U₂ m
  refine ⟨U', m, by rw [w, w₂, w₁, map_inv, Real.exp_neg]; field_simp [(𝔸.absDet_pos g).ne'], fun E => ?_⟩
  rw [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply, ← K₁, ← K₂, ← K]
  congr 1; ext; simp [Real.exp_nonneg, Real.exp_neg, mul_nonneg]

theorem exists_function {e : h.line.Ext C} {e' : (Sht.line W n).Ext C'} (a : IsOver e v) (a' : IsOver e' v') (b : v.Subbundle₃ A) {Y : _ → (Sht W n).Sub ι}
    (t : Tendsto (fun u => dist (v.val (e.pt u) A) (e.emb (h.emb (Y u)))) (cocompact _) (𝓝 0)) :
    ∃ A', v'.Subbundle₃ A' ∧ Tendsto (fun u => dist (v'.val (e'.pt u) A') (e'.emb (Y u))) (cocompact _) (𝓝 0) := by
  obtain ⟨Ω₀, _, _, _, P₀, _, _, C₀, e₀, v₀, _, f₀, a₀⟩ := exists_over _ (Sht.isGeneric W n).isFull_line
  obtain ⟨Ω₁, _, _, _, P₁, _, _, C₁, e₁, v₁, _, f₁, a₁⟩ := exists_over _ h.isFull_line
  obtain ⟨A, b, t⟩ := a.exists_function a₁ b t
  obtain ⟨ρ, c, val⟩ := a₀.exists_hom_ext a₁ h.lineExt rfl
  obtain ⟨B, bdl, ne⟩ := exists_not_const v₀
  have k := a₀.isCoordinate one_pos bdl
  obtain ⟨B', coord, same⟩ := (k.hom (j' := e₁.emb.comp h.emb) (x' := e₁.pt 0) (e := .refl _) (p := one_pos) ρ
    (by rw [farAt_map _ e₀.injective, farAt_map _ e₁.injective]; exact tendsto_id) (a₀.rational 0) (fun X => ⟨a₀.const X, c X⟩)
    fun _ f => val f 0).exists_areCoordinates f₁ (a₁.rational 0) (fun _ => a₁.const _)
      ((ρ.const_iff (k.bdl 0).1).not.2 (((a₀.flow _).const_iff bdl.1).not.2 ne))
  obtain ⟨A, field, rfl⟩ : ρ.emb.range A := by
    refine (Theorem.out coord).generate ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, v₀.const_le (a₀.const X), c X⟩) (fun m i g => ?_) b.1 fun ε p => ?_
    · obtain ⟨B₀, k₀, z⟩ := k.exists_dilate f₀ (a₀.rational 0) a₀.const m
      have f := (k₀.bdl i).1
      rw [eq_of_orbit ((coord.coordinate m).bdl i).1 (ρ.field f) (e₁.pt 0) fun g => by
        rw [same, ← map_smul, ← map_smul, val f, map_smul e₀.pt, z, ← map_smul]; exact val (k.bdl i).1 _, ρ.tr_eq trivial f]
      exact ρ.emb.range_self (v₀.field_tr _ f)
    rw [farAt_map _ e₁.injective]
    rw [← PointTopology.far_eq_cocompact (G := FarGroup n)] at t
    exact ((t.comp (tendsto_farAt 0)).eventually_le_const p).frequently.mono fun g l => ⟨Y (g • 0), by rw [← map_smul]; exact l⟩
  exact a₀.exists_function a' ((ρ.subbundle_emb_iff field).1 b) (t.congr fun u => by
    rw [← ρ.emb.dist_eq (v₀.const_le (v₀.const_val (a₀.rational u) field)) (v₀.const_le (a₀.const _)), c, ← val field]; rfl)

end IsGeneric
end Grand

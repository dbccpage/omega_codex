import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Semisimplification
noncomputable section
open Classical Module
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigG
variable {E G : Type} [Field E] [IsAlgClosed E] [Group G]
theorem sub {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Nontrivial V] (ρ : G →* End E V) (N N' : Subgroup G) [hN : N.Normal] (F : G)
    (hc : ∀ n ∈ N, ∀ b ∈ N', ρ n * ρ b = ρ b * ρ n) (hs : Submodule.span E (ρ '' {g | ∃ n ∈ N, ∃ b ∈ N', g = n * b}) = ⊤) :
    ∃ W : Submodule E V, W ≠ ⊥ ∧ (∀ n ∈ N, ∀ x ∈ W, ρ n x ∈ W) ∧ (∀ x ∈ W, ρ F x ∈ W) ∧ ∀ W' ≤ W, (∀ n ∈ N, ∀ x ∈ W', ρ n x ∈ W') → W' = ⊥ ∨ W' = W := by
  let St : Submodule E V → Prop := fun W => ∀ n ∈ N, ∀ x ∈ W, ρ n x ∈ W
  have inv : ∀ g x, ρ g (ρ g⁻¹ x) = x := fun g x => by rw [← End.mul_apply, ← map_mul]; simp
  have all : ∀ (v : V) (U : Submodule E V), v ≠ 0 → (∀ n ∈ N, ∀ b ∈ N', ρ n (ρ b v) ∈ U) → U = ⊤ := fun v U v0 h => eq_top_iff.2 fun y _ => by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one E v0
    have : Submodule.span E (ρ '' {g | ∃ n ∈ N, ∃ b ∈ N', g = n * b}) ≤ U.comap (LinearMap.applyₗ v) := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨n, hn, b, hb, rfl⟩, rfl⟩; simpa using h n hn b hb)
    simpa [hf] using this (hs ▸ Submodule.mem_top : f.smulRight y ∈ _)
  obtain ⟨W0, ⟨a0, a1⟩, a2⟩ := (measure fun W : Submodule E V => finrank E W).wf.has_min {W | W ≠ ⊥ ∧ St W} ⟨⊤, top_ne_bot, fun _ _ _ _ => trivial⟩
  have sim : ∀ W W' : Submodule E V, finrank E W ≤ finrank E W0 → W' ≤ W → St W' → W' = ⊥ ∨ W' = W := fun W W' h1 h2 h3 =>
    or_iff_not_imp_left.2 fun h4 => Submodule.eq_of_le_of_finrank_le h2 (h1.trans (not_lt.1 (a2 W' ⟨h4, h3⟩)))
  obtain ⟨U, ⟨u0, u1⟩, u2⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian E V) {U | U ≠ ⊤ ∧ St U} ⟨⊥, bot_ne_top, fun n _ x hx => by simp_all⟩
  obtain ⟨w0, hw0, w00⟩ := (Submodule.ne_bot_iff _).1 a0
  obtain ⟨b0, hb0, hw⟩ : ∃ b ∈ N', ρ b w0 ∉ U := by
    by_contra! h
    exact u0 (all w0 U w00 fun n hn b hb => u1 n hn _ (h b hb))
  have b1 : St (W0.map (ρ b0)) := by
    rintro n hn _ ⟨x, hx, rfl⟩
    exact ⟨_, a1 n hn x hx, (LinearMap.congr_fun (hc n hn b0 hb0) x).symm⟩
  have b2 := Submodule.finrank_map_le (ρ b0) W0
  have b3 : ρ b0 w0 ∈ W0.map (ρ b0) := ⟨_, hw0, rfl⟩
  generalize W0.map (ρ b0) = W at b1 b2 b3
  generalize ρ b0 w0 = w at hw b3
  have cp : IsCompl W U := ⟨disjoint_iff.2 ((sim W _ b2 inf_le_left fun n hn x hx => ⟨b1 n hn x hx.1, u1 n hn x hx.2⟩).resolve_right fun e => hw (e.ge b3).2),
    codisjoint_iff.2 (by
      by_contra h
      refine u2 _ ⟨h, fun n hn x hx => ?_⟩ (lt_of_le_of_ne le_sup_right fun e => hw (e.ge (Submodule.mem_sup_left b3)))
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]; exact Submodule.add_mem_sup (b1 n hn y hy) (u1 n hn z hz))⟩
  let π : End E V := W.subtype ∘ₗ W.linearProjOfIsCompl U cp
  have p1 : ∀ x ∈ W, π x = x := fun x hx => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left cp ⟨x, hx⟩)
  have p2 : ∀ x ∈ U, π x = 0 := fun x hx => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right cp ⟨x, hx⟩)
  have p3 : ∀ x, π x ∈ W := fun x => Subtype.property _
  have p4 : ∀ n ∈ N, ∀ x, π (ρ n x) = ρ n (π x) := fun n hn x => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (cp.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ U)
    simp [p1 _ hy, p2 _ hz, p1 _ (b1 n hn y hy), p2 _ (u1 n hn z hz)]
  clear_value π
  have w1 : w ≠ 0 := fun e => hw (e ▸ U.zero_mem)
  obtain ⟨b, hb, hθ⟩ : ∃ b ∈ N', π (ρ b (ρ F w)) ≠ 0 := by
    by_contra! h
    have := all (ρ F w) (LinearMap.ker π) (fun e => w1 (by simpa [e] using (inv F⁻¹ w).symm)) fun n hn b hb => by simp [p4 n hn, h b hb]
    exact w1 ((p1 w b3).symm.trans (this.ge trivial))
  let θ : End E V := π * ρ b * ρ F * π
  have t1 : ∀ n ∈ N, ∀ x, θ (ρ n x) = ρ (F * n * F⁻¹) (θ x) := fun n hn x => by
    have := hN.conj_mem n hn F
    simp only [θ, End.mul_apply]
    rw [← p4 _ this, ← End.mul_apply (ρ (F * n * F⁻¹)), hc _ this b hb, p4 n hn]
    simp only [← End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    simp
  have t2 : LinearMap.range θ = W := (sim W _ b2 (by rintro _ ⟨x, rfl⟩; exact p3 _) (by
    rintro n hn _ ⟨x, rfl⟩
    exact ⟨_, (t1 _ (hN.conj_mem' n hn F) x).trans (by simp [mul_assoc])⟩)).resolve_left fun e => hθ (by
      have : θ w = 0 := e.le ⟨w, rfl⟩
      simpa [θ, p1 w b3] using this)
  let H : Submodule E (End E V) :=
    { carrier := {h | (∀ n ∈ N, ∀ x, h (ρ n x) = ρ n (h x)) ∧ ∀ x, h (π x) = h x}
      add_mem' := fun a b => ⟨fun n hn x => by simp [a.1 n hn, b.1 n hn], fun x => by simp [a.2, b.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c h a => ⟨fun n hn x => by simp [a.1 n hn], fun x => by simp [a.2]⟩ }
  have : Nontrivial H := ⟨⟨π, p4, fun x => p1 _ (p3 x)⟩, 0, fun e => w1 ((p1 w b3).symm.trans (LinearMap.congr_fun (congrArg Subtype.val e) w))⟩
  let T : End E H := (LinearMap.mulLeftRight E (ρ F⁻¹, θ)).restrict fun h a => ⟨fun n hn x => by
    simp only [LinearMap.mulLeftRight_apply, End.mul_apply, t1 n hn, a.1 _ (hN.conj_mem n hn F)]
    simp only [← End.mul_apply (ρ _) (ρ _), ← map_mul]; simp [mul_assoc], fun x => by simp [θ, p1 _ (p3 x)]⟩
  obtain ⟨c, hc⟩ := End.exists_eigenvalue T
  obtain ⟨h, h1⟩ := hc.exists_hasEigenvector
  have h2 : ∀ x, h.1 (θ x) = c • ρ F (h.1 x) := fun x => by
    have : ρ F⁻¹ (h.1 (θ x)) = c • h.1 x := LinearMap.congr_fun (congrArg Subtype.val h1.apply_eq_smul) x
    rw [← map_smul, ← this, inv]
  have c0 : c ≠ 0 := fun e => h1.2 (Subtype.ext (LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := t2.ge (p3 x)
    rw [← h.2.2, ← hy, h2, e]; simp))
  refine ⟨LinearMap.range h.1, fun e => h1.2 (Subtype.ext (LinearMap.range_eq_bot.1 e)), ?_, ?_, fun W' a b => sim _ _ (le_trans ?_ b2) a b⟩
  · rintro n hn _ ⟨x, rfl⟩; exact ⟨_, h.2.1 n hn x⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨c⁻¹ • θ x, by rw [map_smul, h2, smul_smul, inv_mul_cancel₀ c0, one_smul]⟩
  · refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le h.1 W)
    rintro _ ⟨x, rfl⟩; exact ⟨_, p3 x, h.2.2 x⟩
theorem mat {d : ℕ} (hd : 1 ≤ d) (ρ : G →* Matrix (Fin d) (Fin d) E) (N N' : Subgroup G) [hN : N.Normal] (F : G)
    (hc : ∀ n ∈ N, ∀ b ∈ N', ρ n * ρ b = ρ b * ρ n) (hs : Submodule.span E (ρ '' {g | ∃ n ∈ N, ∃ b ∈ N', g = n * b}) = ⊤) :
    ∃ (e : ℕ) (P : Matrix (Fin d) (Fin e) E) (P' : Matrix (Fin e) (Fin d) E), 1 ≤ e ∧ P' * P = 1 ∧ (∀ g, g ∈ N ∨ g = F → ρ g * P = P * (P' * ρ g * P)) ∧
      Submodule.span E ((fun g => P' * ρ g * P) '' N) = ⊤ := by
  have : NeZero d := ⟨by omega⟩
  let R : G →* End E (Fin d → E) := (Matrix.toLinAlgEquiv' (R := E) (n := Fin d)).toAlgHom.toMonoidHom.comp ρ
  have hR : ∀ g, R g = Matrix.toLin' (ρ g) := fun _ => rfl
  obtain ⟨W, w0, w1, w2, w3⟩ := sub R N N' F (fun n hn b hb => by simp only [hR, End.mul_eq_comp, ← Matrix.toLin'_mul, hc n hn b hb]) (by
    have := congrArg (Submodule.map (Matrix.toLin' (R := E)).toLinearMap) hs
    rwa [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.image_comp] at this)
  have := Submodule.nontrivial_iff_ne_bot.2 w0
  let b := (finBasis E W).equivFun
  let i := W.subtype ∘ₗ b.symm.toLinearMap
  obtain ⟨q, hq⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (W.subtype_injective.comp b.symm.injective))
  have hq' : ∀ x : W, q x = b x := fun x => by simpa [i] using LinearMap.congr_fun hq (b x)
  refine ⟨finrank E W, LinearMap.toMatrix' i, LinearMap.toMatrix' q, finrank_pos, by rw [← LinearMap.toMatrix'_comp, hq]; simp, fun g hg => ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have : R g (i x) ∈ W := hg.elim (fun h => w1 g h _ (b.symm x).2) fun h => h ▸ w2 _ (b.symm x).2
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, ← hR]
    rw [hq' ⟨_, this⟩]; simp [i]
  · let S : N →* End E W := ⟨⟨fun n => (R n).restrict (w1 n n.2), by ext; simp⟩, fun a b => by ext; simp⟩
    have h1 := TraceDivisibilityCharacters.KOfA.burnside_span_range_eq_top S fun U hU => (w3 (U.map W.subtype) (Submodule.map_subtype_le _ _) (by
      rintro n hn _ ⟨x, hx, rfl⟩; exact ⟨_, hU ⟨n, hn⟩ x hx, rfl⟩)).imp
      (fun e => Submodule.map_injective_of_injective W.subtype_injective (by simpa using e)) fun e => Submodule.map_injective_of_injective W.subtype_injective (by simpa using e)
    have := congrArg (Submodule.map (b.conj.trans LinearMap.toMatrix').toLinearMap) h1
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at this
    rw [eq_top_iff, ← this]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, n.2, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, ← hR, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    exact hq' ⟨_, w1 n n.2 _ (b.symm x).2⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigG

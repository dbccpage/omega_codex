import Gln.GaussianModel.AllRanks.Descent.GenericLine

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Descent HaarGroup MeasureTheory Matrix

namespace Descent
variable {k₀ k Ω Ω' : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor k] [Complete k] [IsRich k] [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω']

theorem IsOver.exists_hom {G : HaarGroup} {P₀ P Q Q' : Type} [MulAction G P₀] [Points G P₀] [MulAction G P] [Points G P] [MulAction G Q] [Points G Q] [MulAction G Q']
    [Points G Q'] {C₀ : Maass.Curve k₀ G P₀} {C : Maass.Curve k G P} {D : Maass.Curve Ω G Q} {D' : Maass.Curve Ω' G Q'} {e : C₀.Ext D} {e' : C.Ext D'} {v v'}
    (h : IsOver e v) (h' : IsOver e' v') (φ : C₀.Hom C) {a : G ≃ₜ* G} {t p} (l : φ.level = .ofEquiv a t p) (x : P₀) : ∃ ρ : v.Hom v' (.ofEquiv a t p),
      (∀ {ι : Type} [Finite ι] (X : k₀.Sub ι), ρ.emb (e.emb X) = e'.emb (φ.emb X)) ∧
      ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v.field A → ∀ g : G, v'.val (e'.pt (g • φ.pt x)) (ρ.emb A) = ρ.emb (v.val (e.pt (a g • x)) A) := by
  let σ := (e.emb.transfer (e'.emb.comp φ.emb)).restrict h.const_eq.le
  have s {ι : Type} [Finite ι] (X : k₀.Sub ι) : σ (e.emb X) = e'.emb (φ.emb X) := e.emb.transfer_apply (e'.emb.comp φ.emb)
  obtain ⟨ρ, c, val, -⟩ := v.exists_hom_of_surjective v' _ (Level.surjective_ofEquiv a t p) σ (fun _ _ _ _ => h'.const _) (h.rational x) (h'.rational (φ.pt x)) fun w => by
    obtain ⟨T, m, w⟩ := C₀.unbounded w
    obtain ⟨T', m', maps⟩ := l ▸ φ.exists_frame m
    exact ⟨_, h.frames T m, _, e'.mem m', by rwa [e.width_eq m], by rw [e.width_eq m, e'.width_eq m', (maps x).width], fun ψ => by
      rw [e.K_about m, e'.K_about m', s, (maps x).K]⟩
  refine ⟨ρ, fun X => (c (h.const X)).trans (s X), fun f g => ?_⟩
  rw [c (v.const_val (h.rational _) f), map_smul, map_smul, ← v'.val_tr g _ (ρ.field f), ρ.tr_eq trivial f, val (v.field_tr _ f), v.val_tr _ _ f]; rfl

variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasureSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
  [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] [NoncompactSpace V]

theorem IsModel.exists_relabel {C₀ : Maass.Curve k₀ (Shift V) V} {C : Maass.Curve k (Shift V) V} {T₀ T} (h₀ : IsModel C₀ T₀) (h : IsModel C T) (f : C.IsFull)
    {j : SitedFieldEmbedding k₀ k} {a : V ≃ₜ+ V} {t p} (s : Pos) (e : (Level.ofEquiv (shiftEquiv a) t p).scale = s)
    (same : SameCounts (.id k₀) T₀ j fun w E => T (s * w) ((relabel a t p).pull E)) {U} (m : U ∈ C₀.frames) : ∃ U' ∈ C.frames, (relabel a t p).frame U' = U.map j := by
  have h' : IsModel ((relabel a t p).curve C) fun w E => T (s * w) ((relabel a t p).pull E) := fun w =>
    let ⟨U, m, w, top, K⟩ := h (s * w); ⟨_, ⟨U, m, rfl⟩, by simp [w, e, s.2.ne'], by simpa, funext fun _ => congrFun K _⟩
  obtain ⟨_, ⟨U₁, m₁, rfl⟩, c⟩ := (h₀.rescales_one h' same).mem_full m
  let q := relabel a.symm t⁻¹ (inv_pos.2 p)
  have i E : q.pull ((relabel a t p).pull E) = E := by ext; simp [q, p.ne']
  have i' E : (relabel a t p).pull (q.pull E) = E := by ext; simp [q, p.ne']
  have e' : (Level.ofEquiv (shiftEquiv a.symm) t⁻¹ (inv_pos.2 p)).scale = s.1⁻¹ := by
    obtain ⟨ψ, one⟩ := exists_profile_mass (Shift V) zero_le_one
    exact eq_inv_of_mul_eq_one_left (by simpa [e, one] using congrArg Divisor.mass (i (ψ.about 0)))
  have w : U.width = U₁.width / s := e ▸ c.width
  exact ⟨q.frame (U.map j), f _ m₁ _ (c.relabel q.pull (by simp) (by simp [e', w, s.2.ne']) (by simp [i']) fun _ => rfl),
    by apply Frame.ext <;> simp [funext_iff, i, e, e', s.2.ne']⟩

end Descent

variable {τ : Scale} {L Ω : Lin} [World L] [IsRich L] [HasCopies L] [Motives.HasReadings L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι]

abbrev Far.actLevel (g : GL (Fin n) 𝔸) : (FarGroup n).Level (FarGroup n) := .ofEquiv (shiftEquiv (𝔸.mulEquiv g⁻¹)) 1 one_pos

variable (n) in
abbrev Far.flowLevel (ξ : ℝ) : (FarGroup n).Level (FarGroup n) := .ofEquiv (.refl _) (Real.exp ξ) (Real.exp_pos ξ)

omit [NeZero n] in
@[simp] theorem Far.scale_flowLevel (ξ) : (flowLevel n ξ).scale = Real.exp ξ := Level.scale_ofEquiv _ _ _ (.id _)

omit [NeZero n] in
@[simp] theorem Far.scale_actLevel (g : GL (Fin n) 𝔸) : (actLevel g).scale = 𝔸.absDet g := Level.scale_eq _ fun ψ => by
  simpa [Divisor.mass_eq_integral, ← integral_shift, 𝔸.mulEquiv, -Level.mass_profile] using 𝔸.integral_mulVec g⁻¹ fun u => ψ (shift u)

namespace Sht
variable {U : Frame (Sht W n) (FarGroup n) (Fin n → 𝔸)}

theorem exists_frame_flow (ξ : ℝ) (m : U ∈ (line W n).frames) :
    ∃ U' ∈ (line W n).frames, U'.width = Real.exp ξ * U.width ∧ U'.sites = U.sites ∧ ∀ E, U'.K (Real.exp ξ • E) = flow W n ξ (U.K E) := by
  have h := isGeneric W n
  have pull (E : Divisor (FarGroup n) _) : (relabel (.refl _) _ (Real.exp_pos ξ)).pull E = Real.exp ξ • E := by ext; simp [Real.exp_nonneg]
  have s := (h.scale ξ).sameCounts_model.kernels
  rw [show (h.scale ξ).emb = flow W n ξ from SitedFieldEmbedding.ext (by simp [← h.emb_flow])] at s
  obtain ⟨U', m', e⟩ := h.isModel.exists_relabel h.isModel h.isFull_line (a := .refl _) (p := Real.exp_pos ξ) (.exp ξ) (scale_flowLevel ξ) s m
  exact ⟨U', m', by simpa [e] using ((relabel (.refl _) _ (Real.exp_pos ξ)).maps U' 0).width.trans (congrArg (· * _) (scale_flowLevel ξ)), congrArg (·.sites) e,
    fun E => pull E ▸ congrArg (·.K E) e⟩

theorem exists_frame_act {g : GL (Fin n) 𝔸} (lin : g ∈ linearGL n) (m : U ∈ (line W n).frames) :
    ∃ U' ∈ (line W n).frames, U'.width = 𝔸.absDet g * U.width ∧ U'.sites = U.sites ∧ ∀ E, U'.K (E.divisorProfile.move g).div = act W g (U.K E) := by
  have h := isGeneric W n
  have pull (E : Divisor (FarGroup n) _) : ((relabel (𝔸.mulEquiv g⁻¹) 1 one_pos).pull E).divisorProfile = E.divisorProfile.move g := by ext; simp [𝔸.mulEquiv]
  have s := (h.act lin).sameCounts_model.kernels
  rw [show (h.act lin).emb = act W g from SitedFieldEmbedding.ext (by simp [← h.emb_act _ lin])] at s
  obtain ⟨U', m', e⟩ := h.isModel.exists_relabel h.isModel h.isFull_line (j := act W g) (.det g) (scale_actLevel g) (by simp only [FarModel.kernels, pull]; exact s) m
  exact ⟨U', m', by simpa [e] using ((relabel (𝔸.mulEquiv g⁻¹) 1 one_pos).maps U' 0).width, congrArg (·.sites) e,
    fun E => by rw [← pull, Divisor.divisor_profile_div]; exact congrArg (·.K E) e⟩

variable (W n) in
@[simps -fullyApplied] def flowHom (ξ : ℝ) : (line W n).Hom (line W n) := ⟨flow W n ξ, flowLevel n ξ, id, fun m => (exists_frame_flow ξ m).imp fun _ ⟨m, w, _, K⟩ =>
  ⟨m, fun _ => ⟨by simpa, fun _ => by rw [← K]; congr 1; ext; simp [Real.exp_nonneg]⟩⟩⟩

variable (W) in
@[simps -fullyApplied] def actHom {g : GL (Fin n) 𝔸} (lin : g ∈ linearGL n) : (line W n).Hom (line W n) :=
  ⟨act W g, actLevel g, (g.1 *ᵥ ·), fun m => (exists_frame_act lin m).imp fun _ ⟨m, w, _, K⟩ =>
  ⟨m, fun _ => ⟨by simpa, fun _ => by rw [← K]; congr 1; ext; simp [𝔸.mulEquiv, mulVec_sub]⟩⟩⟩

end Sht

namespace Descent.IsOver
variable [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} {e : (Sht.line W n).Ext C}
  {v : C.Var} (h : IsOver e v) (ξ : ℝ) {g : GL (Fin n) 𝔸} (lin : g ∈ linearGL n) (X : (Sht W n).Sub ι) {A : Ω.Sub ι}

@[irreducible] def flow : v.Hom v (flowLevel n ξ) := (h.exists_hom h (Sht.flowHom W n ξ) rfl 0).choose

@[irreducible] def act : v.Hom v (actLevel g) := (h.exists_hom h (Sht.actHom W lin) rfl 0).choose

@[simp] theorem flow_emb : (h.flow ξ).emb (e.emb X) = e.emb (Sht.flow W n ξ X) := by rw [flow]; exact (h.exists_hom h (Sht.flowHom W n ξ) rfl 0).choose_spec.1 X

@[simp] theorem act_emb : (h.act lin).emb (e.emb X) = e.emb (Sht.act W g X) := by rw [act]; exact (h.exists_hom h (Sht.actHom W lin) rfl 0).choose_spec.1 X

variable (a : v.field A)
include a

theorem val_flow (u) : v.val (e.pt u) ((h.flow ξ).emb A) = (h.flow ξ).emb (v.val (e.pt u) A) := by
  rw [flow]; convert (h.exists_hom h (Sht.flowHom W n ξ) rfl 0).choose_spec.2 a (shift u) <;> simp

theorem val_act (u) : v.val (e.pt u) ((h.act lin).emb A) = (h.act lin).emb (v.val (e.pt (g⁻¹.1 *ᵥ u)) A) := by
  rw [act]; convert (h.exists_hom h (Sht.actHom W lin) rfl 0).choose_spec.2 a (shift u) <;> simp [𝔸.mulEquiv]

include h in
theorem exists_val (u) : ∃ X, e.emb X = v.val (e.pt u) A := e.emb.range_apply.1 (h.const_eq ▸ v.const_val (h.rational u) a)

theorem flow_zero : (h.flow 0).emb A = A := eq_of_orbit ((h.flow 0).field a) a (e.pt 0) fun g => by
  obtain ⟨X, x⟩ := h.exists_val a (g • 0)
  rw [← map_smul, h.val_flow _ a, ← x]; simp

theorem flow_flow (s t : ℝ) : (h.flow s).emb ((h.flow t).emb A) = (h.flow (s + t)).emb A :=
  eq_of_orbit ((h.flow s).field ((h.flow t).field a)) ((h.flow _).field a) (e.pt 0) fun g => by
    obtain ⟨X, x⟩ := h.exists_val a (g • 0)
    rw [← map_smul, h.val_flow _ ((h.flow t).field a), h.val_flow _ a, h.val_flow _ a, ← x]; simp [Sht.flow_flow]

end Descent.IsOver
end Grand

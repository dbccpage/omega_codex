import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.AdditionTheorem
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Nil MeasureTheory

section density
variable {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X] {u : Γ → X} {g : X → ℂ}

def HasFullSupport (u : Γ → X) : Prop := ∀ x, ∀ s ∈ 𝓝 x, ∃ᶠ y in conull Γ, u y ∈ s

theorem HasFullSupport.prod (hu : HasFullSupport u) : HasFullSupport (Prod.map u u) := fun _ _ hs =>
  let ⟨a, ha, b, hb, h⟩ := mem_nhds_prod_iff.1 hs
  (frequently_conull_prod (hu _ a ha) (hu _ b hb)).mono fun _ hq => h hq

theorem HasFullSupport.ne_zero (hu : HasFullSupport u) (hg : ∀ᶠ x in generic X, ContinuousAt g x)
    (h : ∀ᶠ y in conull Γ, g (u y) ≠ 0) : ∀ᶠ x in generic X, g x ≠ 0 :=
  generic_ne_zero hg fun x hx => hu x _ hx (h.mono fun _ => not_not_intro)

theorem HasFullSupport.eq_zero (hu : HasFullSupport u) (hg : ∀ᶠ x in generic X, ContinuousAt g x)
    (h : Tendsto (fun y => g (u y)) (conull Γ) (𝓝 0)) : ∀ᶠ x in generic X, g x = 0 :=
  hg.mono fun x hx => eq_of_nhds_neBot (((mapClusterPt_iff_frequently.2 (hu x)).continuousAt_comp hx).clusterPt.mono h)

end density

variable {p : ℕ} [Fact p.Prime] {U V I : Type} [NormedAddCommGroup U] [NormedAddCommGroup V] {f g : U → Qbar}

theorem hasLimit_comp {σ : Embedding} {F : U → ℂ} (h : HasLimit σ f F) {φ : V → U}
    (hφ : Tendsto φ (conull V) (conull U)) : HasLimit σ (fun y => f (φ y)) fun y => F (φ y) := Tendsto.comp h hφ

theorem tendsto_sub_of_hasLimit {σ : Embedding} {F G : U → ℂ} (hF : HasLimit σ f F) (hG : HasLimit σ g G)
    (h : ∀ᶠ y in conull U, f y = g y) : Tendsto (fun y => F y - G y) (conull U) (𝓝 0) :=
  (sub_zero (0 : ℂ) ▸ Tendsto.sub hG hF).congr' (h.mono fun y hy => by simp [hy])

variable [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]

theorem exists_seq_translates (hf : IsFraction p f) : ∃ c : ℕ → U, ∀ a, ∃ k, ∀ y, f (y + c k) = f (y + a) := by
  have := FiniteDimensional.proper ℚ_[p] U
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq U
  refine ⟨c, fun a => (hc.mem_nhds (((continuous_sub_right a).tendsto' a 0 (sub_self a)).eventually hf.periodic)).imp
    fun k hk y => by simpa using hk (y + a)⟩

theorem ae_hasLimit_mul (hf : IsFraction p f) (hg : IsFraction p g) : ∀ᵐ σ : Embedding, ∀ F G,
    HasLimit σ f F → HasLimit σ g G → HasLimit σ (fun y => f y * g y) fun y => F y * G y := by
  filter_upwards [hf.ae_boundedInDensity, hg.ae_boundedInDensity] with σ bf bg F G hF hG
  have := ((bf.tendsto_mul hG).add (bg.tendsto_mul hF)).sub (Tendsto.mul hF hG)
  simp only [add_zero, mul_zero, sub_zero] at this
  exact this.congr fun y => by simp only [map_mul]; ring

theorem ae_hasLimit_div (hf : IsFraction p f) (hg : IsFraction p g) (h0 : ∀ᶠ y in conull U, g y ≠ 0) :
    ∀ᵐ σ : Embedding, ∀ F G, HasLimit σ f F → HasLimit σ g G → HasLimit σ (fun y => f y / g y) fun y => F y / G y := by
  filter_upwards [ae_hasLimit_mul hf hg.inv, hg.inv.ae_boundedInDensity] with σ h b F G hF hG
  have := (((b.tendsto_mul hG).const_sub 1).inv₀ (by simp)).const_sub 1
  rw [sub_zero, inv_one, sub_self] at this
  refine h F (fun y => (G y)⁻¹) hF ((b.tendsto_mul this).congr' (h0.mono fun y hy => ?_))
  simp [mul_sub, hy, mul_left_comm]

theorem ae_hasLimit_eval {f : I → U → Qbar} (hf : ∀ i, IsFraction p (f i)) (P : MvPolynomial I Qbar) :
    ∀ᵐ σ : Embedding, ∀ F : I → U → ℂ, (∀ i, HasLimit σ (f i) (F i)) →
      HasLimit σ (fun y => P.eval (f · y)) fun y => (P.map σ.hom).eval (F · y) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [HasLimit]
  | add P Q hP hQ =>
    filter_upwards [hP, hQ] with σ hP hQ F h
    simpa only [HasLimit, map_add, add_sub_add_comm, add_zero] using Tendsto.add (hP F h) (hQ F h)
  | mul_X P i hP =>
    filter_upwards [hP, ae_hasLimit_mul (.eval hf P) (hf i)] with σ hP hm F h
    simpa using hm _ _ (hP F h) (h i)

theorem ae_exists_relation [Finite I] {f : I → U → Qbar} (hf : ∀ i, IsFraction p (f i))
    (h : ∃ P : MvPolynomial I Qbar, P ≠ 0 ∧ ∀ᶠ y in conull U, P.eval (f · y) = 0) :
    ∀ᵐ σ : Embedding, ∀ (X : Type) [TopologicalSpace X] (u : U → X) (ζ : I → X → ℂ), HasFullSupport u →
      (∀ i, ∀ᶠ x in generic X, ContinuousAt (ζ i) x) → (∀ i, HasLimit σ (f i) fun y => ζ i (u y)) →
        ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ᶠ x in generic X, P.eval (ζ · x) = 0 := by
  obtain ⟨P, h0, hP⟩ := h
  filter_upwards [ae_hasLimit_eval hf P] with σ h X _ u ζ hu hc hl
  refine ⟨P.map σ.hom, (map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.hom.injective)).2 h0, hu.eq_zero
    ((eventually_all.2 hc).mono fun _ h => (MvPolynomial.continuous_eval _).continuousAt.comp (continuousAt_pi.2 h)) ?_⟩
  simpa using tendsto_sub_of_hasLimit (G := 0) (h _ hl) (by simp [HasLimit]) hP

theorem ae_isAdditionTheorem (hf : IsFraction p f) (h : HasAdditionTheorem f) :
    ∀ᵐ σ : Embedding, ∀ (X : Type) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] (u : U →+ X)
      (ζ : X → ℂ), HasFullSupport u → (∀ᶠ x in generic X, ContinuousAt ζ x) → (HasLimit σ f fun y => ζ (u y)) →
        ∃ (I : Type) (_ : Fintype I) (b : I → U) (A B : _), IsAdditionTheorem ζ (u ∘ b) A B := by
  obtain ⟨A, B, h⟩ := h
  obtain ⟨s, A, B, rfl, rfl⟩ := MvPolynomial.exists_finset_rename₂ A B
  simp only [MvPolynomial.eval_rename, Function.comp_def] at h
  let v (i : s) (z : U × U) := Sum.elim (fun a => f (z.1 + a)) (fun b => f (z.2 + b)) i.1
  have hv : ∀ i, IsFraction p (v i) := by
    rintro ⟨a | a, _⟩
    exacts [(hf.translate a).comp (.fst ℚ_[p] U U), (hf.translate a).comp (.snd ℚ_[p] U U)]
  have hs : IsFraction p fun z : U × U => f (z.1 + z.2) := hf.comp (LinearMap.coprod .id .id)
  filter_upwards [ae_hasLimit_eval hv A, ae_hasLimit_eval hv B,
    (IsFraction.eval hv B).ae_limit_ne_zero (h.mono fun _ h => h.1).frequently,
    ae_hasLimit_mul hs (.eval hv B)] with σ hA hB h0 hm X _ _ _ u ζ hu hc hl
  let b (i : Option s) : U := i.elim 0 fun i => i.1.elim id id
  let π (q : (Option s → ℂ) × (Option s → ℂ)) (i : s) : ℂ := i.1.elim (fun _ => q.1 i) fun _ => q.2 i
  let z (q : X × X) := (translates ζ (u ∘ b) q.1, translates ζ (u ∘ b) q.2)
  have hπ (P : MvPolynomial s Qbar) : ContDiff ℂ 1 fun q => (P.map σ.hom).eval (π q) :=
    (AnalyticOnNhd.eval_mvPolynomial _).contDiff.comp <| contDiff_pi.2 <| by
      rintro ⟨a | a, _⟩ <;> dsimp [π] <;> fun_prop
  have hz (P : MvPolynomial s Qbar) :
      ∀ᶠ q in generic (X × X), ContinuousAt (fun q => (P.map σ.hom).eval (π (z q))) q := by
    have := continuousAt_translates hc (u ∘ b)
    filter_upwards [generic_fst this, generic_snd this] with q h₁ h₂
    exact (hπ P).continuous.continuousAt.comp (h₁.prodMap h₂)
  have hlim : ∀ i, HasLimit σ (v i) fun y => π (z (Prod.map u u y)) i := by
    rintro ⟨a | a, _⟩
    · simpa [v, π, z, b, translates] using
        hasLimit_comp hl ((tendsto_add_conull a).comp (map_conull (.fst U U) Prod.fst_surjective).le)
    · simpa [v, π, z, b, translates] using
        hasLimit_comp hl ((tendsto_add_conull a).comp (map_conull (.snd U U) Prod.snd_surjective).le)
  refine ⟨Option s, inferInstance, b, _, _, hc, ⟨none, u.map_zero⟩, hπ A, hπ B,
    hu.prod.ne_zero (hz B) (h0 _ (hB _ hlim)), ?_⟩
  refine (hu.prod.eq_zero (g := fun q =>
    ζ (q.1 + q.2) * (B.map σ.hom).eval (π (z q)) - (A.map σ.hom).eval (π (z q))) ?_ ?_).mono fun _ => sub_eq_zero.1
  · filter_upwards [generic_add hc, hz A, hz B] with q h h₁ h₂
    exact ((h.tendsto.comp (continuous_add.tendsto q)).mul h₂).sub h₁
  · have := hasLimit_comp hl (map_conull ((AddMonoidHom.id U).coprod (.id U)) fun y => ⟨(y, 0), by simp⟩).le
    simp only [AddMonoidHom.coprod_apply, AddMonoidHom.id_apply, map_add] at this
    exact tendsto_sub_of_hasLimit (hm _ _ this (hB _ hlim)) (hA _ hlim) (h.mono fun _ h => (eq_div_iff h.1).1 h.2)

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic

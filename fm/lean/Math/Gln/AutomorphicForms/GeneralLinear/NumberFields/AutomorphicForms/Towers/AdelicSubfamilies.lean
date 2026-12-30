import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter Topology AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic

noncomputable section
namespace GeneralLinearForms.Link.R
namespace SubAP

theorem tendsto_subtype {ι X : Type} {P : ι → Prop} [DecidablePred P] {g : Finset {i // P i} → X} {l : Filter X}
    (h : Tendsto (fun s : Finset ι => g (s.subtype P)) atTop l) : Tendsto g atTop l := by
  classical
  intro U hU
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h hU)
  refine eventually_atTop.2 ⟨s₀.subtype P, fun s hs => ?_⟩
  have e : (s₀ ∪ s.map (Function.Embedding.subtype P)).subtype P = s := by
    ext x
    simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro (hx | ⟨y, hy, e⟩)
      · exact hs (Finset.mem_subtype.2 hx)
      · rwa [← Subtype.ext e]
    · exact fun hx => Or.inr ⟨x, hx, rfl⟩
  have := hs₀ (s₀ ∪ s.map (Function.Embedding.subtype P)) Finset.subset_union_left
  change g _ ∈ U at this
  rwa [e] at this

variable {k : Type} [Field k] [NumberField k] {F : Forms k} {P : F.Form → Prop}

def down (τ : Multiset ((sub F P).Form × ℝ)) : Multiset (F.Form × ℝ) := τ.map fun x => (x.1.1, x.2)

theorem params_down (τ : Multiset ((sub F P).Form × ℝ)) (v : Place k) : params (sub F P) τ v = params F (down τ) v := by
  unfold params down
  rw [Multiset.bind_map]
  rfl

theorem exponents_down (τ : Multiset ((sub F P).Form × ℝ)) (ε : ℤˣ) : exponents (sub F P) τ ε = exponents F (down τ) ε := by
  unfold exponents down
  rw [Multiset.bind_map]
  rfl

theorem acts_down {n : ℕ} {Z : ℤˣ → ℕ → List (Lie n) →₀ ℂ} {e : Place k →₀ ℕ} {T : (G k n → ℂ) → G k n → ℂ}
    {t : Multiset ((sub F P).Form × ℝ) → ℂ} (h : Acts (sub F P) n Z e T t) :
    ∃ t', Acts F n Z e T t' ∧ ∀ τ, t τ = t' (down τ) := by
  induction h with
  | hecke v j hv => exact ⟨_, .hecke v j hv, fun τ => by simp only [params_down]⟩
  | central ε l => exact ⟨_, .central ε l, fun τ => by simp only [exponents_down]⟩
  | const c => exact ⟨_, .const c, fun _ => rfl⟩
  | add _ _ h h' =>
    obtain ⟨t, a, b⟩ := h
    obtain ⟨t', a', b'⟩ := h'
    exact ⟨_, .add a a', fun τ => by simp only [Pi.add_apply, b, b']⟩
  | comp _ _ h h' =>
    obtain ⟨t, a, b⟩ := h
    obtain ⟨t', a', b'⟩ := h'
    exact ⟨_, .comp a a', fun τ => by simp only [Pi.mul_apply, b, b']⟩

variable {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)}

theorem exists_up (hP : ∀ n σ, V n σ ≠ ⊥ → P σ) {n : ℕ} {e : Place k →₀ ℕ} (τ : spectrum F V n e) :
    ∃ τ' : spectrum (sub F P) (fun n σ => V n σ.1) n e, down τ'.1 = τ.1 := by
  obtain ⟨τ, h₁, h₂⟩ := τ
  have hp : ∀ x ∈ τ, P x.1 := fun x hx => by
    obtain ⟨-, φ, hφ, h0, -⟩ := h₂ x hx
    exact hP _ _ fun hb => h0 (by rwa [hb, Submodule.mem_bot] at hφ)
  let τ' : Multiset ((sub F P).Form × ℝ) := τ.pmap (fun x h => ((⟨x.1, h⟩ : {σ // P σ}), x.2)) hp
  have hd : down τ' = τ := by
    unfold down
    rw [Multiset.map_pmap]
    exact (Multiset.pmap_eq_map (fun x : F.Form × ℝ => P x.1) id τ hp).trans (Multiset.map_id τ)
  refine ⟨⟨τ', ?_, fun x hx => h₂ (x.1.1, x.2) ?_⟩, hd⟩
  · rw [← h₁, ← hd, down, Multiset.map_map]
    rfl
  · rw [← hd]
    exact Multiset.mem_map_of_mem _ hx

theorem plancherel (hP : ∀ n σ, V n σ ≠ ⊥ → P σ) {n : ℕ} (h : Plancherel F V n) :
    Plancherel (sub F P) (fun n σ => V n σ.1) n := by
  obtain ⟨Z, hZ, h⟩ := h
  refine ⟨Z, hZ, fun φ e h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨X, mX, μ, τ, h⟩ := h φ e h₁ h₂ h₃ h₄
  choose up hup using fun τ : spectrum F V n e => exists_up hP τ
  refine ⟨X, mX, μ, fun x => up (τ x), fun T t ht => ?_⟩
  obtain ⟨t', a, b⟩ := acts_down ht
  simp only [b, hup]
  exact h T t' a

theorem decomposition (hP : ∀ n σ, V n σ ≠ ⊥ → P σ) {n : ℕ} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
    (h : IsDecomposition F V n pr) : IsDecomposition (sub F P) (fun n σ => V n σ.1) n fun σ => pr σ.1 where
  mem σ := h.mem σ.1
  right σ := h.right σ.1
  derivs σ := h.derivs σ.1
  orthogonal σ τ hne := h.orthogonal σ.1 τ.1 fun e => hne (Subtype.ext e)
  complete φ hφ := by
    classical
    refine tendsto_subtype (P := P) ((h.complete φ hφ).congr fun s => ?_)
    have e : ∑ σ ∈ s.subtype P, pr σ.1 φ = ∑ σ ∈ s, pr σ φ := by
      rw [Finset.sum_subtype_eq_sum_filter (f := fun σ => pr σ φ)]
      refine Finset.sum_filter_of_ne fun σ _ h0 => hP n σ fun hb => h0 ?_
      have := (h.mem σ φ hφ).2
      rwa [SetLike.mem_coe, hb, Submodule.mem_bot] at this
    rw [← e]
    rfl

end SubAP

theorem adelicHypothesesRestrictToSubfamily_holds : AdelicHypothesesRestrictToSubfamily := by
  intro k _ _ F V P hP h
  refine ⟨fun n σ => ?_, fun n hn => ?_, h.sobolev, fun n hn => SubAP.plancherel hP (h.plancherel n hn),
    fun n σ => h.selfDual n σ.1, fun n ψ T hT => ?_⟩
  · have m := h.meaning n σ.1
    exact ⟨m.rank, m.cuspidal, m.stable, m.central, m.hecke, m.induced, m.arch_le, m.cond_lastRow, m.cond_level⟩
  · obtain ⟨pr, hpr⟩ := h.decomposition n hn
    exact ⟨_, SubAP.decomposition hP hpr⟩
  · obtain ⟨𝒜, h𝒜⟩ := h.models n ψ T hT
    refine ⟨𝒜, fun σ hr hd hv => ?_⟩
    obtain ⟨𝒲, e, m⟩ := h𝒜 σ.1 ⟨hr.odd, hr.three_le, hr.selfDual, hr.arch⟩ hd hv
    exact ⟨𝒲, e, ⟨m.mem, m.span, m.pure, m.inner, m.memLp, m.period, m.integrable, m.split⟩⟩

end GeneralLinearForms.Link.R

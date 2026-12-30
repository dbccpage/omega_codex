import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiltrationInduction.WeightSeparation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Og
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]

theorem semisimplePart_sub_smul_mem (T D : Module.End K N) (S Z : Submodule K N) (hD : ∀ (k : K) (f : N), f ∈ T.maxGenEigenspace k → D f = k • f)
    (hS : ∀ e ∈ S, T e ∈ S) (hZ : ∀ e ∈ S, e ∈ Z → T e ∈ Z) (hZ' : ∀ e ∈ S, e ∈ Z → D e ∈ Z)
    (hw : ∀ e ∈ S, e ∈ Submodule.span K {e | e ∈ S ∧ ∃ k : K, e ∈ T.maxGenEigenspace k})
    {e : N} (he : e ∈ S) {μ : K} (h : T e - μ • e ∈ Z) : D e - μ • e ∈ Z := by
  let T1 : Module.End K S := T.restrict hS
  let Z1 : Submodule K S := Z.comap S.subtype
  let T2 : Module.End K (S ⧸ Z1) := Z1.mapQ Z1 T1 fun e he => hZ e e.2 he
  have gG : ∀ (G : S) (k : K), (G : N) ∈ T.maxGenEigenspace k → Z1.mkQ G ∈ T2.maxGenEigenspace k := fun G k hk => by
    have h1 : G ∈ T1.maxGenEigenspace k := by
      rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict]; exact hk
    rw [Module.End.mem_maxGenEigenspace] at h1 ⊢
    obtain ⟨m, hm⟩ := h1
    have := Module.End.commute_pow_left_of_commute (f := Z1.mkQ) (g := T1 - k • 1) (g₂ := T2 - k • 1)
      (LinearMap.ext fun _ => rfl) m
    exact ⟨m, (LinearMap.congr_fun this _).trans (by rw [LinearMap.comp_apply, hm, map_zero])⟩
  have key : ∀ x ∈ Submodule.span K {e | e ∈ S ∧ ∃ k : K, e ∈ T.maxGenEigenspace k}, D (T x) = T (D x) ∧
      ∃ b : S, (b : N) = D x - μ • x ∧ Z1.mkQ b ∈ ⨆ ν, ⨆ (_ : ν ≠ μ), T2.maxGenEigenspace ν := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨hx, k, hk⟩ := hx
      refine ⟨by rw [hD k _ (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) k hk), hD k x hk, map_smul],
        (k - μ) • ⟨x, hx⟩, by rw [hD k x hk, ← sub_smul]; rfl, ?_⟩
      by_cases h0 : k = μ
      · simp [h0]
      · rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem h0 (gG ⟨x, hx⟩ k hk)))
    | zero => exact ⟨by simp, 0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, c, d⟩ := hx
      obtain ⟨a', b', c', d'⟩ := hy
      exact ⟨by simp only [map_add, a, a'], b + b', by rw [Submodule.coe_add, c, c', map_add]; module,
        by rw [map_add]; exact Submodule.add_mem _ d d'⟩
    | smul t x _ hx =>
      obtain ⟨a, b, c, d⟩ := hx
      exact ⟨by simp only [map_smul, a], t • b, by rw [Submodule.coe_smul, c, map_smul]; module,
        by rw [map_smul]; exact Submodule.smul_mem _ _ d⟩
  obtain ⟨c, b, hb, d⟩ := key e (hw e he)
  have := Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace T2 μ) (Z1.mkQ b) (by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one]
    refine (Submodule.Quotient.mk_eq_zero Z1 (x := T1 b - μ • b)).2 ?_
    show T b - μ • (b : N) ∈ Z
    have e1 : T b - μ • (b : N) = D (T e - μ • e) - μ • (T e - μ • e) := by
      simp only [hb, map_sub, map_smul, c]; module
    rw [e1]
    exact Z.sub_mem (hZ' _ (S.sub_mem (hS e he) (S.smul_mem _ he)) h) (Z.smul_mem _ h)) d
  rw [← hb]
  exact (Submodule.Quotient.mk_eq_zero Z1).1 this

end AbsoluteGrothendieck.DepthThreeToAllJets.Og

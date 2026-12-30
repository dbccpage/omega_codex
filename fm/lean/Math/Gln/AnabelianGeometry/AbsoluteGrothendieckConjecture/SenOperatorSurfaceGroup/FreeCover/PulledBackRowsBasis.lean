import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.CrossedHomPullback

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem pulledBackRows_independent {F Ph : Type} [Group F] [Group Ph] [TopologicalSpace F] [TopologicalSpace Ph]
    (pr : Ph →* F) (hsurj : Function.Surjective pr) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)
    {d m : ℕ} (gt : Fin d → V.comap pr) (φ : Fin m → V → ℂ_[p])
    (hφZ : ∀ i, φ i ∈ crossedHomSubmodule p V ψ)
    (hind : ∀ c : Fin m → ℂ_[p], (∑ i, c i • φ i) ∈ coboundarySubmodule p V ψ → c = 0)
    (hpsi : (fun v => (ψ v : ℂ_[p]) - 1) ∈ crossedHomSubmodule p V ψ)
    (hpull : ∀ f ∈ crossedHomSubmodule p V ψ, f ∘ comapProjection pr V ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)))
    (hA1 : ∀ c : Fin d → ℂ_[p], ∃! φ' : V.comap pr → ℂ_[p],
      φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)) ∧ ∀ i, φ' (gt i) = c i) :
    ∀ (c : Fin m → ℂ_[p]) (b : ℂ_[p]),
      ∑ i, c i • (fun j => φ i (comapProjection pr V (gt j))) +
        b • (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) = 0 →
      c = 0 ∧ b • (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) = 0 := by
  intro c b' hcb
  set f0 : V → ℂ_[p] := ∑ i, c i • φ i + b' • (fun v => (ψ v : ℂ_[p]) - 1) with hyp400
  have hf0Z : f0 ∈ crossedHomSubmodule p V ψ :=
    Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφZ i))
      (Submodule.smul_mem _ _ hpsi)
  have hrow0 : ∀ j, (f0 ∘ comapProjection pr V) (gt j) = (0 : Fin d → ℂ_[p]) j := fun j => by
    have := congrFun hcb j
    simpa [hyp400, Finset.sum_apply] using this
  have hpull0 : f0 ∘ comapProjection pr V = 0 := by
    obtain ⟨_, _, huniq⟩ := hA1 0
    rw [huniq _ ⟨hpull _ hf0Z, hrow0⟩, huniq 0 ⟨Submodule.zero_mem _, fun _ => rfl⟩]
  have hf00 : f0 = 0 := by
    funext v
    obtain ⟨x, rfl⟩ := comapProjection_surjective pr hsurj V v
    exact congrFun hpull0 x
  have hc : c = 0 := by
    apply hind c
    have : ∑ i, c i • φ i = (-b') • (fun v => (ψ v : ℂ_[p]) - 1) := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, ← hyp400, hf00]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine ⟨hc, ?_⟩
  simpa [hc] using hcb

theorem pulledBackRows_span_annihilator {F Ph : Type} [Group F] [Group Ph] [TopologicalSpace F] [TopologicalSpace Ph]
    (pr : Ph →* F) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)
    {d m e : ℕ} (gt : Fin d → V.comap pr) (φ : Fin m → V → ℂ_[p]) (y : Fin e → Fin d → ℂ_[p])
    (hspan : ∀ f ∈ crossedHomSubmodule p V ψ, ∃ c : Fin m → ℂ_[p], f - ∑ i, c i • φ i ∈ coboundarySubmodule p V ψ)
    (hA1 : ∀ c : Fin d → ℂ_[p], ∃! φ' : V.comap pr → ℂ_[p],
      φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)) ∧ ∀ i, φ' (gt i) = c i)
    (hdown : ∀ φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
      (∀ t, (fun j => φ' (gt j)) ⬝ᵥ y t = 0) → ∃ φ0 ∈ crossedHomSubmodule p V ψ, φ' = φ0 ∘ comapProjection pr V) :
    ∀ v : Fin d → ℂ_[p], (∀ t, v ⬝ᵥ y t = 0) → ∃ (c : Fin m → ℂ_[p]) (b : ℂ_[p]),
      v = ∑ i, c i • (fun j => φ i (comapProjection pr V (gt j))) +
        b • (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) := by
  intro v hv
  obtain ⟨φ', ⟨hφ'Z, hφ'v⟩, -⟩ := hA1 v
  have hφv : (fun j => φ' (gt j)) = v := funext hφ'v
  obtain ⟨φ0, hφ0Z, rfl⟩ := hdown φ' hφ'Z (fun t => by rw [hφv]; exact hv t)
  obtain ⟨c, hc⟩ := hspan φ0 hφ0Z
  obtain ⟨b', hb'⟩ := Submodule.mem_span_singleton.1 hc
  refine ⟨c, b', funext fun j => ?_⟩
  have h1 := congrFun hb' (comapProjection pr V (gt j))
  rw [← hφ'v j]
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at h1
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  linear_combination -h1

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

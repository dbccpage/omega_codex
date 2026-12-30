import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.TowerPush

noncomputable section

namespace PadicSections
namespace G

open B

def ContinuousMulEquivPow {G : Type} [Group G] [TopologicalSpace G] (Φ : G ≃ₜ* G) : ℕ → (G ≃ₜ* G)
  | 0 => ContinuousMulEquiv.refl G
  | n + 1 => (ContinuousMulEquivPow Φ n).trans Φ

theorem continuousMulEquivPow_apply {G : Type} [Group G] [TopologicalSpace G] (Φ : G ≃ₜ* G) (n : ℕ)
    (σ : G) : ContinuousMulEquivPow Φ n σ = (⇑Φ)^[n] σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem map_conj_subgroup_eq_conj_of_map_eq_conj {G ι : Type} [Group G] (H : ι → Subgroup G) (f : G →* G)
    (hf : ∀ i, ∃ i' w, (H i).map f = (H i').map (MulAut.conj w).toMonoidHom) (i : ι) (w : G) :
    ∃ i' w', ((H i).map (MulAut.conj w).toMonoidHom).map f = (H i').map (MulAut.conj w').toMonoidHom := by
  obtain ⟨i', w', hw⟩ := hf i
  refine ⟨i', f w * w', ?_⟩
  have e1 : f.comp (MulAut.conj w).toMonoidHom = (MulAut.conj (f w)).toMonoidHom.comp f := by
    refine MonoidHom.ext fun y => ?_
    simp
  rw [Subgroup.map_map, e1, ← Subgroup.map_map, hw, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun y => ?_
  simp [mul_assoc]

end G
end PadicSections

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem tower_point_push_of_frobenius_conj {S : Set (HPlace k L)} {x : HPlace k L} (W : towerPlace k L A l (insert x S))
    {r : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S)) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (Q : ℕ)
    (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D)
    (hph : ∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D))
    (Φ : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hΦ : ∀ σ, twIsConj php σ (Φ σ))
    (ρ0 : DatumQuotientGroup D → (towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)))
    (p0 : ∀ σ, ρ0 1 σ = σ)
    (p1 : ∀ g g', ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      ∀ σ, ρ0 g (ρ0 g' σ) = j * ρ0 (g * g') σ * j⁻¹)
    (p5 : ∀ g, ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      ∀ σ, Φ (ρ0 g (Φ.symm σ)) = j * ρ0 (phD g) σ * j⁻¹)
    (pJΦ : ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      Φ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (pJ0 : ∀ g, ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      ρ0 g σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure)
    (po : ∀ g y, sdPi D (e.symm (ρ0 g (e y))) = g * sdPi D y * g⁻¹)
    (pd : ∀ g, ρ0 g (e D.de) = e D.de) (pdΦ : Φ (e D.de) = (e D.de) ^ Q)
    (pc : ∀ g i, ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map (ρ0 g).toMulEquiv.toMonoidHom = (twStab (Wc i')).map (MulAut.conj w).toMonoidHom)
    (pcΦ : ∀ i, ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map Φ.toMulEquiv.toMonoidHom = (twStab (Wc i')).map (MulAut.conj w).toMonoidHom)
    (pt : ∀ U : Subgroup (towerGaloisGroup₂ k L A l (insert x S)), U.Normal →
      IsOpen (U : Set (towerGaloisGroup₂ k L A l (insert x S))) →
      ∃ V : Set (DatumQuotientGroup D), IsOpen V ∧ (1 : DatumQuotientGroup D) ∈ V ∧ ∀ g ∈ V,
        ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
          ∀ σ, ρ0 g σ * (j * σ * j⁻¹)⁻¹ ∈ U) :
    ∃ rt, IsTowerPointPush W Wc D e Q php phD rt := by
  set J := (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure
  have hA : ∀ (s : ℕ) (g : DatumQuotientGroup D), ∃ j ∈ J, ∀ σ,
      (⇑Φ)^[s] (ρ0 g σ) = j * ρ0 ((⇑phD)^[s] g) ((⇑Φ)^[s] σ) * j⁻¹ := by
    intro s
    induction s with
    | zero => intro g; exact ⟨1, J.one_mem, fun σ => by simp⟩
    | succ s ih =>
      intro g
      obtain ⟨j, hj, ej⟩ := ih g
      obtain ⟨j₂, hj₂, ej₂⟩ := p5 ((⇑phD)^[s] g)
      refine ⟨Φ j * j₂, J.mul_mem (pJΦ j hj) hj₂, fun σ => ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ej,
        map_mul, map_mul, map_inv]
      have := ej₂ (Φ ((⇑Φ)^[s] σ))
      rw [ContinuousMulEquiv.symm_apply_apply] at this
      rw [this]; group
  have hB1 : ∀ y : D.E, sdPi D (e.symm (Φ (e y))) = phD (sdPi D y) := by
    intro y
    refine (hph y (e.symm (Φ (e y))) ?_).symm
    rw [ContinuousMulEquiv.apply_symm_apply]; exact hΦ _
  have hB : ∀ (s : ℕ) (y : D.E), sdPi D (e.symm ((⇑Φ)^[s] (e y))) = (⇑phD)^[s] (sdPi D y) := by
    intro s
    induction s with
    | zero => intro y; simp
    | succ s ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih y]
      conv_lhs => rw [← ContinuousMulEquiv.apply_symm_apply e ((⇑Φ)^[s] (e y))]
      exact hB1 _
  have hC : ∀ s : ℕ, (⇑Φ)^[s] (e D.de) = (e D.de) ^ (Q ^ s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, pdΦ, ← pow_mul, pow_succ, mul_comm (Q ^ s) Q]
  refine ⟨fun g s => (ContinuousMulEquivPow Φ s).trans (ρ0 g), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g g' s s'
    simp only [ContinuousMulEquiv.trans_apply, continuousMulEquivPow_apply]
    obtain ⟨j, hj, ej⟩ := hA s g'
    obtain ⟨j₁, hj₁, ej₁⟩ := p1 g ((⇑phD)^[s] g')
    refine ⟨ρ0 g j * j₁, J.mul_mem (pJ0 g j hj) hj₁, fun σ => ?_⟩
    rw [ej, map_mul, map_mul, map_inv, ej₁, Function.iterate_add_apply]
    group
  · intro g s y
    simp only [ContinuousMulEquiv.trans_apply, continuousMulEquivPow_apply]
    rw [← hB s y]
    conv_lhs => rw [← ContinuousMulEquiv.apply_symm_apply e ((⇑Φ)^[s] (e y))]
    exact po g _
  · intro g s
    refine ⟨1, J.one_mem, ?_⟩
    simp only [ContinuousMulEquiv.trans_apply, continuousMulEquivPow_apply]
    rw [hC, map_pow, pd]; group
  · intro g s i
    have hP : ∀ (n : ℕ) (i : Fin r), ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
        (twStab (Wc i)).map (ContinuousMulEquivPow Φ n).toMulEquiv.toMonoidHom =
          (twStab (Wc i')).map (MulAut.conj w).toMonoidHom := by
      intro n
      induction n with
      | zero =>
        intro i
        refine ⟨i, 1, ?_⟩
        have : (ContinuousMulEquivPow Φ 0).toMulEquiv.toMonoidHom = (MulAut.conj (1 : towerGaloisGroup₂ k L A l (insert x S))).toMonoidHom := by
          refine MonoidHom.ext fun y => ?_
          simp [ContinuousMulEquivPow]
          rfl
        rw [this]
      | succ n ih =>
        intro i
        obtain ⟨i', w, hw⟩ := ih i
        have : (ContinuousMulEquivPow Φ (n + 1)).toMulEquiv.toMonoidHom =
            Φ.toMulEquiv.toMonoidHom.comp (ContinuousMulEquivPow Φ n).toMulEquiv.toMonoidHom :=
          MonoidHom.ext fun y => rfl
        rw [this, ← Subgroup.map_map, hw]
        exact map_conj_subgroup_eq_conj_of_map_eq_conj (fun i => twStab (Wc i)) _ pcΦ i' w
    obtain ⟨i', w, hw⟩ := hP s i
    have : ((ContinuousMulEquivPow Φ s).trans (ρ0 g)).toMulEquiv.toMonoidHom =
        (ρ0 g).toMulEquiv.toMonoidHom.comp (ContinuousMulEquivPow Φ s).toMulEquiv.toMonoidHom :=
      MonoidHom.ext fun y => rfl
    rw [this, ← Subgroup.map_map, hw]
    exact map_conj_subgroup_eq_conj_of_map_eq_conj (fun i => twStab (Wc i)) _ (pc g) i' w
  · intro U hU hUo
    obtain ⟨V, hV, h1, hV'⟩ := pt U hU hUo
    exact ⟨V, hV, h1, fun g hg => hV' g hg⟩
  · intro σ σ' hσ
    show ρ0 1 (ContinuousMulEquivPow Φ 1 σ) = σ'
    rw [p0, continuousMulEquivPow_apply]
    refine AlgEquiv.ext fun y => ?_
    rw [Function.iterate_one, hσ y, hΦ σ y]

end G
end PadicSections

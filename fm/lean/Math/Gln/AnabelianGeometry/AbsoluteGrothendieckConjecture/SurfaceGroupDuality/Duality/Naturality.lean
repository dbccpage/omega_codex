import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Duality.BaseChange

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
open AbsoluteGrothendieck.SecondMomentDistributions Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem as_cont_inv {V R : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CommRing R]
    [TopologicalSpace R] (ψ : V →* Rˣ) (h : Continuous fun v : V => (ψ v : R)) :
    Continuous fun v : V => (ψ⁻¹ v : R) := by
  have e : (fun v : V => (ψ⁻¹ v : R)) = (fun v : V => (ψ v : R)) ∘ fun v : V => v⁻¹ := by
    funext v
    simp
  rw [e]
  exact h.comp continuous_inv

theorem as_rel_psi {V R : Type} [Group V] [CommRing R] {g n : ℕ} (ψ : V →* Rˣ) (s : Gen g n → V)
    (h : surfaceRelator₄ s = 1) : surfaceRelator₄ (ψ ∘ s) = 1 := by
  rw [← map_surfaceRelator₅, h, map_one]

theorem as_inv_comp {V R : Type} [Group V] [CommRing R] {g n : ℕ} (ψ : V →* Rˣ) (s : Gen g n → V) :
    (ψ⁻¹ : V →* Rˣ) ∘ s = (ψ ∘ s)⁻¹ := rfl

theorem as_cob {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (ψ : V →* Rˣ) (h : Continuous fun v : V => (ψ v : R)) :
    IsCoc ψ fun v : V => (ψ v : R) - 1 :=
  ⟨h.sub continuous_const, fun v w => by simp only [map_mul, Units.val_mul]; ring⟩

theorem as_deg (hA : Alg_Cut) (hD : Det_Cut) (hL : LinkStatement p) (hN : CupProductMulDegree p) : DegreeLowerBound p := by
  intro V _ _ _ _ _ _ g n g' n' s s' d π k t hP hs hO R _ _ _ hR ψ hψ y hy
  have hu := as_rel_psi ψ s hs.1
  have hu' := as_rel_psi ψ s' hO.1
  have := hR.2.1
  obtain ⟨w, rfl⟩ := as_surj hD _ hu y
  rw [boundary_dotProduct_cupProductMatrix_mulVec hA _ hu, neg_eq_zero] at hy
  obtain ⟨φ', ⟨hφ', he⟩, -⟩ := (hL V g n s hP hs R hR ψ⁻¹ (as_cont_inv ψ hψ)).2 _ hy
  have hw : relativeCochain s φ' (fun c => w (gx c)) = w := by
    funext j
    rcases j with i | i | c
    · simpa [relativeCochain, UnderlyingCochain, jd] using congrFun he (ga i)
    · simpa [relativeCochain, UnderlyingCochain, jd] using congrFun he (gb i)
    · rfl
  have key := fun (φ : V → R) (hφ : IsCoc ψ φ) => hN V g n g' n' s s' d π k t hP hs hO R hR ψ hψ φ φ'
    (fun c => w (gx c)) (fun c => ((ψ (t c))⁻¹ : Rˣ) * w (gx (π c)) - φ' (t c)) hφ hφ'
    (by rw [hw, he]) (fun _ => rfl)
  rw [hw] at key
  set w' := relativeCochain s' φ' fun c => ((ψ (t c))⁻¹ : Rˣ) * w (gx (π c)) - φ' (t c) with hw'
  have hJ := (key _ (as_cob ψ hψ)).1
  have hpush : Push ψ s' (CupProductMatrix (ψ ∘ s') *ᵥ w') s (d • (CupProductMatrix (ψ ∘ s) *ᵥ w)) := by
    intro φ hφ
    rw [← (hA R g' n' _ hu').2.2.2.1, (key φ hφ).2, dotProduct_smul, (hA R g n _ hu).2.2.2.1]
  refine ⟨CupProductMatrix (ψ ∘ s') *ᵥ w', ?_, fun h' h hp => ?_, hpush⟩
  · have e := hpush _ (as_cob ψ hψ)
    rw [dotProduct_smul] at e
    have e2 := boundary_dotProduct_cupProductMatrix_mulVec hA _ hu w
    rw [hy, neg_zero] at e2
    change bd (ψ ∘ s') ⬝ᵥ _ = d • (bd (ψ ∘ s) ⬝ᵥ _) at e
    rw [e, e2, smul_zero]
  · rw [bf, bf, form_mulVec_cupProductMatrix_mulVec hD _ hu, form_mulVec_cupProductMatrix_mulVec hD _ hu', hJ, ← he, dotProduct_comm, dotProduct_comm h]
    exact hp φ' hφ'

theorem as_pres_aut {V : Type} [Group V] [TopologicalSpace V] [CompactSpace V] [T2Space V] {g n : ℕ}
    (s : Gen g n → V) (e : MulAut V) (he : Continuous e) (hs : Pres p s) : Pres p (e ∘ s) := by
  have he' : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he
  refine ⟨?_, fun P _ _ hP σ hσ => ?_⟩
  · have := map_surfaceRelator₅ e.toMonoidHom s
    rw [hs.1, map_one] at this
    exact this.symm
  · obtain ⟨t, ⟨ht, ht2⟩, hu⟩ := hs.2 P hP σ hσ
    refine ⟨t.comp e.symm.toMonoidHom, ⟨ht.comp_continuous he', fun j => by simpa using ht2 j⟩, ?_⟩
    rintro t' ⟨h1, h2⟩
    have := hu (t'.comp e.toMonoidHom) ⟨h1.comp_continuous he, fun j => h2 j⟩
    rw [← this]
    ext v
    simp

theorem as_over_inv {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g n : ℕ}
    (s s' : Gen g n → V) (χ : ℤ_[p]ˣ) (π : Equiv.Perm (Fin n)) (t : Fin n → V) (hs : surfaceRelator₄ s = 1)
    (hO : Over p s s' χ π (fun _ => χ) t) :
    Over p s' s (χ⁻¹ : ℤ_[p]ˣ) π.symm (fun _ => (χ⁻¹ : ℤ_[p]ˣ)) fun c => (t (π.symm c))⁻¹ := by
  obtain ⟨-, ⟨e, hc, h1, h2⟩, -, h4⟩ := hO
  let μ : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (χ : ℤ_[p]))
  have hμ : Continuous μ := continuous_ofAdd.comp ((continuous_const_mul _).comp continuous_toAdd)
  refine ⟨hs, ⟨fun c => ((MulAut.conj (t c)).toMonoidHom.comp (e (π c))).comp μ, fun c => ?_, fun c => ?_,
    fun c => ?_⟩, fun c => ?_, fun hn l l' hl hl' => ?_⟩
  · exact (continuous_const.mul ((hc _).comp hμ)).mul continuous_const
  · rw [h2]
    simp [μ]
  · rw [← h1]
    simp [μ, mul_assoc]
  · rw [Finset.sum_eq_single (π c)]
    · intro b hb hb'
      exact absurd (by rw [← (Finset.mem_filter.1 hb).2]; simp) hb'
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩) h
  · rw [h4 hn l l' hl hl', ← mul_assoc, Units.inv_mul, one_mul]

theorem as_nat (hA : Alg_Cut) (hM : Map_Cut) (hD : Det_Cut) (hL : LinkStatement p) (hG : DegreeLowerBound p) :
    NaturalityStatement p := by
  intro V _ _ _ _ _ _ g n s e χ π t hP hs he hχ hO R _ _ _ hR ψ hψ R0 _ θ u0 hu0 hθ v w hv hw
  obtain ⟨χ, rfl⟩ := hχ
  have := hR.2.1
  have hu := as_rel_psi ψ s hs.1
  have hθ' : ∀ j : Gen g n, θ (u0⁻¹ j) = (ψ ∘ (e ∘ s))⁻¹ j := fun j => as_inv_map θ _ _ (hθ j)
  have hv' : bd (ψ ∘ (e ∘ s)) ⬝ᵥ (θ ∘ v) = 0 := by rw [as_bd_map θ u0 (ψ ∘ (e ∘ s)) hθ, hv, map_zero]
  have hw' : bd (ψ ∘ (e ∘ s))⁻¹ ⬝ᵥ (θ ∘ w) = 0 := by rw [as_bd_map θ u0⁻¹ _ hθ', hw, map_zero]
  obtain ⟨z, hz0, hz1, hz2⟩ := hG V g n g n (e ∘ s) s _ _ _ _ hP (as_pres_aut p s e he hs)
    (as_over_inv p s (e ∘ s) χ π t hs.1 hO) R hR ψ hψ (θ ∘ v) hv'
  have hz3 : Push ψ (e ∘ s) (θ ∘ v) s ((χ : ℤ_[p]) • z) := by
    intro φ hφ
    rw [dotProduct_smul, hz2 φ hφ, dotProduct_smul, smul_smul, Units.mul_inv, one_smul]
  refine ⟨⟨_, hz3⟩, fun y y' hy hy' => ?_⟩
  have hy0 : bd (ψ ∘ s) ⬝ᵥ y = 0 := (hy _ (as_cob ψ hψ)).symm.trans hv'
  have hy0' : bd (ψ ∘ s)⁻¹ ⬝ᵥ y' = 0 := (hy' _ (as_cob ψ⁻¹ (as_cont_inv ψ hψ))).symm.trans hw'
  refine ⟨hy0, ?_⟩
  have hu' := surfaceRelator_inv_eq_one _ hu
  obtain ⟨w', rfl⟩ := as_surj hD _ hu' y'
  have hc := hy0'
  rw [boundary_dotProduct_cupProductMatrix_mulVec hA _ hu', neg_eq_zero, inv_inv] at hc
  obtain ⟨φ, ⟨hφ, hφe⟩, -⟩ := (hL V g n s hP hs R hR ψ hψ).2 _ hc
  have k1 := as_skew hA hD _ hu y (CupProductMatrix (ψ ∘ s)⁻¹ *ᵥ w')
  have k2 := as_skew hA hD _ hu z (CupProductMatrix (ψ ∘ s)⁻¹ *ᵥ w')
  rw [hy0', mul_zero, neg_zero] at k1 k2
  have k3 := hz1 _ _ fun φ hφ => (hy' φ hφ).symm
  rw [bilinearForm_ringHom_comp hM hD θ u0 (ψ ∘ (e ∘ s)) hu0 hθ] at k3
  have k4 : bf (ψ ∘ s)⁻¹ (CupProductMatrix (ψ ∘ s)⁻¹ *ᵥ w') y = (χ : ℤ_[p]) • bf (ψ ∘ s)⁻¹ (CupProductMatrix (ψ ∘ s)⁻¹ *ᵥ w') z := by
    rw [bf, bf, form_mulVec_cupProductMatrix_mulVec hD _ hu', ← hφe, dotProduct_comm, dotProduct_comm z, ← hy φ hφ, hz3 φ hφ,
      dotProduct_smul]
  rw [eq_neg_of_add_eq_zero_left k1, k4, ← k3, eq_neg_of_add_eq_zero_left k2, smul_neg]
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem

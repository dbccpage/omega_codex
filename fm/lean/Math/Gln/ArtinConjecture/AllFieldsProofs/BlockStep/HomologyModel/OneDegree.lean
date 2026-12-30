import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.RankFactorisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange

variable {R : Type} [CommRing R] {k : Type} [Field k] {x : R →+* k}
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem Small.zero : Small x (0 : M →ₗ[R] N) := Submodule.zero_mem _

theorem Small.add {f g : M →ₗ[R] N} (hf : Small x f) (hg : Small x g) : Small x (f + g) := Submodule.add_mem _ hf hg

theorem Small.sub {f g : M →ₗ[R] N} (hf : Small x f) (hg : Small x g) : Small x (f - g) := Submodule.sub_mem _ hf hg

theorem Small.smul (r : R) {f : M →ₗ[R] N} (hf : Small x f) : Small x (r • f) := Submodule.smul_mem _ r hf

theorem Small.comp_left (g : N →ₗ[R] P) {f : M →ₗ[R] N} (hf : Small x f) : Small x (g ∘ₗ f) := by
  refine Submodule.smul_induction_on hf (fun m hm f' _ => ?_) (fun f₁ f₂ h₁ h₂ => ?_)
  · rw [LinearMap.comp_smul]; exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [LinearMap.comp_add]; exact Submodule.add_mem _ h₁ h₂

theorem Small.comp_right {g : N →ₗ[R] P} (hg : Small x g) (f : M →ₗ[R] N) : Small x (g ∘ₗ f) := by
  refine Submodule.smul_induction_on hg (fun m hm g' _ => ?_) (fun g₁ g₂ h₁ h₂ => ?_)
  · rw [LinearMap.smul_comp]; exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [LinearMap.add_comp]; exact Submodule.add_mem _ h₁ h₂

theorem Small.of_eq {f g : M →ₗ[R] N} (e : f = g) (hg : Small x g) : Small x f := e ▸ hg

section degree
variable {Y0 Y1 Y2 : Type} [AddCommGroup Y0] [Module R Y0] [AddCommGroup Y1] [Module R Y1] [AddCommGroup Y2] [Module R Y2]

set_option maxHeartbeats 1600000 in
theorem refine_degree (d0 : Y0 →ₗ[R] Y1) (d1 : Y1 →ₗ[R] Y2) (hdd : ∀ v, d1 (d0 v) = 0)
    {r r' r'' : ℕ} (a : Y1 →ₗ[R] Y0) (b : Y2 →ₗ[R] Y1) (s : Y1 →ₗ[R] (Fin r → R)) (t : (Fin r → R) →ₗ[R] Y1) (h : R)
    (b' : Y1 →ₗ[R] Y0) (s' : Y0 →ₗ[R] (Fin r' → R)) (t' : (Fin r' → R) →ₗ[R] Y0) (h' : R)
    (a'' : Y2 →ₗ[R] Y1) (s'' : Y2 →ₗ[R] (Fin r'' → R)) (t'' : (Fin r'' → R) →ₗ[R] Y2) (h'' : R)
    (hh : x h ≠ 0) (hh' : x h' ≠ 0) (hh'' : x h'' ≠ 0)
    (hA : Small x (t ∘ₗ s - h • LinearMap.id + d0 ∘ₗ a + b ∘ₗ d1))
    (hB : Small x ((h' • LinearMap.id - d0 ∘ₗ b') ∘ₗ d0 - d0 ∘ₗ t' ∘ₗ s'))
    (hC : Small x (d1 ∘ₗ (h'' • LinearMap.id - a'' ∘ₗ d1) - t'' ∘ₗ s'' ∘ₗ d1)) :
    ∃ (m : ℕ) (s₁ : Y1 →ₗ[R] (Fin m → R)) (t₁ : (Fin m → R) →ₗ[R] Y1) (c : R) (a₁ : Y1 →ₗ[R] Y0) (b₁ : Y2 →ₗ[R] Y1),
      x c ≠ 0 ∧ Small x (s₁ ∘ₗ d0) ∧ Small x (d1 ∘ₗ t₁) ∧ Small x (s₁ ∘ₗ t₁ - c • LinearMap.id) ∧
      Small x (t₁ ∘ₗ s₁ - c • LinearMap.id - d0 ∘ₗ a₁ - b₁ ∘ₗ d1) := by
  set EA := t ∘ₗ s - h • LinearMap.id + d0 ∘ₗ a + b ∘ₗ d1 with hEA
  set EB := (h' • LinearMap.id - d0 ∘ₗ b') ∘ₗ d0 - d0 ∘ₗ t' ∘ₗ s' with hEB
  set EC := d1 ∘ₗ (h'' • LinearMap.id - a'' ∘ₗ d1) - t'' ∘ₗ s'' ∘ₗ d1 with hEC
  clear_value EA EB EC
  set P : Y1 →ₗ[R] Y1 := h' • LinearMap.id - d0 ∘ₗ b' with hP
  set Q : Y1 →ₗ[R] Y1 := h'' • LinearMap.id - a'' ∘ₗ d1 with hQ
  have rts : t ∘ₗ s = h • LinearMap.id - d0 ∘ₗ a - b ∘ₗ d1 + EA := by rw [hEA]; abel
  have rPd : P ∘ₗ d0 = d0 ∘ₗ t' ∘ₗ s' + EB := by rw [hEB]; abel
  have rdQ : d1 ∘ₗ Q = t'' ∘ₗ s'' ∘ₗ d1 + EC := by rw [hEC]; abel
  have rdP : d1 ∘ₗ P = h' • d1 := by ext v; simp [hP, hdd]
  have rQd : Q ∘ₗ d0 = h'' • d0 := by ext v; simp [hQ, hdd]
  have rts' : ∀ w, t (s w) = h • w - d0 (a w) - b (d1 w) + EA w := fun w => by
    simpa using congrArg (fun g => g w) rts
  have rPd' : ∀ w, P (d0 w) = d0 (t' (s' w)) + EB w := fun w => by simpa using congrArg (fun g => g w) rPd
  have rdQ' : ∀ w, d1 (Q w) = t'' (s'' (d1 w)) + EC w := fun w => by simpa using congrArg (fun g => g w) rdQ
  have rdP' : ∀ w, d1 (P w) = h' • d1 w := fun w => by simpa using congrArg (fun g => g w) rdP
  have rQd' : ∀ w, Q (d0 w) = h'' • d0 w := fun w => by simpa using congrArg (fun g => g w) rQd
  have hEBd : ∀ w, d1 (EB w) = 0 := by
    intro w; rw [hEB]; simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, rdP', hdd, smul_zero, sub_zero]
  have hECd : ∀ w, EC (d0 w) = 0 := by
    intro w; rw [hEC]; simp only [LinearMap.sub_apply, LinearMap.comp_apply, rQd', map_smul, hdd, smul_zero, map_zero, sub_zero]
  clear_value P Q
  set G := s ∘ₗ d0 ∘ₗ t' with hG
  set H := s'' ∘ₗ d1 ∘ₗ t with hH
  set N := s ∘ₗ P ∘ₗ Q ∘ₗ t with hN
  set α : Y1 →ₗ[R] Y0 := -((h * h'') • b' + h'' • (a ∘ₗ P)) with hα
  set β : Y2 →ₗ[R] Y1 := -((h * h') • a'' + h' • (Q ∘ₗ b)) with hβ
  have iHG : Small x (H ∘ₗ G) := by
    refine Small.of_eq ?_ ((hA.comp_left (s'' ∘ₗ d1)).comp_right (d0 ∘ₗ t'))
    ext v; simp [hG, hH, rts', hdd]
  have iHN : Small x (H ∘ₗ N - (h' • (s'' ∘ₗ (h • LinearMap.id - d1 ∘ₗ b) ∘ₗ t'')) ∘ₗ H) := by
    refine Small.of_eq ?_ ((((hC.comp_left (s'' ∘ₗ (h • LinearMap.id - d1 ∘ₗ b))).comp_right t).smul h').add
      ((hA.comp_left (s'' ∘ₗ d1)).comp_right (P ∘ₗ Q ∘ₗ t)))
    refine LinearMap.ext fun v => ?_
    simp [hH, hN, rts', rdP', rdQ', hdd]; module
  have iNG : Small x (N ∘ₗ G - G ∘ₗ (h'' • (s' ∘ₗ (h • LinearMap.id - a ∘ₗ d0) ∘ₗ t'))) := by
    refine Small.of_eq ?_ ((((hB.comp_left s).comp_right ((h • LinearMap.id - a ∘ₗ d0) ∘ₗ t')).smul h'').add
      ((hA.comp_left (s ∘ₗ P ∘ₗ Q)).comp_right (d0 ∘ₗ t')))
    refine LinearMap.ext fun v => ?_
    simp [hG, hN, rts', rPd', rQd', hdd]; module
  have iN2 : Small x (N ∘ₗ N - (h * h' * h'') • N - G ∘ₗ (s' ∘ₗ α ∘ₗ Q ∘ₗ t) - (s ∘ₗ P ∘ₗ β ∘ₗ t'') ∘ₗ H) := by
    refine Small.of_eq ?_ ((((hB.comp_left s).comp_right (α ∘ₗ Q ∘ₗ t)).add ((hC.comp_left (s ∘ₗ P ∘ₗ β)).comp_right t)).add
      ((hA.comp_left (s ∘ₗ P ∘ₗ Q)).comp_right (P ∘ₗ Q ∘ₗ t)))
    refine LinearMap.ext fun v => ?_
    simp [hEA, hEB, hEC, hP, hQ, hα, hβ, hN, hG, hH, hdd]; module
  have hĥ : x (h * h' * h'') ≠ 0 := by simp [hh, hh', hh'']
  obtain ⟨m, U, V, X, Y, l, hl, hUG, hHV, hUNV, hE4⟩ := lift_factor G H N (h * h' * h'') hĥ _ _ _ _ iHG iHN iNG iN2
  set ĥ := h * h' * h'' with hĥdef
  set E4 := ĥ • (V ∘ₗ U) - l • N - G ∘ₗ X - Y ∘ₗ H with hyp142
  clear_value E4
  set Φ := Q ∘ₗ t ∘ₗ s ∘ₗ P with hΦ
  refine ⟨m, ĥ • (U ∘ₗ s ∘ₗ P), Q ∘ₗ t ∘ₗ V, ĥ * (l * ĥ),
    l • (ĥ • α + h'' • ((h • LinearMap.id - a ∘ₗ d0) ∘ₗ t' ∘ₗ s' ∘ₗ α)) + h'' • ((h • LinearMap.id - a ∘ₗ d0) ∘ₗ t' ∘ₗ X ∘ₗ s ∘ₗ P),
    l • (ĥ • β + Φ ∘ₗ β) + h' • (Q ∘ₗ t ∘ₗ Y ∘ₗ s'' ∘ₗ (h • LinearMap.id - d1 ∘ₗ b)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_mul]; exact mul_ne_zero hĥ (mul_ne_zero hl hĥ)
  · refine Small.of_eq ?_ (((hUG.comp_right s').smul ĥ).add ((hB.comp_left (U ∘ₗ s)).smul ĥ))
    refine LinearMap.ext fun v => ?_
    simp [hEB, hG]; module
  · refine Small.of_eq ?_ ((hHV.comp_left t'').add ((hC.comp_right (t ∘ₗ V))))
    refine LinearMap.ext fun v => ?_
    simp [hEC, hH]
  · refine Small.of_eq ?_ (hUNV.smul ĥ)
    refine LinearMap.ext fun v => ?_
    simp [hN]; module
  · refine Small.of_eq ?_ ((((((hA.comp_left Q).comp_right P).smul ĥ).add ((hA.comp_left (Φ ∘ₗ Q)).comp_right P)).add
      ((hA.comp_left Q).comp_right (d0 ∘ₗ t' ∘ₗ s' ∘ₗ α))).add ((hB.comp_left (Q ∘ₗ t ∘ₗ s)).comp_right α) |>.smul l |>.add
      ((hA.comp_left Q).comp_right (d0 ∘ₗ t' ∘ₗ X ∘ₗ s ∘ₗ P)) |>.add ((hA.comp_left (Q ∘ₗ t ∘ₗ Y ∘ₗ s'' ∘ₗ d1)).comp_right P) |>.add
      ((hE4.comp_left (Q ∘ₗ t)).comp_right (s ∘ₗ P)))
    refine LinearMap.ext fun v => ?_
    simp [hyp142, hEA, hEB, hP, hQ, hα, hβ, hΦ, hN, hG, hH, hdd]
    module

end degree

end ArtinAllFieldsProofs.StageRingChange

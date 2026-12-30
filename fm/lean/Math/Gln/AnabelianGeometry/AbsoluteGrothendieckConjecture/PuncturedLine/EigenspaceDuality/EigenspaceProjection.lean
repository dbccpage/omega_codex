import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.EigenspaceDuality.AdditiveMaps

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {g m : ℕ} {E : Type} [Group E] [TopologicalSpace E]
  {G : Type} [Group G]

def charValuePadicComplex (ν : G →* (Qb p)ˣ) (a : G) : ℂ_[p] := algebraMap (Qb p) ℂ_[p] (ν a : Qb p)
def duP (κ : E →* MulAut F) (j : G →* E) (N : Subgroup G) [Fintype (G ⧸ N)] (ν : G →* (Qb p)ˣ) :
    (F → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun φ v := ∑ c : G ⧸ N, charValuePadicComplex ν c.out * φ (κ (j c.out) v)
  map_add' φ ψ := by funext v; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a φ := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm a]

theorem charValuePadicComplex_mul (ν : G →* (Qb p)ˣ) (a b : G) : charValuePadicComplex ν (a * b) = charValuePadicComplex ν a * charValuePadicComplex ν b := by
  simp only [charValuePadicComplex, map_mul, Units.val_mul]

theorem charValuePadicComplex_inv_mul (ν : G →* (Qb p)ˣ) (a : G) : charValuePadicComplex ν⁻¹ a * charValuePadicComplex ν a = 1 := by
  simp only [charValuePadicComplex, ← map_mul, MonoidHom.inv_apply, Units.inv_mul, map_one]

variable {x : Fin (m + 1) → F} {r : E →* padicAbsGaloisGroup p} {κ : E →* MulAut F} {j : G →* E} {N : Subgroup G}
  [Fintype (G ⧸ N)] {ν : G →* (Qb p)ˣ}

omit [TopologicalSpace F] [TopologicalSpace E] in
theorem eigenspaceProjection_apply (φ : F → ℂ_[p]) (v : F) :
    duP κ j N ν φ v = ∑ c : G ⧸ N, charValuePadicComplex ν c.out * φ (κ (j c.out) v) := rfl

omit [TopologicalSpace E] [Fintype (G ⧸ N)] in
theorem hm_comp_action (hκ : ∀ e : E, Continuous (κ e)) {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) (e : E) : IsContinuousAdditiveMap₃ fun v => φ (κ e v) :=
  ⟨h.1.comp (hκ e), fun u v => by simp only [map_mul, h.2]⟩

omit [TopologicalSpace E] in
theorem hm_eigenspaceProjection (hκ : ∀ e : E, Continuous (κ e)) {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) : IsContinuousAdditiveMap₃ (duP κ j N ν φ) :=
  ⟨continuous_finsetSum _ fun c _ => continuous_const.mul (hm_comp_action hκ h _).1, fun u v => by
    simp only [eigenspaceProjection_apply, map_mul, h.2, mul_add, Finset.sum_add_distrib]⟩

omit [TopologicalSpace E] in
theorem eigenspaceProjection_eigen [N.Normal] (hκ : ∀ e : E, Continuous (κ e)) (hN : ∀ u ∈ N, ∃ s : F, ∀ v : F, κ (j u) v = s * v * s⁻¹)
    (hν : ∀ u ∈ N, charValuePadicComplex ν u = 1) {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) (f : G) (v : F) :
    duP κ j N ν φ (κ (j f) v) = charValuePadicComplex ν⁻¹ f * duP κ j N ν φ v := by
  rw [eigenspaceProjection_apply, eigenspaceProjection_apply, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight (f : G ⧸ N))
    (fun c : G ⧸ N => charValuePadicComplex ν⁻¹ f * (charValuePadicComplex ν c.out * φ (κ (j c.out) v)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N (c.out * f)
  obtain ⟨s, hs⟩ := hN u u.2
  have e1 : Equiv.mulRight (f : G ⧸ N) c = ((c.out * f : G) : G ⧸ N) := by simp
  rw [e1, hu, map_mul j, map_mul κ, MulAut.mul_apply, hs, continuousAdditiveMap_conj (hm_comp_action hκ h (j (c.out * f))), charValuePadicComplex_mul,
    charValuePadicComplex_mul, hν u u.2, map_mul j, map_mul κ, MulAut.mul_apply]
  linear_combination (-(charValuePadicComplex ν c.out * φ (κ (j c.out) (κ (j f) v)))) * charValuePadicComplex_inv_mul ν f

omit [TopologicalSpace F] in
theorem ek_eigenspaceProjection [IsTopologicalGroup E] (hrc : Continuous r) (hj : ∀ f : G, r (j f) = 1) {k : ℤ} {φ : F → ℂ_[p]}
    (h : AdditiveMapHasWeight r κ k φ) : AdditiveMapHasWeight r κ k (duP κ j N ν φ) := by
  obtain ⟨W, hW, hW'⟩ := h
  refine ⟨⨅ c : G ⧸ N, (W.comap (MulAut.conj (j c.out)).toMonoidHom ⊓
    (MulAction.stabilizer (padicAbsGaloisGroup p) (ν c.out : Qb p)).comap r), ?_, fun e he v => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun c => (hW.preimage
      ((continuous_const.mul continuous_id).mul continuous_const)).inter
      ((stabilizer_isOpen_of_isIntegral (ν c.out : Qb p)).preimage hrc)
  rw [eigenspaceProjection_apply, eigenspaceProjection_apply, absGalois_smul_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨h1, h2⟩ := Subgroup.mem_iInf.1 he c
  have h3 := hW' (j c.out * e * (j c.out)⁻¹) h1 (κ (j c.out) v)
  have h4 : r e • charValuePadicComplex ν c.out = charValuePadicComplex ν c.out :=
    (padicAbsGalois_smul_coe (r e) (ν c.out : Qb p)).trans (congrArg (fun a : Qb p => (a : ℂ_[p])) h2)
  have h5 : κ (j c.out * e * (j c.out)⁻¹) (κ (j c.out) v) = κ (j c.out) (κ e v) := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
  have h6 : r (j c.out * e * (j c.out)⁻¹) = r e := by simp [hj]
  rw [h5, h6] at h3
  rw [h3, absGalois_smul_mul₂, h4]
  ring

theorem P_sk [IsTopologicalGroup E] (hκ : ∀ e : E, Continuous (κ e)) (hrc : Continuous r)
    (hj : ∀ f : G, r (j f) = 1) (hx : ∀ (f : G) (c : Fin (m + 1)), ∃ (c' : Fin (m + 1)) (s : F),
      κ (j f) (x c) = s * x c' * s⁻¹) {k : ℤ} {φ : F → ℂ_[p]} (h : φ ∈ Sk r κ x k) : duP κ j N ν φ ∈ Sk r κ x k := by
  refine ⟨hm_eigenspaceProjection hκ h.1, fun c => ?_, ek_eigenspaceProjection hrc hj h.2.2⟩
  rw [eigenspaceProjection_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨c', s, hs⟩ := hx a.out c
  rw [hs, continuousAdditiveMap_conj h.1, h.2.1, mul_zero]

end
end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality

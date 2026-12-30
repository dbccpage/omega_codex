import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SurfaceGroupCharacters.LargeOrder

namespace AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll QuotientKernel)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {θ : MulAut F} {N : Subgroup F}

theorem preserves_aut_pow (h : PreservesSubgroup θ N) (n : ℕ) : PreservesSubgroup (θ ^ n) N := by
  induction n with
  | zero => exact fun f => by rw [pow_zero]; rfl
  | succ n ih => exact fun f => by rw [pow_succ', MulAut.mul_apply, h, ih]

theorem continuous_mulAut_pow₃ (h : Continuous θ) (n : ℕ) : Continuous (θ ^ n : MulAut F) := by
  induction n with
  | zero => rw [pow_zero]; exact continuous_id
  | succ n ih => rw [pow_succ', MulAut.coe_mul]; exact h.comp ih

theorem preserves_of_apply_mul_inv_mem₂ (h : ∀ f : F, θ f * f⁻¹ ∈ N) : PreservesSubgroup θ N := fun f =>
  ⟨fun hf => by simpa using N.mul_mem (N.inv_mem (h f)) hf, fun hf => by simpa using N.mul_mem (h f) hf⟩

def restrictPreservingAut (h : PreservesSubgroup θ N) : N →* N where
  toFun n := ⟨θ n, (h n).2 n.2⟩
  map_one' := Subtype.ext (map_one θ)
  map_mul' a b := Subtype.ext (map_mul θ (a : F) b)

variable {C : Type} [CommGroup C]

theorem isLocallyConstant_comp_restrictPreservingAut (hc : Continuous θ) (h : PreservesSubgroup θ N) {ψ : N →* C} (hψ : IsLocallyConstant ψ) :
    IsLocallyConstant (ψ.comp (restrictPreservingAut h)) :=
  IsLocallyConstant.comp_continuous (g := ψ) hψ ((hc.comp continuous_subtype_val).subtype_mk _)

theorem character_aut_pow_apply_eq_pow_pow (hc : Continuous θ) (h : PreservesSubgroup θ N) (s : N) (a : ℕ)
    (H : ∀ ψ : N →* C, IsLocallyConstant ψ → ψ (restrictPreservingAut h s) = ψ s ^ a) (n : ℕ) :
    ∀ ψ : N →* C, IsLocallyConstant ψ → ∀ c : N, (c : F) = (θ ^ n) s → ψ c = ψ s ^ a ^ n := by
  induction n with
  | zero =>
    intro ψ _ c e
    have : c = s := Subtype.ext (by rw [e, pow_zero]; rfl)
    rw [this, pow_zero, pow_one]
  | succ n ih =>
    intro ψ hψ c e
    have : c = restrictPreservingAut h (restrictPreservingAut (preserves_aut_pow h n) s) := Subtype.ext (by rw [e, pow_succ', MulAut.mul_apply]; rfl)
    have h2 := ih _ (isLocallyConstant_comp_restrictPreservingAut hc h hψ) (restrictPreservingAut (preserves_aut_pow h n) s) rfl
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, H ψ hψ, ← pow_mul, ← pow_succ'] at h2
    rw [this, h2]

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem apply_mem_commonKernel_characters (hc : Continuous θ) (h : PreservesSubgroup θ N) {f : F} (hf : f ∈ QuotientKernel (allCharactersHom N C)) : θ f ∈ QuotientKernel (allCharactersHom N C) := by
  rw [mem_kernel_allCharactersHom_iff] at hf ⊢
  intro χ
  obtain ⟨h0, h1⟩ := (mem_characterKernel_iff _ _).1 (hf ⟨χ.1.comp (restrictPreservingAut h), isLocallyConstant_comp_restrictPreservingAut hc h χ.2⟩)
  exact (mem_characterKernel_iff _ _).2 ⟨(h f).2 h0, h1⟩

theorem preserves_commonKernel_characters (hc : Continuous θ) (h : PreservesSubgroup θ N) : PreservesSubgroup θ (QuotientKernel (allCharactersHom N C)) := fun f => by
  refine ⟨fun hf => ?_, apply_mem_commonKernel_characters hc h⟩
  have h1 : Continuous (θ⁻¹ : MulAut F) := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := θ.toEquiv) hc
  have h2 : PreservesSubgroup θ⁻¹ N := fun x => by rw [← h, MulAut.apply_inv_self]
  have := apply_mem_commonKernel_characters h1 h2 hf
  rwa [MulAut.inv_apply_self] at this
end

theorem lt_index_ker_character_evaluation {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {p : ℕ} [Fact p.Prime] {g : ℕ} {α β : Fin g → F} (hT : OpenSubgroupsAreSurfaceGroups) (hg : 2 ≤ g)
    (he : PreAll α β (nil F))
    {N : Subgroup F} (hN : IsOpen (N : Set F)) {w : F} (hn : w ∈ SubgroupNormaliser N) (hw : w ∉ N) {c : ℕ} (hc : w ^ p ^ c ∈ N)
    (j : ℕ) : j < (characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩).ker.index := by
  have hp : p.Prime := Fact.out
  obtain ⟨V, hV, hwV, ψ, h1, h2⟩ := exists_character_large_order_on_coset (l := p) (j := c + j) hT hg he hN hn hw
    (by rw [pow_add, pow_mul]; exact N.pow_mem hc _)
  let χ : gr_H N (cyclicPrimePowerGroup p (c + j)) := ⟨ψ.comp (Subgroup.inclusion hV),
    h1.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
  rw [Subgroup.index_ker]
  set R := (characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩).range
  have h3 : (characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩ χ) ^ Nat.card R = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (G := R) (x := ⟨_, χ, rfl⟩))
  have h4 := h2 1 N.one_mem (p ^ c * Nat.card R) (by
    have h6 : ψ ⟨1 * w, V.mul_mem (hV N.one_mem) hwV⟩ ^ p ^ c = characterEval N (cyclicPrimePowerGroup p (c + j)) ⟨_, hc⟩ χ := by
      rw [← map_pow]
      exact congrArg ψ (Subtype.ext (show (1 * w) ^ p ^ c = w ^ p ^ c by rw [one_mul]))
    rw [pow_mul, h6, h3])
  have h5 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos c) ((pow_add p c j).symm.dvd.trans h4)
  exact (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd Nat.card_pos h5)

end
end AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

section A
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {M : ℕ+}
  {l : E → ZMod M}

omit [IsTopologicalGroup E] in
theorem characterModOn_one (hl : IsCharacterModOn F M l) : l 1 = 0 := by
  have h := hl.2 1 F.one_mem 1 F.one_mem
  rw [mul_one] at h
  exact left_eq_add.1 h

omit [IsTopologicalGroup E] in
theorem characterModOn_inv (hl : IsCharacterModOn F M l) {u : E} (hu : u ∈ F) : l u⁻¹ = - l u := by
  have h := hl.2 u hu u⁻¹ (F.inv_mem hu)
  rw [mul_inv_cancel, characterModOn_one hl] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

omit [IsTopologicalGroup E] in
theorem characterModOn_pow (hl : IsCharacterModOn F M l) {u : E} (hu : u ∈ F) (a : ℕ) : l (u ^ a) = a * l u := by
  induction a with
  | zero => simp [characterModOn_one hl]
  | succ a ih => rw [pow_succ, hl.2 _ (F.pow_mem hu a) _ hu, ih]; push_cast; ring

omit [IsTopologicalGroup E] in
theorem characterModOn_zpow (hl : IsCharacterModOn F M l) {u : E} (hu : u ∈ F) (a : ℤ) : l (u ^ a) = a * l u := by
  cases a with
  | ofNat a => simp [characterModOn_pow hl hu]
  | negSucc a => rw [zpow_negSucc, characterModOn_inv hl (F.pow_mem hu _), characterModOn_pow hl hu]; push_cast; ring

omit [IsTopologicalGroup E] in
theorem characterModOn_conj_eq (hl : IsCharacterModOn F M l) {f u : E} (hf : f ∈ F) (hu : u ∈ F) : l (f * u * f⁻¹) = l u := by
  rw [hl.2 _ (F.mul_mem hf hu) _ (F.inv_mem hf), hl.2 _ hf _ hu, characterModOn_inv hl hf]; ring

theorem closedCyclic_le_of_isClosed (hF : IsClosed (F : Set E)) {y : E} (hy : y ∈ F) : ClosedCyclicSubgroup₂ y ≤ F :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hy) hF

theorem character_eq_zero_on_cy (hF : IsClosed (F : Set E)) (hl : IsCharacterModOn F M l) {y : E} (hy : y ∈ F) (h0 : l y = 0) :
    ∀ u ∈ ClosedCyclicSubgroup₂ y, l u = 0 := by
  have hc : IsClosed (Subtype.val '' {u : F | l u = 0}) :=
    hF.isClosedMap_subtype_val _ (hl.1.isClosed_fiber 0)
  have hs : ((Subgroup.zpowers y : Subgroup E) : Set E) ⊆ Subtype.val '' {u : F | l u = 0} := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨y ^ a, F.zpow_mem hy a⟩, by simp [characterModOn_zpow hl hy, h0], rfl⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := closure_minimal hs hc hu
  exact hv

theorem isCharacterModOn_comp_conj [hn : F.Normal] (hl : IsCharacterModOn F M l) (e : E) : IsCharacterModOn F M (fun u => l (e * u * e⁻¹)) := by
  refine ⟨?_, fun u hu v hv => ?_⟩
  · have hc : Continuous (fun u : F => (⟨e * u * e⁻¹, hn.conj_mem _ u.2 e⟩ : F)) := by fun_prop
    exact hl.1.comp_continuous hc
  · rw [← hl.2 _ (hn.conj_mem _ hu e) _ (hn.conj_mem _ hv e)]
    group

omit [IsTopologicalGroup E] in
theorem isCharacterModOn_sub_mul {l' : E → ZMod M} (hl : IsCharacterModOn F M l) (hl' : IsCharacterModOn F M l') (a : ZMod M) :
    IsCharacterModOn F M (fun u => l u - a * l' u) := by
  refine ⟨?_, fun u hu v hv => ?_⟩
  · exact hl.1.comp₂ hl'.1 (fun s t => s - a * t)
  · simp only [hl.2 u hu v hv, hl'.2 u hu v hv]; ring
end A

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k}

omit [IsTopologicalGroup E] in
theorem ker_closed (hc : Continuous pr) : IsClosed (pr.ker : Set E) := by
  have : T2Space (AbsGaloisGroup₂ k) := krullTopology_t2
  exact isClosed_singleton.preimage hc (t := {1})

theorem gr_conj {n : ℕ} {x : Fin n → E} {M : ℕ+} {l : E → ZMod M} {e u : E} {a : ℕ} (hm : Mark pr x)
    (hl : IsCharacterModOn pr.ker M l) (ha : Chi (pr e) M a) (hu : u ∈ pr.ker) : l (e * u * e⁻¹) = a * l u := by
  have h := (hm.ab M).2 _ (isCharacterModOn_sub_mul (isCharacterModOn_comp_conj hl e) hl (a : ZMod M))
    (fun c => by simp only [hm.chi M l hl e c a ha, sub_self]) u hu
  exact sub_eq_zero.1 h

theorem gr_chi (σ : AbsGaloisGroup₂ k) (M : ℕ+) : ∃ a : ℕ, Chi σ M a := by
  obtain ⟨m, hm⟩ := rootsOfUnity.integer_power_of_ringEquiv' (M : ℕ) σ.toRingEquiv
  refine ⟨(m % (M : ℕ)).toNat, fun ζ hζ => ?_⟩
  have h0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have h1 := hm (Units.mk0 ζ h0) (by rw [mem_rootsOfUnity]; ext; simpa using hζ)
  have h2 : σ ζ = ζ ^ m := by simpa using h1
  have h3 : (0 : ℤ) ≤ m % (M : ℕ) := Int.emod_nonneg _ (by simp)
  rw [h2, ← zpow_natCast, Int.toNat_of_nonneg h3]
  conv_lhs => rw [← Int.mul_ediv_add_emod m (M : ℕ), zpow_add₀ h0, zpow_mul, zpow_natCast, hζ, one_zpow, one_mul]

theorem ker_character_eq_zero_on_closedCyclic {n : ℕ} {x : Fin n → E} {M : ℕ+} {l : E → ZMod M} {y : E} (hm : Mark pr x)
    (hl : IsCharacterModOn pr.ker M l) (hy : y ∈ pr.ker) (h0 : l y = 0) : ∀ u ∈ ClosedCyclicSubgroup₂ y, l u = 0 :=
  character_eq_zero_on_cy (ker_closed hm.cont) hl hy h0

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions

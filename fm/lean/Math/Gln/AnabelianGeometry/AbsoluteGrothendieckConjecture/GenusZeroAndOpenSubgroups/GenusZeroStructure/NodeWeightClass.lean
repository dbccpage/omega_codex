import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.TreeCount

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

def isNoncuspidalMaxProcyclic (ρ : H0 →* MulAut F) (x : Fin n → F) (c : F) : Prop :=
  MaxCyc c ∧ c ∉ Cusp x ∧ ∃ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 ∧ d ∈ Cyc c

theorem z0_e_lin {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (e : Multiplicative ℤ_[p] →* F)
    (he : Continuous e) (a : ℤ_[p]) :
    l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1)) := by
  have h : (fun a : ℤ_[p] => l (e (Multiplicative.ofAdd a))) =
      fun a => a * l (e (Multiplicative.ofAdd 1)) :=
    DenseRange.equalizer PadicInt.denseRange_natCast
      ((z0_cont p hl).comp (he.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
      (funext fun k => by
        simp only [Function.comp]
        have : Multiplicative.ofAdd (k : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ k := by
          rw [← ofAdd_nsmul, nsmul_one]
        rw [this, map_pow, isHom_map_pow₂ p hl trivial])
  exact congrFun h a

theorem exists_char_ne_zero_not_proportional_of_noncuspidal (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) {c : F} (hc : isNoncuspidalMaxProcyclic p ρ x c) :
    (∃ χ ∈ locallyConstantHomsZMod p F, χ c ≠ 0) ∧ ∀ b μ, ¬ ∀ χ ∈ locallyConstantHomsZMod p F, χ c = μ * χ (x b) := by
  obtain ⟨hmax, hnc, d, hd, hd1, hdc⟩ := hc
  obtain ⟨w, hw⟩ := (WeightOfLifts.sc_main p H0 F ρ hM.1).1 d hd hd1 c hdc
  obtain ⟨-, h1, h2, -⟩ := z0_tree p hC hM (fun w' => w' = w)
    (fun a b (ha : a = w) (hb : b = w) => by omega) (fun _ : Fin 1 => c) (fun _ => true)
    (fun _ => hmax) (fun _ => hnc) (fun _ => ⟨w, rfl, hw⟩)
    (fun j l h => absurd (Subsingleton.elim j l) h)
  exact ⟨h1 0, h2 0⟩

theorem z0_unit (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) {c : F} (hc : isNoncuspidalMaxProcyclic p ρ x c) :
    ∃ lam : F → ℤ_[p], IsHom p ⊤ lam ∧ IsUnit (lam c) := by
  obtain ⟨⟨χ, hχ, h0⟩, -⟩ := exists_char_ne_zero_not_proportional_of_noncuspidal p hC hM hc
  obtain ⟨l, hl, hlz⟩ := z0_lift p hM.2.1 hχ
  refine ⟨l, hl, ?_⟩
  rw [hlz] at h0
  by_contra hu
  apply h0
  have : l c ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact hu
  exact this

theorem weight_one_of_noncuspidal_maxProcyclic (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) {c : F} (hc : isNoncuspidalMaxProcyclic p ρ x c) :
    WtC p ρ c 1 := by
  obtain ⟨lam, hlam, hunit⟩ := z0_unit p hC hM hc
  obtain ⟨hmax, hnc, d, hd, hd1, hdc⟩ := hc
  obtain ⟨w, hw⟩ := (WeightOfLifts.sc_main p H0 F ρ hM.1).1 d hd hd1 c hdc
  have hA : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  suffices h : w = 1 by rw [← h]; exact hw
  by_contra hw1
  obtain ⟨H, a, hHo, hHH0, -, ha, h⟩ := hw ⊤ inferInstance isOpen_univ c ⟨1, by simp⟩
  refine OrthogonalWeightsDouble.tate_false_of_mul_eq_chiZ_of_weights_sum_ne_one p (H0 := H0) (diffQuotientLimitZero_of_ne_two hM.1.1) hHo hHH0 ha one_ne_zero (w := w) (w' := 0)
    (by omega) ?_
  intro σ hσ
  obtain ⟨u, hu, hul⟩ := h σ hσ
  refine ⟨u, 1, hu, by
    simp
    exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p))).symm, ?_⟩
  rw [mul_one]
  have h1 := hul lam hlam
  obtain ⟨av, -, hav⟩ := z0_cls p hM.2.1 ⟨0, hM.2.1.1⟩ c
  have hl' : IsHom p ⊤ (fun z => lam (ρ σ z)) :=
    z0_comp p hlam ((ρ σ : MulAut F) : F →* F) (continuous_action_mulAut p hA σ)
  have hx : ∀ b, lam (ρ σ (x b)) = cyclotomicCharPadicInt₃ p σ * lam (x b) := by
    intro b
    obtain ⟨e, he, he1, hσe⟩ := hM.2.2 b
    obtain ⟨t, ht⟩ := hσe σ
    rw [ht, z0_conj p hlam, z0_e_lin p hlam e he, he1]
  have h2 : lam (ρ σ c) = cyclotomicCharPadicInt₃ p σ * lam c := by
    have := hav _ hl'
    simp only [hx] at this
    rw [this, hav lam hlam, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  exact mul_right_cancel₀ hunit.ne_zero (h1.symm.trans h2)

theorem z0_pair (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) {c : F} (hc : isNoncuspidalMaxProcyclic p ρ x c)
    {a : Fin n → ℤ_[p]} (ha : ∀ l, IsHom p ⊤ l → l c = ∑ b, a b * l (x b))
    (T : Finset (Fin n)) (hT : T.card = 3) : ∃ e1 ∈ T, ∃ e2 ∈ T, e1 ≠ e2 ∧ a e1 = a e2 := by
  classical
  obtain ⟨lam, hlam, hunit⟩ := z0_unit p hC hM hc
  obtain ⟨hmax, hnc, d, hd, hd1, hdc⟩ := hc
  obtain ⟨E, _, _, _, _, _, _, ρ', α', β', x', π, hM', hπc, hZG, hex, hcusp⟩ :=
    z0_quo p hC.2.2.2.2.2.1 hC.2.2.2.2.2.2 hM T (by omega)
  obtain ⟨e, heT, hkill⟩ := hcusp _ (cuspSupportTripod_holds p H0 E ρ' 0 T.card α' β' x' hM' rfl hT (hZG d hd))
  have hcard : (T.erase e).card = 2 := by rw [Finset.card_erase_of_mem heT, hT]
  obtain ⟨e1, e2, h12, hE⟩ := Finset.card_eq_two.1 hcard
  have he1 : e1 ∈ T.erase e := by rw [hE]; simp
  have he2 : e2 ∈ T.erase e := by rw [hE]; simp
  obtain ⟨l', hl', hx'⟩ := hex (z0_v p e1 e2) (z0_v_zero p e1 e2) (fun b hb => z0_v_ne p
    (fun h => hb (h ▸ Finset.mem_of_mem_erase he1)) (fun h => hb (h ▸ Finset.mem_of_mem_erase he2)))
  have h0 : l' (π d) = 0 := hkill l' hl' (by
    rw [hx']
    exact z0_v_ne p (Finset.ne_of_mem_erase he1).symm (Finset.ne_of_mem_erase he2).symm)
  have hl := z0_comp p hl' π hπc
  have hc0 := z0_prop p hM.1.2.2.1 hlam hl hunit.ne_zero hdc hd1 h0
  have := ha _ hl
  simp only [hx'] at this
  rw [z0_v_sum] at this
  exact ⟨e1, Finset.mem_of_mem_erase he1, e2, Finset.mem_of_mem_erase he2, h12,
    sub_eq_zero.1 (this.symm.trans hc0)⟩

theorem z0_node (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) (b0 : Fin n) {c : F}
    (hc : isNoncuspidalMaxProcyclic p ρ x c) : WtC p ρ c 1 ∧ ∃ (I : Finset (Fin n)) (u : ℤ_[p]ˣ), b0 ∉ I ∧ 2 ≤ I.card ∧
      I.card + 2 ≤ n ∧ ∀ l, IsHom p ⊤ l → l c = (u : ℤ_[p]) * ∑ b ∈ I, l (x b) := by
  classical
  obtain ⟨a, ha0, ha⟩ := z0_cls p hM.2.1 b0 c
  obtain ⟨lam, hlam, hu⟩ := z0_unit p hC hM hc
  have hpair := z0_pair p hC hM hc ha
  have heq : ∀ b b', a b ≠ 0 → a b' ≠ 0 → a b = a b' := by
    intro b b' hb hb'
    by_cases hbb : b = b'
    · rw [hbb]
    have hb0 : b0 ≠ b := fun h => hb (h ▸ ha0)
    have hb0' : b0 ≠ b' := fun h => hb' (h ▸ ha0)
    obtain ⟨e1, h1, e2, h2, h12, h⟩ := hpair {b0, b, b'}
      (Finset.card_eq_three.2 ⟨b0, b, b', hb0, hb0', hbb, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at h h12 <;>
    first
      | exact absurd rfl h12
      | exact h
      | exact h.symm
      | exact absurd (h.symm.trans ha0) hb
      | exact absurd (h.symm.trans ha0) hb'
      | exact absurd (h.trans ha0) hb
      | exact absurd (h.trans ha0) hb'
  set I : Finset (Fin n) := Finset.univ.filter (fun b => a b ≠ 0) with hI
  have hIne : I.Nonempty := by
    by_contra h
    have h0 : ∀ b, a b = 0 := fun b => by_contra fun hb => h ⟨b, by simp [hI, hb]⟩
    exact hu.ne_zero (by rw [ha lam hlam]; simp [h0])
  obtain ⟨b1, hb1⟩ := hIne
  have hb1' : a b1 ≠ 0 := (Finset.mem_filter.1 hb1).2
  have hrel : ∀ l, IsHom p ⊤ l → l c = a b1 * ∑ b ∈ I, l (x b) := by
    intro l hl
    rw [ha l hl, Finset.mul_sum,
      ← Finset.sum_filter_of_ne (p := fun b => a b ≠ 0) (fun b _ h => left_ne_zero_of_mul h)]
    exact Finset.sum_congr rfl fun b hb => by rw [heq b b1 (Finset.mem_filter.1 hb).2 hb1']
  have huu : IsUnit (a b1) := isUnit_of_mul_isUnit_left (by rw [← hrel lam hlam]; exact hu)
  obtain ⟨u, hu'⟩ := huu
  have hmod : ∀ χ ∈ locallyConstantHomsZMod p F, χ c = PadicInt.toZMod (a b1) * ∑ b ∈ I, χ (x b) := by
    intro χ hχ
    obtain ⟨l, hl, hlz⟩ := z0_lift p hM.2.1 hχ
    simp only [hlz]
    rw [hrel l hl, map_mul, map_sum]
  have hb0I : b0 ∉ I := by simp [hI, ha0]
  obtain ⟨-, hii⟩ := exists_char_ne_zero_not_proportional_of_noncuspidal p hC hM hc
  have hc1 : I.card ≠ 1 := by
    intro h
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h
    exact hii b _ (fun χ hχ => by rw [hmod χ hχ, hb, Finset.sum_singleton])
  have hins : (insert b0 I).card = I.card + 1 := Finset.card_insert_of_notMem hb0I
  have hle : (insert b0 I).card ≤ n := by simpa using Finset.card_le_univ (insert b0 I)
  have hc2 : I.card + 1 ≠ n := by
    intro h
    have huniv : insert b0 I = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hins, h, Fintype.card_fin])
    refine hii b0 (-(PadicInt.toZMod (a b1))) (fun χ hχ => ?_)
    have s' : ∑ c, χ (x c) = 0 := sum_hom_cusps_eq_zero p hM.2.1 (z0_X p hχ)
    rw [← huniv, Finset.sum_insert hb0I] at s'
    rw [hmod χ hχ]
    linear_combination (PadicInt.toZMod (a b1)) * s'
  have hpos : 0 < I.card := Finset.card_pos.2 ⟨b1, hb1⟩
  exact ⟨weight_one_of_noncuspidal_maxProcyclic p hC hM hc, I, u, hb0I, by omega, by omega, fun l hl => by
    rw [hu']; exact hrel l hl⟩
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure

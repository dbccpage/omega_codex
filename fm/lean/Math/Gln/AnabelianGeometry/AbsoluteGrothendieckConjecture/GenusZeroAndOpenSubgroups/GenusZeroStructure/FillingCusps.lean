import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.HomomorphismLift

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {n : ℕ}
def z0_v (e1 e2 : Fin n) : Fin n → ℤ_[p] := fun b => (if b = e1 then 1 else 0) - (if b = e2 then 1 else 0)

theorem z0_v_sum (a : Fin n → ℤ_[p]) (e1 e2 : Fin n) : ∑ b, a b * z0_v p e1 e2 b = a e1 - a e2 := by
  simp [z0_v, mul_sub, Finset.sum_sub_distrib]

theorem z0_v_zero (e1 e2 : Fin n) : ∑ b, z0_v p e1 e2 b = 0 := by
  have := z0_v_sum p (fun _ => 1) e1 e2
  simpa using this

theorem z0_v_ne {e1 e2 b : Fin n} (h1 : b ≠ e1) (h2 : b ≠ e2) : z0_v p e1 e2 b = 0 := by
  simp [z0_v, h1, h2]

theorem z0_v_I (I : Finset (Fin n)) (e1 e2 : Fin n) :
    ∑ b ∈ I, z0_v p e1 e2 b = (if e1 ∈ I then 1 else 0) - (if e2 ∈ I then 1 else 0) := by
  have := z0_v_sum p (fun b => if b ∈ I then 1 else 0) e1 e2
  rw [← this, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ I)]
  have h1 : ∑ b ∈ Finset.univ.filter (fun b => ¬ b ∈ I),
      (if b ∈ I then (1 : ℤ_[p]) else 0) * z0_v p e1 e2 b = 0 :=
    Finset.sum_eq_zero fun b hb => by rw [if_neg (Finset.mem_filter.1 hb).2, zero_mul]
  rw [h1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun b hb => by rw [if_pos hb, one_mul]
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

theorem z0_quo (hG1Q : G1Q_Cut p) (hQUO : CuspFilling p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x)
    (T : Finset (Fin n)) (hT : 3 ≤ T.card) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (ρ' : H0 →* MulAut E) (α' β' : Fin 0 → E)
      (x' : Fin T.card → E) (π : F →* E), MarkedGaloisHypotheses p H0 E ρ' α' β' x' ∧ Continuous π ∧
      (∀ d ∈ GaloisEigenclassElements p ρ, π d ∈ GaloisEigenclassElements p ρ') ∧
      (∀ v : Fin n → ℤ_[p], ∑ b, v b = 0 → (∀ b, b ∉ T → v b = 0) →
        ∃ l' : E → ℤ_[p], IsHom p ⊤ l' ∧ ∀ b, l' (π (x b)) = v b) ∧
      ∀ z ∈ Cusp x', ∃ e ∈ T, ∀ l' : E → ℤ_[p], IsHom p ⊤ l' → l' (π (x e)) = 0 → l' z = 0 := by
  obtain ⟨E, _, _, _, _, _, _, ρ', α', β', x', π, hM', hπc, hπs, heq, -, hJ, hout⟩ :=
    hQUO hG1Q H0 F ρ 0 n α β x hM T.card (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl).strictMono
      (by omega) (by omega)
  refine ⟨E, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ρ', α', β', x', π, hM', hπc,
    (hG1Q H0 F ρ E ρ' π hπc hπs heq hM.1).2.1, fun v hv hvT => ?_, ?_⟩
  · obtain ⟨l', hl', hx'⟩ := z0_ex p hM'.2.1 (fun a => v (T.orderEmbOfFin rfl a)) (by
      have h1 : ∑ b ∈ T, v b = ∑ b, v b :=
        Finset.sum_subset (Finset.subset_univ _) fun b _ hb => hvT b hb
      rw [← hv, ← h1]
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ T rfl]
      rw [Finset.sum_map]
      rfl)
    refine ⟨l', hl', fun b => ?_⟩
    by_cases hb : b ∈ T
    · have : b ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hb
      obtain ⟨a, rfl⟩ := this
      rw [hJ, hx']
    · rw [hout b (by rw [Finset.range_orderEmbOfFin]; exact hb), isHom_map_one₂ p hl', hvT b hb]
  · rintro z ⟨a, t, hz⟩
    refine ⟨T.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem _ _ _, fun l' hl' h0 => ?_⟩
    rw [hJ] at h0
    exact z0_ker' p hl' h0 hz
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure

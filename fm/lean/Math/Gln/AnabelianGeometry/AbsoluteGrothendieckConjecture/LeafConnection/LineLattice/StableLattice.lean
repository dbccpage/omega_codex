import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.FormalLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineLattice.LatticeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineFunctions.TorsionPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TranslationOnLeaf

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ}
  {O : Subring (PS 0 CC)} {τ : PS 0 CC →ₗ[CC] PS 0 CC} {L L' : LeafModule₂ p CC 0 h R f}

theorem expansion_rel_nabla (H : nn_T O L.w τ) (hw : L'.w = L.w) (hT : ∀ i j, L.T i j ∈ O)
    (hT' : ∀ i j, L'.T i j = τ (L.T i j)) {ψ η : Fin R → LeafSeriesFractionField 0 CC} (hr : ∀ i, nn_rel O τ (ψ i) (η i)) (i : Fin R) :
    nn_rel O τ (L.na ψ i) (L'.na η i) := by
  change nn_rel O τ ((sK 0 CC)⁻¹ * (EulerDerivationFractionField L.w (ψ i) - ∑ l, ψ l * ik (L.T l i)))
    ((sK 0 CC)⁻¹ * (EulerDerivationFractionField L'.w (η i) - ∑ l, η l * ik (L'.T l i)))
  rw [hw]
  refine nn_rel_mul H (nn_rel_inv H) (nn_rel_sub H (expansion_rel_euler H (hr i)) (nn_rel_sum H _ fun l => ?_))
  rw [hT']
  exact nn_rel_mul H (hr l) (expansion_rel_ik (hT l i))

theorem nn_lat_of [IsUltrametricDist CC] {β : Fin 1 → (Fin h → ℤ_[p]) → CC} {r : Fin 1 → ℝ}
    (hO : ∀ g, g ∈ O ↔ g ∈ HolomorphicFunctions β r) (hL : leafCompatibility L) (H0 : nn_T O L.w LinearMap.id)
    (hT : ∀ i j, L.T i j ∈ O) (hd : ∀ i, L.d i ∈ O) (hρ : ∀ k i, L.ρ k i ∈ O)
    (u : Fin R → PS 0 CC) (hu : ∀ j, u j ∈ O) (hs : X 0 = ∑ j, u j * L.d j)
    {ι : Type} [Fintype ι] (τ : ι → PS 0 CC →ₗ[CC] PS 0 CC) (H : ∀ x, nn_T O L.w (τ x))
    (hlg : ∀ (k : ℕ) (g : PS 0 CC), g ∈ O → (∀ x, ∃ u, τ x g = X 0 ^ k * u) → ∃ g' ∈ O, g = X 0 ^ k * g')
    (L' : ι → LeafModule₂ p CC 0 h R f) (hL' : ∀ x, leafCompatibility (L' x)) (hw : ∀ x, (L' x).w = L.w)
    (hT' : ∀ x i j, (L' x).T i j = τ x (L.T i j)) (hd' : ∀ x i, (L' x).d i = τ x (L.d i))
    (hρ' : ∀ x k i, (L' x).ρ k i = τ x (L.ρ k i)) (wt : ι → Fin n → ℤ) (hloc : ∀ x, (L' x).Loc (wt x)) :
    ∃ (a : ℕ) (N : Set (Fin R → LeafSeriesFractionField 0 CC)), nn_IsLat L β r a N ∧ ∀ ψ ∈ N, ∃ φ ∈ N, L.na ψ - φ ∈ L.W0 := by
  choose v hv1 _ hv3 using hloc
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ x k, (wt x k).natAbs ≤ c :=
    ⟨Finset.univ.sup fun q : ι × Fin n => (wt q.1 q.2).natAbs, fun x k =>
      Finset.le_sup (f := fun q : ι × Fin n => (wt q.1 q.2).natAbs) (Finset.mem_univ (x, k))⟩
  have hsK := fractionCoord_ne_zero (m := 0) (CC := CC)
  have hdr : ∀ x i, nn_rel O (τ x) (L.dK i) ((L' x).dK i) := fun x i => by
    change nn_rel O (τ x) (ik (L.d i)) (ik ((L' x).d i))
    rw [hd']
    exact expansion_rel_ik (hd i)
  refine ⟨c + 1, {ψ | ψ ∈ L.W1 ∧ nn_Hol β r (sK 0 CC ^ (c + 1) • ψ) ∧
    ∀ x, ∃ η, (∀ i, nn_rel O (τ x) (ψ i) (η i)) ∧ MemFormalLattice (L' x) (wt x) (v x) η}, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ψ ⟨h1, h2, h3⟩ φ ⟨k1, k2, k3⟩
    refine ⟨L.W1.add_mem h1 k1, fun i => ?_, fun x => ?_⟩
    · obtain ⟨g, hg, e⟩ := h2 i
      obtain ⟨g', hg', e'⟩ := k2 i
      exact ⟨g + g', (hO _).1 (O.add_mem ((hO _).2 hg) ((hO _).2 hg')), by rw [smul_add, Pi.add_apply, e, e', map_add]⟩
    · obtain ⟨η, hη, e⟩ := h3 x
      obtain ⟨η', hη', e'⟩ := k3 x
      exact ⟨η + η', fun i => nn_rel_add (H x) (hη i) (hη' i), memFormalLattice_add e e'⟩
  · rintro g0 hg0 ψ ⟨h1, h2, h3⟩
    refine ⟨L.W1.smul_mem _ h1, fun i => ?_, fun x => ?_⟩
    · obtain ⟨g, hg, e⟩ := h2 i
      exact ⟨g0 * g, (hO _).1 (O.mul_mem ((hO _).2 hg0) ((hO _).2 hg)), by
        rw [smul_comm, Pi.smul_apply, e, map_mul, smul_eq_mul]⟩
    · obtain ⟨η, hη, e⟩ := h3 x
      exact ⟨(ik (τ x g0) : LeafSeriesFractionField 0 CC) • η, fun i => nn_rel_mul (H x) (expansion_rel_ik ((hO _).2 hg0)) (hη i),
        memFormalLattice_smul _ e⟩
  · exact fun ψ hψ => ⟨hψ.1, hψ.2.1⟩
  · intro ψ hψ h1
    have hψ' := fun i => (hO _).2 (hψ i)
    refine ⟨L.W1.smul_mem _ h1, fun i => ⟨X 0 ^ (c + 1) * (X 0 ^ (c + 1) * ψ i), (hO _).1 (O.mul_mem
      (O.pow_mem H0.X_mem _) (O.mul_mem (O.pow_mem H0.X_mem _) (hψ' i))), by
        rw [map_mul, map_mul, ik_X_zero_pow₂]; rfl⟩, fun x => ⟨sK 0 CC ^ (c + 1) • fun i => (ik (τ x (ψ i)) : LeafSeriesFractionField 0 CC),
      fun i => nn_rel_mul (H x) (nn_rel_pow (H x) _) (expansion_rel_ik (hψ' i)), memFormalLattice_pow_smul_of_integral (hv3 x)
        (fun k => by have := hc x k; omega) _ ((mem_W1 _ _).2 fun k => ?_)⟩⟩
    have h2 := nn_rel_sum (H x) Finset.univ fun i => nn_rel_mul (H x) (expansion_rel_ik (hψ' i)) (expansion_rel_ik (hρ k i))
    rw [(mem_W1 _ _).1 h1 k, ← map_zero (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC)] at h2
    have h3 := nn_rel_out (H x) O.zero_mem h2
    rw [map_zero, map_zero] at h3
    simpa only [hρ'] using h3
  · rintro ψ ⟨h1, h2, h3⟩
    choose η hη hN using h3
    have hr := fun x => expansion_rel_nabla (H x) (hw x) hT (hT' x) (hη x)
    have hN' := fun x => memFormalLattice_nabla (hL' x) (fun k => (hv1 x k).2) (hN x)
    have hid : ∀ i, nn_rel O LinearMap.id (L.na ψ i) (L.na ψ i) :=
      expansion_rel_nabla H0 rfl hT (fun _ _ => rfl) fun i => by
        obtain ⟨g, hg, e⟩ := h2 i
        exact ⟨c + 1, g, (hO _).2 hg, e, e⟩
    have hwd : ∀ i j, ∃ g ∈ O, sK 0 CC ^ c * (L.na ψ i * L.dK j - L.na ψ j * L.dK i) = ik g := fun i j => by
      obtain ⟨b, F, hF, e, -⟩ := nn_rel_sub H0 (nn_rel_mul H0 (hid i) (expansion_rel_ik (hd j)))
        (nn_rel_mul H0 (hid j) (expansion_rel_ik (hd i)))
      change sK 0 CC ^ b * (L.na ψ i * L.dK j - L.na ψ j * L.dK i) = _ at e
      obtain ⟨g, hg, e2⟩ := hlg b (X 0 ^ c * F) (O.mul_mem (O.pow_mem H0.X_mem _) hF) fun x => by
        obtain ⟨u', hu'⟩ := exists_pow_mul_wedge_eq_ik_of_memFormalLattice (hv3 x) (c := c) (fun k => by have := hc x k; omega) (hN' x) i j
        have h4 := nn_rel_mul (H x) (nn_rel_pow (H x) b) (nn_rel_sub (H x)
          (nn_rel_mul (H x) (hr x i) (hdr x j)) (nn_rel_mul (H x) (hr x j) (hdr x i)))
        rw [e] at h4
        refine ⟨u', toFraction_injective₂ ?_⟩
        rw [expansion_X_pow_mul (H x) _ hF, map_mul, map_mul, ik_X_zero_pow₂, ik_X_zero_pow₂, ← nn_rel_out (H x) hF h4, ← hu']
        ring
      refine ⟨g, hg, mul_left_cancel₀ (pow_ne_zero b hsK) ?_⟩
      have h5 := congrArg (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC) e2
      rw [map_mul, map_mul, ik_X_zero_pow₂, ik_X_zero_pow₂, ← e] at h5
      rw [← h5]
      ring
    choose g hg eg using hwd
    have hs' : sK 0 CC = ∑ j, ik (u j) * L.dK j := by
      rw [fractionCoord_eq_algebraMap_X, hs, map_sum]
      simp only [map_mul, LeafModule₂.dK]
    refine ⟨L.na ψ - ((sK 0 CC)⁻¹ * ∑ j, ik (u j) * L.na ψ j) • L.dK, ⟨L.W1.sub_mem (nabla_mem_W1 hL _ h1)
      (L.W1.smul_mem _ (dK_mem_W1 hL)), fun i => ⟨∑ j, u j * g i j,
        (hO _).1 (O.sum_mem fun j _ => O.mul_mem (hu j) (hg i j)), ?_⟩, fun x =>
      ⟨_, fun i => ?_, memFormalLattice_sub_smul (hN' x) ((sK 0 CC)⁻¹ * ∑ j, ik (τ x (u j)) * (L' x).na (η x) j)⟩⟩, ?_⟩
    · have e : ∑ j, (ik (u j) : LeafSeriesFractionField 0 CC) * ik (g i j) = sK 0 CC ^ c *
          (L.na ψ i * ∑ j, ik (u j) * L.dK j - (∑ j, ik (u j) * L.na ψ j) * L.dK i) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← eg]; ring
      rw [map_sum]
      simp only [map_mul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [e, ← hs']
      field_simp
      ring
    · exact nn_rel_sub (H x) (hr x i) (nn_rel_mul (H x) (nn_rel_mul (H x) (nn_rel_inv (H x))
        (nn_rel_sum (H x) _ fun j => nn_rel_mul (H x) (expansion_rel_ik (hu j)) (hr x j))) (hdr x i))
    · rw [sub_sub_cancel]
      exact L.W0.smul_mem _ (dK_mem_W0 L)
end

variable (p : ℕ) [Fact p.Prime]

theorem nn_lat : StableLatticeExists p := by
  intro M CC _ _ _ _ io β w L r hLf hL1 hT hG
  subst hLf
  have := nn_charZero io
  have hr0 : ∀ i, 0 < r i := fun i => (hG i).1
  have hr := fun i => (hr0 i).le
  have hlin := fun i => (hT.2.2 i).2.1
  let O : Subring (PS 0 CC) := holomorphicSubringOfExpAdd β r hr expSeries_mul_expSeries (tangentForm_add M hT)
  obtain ⟨Ξ, S⟩ := Set_exists hT.1 hlin hr0
  obtain ⟨ι, _, χ, ζ, hχ, hζ, hχζ, hsep⟩ := LineFunctions.n2_chars S
  choose τ hτ using fun x => exists_characterTranslation S hG (χ x) (hχ x)
  have hX : (X 0 : PS 0 CC) ∈ O := ⟨_, HLe_X (tangentForm_zero M hT) hr 0⟩
  have hE : ∀ g ∈ O, WeightedEulerOperator w g ∈ O := fun g hg => seriesEuler_mem_Hl hT.1 hlin hr w hg
  have hli : LinearIndependent CC β := (linearIndependent_unique_iff (ι := Fin 1)).2 (hT.2.2 _).1
  obtain ⟨u, hu, hs⟩ := X_mem_span hT.1 hlin hr0 hli M.δ M.δ_span 0
  choose wt hwt using fun x => hL1 CC io β w hT (ζ x) (hζ x)
  have hz : ∀ x g, onL io β (shift p (ζ x) (zA p g)) = τ x (onL io β (zA p g)) := fun x g =>
    (Tr_onL S (hτ x) _ (hζ x) (hχζ x) _ (mem_openDiscConvergentSubring.1 (zA_mem_H g))).symm
  refine nn_lat_of (O := O) (fun _ => Iff.rfl) (leafCompatibility_leafModule M hT)
    ⟨hT.2.1, hX, hE, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    (fun i j => onL_mem hT.1 hlin hr0 _ fun ρ hρ => M.T_hol ρ hρ i j)
    (fun i => leafRestriction_zA_mem_Hl hT.1 hlin hr0 _) (fun k i => leafRestriction_zA_mem_Hl hT.1 hlin hr0 _) u hu ?_ τ
    (fun x => ⟨hT.2.1, hX, hE, fun _ hf _ hg => characterTranslation_mul (hτ x) (tangentForm_add M hT) hf hg,
      fun b => Tr_restr (hτ x) (tangentForm_zero M hT) (Le_X_pow hr 0 b).1, fun _ hf => seriesEuler_translation_comm (hτ x) hr w hf⟩)
    (fun k g hg h => LineFunctions.exists_eq_X_pow_mul_of_vanishing S χ τ hτ hsep k hg h) (fun x => M.lfF (shift p (ζ x)) io β w)
    (fun x => leafCompatibility_lfF_shift M hT (hζ x)) (fun _ => rfl)
    (fun x i j => (Tr_onL S (hτ x) _ (hζ x) (hχζ x) _ fun ρ hρ => M.T_hol ρ hρ i j).symm)
    (fun x i => hz x _) (fun x k i => hz x _) wt hwt
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Dat.lf, Dat.lfF, id]
  rw [map_sub, map_one, onL_sub, onL_one, onL_th io β hlin]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice

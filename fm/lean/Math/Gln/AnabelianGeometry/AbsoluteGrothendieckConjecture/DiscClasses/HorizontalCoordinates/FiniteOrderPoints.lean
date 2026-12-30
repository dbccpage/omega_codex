import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.OnePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f n q : ℕ}
  {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}

theorem Ch_of_forall_Co [IsUltrametricDist CC] [CharZero CC] (H : StD L r hh U)
    {χ : Fin q → AddChar (Fin h → ℤ_[p]) CC} {τ : Fin q → LeafSeriesFractionField m CC → LeafSeriesFractionField m CC} (hT : Tau L.β r χ τ)
    (L' : Fin q → LeafModule₂ p CC m h R f) (U' : Fin q → Fin f → Fin R → PS m CC)
    (hR : ∀ t, isLeafDataTransport L (L' t) U (U' t) (τ t)) (hL : ∀ t, leafCompatibility (L' t)) (A : ℕ)
    (co : Fin q → (Fin R → LeafSeriesFractionField m CC) →ₗ[LeafSeriesFractionField m CC] (Fin n → LeafSeriesFractionField m CC)) (u : Fin q → Fin n → Fin R → LeafSeriesFractionField m CC)
    (hC : ∀ t, isHorizontalCoordinates (L' t) A (co t) (u t)) : HasHorizontalCoordinates L r := by
  let e : Fin (q * n) ≃ Fin q × Fin n := finProdFinEquiv.symm
  refine ⟨q * n, fun ψ k => co (e k).1 (fun j => τ (e k).1 (nr L hh ψ j)) (e k).2, 2 + A,
    fun ψ φ hψ hφ => ?_, fun ψ hψ => ⟨fun c => ?_, fun j => ?_, fun k => ?_, fun a i => ⟨fun ho k => ?_,
    fun ho j l => ?_⟩⟩, fun N i k => ?_⟩
  · funext k
    simp only [translation_normalization_add H hT hψ hφ, map_add, Pi.add_apply]
  · funext k
    simp only [translation_normalization_smul H hT hψ (gaussLe_C c), map_smul, Pi.smul_apply]
  · funext k
    simp only [translation_normalization_smul H hT hψ (gaussLe_X (radius_nonneg_of_Rg H.rg) j), map_smul, Pi.smul_apply]
  · exact coord_translate_nr_nabla H hT (hR _) (hC _) (hL _) hψ _
  · exact ord_coord_of_ord_minors H hT (hR _) (hC _) hψ
      (fun j l => (hT.ord _ a i ((exists_leafBound_iff_minors_memLocalizationAwayS H.rg ψ).1 hψ.2 j l)).1 (ho j l) _) _
  · refine (hT.ord _ _ i ((exists_leafBound_iff_minors_memLocalizationAwayS H.rg ψ).1 hψ.2 j l)).2 fun t =>
      ord_minors_of_ord_coord H hT (hR t) (hC t) hψ (fun k => ?_) j l
    simpa only [Equiv.apply_symm_apply] using ho (e.symm (t, k))
  · obtain ⟨g, hg1, hg2⟩ := exists_cocycle_coord_eq_single H hT (hR (e k).1) (hC _) (e k).2
    choose y hy ho using fun j => hT.dense (fun t => if t = (e k).1 then g j else 0) (N + 2 + 2 * A) i
    have hc : ∀ l, MemLocalizationAwayS L.β r (sK m CC ^ (-1 - A : ℤ) * ik (y l)) := fun l =>
      (localizationAwaySSubring H.rg).mul_mem (OS_sK_zpow H.rg _) (OS_ik_of_mem_Hl (hy l))
    refine ⟨pj L U fun l => sK m CC ^ (-1 - A : ℤ) * ik (y l),
      ⟨pj_mem_W1 H _, (exists_leafBound_iff_minors_memLocalizationAwayS H.rg _).2 (memLocalization_minor H (memLocalization_pj H hc))⟩, fun l => ?_⟩
    by_cases ht : (e l).1 = (e k).1
    · have := pt_dense H hT (hR (e l).1) (hC _) hy (g := g) (by rw [ht]; exact hg1)
        (fun j => by simpa only [if_pos ht] using ho j (e l).1) (e l).2
      convert this using 2
      rw [ht, hg2, Pi.single_apply]
      refine if_congr ⟨fun hl => by rw [hl], fun hl => e.injective (Prod.ext ht hl)⟩ rfl rfl
    · have e0 : (fun j : Fin R => sK m CC ^ (-1 - A : ℤ) * ik ((0 : Fin R → PS m CC) j)) = 0 := by
        funext j; simp
      have := pt_dense H hT (hR (e l).1) (hC _) hy (g := 0) (by rw [e0]; exact Submodule.zero_mem _)
        (fun j => by simpa only [if_neg ht, Pi.zero_apply] using ho j (e l).1) (e l).2
      rw [e0, map_zero, Pi.zero_apply] at this
      rw [if_neg fun hl => ht (by rw [hl])]
      exact this

theorem exists_padicComplex_root_of_unity_map_eq (io : ℂ_[p] →+* CC) (k : ℕ) {x : CC} (hx : x ^ p ^ k = 1) :
    ∃ ζ : ℂ_[p], ζ ^ p ^ k = 1 ∧ x = io ζ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero ((p ^ k : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective io.injective).eq_pow_of_pow_eq_one hx
  exact ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], (map_pow io ζ i).symm⟩
end

theorem horizontalChartOfParts_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.BChart p := by
  intro hU hTa hO _ M CC _ _ _ _ _ io m β w r hTan ⟨hh, U, H⟩ hLoc
  have G : Rg β r := H.rg
  obtain ⟨q, χ, τ, hT⟩ := hTa CC m M.h β r G
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hU CC m M.h β r G
  have h1 : ∀ t l, χ t (Pi.single l 1) ^ p ^ k = 1 := fun t l => by
    rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    exact hT.triv t _ (hk 0 _)
  choose ζ hζ hχ using fun t l => exists_padicComplex_root_of_unity_map_eq io k (h1 t l)
  have tors : ∀ t, ∃ k : ℕ, ∀ i, ζ t i ^ p ^ k = 1 := fun t => ⟨k, hζ t⟩
  have key : ∀ t, ∀ F ∈ openDiscConvergentSubring p M.h, τ t (ik (onL io β F)) = ik (onL io β (AbsoluteGrothendieck.L0.shift p (ζ t) F)) := fun t F hF => by
    obtain ⟨⟨T, g, g1, g2, g3⟩, -⟩ := hO CC io m M.h β r F hTan.1 (fun i => (hTan.2.2 i).2.1) G hF
    rw [g2, g3 (χ t) (ζ t) (hT.triv t) (hχ t), seriesTranslation_sum_mul_eq_character_twist G hT t T g g1]
  choose wt hwt using fun t => hLoc (ζ t) (tors t)
  choose U' hU' using fun t k i => exists_translate_ik_eq_of_holomorphic G hT t (H.holU k i)
  have hA : ∀ t κ, (wt t κ).natAbs ≤ ∑ x : Fin q × Fin M.n, (wt x.1 x.2).natAbs := fun t κ =>
    Finset.single_le_sum (f := fun x : Fin q × Fin M.n => (wt x.1 x.2).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (t, κ))
  choose co u hC using fun t => exists_isHorizontalCoordinates (L := M.lfF (AbsoluteGrothendieck.L0.shift p (ζ t)) io β w) hTan.2.1 (hwt t) _ (hA t)
  exact Ch_of_forall_Co H hT (fun t => M.lfF (AbsoluteGrothendieck.L0.shift p (ζ t)) io β w) U' (fun t => ⟨rfl,
    fun i j => key t (M.T i j) fun s hs => M.T_hol s hs i j, fun i => key t _ (zA_mem_H _),
    fun k i => key t _ (zA_mem_H _), hU' t⟩) (fun t => leafCompatibility_lfF_shift M hTan (tors t)) _ co u hC

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates

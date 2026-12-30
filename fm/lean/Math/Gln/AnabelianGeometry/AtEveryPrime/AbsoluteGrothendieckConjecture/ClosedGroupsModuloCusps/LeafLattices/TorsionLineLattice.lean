import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.TorsionLineLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice MvPowerSeries
open AbsoluteGrothendieck.TransportRankOne (IsPrimePowerTorsionPoint)

noncomputable section
variable {p : ℕ} [Fact p.Prime] (M : DatAtEveryPrime p) {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {β : Fin 1 → (Fin M.h → ℤ_[p]) → CC} {w : Fin 1 → ℤ}
  {ζ : Fin M.h → ℂ_[p]} {r : Fin 1 → ℝ}

theorem exists_free_basis_lattice_mod_W0_atEveryPrime (L : LeafModule₂ p CC 0 M.h M.R M.f) (hLf : L = M.lfF (shift p ζ) io β w) (hζ : IsPrimePowerTorsionPoint p ζ)
    (hT : M.Tan io β w) (hG : Gen β r) (a : ℕ) (N : Set (Fin M.R → LeafSeriesFractionField 0 CC)) (hN : nn_IsLat L β r a N) :
    ∃ x : Fin M.n → Fin M.R → LeafSeriesFractionField 0 CC, (∀ k, x k ∈ N) ∧
      LinearIndependent (LeafSeriesFractionField 0 CC) (Fin.cons L.dK x : Fin (M.n + 1) → Fin M.R → LeafSeriesFractionField 0 CC) ∧
      ∀ ψ ∈ N, ∃ y : Fin M.n → PS 0 CC, (∀ k, y k ∈ HolomorphicFunctions β r) ∧ ψ - ∑ k, (ik (y k) : LeafSeriesFractionField 0 CC) • x k ∈ L.W0 := by
  obtain ⟨hadd, hsm, hW, hin⟩ := hN
  have := nn_charZero io
  have hr0 : ∀ i, 0 < r i := fun i => (hG i).1
  have hlin := fun i => (hT.2.2 i).2.1
  let O : Subring (PS 0 CC) := holomorphicSubringOfExpAdd β r (fun i => (hr0 i).le) expSeries_mul_expSeries (tangentForm_add_atEveryPrime M hT)
  have hpid : IsPrincipalIdealRing O :=
    LineFunctions.n2_pid io β r ⟨hT.1, fun i => ⟨(hT.2.2 i).1, hlin i⟩⟩ hG O fun _ => Iff.rfl
  have hOk : leafCompatibility L := hLf ▸ leafCompatibility_lfF_shift_atEveryPrime M hT hζ
  have hrk : Module.finrank (LeafSeriesFractionField 0 CC) L.W1 = M.n + 1 := hLf ▸ lfF_finrank_atEveryPrime M hT hζ
  have hd : ∀ i, L.d i ∈ O := fun i => hLf ▸ onL_mem hT.1 hlin hr0 _ (shift_H hζ (zA_mem_H _))
  have hρ : ∀ k i, L.ρ k i ∈ O := fun k i => hLf ▸ onL_mem hT.1 hlin hr0 _ (shift_H hζ (zA_mem_H _))
  let j : O →+* LeafSeriesFractionField 0 CC := (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC).comp O.subtype
  have hj : Function.Injective j := toFraction_injective₂.comp Subtype.val_injective
  obtain ⟨r0, hr0'⟩ := hOk.d_ne
  have ht : sK 0 CC ^ a ≠ 0 := pow_ne_zero _ fractionCoord_ne_zero
  have h0 : (0 : Fin M.R → LeafSeriesFractionField 0 CC) ∈ N := by
    have e : (fun _ : Fin M.R => (ik (0 : PS 0 CC) : LeafSeriesFractionField 0 CC)) = 0 := funext fun _ => map_zero _
    have := hin (fun _ => 0) (fun _ => O.zero_mem) (by rw [e]; exact L.W1.zero_mem)
    rwa [e, smul_zero] at this
  obtain ⟨m, x, hx, hli, hsp⟩ := nn_basis j hj (fun i => ⟨L.d i, hd i⟩) r0 (fun h => hr0' (congrArg Subtype.val h))
    (sK 0 CC ^ a) ht N h0 hadd (fun g ψ hψ => hsm g g.2 ψ hψ) fun ψ hψ i => by
      obtain ⟨g, hg, e⟩ := (hW ψ hψ).2 i
      exact ⟨⟨g, hg⟩, e⟩
  change LinearIndependent (LeafSeriesFractionField 0 CC) (Fin.cons L.dK x : Fin (m + 1) → Fin M.R → LeafSeriesFractionField 0 CC) at hli
  have hm : m = M.n := by
    refine nn_count j hj M.rk (fun k i => ⟨L.ρ k i, hρ k i⟩) L.W1 (mem_W1 L) hrk _ (fun k => ?_) hli
      fun z hz => ?_
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact dK_mem_W1 hOk
      · exact (hW _ (hx k)).1
    · obtain ⟨y, hy⟩ := hsp _ (hin (fun i => z i) (fun i => (z i).2) hz)
      rw [← Submodule.smul_mem_iff _ ht]
      have h1 := Submodule.span_mono (R := LeafSeriesFractionField 0 CC) (Set.singleton_subset_iff.2
        (Set.mem_range_self (f := (Fin.cons L.dK x : Fin (m + 1) → Fin M.R → LeafSeriesFractionField 0 CC)) 0)) hy
      have h2 : ∑ k, j (y k) • x k ∈ Submodule.span (LeafSeriesFractionField 0 CC)
          (Set.range (Fin.cons L.dK x : Fin (m + 1) → Fin M.R → LeafSeriesFractionField 0 CC)) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.succ, rfl⟩)
      have h3 := Submodule.add_mem _ h1 h2
      rw [sub_add_cancel] at h3
      exact h3
  subst hm
  refine ⟨x, hx, hli, fun ψ hψ => ?_⟩
  obtain ⟨y, hy⟩ := hsp ψ hψ
  exact ⟨fun k => y k, fun k => (y k).2, hy⟩

omit [IsAlgClosed CC] in
theorem exists_X_eq_sum_mul_d_of_torsion_atEveryPrime (hζ : IsPrimePowerTorsionPoint p ζ) (hT : M.Tan io β w) (hr0 : ∀ i, 0 < r i) : ∃ u : Fin M.R → PS 0 CC,
    (∀ j, u j ∈ HolomorphicFunctions β r) ∧ X 0 = ∑ j, u j * (M.lfF (shift p ζ) io β w).d j := by
  have := nn_charZero io
  have hr := fun i => (hr0 i).le
  have hlin := fun i => (hT.2.2 i).2.1
  let O : Subring (PS 0 CC) := holomorphicSubringOfExpAdd β r hr expSeries_mul_expSeries (tangentForm_add_atEveryPrime M hT)
  obtain ⟨k, c, hc⟩ := lfF_d_atEveryPrime M hT hζ
  have hpk : (p : CC) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hb : ∀ i a, β i ((p : ℤ_[p]) ^ k • a) = (p : CC) ^ k * β i a := fun i a => by
    rw [tan_smul_atEveryPrime M hT]; simp
  obtain ⟨u, hu, hs⟩ := X_mem_span (β := fun i a => (p : CC) ^ k * β i a) hT.1 (fun i a => by
      rw [hlin i a, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring) hr0
    ((linearIndependent_unique_iff (ι := Fin 1)).2 fun h0 => (hT.2.2 _).1 (funext fun a =>
      (mul_eq_zero.1 (congrFun h0 a)).resolve_left hpk)) M.δ M.δ_span 0
  have hu' : ∀ j, u j ∈ O := fun j => by
    obtain ⟨K, T, g, e, hg⟩ := hu j
    rw [e]
    refine O.sum_mem fun a ha => ?_
    simp only [← hb]
    exact ⟨K, HLe_ex (fun i => (p : ℤ_[p]) ^ k • a i) (hg a ha)⟩
  have hv : ∀ j, (C (c j) * ex fun i => β i (M.δ j)) ∈ O := fun j =>
    O.mul_mem ⟨_, HLe_C (tangentForm_zero_atEveryPrime M hT) _⟩ ⟨1, HLe_ex_one (β := β) fun _ => M.δ j⟩
  refine ⟨fun j => u j * ∑ i ∈ Finset.range (p ^ k), (C (c j) * ex fun i => β i (M.δ j)) ^ i,
    fun j => O.mul_mem (hu' j) (O.sum_mem fun i _ => O.pow_mem (hv j) i), ?_⟩
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hc j).2, mul_assoc, geom_sum_mul, mul_pow, ← map_pow, (hc j).1, map_one, one_mul, ← expSeries_nsmul]
  congr 3
  funext i
  simp

theorem exists_lattice_na_stable_mod_W0_atEveryPrime (hζ : IsPrimePowerTorsionPoint p ζ) (hL1 : M.L1) (hT : M.Tan io β w) (hG : Gen β r) :
    ∃ (a : ℕ) (N : Set (Fin M.R → LeafSeriesFractionField 0 CC)), nn_IsLat (M.lfF (shift p ζ) io β w) β r a N ∧
      ∀ ψ ∈ N, ∃ φ ∈ N, (M.lfF (shift p ζ) io β w).na ψ - φ ∈ (M.lfF (shift p ζ) io β w).W0 := by
  have := nn_charZero io
  have hr0 : ∀ i, 0 < r i := fun i => (hG i).1
  have hr := fun i => (hr0 i).le
  have hlin := fun i => (hT.2.2 i).2.1
  let O : Subring (PS 0 CC) := holomorphicSubringOfExpAdd β r hr expSeries_mul_expSeries (tangentForm_add_atEveryPrime M hT)
  obtain ⟨Ξ, S⟩ := Set_exists hT.1 hlin hr0
  obtain ⟨ι, _, χ, η, hχ, hη, hχη, hsep⟩ := LineFunctions.n2_chars S
  choose τ hτ using fun x => exists_characterTranslation S hG (χ x) (hχ x)
  have hX : (X 0 : PS 0 CC) ∈ O := ⟨_, HLe_X (tangentForm_zero_atEveryPrime M hT) hr 0⟩
  have hE : ∀ g ∈ O, WeightedEulerOperator w g ∈ O := fun g hg => seriesEuler_mem_Hl hT.1 hlin hr w hg
  obtain ⟨u, hu, hs⟩ := exists_X_eq_sum_mul_d_of_torsion_atEveryPrime M hζ hT hr0
  have hηζ := fun x => TransportRankOne.Res.torsionPoint_mul (hη x) hζ
  choose wt hwt using fun x => hL1 CC io β w hT (η x * ζ) (hηζ x)
  have hz : ∀ x g, g ∈ openDiscConvergentSubring p M.h → onL io β (shift p (η x * ζ) g) = τ x (onL io β (shift p ζ g)) := fun x g hg => by
    rw [Tr_onL S (hτ x) _ (hη x) (hχη x) _ (shift_H hζ hg), TransportRankOne.Res.shift_shift_eq_shift_mul (hη x) hζ hg]
  have hTH : ∀ i j, M.T i j ∈ openDiscConvergentSubring p M.h := fun i j ρ hρ => M.T_hol ρ hρ i j
  exact nn_lat_of (O := O) (fun _ => Iff.rfl) (leafCompatibility_lfF_shift_atEveryPrime M hT hζ)
    ⟨hT.2.1, hX, hE, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    (fun i j => onL_mem hT.1 hlin hr0 _ (shift_H hζ (hTH i j)))
    (fun i => onL_mem hT.1 hlin hr0 _ (shift_H hζ (zA_mem_H _)))
    (fun k i => onL_mem hT.1 hlin hr0 _ (shift_H hζ (zA_mem_H _))) u hu hs τ
    (fun x => ⟨hT.2.1, hX, hE, fun _ hf _ hg => characterTranslation_mul (hτ x) (tangentForm_add_atEveryPrime M hT) hf hg,
      fun b => Tr_restr (hτ x) (tangentForm_zero_atEveryPrime M hT) (Le_X_pow hr 0 b).1, fun _ hf => seriesEuler_translation_comm (hτ x) hr w hf⟩)
    (fun k g hg h => LineFunctions.exists_eq_X_pow_mul_of_vanishing S χ τ hτ hsep k hg h) (fun x => M.lfF (shift p (η x * ζ)) io β w)
    (fun x => leafCompatibility_lfF_shift_atEveryPrime M hT (hηζ x)) (fun _ => rfl)
    (fun x i j => hz x _ (hTH i j))
    (fun x i => hz x _ (zA_mem_H _)) (fun x k i => hz x _ (zA_mem_H _)) wt hwt

theorem latticeOnTorsionLine_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : S.LatticeOnTorsionLineAtEveryPrime p := by
  intro M CC _ _ _ _ io β w ζ L r hLf hζ hL1 hT hG
  obtain ⟨a, N, hN, hna⟩ := exists_lattice_na_stable_mod_W0_atEveryPrime M hζ hL1 hT hG
  rw [← hLf] at hN hna
  obtain ⟨x, hxN, hind, hspan⟩ := exists_free_basis_lattice_mod_W0_atEveryPrime M L hLf hζ hT hG a N hN
  obtain ⟨_, _, hW1, hin⟩ := hN
  have hv : ∀ k i, ∃ g ∈ HolomorphicFunctions β r, (sK 0 CC ^ a • x k) i = ik g := fun k => (hW1 _ (hxN k)).2
  choose v hvH hv using hv
  have hB : ∀ k, ∃ y : Fin M.n → PS 0 CC, (∀ l, y l ∈ HolomorphicFunctions β r) ∧
      L.na (x k) - ∑ l, (ik (y l) : LeafSeriesFractionField 0 CC) • x l ∈ L.W0 := by
    intro k
    obtain ⟨φ, hφ, hφ0⟩ := hna _ (hxN k)
    obtain ⟨y, hy, hy0⟩ := hspan φ hφ
    refine ⟨y, hy, ?_⟩
    have := L.W0.add_mem hφ0 hy0
    simpa [sub_add_sub_cancel] using this
  choose B hBH hB0 using hB
  refine ⟨a, v, fun k l => B l k, x, fun k i => ⟨hvH k i, ?_⟩, fun k l => hBH l k, fun k => (hW1 _ (hxN k)).1,
    hind, hB0, ?_⟩
  · have := hv k i
    simpa [Pi.smul_apply, smul_eq_mul] using this
  · intro ψ hψ hψ1
    exact hspan _ (hin ψ hψ hψ1)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices

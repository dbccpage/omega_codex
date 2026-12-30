import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem centralizer_subset_of_maxCyc {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (pr : ProP p F) {D : Subgroup F} (cl : IsClosed (D : Set F))
    {g n} {α β : Fin g → D} {z : Fin n → D} (ms : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p α β z) (y : D) (mx : MaxCyc y.1) {d} (m : d ∈ Cyc y.1) (d1 : d ≠ 1) : d ∈ D ∧ ¬ IsOfFinOrder d ∧ ∀ f ∈ D, Commute f d → f ∈ Cyc y.1 := by
  obtain ⟨_, q⟩ := compactSpace_and_proP_subgroup pr cl
  obtain ⟨dD, m'⟩ := exists_subtype_mem_cyc pr cl m
  have up : ∀ a b : D, a ∈ Cyc b → a.1 ∈ Cyc b.1 := fun a b => M.b0_map D.subtype continuous_subtype_val
  have my : MaxCyc y := ⟨fun z => mx.1 (congrArg Subtype.val z), fun z l => M.b0_min (exists_subtype_mem_cyc pr cl (mx.2 _ (M.b0_min (up _ _ (l (M.b0_self _)))) (M.b0_self _))).2⟩
  refine ⟨dD, fun o => ?_, fun f fD h => up ⟨f, fD⟩ _ (as_norm q ms my ((max_uniq q ms my (UniformWeights₂.maxCyc_conj_of_maxCyc _ my) (fun z => d1 (congrArg Subtype.val z)) m'
    (M.mem_cyc_conj_iff₅.2 (by rwa [show _ * _ * _ = (⟨d, dD⟩ : D) from Subtype.ext ((mul_assoc ..).trans (inv_mul_eq_iff_eq_mul.2 h.eq.symm))]))).le (M.b0_self _)))⟩
  obtain ⟨j, j0, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  obtain ⟨a, ε, e1, e2, e3⟩ := exists_padicPower_of_mem_cyc q m'
  have : j • a = 0 := padicPower_exponent_injective q ms my.1 ⟨ε, e1, e2, by rw [ofAdd_nsmul, map_pow, e3]; exact Subtype.ext o⟩ ⟨ε, e1, e2, map_one ε⟩
  obtain rfl := (smul_eq_zero.1 this).resolve_left j0.ne'
  exact d1 (congrArg Subtype.val (e3.symm.trans (map_one ε)))
theorem graph_centralizer_statement_holds : GraphCentralizerStatement := by
  intro p hp F _ _ _ _ _ _ k n g G x p2 pr hG hR
  have cl := fun v => (hG.1.1 v).1
  have ms := fun v => (hG.1.1 v).2.1
  refine ⟨fun v f m h => ?_, fun e d m d1 => ?_⟩
  · obtain ⟨_, q⟩ := compactSpace_and_proP_subgroup pr (cl v)
    exact congrArg Subtype.val (as_center p2 q (ms v) (c := ⟨f, m⟩) fun s => Subtype.ext (h s s.2).symm)
  obtain ⟨dD, a, b⟩ := centralizer_subset_of_maxCyc pr (cl _) (ms (G.vt e)) ⟨G.c e, G.hy _⟩ (hG.2.1.1 e).1 m d1
  have r := fun f (h : Commute f d) => hR.2.1 e (G.vt e) f d d1 m (by rwa [mul_assoc, ← h.eq, inv_mul_cancel_left])
  refine ⟨a, fun f h => b f ((r f h).elim (·.2) fun a => (r _ (h.mul_left h)).elim (fun b => ?_) fun b => (mul_mem_cancel_left a.2).1 (by rw [mul_assoc]; exact b.2)) h⟩
  obtain ⟨w, t⟩ := exists_padicPower pr f 1
  obtain ⟨u, o⟩ : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 p2))
  have := padicPower_add₂ (padicPower_one_self t) (padicPower_one_self t)
  rw [show 1 + 1 = u.1 by rw [o]; norm_num] at this
  exact (exists_subtype_mem_cyc pr (cl _) (y := ⟨_, b.2⟩) ((cyc_eq_of_padicPower_unit this).ge (M.b0_self f))).1
end ProPGrothendieck.SO.SurfaceGraphMultiplier

import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.FiniteImageExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.ConstantFieldCardinality

noncomputable section
open Classical Filter Topology
namespace PadicSections.G
open HE HR FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory BoundedFunctionalLimit FiniteImageExtension

theorem du_of_e1_of_d1_of_d2 (hE : ProductFormulaTraceTheory.E1) (h1 : ProductFormulaTraceTheory.D1) (h2 : ProductFormulaTraceTheory.D2) : ProductFormulaTraceTheory.LFunctionDuality := by
  intro l p _ ka K _ _ _ hb H Z d f B B' Bv Bv' Y Yv hH hZ hf hB hv hY
  obtain ⟨e1, e2⟩ := hE l p ka K hb H hH
  have e3 : ∀ s ≠ ⊤, fr p H s ∈ H ∧ 1 ≤ dg p H s := fun s hs => ⟨(e2 s hs).1, (e2 s hs).2.1.1⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  obtain ⟨U, hU, ha⟩ := app (G := H) ⟨⟨fun a => f a, hf.1.1⟩, fun a b => hf.1.2 _ a.2 _ b.2⟩ hf.2.1.domRestrict
  have hS : {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ below o.out ∈ Z}.Finite :=
    (hZ.biUnion fun V _ => ConstantFieldCardinality.fin H hH V).subset fun o ho => Set.mem_biUnion ho.2 rfl
  choose! w w1 w2 using fun s k => h2 l p ka K hb H U s k hH
  rw [key hb.1.ne_zero hS e3 hf.1 hB hv hY _ fun s hs k hk => w2 s k hs hk d f _ _
    ⟨hf.1, hf.2.1, hf.2.2.1, fun g _ ⟨s, hs, _⟩ => (hs.2 trivial).elim⟩ hU (hY s hs).1 (hY s hs).2]
  intro n hn
  have hq : ‖(p : PadicAlgClosure₃ l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgClosure₃ l)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out hb.1).2 hb.2.1
  refine BoundedFunctionalLimit.lim (H := H) (T := fun N y => sn p H Z y (N.factorial - n) -
      (((p : PadicAlgClosure₃ l) ^ n)⁻¹ * sn p H Z (fun g => y g⁻¹) n + ∑ o ∈ hS.toFinset, if dg p H o.out ∣ n then
        (dg p H o.out : PadicAlgClosure₃ l) * (w o.out (n / dg p H o.out)).sum fun g c => (c : PadicAlgClosure₃ l) * y g else 0))
    (y := fun g => (f g).trace) ?_ fun e he => ?_
  · filter_upwards [eventually_gt_atTop n] with N hN
    refine (frobenius_sum_functional_property e1 (fun s hs => (e3 s hs).1) (by have := N.self_le_factorial; omega)).sub
      (((frobenius_sum_functional_property e1 (fun s hs => (e3 s hs).1) hn).inv.mul (by simp [hq])).add (Nice.sum _ fun o ho => ?_))
    have h3 := (hS.mem_toFinset.1 ho).1
    split_ifs with h
    · exact (nw _ (w1 _ _ h3 (Nat.div_pos (Nat.le_of_dvd hn h) (e3 _ h3).2))).mul (IsUltrametricDist.norm_natCast_le_one _ _)
    · exact Nice.zero
  · obtain ⟨m, k, τ, c, N, a1, a2, a3⟩ := ha e he
    choose r r1 r2 r3 using fun i => FiniteImageExtension.ext (Z := Z) hH (τ i) N (a2 i).1 (a2 i).2.1
      fun g hg => a1 g (hf.2.2.2 _ g.2 hg)
    refine ⟨m, c, fun i g => (r i g).trace, fun i => ?_, fun g hg => by have := a3 ⟨g, hg⟩; simp only [← r1] at this; exact this⟩
    choose! X Xv x1 x2 _ using fun s hs => duality_three_holds l p ka K hb H s _ (r i) hH hs (r3 i)
    obtain ⟨A, A', Av, Av', b1, b2, b3⟩ := h1 l p ka K hb H Z _ (r i) X Xv hH hZ (r2 i) fun s hs => ⟨x1 s hs, x2 s hs⟩
    exact (key hb.1.ne_zero hS e3 (r2 i).1 b1 b2 (fun s hs => ⟨x1 s hs, x2 s hs⟩) _ fun s hs k hk => w2 s k hs hk _ (r i) _ _
      (r3 i) (fun g hg => by rw [r1]; exact (a2 i).2.2 g hg) (x1 s hs) (x2 s hs)).1 b3 n hn

theorem dualClassImplicationOfDuality_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DualClassImplicationOfDuality := fun _ hE _ h1 h2 => du_of_e1_of_d1_of_d2 hE h1 h2

end PadicSections.G

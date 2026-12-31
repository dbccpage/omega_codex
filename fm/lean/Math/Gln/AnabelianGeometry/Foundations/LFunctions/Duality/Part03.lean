import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Roots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TopologicallyUnipotent
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExistsOver
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DualityPart03
open HE HR LocalFrobenius Corestriction₂ CocycleTracePart01 MultisetOfRthRoots
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {d n c : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {s : ClosureValuationSubring K}
def mt (T : Sys C l S) : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) T.d := fun g => if h : g ∈ ConstantExtensionFixingSubgroup C T.c then (T.ρ ⟨g, h⟩).val else 0
theorem systemMatrix_coe (T : Sys C l S) (g : ConstantExtensionFixingSubgroup C T.c) : mt T g = (T.ρ g).val := dif_pos g.2
theorem isEllAdicRepUnramifiedOff_systemMatrix (T : Sys C l S) : IsEllAdicRepUnramifiedOff (ConstantExtensionFixingSubgroup C T.c) S (mt T) := by
  refine ⟨⟨(systemMatrix_coe T 1).trans (by simp), fun a ha b hb => (systemMatrix_coe T (⟨a, ha⟩ * ⟨b, hb⟩)).trans (by rw [map_mul]; simp [mt, ha, hb])⟩, continuousOn_iff_continuous_domRestrict.2 ?_,
    T.fin.imp fun E a => ⟨a.1, fun g hg => by rw [systemMatrix_coe T ⟨g, hg⟩]; exact a.2 _⟩, fun g hg ⟨s, a, b⟩ => by rw [systemMatrix_coe T ⟨g, hg⟩, T.unr s a.1 a.2 _ b]; rfl⟩
  exact (continuous_matrix T.cont).congr fun g => (systemMatrix_coe T g).symm
theorem liesOver_act_frobenius {σ : GK K} {b : ℕ} (hσ : IsFrobeniusPowerOnConstants C.p σ (C.f * b)) {s z} (hs : ValuationLiesOverPoint C s z) : ValuationLiesOverPoint C (act σ s) (th C b z) := by
  refine ⟨FrobeniusConjugation₂.act_ne_top _ s hs.1, fun i => ?_⟩
  obtain ⟨⟨n, a, b'⟩, h2⟩ := hs.2 i
  refine ⟨⟨n, a, by rw [th, pow_right_comm, b']⟩, ?_⟩
  rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂, th, ← hσ _ ⟨n, a, b'⟩, map_sub, AlgEquiv.commutes]
  simpa [AlgEquiv.aut_inv] using h2
theorem exists_liesOver₃ (h : IsAdmissibleCurveCoordinates C ka S) (hB : IsFunctionFieldCharPrimeToEll l C.p ka K) (hs : s ≠ ⊤) (hb : below s ∉ S) : ∃ z, ValuationLiesOverPoint C s z := by
  choose z a b using fun i => near hB hs (x := algebraMap K _ (C.t i)) ((h.2.2.2.2.2.1 _ hb).1 i)
  exact ⟨z, hs, fun i => ⟨a i, b i⟩⟩
theorem y0 {p : ℕ} {H : Subgroup (GK K)} {Y} (h : IsInertiaInvariantRoots p H f s Y) : Y.card = 0 ↔ ∀ v, (∀ g ∈ H, InertAt g s → (f g).mulVec v = v) → v = 0 := by
  obtain ⟨k, b, A, hb, hv, -, rfl⟩ := h
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  constructor
  · rintro rfl v h
    obtain ⟨w, rfl⟩ := (hv v).2 h
    rw [Subsingleton.elim w 0, mulVec_zero]
  · intro h
    by_contra e
    have := hb ((h _ ((hv _).1 ⟨1, rfl⟩)).trans (mulVec_zero b).symm)
    exact one_ne_zero (congrFun this ⟨0, Nat.pos_of_ne_zero e⟩)
theorem isEllAdicRepUnramifiedOff_dual {H : Subgroup (GK K)} (h : IsEllAdicRepUnramifiedOff H S f) : IsEllAdicRepUnramifiedOff H S (du f) :=
  ⟨⟨dualRep_map_one h.1, fun _ a _ b => dualRep_map_mul₂ h.1 a b⟩, dualRep_continuousOn h, h.2.2.1.imp fun _ a => ⟨a.1, fun _ hg _ _ => a.2 _ (H.inv_mem hg) _ _⟩, fun _ hg hi => dualRep_eq_one_of_inertiaOff h hg hi⟩
theorem uq (hB : IsFunctionFieldCharPrimeToEll l C.p ka K) {z z'} (a : ValuationLiesOverPoint C s z) (b : ValuationLiesOverPoint C s z') : z = z' := funext fun i => by
  have := chp hB
  have := Fact.mk hB.1
  obtain ⟨⟨m, m1, m2⟩, a⟩ := a.2 i
  obtain ⟨⟨k, k1, k2⟩, b⟩ := b.2 i
  have e : (z i - z' i) ^ C.p ^ (m * k) = z i - z' i := by rw [sub_pow_char_pow, pow_pow_mul_eq_self_of_fixed₄ m2, mul_comm, pow_pow_mul_eq_self_of_fixed₄ k2]
  have v : s.valuation (z i - z' i) < 1 := by
    have := Valuation.map_sub_lt _ b a
    rwa [sub_sub_sub_cancel_left] at this
  by_contra h
  have := pow_lt_self_of_lt_one₀ ((Valuation.pos_iff _).2 (sub_ne_zero.2 h)) v (Nat.one_lt_pow (Nat.mul_pos m1 k1).ne' hB.1.one_lt)
  rw [← map_pow, e] at this
  exact lt_irrefl _ this
variable [Fact C.p.Prime]
theorem exF (h : IsAdmissibleCurveCoordinates C ka S) : ∃ F : GK K, IsFrobeniusPowerOnConstants C.p F C.f := by
  obtain ⟨i1, i2, hf⟩ := DegreeCharacterDensity.chr h
  have := h.2.2.1
  obtain ⟨g, hg⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet C.p h.1 ka K h.2.2.2.1
  refine ⟨g, fun x ⟨M, hM, hx⟩ => ?_⟩
  rw [hg x ⟨M, hM, by rw [h.2.1, ← pow_mul, mul_comm]; exact pow_pow_mul_eq_self_of_fixed₄ hx _⟩, h.2.1]
theorem ex_g (h : IsAdmissibleCurveCoordinates C ka S) (hc : 1 ≤ c) (hn : 1 ≤ n) (hd : c ∣ n) {z} (hz : z ∈ RationalChartPoints C S n) : ∃ (s : _) (g : ConstantExtensionFixingSubgroup C c), ValuationLiesOverPoint C s z ∧ Fr C.p g.1 s (C.f * n) := by
  obtain ⟨s, g, hs, hg⟩ := DegreeCharacterDensity.ex_fr h hn hz
  exact ⟨s, ⟨g, (DegreeCharacterDensity.fr_mem h hc hg).2 (Nat.mul_dvd_mul_left _ hd)⟩, hs, hg⟩
theorem auxiliaryFact (h : IsAdmissibleCurveCoordinates C ka S) (hB : IsFunctionFieldCharPrimeToEll l C.p ka K) (hc : 1 ≤ c) : ∃ F, IsConstantsFrobeniusLift C.p (ConstantExtensionFixingSubgroup C c) (C.f * c) F := by
  obtain ⟨r, F, hF⟩ := cs hB (DegreeCharacterDensity.gc_open h hc)
  obtain ⟨i1, i2, hf⟩ := DegreeCharacterDensity.chr h
  have ha := Nat.mul_pos hf hc
  obtain ⟨Φ, hΦ⟩ := exF h
  have a := actsAsFrobeniusPow_pow_mul hΦ c
  have e1 := hF.2.2.1 _ (DegreeCharacterDensity.mem_gc.2 fun x hx => (a x ⟨_, ha, hx⟩).trans hx) _ a
  have b := hF.2.2.2.2.1 1
  rw [pow_one, mul_one] at b
  have := (AutomorphismDegreeMod.autDegreeMod_eq_ofAdd C.p ha F _ fun x hx => b x ⟨_, ha, hx⟩).symm.trans (AutomorphismDegreeMod.autDegreeMod_eq_ofAdd C.p ha F 0 (by simpa using DegreeCharacterDensity.mem_gc.1 hF.2.2.2.1))
  exact ⟨F, Nat.dvd_antisymm e1 ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using this)) ▸ hF⟩
theorem van (h1 : E1) (h : IsAdmissibleCurveCoordinates C ka S) (hB : IsFunctionFieldCharPrimeToEll l C.p ka K) (hc : 1 ≤ c) (hR : IsEllAdicRepUnramifiedOff (ConstantExtensionFixingSubgroup C c) S f) (hn : 1 ≤ n) (e : ¬ C.f * c ∣ n) :
    sn C.p (ConstantExtensionFixingSubgroup C c) S (fun g => (f g).trace) n = 0 := by
  obtain ⟨F, hF⟩ := auxiliaryFact h hB hc
  rw [(main h1 hB (DegreeCharacterDensity.gc_open h hc) hR hn hF).2]
  have : ∀ s, ¬ HasFrobeniusDegreeOff C.p (ConstantExtensionFixingSubgroup C c) S n s := fun s ⟨_, a, ha, k⟩ => e ((DegreeCharacterDensity.fr_mem h hc k).1 ha)
  simp [this]
theorem cnt (h1 : E1) (h : IsAdmissibleCurveCoordinates C ka S) (hB : IsFunctionFieldCharPrimeToEll l C.p ka K) (hc : 1 ≤ c) (hR : IsEllAdicRepUnramifiedOff (ConstantExtensionFixingSubgroup C c) S f) (hn : 1 ≤ n) (e : c ∣ n) (t : ClosureCoordinateTuple C → PadicAlgClosure₃ l)
    (ht : ∀ z ∈ RationalChartPoints C S n, ∀ s (g : ConstantExtensionFixingSubgroup C c), ValuationLiesOverPoint C s z → Fr C.p g.1 s (C.f * n) → t z = (f g.1⁻¹).trace) :
    sn C.p (ConstantExtensionFixingSubgroup C c) S (fun g => (f g).trace) (C.f * n) = (C.f * c : ℕ) * ∑ᶠ z ∈ RationalChartPoints C S n, t z := by
  obtain ⟨F, hF⟩ := auxiliaryFact h hB hc
  rw [(main h1 hB (DegreeCharacterDensity.gc_open h hc) hR (Nat.mul_pos (DegreeCharacterDensity.chr h).2.2 hn) hF).2]
  congr 1
  have ov : ∀ s, HasFrobeniusDegreeOff C.p (ConstantExtensionFixingSubgroup C c) S (C.f * n) s → ValuationLiesOverPoint C s (epsilon (ValuationLiesOverPoint C s)) := fun s k => epsilon_spec (exists_liesOver₃ h hB k.1.1 k.1.2)
  have xq : ∀ s, HasFrobeniusDegreeOff C.p (ConstantExtensionFixingSubgroup C c) S (C.f * n) s → epsilon (ValuationLiesOverPoint C s) ∈ RationalChartPoints C S n := fun s k => by
    refine ⟨⟨s, ov s k, k.1.2⟩, fun i => ?_⟩
    obtain ⟨a, -, ha⟩ := k.2
    have := liesOver_act_frobenius (actsAsFrobeniusPow_of_valuation_sub_lt_one hB ha.2.2) (ov s k)
    rw [act_iff.2 ha.2.1] at this
    exact congrFun (uq hB this (ov s k)) i
  refine finsum_mem_eq_of_bijOn (s := {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ C.p (ConstantExtensionFixingSubgroup C c)) | HasFrobeniusDegreeOff C.p (ConstantExtensionFixingSubgroup C c) S (C.f * n) o.out}) (fun o => epsilon (ValuationLiesOverPoint C o.out))
    ⟨fun o k => xq _ k, fun o k o' k' q => ?_, fun z hz => ?_⟩ fun o k => ?_
  · obtain ⟨g, hg, q⟩ := h.2.2.2.2.2.2 _ _ _ (ov _ k) (by rw [show epsilon (ValuationLiesOverPoint C o.out) = epsilon (ValuationLiesOverPoint C o'.out) from q]; exact ov _ k')
    exact (Quot.out_eq o).symm.trans ((mk_eq o').2 ⟨g, mem_ge.2 ⟨DegreeCharacterDensity.mem_gc.2 fun x hx => hg.2 x ⟨_, hF.1, hx⟩, hg.2⟩, q⟩)
  · obtain ⟨s, g, hs, hg⟩ := ex_g h hc hn e hz
    obtain ⟨b, hb, q⟩ := (mk_eq (s := s) (mk (GeometricGaloisSubgroup₇ C.p (ConstantExtensionFixingSubgroup C c)) s)).1 rfl
    have k := (hasFrobeniusDegreeOff_act hB hR b hb.1 s ⟨⟨hs.1, DegreeCharacterDensity.off h hz hs⟩, g, g.2, hg⟩).1
    have := liesOver_act_frobenius (b := 0) (actsAsFrobeniusPow_zero_of_mem_geometric hb) hs
    rw [q] at k this
    exact ⟨_, k, (uq hB (ov _ k) this).trans (by ext i; simp [th])⟩
  · obtain ⟨a, ha, k'⟩ := k.2
    rw [localTrace_eq_trace_frobenius_inv hB hR k.1 ha k', ht _ (xq _ k) _ ⟨a, ha⟩ (ov _ k) k']
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.hdOf2_of_f0 : F0 → DualityImplicationReduction := by
  intro _ hX h3 h1 hT hD _ l _ ka K _ _ _ C S R R' h hl _ hev hinv
  have := Fact.mk h.1
  have hf := (DegreeCharacterDensity.chr h).2.2
  have hB : IsFunctionFieldCharPrimeToEll l C.p ka K := ⟨h.1, hl, h.2.2.1, (DegreeCharacterDensity.chr h).1, h.2.2.2.1⟩
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨sq, hsq⟩ := IsAlgClosed.exists_pow_nat_eq ((C.p ^ C.f : ℕ) : PadicAlgClosure₃ l) two_pos
  obtain ⟨V, hV⟩ := (hX l ka K C S (IsAlgClosed.lift (R := ℚ) (S := HR.Qb) (M := PadicAlgClosure₃ l)).toRingHom sq h hl hsq).1
  obtain ⟨s, hs⟩ := ValuationSubringExistsOver.exists_over (Y := Cl K) V.1
  have s0 : s ≠ ⊤ := fun e => V.2.2 (by rw [← hs, e]; rfl)
  have s1 : below s ∈ S := by rw [below, hs]; exact hV
  have hH : IsOpenGaloisSubgroup₂ (ConstantExtensionFixingSubgroup C R.c) := DegreeCharacterDensity.gc_open h R.hc
  have hR := isEllAdicRepUnramifiedOff_systemMatrix R
  have hS := h.2.2.2.2.1
  set f := mt R
  have hU : IsEllAdicRepUnramifiedOff (ConstantExtensionFixingSubgroup C R.c) Set.univ f := ⟨hR.1, hR.2.1, hR.2.2.1, fun g hg k => hR.2.2.2 g hg (iz_subset_iz_of_subset (Set.subset_univ _) k)⟩
  choose! Y Yv y1 y2 y3 _ using fun s hs => h3 l C.p ka K hB _ s _ f hH hs hU
  have z1 : ∀ s ≠ ⊤, below s ∈ S → (Y s).card = 0 := fun s a b => (y0 (y1 s a)).2 fun v hv => hinv s a b v fun g k => by
    rw [← systemMatrix_coe]; exact hv g g.2 k
  have z2 : ∀ s ≠ ⊤, below s ∈ S → (Yv s).card = 0 := fun s a b => y3 s a ▸ z1 s a b
  obtain ⟨B, B', r1, b1⟩ := hT l C.p ka K hB _ S _ f hH hS ⟨_, hV, V.2.2⟩ hR
  obtain ⟨Bv, Bv', r2, b2⟩ := hT l C.p ka K hB _ S _ (du f) hH hS ⟨_, hV, V.2.2⟩ (isEllAdicRepUnramifiedOff_dual hR)
  obtain rfl := (b1 fun v hv => (y0 (y2 s s0)).1 (z2 s s0 s1) v fun g hg k => by
    rw [du, mulVec_transpose]; exact hv _ (mem_ge.1 (inv_mem (ge_in hB s0 k hg)))).1
  obtain rfl := (b2 fun v hv => (y0 (y1 s s0)).1 (z1 s s0 s1) v fun g hg k => by
    have := hv _ (mem_ge.1 (inv_mem (ge_in hB s0 k hg)))
    rwa [du, vecMul_transpose, inv_inv] at this).1
  have e := hD l C.p ka K hB _ S _ f _ _ _ _ Y Yv hH hS hR r1 r2 fun s a => ⟨y1 s a, y2 s a⟩
  have l1 : ∀ W : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l), (∀ s ≠ ⊤, below s ∈ S → (W s).card = 0) → lc C.p (ConstantExtensionFixingSubgroup C R.c) S W = 1 := fun W k =>
    finprod_eq_one_of_forall_eq_one fun o => finprod_eq_if.trans (ite_eq_right_iff.2 fun a => by simp [Multiset.card_eq_zero.1 (k _ a.1 a.2), pp])
  rw [l1 _ z1, l1 _ fun s a b => by rw [Multiset.card_map, z2 s a b], Multiset.map_zero, mul_one, mul_one] at e
  replace e := mul_right_cancel₀ (reciprocalPoly_ne_zero (by simp)) e
  have p0 : (C.p : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne_zero
  have n1 : 0 ∉ B := fun k => by simpa using r1.1 0 (by simpa using k)
  have n2 : 0 ∉ Bv := fun k => by simpa using r2.1 0 (by simpa using k)
  have n3 : 0 ∉ Bv.map ((C.p : PadicAlgClosure₃ l) / ·) := by simpa [p0] using n2
  have e' : Bv = B.map ((C.p : PadicAlgClosure₃ l) / ·) := by
    rw [le_antisymm (le_of_reciprocalPoly_dvd n1 n3 e.dvd) (le_of_reciprocalPoly_dvd n3 n1 e.symm.dvd), Multiset.map_map]
    simp [div_div_cancel₀ p0]
  have hr := Nat.mul_pos hf R.hc
  have r0 : ((C.f * R.c : ℕ) : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  obtain ⟨A, hA, rfl⟩ := back hr n1 fun n k => by
    have n0 : 1 ≤ n := Nat.pos_of_ne_zero fun q => k (q ▸ dvd_zero _)
    simpa [van h1 h hB R.hc hR n0 k, psm] using r1.2 n n0
  rw [← rootMultiset_map_div hr hA p0] at e'
  subst e'
  refine ⟨A, hA, fun n hn hd => ⟨mul_left_cancel₀ r0 ?_, mul_left_cancel₀ r0 ?_⟩⟩
  · rw [← cnt h1 h hB R.hc hR hn hd _ fun z hz s g a b => ?_, r1.2 _ (Nat.mul_pos hf hn), powerSum_rootMultiset hr hA, if_pos (Nat.mul_dvd_mul_left _ hd), Nat.mul_div_mul_left _ _ hf]
    · simp [psm]
    · rw [Sys.tr, DegreeCharacterDensity.ev_eq h R hz a g b, ← trace_eq_sum_roots_charpoly, ← systemMatrix_coe]; rfl
  · rw [← cnt h1 h hB R.hc (isEllAdicRepUnramifiedOff_dual hR) hn hd _ fun z hz s g a b => ?_, r2.2 _ (Nat.mul_pos hf hn), powerSum_rootMultiset hr (by simpa [p0] using hA), if_pos (Nat.mul_dvd_mul_left _ hd), Nat.mul_div_mul_left _ _ hf]
    · simp [psm, pow_mul]
    · rw [Sys.tr, hev n z hz, DegreeCharacterDensity.ev_eq h R hz a g b, ← TopologicallyUnipotent.roots_inv _ (Units.isUnit _), ← trace_eq_sum_roots_charpoly, ← coe_units_inv, map_inv, inv_inv,
        du, inv_inv, trace_transpose, ← systemMatrix_coe]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DualityPart03

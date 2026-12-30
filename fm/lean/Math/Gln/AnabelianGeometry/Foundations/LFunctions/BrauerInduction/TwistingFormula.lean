import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.FiniteQuotientRepresentations
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.DivisorPushforward
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TwistingFormula
open HE HR
open InductionInGroup BrauerInductionTensorProduct InductiveInvariant FiniteQuotientRepresentations LocalFrobenius ProductOverDivisor EulerProducts₂ DivisorPushforward₃
variable {K R : Type} [Field K] [CommRing R] {p : ℕ} {H H' N : Subgroup (GK K)} {Z S Rr : ValuationSubringSet K} {d d' : ℕ} {J J' : Set (GK K)}
  {f : MatrixValuedFunction (GK K) R d} {l : ℕ} [Fact l.Prime]
theorem kr (hf : IsMultiplicativeOn₄ H f) : ∃ N : Subgroup (GK K), (N : Set (GK K)) = {g | g ∈ H ∧ f g = 1} ∧ (N.subgroupOf H).Normal := by
  let φ : H →* Matrix (Fin d) (Fin d) R := ⟨⟨fun g => f g, hf.1⟩, fun a b => hf.2 _ a.2 _ b.2⟩
  refine ⟨φ.ker.map H.subtype, ?_, ?_⟩
  · ext g
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩⟩
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]; infer_instance
theorem ker (hf : IsOpenKernelRepresentation H J f) : ∃ N : Subgroup (GK K), IsOpenGaloisSubgroup₂ N ∧ N ≤ H ∧ (N.subgroupOf H).Normal ∧ IsRepresentationTrivialOn N H f ∧ ∀ g ∈ H, f g = 1 → g ∈ N := by
  obtain ⟨N, e, h⟩ := kr hf.1
  have e' : ∀ g, g ∈ N ↔ g ∈ H ∧ f g = 1 := fun g => Set.ext_iff.1 e g
  exact ⟨N, by rw [IsOpenGaloisSubgroup₂, e]; exact hf.2.1, fun g h => ((e' g).1 h).1, h, ⟨hf.1, fun g h => ((e' g).1 h).2⟩, fun g a b => (e' g).2 ⟨a, b⟩⟩
theorem isOpenKernelRepresentation_of_trivial_on (hf : IsRepresentationTrivialOn N H f) (hl : N ≤ H) (h : IsOpenGaloisSubgroup₂ N) (hJ : ∀ g ∈ H, g ∈ J → g ∈ N) : IsOpenKernelRepresentation H J f := by
  obtain ⟨M, e, -⟩ := kr hf.1
  refine ⟨hf.1, ?_, fun g a b => hf.2 g (hJ g a b)⟩
  rw [← e]
  exact op_le h fun g hg => (Set.ext_iff.1 e g).2 ⟨hl hg, hf.2 g hg⟩
theorem isOpenKernelRepresentation_mono (hf : IsOpenKernelRepresentation H J f) (h : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hJ : J' ⊆ J) : IsOpenKernelRepresentation H' J' f := by
  refine ⟨isMultiplicativeOn_of_le hf.1 hl, ?_, fun g a b => hf.2.2 g (hl a) (hJ b)⟩
  convert IsOpen.inter h hf.2.1 using 1
  ext g; exact ⟨fun a => ⟨a.1, hl a.1, a.2⟩, fun a => ⟨a.1, a.2.2⟩⟩
theorem rf_sc_up_of_rf [Algebra (PadicAlgClosureIntegers₅ l) R] {χ : GK K → PadicAlgClosureIntegers₅ l} (h : IsOpenKernelRepresentation H J (o1 χ)) (hf : IsOpenKernelRepresentation H J f) : IsOpenKernelRepresentation H J (sc (up R χ) f) := by
  obtain ⟨N, a1, a2, -, a3, a4⟩ := ker h
  obtain ⟨M, b1, -, -, b3, b4⟩ := ker hf
  exact isOpenKernelRepresentation_of_trivial_on (N := N ⊓ M) (rn_sc h.1 hf.1 fun g hg => ⟨o1_one.1 (a3.2 g hg.1), b3.2 g hg.2⟩) (inf_le_left.trans a2)
    (IsOpen.inter a1 b1) fun g a b => ⟨a4 g a (h.2.2 g a b), b4 g a (hf.2.2 g a b)⟩
theorem isOpenKernelRepresentation_mul {χ χ' : GK K → PadicAlgClosureIntegers₅ l} (h : IsOpenKernelRepresentation H J (o1 χ)) (h' : IsOpenKernelRepresentation H J (o1 χ')) : IsOpenKernelRepresentation H J (o1 (χ * χ')) := by
  convert rf_sc_up_of_rf h h' using 1
  funext g; ext i j : 1
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
theorem rf_o1_one (h : IsOpenGaloisSubgroup₂ H) : IsOpenKernelRepresentation H J (o1 (1 : GK K → R)) := isOpenKernelRepresentation_of_trivial_on ⟨hm_o1_one H, fun _ _ => o1_one.2 rfl⟩ le_rfl h fun _ a _ => a
theorem ord {χ : GK K → R} (h : IsOpenKernelRepresentation H J (o1 χ)) : ∃ a ≠ 0, ∀ g ∈ H, χ g ^ a = 1 := by
  obtain ⟨N, a1, -, _, a3, -⟩ := ker h
  have := fi a1
  obtain ⟨φ, hφ⟩ := hom h.1
  refine ⟨(N.subgroupOf H).index, Subgroup.FiniteIndex.index_ne_zero, fun g hg => ?_⟩
  have e : χ g = φ ⟨g, hg⟩ := by rw [hφ, Matrix.det_fin_one]; rfl
  rw [e, ← Units.val_pow_eq_pow_val, ← map_pow, hφ, a3.2 _ (Subgroup.mem_subgroupOf.1 ((N.subgroupOf H).pow_index_mem _)), Matrix.det_one]
theorem iz_antitone (h : S ⊆ Z) : InertiaOff₂ Z ⊆ InertiaOff₂ S := fun _ ⟨s, a, b⟩ => ⟨s, ⟨a.1, fun c => a.2 (h c)⟩, b⟩
theorem wildInertiaOver_subset_inertiaOff (h : Disjoint Rr S) : WildInertiaOver p Rr ⊆ InertiaOff₂ S := fun _ ⟨⟨s, a, b, c⟩, _⟩ => ⟨s, ⟨a, Set.disjoint_left.1 h b⟩, c⟩
theorem sc_sc [Algebra (PadicAlgClosureIntegers₅ l) R] (a b : GK K → PadicAlgClosureIntegers₅ l) : sc (up R (a * b)) f = sc (up R a) (sc (up R b) f) := by
  funext g; simp [sc, up, mul_smul]
theorem sc_one [Algebra (PadicAlgClosureIntegers₅ l) R] : sc (up R (1 : GK K → PadicAlgClosureIntegers₅ l)) f = f := by
  funext g; simp [sc, up]
variable (E : LocalFrobeniusFacts p K)
include E
theorem divisorCondition {c₀ χ : GK K → PadicAlgClosureIntegers₅ l} {D : ClosureValuationSubring K → ℤ} {a : CharacterExponentFunction l K} (hF : WildCharacterFrame p Rr S J c₀ D) (hT : IsTamelyMultiplicativeExponent p Rr a) (h : IsOpenGaloisSubgroup₂ H) (hχ : IsOpenKernelRepresentation H ∅ (o1 χ)) (e : ℤ) :
    IsInvariantDivisorOff H S fun s => e * (ee H s * D s + a H χ s) := by
  have hD := isInvariantDivisorOff_of_le E (H := ⊤) isOpen_univ h le_top hF.fin.2.2.2.2.2
  have ha := hT H χ h hχ
  have o : ∀ s, e * (ee H s * D s + a H χ s) ≠ 0 → D s ≠ 0 ∨ a H χ s ≠ 0 := fun s hs => by
    by_contra h0; push Not at h0; simp [h0] at hs
  refine ⟨fun g hg s => ?_, (hD.2.1.union (fin_r E h hF.fin.1)).subset fun x hx => (o _ hx).imp id (ha.2.1 _), fun s hs => ?_⟩
  · show e * _ = e * _
    rw [hD.1 g hg, ha.1 g hg]
    by_cases h0 : D s = 0
    · simp [h0]
    · rw [ramificationIdx_act_eq_of_open E h (hD.2.2 s h0).1 hg]
  · exact (o s hs).elim (hD.2.2 s) fun b => ⟨(ha.2.1 s b).1, Set.disjoint_left.1 hF.fin.2.2.1 (ha.2.1 s b).2⟩
theorem lt [Algebra (PadicAlgClosureIntegers₅ l) R] (L : EulerProductFacts p K R) (hN : IsOpenGaloisSubgroup₂ N) (hl : N ≤ H) (hz : H.carrier ∩ InertiaOff₂ Z ⊆ N) (hS : S ⊆ Z) (hf : IsRepresentationTrivialOn N H f)
    {ι : Type} [Fintype ι] {Hs : ι → Subgroup (GK K)} {e : ι → ℕ} {F : ∀ i, MatrixValuedFunction (GK K) R (e i)} {ε : ι → ℤ}
    (hs : ∀ i, N ≤ Hs i ∧ Hs i ≤ H ∧ IsRepresentationTrivialOn N (Hs i) (F i))
    (key : ∀ (A : Type) [CommGroup A] Cn (Φ : Subgroup (GK K) → (GK K → R[X]) → A → Prop), IsInductiveInvariant N H Cn Φ →
      ∀ d' (W : MatrixValuedFunction (GK K) R d'), IsMultiplicativeOn₄ H W → Cn H (k2 f W) → ∀ x : ι → A,
      (∀ i, Φ (Hs i) (k2 (F i) W) (x i)) → Φ H (k2 f W) (∏ i, x i ^ ε i))
    {ψ : GK K → PadicAlgClosureIntegers₅ l} (hψ : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 ψ)) {W : MatrixValuedFunction (GK K) R d'} (hW : IsOpenKernelRepresentation H (InertiaOff₂ S) W) {cs : ι → ClosureValuationSubring K → ℤ} (hc : ∀ i, IsInvariantDivisorOff (Hs i) S (cs i))
    (hF : ∀ i, TopTermTwistingFormula p (Hs i) Z (sc (up R ψ) (F i)) W (cs i)) {c : ClosureValuationSubring K → ℤ} (c0 : c ⊤ = 0)
    (c1 : ∀ s ≠ ⊤, c s = ∑ i, ε i * pu p H (Hs i) (cs i) s) : TopTermTwistingFormula p H Z (sc (up R ψ) f) W c := by
  have h := op_le hN hl
  have h' := fun i => op_le hN (hs i).1
  have c2 : ∀ s, c s = ∑ i, ε i * pu p H (Hs i) (cs i) s := fun s => by
    by_cases e : s = ⊤
    · rw [e, c0, Finset.sum_eq_zero fun i _ => by rw [pushforward_eq_zero (divisor_eq_zero_of_not_isPlaceOff (hc i).2.2 fun o => o.1 rfl), mul_zero]]
    · exact c1 s e
  have c3 : {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite := (Set.finite_iUnion fun i => finite_support_pu (p := p) (H := H) (hc i)).subset fun o ho => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (c2 _ ▸ ho : ∑ i, ε i * pu p H (Hs i) (cs i) o.out ≠ 0)
    exact Set.mem_iUnion.2 ⟨i, right_ne_zero_of_mul hi⟩
  obtain ⟨δ, hδ⟩ := exists_units_eq_det hW.1
  have hW' := isOpenKernelRepresentation_mono hW h le_rfl (iz_antitone hS)
  have r0 : IsOpenKernelRepresentation H (InertiaOff₂ Z) f := isOpenKernelRepresentation_of_trivial_on hf hl hN fun g a b => hz ⟨a, b⟩
  have r1 := rf_sc_up_of_rf hψ r0
  have r2 := fun i => rf_sc_up_of_rf (isOpenKernelRepresentation_mono hψ (h' i) (hs i).2.1 le_rfl) (isOpenKernelRepresentation_of_trivial_on (hs i).2.2 (hs i).1 hN fun g a b => hz ⟨(hs i).2.1 a, b⟩)
  choose x hx hx' using fun i => (topTermTwistingFormula_iff E L (h' i) (hc i).2.1 (by_contra fun o => ((hc i).2.2 _ o).1 rfl) (r2 i).1
    (isMultiplicativeOn_of_le hW.1 (hs i).2.1) (r2 i).2.2 (fun g a => hW'.2.2 g ((hs i).2.1 a)) fun g a => hδ g ((hs i).2.1 a)).1 (hF i)
  have T := topTerm_inductive E L hN hz
  have r3 := rf_sc_up_of_rf hψ (rf_o1_one (R := R) h)
  have r4 := rf_sc_up_of_rf hψ hW'
  have u : ∀ n (M : MatrixValuedFunction (GK K) R n), k1 (sc (up R ψ) M) = k2 M (sc (up R ψ) (o1 1)) := fun n M => by
    rw [← k2_sc, k2_o1]; congr 1; funext g; exact (one_smul _ _).symm
  refine (topTermTwistingFormula_iff E L h c3 c0 r1.1 hW.1 r1.2.2 hW'.2.2 hδ).2 ⟨∏ i, x i ^ ε i, ?_, ?_⟩
  · rw [u]
    exact key _ _ _ T _ _ r3.1 (cf_k2_of_trivial_on_iz hf.1 r3.1 r0.2.2 r3.2.2) _ fun i => u _ _ ▸ hx i
  · rw [k2_sc]
    convert key _ _ _ T _ _ r4.1 (cf_k2_of_trivial_on_iz hf.1 r4.1 r0.2.2 r4.2.2) _ fun i => k2_sc (F i) W _ ▸ hx' i using 1
    rw [prodOverDivisor_sum _ ε (fun i => finite_support_pu (hc i)) c2, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm, map_zpow, pd_eq_pd_pu E h (h' i) (hs i).2.1 (hc i) hW.1 hW.2.2 hδ]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TwistingFormula

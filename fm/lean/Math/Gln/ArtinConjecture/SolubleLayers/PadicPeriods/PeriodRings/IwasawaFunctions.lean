import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic

noncomputable section
namespace ArtinSoluble.P.TatePairingIwasawaCycle
open Filter Topology
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ]

theorem summable_of_mem {a : MvPowerSeries σ (Qp p)} (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E]
    (h : ∀ m, a.coeff m ∈ E) (b : Bdd a) (χ : Chars p σ) : Summable fun m => a.coeff m * Disc.mon (Qp p) χ m := by
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (P.coord χ)) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨F, fin, le⟩ : ∃ F : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] F ∧ E ⊔ .adjoin _ (Set.range (P.coord χ)) ≤ F :=
    ⟨E ⊔ .adjoin _ (Set.range (P.coord χ)), inferInstance, le_rfl⟩
  rw [sup_le_iff, IntermediateField.adjoin_le_iff] at le
  have : FiniteDimensional ℚ_[p] F.toSubalgebra.toSubmodule := fin
  exact (cauchySeq_tendsto_of_isComplete F.toSubalgebra.toSubmodule.complete_of_finiteDimensional
    (fun _ => F.sum_mem fun m _ => mul_mem (le.1 (h m)) (prod_mem fun s _ => pow_mem (le.2 ⟨s, rfl⟩) _))
    (cauchySeq_finset_of_summable_norm (Disc.summable_norm b χ))).imp fun _ => And.right

theorem torus_induction [DecidableEq σ] {P : (σ → ℤ_[p]) → Prop} (c : IsClosed {g | P g}) (h0 : P 0) (h1 : ∀ i, P (Pi.single i 1))
    (add : ∀ a b, P a → P b → P (a + b)) (g) : P g :=
  Pi.single_induction P g h0 add fun i a => PadicInt.denseRange_natCast.induction_on a (c.preimage (continuous_single i)) fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa [Pi.single_add] using add _ _ ih (h1 i)

theorem near_mul {x y : Qp p} (a : ‖x - 1‖ < 1) (b : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  simpa using (Phase.norm_mul_sub_mul_le (Log.norm_eq_one a).le norm_one.le le_sup_left le_sup_right).trans_lt (max_lt a b)

theorem cont (ξ : Chars p σ) : Continuous fun g => (ξ (.ofAdd g) : Qp p) := Units.continuous_val.comp (ξ.continuous.comp continuous_ofAdd)

theorem near (ξ : Chars p σ) : ∀ g, ‖(ξ (.ofAdd g) : Qp p) - 1‖ < 1 := by
  classical
  exact torus_induction (by simpa [Metric.ball, dist_eq_norm] using (IsUltrametricDist.isClosed_ball 1 1).preimage (cont ξ))
    (by simp) (Disc.coord_lt ξ) fun a b x y => by simpa using near_mul x y

variable {E F : IntermediateField ℚ_[p] (Qp p)} {y : Chars p σ → Qp p}

variable (σ E) in
def Lam : Subring (Chars p σ → Qp p) :=
  (Subring.closure {y | (∃ a ∈ E, ‖a‖ ≤ 1 ∧ y = fun _ => a) ∨ ∃ i, y = fun ξ : Chars p σ => coord ξ i}).topologicalClosure

theorem const_mem {a} (h : a ∈ E) (l : ‖a‖ ≤ 1) : (fun _ => a) ∈ Lam σ E := subset_closure (Subring.subset_closure (.inl ⟨a, h, l, rfl⟩))
theorem coord_mem (i : σ) : (coord · i) ∈ Lam σ E := subset_closure (Subring.subset_closure (.inr ⟨i, rfl⟩))

theorem char_mem : ∀ g, (fun ξ : Chars p σ => (ξ (.ofAdd g) : Qp p)) ∈ Lam σ E := by
  classical
  refine torus_induction (isClosed_closure.preimage (continuous_pi cont)) ?_ (fun i => ?_) fun a b x y => ?_
  · convert (Lam σ E).one_mem; simp
  · convert add_mem (coord_mem i) (Lam σ E).one_mem; simp [coord]
  · convert mul_mem x y; simp

theorem lam_mono (h : E ≤ F) : Lam σ E ≤ Lam σ F :=
  closure_mono (Subring.closure_mono fun _ => Or.imp_left fun ⟨a, m, e⟩ => ⟨a, h m, e⟩)

variable (σ E) in
theorem lam_spec [fin : FiniteDimensional ℚ_[p] E] : IsCompact (Lam σ E : Set (Chars p σ → Qp p)) ∧ ∀ y ∈ Lam σ E, ∀ q : ℚ, IsIwasawa fun ξ => q * y ξ := by
  let O : Subring (Qp p) := ⟨⟨⟨⟨{a | a ∈ E ∧ ‖a‖ ≤ 1}, fun a b => ⟨mul_mem a.1 b.1, Phase.nmul a.2 b.2⟩⟩, E.one_mem, norm_one.le⟩,
    fun a b => ⟨add_mem a.1 b.1, Phase.norm_add_le_of_le_ultrametric₄ a.2 b.2⟩, E.zero_mem, by simp⟩, fun a => ⟨neg_mem a.1, (norm_neg _).trans_le a.2⟩⟩
  have : CompactSpace O := isCompact_iff_compactSpace (s := (O : Set (Qp p))).1 <| by
    have : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := fin
    have := FiniteDimensional.proper ℚ_[p] E.toSubalgebra.toSubmodule
    convert (isCompact_closedBall (0 : E.toSubalgebra.toSubmodule) 1).image continuous_subtype_val
    exact Set.ext fun a => ⟨fun h => ⟨⟨a, h.1⟩, mem_closedBall_zero_iff.2 h.2, rfl⟩, by rintro ⟨a, h, rfl⟩; exact ⟨a.2, (mem_closedBall_zero_iff.1 h :)⟩⟩
  let f : ((σ →₀ ℕ) → O) → Chars p σ → Qp p := fun a ξ => ∑' m, (a m).1 * Disc.mon (Qp p) ξ m
  have c : IsCompact (Set.range f) := isCompact_range <| continuous_pi fun ξ => by
    have i := AddMonoidHomClass.isometry_of_norm _ (norm_toCp_eq (p := p))
    refine i.isEmbedding.continuous_iff.2 ((continuous_tsum (f := fun m (a : _ → O) => toPadicComplex₂ ((a m).1 * Disc.mon (Qp p) ξ m))
      (fun m => i.continuous.comp (by fun_prop)) ((Disc.summable_wt ξ).mul_left 1) fun m a =>
      (norm_toCp_eq _).trans_le (Disc.norm_term_le (a m).2.2 ξ m)).congr fun a => ?_)
    exact ((summable_of_mem (a := fun m => (a m).1) E (fun m => (a m).2.1) ⟨1, fun m => (a m).2.2⟩ ξ).map_tsum toPadicComplex₂ i.continuous).symm
  have le : (Lam σ E : Set _) ⊆ Set.range f := by
    let e := RingHom.pi fun ξ : Chars p σ => MvPolynomial.eval₂Hom O.subtype (coord ξ)
    refine closure_minimal (Set.Subset.trans ((Subring.closure_le (t := e.range)).2 ?_) ?_) c.isClosed
    · rintro _ (⟨a, h, l, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨.C ⟨a, h, l⟩, funext fun _ => MvPolynomial.eval₂_C _ _ _⟩, ⟨.X i, funext fun _ => MvPolynomial.eval₂_X _ _ _⟩]
    · rintro _ ⟨a, rfl⟩
      exact ⟨(a.coeff ·), funext fun ξ => (tsum_eq_sum (s := a.support) fun m h => by simp [MvPolynomial.notMem_support_iff.1 h]).trans
        (MvPolynomial.eval₂_eq' O.subtype (coord ξ) a).symm⟩
  refine ⟨c.of_isClosed_subset isClosed_closure le, fun y h q => ?_⟩
  obtain ⟨a, rfl⟩ := le h
  refine ⟨fun m => q * (a m).1, E, fin, fun m => E.mul_mem (SubfieldClass.ratCast_mem E q) (a m).2.1,
    ⟨‖(q : Qp p)‖ * 1, fun m => norm_mul_le_of_le le_rfl (a m).2.2⟩, funext fun ξ => Eq.trans ?_ (Disc.ev_eq _ _).symm⟩
  exact tsum_mul_left.symm.trans (tsum_congr fun _ => (mul_assoc _ _ _).symm)

theorem iwasawa_iff : IsIwasawa y ↔ ∃ (E : IntermediateField ℚ_[p] (Qp p)) (n : ℕ), FiniteDimensional ℚ_[p] E ∧ n ≠ 0 ∧ n * y ∈ Lam σ E := by
  refine ⟨?_, fun ⟨E, n, _, n0, h⟩ => by simpa [n0] using (lam_spec σ E).2 _ h (n : ℚ)⁻¹⟩
  rintro ⟨a, E, fin, m, ⟨B, b⟩, rfl⟩
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Log.norm_p_lt (p := p))).mul_const B).eventually_le_const
    (u := 1) (by simp)).exists
  refine ⟨E, p ^ k, fin, NeZero.ne _, ?_⟩
  have : HasSum (fun m => (fun _ => (p : Qp p) ^ k * a.coeff m) * ∏ i, (fun ξ : Chars p σ => coord ξ i) ^ m i) ((p ^ k : ℕ) * ev a) :=
    Pi.hasSum.2 fun ξ => by simpa [Disc.ev_eq, Disc.mon, mul_assoc] using (summable_of_mem E m ⟨B, b⟩ ξ).hasSum.mul_left ((p : Qp p) ^ k)
  exact isClosed_closure.mem_of_tendsto this (.of_forall fun _ => (Lam σ E).sum_mem fun i _ => mul_mem
    (const_mem (mul_mem (pow_mem (natCast_mem _ _) _) (m i)) ((norm_mul_le_of_le (norm_pow _ _).le (b i)).trans hk))
    (prod_mem fun _ _ => pow_mem (coord_mem _) _))

theorem iwasawa_of_mem [FiniteDimensional ℚ_[p] E] (h : y ∈ Lam σ E) : IsIwasawa y := by simpa using (lam_spec σ E).2 _ h 1

variable (p σ) in
def IwasawaFunctionRing : Subring (Chars p σ → Qp p) where
  carrier := {y | IsIwasawa y}
  zero_mem' := iwasawa_of_mem (E := ⊥) (zero_mem _)
  one_mem' := iwasawa_of_mem (E := ⊥) (one_mem _)
  neg_mem' := by simp only [Set.mem_setOf_eq, iwasawa_iff, mul_neg, neg_mem_iff, imp_self, implies_true]
  add_mem' a b := by
    obtain ⟨E, n, _, n0, a⟩ := iwasawa_iff.1 a; obtain ⟨F, m, _, m0, b⟩ := iwasawa_iff.1 b
    refine iwasawa_iff.2 ⟨E ⊔ F, n * m, inferInstance, mul_ne_zero n0 m0, ?_⟩
    convert add_mem (mul_mem (natCast_mem _ m) (lam_mono le_sup_left a)) (mul_mem (natCast_mem _ n) (lam_mono le_sup_right b)) using 1
    push_cast; ring
  mul_mem' a b := by
    obtain ⟨E, n, _, n0, a⟩ := iwasawa_iff.1 a; obtain ⟨F, m, _, m0, b⟩ := iwasawa_iff.1 b
    refine iwasawa_iff.2 ⟨E ⊔ F, n * m, inferInstance, mul_ne_zero n0 m0, ?_⟩
    convert mul_mem (lam_mono le_sup_left a) (lam_mono le_sup_right b) using 1
    push_cast; ring

end ArtinSoluble.P.TatePairingIwasawaCycle

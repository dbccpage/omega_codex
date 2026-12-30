import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Mathlib.NumberTheory.Padics.AddChar

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.CurvesBelowTowersStatements IntermediateField Multiplicative
theorem exists_continuous_hom_units_isOfFinOrder_imp (p : ℕ) [hp : Fact p.Prime] : ∃ x : Multiplicative ℤ_[p] →* ℤ_[p]ˣ, Continuous x ∧ ∀ z, IsOfFinOrder (x z) → z = 1 := by
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
  have c := PadicInt.continuous_addChar_of_value_at_one (p := p) t
  have v := PadicInt.addChar_of_value_at_one_def (p := p) t
  generalize PadicInt.addChar_of_value_at_one (p := p) _ t = κ at c v
  refine ⟨κ.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨c, (c.comp continuous_neg : Continuous fun z : ℤ_[p] => κ (-z))⟩, fun z o => by_contra fun n => ?_⟩
  obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  replace e : κ (m • z.toAdd) = 1 := (κ.map_nsmul_eq_pow m _).trans (by simpa using congrArg Units.val e)
  have w : m • z.toAdd ≠ 0 := smul_ne_zero m0.ne' n
  generalize m • z.toAdd = y at e w
  have := PadicInt.denseRange_natCast.induction_on (p := fun a => κ (a * y) = 1) ((PadicInt.unitCoeff w)⁻¹ : ℤ_[p]ˣ).1 (isClosed_eq (c.comp (by fun_prop)) continuous_const)
    fun a => by rw [← nsmul_eq_mul, κ.map_nsmul_eq_pow, e, one_pow]
  rw [(Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec w), ← Nat.cast_pow, ← nsmul_one, κ.map_nsmul_eq_pow, v] at this
  exact (Nat.one_lt_pow (pow_ne_zero _ hp.1.ne_zero) (by have := hp.1.pos; omega : 1 < 1 + p)).ne' (by exact_mod_cast this)
theorem exists_character_extension_over_complement {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CommGroup A] [TopologicalSpace A] {N D H : Subgroup G} [n : N.Normal] (cN : IsClosed (N : Set G))
    (cD : IsClosed (D : Set G)) (h : ∀ g, g ∈ H ↔ ∃ a ∈ N, ∃ d ∈ D, a * d = g) (φ : N →* A) (c : Continuous φ) (i : ∀ d ∈ D, ∀ a : N, φ ⟨_, n.conj_mem _ a.2 d⟩ = φ a) (z : ∀ a : N, a.1 ∈ D → φ a = 1) :
    ∃ ψ : H →* A, Continuous ψ ∧ ∀ (g : H) (a : N), g.1 = a → ψ g = φ a := by
  choose a ha d hd e using fun g : H => (h g).1 g.2
  have w : ∀ (g : H) (b : N), ∀ t ∈ D, b * t = g → φ ⟨_, ha g⟩ = φ b := fun g b t m o => by
    rw [← mul_inv_cancel_left b ⟨_, ha g⟩, map_mul, z (b⁻¹ * _), mul_one]
    exact Set.mem_of_eq_of_mem (show t * (d g)⁻¹ = b.1⁻¹ * a g by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, o, ← e g, mul_inv_cancel_right]).symm (mul_mem m (inv_mem (hd g)))
  have := isCompact_iff_compactSpace.1 cN.isCompact
  have := isCompact_iff_compactSpace.1 cD.isCompact
  let q : N × D → H := fun y => ⟨y.1 * y.2, (h _).2 ⟨_, y.1.2, _, y.2.2, rfl⟩⟩
  have cq : Continuous q := by fun_prop
  refine ⟨.mk' (fun g => φ ⟨_, ha g⟩) fun g g' => ?_, (cq.isClosedMap.isQuotientMap cq fun g => ⟨(⟨_, ha g⟩, ⟨_, hd g⟩), Subtype.ext (e g)⟩).continuous_iff.2
    ((c.comp continuous_fst).congr fun y => (w (q y) y.1 _ y.2.2 rfl).symm), fun g b o => w g b 1 D.one_mem ((mul_one _).trans o.symm)⟩
  rw [← i _ (hd g) ⟨_, ha g'⟩, ← map_mul]
  refine w _ _ _ (mul_mem (hd g) (hd g')) ?_
  change a g * (d g * a g' * (d g)⁻¹) * (d g * d g') = g.1 * g'.1
  rw [← e g, ← e g']
  group
theorem exists_place_of_trdeg_eq_one {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} (d : Algebra.trdeg k M = 1) : ∃ V : ValuationSubring Ω, IsPlaceTrivialOnConstants k V := by
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental
  replace ht : Transcendental k (t : Ω) := (transcendental_algebraMap_iff (algebraMap M Ω).injective).2 ht
  have : IsIntegrallyClosedIn (integralClosure k Ω).toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k Ω) Ω)
  obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k Ω).toSubring) (x := (t : Ω)) fun o => ht (IsIntegral.isAlgebraic o)
  exact ⟨V, fun o => b (o ▸ trivial), fun x hx => a hx.isIntegral⟩
theorem place_comap_algEquiv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) {V : ValuationSubring Ω} (hV : IsPlaceTrivialOnConstants K V) (s : Ω ≃ₐ[L] Ω) : IsPlaceTrivialOnConstants K (V.comap (s : Ω →+* Ω)) := by
  refine ⟨fun e => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 (s x) (hx.algHom (s.restrictScalars K).toAlgHom)⟩
  obtain ⟨y, rfl⟩ := s.surjective x
  exact (e.ge (show y ∈ (⊤ : ValuationSubring Ω) from trivial) :)
def valuationClosedSubgroup (F : Type) {Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (V : ValuationSubring Ω) : ClosedSubgroup (Ω ≃ₐ[F] Ω) := ⟨⟨⟨⟨{g | ∀ x, g x ∈ V ↔ x ∈ V}, fun a b x => (a _).trans (b x)⟩, fun _ => .rfl⟩, fun {g} a x => (a _).symm.trans (by simp)⟩, by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => (((IsLocallyConstant.iff_eventually_eq fun g : Ω ≃ₐ[F] Ω => g x).2 fun g => Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)) fun _ o => g.symm_apply_eq.1 o).comp (· ∈ V)).isClosed_fiber (x ∈ V) |> (by simpa only [eq_iff_iff, Function.comp_apply] using ·)⟩
theorem mem_inertia_of_geometric_fixes_place (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed F] {M : IntermediateField K F} [Algebra.IsAlgebraic M F] (mc : Cv M ∅) {V : ValuationSubring F} (v : IsPlaceTrivialOnConstants K V) :
    (Ge M ⊔ (valuationClosedSubgroup M V).1).FiniteIndex ∧ ∀ s : Ge M, s.1 ∈ (valuationClosedSubgroup M V).1 → ∀ x ∈ V, V.valuation (s.1 x - x) < 1 := by
  have := isGalois_of_isAlgClosed_of_charZero M
  have : CharZero (algebraicClosure K F) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨-, _, -, hin, ψ, S, -, -, ψ1, mS, -⟩ := geometricGroup_comparison p K F M {V.comap (algebraMap M F)} ⟨mc.1, mc.2.1, mc.2.2.1, mc.2.2.2.1, Set.finite_singleton _⟩
  refine ⟨?_, fun s o => (hin V v _).1 fun z => (o z).symm⟩
  have : CharZero (GeometricFunctionField M) := algebraRat.charZero _
  have := (isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField M) F).1
  have n := Ge_normal₃ M
  have pl : ∀ W, IsPlaceTrivialOnConstants K W → W.comap (algebraMap M F) = V.comap (algebraMap M F) → ∃ w : S, w.1.1 = W.comap (algebraMap (GeometricFunctionField M) F) := fun W o e => ⟨⟨⟨W.comap (algebraMap (GeometricFunctionField M) F), fun a => o.2 _ (mem_algebraicClosure_iff.1 a.2), fun e => o.1
    (valuationSubring_eq_top_of_isAlgebraic (A := GeometricFunctionField M) W fun a => (show a ∈ W.comap (algebraMap (GeometricFunctionField M) F) from e ▸ trivial))⟩, (mS _).2 e⟩, rfl⟩
  choose f hf using fun γ : F ≃ₐ[M] F => pl _ (place_comap_algEquiv M v γ) (ValuationSubring.ext _ _ fun z => iff_of_eq (congrArg (· ∈ V) (γ.commutes z)))
  have := Finite.of_injective (fun c : (F ≃ₐ[M] F) ⧸ (Ge M ⊔ (valuationClosedSubgroup M V).1) => f c.out⁻¹) fun c c' e => by
    obtain ⟨δ, o⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := GeometricFunctionField M) _ _ ((hf _).symm.trans ((congrArg (·.1.1) e).symm.trans (hf _)))
    refine c.out_eq'.symm.trans ((QuotientGroup.eq.2 ?_).trans c'.out_eq')
    rw [show c.out⁻¹ * c'.out = c.out⁻¹ * (ψ δ).1⁻¹ * c.out * (c.out⁻¹ * (ψ δ).1 * c'.out) by group]
    exact Subgroup.mul_mem_sup (n.conj_mem' _ (inv_mem (ψ δ).2) _) fun z => ((iff_of_eq (congrArg (c.out⁻¹ · ∈ V) (ψ1 δ _))).trans (o _)).trans (iff_of_eq (congrArg (· ∈ V) (c'.out.symm_apply_apply z)))
  exact Subgroup.finiteIndex_of_finite_quotient
end ProPGrothendieck.SO.W

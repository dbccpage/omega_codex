import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A MulAction
open scoped Pointwise
theorem exists_independent_locallyConstant_characters {p n : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p] {G : Type} [Group G] [TopologicalSpace G] (e : Nat.card {l : G →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ n) :
    ∃ l : Fin n → G →* Multiplicative k, (∀ i, IsLocallyConstant (l i)) ∧ ∀ c : Fin n → k, (∀ γ, ∑ i, c i * (l i γ).toAdd = 0) → c = 0 := by
  let _ := ZMod.algebra k p
  let A : Submodule (ZMod p) (G → ZMod p) := {
    carrier := {f | IsLocallyConstant f ∧ ∀ a b, f (a * b) = f a + f b}
    zero_mem' := ⟨.const 0, by simp⟩
    add_mem' := fun u v => ⟨u.1.add v.1, fun a b => by simp only [Pi.add_apply, u.2, v.2]; ring⟩
    smul_mem' := fun c _ u => ⟨u.1.comp (c • ·), fun a b => by simp only [Pi.smul_apply, u.2, smul_add]⟩ }
  replace e : Nat.card A = p ^ n := (Nat.card_congr ⟨fun f => ⟨.mk' f.1 f.2.2, f.2.1⟩, fun l => ⟨l.1, l.2, l.1.map_mul⟩, fun _ => rfl, fun _ => rfl⟩).trans e
  have h := (Fact.out : p.Prime)
  have : Finite A := Nat.finite_of_card_ne_zero (e ▸ pow_ne_zero _ h.ne_zero)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at e
  let b := Module.finBasisOfFinrankEq _ _ (Nat.pow_right_injective h.two_le e)
  refine ⟨fun i => .mk' (fun γ => .ofAdd (algebraMap _ k ((b i).1 γ))) fun γ δ => by rw [(b i).2.2, map_add, ofAdd_add], fun i => (b i).2.1.comp fun z => Multiplicative.ofAdd (algebraMap _ k z),
    fun c u => funext fun i => (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun f => Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => f (c i)) (Subtype.ext (funext fun γ => ?_)) i⟩
  simpa [mul_comm (c _), ← Algebra.smul_def, mul_comm (f _)] using congrArg f (u γ)
theorem eventually_pow_mul_mem_regularWhereRegularSubring {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k] {x a : E} [Algebra.IsAlgebraic k⟮x⟯ E] (h : ∀ W : ValuationSubring E, IsPlaceTrivialOnConstants k W → x ∈ W → x⁻¹ ∈ W → a ∈ W) :
    ∃ j : ℕ, ∀ m ≥ j, x ^ m * a ∈ regularWhereRegularSubring k x := by
  obtain ⟨j, f, u, -⟩ := p1_den x a (0 : k)
  rw [map_zero, sub_zero] at u
  refine ⟨j, fun m l => p1_R.2 fun W r o => by_cases (fun q => ?_) fun q => mul_mem (pow_mem o m) (h W r o (p1_inv q))⟩
  rw [← Nat.sub_add_cancel l, pow_add, mul_assoc]; exact mul_mem (pow_mem o _) (u W r q).2
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem p1_holds : P1 := by
  rintro p X V hp ⟨-, -, ho, hx, dx, -, ⟨L, fd, hL⟩, st, dim⟩
  have := Fact.mk hp
  obtain ⟨n, -, cd, -, dm⟩ := dim V
  have t : Transcendental X.k X.x := fun a => by
    obtain ⟨c, e⟩ := p1_con (k := X.k) fun W h => h.2 _ a
    simp [e] at dx
  have H : groupActionHypothesis X.k X.F X.x := ⟨t, ho, fun γ => hx γ trivial, st⟩
  have H' : groupActionHypothesis X.k X.F X.x⁻¹ := ⟨fun a => t (IsAlgebraic.inv_iff.1 a), ho, fun γ => by rw [smul_inv'', H.2.2.1], st⟩
  have e : X.k⟮X.x⁻¹⟯ = X.k⟮X.x⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ _))) (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _)))
  have d : subsetConditionOverSubfield X.k⟮X.x⟯ {a | ∀ γ : X.F, γ • a = a} := (p1_D L).imp fun d r g m => r g fun i => (hL _).2 fun γ _ => m i γ
  have d' : subsetConditionOverSubfield X.k⟮X.x⁻¹⟯ {a | ∀ γ : X.F, γ • a = a} := by rwa [e]
  have : Algebra.IsAlgebraic L X.E := ⟨fun a => IsIntegral.isAlgebraic (by
    have := (stabilizer X.F a).quotient_finite_of_isOpen (ho a)
    have := Fintype.ofFinite (X.F ⧸ stabilizer X.F a)
    let f : Polynomial X.E := ∏ q : X.F ⧸ stabilizer X.F a, (Polynomial.X - Polynomial.C (q.out • a))
    have s : ∀ γ : X.F, γ • f = f := fun γ => by
      rw [Finset.smul_prod']
      exact Fintype.prod_equiv (toPerm γ) _ _ fun q => by rw [smul_sub, Polynomial.smul_X, Polynomial.smul_C, p1_out fun _ => id]; rfl
    obtain ⟨g, u, -, v⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap L X.E) (p := f)
      ((Polynomial.lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, (hL _).2 fun γ _ => by rw [← Polynomial.coeff_smul, s]⟩, rfl⟩) (Polynomial.monic_prod_X_sub_C _ _)
    refine ⟨g, v, ?_⟩
    rw [← Polynomial.eval_map, u, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : X.F) : X.F ⧸ stabilizer X.F a)) (by rw [p1_mk fun _ => id]; simp))⟩
  have : Algebra.IsAlgebraic X.k⟮X.x⟯ X.E := .trans _ L _
  have : Algebra.IsAlgebraic X.k⟮X.x⁻¹⟯ X.E := by rwa [e]
  refine ⟨fun W h => ⟨?_, fun a => place_exists_residue X.x h, fun a b _ => ?_⟩, fun a => p1_con, fun a S h => ?_⟩
  · exact ((W.mem_or_inv_mem X.x).elim (p1_uni p H h · d) (p1_uni p H' h · d')).imp fun s u => ⟨h, fun γ _ => u.1 γ, u.2⟩
  · exact ((W.mem_or_inv_mem X.x).elim (p1_dense p H h · a b) (p1_dense p H' h · a b)).imp fun s u => ⟨fun γ _ => u.1 γ, u.2⟩
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have g : ∀ W, (∀ γ : V.toSubgroup, γ • a W = a W) ∧ (∀ γ : V.toSubgroup, a (γ • W) = a W) ∧ (a W ∈ W ∨ ∃ γ : V.toSubgroup, γ • W ∈ S) :=
    fun W => ⟨fun γ => (h W).1 γ γ.2, fun γ => (h W).2.1 γ γ.2, (h W).2.2.imp_right fun ⟨γ, u, v⟩ => ⟨⟨γ, u⟩, v⟩⟩
  obtain ⟨φ, u, v⟩ := exists_invariant_principal_parts p (p1_sub H V.toSubgroup) (p1_fs (p1_fin p H d) V.isOpen) a S g
  obtain ⟨φ', u', v'⟩ := exists_invariant_principal_parts p (p1_sub H' V.toSubgroup) (p1_fs (p1_fin p H' d') V.isOpen) a S g
  obtain ⟨l, l1, l2⟩ := exists_independent_locallyConstant_characters X.k cd
  choose r r1 r2 using fun i => p1_as p (p1_sub H V.toSubgroup) (l i) (l1 i)
  choose r' r1' r2' using fun i => p1_as p (p1_sub H' V.toSubgroup) (l i) (l1 i)
  let ξ : Fin (n + 1) → X.E := Fin.cons (φ - φ') fun i => r i - r' i
  choose j hj using fun i => eventually_pow_mul_mem_regularWhereRegularSubring (k := X.k) (x := X.x) (a := ξ i) fun W w m m' => by
    refine Fin.cases ?_ (fun i => sub_mem (p1_R.1 (r1 i) W w m) (p1_R.1 (r1' i) W w m')) i
    simpa [ξ] using sub_mem (v W w m) (v' W w m')
  obtain ⟨J, hJ⟩ := Finite.exists_le j
  have f : ∀ i (γ : V.toSubgroup), γ • ξ i = ξ i := fun i γ => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [ξ, smul_sub, u, u', r2, r2']
  obtain ⟨c, c0, b, ⟨b1, b2⟩, b', ⟨-, b2'⟩, s⟩ := dm ξ J fun i => ⟨fun γ m => by rw [smul_mul', smul_pow', H.2.2.1]; exact congrArg _ (f i ⟨γ, m⟩), p1_int.2 (hj i J (hJ i))⟩
  have w : ∀ {y b : X.E} {r : Fin n → X.E}, IsIntegral (Algebra.adjoin X.k {y}) b → (∀ i, r i ∈ regularWhereRegularSubring X.k y) → ∀ W, IsPlaceTrivialOnConstants X.k W → y ∈ W → b ∈ W ∧ ∑ i, c i.succ • r i ∈ W := fun o q W w m =>
    ⟨p1_R.1 (p1_int.1 o) W w m, sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (place_algebraMap_mem w _) (p1_R.1 (q i) W w m)⟩
  simp only [ξ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib] at s
  have z : ∀ W, IsPlaceTrivialOnConstants X.k W → c 0 • φ + ∑ i, c i.succ • r i - b - c 0 • a W ∈ W := fun W q => (W.mem_or_inv_mem X.x).elim
    (fun m => by convert add_mem (mul_mem (place_algebraMap_mem q (c 0)) (v W q m)) (sub_mem (w b2 r1 W q m).2 (w b2 r1 W q m).1) using 1; rw [← Algebra.smul_def, smul_sub]; ring)
    fun m => by convert add_mem (mul_mem (place_algebraMap_mem q (c 0)) (v' W q m)) (add_mem (w b2' r1' W q m).2 (w b2' r1' W q m).1) using 1; rw [← Algebra.smul_def, smul_sub]; linear_combination -s
  have o : c 0 ≠ 0 := fun o => by
    simp only [o, zero_smul, zero_add, sub_zero] at z
    obtain ⟨κ, q⟩ := p1_con z
    have := l2 (fun i => c i.succ) fun γ => (algebraMap X.k X.E).injective (by
      have := smul_algebraMap (A := X.E) γ κ
      rw [← q, smul_sub, show γ • b = b from b1 γ γ.2, Finset.smul_sum] at this
      simp only [smul_comm γ, r2, smul_sub, Finset.sum_sub_distrib] at this
      simpa [Algebra.smul_def] using this)
    exact c0 (funext (Fin.cases o (congrFun this)))
  refine ⟨(c 0)⁻¹ • (c 0 • φ + ∑ i, c i.succ • r i - b), fun W q => ?_⟩
  convert mul_mem (place_algebraMap_mem q (c 0)⁻¹) (z W q) using 1
  rw [← Algebra.smul_def, smul_sub _ _ (c 0 • a W), inv_smul_smul₀ o]
end ProPGrothendieck.CurveTowers.S

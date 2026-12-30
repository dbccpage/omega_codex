import Gln.GaussianModel.AllRanks.ThetaLift.UnipotentRadical
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.TorusConjugation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {f : GA n E → ℂ}

theorem inverse_integral [NeZero n] {ψ : AddChar (Loc v) ℂ} (d : SelfDual ψ) {W : GL (Fin n) (Loc v) → ℂ} (left : ∀ y g, W (upper y * g) = ψ (simple y) * W g)
    (right : ∀ k ∈ maximalCompact n v, ∀ g, W (g * k) = W g) {x} (ne : W x ≠ 0) (a : ∀ i j, x.1 i j ∈ v.adicCompletionIntegers E)
    (b : ∀ i, x⁻¹.1 i 0 ∈ v.adicCompletionIntegers E) (j i) : x⁻¹.1 i j ∈ v.adicCompletionIntegers E := by
  induction j using WellFoundedLT.induction generalizing i with | _ j ih => ?_
  obtain rfl | pos := eq_or_ne j 0
  · exact b i
  obtain ⟨l, e⟩ : ∃ l : Fin n, l.1 + 1 = j := ⟨⟨j - 1, by omega⟩, Nat.succ_pred (Fin.val_ne_zero_iff.2 pos)⟩
  let X (c : Loc v) (p q : Fin n) := (Pi.single l c : Fin n → Loc v) p * x⁻¹.1 i q
  let r (q : Fin n) := if q < j then x⁻¹.1 i q else 0
  have val (c) : (unipotent j (X c)).1 = 1 + vecMulVec (Pi.single l c) (x⁻¹.1 i - r) := Matrix.ext fun p q => by
    rw [val_unipotent]; simp only [Matrix.add_apply, of_apply, vecMulVec_apply, X, r, Pi.single_apply, Pi.sub_apply]; congr 1; split_ifs <;> first | omega | ring
  have mem {c} (h : c ∈ v.adicCompletionIntegers E) (p q) : (x⁻¹ * unipotent j (X c) * x).1 p q ∈ v.adicCompletionIntegers E := by
    have one (p q) : (1 : Matrix (Fin n) (Fin n) (Loc v)) p q ∈ v.adicCompletionIntegers E := by rw [one_apply]; split <;> simp
    rw [Units.val_mul, Units.val_mul, val, mul_add, add_mul, mul_one, mul_vecMulVec, vecMulVec_mul, sub_vecMul, ← mul_apply_eq_vecMul, Units.inv_mul,
      Matrix.add_apply, vecMulVec_apply, mulVec, dotProduct_single, Pi.sub_apply, vecMul, dotProduct]
    refine add_mem (one ..) (mul_mem (mul_mem (ih l (by omega) p) h) (sub_mem (one ..) (sum_mem fun k _ => mul_mem ?_ (a ..))))
    simp only [r]; split
    exacts [ih k ‹_› i, zero_mem _]
  refine Valued.toNormedField.norm_le_one_iff.1 ((d _).1 fun c h => ?_)
  replace h : c ∈ v.adicCompletionIntegers E := Valued.toNormedField.norm_le_one_iff.1 h
  have := right (x⁻¹ * unipotent j (X c) * x) (Bounded.mem_maximalCompact.2 fun p q => ⟨mem h p q, by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, unipotent_inv, ← mul_assoc, show -X c = X (-c) by funext p q; simp [X, Pi.single_neg]]
    exact mem (neg_mem h) p q⟩) x
  rw [mul_assoc, mul_inv_cancel_left, ← Whittaker.upper_unipotent, left, Whittaker.simple_unipotent e, mul_eq_right₀ ne] at this
  simpa only [X, Pi.single_eq_same] using this

theorem matrixAt_upper (y : Above n → Loc v) : matrixAt v (upper y) = upper fun p => RamanujanBound.Statement.adeleAt v (y p) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [matrixAt_apply]
  obtain l | rfl | l := lt_trichotomy i j
  exacts [by simp [upper_apply, l, l.ne], by simp, by simp [upper_of_lt _ l, l.ne']]

theorem inverse_near {R : Type} [NormedCommRing R] [CompleteSpace R] (ρ : Adele E →+* R) (c : Continuous ρ) :
    ∀ᶠ x : GA n E in comap Units.val (𝓝 1), ∀ i j, ‖ρ (x⁻¹.1 i j - (1 : Mat n n E) i j)‖ ≤ 1 := by
  have a : ContinuousAt Inv.inv (1 : Matrix (Fin n) (Fin n) R) := continuousAt_matrix_inv _ (by simpa using NormedRing.inverse_continuousAt (1 : Rˣ))
  have b : Tendsto (fun x : GA n E => x⁻¹.1.map ρ) (comap Units.val (𝓝 1)) (𝓝 1⁻¹) :=
    (a.tendsto.comp (((continuous_id.matrix_map c).tendsto' (1 : Mat n n E) 1 (by simp)).comp tendsto_comap)).congr fun x => (coe_units_inv (GeneralLinearGroup.map ρ x)).symm
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  filter_upwards [((continuous_id.matrix_elem i j).tendsto _).comp b (Metric.closedBall_mem_nhds _ one_pos)] with x h
  simpa [dist_eq_norm, one_apply] using h

theorem eventually_narrow [NeZero n] (left : ∀ γ g, f (global γ * g) = f g) (u : ∀ᶠ p in cofinite, IsUnramified p f) {U} (h : U ∈ 𝓝 (1 : GA n E)) :
    ∀ᶠ x : GA n E in comap Units.val (𝓝 1), whittaker 1 f x ≠ 0 → (∀ i, x⁻¹.1 i 0 ∈ integral E) → x ∈ U := by
  classical
  let K : Set (Mat n n E) := Set.univ.pi fun i => Set.univ.pi fun j => (· - (1 : Mat n n E) i j) ⁻¹' cube E 1
  have k : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (Homeomorph.subRight _).isCompact_preimage.2 isCompact_cube
  have near : K ∈ 𝓝 1 := set_pi_mem_nhds Set.finite_univ fun i _ => set_pi_mem_nhds Set.finite_univ fun j _ =>
    (continuous_sub_right _).tendsto' _ _ (sub_self _) (cube_mem_nhds one_pos)
  have c : IsCompact {x : GA n E | x.1 ∈ K ∧ x⁻¹.1 ∈ K} :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage (k.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 k))
  have out := ((c.diff (isOpen_interior (s := U))).image Units.continuous_val).isClosed.compl_mem_nhds (x := 1) (by simp [mem_interior_iff_mem_nhds.2 h])
  have one (i j) : (1 : Mat n n E) i j ∈ integral E := by rw [one_apply]; split <;> simp
  filter_upwards [tendsto_comap near, tendsto_comap out, inverse_near (n := n) (arch (K := E)) (by fun_prop),
    (eventually_cofinite.1 (u.and (eventually_selfDual one_ne_zero))).eventually_all.2 fun v _ => inverse_near (n := n) (ev v) (by fun_prop)] with x a b real bad ne first
  refine interior_subset (by_contra fun o => b ⟨x, ⟨⟨a, fun i _ j _ => ⟨real i j, fun v => ?_⟩⟩, o⟩, rfl⟩)
  by_cases good : IsUnramified v f ∧ SelfDual (localAdditiveCharacter₂ 1 v)
  swap; exact bad v good i j
  have int {z} (h : z ∈ integral E) : ev v z ∈ v.adicCompletionIntegers E := Valued.toNormedField.norm_le_one_iff.1 (h v)
  obtain ⟨g, e, q⟩ : ∃ g, comp v g = 1 ∧ g * matrixAt v (comp v x) = x := ⟨x * (matrixAt v (comp v x))⁻¹, by simp⟩
  rw [map_sub]
  refine Valued.toNormedField.norm_le_one_iff.2 (sub_mem (inverse_integral good.2 (W := fun y => whittaker 1 f (g * matrixAt v y)) (x := comp v x) (fun y x => ?_)
    (fun k m g => by simp only [whittaker, map_mul, ← mul_assoc, good.1 k m]) (by rwa [q])
    (fun i j => int (by simpa using add_mem (a i trivial j trivial).2 (one i j))) (fun i => int (first i)) j i) (int (one i j)))
  rw [map_mul, (commute_matrixAt e _).left_comm, matrixAt_upper, whittaker_upper left, waveAt_apply, simple, simple, map_sum (RamanujanBound.Statement.adeleAt v)]

end Grand.Edge

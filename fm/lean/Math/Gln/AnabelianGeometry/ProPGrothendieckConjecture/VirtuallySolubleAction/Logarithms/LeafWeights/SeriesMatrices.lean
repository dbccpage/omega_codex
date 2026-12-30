import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open PowerSeries Matrix
open scoped Classical TensorProduct
theorem exists_field_amalgam {L F F' : Type} [Field L] [Field F] [Field F'] (u : L →+* F) (v : L →+* F') : ∃ (Ω : Type) (_ : Field Ω) (i : F →+* Ω) (j : F' →+* Ω), ∀ x, i (u x) = j (v x) := by
  let := u.toAlgebra
  let := v.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (F ⊗[L] F')
  refine ⟨_, Ideal.Quotient.field m, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom, (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight (R := L) (A := F)).toRingHom, fun x => congrArg (Ideal.Quotient.mk m) ?_⟩
  show algebraMap L F x ⊗ₜ[L] (1 : F') = (1 : F) ⊗ₜ[L] algebraMap L F' x
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
theorem exists_field_amalgam_of_ker_eq {R O : Type} [CommRing R] [CommRing O] [IsDomain O] (a b : R →+* O) (h : ∀ x, a x = 0 ↔ b x = 0) :
    ∃ (Ω : Type) (_ : Field Ω) (i j : O →+* Ω), Function.Injective i ∧ Function.Injective j ∧ ∀ x, i (a x) = j (b x) := by
  let F := FractionRing O
  let L := FractionRing a.range
  let b' : a.range →+* O := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨b, fun x hx => (h x).1 (congrArg Subtype.val hx)⟩
  have hb : ∀ x, b' (a.rangeRestrict x) = b x := fun x => RingHom.liftOfRightInverse_comp_apply ..
  have ib : Function.Injective b' := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨x, rfl⟩ := a.rangeRestrict_surjective y
    exact Subtype.ext ((h x).2 (hb x ▸ hy))
  have iF := IsFractionRing.injective O F
  let u : L →+* F := IsFractionRing.lift (g := (algebraMap O F).comp a.range.subtype) (iF.comp Subtype.val_injective)
  let v : L →+* F := IsFractionRing.lift (g := (algebraMap O F).comp b') (iF.comp ib)
  obtain ⟨Ω, _, i, j, e⟩ := exists_field_amalgam u v
  refine ⟨Ω, _, i.comp (algebraMap O F), j.comp (algebraMap O F), i.injective.comp iF, j.injective.comp iF, fun x => ?_⟩
  have := e (algebraMap _ L (a.rangeRestrict x))
  rwa [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, RingHom.comp_apply _ b', hb] at this
theorem rank_map_le_rank_of_isPrincipalIdealRing {O Ω : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field Ω] (i : O →+* Ω) {r : ℕ} (N : Matrix (Fin r) (Fin r) O) : (N.map i).rank ≤ N.rank := by
  let b := Module.finBasis O (LinearMap.range N.mulVecLin)
  have : N = Matrix.of (fun a s => (b s).1 a) * Matrix.of fun s c => b.repr ⟨N.mulVecLin (Pi.single c 1), _, rfl⟩ s := by
    ext a c
    have := congrFun (congrArg Subtype.val (b.sum_repr ⟨N.mulVecLin (Pi.single c 1), _, rfl⟩)) a
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, of_apply, mul_comm ((b _).1 a)]
    rw [this]; simp
  conv_lhs => rw [this, Matrix.map_mul]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)
theorem krull_mem_of_forall_eq_add_X_pow_smul {C M : Type} [Field C] [AddCommGroup M] [Module C⟦X⟧ M] [Module.Finite C⟦X⟧ M] (A : Submodule C⟦X⟧ M) (x : M) (h : ∀ c : ℕ, ∃ a ∈ A, ∃ y, x = a + (X : C⟦X⟧) ^ c • y) : x ∈ A := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot C⟦X⟧, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.span {(X : C⟦X⟧)}) (Ideal.span_singleton_ne_top X_prime.not_isUnit), Submodule.mem_iInf]
  intro c
  obtain ⟨a, ha, y, rfl⟩ := h c
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero A).2 ha, zero_add, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) c) trivial
theorem sum_range_two_mul_indicator_eq_sq_add (w : ℤ) (n : ℕ) (h : |w| < n) : ∑ k ∈ Finset.range n, 2 * (k : ℤ) * ((if w < -k then 1 else 0) + if (k : ℤ) ≤ w then 1 else 0) = w ^ 2 + w := by
  have : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 * (k : ℤ) * ((if w < -k then 1 else 0) + if (k : ℤ) ≤ w then 1 else 0) = if w < -n ∨ (n : ℤ) ≤ w then (n : ℤ) ^ 2 - n else w ^ 2 + w := fun n => by
    induction n with
    | zero => rw [if_pos (by omega)]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      split_ifs <;> first | omega | ring1 | (rw [show w = n by omega]; ring1) | (rw [show w = -n - 1 by omega]; ring1)
  rw [this, if_neg (by rw [abs_lt] at h; omega)]
theorem sum_sq_add_le_of_card_le {r : ℕ} (w w' : Fin r → ℤ) (h : ∀ k : ℕ, Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i} ≤ Nat.card {i | w' i < -k} + Nat.card {i | k ≤ w' i}) :
    ∑ i, (w i ^ 2 + w i) ≤ ∑ i, (w' i ^ 2 + w' i) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, |w i| < n ∧ |w' i| < n := by
    obtain ⟨n, hn⟩ := (Set.finite_range fun i => (w i).natAbs + (w' i).natAbs).bddAbove
    exact ⟨n + 1, fun i => by have := hn ⟨i, rfl⟩; rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; dsimp only at this; omega⟩
  have : ∀ v : Fin r → ℤ, (∀ i, |v i| < n) → ∑ i, (v i ^ 2 + v i) = ∑ k ∈ Finset.range n, 2 * (k : ℤ) * ((Nat.card {i | v i < -k} + Nat.card {i | k ≤ v i} : ℕ) : ℤ) := fun v hv => by
    simp only [← fun i => sum_range_two_mul_indicator_eq_sq_add (v i) n (hv i)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [Fintype.card_subtype]
  rw [this w fun i => (hn i).1, this w' fun i => (hn i).2]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (h k)) (by positivity)
theorem map_mem_span_range_matrix_map {O Ω Γ : Type} [CommRing O] [CommRing Ω] (i : O →+* Ω) {r : ℕ} (ρ : Γ → Matrix (Fin r) (Fin r) O) {a} (h : a ∈ Submodule.span O (Set.range ρ)) : a.map i ∈ Submodule.span Ω (Set.range fun g => (ρ g).map i) := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨g, rfl⟩ := h; exact Submodule.subset_span ⟨g, rfl⟩
  | zero => simp
  | add _ _ _ _ s t => rw [Matrix.map_add _ (map_add i)]; exact add_mem s t
  | smul c a _ s => rw [show (c • a).map i = i c • a.map i by ext; simp]; exact Submodule.smul_mem _ _ s
theorem commutator_mem_span_range_of_generators {O Γ : Type} [CommRing O] {r : ℕ} (ρ : Γ → Matrix (Fin r) (Fin r) O) (E) (h : ∀ g, E * ρ g - ρ g * E ∈ Submodule.span O (Set.range ρ)) : ∀ a ∈ Submodule.span O (Set.range ρ), E * a - a * E ∈ Submodule.span O (Set.range ρ) := fun a ha => by
  induction ha using Submodule.span_induction with
  | mem _ h' => obtain ⟨g, rfl⟩ := h'; exact h g
  | zero => simp
  | add _ _ _ _ s t => convert add_mem s t using 1; noncomm_ring
  | smul c a _ s => simpa [smul_sub] using Submodule.smul_mem _ c s
def lfD {C : Type} [Field C] {r : ℕ} (j : ℕ) (H a : Matrix (Fin r) (Fin r) C⟦X⟧) : Matrix (Fin r) (Fin r) C⟦X⟧ := H * a - a * H - ((j : C⟦X⟧) * X) • a.map (CompatibilityTheory.PowerSeries.derivative C) - 2 • a
theorem seriesMatrix_differentialOperator_aux {C : Type} [Field C] {r j : ℕ} {H : Matrix (Fin r) (Fin r) C⟦X⟧} {h : Module.End C (Fin r → C⟦X⟧)} (hh : ∀ v i, h v i = H.mulVec v i - (j : C⟦X⟧) * X * CompatibilityTheory.PowerSeries.derivative (R := C) (v i)) (a : Matrix (Fin r) (Fin r) C⟦X⟧) :
    h * a.mulVecLin.restrictScalars C - a.mulVecLin.restrictScalars C * h - 2 • a.mulVecLin.restrictScalars C = (lfD j H a).mulVecLin.restrictScalars C := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have : h v = H.mulVec v - ((j : C⟦X⟧) * X) • fun i => CompatibilityTheory.PowerSeries.derivative (R := C) (v i) := funext (hh v)
  simp only [lfD, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply, mulVecLin_apply, Pi.sub_apply, this, sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, Pi.smul_apply]
  rw [hh]
  have : CompatibilityTheory.PowerSeries.derivative (R := C) ((a *ᵥ v) i) = (a.map (CompatibilityTheory.PowerSeries.derivative C) *ᵥ v) i + (a *ᵥ fun i => CompatibilityTheory.PowerSeries.derivative (R := C) (v i)) i := by
    simp [mulVec, dotProduct, Derivation.leibniz, Finset.sum_add_distrib, add_comm, mul_comm]
  rw [this]; simp only [smul_eq_mul]; ring
theorem sum_sq_add_weights_le_of_charpoly (wr : RanksBoundedByWeights) (w2 : W2) (gr : NilpotentLiftRankLowerBound) {C Ω Γ : Type} [Field C] [CharZero C] [IsAlgClosed C] [Field Ω] [Group Γ] (ι ι' : C⟦X⟧ →+* Ω) (i : Function.Injective ι) {r j : ℕ}
    (ρ ρ' : Γ →* Matrix (Fin r) (Fin r) C⟦X⟧) (E E' H' : Matrix (Fin r) (Fin r) C⟦X⟧) (f h : Matrix (Fin r) (Fin r) C) (w w' : Fin r → ℤ) (hρ : ∀ g, (ρ g).map ι = (ρ' g).map ι') (hE : E.map ι = E'.map ι')
    (un : ∀ g ∈ commutator Γ, IsNilpotent (ρ g - 1)) (hd : dm (fun g => (ρ g).map ι) = dm (fun g => (ρ g).map constantCoeff)) (nE : ∀ g, E * ρ g - ρ g * E ∈ Submodule.span C⟦X⟧ (Set.range ρ))
    (e A₀) (he : e = E.map constantCoeff) (hA : A₀ = Submodule.span C (Set.range fun g => (ρ g).map constantCoeff)) (hh : h = e * f - f * e) (nf : ∀ g, f * (ρ g).map constantCoeff - (ρ g).map constantCoeff * f ∈ A₀)
    (h1 : h * e - e * h - 2 • e ∈ A₀) (h2 : h * f - f * h + 2 • f ∈ A₀) (hw : h.charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C)))
    (d1 : ∀ g, lfD j H' (ρ' g) ∈ Submodule.span C⟦X⟧ (Set.range ρ')) (d2 : lfD j H' E' ∈ Submodule.span C⟦X⟧ (Set.range ρ')) (hw' : (H'.map constantCoeff).charpoly = ∏ i, (Polynomial.X - Polynomial.C (w' i : C))) :
    ∑ i, (w i ^ 2 + w i) ≤ ∑ i, (w' i ^ 2 + w' i) := by
  obtain ⟨ν, n1, n2⟩ := w2 C r j H' E' _ (lfD j H') (fun _ => rfl) (fun a ha => by
    induction ha using Submodule.span_induction with
    | mem _ h' => obtain ⟨g, rfl⟩ := h'; exact d1 g
    | zero => simp [lfD]
    | add a b _ _ s t => convert add_mem s t using 1; simp only [lfD, Matrix.map_add _ (map_add (CompatibilityTheory.PowerSeries.derivative C)), smul_add]; noncomm_ring
    | smul c a m s =>
      convert sub_mem (Submodule.smul_mem _ c s) (Submodule.smul_mem _ ((j : C⟦X⟧) * X * CompatibilityTheory.PowerSeries.derivative (R := C) c) m) using 1
      ext1 a b; simp [lfD, Derivation.leibniz]; ring) d2
  let hh' : Module.End C (Fin r → C⟦X⟧) := H'.mulVecLin.restrictScalars C - ((j : C⟦X⟧) * X) • (CompatibilityTheory.PowerSeries.derivative C).toLinearMap.compLeft _
  have b : ∀ k : ℕ, (ν ^ k).rank ≤ _ := fun k => wr C r j k hh' H' ν w' (fun _ _ => rfl) hw' fun c => (n2 c).imp fun m hm v i => by
    rw [← (Function.Semiconj.iterate_right (f := fun a : Matrix (Fin r) (Fin r) C⟦X⟧ => a.mulVecLin.restrictScalars C) (ga := lfD j H') (fun a => (seriesMatrix_differentialOperator_aux (fun _ _ => rfl) a).symm) m ν)]
    exact Finset.dvd_sum (s := Finset.univ) fun k _ => (hm i k).mul_right (v k)
  replace b := fun k => ((rank_map_le_rank_of_isPrincipalIdealRing ι' (ν ^ k)).trans (b k))
  simp only [Matrix.map_pow] at b
  refine sum_sq_add_le_of_card_le w w' fun k => (gr C Ω Γ ι r ρ E (ν.map ι') e f h w _ A₀ k i un rfl hA hd (commutator_mem_span_range_of_generators _ _ fun g => ?_) ?_ ?_ he hh (hA ▸ commutator_mem_span_range_of_generators _ _ (hA ▸ nf)) h1 h2 hw).trans (b k)
  · simpa [Matrix.map_sub _ (map_sub ι)] using map_mem_span_range_matrix_map ι _ (nE g)
  · simpa [Matrix.map_sub _ (map_sub ι'), hE, hρ] using map_mem_span_range_matrix_map ι' _ n1
  · obtain ⟨n, hn⟩ := (Set.finite_range fun i => (w' i).natAbs).bddAbove
    have := b (n + 1)
    rw [show {i | w' i < -(n + 1 : ℕ)} = ∅ from Set.eq_empty_of_forall_notMem fun i hi => by have := hn ⟨i, rfl⟩; simp at this hi; omega,
      show {i | ((n + 1 : ℕ) : ℤ) ≤ w' i} = ∅ from Set.eq_empty_of_forall_notMem fun i hi => by have := hn ⟨i, rfl⟩; simp at this hi; omega] at this
    refine ⟨n + 1, Matrix.toLin'.injective ?_⟩
    rw [map_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero]
    exact Nat.le_zero.1 (this.trans (by simp))
end ProPGrothendieck.VirtuallySolubleAction

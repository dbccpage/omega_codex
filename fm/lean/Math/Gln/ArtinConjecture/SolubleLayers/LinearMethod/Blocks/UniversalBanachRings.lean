import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PrincipalUnits
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {g : Kˣ} {c : ℕ} {ι : Type*} [Nonempty ι]

theorem exists_sup {P : Type} [CommRing P] {R : ι → Type} [∀ i, NormedCommRing (R i)] [∀ i, IsUltrametricDist (R i)] [∀ i, CompleteSpace (R i)]
    (ev : ∀ i, P →+* R i) {k : ι → ℝ} (k0 : ∀ i, 0 < k i) (b : ∀ x, ∃ r ≥ 0, ∀ i, ‖ev i x‖ ≤ r ^ k i) :
    ∃ (S : Type) (_ : NormedCommRing S) (_ : IsUltrametricDist S) (_ : CompleteSpace S) (j : P →+* S) (f : ∀ i, S →+* R i), DenseRange j ∧
      (∀ i, Continuous (f i)) ∧ (∀ i x, f i (j x) = ev i x) ∧ ∀ x r, 0 ≤ r → (‖x‖ ≤ r ↔ ∀ i, ‖f i x‖ ≤ r ^ k i) := by
  have : ∀ x, ∃ ν : ℝ, 0 ≤ ν ∧ ∀ r, 0 ≤ r → (ν ≤ r ↔ ∀ i, ‖ev i x‖ ≤ r ^ k i) := fun x => by
    have e := fun r (h : 0 ≤ r) => forall_congr' fun i => Real.rpow_inv_le_iff_of_pos (norm_nonneg (ev i x)) h (k0 i)
    exact ⟨⨆ i, ‖ev i x‖ ^ (k i)⁻¹, Real.iSup_nonneg fun _ => by positivity, fun r h =>
      (ciSup_le_iff ((b x).imp fun r h => Set.forall_mem_range.2 ((e r h.1).2 h.2))).trans (e r h)⟩
  choose ν ν0 h using this
  have le := fun x => (h x _ (ν0 x)).1 le_rfl
  have add : ∀ x y, ν (x + y) ≤ max (ν x) (ν y) := fun x y => have h := (h · (max (ν x) (ν y)) (le_max_of_le_left (ν0 x)))
    (h _).2 fun i => map_add (ev i) x y ▸ add_le ((h x).1 (le_max_left ..) i) ((h y).1 (le_max_right ..) i)
  let N : RingSeminorm P :=
    { toFun := ν
      map_zero' := (ν0 _).antisymm' ((h _ _ le_rfl).2 fun i => by simp; positivity)
      add_le' x y := (add x y).trans (max_le_add_of_nonneg (ν0 _) (ν0 _))
      neg' x := ((h _ _ (ν0 _)).2 (by simpa using le x)).antisymm ((h _ _ (ν0 _)).2 (by simpa using le (-x)))
      mul_le' x y := (h _ _ (mul_nonneg (ν0 _) (ν0 _))).2 fun i => by
        rw [map_mul, Real.mul_rpow (ν0 _) (ν0 _)]; exact norm_mul_le_of_le (le x i) (le y i) }
  let _ : SeminormedCommRing P := { N.toSeminormedRing with mul_comm := mul_comm }
  have pc := fun i => Real.continuous_rpow_const (k0 i).le
  have ct : ∀ i, Continuous (ev i) := fun i => continuous_of_tendsto_nhds_zero _ (squeeze_zero_norm (le · i)
    (((pc i).comp (continuous_norm (E := P))).tendsto' 0 0 (by simp [(k0 i).ne'])))
  let f i := UniformSpace.Completion.extensionHom (ev i) (ct i)
  have fc : ∀ i, Continuous (f i) := fun i => UniformSpace.Completion.continuous_extension
  have fj : ∀ i (x : P), f i x = ev i x := fun i => UniformSpace.Completion.extensionHom_coe _ _
  have u : IsUltrametricDist (UniformSpace.Completion P) := .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    UniformSpace.Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by
      simp only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe]; exact add x y
  have fl : ∀ x r, ‖x‖ ≤ r → ∀ i, ‖f i x‖ ≤ r ^ k i := fun x r l i => (Real.rpow_le_rpow (norm_nonneg _) l (k0 i).le).trans'
    (UniformSpace.Completion.induction_on (p := fun x => ‖f i x‖ ≤ ‖x‖ ^ k i) x (isClosed_le (fc i).norm ((pc i).comp continuous_norm))
      fun x => by rw [fj, UniformSpace.Completion.norm_coe]; exact le x i)
  refine ⟨_, inferInstance, u, inferInstance, UniformSpace.Completion.coeRingHom, f, UniformSpace.Completion.denseRange_coe, fc, fj,
    fun x r r0 => ⟨fl x r, fun l => le_of_forall_gt_imp_ge_of_dense fun s rs => ?_⟩⟩
  obtain ⟨y, d⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x (r0.trans_lt rs)
  rw [dist_eq_norm] at d
  simpa using add_le d.le ((UniformSpace.Completion.norm_coe y).trans_le ((h y s (r0.trans rs.le)).2 fun i => by
    simpa [fj] using sub_le ((l i).trans (Real.rpow_le_rpow r0 rs.le (k0 i).le)) (fl _ _ d.le i)))

def Gen (g : Kˣ) (A : Fam K) : Prop :=
  Dense (Algebra.adjoin (Unr p) {x | A.t g * x = 1 ∨ ∃ u, (A.δ u : A.R) = x} : Set A.R)

theorem Gen.ext {A B : Fam K} (h : Gen g A) {f f'} (a : Spec f A.δ B.δ) (b : Spec f' A.δ B.δ) : f = f' := by
  refine DFunLike.coe_injective (a.hom.cont.ext_on h b.hom.cont
    (AlgHom.adjoin_le_equalizer (⟨f, a.hom.comm⟩ : A.R →ₐ[Unr p] B.R) ⟨f', b.hom.comm⟩ ?_))
  rintro x (e | ⟨u, rfl⟩)
  · exact left_inv_eq_right_inv (a := B.t g) (by simpa [Fam.t, a.eq, mul_comm] using congrArg f e) (by simpa [Fam.t, b.eq] using congrArg f' e)
  · exact (a.eq u).trans (b.eq u).symm

theorem exists_univ (hp : p ≠ 2) (hg : Cyc g) (c1 : 1 ≤ c) (A : ι → Fam K) (h : ∀ i, Good g c (A i))
    (b : ∀ u, ∃ N : ℕ, ∀ i, ‖((A i).δ u).val‖ ≤ ‖(A i).t g‖⁻¹ ^ N) :
    ∃ (S : Fam K) (f : ∀ i, S.R →+* (A i).R), (∀ i, Spec (f i) S.δ (A i).δ) ∧ Good g c S ∧ Gen g S ∧
      (∀ x y, (∀ i, f i x = f i y) → x = y) ∧ ∀ x (n : ℤ), ‖x‖ ≤ ‖S.t g‖ ^ n ↔ ∀ i, ‖f i x‖ ≤ ‖(A i).t g‖ ^ n := by
  obtain ⟨o⟩ := id ‹Nonempty ι›
  have eτ := fun i => rpow_centre (p := p) hg.pos (h o).pos (h o).scale.lt (h i).pos (h i).scale.lt
  simp only [← Fam.centre.eq_1] at eτ
  have τ0 := (h o).pos; have τ1 := (h o).scale.lt
  have k0 := fun i => Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos p)) ((A i).centre g - (A o).centre g)
  choose V hV Vl using fun i => Fam.exists_inv (h i).scale (h i).pos
  let v i (u : Option Kˣ) := u.elim (V i) fun u => ((A i).δ u).val
  obtain ⟨S, _, ul, co, j, f, dense, fc, fj, le⟩ := exists_sup (fun i => MvPolynomial.eval₂Hom (algebraMap (Unr p) _) (v i)) k0 fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => exact ⟨1, zero_le_one, fun i => by simpa using (A i).coef.norm_le a⟩
    | add x y a b =>
      obtain ⟨r, r0, a⟩ := a; obtain ⟨s, s0, b⟩ := b
      exact ⟨max r s, by positivity, fun i => by rw [map_add]; refine add_le ((a i).trans ?_) ((b i).trans ?_) <;> gcongr <;> simp⟩
    | mul_X x u a =>
      obtain ⟨r, r0, a⟩ := a
      obtain ⟨N, b⟩ : ∃ N : ℕ, ∀ i, ‖v i u‖ ≤ ‖(A i).t g‖⁻¹ ^ N := by cases u; exacts [⟨1, by simpa [v]⟩, b _]
      refine ⟨r * ‖(A o).t g‖⁻¹ ^ N, by positivity, fun i => ?_⟩
      rw [map_mul, MvPolynomial.eval₂Hom_X', Real.mul_rpow r0 (by positivity), ← Real.rpow_pow_comm (by positivity), Real.inv_rpow τ0.le, eτ]
      exact norm_mul_le_of_le (a i) (b i)
  have ext : ∀ x y, (∀ i, f i x = f i y) → x = y := fun x y e =>
    eq_of_norm_sub_le_zero ((le _ _ le_rfl).2 fun i => by simp [e]; positivity)
  have pw : ∀ x (n : ℕ), (∀ i, ‖f i x‖ ≤ ‖(A i).t g‖ ^ n) → ‖x‖ ≤ ‖(A o).t g‖ ^ n := fun x n l =>
    (le _ _ (by positivity)).2 fun i => by rw [← Real.rpow_pow_comm τ0.le, eτ]; exact l i
  have one := (pw · 0); have fst := (pw · 1); simp only [pow_zero, pow_one] at one fst
  obtain ⟨δ, fδ⟩ : ∃ δ : Kˣ →* S, ∀ i u, f i (δ u) = (A i).δ u :=
    ⟨⟨⟨fun u => j (.X u), ext _ _ (by simp [fj, v])⟩, fun _ _ => ext _ _ (by simp [fj, v])⟩, by simp [fj, v]⟩
  have ft : ∀ i u, f i (δ u - 1) = (A i).t u := by simp [fδ, Fam.t]
  have ct : Continuous δ := continuous_of_tendsto_nhds_one _ (Metric.tendsto_nhds.2 fun ε ε0 => by
    obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one ε0 τ1
    exact (Good.small hp hg n).mono fun u hu => (dist_eq_norm ..).trans_lt ((pw _ n fun i => ft i u ▸ hu _ ((h i).mono c1)).trans_lt l))
  have inv : (δ g - 1) * j (.X none) = 1 := ext _ _ fun i => by rw [map_mul, ft]; simp [fj, v, hV]
  have := nontrivial_of_ne _ _ (norm_pos_iff.1 τ0); have := (f o).domain_nontrivial
  obtain ⟨sc, e⟩ := isScale_of inv τ1 (fst _ fun i => by rw [ft])
    ((le _ _ (by positivity)).2 fun i => by rw [Real.inv_rpow τ0.le, eτ]; simpa [fj, v] using Vl i)
  have pr := pw p c fun i => by simpa using (h i).prime
  let _ : Algebra (Unr p) S := (j.comp MvPolynomial.C).toAlgebra
  have fa : ∀ i u, f i (algebraMap (Unr p) S u) = algebraMap _ _ u := fun i u => (fj i _).trans (by simp)
  have : Coef p S := ⟨ul, co, fun u => one _ fun i => fa i u ▸ Coef.norm_le u, pr.trans_lt (pow_lt_one₀ τ0.le τ1 (by omega)), sc.unit.unit, sc.lt, sc.mul⟩
  let B : Fam K := .mk (R := S) ⟨δ.toHomUnits, .of_coeHom_comp ct⟩
  have e : ‖B.t g‖ = _ := e
  refine ⟨B, f, fun i => ⟨⟨fc i, fa i⟩, fδ i⟩, ⟨e ▸ τ0, sc, fun u l => one (δ u) fun i => fδ i u ▸ (h i).unit u l, e ▸ pr,
    fun d l => e ▸ pw (δ d - 1) c fun i => ft i d ▸ (h i).ker d l⟩, Dense.mono (Set.range_subset_iff.2 fun x => ?_) dense, ext,
    fun x n => (le x _ (by positivity)).trans (forall_congr' fun i => by rw [e, ← Real.rpow_zpow_comm τ0.le, eτ])⟩
  induction x using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ a
  | add x y a b => rw [map_add]; exact Subalgebra.add_mem _ a b
  | mul_X x u a =>
    rw [map_mul]; refine Subalgebra.mul_mem _ a (Algebra.subset_adjoin ?_)
    obtain _ | u := u; exacts [.inl inv, .inr ⟨u, ext (δ u) _ (by simp [fδ, fj, v])⟩]

end ArtinSoluble.L.Blk.BlockBoundary

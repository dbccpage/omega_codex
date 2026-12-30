import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.LeftMultiplication
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Kronecker

section
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sn_comp_inclusion_atEveryPrime {K H : Subgroup (padicInertiaSubgroup p)} (h : K ≤ H) {ρ : H →* Matrix ι ι ℚ_[p]} {Θ} (s : IsSenOperatorAtEveryPrime ρ Θ) : IsSenOperatorAtEveryPrime (ρ.comp (Subgroup.inclusion h)) Θ :=
  s.imp fun _ x => ((continuous_inclusion h).tendsto' (1 : K) (1 : H) rfl).eventually x

theorem norm_apply_le_of_intertwiner_atEveryPrime (se : SenTheoryOnInertiaAtEveryPrime) {K : Subgroup (padicInertiaSubgroup p)} (h2 : 2 ≤ p) (o : IsOpen (K : Set (padicInertiaSubgroup p))) {ρ : K →* Matrix ι ι ℚ_[p]} {σ : K →* Matrix κ κ ℚ_[p]} {Θ Ξ} (c : Continuous ρ) (c' : Continuous σ)
    (s : IsSenOperatorAtEveryPrime ρ Θ) (s' : IsSenOperatorAtEveryPrime σ Ξ) (A : Matrix κ ι ℚ_[p]) (B : Matrix ι κ ℚ_[p]) (e : B * A = 1) (n : ∀ t, A * ρ t = σ t * A) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) {r : ℝ}
    (r0 : 0 ≤ r) (h : ∀ i j, ‖Ξ i j‖ ≤ r) (i j) : ‖Θ i j‖ ≤ r := by
  obtain ⟨F, nt, u⟩ := se p K h2 o
  have x := (nt.2 ι κ ρ σ c c').1 A (.of_forall n)
  rw [← ((u ι ρ c).1 _).1 s, ← ((u κ σ c').1 _).1 s'] at x
  have : Θ = bc B * Ξ * bc A := by
    rw [Matrix.mul_assoc, ← x, ← Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  rw [this]
  exact norm_mul_mul_apply_le₂ r0 (fun i j => by simpa [norm_algebraMap'] using hB i j) h (fun i j => by simpa [norm_algebraMap'] using hA i j) i j

theorem exists_isPGroup_tame_comap_atEveryPrime (H : Subgroup (padicInertiaSubgroup p)) (h2 : 2 ≤ p) (o : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ (K : OpenNormalSubgroup (padicInertiaSubgroup p)) (P : Subgroup (padicInertiaSubgroup p ⧸ K.toSubgroup)),
    K.toSubgroup ≤ H ∧ IsPGroup p P ∧ IsTameOpenInertiaSubgroupAtEveryPrime (P.comap (QuotientGroup.mk' _)) := by
  let χ : padicInertiaSubgroup p →* ZMod p := (PadicInt.toZMod (p := p)).toMonoidHom.comp ((Units.coeHom _).comp (inertiaCyclotomicChar p))
  have d : ∀ s, χ s = 1 ↔ (p : ℤ_[p]) ∣ (inertiaCyclotomicChar p s : ℤ_[p]) - 1 := fun s => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]; rfl
  have o' : IsOpen ((H ⊓ χ.ker : Subgroup _) : Set (padicInertiaSubgroup p)) := o.inter (by
    convert isOpen_lt (inertiaCyclotomicChar_cont.sub (continuous_const (y := (1 : ℤ_[p])))).norm (continuous_const (y := (1 : ℝ)))
    exact Set.ext fun s => (d s).trans (PadicInt.norm_lt_one_iff_dvd _).symm)
  obtain ⟨K, k⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ⟨Subgroup.isClosed_of_isOpen _ o', o'⟩ (Subgroup.one_mem _)
  obtain ⟨P⟩ : Nonempty (Sylow p (padicInertiaSubgroup p ⧸ K.toSubgroup)) := inferInstance
  refine ⟨K, P, fun s h => (k h).1, P.2, h2, Subgroup.isOpen_mono (H₁ := K.toSubgroup) (fun s h => ?_) K.isOpen, ?_, fun s => (d _).1 ?_⟩
  · exact (QuotientGroup.ker_mk' _).ge.trans (Subgroup.ker_le_comap _ _) h
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact P.not_dvd_index
  · obtain ⟨n, e⟩ := P.2 ⟨_, s.2⟩
    have : s.1 ^ p ^ n ∈ K.toSubgroup := (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val e)
    have : χ _ = 1 := (k this).2
    rwa [map_pow, ZMod.pow_card_pow] at this

end

theorem lo_of_se_of_ti_of_lc_atEveryPrime (se : SenTheoryOnInertiaAtEveryPrime) (ti : AdaptedBasisExists₃) (lc : LCAtEveryPrime) : InertiaRepresentationBoundAtEveryPrime := by
  intro p _ H h2 o
  classical
  obtain ⟨K, P, k, hP, tm⟩ := exists_isPGroup_tame_comap_atEveryPrime H h2 o
  have := Fintype.ofFinite (padicInertiaSubgroup p ⧸ K.toSubgroup)
  obtain ⟨n, up⟩ := exists_up_leftRegularMatrix_of_isPGroup P hP
  obtain ⟨Q, l, q, u⟩ := ti p P _ _ n up
  obtain ⟨C, A, h⟩ := lc p _ tm
  refine ⟨C * n ^ A, A, fun ι _ _ ρ N m Θ c x s i j => ?_⟩
  have c1 : Continuous (ρ.comp (Subgroup.inclusion k)) := c.comp (continuous_inclusion k)
  obtain ⟨σ, c2, y, z⟩ := exists_continuous_induced_matrix_rep K.toSubgroup K.isOpen _ c1
  have e : Q⁻¹.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * Q.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) = 1 := by rw [← mul_kronecker_mul]; simp
  have c3 := continuous_conjugateMatrixRep (ρ := σ.comp (P.comap (QuotientGroup.mk' _)).subtype) (c2.comp continuous_subtype_val) _ _ e
  have b : ∀ t u v, ‖σ t u v‖ ≤ 1 := fun t u v => by
    obtain ⟨t, w⟩ := y t u.1 v.1
    rw [w]
    split_ifs
    exacts [(x _ _ _).1, by simp]
  obtain ⟨Ξ, s', w⟩ := h _ _ (N * n) (fun v => finProdFinEquiv (m v.2, l v.1)) c3 fun t ⟨a, i⟩ ⟨a', j⟩ => ⟨norm_mul_mul_apply_le₂ zero_le_one (norm_kronecker_one_apply_le_one fun _ _ => (q _ _).2) (b _) (norm_kronecker_one_apply_le_one fun _ _ => (q _ _).1) _ _, fun g => by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.mk_lt_mk, not_lt] at g
    have g1 : ¬ m i < m j := fun g1 => by
      have := (l a).2
      have : n * (m i + 1) ≤ n * m j := Nat.mul_le_mul_left _ g1
      rw [mul_add] at this
      omega
    let π := leftRegularMatrix ℚ_[p] _ (QuotientGroup.mk' K.toSubgroup t.1)
    let M := of fun x y => σ t (x, i) (y, j)
    have f := norm_mul_mul_apply_lt_one (A := Q⁻¹.1) (B := Q.1) (M := M - (1 : Matrix ι ι ℚ_[p]) i j • π) (fun _ _ => (q _ _).2) (fun a a' => by
      obtain ⟨t, w⟩ := y t a a'
      simp only [M, π, leftRegularMatrix, Matrix.sub_apply, of_apply, w, Matrix.smul_apply, MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.mk'_apply]
      split_ifs
      exacts [by simpa using (x _ _ _).2 g1, by simp]) (fun _ _ => (q _ _).1) a a'
    show ‖(Q⁻¹.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * σ t * Q.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p])) (a, i) (a', j) - _‖ < 1
    rw [kronecker_one_mul_mul_kronecker_one_apply]
    by_cases ij : i = j
    · subst ij
      refine lt_of_le_of_lt ?_ (max_lt f (u ⟨_, t.2⟩ a a' (by simpa using g)))
      refine le_of_eq_of_le ?_ (IsUltrametricDist.norm_add_le_max _ _)
      simp [M, π, mul_sub, sub_mul, one_apply]
    · simpa [ij] using f⟩
  have kt : K.toSubgroup ≤ P.comap (QuotientGroup.mk' _) := (QuotientGroup.ker_mk' _).ge.trans (Subgroup.ker_le_comap _ _)
  let J : Matrix ((padicInertiaSubgroup p ⧸ K.toSubgroup) × ι) ι ℚ_[p] := of fun v j => if v = (1, j) then 1 else 0
  have hJ : ∀ v j, ‖J v j‖ ≤ 1 := fun v j => by
    simp only [J, of_apply]
    split_ifs <;> simp
  have h1 : ∀ i j, ‖(1 : Matrix ι ι ℚ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [one_apply]
    split_ifs <;> simp
  refine (norm_apply_le_of_intertwiner_atEveryPrime se h2 K.isOpen c1 (c3.comp (continuous_inclusion kt)) (sn_comp_inclusion_atEveryPrime k s) (sn_comp_inclusion_atEveryPrime kt s') (Q⁻¹.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * J * 1) (1 * Jᵀ * Q.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p])) ?_ (fun t => ?_)
    (norm_mul_mul_apply_le₂ zero_le_one (norm_kronecker_one_apply_le_one fun _ _ => (q _ _).2) hJ h1) (norm_mul_mul_apply_le₂ zero_le_one h1 (fun _ _ => hJ _ _) (norm_kronecker_one_apply_le_one fun _ _ => (q _ _).1)) ((norm_nonneg _).trans (w (1, i) (1, i))) w i j).trans_eq ?_
  · rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (Q.1 ⊗ₖ _), mul_eq_one_comm.1 e, Matrix.one_mul]
    ext i j
    simp [J, mul_apply, one_apply, eq_comm]
  · show _ = Q⁻¹.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * σ t * Q.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * (Q⁻¹.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * J * 1)
    rw [Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Q.1 ⊗ₖ _), mul_eq_one_comm.1 e, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    ext ⟨a, i⟩ j
    by_cases g : a = 1
    · subst g
      simp [J, mul_apply, z]
    · obtain ⟨t', w⟩ := y t a 1
      simp [J, mul_apply, w, g, (QuotientGroup.eq_one_iff _).2 t.2]
  · push_cast; ring

theorem lp_of_atEveryPrime : SenTheoryOnInertiaAtEveryPrime → AdaptedBasisExists₃ → LCAtEveryPrime → BasisFreeInertiaBoundAtEveryPrime ∧ InertiaRepresentationBoundAtEveryPrime := fun se ti lc => ⟨fun p _ H h2 o => by
  obtain ⟨C, A, h⟩ := lo_of_se_of_ti_of_lc_atEveryPrime se ti lc p H h2 o
  refine ⟨C, A, fun ι _ _ ρ N Θ c up s i j => ?_⟩
  obtain ⟨Q, l, q, u⟩ := ti p H ι ρ N up
  have c' := continuous_conjugateMatrixRep c _ _ Q.inv_mul
  obtain ⟨F, -, f⟩ := se p H h2 o
  have s' := ((f ι _ c').1 _).2 rfl
  have w := h ι _ N l _ c' (fun t i j => ⟨norm_mul_mul_apply_le₂ zero_le_one (fun _ _ => (q _ _).2) (up.1 t) (fun _ _ => (q _ _).1) i j, u t i j⟩) s'
  exact norm_apply_le_of_intertwiner_atEveryPrime se h2 o c c' s s' Q⁻¹.1 Q.1 Q.mul_inv (fun t => (Q.mul_inv_cancel_right _).symm) (fun _ _ => (q _ _).2) (fun _ _ => (q _ _).1) ((norm_nonneg _).trans (w i i)) w i j,
  lo_of_se_of_ti_of_lc_atEveryPrime se ti lc⟩

end ProPGrothendieck.SurfaceGroupOuterActions.C

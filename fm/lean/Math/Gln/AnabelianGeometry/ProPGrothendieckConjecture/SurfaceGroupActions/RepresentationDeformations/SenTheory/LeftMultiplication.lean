import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Kronecker
theorem exists_prod_sub_one_eq_zero_of_isPGroup {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod p) V] [Finite V] (hG : IsPGroup p G) (φ : Representation (ZMod p) G V) :
    ∃ n, ∀ l : List G, l.length = n → (l.map fun s => φ s - 1).prod = 0 := by
  let W (n : ℕ) : Submodule (ZMod p) V := ⨅ (l : List G) (_ : l.length = n), LinearMap.ker (l.map fun s => φ s - 1).prod
  have w : ∀ n v, v ∈ W n ↔ ∀ l : List G, l.length = n → (l.map fun s => φ s - 1).prod v = 0 := fun n v => by simp [W, Submodule.mem_iInf]
  have s : ∀ n v, v ∈ W (n + 1) ↔ ∀ g, φ g v - v ∈ W n := fun n v => by
    simp only [w]
    refine ⟨fun h g l e => by simpa using h (l ++ [g]) (by simp [e]), fun h l e => ?_⟩
    obtain rfl | ⟨l, g, rfl⟩ := l.eq_nil_or_concat'
    · simp at e
    · simpa using h g l (by simpa using e)
  have m : ∀ n, W n ≤ W (n + 1) := fun n v h => (w _ _).2 fun l e => by
    obtain _ | ⟨g, l⟩ := l
    · simp at e
    · simp [(w _ _).1 h l (by simpa using e)]
  obtain ⟨n, h⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian (ZMod p) V) ⟨W, monotone_nat_of_le_succ m⟩
  refine ⟨n, fun l e => LinearMap.ext fun v => (w _ _).1 ?_ l e⟩
  by_contra x
  have h1 : W n = W (n + 1) := h _ n.le_succ
  let ψ := φ.quotient (W n) fun g u y => by
    simpa using (W n).add_mem ((s _ _).1 (m _ y) g) y
  let _ : MulAction G (V ⧸ W n) := MulAction.compHom _ ψ
  have : Finite (V ⧸ W n) := Finite.of_surjective _ (W n).mkQ_surjective
  have o : addOrderOf ((W n).mkQ v) = p := addOrderOf_eq_prime (by rw [← Nat.cast_smul_eq_nsmul (ZMod p)]; simp) (by simpa using x)
  obtain ⟨b, y, z⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ W n) (o.symm.dvd.trans (addOrderOf_dvd_natCard _)) (a := 0) fun g => map_zero (ψ g)
  obtain ⟨b, rfl⟩ := (W n).mkQ_surjective b
  refine z (((W n).mkQ_apply b).trans ((Submodule.Quotient.mk_eq_zero _).2 (h1 ▸ (s _ _).2 fun g => ?_))).symm
  exact (Submodule.Quotient.eq _).1 (y g)
def leftRegularMatrix (R F : Type) [Semiring R] [Group F] [Fintype F] [DecidableEq F] : F →* Matrix F F R where
  toFun s := of fun x y => if x = s * y then 1 else 0
  map_one' := by ext; simp [one_apply]
  map_mul' s t := by ext; simp [mul_apply, mul_assoc]
theorem exists_up_leftRegularMatrix_of_isPGroup {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [Fintype F] [DecidableEq F] (P : Subgroup F) (hP : IsPGroup p P) : ∃ n, Up (fun s : P => leftRegularMatrix ℚ_[p] F s) n := by
  obtain ⟨n, h⟩ := exists_prod_sub_one_eq_zero_of_isPGroup hP ((toLinAlgEquiv' (R := ZMod p) (n := F)).toMonoidHom.comp ((leftRegularMatrix (ZMod p) F).comp P.subtype))
  have c : ∀ (R : Type) [Ring R] (l : List P) i j, (l.map fun s : P => leftRegularMatrix R F s - 1).prod i j = ((l.map fun s : P => leftRegularMatrix ℤ F s - 1).prod i j : ℤ) := fun R _ l i j => by
    have := map_list_prod (Int.castRingHom R).mapMatrix (l.map fun s : P => leftRegularMatrix ℤ F s - 1)
    refine Eq.trans ?_ (congrFun₂ this i j).symm
    rw [List.map_map]
    refine congrArg (fun f : P → Matrix F F R => (l.map f).prod i j) ?_
    ext s x y
    simp [leftRegularMatrix, one_apply]
  refine ⟨n, fun s i j => ?_, fun l e i j => ?_⟩
  · simp only [leftRegularMatrix, MonoidHom.coe_mk, OneHom.coe_mk, of_apply]
    split_ifs <;> simp
  · rw [c, Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← c]
    have : (l.map fun s : P => leftRegularMatrix (ZMod p) F s - 1).prod = 0 := (toLinAlgEquiv' (R := ZMod p) (n := F)).injective (by
      rw [map_list_prod, map_zero, ← h l e, List.map_map]
      congr 2
      ext1 s
      simp)
    rw [this]; rfl
theorem exists_continuous_induced_matrix_rep {G ι R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι] [Semiring R] [TopologicalSpace R] (K : Subgroup G) [K.Normal]
    [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)] (o : IsOpen (K : Set G)) (ρ : K →* Matrix ι ι R) (c : Continuous ρ) : ∃ σ : G →* Matrix ((G ⧸ K) × ι) ((G ⧸ K) × ι) R, Continuous σ ∧
    (∀ s x y, ∃ t, ∀ i j, σ s (x, i) (y, j) = if x = s * y then ρ t i j else 0) ∧ ∀ (s : K) i j, σ s (1, i) (1, j) = ρ s i j := by
  classical
  obtain ⟨r, r1, r0⟩ : ∃ r : G ⧸ K → G, (∀ x, (r x : G ⧸ K) = x) ∧ r 1 = 1 := ⟨fun x => if x = 1 then 1 else x.out, fun x => by by_cases h : x = 1 <;> simp [h], by simp⟩
  let τ (s : G) : Matrix ι ι R := if h : s ∈ K then ρ ⟨s, h⟩ else 0
  have m : ∀ x s y, (r x)⁻¹ * s * r y ∈ K ↔ x = s * y := fun x s y => by
    rw [← QuotientGroup.eq_one_iff]; simp [r1, mul_assoc, inv_mul_eq_one]
  have t : ∀ a, ∀ b ∈ K, τ a * τ b = τ (a * b) := fun a b h => by
    by_cases k : a ∈ K
    · simp only [τ, dif_pos h, dif_pos k, dif_pos (K.mul_mem k h), ← map_mul]; rfl
    · simp [τ, k, K.mul_mem_cancel_right h]
  have k : Continuous τ := continuous_iff_continuousAt.2 fun s => by
    by_cases h : s ∈ K
    · exact (continuousOn_iff_continuous_domRestrict.2 (c.congr fun x => by simp [τ])).continuousAt (o.mem_nhds h)
    · exact (continuousOn_const.congr fun x y => dif_neg y).continuousAt ((K.isClosed_of_isOpen o).isOpen_compl.mem_nhds h)
  refine ⟨⟨⟨fun s => of fun u v => τ ((r u.1)⁻¹ * s * r v.1) u.2 v.2, ?_⟩, fun s s' => ?_⟩, ?_, fun s x y => ?_, fun s i j => show τ ((r 1)⁻¹ * s * r 1) i j = _ by simp [τ, r0]⟩
  · ext ⟨x, i⟩ ⟨y, j⟩
    by_cases h : x = y
    · subst h
      have : τ 1 = 1 := (dif_pos K.one_mem).trans ρ.map_one
      simp [this, one_apply]
    · have : τ ((r x)⁻¹ * 1 * r y) = 0 := dif_neg (by simpa [m, -mul_one] using h)
      rw [of_apply, this]; simp [h]
  · ext ⟨x, i⟩ ⟨z, j⟩
    simp only [of_apply, mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (s' * z), ← mul_apply, t _ _ ((m _ _ _).2 rfl)]
    · simp [mul_assoc]
    · intro y _ h
      have : τ ((r y)⁻¹ * s' * r z) = 0 := dif_neg (by rwa [m])
      simp [this]
    · simp
  · exact continuous_matrix fun u v => (k.comp (by fun_prop : Continuous fun s => (r u.1)⁻¹ * s * r v.1)).matrix_elem _ _
  · by_cases h : x = s * y
    · exact ⟨⟨_, (m _ _ _).2 h⟩, fun i j => by simp [τ, m, h]⟩
    · exact ⟨1, fun i j => by simp [τ, m, h]⟩
section
variable {k a b c d : Type} [NormedField k] [IsUltrametricDist k] [Fintype b] [Fintype c]
theorem norm_mul_mul_apply_le₂ {A : Matrix a b k} {M : Matrix b c k} {B : Matrix c d k} {r : ℝ} (r0 : 0 ≤ r) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hM : ∀ i j, ‖M i j‖ ≤ r) (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j) :
    ‖(A * M * B) i j‖ ≤ r := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun x _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hB _ _)).trans (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg r0 fun y _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA _ _)).trans (hM _ _)
theorem norm_mul_mul_apply_lt_one {A : Matrix a b k} {M : Matrix b c k} {B : Matrix c d k} (hA : ∀ i j, ‖A i j‖ ≤ 1) (hM : ∀ i j, ‖M i j‖ < 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j) :
    ‖(A * M * B) i j‖ < 1 :=
  (norm_mul_mul_apply_le₂ (norm_nonneg fun u : b × c => M u.1 u.2) hA (fun i j => norm_le_pi_norm (fun u : b × c => M u.1 u.2) (i, j)) hB i j).trans_lt
    ((pi_norm_lt_iff one_pos).2 fun _ => hM _ _)
end
section
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem sn_comp_inclusion {K H : Subgroup (padicInertiaSubgroup p)} (h : K ≤ H) {ρ : H →* Matrix ι ι ℚ_[p]} {Θ} (s : IsSenOperator ρ Θ) : IsSenOperator (ρ.comp (Subgroup.inclusion h)) Θ :=
  s.imp fun _ x => ((continuous_inclusion h).tendsto' (1 : K) (1 : H) rfl).eventually x
theorem norm_apply_le_of_intertwiner (se : SenTheoryOnInertia) {K : Subgroup (padicInertiaSubgroup p)} (h2 : p ≠ 2) (o : IsOpen (K : Set (padicInertiaSubgroup p))) {ρ : K →* Matrix ι ι ℚ_[p]} {σ : K →* Matrix κ κ ℚ_[p]} {Θ Ξ} (c : Continuous ρ) (c' : Continuous σ)
    (s : IsSenOperator ρ Θ) (s' : IsSenOperator σ Ξ) (A : Matrix κ ι ℚ_[p]) (B : Matrix ι κ ℚ_[p]) (e : B * A = 1) (n : ∀ t, A * ρ t = σ t * A) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) {r : ℝ}
    (r0 : 0 ≤ r) (h : ∀ i j, ‖Ξ i j‖ ≤ r) (i j) : ‖Θ i j‖ ≤ r := by
  obtain ⟨F, nt, u⟩ := se p K h2 o
  have x := (nt.2 ι κ ρ σ c c').1 A (.of_forall n)
  rw [← ((u ι ρ c).1 _).1 s, ← ((u κ σ c').1 _).1 s'] at x
  have : Θ = bc B * Ξ * bc A := by
    rw [Matrix.mul_assoc, ← x, ← Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  rw [this]
  exact norm_mul_mul_apply_le₂ r0 (fun i j => by simpa [norm_algebraMap'] using hB i j) h (fun i j => by simpa [norm_algebraMap'] using hA i j) i j
def conjugateMatrixRep {Γ : Type} [Monoid Γ] (ρ : Γ →* Matrix ι ι ℚ_[p]) (P Q : Matrix ι ι ℚ_[p]) (h : P * Q = 1) : Γ →* Matrix ι ι ℚ_[p] where
  toFun s := P * ρ s * Q
  map_one' := by simpa using h
  map_mul' s t := by
    rw [map_mul, mul_assoc (P * ρ s), ← mul_assoc Q, ← mul_assoc Q, mul_eq_one_comm.1 h]; simp [mul_assoc]
theorem continuous_conjugateMatrixRep {Γ : Type} [Monoid Γ] [TopologicalSpace Γ] {ρ : Γ →* Matrix ι ι ℚ_[p]} (c : Continuous ρ) (P Q h) : Continuous (conjugateMatrixRep ρ P Q h) :=
  (continuous_const.mul c).mul continuous_const
omit [DecidableEq κ] in
theorem kronecker_one_mul_mul_kronecker_one_apply (A B : Matrix κ κ ℚ_[p]) (M : Matrix (κ × ι) (κ × ι) ℚ_[p]) (x y i j) :
    (A ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * M * B ⊗ₖ (1 : Matrix ι ι ℚ_[p])) (x, i) (y, j) = (A * (of fun x y => M (x, i) (y, j)) * B) x y := by
  simp [mul_apply, Fintype.sum_prod_type, one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem norm_kronecker_one_apply_le_one {A : Matrix κ κ ℚ_[p]} (h : ∀ i j, ‖A i j‖ ≤ 1) (u v) : ‖(A ⊗ₖ (1 : Matrix ι ι ℚ_[p])) u v‖ ≤ 1 := by
  obtain ⟨x, i⟩ := u
  obtain ⟨y, j⟩ := v
  rw [kroneckerMap_apply, one_apply]
  split_ifs <;> simp [h]
theorem exists_isPGroup_tm_comap (H : Subgroup (padicInertiaSubgroup p)) (h2 : p ≠ 2) (o : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ (K : OpenNormalSubgroup (padicInertiaSubgroup p)) (P : Subgroup (padicInertiaSubgroup p ⧸ K.toSubgroup)),
    K.toSubgroup ≤ H ∧ IsPGroup p P ∧ Tm (P.comap (QuotientGroup.mk' _)) := by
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
theorem lo_of_se_of_ti_of_lc (se : SenTheoryOnInertia) (ti : AdaptedBasisExists₃) (lc : LC) : InertiaRepresentationBound := by
  intro p _ H h2 o
  classical
  obtain ⟨K, P, k, hP, tm⟩ := exists_isPGroup_tm_comap H h2 o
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
  refine (norm_apply_le_of_intertwiner se h2 K.isOpen c1 (c3.comp (continuous_inclusion kt)) (sn_comp_inclusion k s) (sn_comp_inclusion kt s') (Q⁻¹.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p]) * J * 1) (1 * Jᵀ * Q.1 ⊗ₖ (1 : Matrix ι ι ℚ_[p])) ?_ (fun t => ?_)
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
theorem lp_of : SenTheoryOnInertia → AdaptedBasisExists₃ → LC → BasisFreeInertiaBound ∧ InertiaRepresentationBound := fun se ti lc => ⟨fun p _ H h2 o => by
  obtain ⟨C, A, h⟩ := lo_of_se_of_ti_of_lc se ti lc p H h2 o
  refine ⟨C, A, fun ι _ _ ρ N Θ c up s i j => ?_⟩
  obtain ⟨Q, l, q, u⟩ := ti p H ι ρ N up
  have c' := continuous_conjugateMatrixRep c _ _ Q.inv_mul
  obtain ⟨F, -, f⟩ := se p H h2 o
  have s' := ((f ι _ c').1 _).2 rfl
  have w := h ι _ N l _ c' (fun t i j => ⟨norm_mul_mul_apply_le₂ zero_le_one (fun _ _ => (q _ _).2) (up.1 t) (fun _ _ => (q _ _).1) i j, u t i j⟩) s'
  exact norm_apply_le_of_intertwiner se h2 o c c' s s' Q⁻¹.1 Q.1 Q.mul_inv (fun t => (Q.mul_inv_cancel_right _).symm) (fun _ _ => (q _ _).2) (fun _ _ => (q _ _).1) ((norm_nonneg _).trans (w i i)) w i j,
  lo_of_se_of_ti_of_lc se ti lc⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C

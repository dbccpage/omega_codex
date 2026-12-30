import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.ClassicalResults.PS
open Jacquet
variable (N : ℕ) (K : Type) [NormedField K]

def BorelSubgroup : Subgroup (GL (Fin N) K) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' a b := Matrix.BlockTriangular.mul a b
  inv_mem' {g} a := by have := g.invertible; simpa using Matrix.blockTriangular_inv_of_blockTriangular a

def Cpt [IsUltrametricDist K] : Subgroup (GL (Fin N) K) := ((NormedField.valuation (K := K)).integer.matrix (n := Fin N)).toSubmonoid.units

variable {N K} {a b g : GL (Fin N) K}

theorem mul_diag (ha : a ∈ BorelSubgroup N K) (hb : b ∈ BorelSubgroup N K) (k) : (a * b).val k k = a.val k k * b.val k k :=
  Fintype.sum_eq_single k fun _ n => n.lt_or_gt.elim (fun c => mul_eq_zero_of_left (ha c) _) fun c => mul_eq_zero_of_right _ (hb c)

theorem mem_unip : g ∈ unip N K ↔ g ∈ BorelSubgroup N K ∧ ∀ k, g.val k k = 1 :=
  ⟨fun h => ⟨fun k l c => (h k l c.le).trans (if_neg c.ne'), fun k => by simpa using h k k le_rfl⟩,
    fun h k l c => by rcases c.eq_or_lt with rfl | c; simp [h.2]; rw [if_neg c.ne']; exact h.1 c⟩

theorem reduce (P : (Fin N → K) → Fin N → Prop) (hP : ∀ x : Fin N → K, x ≠ 0 → ∃ c, x c ≠ 0 ∧ P (x · / x c) c) (g : GL (Fin N) K) :
    ∃ b ∈ BorelSubgroup N K, ∃ σ : Equiv.Perm (Fin N), ∀ k, P ((b * g).val k) (σ k) ∧ (b * g).val k (σ k) = 1 ∧ ∀ l < k, (b * g).val l (σ k) = 0 := by
  have key (s : Finset (Fin N)) : ∃ b ∈ BorelSubgroup N K, ∀ k ∈ s, ∃ c, P ((b * g).val k) c ∧ (b * g).val k c = 1 ∧ ∀ l < k, (b * g).val l c = 0 := by
    induction s using Finset.induction_on_min with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert m s lt ih =>
    obtain ⟨b, hb, H⟩ := ih
    generalize e : b * g = h at H
    obtain ⟨c, c0, hc⟩ := hP (h.val m) fun z => h.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero m (congrFun z))
    let y l := if l = m then (h.val m c)⁻¹ - 1 else if l < m then -h.val l c / h.val m c else 0
    let A : Matrix (Fin N) (Fin N) K := .of fun l k => (if l = k then 1 else 0) + if k = m then y l else 0
    have tri : A.BlockTriangular id := fun l k (n : k < l) => by simp only [A, y, Matrix.of_apply]; grind
    obtain ⟨a, ha⟩ : IsUnit A := by
      rw [A.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular tri]
      exact (Finset.prod_ne_zero_iff.2 fun k _ => by by_cases n : k = m <;> simp [A, y, n, c0]).isUnit
    have val l k : (a * h).val l k = h.val l k + y l * h.val m k := by simp [ha, A, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
    refine ⟨a * b, mul_mem (show a.val.BlockTriangular id from ha ▸ tri) hb, ?_⟩
    rw [mul_assoc, e, Finset.forall_mem_insert]
    refine ⟨⟨c, ?_⟩, fun k hk => ?_⟩
    · rw [show (a * h).val m = (h.val m · / h.val m c) by funext k; rw [val]; simp [y]; ring]
      exact ⟨hc, div_self c0, fun l n => by rw [val]; simp [y, n, n.ne, c0]⟩
    · obtain ⟨d, h1, h2, h3⟩ := H k hk
      rw [show (a * h).val k = h.val k by funext l; rw [val]; simp [y, (lt k hk).ne', (lt k hk).not_gt]]
      exact ⟨d, h1, h2, fun l n => by rw [val]; simp [h3 l n, h3 m (lt k hk)]⟩
  obtain ⟨b, hb, H⟩ := key .univ
  choose σ hσ using fun k => H k (Finset.mem_univ k)
  exact ⟨b, hb, .ofBijective σ (Function.Injective.of_lt_imp_ne fun l k n e =>
    one_ne_zero ((hσ l).2.1.symm.trans (e ▸ (hσ k).2.2 l n))).bijective_of_finite, hσ⟩

variable (N K) in
theorem bruhat : ∃ w : Equiv.Perm (Fin N) → GL (Fin N) K, (∀ σ u k l, (w σ * u * (w σ)⁻¹).val k l = u.val (σ k) (σ l)) ∧
    ∀ g, ∃ σ, ∃ b ∈ BorelSubgroup N K, ∃ u ∈ unip N K, g = b * w σ * u := by
  let w (σ : Equiv.Perm (Fin N)) : GL (Fin N) K := ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix,
    by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans], by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]⟩
  refine ⟨w, fun σ u k l => ?_, fun g => ?_⟩
  · simp only [w, Units.val_mul, Units.inv_mk, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl
  obtain ⟨b, hb, σ, h⟩ := reduce (fun x c => ∀ l < c, x l = 0) (fun x n => by
    obtain ⟨c, a, b⟩ := wellFounded_lt.has_min {c | x c ≠ 0} (Function.ne_iff.1 n)
    exact ⟨c, a, fun l lt => div_eq_zero_iff.2 (.inl (by_contra fun n => b l n lt))⟩) g
  refine ⟨σ, b⁻¹, inv_mem hb, (w σ)⁻¹ * (b * g), fun k l le => ?_, by group⟩
  generalize b * g = x at h
  obtain ⟨k, rfl⟩ := σ.surjective k
  simp only [w, Units.val_mul, Units.inv_mk, PEquiv.toMatrix_toPEquiv_mul]
  rcases le.eq_or_lt with rfl | c
  · simpa using (h k).2.1
  · simpa [c.ne'] using (h k).1 l c

variable [IsUltrametricDist K]

theorem mem_Cpt (det : ‖g.val.det‖ = 1) : g ∈ Cpt N K ↔ ∀ k l, ‖g.val k l‖ ≤ 1 := by
  obtain ⟨O, e, hO⟩ : ∃ O : Subring K, (NormedField.valuation (K := K)).integer = O ∧ ∀ x, ‖x‖ ≤ 1 ↔ x ∈ O := ⟨_, rfl, fun _ => .rfl⟩
  rw [Cpt, e, Submonoid.mem_units_iff]
  simp only [hO]
  refine ⟨fun h => h.1, fun h => ⟨h, fun k l => (hO _).1 ?_⟩⟩
  obtain ⟨A, hA⟩ : ∃ A, O.subtype.mapMatrix A = g.val := ⟨.of fun k l => ⟨g.val k l, h k l⟩, rfl⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, norm_smul, Ring.inverse_eq_inv, norm_inv, det, inv_one, one_mul, ← hA,
    ← RingHom.map_adjugate, hO]
  simp

theorem coe_integer : ((NormedField.valuation (K := K)).integer : Set K) = Metric.closedBall 0 1 :=
  Set.ext fun _ => mem_closedBall_zero_iff.symm

theorem isOpen_Cpt : IsOpen (Cpt N K : Set (GL (Fin N) K)) :=
  Submonoid.isOpen_units (IsOpen.matrix (coe_integer (K := K) ▸ IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero :))

theorem isCompact_Cpt [ProperSpace K] : IsCompact (Cpt N K : Set (GL (Fin N) K)) :=
  Submonoid.units_isCompact (IsCompact.matrix (coe_integer (K := K) ▸ isCompact_closedBall (0 : K) 1 :))

omit [IsUltrametricDist K] in
theorem isClosed_Bor : IsClosed (BorelSubgroup N K : Set (GL (Fin N) K)) := by
  change IsClosed {g : GL (Fin N) K | ∀ k l, l < k → g.val k l = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem k l) continuous_const

theorem iwasawa (g : GL (Fin N) K) : ∃ b ∈ BorelSubgroup N K, b * g ∈ Cpt N K := by
  obtain ⟨b, hb, σ, h⟩ := reduce (fun x _ => ∀ l, ‖x l‖ ≤ 1) (fun x n => by
    obtain ⟨d, hd⟩ := Function.ne_iff.1 n
    have : Nonempty _ := ⟨d⟩
    obtain ⟨c, hc⟩ := Finite.exists_max (‖x ·‖)
    exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 hd).trans_le (hc d)), fun l => (norm_div _ _).trans_le (div_le_one_of_le₀ (hc l) (norm_nonneg _))⟩) g
  refine ⟨b, hb, (mem_Cpt ?_).2 fun k => (h k).1⟩
  generalize b * g = x at h
  have := (Matrix.det_of_lowerTriangular (x.val.submatrix id σ) fun l k n => (h k).2.2 l n).trans (Finset.prod_eq_one fun k _ => (h k).2.1)
  rw [Matrix.det_permute'] at this
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e] using congrArg norm this

variable (N) in
theorem exists_filtration [ProperSpace K] {π : K} (ne : π ≠ 0) (lt : ‖π‖ < 1) : ∃ U : ℤ → Subgroup (GL (Fin N) K), Monotone U ∧
    (∀ m, IsCompact (U m : Set (GL (Fin N) K))) ∧ (∀ u, u ∈ unip N K ↔ ∃ m, u ∈ U m) ∧ (∀ S ∈ 𝓝 (1 : GL (Fin N) K), ∃ m, ↑(U m) ⊆ S) ∧
    ∀ m n, ∃ t, ∀ u, diag t * u * (diag t)⁻¹ ∈ U n ↔ u ∈ U m := by
  have pos := norm_pos_iff.2 ne
  let Un : Subgroup (GL (Fin N) K) :=
    { carrier := unip N K
      one_mem' := fun _ _ _ => rfl
      mul_mem' := fun a b => by rw [mem_unip] at *; exact ⟨mul_mem a.1 b.1, fun k => by rw [mul_diag a.1 b.1, a.2, b.2, mul_one]⟩
      inv_mem' := fun {g} a => by
        have a := mem_unip.1 a
        exact mem_unip.2 ⟨inv_mem a.1, fun k => by simpa [a.2] using (mul_diag a.1 (inv_mem a.1) k).symm⟩ }
  have cj (t : Fin N → Kˣ) u k l : (diag t * u * (diag t)⁻¹).val k l = t k * u.val k l / t l := by
    rw [← map_inv, Units.val_mul, Units.val_mul, coe_diag, coe_diag]; simp [div_eq_mul_inv]
  have cu (t : Fin N → Kˣ) u : diag t * u * (diag t)⁻¹ ∈ Un ↔ u ∈ Un := forall₃_congr fun k l _ => by
    rw [cj]; split_ifs with e <;> simp [e]
  let τ (k : Fin N) : Kˣ := .mk0 π ne ^ (-k.1 : ℤ)
  let U (m : ℤ) := Un ⊓ (Cpt N K).comap (MulAut.conj (diag (τ ^ m))).toMonoidHom
  have mem m u : u ∈ U m ↔ u ∈ unip N K ∧ ∀ k l, k < l → ‖u.val k l‖ ≤ (‖π‖ ^ (k.1 - l.1 : ℤ)) ^ m := and_congr_right fun h => by
    have h' := mem_unip.1 ((cu (τ ^ m) u).2 h)
    refine (mem_Cpt (g := diag (τ ^ m) * u * (diag (τ ^ m))⁻¹) (by rw [Matrix.det_of_upperTriangular h'.1]; simp only [h'.2]; simp)).trans
      (forall₂_congr fun k l => ?_)
    rcases lt_or_ge k l with c | c
    · rw [imp_iff_right c, ← div_le_one (a := ‖u.val k l‖) (by positivity), cj]
      refine Eq.to_iff (congrArg (· ≤ (1 : ℝ)) ?_)
      simp [τ, zpow_sub₀ pos.ne', div_zpow]; field_simp
    · rw [(cu (τ ^ m) u).2 h k l c]; split_ifs <;> simp [c.not_gt]
  have gt {k l : Fin N} (c : k < l) : 1 < ‖π‖ ^ (k.1 - l.1 : ℤ) := one_lt_zpow_of_neg₀ pos lt (by omega)
  have mono : Monotone U := fun m n le u h => (mem _ _).2 (((mem _ _).1 h).imp_right fun h k l c => (h k l c).trans (zpow_le_zpow_right₀ (gt c).le le))
  have cpt m : IsCompact (U m : Set (GL (Fin N) K)) := by
    refine (((Homeomorph.mulLeft (diag (τ ^ m))).trans (.mulRight (diag (τ ^ m))⁻¹)).isCompact_preimage.2 isCompact_Cpt).inter_left (s := unip N K) ?_
    simp only [unip, Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_eq (Units.continuous_val.matrix_elem k l) continuous_const
  refine ⟨U, mono, cpt, fun u => ⟨fun h => ?_, fun ⟨_, h⟩ => h.1⟩, fun S hS => ?_, fun m n => ⟨(τ ^ n)⁻¹ * τ ^ m, fun u => and_congr (cu _ _) ?_⟩⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun k => eventually_all.2 fun l => eventually_all.2 fun c : k < l =>
      (tendsto_pow_atTop_atTop_of_one_lt (gt c)).eventually_ge_atTop ‖u.val k l‖).exists
    exact ⟨m, (mem _ _).2 ⟨h, by simpa using hm⟩⟩
  · refine exists_subset_nhds_of_isCompact (SetLike.coe_mono.comp mono).directed_ge cpt (mem_nhdsSet_iff_forall.2 fun u hu => ?_)
    have h m := (mem m u).1 (Set.mem_iInter.1 hu m)
    convert hS
    ext k l
    rcases le_or_gt l k with c | c
    · exact (h 0).1 k l c
    simpa [c.ne] using ge_of_tendsto' (b := ‖u.val k l‖) (tendsto_pow_atTop_atTop_of_one_lt (gt c)).inv_tendsto_atTop
      fun m => by simpa using (h (-m)).2 k l c
  · change diag (τ ^ n) * _ * (diag (τ ^ n))⁻¹ ∈ Cpt N K ↔ diag (τ ^ m) * u * (diag (τ ^ m))⁻¹ ∈ Cpt N K
    simp [mul_assoc]

end ArtinSoluble.ClassicalResults.PS

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Submodule Filter Topology Polynomial
section
variable {C V B : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup B] [Module C B] (ι : B →ₗ[C] End C V) (K : Submodule C B)
def fdZ : ℕ → Submodule C V
  | 0 => ⊥
  | n + 1 => ⨅ b ∈ K, (fdZ n).comap (ι b)
variable {ι K}
theorem fd_z {n v} : v ∈ fdZ ι K (n + 1) ↔ ∀ b ∈ K, ι b v ∈ fdZ ι K n := by simp only [fdZ, Submodule.mem_iInf]; rfl
theorem fd_st {δ : End C V} (h : ∀ b ∈ K, ∃ b' ∈ K, δ * ι b - ι b * δ = ι b') {n v} (m : v ∈ fdZ ι K n) : δ v ∈ fdZ ι K n := by
  induction n generalizing v with
  | zero => obtain rfl : v = 0 := m; simp
  | succ n i => exact fd_z.2 fun b o => (h b o).elim fun b' e => by simpa [← e.2] using sub_mem (i (fd_z.1 m b o)) (fd_z.1 m b' e.1)
theorem finiteDimensional_wordAnnihilator [FiniteDimensional C B] (h : FiniteDimensional C (fdZ ι ⊤ 1)) (n) : FiniteDimensional C (fdZ ι ⊤ n) := by
  induction n with
  | zero => exact inferInstanceAs (FiniteDimensional C (⊥ : Submodule C V))
  | succ n i => exact Module.Finite.iff_fg.2 (fg_of_fg_map_of_fg_inf_ker ι.flip (Module.Finite.iff_fg.1 (finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.llcomp C B _ V (fdZ ι ⊤ n).subtype)) (by
      rintro _ ⟨v, m, rfl⟩; exact ⟨(ι.flip v).codRestrict _ fun b => fd_z.1 m b trivial, rfl⟩))) (Module.Finite.iff_fg.1 (finiteDimensional_of_le (S₂ := fdZ ι ⊤ 1) fun v m => fd_z.2 fun b _ => LinearMap.congr_fun m.2 b)))
theorem fd_dec [IsAlgClosed C] {σ : End C V} {T P : Submodule C V} [FiniteDimensional C T] (s : ∀ v ∈ T, σ v ∈ T) (h : ∀ μ, ∀ v ∈ T, v ∈ σ.maxGenEigenspace μ → v ∈ P) : T ≤ P := fun v m =>
  (End.iSup_maxGenEigenspace_eq_top (σ.restrict s)).ge.trans (iSup_le (a := P.comap T.subtype) fun μ u o => h μ u u.2 ((End.genEigenspace_restrict σ T ⊤ μ s).le o)) (mem_top (x := ⟨v, m⟩))
theorem fd_wt (σ : End C V) (T : Submodule C V) [FiniteDimensional C T] : {μ | ∃ v ∈ T, v ≠ 0 ∧ v ∈ σ.maxGenEigenspace μ}.Finite := by
  choose v a b c using fun μ : {μ | ∃ v ∈ T, v ≠ 0 ∧ v ∈ σ.maxGenEigenspace μ} => μ.2
  exact (LinearIndependent.of_comp T.subtype (v := fun μ => ⟨v μ, a μ⟩) ((σ.independent_maxGenEigenspace.comp Subtype.val_injective).linearIndependent _ c b)).finite
theorem fd_sh {σ : End C V} {τ : End C B} (h : ∀ b, σ * ι b - ι b * σ = ι (τ b)) {α μ : C} {b v} (u : b ∈ τ.maxGenEigenspace α) (w : v ∈ σ.maxGenEigenspace μ) : ι b v ∈ σ.maxGenEigenspace (μ + α) := by
  rw [End.mem_maxGenEigenspace] at u w
  obtain ⟨m, u⟩ := u
  obtain ⟨r, w⟩ := w
  induction m generalizing b r v with
  | zero => obtain rfl : b = 0 := u; simp
  | succ m i =>
    induction r generalizing v with
    | zero => obtain rfl : v = 0 := w; simp
    | succ r j =>
      obtain ⟨k, e⟩ := (End.mem_maxGenEigenspace ..).1 (add_mem (i (b := (τ - α • 1) b) u _ w) (j (v := (σ - μ • 1) v) w))
      refine (End.mem_maxGenEigenspace ..).2 ⟨k + 1, (congrArg _ (?_ : (σ - (μ + α) • 1) (ι b v) = _)).trans e⟩
      simp [← h, add_smul]; abel
variable (hc : ∀ b b', Commute (ι b) (ι b'))
include hc
theorem fd_s1 (b) {n v} (m : v ∈ fdZ ι K n) : ι b v ∈ fdZ ι K n := fd_st (fun b' _ => ⟨0, zero_mem _, by simp [(hc b b').eq]⟩) m
theorem wordAnnihilator_mono : Monotone (fdZ ι K) := monotone_nat_of_le_succ fun _ _ m => fd_z.2 fun b _ => fd_s1 hc b m
theorem mem_wordAnnihilator_top_add {ω : B} (h : ∀ b, ∃ c : C, b - c • ω ∈ K) (n r : ℕ) {v} (m : v ∈ fdZ ι K n) (z : (ι ω ^ r) v = 0) : v ∈ fdZ ι ⊤ (n + r) := by
  induction n generalizing r v with
  | zero => obtain rfl : v = 0 := m; simp
  | succ n i =>
    induction r generalizing v with
    | zero => obtain rfl : v = 0 := z; simp
    | succ r j =>
      refine fd_z.2 fun b _ => (h b).elim fun c o => ?_
      have := i (r + 1) (fd_z.1 m _ o) (by rw [← End.mul_apply, ((hc _ _).pow_left _).eq, End.mul_apply, z, map_zero])
      rw [← add_assoc, add_right_comm] at this
      simpa using add_mem this (smul_mem _ c (j (fd_s1 hc ω m) z))
set_option maxHeartbeats 600000 in
theorem fd_alg [IsAlgClosed C] [CharZero C] [FiniteDimensional C B] {σ : End C V} {τ : End C B} (h : ∀ b, σ * ι b - ι b * σ = ι (τ b)) {x : Dual C B} {e : C} (hx : ∀ b, x (τ b) = e * x b) {φ : C →+ C} (φe : φ e = 1)
    (nil : ∀ v, ∃ j, v ∈ fdZ ι ⊤ j) (f1 : FiniteDimensional C (fdZ ι ⊤ 1)) (n : ℕ) : ∃ T ≤ fdZ ι x.ker n, FiniteDimensional C T ∧ (∀ v ∈ T, σ v ∈ T) ∧ ∀ δ : End C V, (∀ b, Commute δ (ι b)) →
      (∀ j, ∃ (L : List C) (b : B), (∀ κ ∈ L, ∃ m : ℕ, φ κ = m) ∧ ∀ v ∈ fdZ ι ⊤ j, L.foldr (fun κ A => A * σ - σ * A - κ • A) δ v = ι b v) → (∀ v ∈ T, δ v = 0) → ∀ v ∈ fdZ ι x.ker n, δ v = 0 := by
  classical
  obtain ⟨ω, w1, w2⟩ : ∃ ω ∈ τ.maxGenEigenspace e, ∀ b, ∃ c : C, b - c • ω ∈ x.ker := by
    by_cases o : ∃ μ, ∃ v ∈ τ.maxGenEigenspace μ, x v ≠ 0
    · obtain ⟨μ, v, m, o⟩ := o
      obtain ⟨k, a⟩ := (End.mem_maxGenEigenspace ..).1 m
      have (k : ℕ) : x (((τ - μ • 1) ^ k) v) = (e - μ) ^ k * x v := by
        induction k with
        | zero => simp
        | succ k i => simp [pow_succ', hx, i]; ring
      obtain rfl : e = μ := sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 ((this k).symm.trans (by rw [a, map_zero]))).resolve_right o)).1
      exact ⟨v, m, fun b => ⟨x b / x v, by simp [o]⟩⟩
    · push Not at o
      exact ⟨0, zero_mem _, fun b => ⟨0, by simpa using fd_dec (σ := τ) (T := ⊤) (P := x.ker) (by simp) (fun μ v _ => o μ v) (mem_top (x := b))⟩⟩
  have fi := finiteDimensional_wordAnnihilator f1
  let T j := fdZ ι ⊤ j ⊓ fdZ ι x.ker n
  have s0 {j v} (m : v ∈ fdZ ι ⊤ j) : σ v ∈ fdZ ι ⊤ j := fd_st (fun b _ => ⟨_, Submodule.mem_top, h b⟩) m
  have st j v (m : v ∈ T j) : σ v ∈ T j := ⟨s0 m.1, fd_st (fun b o => ⟨_, (hx b).trans (by rw [o, mul_zero]), h b⟩) m.2⟩
  obtain ⟨M, hM⟩ := (((fd_wt σ (fdZ ι ⊤ (n + 1))).image2 (fun a b => φ (a - b)) (fd_wt σ (fdZ ι ⊤ (n + 1)))).preimage (Nat.cast_injective (R := C)).injOn).bddAbove
  obtain ⟨J, hJ⟩ := IsArtinian.monotone_stabilizes (R := C) (M := B) ⟨fun j => OrderDual.toDual (⨅ v ∈ T j, (ι.flip v).ker), fun i j l => show ⨅ v ∈ T j, (ι.flip v).ker ≤ ⨅ v ∈ T i, (ι.flip v).ker from biInf_mono (inf_le_inf_right _ (wordAnnihilator_mono hc l))⟩
  refine ⟨T (J + n + M + 1), inf_le_right, inferInstance, st _, fun δ c ps z v m => (nil v).elim fun j o => ?_⟩
  suffices ∀ j, T (J + n + M + 1 + j) ≤ δ.ker from this j ⟨wordAnnihilator_mono hc le_add_self o, m⟩
  intro j
  induction j with
  | zero => exact z
  | succ j ih =>
  generalize hj : J + n + M + 1 + j = j at ih
  rw [← add_assoc, hj]
  obtain ⟨L, b, l1, l2⟩ := ps (j + 1)
  have kl {E : Submodule C V} (s : ∀ v ∈ E, σ v ∈ E) (z : E ≤ δ.ker) (L : List C) : ∀ v ∈ E, L.foldr (fun κ A => A * σ - σ * A - κ • A) δ v = 0 := by
    induction L with
    | nil => exact z
    | cons κ L i => exact fun v m => by simp [i v m, i _ (s v m)]
  have b0 : b ∈ ⨅ v ∈ T (j + 1), (ι.flip v).ker := (show ⨅ v ∈ T j, (ι.flip v).ker = ⨅ v ∈ T (j + 1), (ι.flip v).ker from (hJ j (by omega)).symm.trans (hJ (j + 1) (by omega))).le (by
    simp only [Submodule.mem_iInf]; exact fun v m => (l2 v (wordAnnihilator_mono hc (Nat.le_succ j) m.1)).symm.trans (kl (st j) ih L v m))
  simp only [Submodule.mem_iInf] at b0
  refine fd_dec (st _) fun μ v m w => ((End.mem_maxGenEigenspace ..).1 w).elim fun r a => ?_
  induction r generalizing v with
  | zero => obtain rfl : v = 0 := a; simp
  | succ r i =>
  have k2 := kl (E := T (j + 1) ⊓ ((σ - μ • 1) ^ r).ker) (fun u o => ⟨st _ u o.1, show ((σ - μ • 1) ^ r * σ) u = 0 by
    rw [(((Commute.refl σ).sub_left ((Commute.one_left σ).smul_left μ)).pow_left r).eq, End.mul_apply, o.2, map_zero]⟩) fun u o => i u o.1 ((End.mem_maxGenEigenspace ..).2 ⟨r, o.2⟩) o.2
  by_contra d0
  have (L : List C) : L.foldr (fun κ A => A * σ - σ * A - κ • A) δ v ∈ fdZ ι ⊤ 1 ∧ (L.foldr (fun κ A => A * σ - σ * A - κ • A) δ v = 0 → ∃ κ ∈ L, ∃ u ∈ fdZ ι ⊤ (n + 1), u ≠ 0 ∧ u ∈ σ.maxGenEigenspace (μ - κ)) := by
    induction L with
    | nil => exact ⟨fd_z.2 fun b _ => (LinearMap.congr_fun (c b).eq v).symm.trans (ih ⟨fd_z.1 m.1 b trivial, fd_s1 hc b m.2⟩), fun o => absurd o d0⟩
    | cons κ L q =>
      have := k2 L ((σ - μ • 1) v) ⟨sub_mem (st _ v m) (smul_mem _ μ m), a⟩
      generalize hA : L.foldr (fun κ A => A * σ - σ * A - κ • A) δ = A at q this
      have e : (A * σ - σ * A - κ • A) v = -(σ - (μ - κ) • 1) (A v) := by
        simp [sub_eq_zero] at this; simp [this, sub_smul]; abel
      rw [List.foldr_cons, hA, e]
      refine ⟨neg_mem (sub_mem (s0 q.1) (smul_mem _ _ q.1)), fun o => ?_⟩
      by_cases z : A v = 0
      · exact (q.2 z).imp fun _ t => ⟨List.mem_cons_of_mem _ t.1, t.2⟩
      · exact ⟨κ, List.mem_cons_self, _, wordAnnihilator_mono hc le_add_self q.1, z, (End.mem_maxGenEigenspace ..).2 ⟨1, by simpa using neg_eq_zero.1 o⟩⟩
  obtain ⟨κ, k1, u⟩ := (this L).2 ((l2 v m.1).trans (b0 v m))
  obtain ⟨a, ha⟩ := l1 κ k1
  have pw (r : ℕ) : (ι ω ^ r) v ∈ fdZ ι x.ker n ∧ (ι ω ^ r) v ∈ σ.maxGenEigenspace (μ + r • e) ∧ (ι ω ^ r) v ∈ fdZ ι ⊤ (j + 1 - r) := by
    induction r with
    | zero => rw [zero_smul, add_zero]; exact ⟨m.2, w, m.1⟩
    | succ r q =>
      rw [pow_succ', succ_nsmul, ← add_assoc]
      exact ⟨fd_s1 hc _ q.1, fd_sh h w1 q.2.1, fd_z.1 (wordAnnihilator_mono hc (by omega) q.2.2) _ trivial⟩
  have ex : ∃ r, (ι ω ^ (r + 1)) v = 0 := ⟨j, by simpa [fdZ] using (pw (j + 1)).2.2⟩
  have r1 := Nat.find_spec ex
  have lt : M < Nat.find ex := not_le.1 fun l => d0 (ih ⟨wordAnnihilator_mono hc (by omega) (mem_wordAnnihilator_top_add hc w2 n _ m.2 r1), m.2⟩)
  have r0 := Nat.find_min ex (Nat.sub_lt (Nat.zero_lt_of_lt lt) one_pos)
  generalize Nat.find ex = r at r0 r1 lt
  rw [Nat.sub_add_cancel (by omega)] at r0
  have := hM (a := r + a) ⟨_, ⟨_, mem_wordAnnihilator_top_add hc w2 n 1 (pw r).1 (by rwa [pow_succ'] at r1), r0, (pw r).2.1⟩, _, u, by simp [-nsmul_eq_mul, φe, ha]⟩
  omega
end
theorem exists_eq_on_and_pow_apply_eq_zero {C G D I : Type} [NontriviallyNormedField C] [CompleteSpace C] [AddCommGroup G] [Module C G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul C G] [T2Space G] [AddCommGroup D] [Module C D] [Finite I]
    (δ : D →ₗ[C] End C G) (σ : End C G) (F : I → G) (fi : ∀ i, FiniteDimensional C (δ.flip (F i)).range) (lm : ∀ d, ∃ a : ℕ → D, ∀ f, Tendsto (fun n => δ (a n) f) atTop (𝓝 ((δ d * σ - σ * δ d) f)))
    (H S : Set G) (hH : ∀ f, f ∈ H ↔ ∀ d, (∀ i, δ d (F i) = 0) → δ d f = 0) (sF : ∀ i, σ (F i) ∈ H) (le : S ⊆ H) (st : ∀ f ∈ S, σ f ∈ S) (c : C) (T : End C (End C G)) (hT : ∀ A, T A = c • (σ * A - A * σ) + A)
    (d₀ : D) (h0 : ∀ f ∈ S, T (δ d₀) f = 0) : ∃ (d : D) (m : ℕ), (∀ f ∈ S, δ d f = δ d₀ f) ∧ ∀ f ∈ H, (T ^ (m + 1)) (δ d) f = 0 := by
  let ρ : D →ₗ[C] I → G := LinearMap.pi fun i => δ.flip (F i)
  have : FiniteDimensional C ρ.range := have := Module.Finite.iff_fg.2 (fg_pi fun i => Module.Finite.iff_fg.1 (fi i)); finiteDimensional_of_le (S₂ := pi Set.univ fun i => (δ.flip (F i)).range) (by rintro _ ⟨d, rfl⟩ i -; exact ⟨d, rfl⟩)
  have := ρ.quotKerEquivRange.symm.finiteDimensional
  have s1 d : ∃ d', ∀ f ∈ H, δ d' f = (δ d * σ - σ * δ d) f := by
    obtain ⟨a, ha⟩ := lm d
    have t : Tendsto (fun n => ρ (a n)) atTop (𝓝 _) := tendsto_pi_nhds.2 fun i => ha (F i)
    obtain ⟨d', e⟩ := ρ.range.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun n => ⟨a n, rfl⟩)
    refine ⟨d', fun f m => tendsto_nhds_unique ?_ (ha f)⟩
    have := ((ρ.ker.liftQ (δ.flip f) (fun d o => (hH f).1 m d (congrFun o)) ∘ₗ ρ.quotKerEquivRange.symm.toLinearMap).continuous_of_finiteDimensional.tendsto ⟨ρ d', d', rfl⟩).comp
      (f := fun n => ⟨ρ (a n), a n, rfl⟩) (tendsto_subtype_rng.2 (e ▸ t))
    have k d : ρ.quotKerEquivRange.symm ⟨ρ d, d, rfl⟩ = ρ.ker.mkQ d := ρ.quotKerEquivRange_symm_apply_image d _
    simp only [Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe, k] at this
    exact this
  have s2 f (m : f ∈ H) : σ f ∈ H := (hH _).2 fun d o => (s1 d).elim fun d' e => by
    have := (hH f).1 m d' fun i => (e _ ((hH _).2 fun _ t => t i)).trans (by simp [o, (hH _).1 (sF i) d o])
    simpa [e f m, (hH f).1 m d o] using this
  let N (S : Set G) : Submodule C (End C G) := ⨅ f ∈ S, (LinearMap.applyₗ f).ker
  have mN S A : A ∈ N S ↔ ∀ f ∈ S, A f = 0 := by simp [N]
  have sN {S} (h : ∀ f ∈ S, σ f ∈ S) : N S ≤ (N S).comap T := fun A m => (mN _ _).2 fun f o => by simp [hT, (mN _ _).1 m f o, (mN _ _).1 m _ (h f o)]
  have sP (q : C[X]) : aeval T q (δ d₀) ∈ δ.range ⊔ N H := aeval_apply_smul_mem_of_le_comap (mem_sup_left (LinearMap.mem_range_self δ d₀)) q T (sup_le (by
    rintro _ ⟨d, rfl⟩
    obtain ⟨d', e⟩ := s1 d
    exact mem_sup.2 ⟨_, ⟨d - c • d', rfl⟩, _, (mN _ _).2 fun f m => by simp [hT, e f m, smul_sub]; abel, add_sub_cancel _ _⟩) ((sN s2).trans (comap_mono le_sup_right)))
  obtain ⟨q, q0, hq⟩ : ∃ q ≠ (0 : C[X]), aeval T q (δ d₀) ∈ N H := by
    by_contra! z
    refine Polynomial.not_finite (R := C) (.of_injective (((N H).mkQ ∘ₗ LinearMap.applyₗ (δ d₀) ∘ₗ (aeval T).toLinearMap).codRestrict (ρ.ker.liftQ ((N H).mkQ ∘ₗ δ) fun d o =>
      (Submodule.Quotient.mk_eq_zero _).2 ((mN _ _).2 fun f m => (hH f).1 m d (congrFun o))).range fun q => ?_) ((injective_iff_map_eq_zero _).2 fun q o => by_contra fun n => z q n ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val o))))
    obtain ⟨_, ⟨d, rfl⟩, A, m, e⟩ := mem_sup.1 (sP q)
    exact ⟨ρ.ker.mkQ d, (Submodule.Quotient.eq _).2 (show δ d - aeval T q (δ d₀) ∈ _ by simpa [← e] using m)⟩
  obtain ⟨r, e, r0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 0
  generalize rootMultiplicity 0 q = m at e
  rw [map_zero, sub_zero] at e r0
  rw [X_dvd_iff] at r0
  obtain ⟨_, ⟨d, rfl⟩, A, a, b⟩ := mem_sup.1 (sP r)
  refine ⟨(r.coeff 0)⁻¹ • d, m, fun f o => ?_, (mN _ _).1 ?_⟩
  · have := (mN _ _).1 (aeval_apply_smul_mem_of_le_comap ((mN _ _).2 h0) r.divX T (sN st)) f o
    have k := LinearMap.congr_fun b f
    rw [← divX_mul_X_add r] at k
    simp [(mN _ _).1 a f (le o), this] at k
    simp [k, r0]
  · rw [map_smul, map_smul, pow_succ', eq_sub_of_add_eq b]
    refine smul_mem _ _ (sN s2 ?_)
    simpa [e] using sub_mem hq (aeval_apply_smul_mem_of_le_comap a (X ^ m) T (sN s2))
end ProPGrothendieck.SO.F

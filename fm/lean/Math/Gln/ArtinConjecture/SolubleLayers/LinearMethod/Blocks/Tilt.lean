import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.FixedFields
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_inertia_subset {s : Set (Weil p)} (h : s ∈ 𝓝 1) :
    ∃ K : PField p, FiniteDimensional ℚ_[p] K ∧ Normal ℚ_[p] K ∧ (inertia K : Set (Weil p)) ⊆ s := by
  obtain ⟨t, ht, sub⟩ := (mem_nhds_subtype (weilPairs p : Set (PadicAbsoluteGaloisGroup₂ p × Multiplicative ℤ)) (1 : weilPairs p) s).1 h
  obtain ⟨a, ha, b, hb, ab⟩ := (mem_nhds_prod_iff (x := (1 : PadicAbsoluteGaloisGroup₂ p)) (y := (1 : Multiplicative ℤ))).1 ht
  obtain ⟨K, k1, k2, k3⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).1 ha
  exact ⟨K, k1, k2, fun w hw => sub (ab ⟨k3 hw.1, (show w.1.2 = 1 from hw.2) ▸ mem_of_mem_nhds hb⟩)⟩

variable {H : Subgroup (Weil p)} (hH : H ≤ cycKer p) {V : Subgroup H} (hV : IsOpen (V : Set H))
include hH hV

theorem separate' {s : H} (h : ∀ x : Cfl p, (∀ w ∈ V, w.1 • x = x) → s.1 • x = x) : s ∈ V := by
  obtain ⟨t, ht, sub⟩ := (mem_nhds_subtype (H : Set (Weil p)) (1 : H) V).1 (hV.mem_nhds V.one_mem)
  obtain ⟨K, k1, k2, k3⟩ := exists_inertia_subset ht
  have : K.fixingSubgroup.Normal := K.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  let U := V.map (gal.toMonoidHom.comp H.subtype) ⊔ K.fixingSubgroup
  have := separate U (Subgroup.isOpen_mono le_sup_right K.fixingSubgroup_isOpen) (hH s.2) fun x hx =>
    h x fun w hw => hx _ (hH w.2) (Subgroup.mem_sup_left ⟨w, hw, rfl⟩)
  obtain ⟨_, ⟨v, hv, rfl⟩, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 this
  have : v⁻¹ * s ∈ V := sub (k3 ⟨show gal (v.1⁻¹ * s.1) ∈ K.fixingSubgroup by
    rw [map_mul, map_inv, ← e]; exact (inv_mul_cancel_left (gal v.1) n).symm ▸ hn, (hH (v⁻¹ * s).2).1⟩)
  simpa using mul_mem hv this

variable [Fintype (H ⧸ V)]

theorem exists_galois_basis [DecidableEq (H ⧸ V)] {c : ℝ} (c1 : 1 < c) : ∃ e f : Matrix (H ⧸ V) (H ⧸ V) (Cfl p), e * f = 1 ∧
    ∀ q i, ‖e q i‖ ≤ c ∧ ‖f i q‖ ≤ c ∧ ∀ h : H, e (h • q) i = h.1 • e q i ∧ f i (h • q) = h.1 • f i q := by
  let A : Submonoid (H ⧸ V → Cfl p) :=
    { carrier := {a | ∀ (h : H) q, a (h • q) = h.1 • a q}
      one_mem' := fun _ _ => (smul_one _).symm
      mul_mem' := fun a b h q => by rw [Pi.mul_apply, a, b, Pi.mul_apply, smul_mul'] }
  have inj : Function.Injective fun q => (Pi.evalMonoidHom _ q).comp A.subtype := fun q r e => by
    induction q using QuotientGroup.induction_on with | H s => ?_
    induction r using QuotientGroup.induction_on with | H t => ?_
    refine QuotientGroup.eq.2 (separate' hH hV fun x hx => ?_)
    have : s.1 • x = t.1 • x := DFunLike.congr_fun e ⟨Quotient.lift (fun g : H => g.1 • x) fun a b h => by
      simpa [mul_smul, inv_smul_eq_iff, eq_comm (a := a.1 • x)] using hx _ (QuotientGroup.leftRel_apply.1 h),
      fun h q => QuotientGroup.induction_on q fun g => mul_smul h.1 g.1 x⟩
    simp [mul_smul, ← this]
  have sp := span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom A (Cfl p)).comp _ inj)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (H ⧸ V) (Cfl p) (H ⧸ V → Cfl p), ∀ i, b i ∈ A := by
    let b := Module.Basis.ofSpan sp.ge
    refine ⟨b.reindex (b.indexEquiv (Pi.basisFun _ _)), fun i => ?_⟩
    rw [Module.Basis.reindex_apply]
    obtain ⟨a, ha⟩ := Module.Basis.ofSpan_subset sp.ge ⟨(b.indexEquiv (Pi.basisFun _ _)).symm i, rfl⟩
    exact ha ▸ a.2
  let e : Matrix (H ⧸ V) (H ⧸ V) (Cfl p) := .of fun q i => b i q
  obtain ⟨f, ef⟩ := (Matrix.linearIndependent_cols_iff_isUnit (A := e)).1 b.linearIndependent |>.exists_right_inv
  have he (h : H) (q i) : e (h • q) i = h.1 • e q i := hb i h q
  have hf (h : H) (q i) : f i (h • q) = h.1 • f i q := by
    have : e * .of (fun i q => h.1⁻¹ • f i (h • q)) = 1 := by
      ext q r
      have := congrArg (h.1⁻¹ • ·) (congrFun₂ ef (h • q) (h • r))
      simpa [Matrix.mul_apply, Finset.smul_sum, he, Matrix.one_apply] using this
    exact inv_smul_eq_iff.1 (congrFun₂ (Matrix.right_inv_eq_right_inv this ef) i q)
  clear_value e
  obtain ⟨M, hM⟩ := (Set.finite_range fun z : (H ⧸ V) × (H ⧸ V) => max ‖e z.1 z.2‖ ‖f z.1 z.2‖).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M c1
  let r : Cfl p →+* Cfl p := (iterateFrobeniusEquiv (Cfl p) p n).symm
  have r1 (x : Cfl p) : r x ^ p ^ n = x := (iterateFrobeniusEquiv (Cfl p) p n).apply_symm_apply x
  have r2 (w : Weil p) (x : Cfl p) : r (w • x) = w • r x := (pow_inj n).1 (by rw [← smul_pow', r1, r1])
  have r3 {x : Cfl p} (h : ‖x‖ ≤ M) : ‖r x‖ ≤ c := le_of_pow_le_pow_left₀ (NeZero.ne (p ^ n)) (by linarith) (by
    rw [← norm_pow, r1]; exact h.trans (hn.le.trans (pow_le_pow_right₀ c1.le (self_le_prime_pow n))))
  exact ⟨e.map r, f.map r, by rw [← Matrix.map_mul, ef]; simp, fun q i => ⟨r3 (le_of_max_le_left (hM ⟨(q, i), rfl⟩)),
    r3 (le_of_max_le_right (hM ⟨(i, q), rfl⟩)), fun h => by simp only [Matrix.map_apply, he, hf, r2, and_self]⟩⟩

theorem exists_trace {c : ℝ} (c1 : 1 < c) :
    ∃ y : H ⧸ V → Cfl p, ∑ q, y q = 1 ∧ ∀ q, ‖y q‖ ≤ c ∧ ∀ h : H, y (h • q) = h.1 • y q := by
  classical
  have c0 := one_pos.trans c1
  obtain ⟨e, f, ef, h⟩ := exists_galois_basis hH hV (c := √c) (Real.lt_sqrt_of_sq_lt (by simpa))
  refine ⟨fun q => f (1 : H) q * e q (1 : H), ?_, fun q => ⟨?_, fun g => ?_⟩⟩
  · rw [← Matrix.mul_apply, mul_eq_one_comm.1 ef, Matrix.one_apply_eq]
  · rw [norm_mul, ← Real.mul_self_sqrt c0.le]
    gcongr
    exacts [(h _ _).2.1, (h _ _).1]
  · simp only [(h _ _).2.2, smul_mul']

end ArtinSoluble.L.Blk.Tilt

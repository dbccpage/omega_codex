import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Sign

open Matrix Polynomial Filter Topology

theorem eq_one_of_sum {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {d : ℕ} (hd : d ≠ 0) {ε : ι → K}
    (hε : ∀ i, ε i ^ d = 1) (h : ∑ i, (ε i - 1) = 0) (i : ι) : ε i = 1 := by
  let F := algebraicClosure ℚ K
  have : Algebra.IsAlgebraic ℚ F := algebraicClosure.isAlgebraic ℚ K
  let φ : F →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := F) (M := ℂ)).toRingHom
  let z (i : ι) : F := ⟨ε i, mem_algebraicClosure_iff'.2
    (.of_pow (Nat.pos_of_ne_zero hd) (by rw [hε]; exact isIntegral_one))⟩
  have hn (i : ι) : ‖φ (z i)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, show z i ^ d = 1 from Subtype.ext (hε i), map_one]) hd
  have hs : ∑ i, (z i - 1) = 0 := Subtype.ext (by simpa [z] using h)
  have hre : ∑ i, ((φ (z i)).re - 1) = 0 := by simpa using congr((φ $hs).re)
  have h₁ : (φ (z i)).re = 1 := sub_eq_zero.1 <| (Finset.sum_eq_zero_iff_of_nonpos fun i _ =>
    sub_nonpos.2 ((Complex.re_le_norm _).trans (hn i).le)).1 hre i (Finset.mem_univ i)
  have h₂ : φ (z i) = φ 1 := by
    rw [map_one]
    exact Complex.ext h₁ (Complex.abs_re_eq_norm.1 (by rw [h₁, hn, abs_one]))
  exact congrArg Subtype.val (φ.injective h₂)

theorem constant_eq_zero {K : Type*} [Field K] {n : ℕ} {M A : Matrix (Fin n) (Fin n) K} {a b c : K}
    (hA : (A - 1).det ≠ 0) (h : ∀ j : ℕ, (M * A ^ j).trace = a + b * c ^ j) : a = 0 ∨ a + b = 0 := by
  have hP (P : K[X]) : (M * aeval A P).trace = a * P.eval 1 + b * P.eval c := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, mul_add, trace_add, hP, hQ, eval_add]; ring
    | monomial j t =>
      rw [aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul, trace_smul, h]
      simp only [eval_monomial, smul_eq_mul, one_pow]; ring
  have h₁ : A.charpoly.eval 1 ≠ 0 := by
    rw [eval_charpoly, map_one, ← neg_sub, det_neg]
    exact mul_ne_zero (by simp) hA
  by_cases hc : 1 = c
  · have := (hP A.charpoly).symm
    rw [aeval_self_charpoly, ← hc, ← add_mul] at this
    exact .inr (by simpa [h₁] using this)
  · have := (hP (A.charpoly * (X - C c))).symm
    rw [map_mul, aeval_self_charpoly] at this
    exact .inl (by simpa [h₁, sub_eq_zero, hc] using this)

theorem eventually_mem_nhds {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsClosed F) :
    ∀ᶠ x in residual X, x ∈ F → F ∈ 𝓝 x := by
  filter_upwards [residual_of_dense_open isClosed_frontier.isOpen_compl
    (interior_eq_empty_iff_dense_compl.1 (interior_frontier hF))] with x hx hxF
  exact mem_interior_iff_mem_nhds.1 (by_contra fun h => hx ⟨subset_closure hxF, h⟩)

theorem countable_openNormal (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [IsTopologicallyFG H] :
    {N : Subgroup H | N.Normal ∧ IsOpen (N : Set H)}.Countable := by
  let _ (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  have (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  have (n : ℕ) : Finite (H →ₜ* Equiv.Perm (Fin n)) := IsTopologicallyFG.finite_hom
  refine (Set.countable_range fun f : Σ n, H →ₜ* Equiv.Perm (Fin n) => f.2.toMonoidHom.ker).mono ?_
  rintro N ⟨_, hN⟩
  have := N.quotient_finite_of_isOpen hN
  have := QuotientGroup.discreteTopology hN
  let f := (Finite.equivFin (H ⧸ N)).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (H ⧸ N) (H ⧸ N))
  have hf : Function.Injective f := fun _ _ h =>
    MulAction.toPerm_injective (β := H ⧸ N) ((Finite.equivFin (H ⧸ N)).permCongrHom.injective h)
  exact ⟨⟨_, f.comp (QuotientGroup.mk' N),
      (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk⟩,
    (MonoidHom.ker_comp_of_injective _ _ hf).trans (QuotientGroup.ker_mk' N)⟩

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {V W : Family p Φ.group} {N : Subgroup Φ.group} [N.Normal]

theorem continuous_family (hV : IsIntegralOn ρ Φ V) (hN : IsOpenIn N Φ.kernel) : Continuous (V N) := by
  obtain ⟨n, r, -, hr⟩ := hV.character N hN
  rw [funext hr]
  exact r.continuous.matrix_trace

theorem continuous_lefschetz (hV : IsIntegralOn ρ Φ V) (hN : IsOpenIn N Φ.kernel) :
    Continuous (lefschetz ρ V N) :=
  ((continuous_family hV hN).sub continuous_const).sub <| (continuous_algebraMap ℚ_[p] _).comp <|
    continuous_subtype_val.comp (ρ.multiplier.comp Φ.proj).continuous

theorem apply_out_mul (hV : IsIntegralOn ρ Φ V) (hN : IsOpenIn N Φ.kernel) (x : Φ.kernel) (e : Φ.group) :
    V N ((x : Φ.kernel ⧸ N.subgroupOf Φ.kernel).out * e) = V N (x * e) := by
  obtain ⟨n, r, h₁, hr⟩ := hV.character N hN
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf Φ.kernel) x
  simp only [hu, hr, Subgroup.coe_mul, map_mul, h₁ u.1.1 u.2, mul_one]

theorem eq_one (hV : IsIntegralOn ρ Φ V) (hW : IsIntegralOn ρ Φ W)
    (hc : ∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) (hw : HasNonzeroWeights Φ V) (hN : IsOpenIn N Φ.kernel)
    {d : ℕ} (hd : d ≠ 0) {ε : Φ.kernel ⧸ N.subgroupOf Φ.kernel → PadicAlgCl p} (hε : ∀ q, ε q ^ d = 1)
    {e₀ : Φ.group} (h : ∀ᶠ e in 𝓝 e₀, ∀ q : Φ.kernel ⧸ N.subgroupOf Φ.kernel,
      lefschetz ρ W N (q.out * e) = ε q * lefschetz ρ V N (q.out * e)) : ∀ q, ε q = 1 := by
  have := hN.finiteIndex Φ.isClosed_kernel
  have := Fintype.ofFinite (Φ.kernel ⧸ N.subgroupOf Φ.kernel)
  refine eq_one_of_sum hd hε ?_
  obtain ⟨n, r, hr, y, hy⟩ := hw N hN
  let ι : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  let c : Φ.group →* PadicAlgCl p := ι.toMonoidHom.comp (ρ.multiplier.comp Φ.proj).toMonoidHom
  have hL (U : Family p Φ.group) (x : Φ.kernel) (e : Φ.group) :
      lefschetz ρ U N (x * e) = U N (x * e) - 1 - c e := by
    rw [lefschetz, map_mul Φ.proj, show Φ.proj x = 1 from x.2, one_mul]; rfl
  have hsum (e : Φ.group) : ∑ q : Φ.kernel ⧸ N.subgroupOf Φ.kernel, W N (q.out * e) =
      ∑ q : Φ.kernel ⧸ N.subgroupOf Φ.kernel, V N (q.out * e) := by
    have hd : derived Φ.kernel 1 ≤ Φ.kernel :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _) Φ.isClosed_kernel
    have := (hW.abelian _ (.refl _) hd).trans (hV.abelian _ (.refl _) hd).symm
    rw [hW.invariants N _ hN hN.le le_rfl, hV.invariants N _ hN hN.le le_rfl] at this
    simpa [eigenspaceTrace, finsum_eq_sum_of_fintype, hN.relIndex_ne_zero Φ.isClosed_kernel]
      using congrFun this e
  set a := ∑ q, (ε q - 1)
  have hnear : ∀ᶠ e in 𝓝 e₀, ((∑ q, (ε q - 1) • r q.out) * r e).trace = a * (1 + c e) := by
    filter_upwards [h] with e he
    rw [← sub_eq_zero, ← sub_eq_zero.2 (hsum e), Finset.sum_mul, Finset.sum_mul, trace_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := he q
    rw [hL, hL] at this
    rw [Matrix.smul_mul, trace_smul, ← map_mul, ← hr, smul_eq_mul]
    linear_combination -this
  obtain ⟨H, hH⟩ := Profinite.exists_openNormal_subset
    (((continuous_const.mul continuous_id).tendsto' 1 e₀ (mul_one e₀)).eventually hnear)
  have hi := (Profinite.finiteIndex_of_isOpen H.isOpen).index_ne_zero
  by_contra ha
  have key (u : Φ.group) (hu : u ∈ H.toSubgroup) : 1 + c e₀ * c u = 0 := by
    refine mul_left_cancel₀ ha ?_
    rw [mul_zero, mul_add, mul_one]
    refine (constant_eq_zero (M := (∑ q, (ε q - 1) • r q.out) * r (e₀ * u))
      (c := c y ^ H.toSubgroup.index) (hy _ (Nat.pos_of_ne_zero hi)) fun j => ?_).resolve_left ha
    have := hH (H.toSubgroup.mul_mem hu (pow_mem (H.toSubgroup.pow_index_mem y) j))
    simpa only [Set.mem_ofPred_eq, Pi.mul_apply, id, map_mul, map_pow, mul_assoc, mul_add, mul_one]
      using this
  obtain ⟨γ, hγ⟩ := hc
  obtain ⟨u, rfl⟩ := Φ.proj_surjective γ
  have h₁ := key 1 (one_mem _)
  have h₂ := key _ (H.toSubgroup.pow_index_mem u)
  rw [map_one] at h₁
  rw [map_pow] at h₂
  have hι : Function.Injective ι := (algebraMap ℚ_[p] _).injective.comp Subtype.val_injective
  refine hγ (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hi, hι ?_⟩)
  rw [map_pow, map_one]
  change c u ^ H.toSubgroup.index = 1
  linear_combination c u ^ H.toSubgroup.index * h₁ - h₂

theorem eq_of_residual [IsTopologicallyFG Φ.kernel] (hV : IsIntegralOn ρ Φ V) (hW : IsIntegralOn ρ Φ W)
    (hc : ∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) (hw : HasNonzeroWeights Φ V) (hN : IsOpenIn N Φ.kernel)
    {d : ℕ} (hd : d ≠ 0) (h : ∀ᶠ e in residual Φ.group, ∃ N₁ ≤ N, N₁.Normal ∧ IsOpenIn N₁ Φ.kernel ∧
      ∀ x ∈ Φ.kernel, lefschetz ρ V N₁ (x * e) ^ d = lefschetz ρ W N₁ (x * e) ^ d) : V N = W N := by
  have hS : {N₁ : Subgroup Φ.group | N₁.Normal ∧ IsOpenIn N₁ Φ.kernel}.Countable := by
    refine ((countable_openNormal Φ.kernel).image (·.map Φ.kernel.subtype)).mono fun N₁ h₁ => ?_
    exact ⟨N₁.subgroupOf _, ⟨h₁.1.subgroupOf _, h₁.2.isOpen⟩, Subgroup.map_subgroupOf_eq_of_le h₁.2.le⟩
  have hloc : ∀ᶠ e₀ in residual Φ.group, ∀ N₁ ∈ {N₁ : Subgroup Φ.group | N₁.Normal ∧ IsOpenIn N₁ Φ.kernel},
      ∀ q : Φ.kernel ⧸ N₁.subgroupOf Φ.kernel, ∀ ε ∈ nthRootsFinset d (1 : PadicAlgCl p),
        lefschetz ρ W N₁ (q.out * e₀) = ε * lefschetz ρ V N₁ (q.out * e₀) →
          ∀ᶠ e in 𝓝 e₀, lefschetz ρ W N₁ (q.out * e) = ε * lefschetz ρ V N₁ (q.out * e) := by
    refine (eventually_countable_ball hS).2 fun N₁ ⟨_, h₁⟩ => ?_
    have := h₁.finiteIndex Φ.isClosed_kernel
    have hV := continuous_lefschetz hV h₁
    have hW := continuous_lefschetz hW h₁
    exact eventually_all.2 fun q => (eventually_all_finset _).2 fun ε _ => eventually_mem_nhds
      (F := {e | lefschetz ρ W N₁ (q.out * e) = ε * lefschetz ρ V N₁ (q.out * e)})
      (isClosed_eq (by fun_prop) (by fun_prop))
  refine (continuous_family hV hN).ext_on (dense_of_mem_residual (h.and hloc)) (continuous_family hW hN) ?_
  rintro e ⟨⟨N₁, hle, hn, h₁, he⟩, hloc⟩
  have := h₁.finiteIndex Φ.isClosed_kernel
  have hroot {a b : PadicAlgCl p} (h : a ^ d = b ^ d) : ∃ ε, ε ^ d = 1 ∧ b = ε * a := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨1, one_pow d, by simpa [hd] using h.symm⟩
    · exact ⟨b / a, by rw [div_pow, ← h, div_self (pow_ne_zero _ ha)], (div_mul_cancel₀ b ha).symm⟩
  choose ε hε hεe using fun q : Φ.kernel ⧸ N₁.subgroupOf Φ.kernel => hroot (he q.out q.out.2)
  have hone := eq_one hV hW hc hw h₁ hd hε (eventually_all.2 fun q => hloc N₁ ⟨hn, h₁⟩ q _
    ((mem_nthRootsFinset (Nat.pos_of_ne_zero hd) _).2 (hε q)) (hεe q))
  have hx (x : N) : W N₁ (x * e) = V N₁ (x * e) := by
    simpa only [hone, one_mul, lefschetz, sub_left_inj, apply_out_mul hV h₁, apply_out_mul hW h₁]
      using hεe (QuotientGroup.mk ⟨x, hN.le x.2⟩)
  simp only [hV.invariants N₁ N h₁ hle hN.le, hW.invariants N₁ N h₁ hle hN.le, eigenspaceTrace, hx]

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Sign

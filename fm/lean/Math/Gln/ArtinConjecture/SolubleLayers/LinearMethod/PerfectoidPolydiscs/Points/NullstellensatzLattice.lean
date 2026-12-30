import Gln.ArtinConjecture.SolubleLayers.Algebra.TateAlgebras.WeierstrassPreparation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ResidueField
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions

noncomputable section
open Filter Topology
open scoped TensorProduct

namespace ArtinSoluble.L.BerkovichSpaces.BerkovichPoints

section
open MvPolynomial TateAlg
variable {K R : Type} [NontriviallyNormedField K] [CommRing R] [Algebra K R]

structure Hom (l : Filter (R → K)) : Prop where
  const : ∀ c, ∀ᶠ u in l, u (algebraMap K R c) = c
  add : ∀ a b, ∀ᶠ u in l, u (a + b) = u a + u b
  mul : ∀ a b, ∀ᶠ u in l, u (a * b) = u a * u b

theorem Hom.smul {l : Filter (R → K)} (h : Hom l) (c : K) (a) : ∀ᶠ u in l, u (c • a) = c * u a := by
  filter_upwards [h.const c, h.mul (algebraMap K R c) a] with u a b; rw [Algebra.smul_def, b, a]

theorem Hom.eval {l : Filter (R → K)} (h : Hom l) {I : Type} (a : I → R) (P : MvPolynomial I K) :
    ∀ᶠ u in l, u (aeval a P) = MvPolynomial.eval (u ∘ a) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using h.const c
  | add P Q x y => filter_upwards [x, y, h.add (aeval a P) (aeval a Q)] with u x y z; simp [x, y, z]
  | mul_X P i x => filter_upwards [x, h.mul (aeval a P) (a i)] with u x z; simp [x, z]

variable [IsUltrametricDist K]

theorem farkas {V I : Type} [AddCommGroup V] [Module K V] (s : Finset I) (b : I → V) (v : V) :
    (∃ l : V →ₗ[K] K, l v = 1 ∧ ∀ i ∈ s, ‖l (b i)‖ ≤ 1) ∨ ∃ c : I → K, (∀ i, ‖c i‖ < 1) ∧ v = ∑ i ∈ s, c i • b i := by
  classical
  induction s using Finset.induction generalizing b v with
  | empty => exact (ne_or_eq v 0).imp (fun h => by simpa using Module.Projective.exists_dual_eq_one K h) fun h => ⟨0, by simp [h]⟩
  | insert j s hj ih =>
    have up {c : I → K} {t : K} (hc : ∀ i, ‖c i‖ < 1) (ht : ‖t‖ < 1) (e : v = t • b j + ∑ i ∈ s, c i • b i) :
        ∃ c : I → K, (∀ i, ‖c i‖ < 1) ∧ v = ∑ i ∈ insert j s, c i • b i :=
      ⟨Function.update c j t, fun i => by by_cases h : i = j <;> simp [h, hc, ht], by
        rw [e, Finset.sum_insert hj, Function.update_self, add_right_inj]
        exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]⟩
    obtain ⟨c, hc, e⟩ | ⟨l, l1, le⟩ := (ih b v).symm
    · exact .inr (up (t := 0) hc (by simp) (by simpa))
    obtain h | h := le_or_gt ‖l (b j)‖ 1
    · exact .inl ⟨l, l1, (Finset.forall_mem_insert ..).2 ⟨h, le⟩⟩
    obtain ⟨π, hπ⟩ : ∃ π : V →ₗ[K] V, ∀ w, π w = w - (l w / l (b j)) • b j :=
      ⟨.id - l.smulRight ((l (b j))⁻¹ • b j), fun w => by simp [div_eq_mul_inv, mul_smul]⟩
    obtain ⟨m, m1, le⟩ | ⟨c, hc, e⟩ := ih (π ∘ b) (π v)
    · exact .inl ⟨m ∘ₗ π, m1, (Finset.forall_mem_insert ..).2 ⟨by simp [hπ, norm_pos_iff.1 (one_pos.trans h)], le⟩⟩
    have z : π (v - ∑ i ∈ s, c i • b i) = 0 := by simp [e]
    rw [hπ, sub_eq_zero, sub_eq_iff_eq_add] at z
    refine .inr (up hc ?_ z)
    simp only [norm_div, div_lt_one (one_pos.trans h), map_sub, map_sum, map_smul, l1, smul_eq_mul]
    exact (mem_O.1 (sub_mem (one_mem _) (sum_mem fun i hi => mul_mem (mem_O.2 (hc i).le) (mem_O.2 (le i hi))))).trans_lt h

variable [CompleteSpace K] [IsAlgClosed K]

variable (K) in
theorem exists_gen (n : ℕ) : ∃ (Z A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra K A) (_ : CompleteSpace A)
    (e : Z → A →ₐ[K] K) (x : Fin n → A), Gen e x := by
  let x (i : Fin n) : BoundedContinuousFunction (Fin n → O K) K :=
    .ofNormedAddCommGroup (fun z => z i) (by fun_prop) 1 fun z => mem_O.1 (z i).2
  let B := (aeval (R := K) x).range
  let y (i) : B.topologicalClosure := ⟨x i, B.le_topologicalClosure ⟨X i, aeval_X _ _⟩⟩
  refine ⟨Fin n → O K, B.topologicalClosure, inferInstance, inferInstance, B.isClosed_topologicalClosure.completeSpace_coe,
    fun z => ⟨⟨⟨⟨fun f => f.1 z, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, y,
    fun {f _} => f.1.norm_le_of_nonempty, fun z i => (z i).2, fun t => ⟨t, fun _ => rfl⟩, ?_⟩
  refine fun f => closure_subtype.2 (closure_mono ?_ f.2)
  rintro _ ⟨P, rfl⟩
  exact ⟨_, ⟨P, rfl⟩, comp_aeval_apply y B.topologicalClosure.val P⟩

theorem nullstellensatz {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (h : ∀ (c : K) (Q : MvPolynomial (Fin n) (O K)), 1 - c • Q.map (algebraMap _ K) ∈ I → 1 ≤ ‖c‖) :
    ∃ z : Fin n → K, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ P ∈ I, aeval z P = 0 := by
  obtain ⟨Z, A, _, _, _, e, x, g⟩ := exists_gen K n
  refine (g.good.exists_point (I := I.map (aeval x)) fun top => ?_).elim fun z hz => ⟨fun i => e z (x i),
    fun i => mem_O.1 (g.le_one z i), fun P hP => by rw [← comp_aeval_apply, hz _ (Ideal.mem_map_of_mem _ hP)]⟩
  have cl {a} (ha : a ∈ I.map (aeval x)) : a ∈ closure (aeval x '' (I : Set (MvPolynomial (Fin n) K))) := by
    induction ha using Submodule.span_induction with
    | mem _ h => exact subset_closure h
    | zero => exact subset_closure ⟨0, zero_mem _, map_zero _⟩
    | add _ _ _ _ a b => exact map_mem_closure₂ continuous_add a b (by rintro _ ⟨_, a, rfl⟩ _ ⟨_, b, rfl⟩; exact ⟨_, I.add_mem a b, map_add ..⟩)
    | smul c _ _ b =>
      rw [smul_eq_mul]
      exact map_mem_closure₂ continuous_mul (g.dense c) b (by rintro _ ⟨a, rfl⟩ _ ⟨_, b, rfl⟩; exact ⟨_, I.mul_mem_left a b, map_mul ..⟩)
  obtain ⟨_, ⟨P, hP, rfl⟩, d⟩ := Metric.mem_closure_iff.1 (cl ((Ideal.eq_top_iff_one _).1 top)) 1 one_pos
  obtain ⟨c, Q, prim, eq⟩ := exists_primitive (1 - P)
  obtain ⟨z, hz⟩ := g.exists_norm_one fun _ : Unit => prim
  rw [dist_eq_norm, ← map_one (aeval (R := K) x), ← map_sub, eq, map_smul, norm_smul, aeval_map_algebraMap] at d
  exact d.not_ge (one_le_mul_of_one_le_of_one_le (h c Q (by rwa [← eq, sub_sub_cancel])) ((hz ()).ge.trans (g.sup.1 le_rfl z)))

variable (K) in
structure Lattice (A : Subring R) : Prop where
  const : ∀ c : K, algebraMap K R c ∈ A ↔ ‖c‖ ≤ 1
  absorbs : ∀ a : R, ∀ᶠ c : K in 𝓝 0, c • a ∈ A

theorem Lattice.exists_eq {A : Subring R} (h : Lattice K A) (a : R) : ∃ (c : K) (b : A), c • b.1 = a :=
  let ⟨_, n, m⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := {0}ᶜ) (h.absorbs a))).exists
  ⟨_, ⟨_, m⟩, inv_smul_smul₀ n a⟩

theorem Lattice.exists_hom {A : Subring R} (h : Lattice K A) : ∃ U : Ultrafilter (R → K), Hom U.1 ∧ ∀ a ∈ A, ∀ᶠ u in U.1, ‖u a‖ ≤ 1 := by
  let x (s : Finset A) (i) : R := (s.equivFin.symm i).1
  have ex (s) : ∃ (z : _ → K) (u : R → K), (∀ i, ‖z i‖ ≤ 1) ∧ ∀ P : MvPolynomial _ K, u (aeval (x s) P) = aeval z P := by
    obtain ⟨z, le, hz⟩ := nullstellensatz (RingHom.ker (aeval (R := K) (x s))) fun c Q e => by
      have m : aeval (x s) (Q.map (algebraMap _ K)) ∈ A := by
        rw [aeval_def, eval₂_map]
        refine eval₂_mem (fun i _ => ?_) fun i => Subtype.prop _
        exact (h.const _).2 (mem_O.1 (Q.coeff i).2)
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero, map_smul, Algebra.smul_def] at e
      by_contra! lt
      obtain ⟨d, d1⟩ := NormedField.exists_one_lt_norm K
      obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).const_mul d).norm.eventually_le_const (u := 1) (by simp)).exists
      have := mul_mem ((h.const _).2 hn) (pow_mem m n)
      rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← e, one_pow, mul_one, h.const] at this
      exact d1.not_ge this
    exact ⟨z, _, le, Function.FactorsThrough.extend_apply (f := aeval (x s)) (g := aeval z)
      (fun P Q e => (RingHom.sub_mem_ker_iff _).1 (hz _ ((RingHom.sub_mem_ker_iff _).2 e))) 0⟩
  choose z u le hu using ex
  have gen (a : A) : ∀ᶠ s in atTop, ∃ i, x s i = a :=
    (eventually_ge_atTop {a}).mono fun s hs => ⟨s.equivFin ⟨a, by simpa using hs⟩, by simp [x]⟩
  have all (a : R) : ∀ᶠ s in atTop, ∃ P : MvPolynomial _ K, aeval (x s) P = a := by
    obtain ⟨c, b, rfl⟩ := h.exists_eq a
    exact (gen b).mono fun s ⟨i, e⟩ => ⟨c • X i, by simp [e]⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.map u atTop)
  have ev {P : (R → K) → Prop} (h : ∀ᶠ s in atTop, P (u s)) : ∀ᶠ u in U.1, P u := hU h
  refine ⟨U, ⟨fun c => ev (.of_forall fun s => by simpa using hu s (C c)), fun a b => ev ?_, fun a b => ev ?_⟩, fun a ha => ev ?_⟩
  · filter_upwards [all a, all b]; rintro s ⟨P, rfl⟩ ⟨Q, rfl⟩; rw [← map_add, hu, hu, hu, map_add]
  · filter_upwards [all a, all b]; rintro s ⟨P, rfl⟩ ⟨Q, rfl⟩; rw [← map_mul, hu, hu, hu, map_mul]
  · filter_upwards [gen ⟨a, ha⟩] with s ⟨i, e⟩
    rw [show u s a = z s i by simpa [e] using hu s (X i)]; exact le s i
end

open TateAlg (O mem_O)
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R]

theorem Lattice.exists_pt {A : Subring R} (h : Lattice ℂ_[p] A) : ∃ x : Pt p R, (∀ a ∈ A, x a ≤ 1) ∧
    ∃ U : Ultrafilter (R → ℂ_[p]), Hom U.1 ∧ (∀ a ∈ A, ∀ᶠ u in U.1, ‖u a‖ ≤ 1) ∧ ∀ a, Tendsto (‖· a‖) U.1 (𝓝 (x a)) := by
  obtain ⟨U, hom, le⟩ := h.exists_hom
  have ex (a : R) : ∃ r, 0 ≤ r ∧ Tendsto (‖· a‖) U.1 (𝓝 r) := by
    obtain ⟨c, b, rfl⟩ := h.exists_eq a
    refine ((isCompact_Icc (a := 0) (b := ‖c‖ * 1)).ultrafilter_le_nhds' (U.map (‖· (c • b.1)‖)) ?_).imp fun _ h => ⟨h.1.1, h.2⟩
    exact ((hom.smul c b).and (le b b.2)).mono fun u h => ⟨norm_nonneg _, (congrArg norm h.1).trans_le (norm_mul_le_of_le le_rfl h.2)⟩
  choose x x0 lim using ex
  exact ⟨⟨x, x0, fun a b => tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim a).mul (lim b)) ((hom.mul a b).mono fun u e => by simp [e]),
    fun a b => le_of_tendsto_of_tendsto (lim _) ((lim a).max (lim b)) ((hom.add a b).mono fun u e =>
      (congrArg norm e).trans_le (IsUltrametricDist.norm_add_le_max _ _)),
    fun c => tendsto_nhds_unique_of_eventuallyEq (lim _) tendsto_const_nhds ((hom.const c).mono fun u => congrArg norm)⟩,
    fun a ha => le_of_tendsto (lim a) (le a ha), U, hom, le, lim⟩

variable (p) in
theorem le_of_norms {r s : ℝ} (s0 : 0 ≤ s) (h : ∀ c : ℂ_[p], ‖c‖ * s ≤ 1 → ‖c‖ * r ≤ 1) : r ≤ s := by
  by_contra! lt
  obtain ⟨t, a, b⟩ := exists_between lt
  obtain ⟨c, c1, c2⟩ := C.Rec.Ser.exists_norm_btwn p (s0.trans_lt a) b
  specialize h c⁻¹
  simp only [norm_inv, inv_mul_le_one₀ ((s0.trans_lt a).trans c1)] at h
  exact c2.not_ge (h (a.trans c1).le)

variable (p) in
theorem eventually_small (r : ℝ) {s : ℝ} (h : 0 < s) : ∀ᶠ c : ℂ_[p] in 𝓝 0, ‖c‖ * r ≤ s :=
  (tendsto_norm_zero.mul_const r).eventually_le_const (by simpa)

variable {L Ω : Type} [NormedField L] [NormedAlgebra ℂ_[p] L] [IsUltrametricDist L] [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω]

variable (p L) in
theorem lattice_O : Lattice ℂ_[p] (O L) :=
  ⟨fun c => by rw [mem_O, norm_algebraMap'], fun a => by simpa only [mem_O, norm_smul] using eventually_small p ‖a‖ one_pos⟩

theorem eq_norm {x : Pt p L} (h : ∀ a ∈ O L, x a ≤ 1) (a) : x a = ‖a‖ := by
  have le (a) : x a ≤ ‖a‖ := le_of_norms p (norm_nonneg a) fun c => by simpa only [mem_O, norm_smul, x.smul] using h (c • a)
  obtain rfl | n := eq_or_ne a 0
  · simp
  exact (le a).antisymm ((inv_le_inv₀ ((x.nonneg a).lt_of_ne' ((map_ne_zero x).2 n)) (norm_pos_iff.2 n)).1 (by simpa using le a⁻¹))

theorem exists_classical (x : Pt p R) : ∃ U : Ultrafilter (R → ℂ_[p]), Hom U.1 ∧ (∀ a b, x a ≤ x b → ∀ᶠ u in U.1, ‖u a‖ ≤ ‖u b‖) ∧
    ∀ a, Tendsto (‖· a‖) U.1 (𝓝 (x a)) := by
  obtain ⟨y, hy, U, hom, le, lim⟩ := (lattice_O p x.H).exists_pt
  refine ⟨U.map (· ∘ x.ev), ⟨fun c => by simpa using hom.const c, fun a b => by simpa using hom.add _ _, fun a b => by simpa using hom.mul _ _⟩,
    fun a b h => ?_, fun a => by rw [← x.norm_ev, ← eq_norm hy]; exact lim _⟩
  rw [Ultrafilter.coe_map, eventually_map]
  filter_upwards [le (x.ev a / x.ev b) (mem_O.2 (by simpa using div_le_one_of_le₀ h (x.nonneg b))), hom.mul (x.ev a / x.ev b) (x.ev b)] with u le e
  rw [div_mul_cancel_of_imp fun z => x.ev_eq_zero.2 ((h.trans_eq (x.ev_eq_zero.1 z)).antisymm (x.nonneg a))] at e
  grw [Function.comp_apply, e, norm_mul, le, one_mul, Function.comp_apply]

theorem exists_geo (x : Pt p R) : ∃ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ = x := by
  obtain ⟨Ω, _, _, -⟩ := Geo.exists_closure p x.H
  exact ⟨Ω, (IsScalarTower.toAlgHom _ _ _).comp x.ev, by ext; simp⟩

variable (p L Ω) in
theorem exists_compositum (k : Type) [NontriviallyNormedField k] [IsUltrametricDist k] [Algebra ℂ_[p] k] [NormedAlgebra k L] [NormedAlgebra k Ω]
    [IsScalarTower ℂ_[p] k L] [IsScalarTower ℂ_[p] k Ω] : ∃ (F : Geo p) (i : L →ₐ[ℂ_[p]] F) (j : Ω →ₐ[ℂ_[p]] F),
      (∀ a, ‖i a‖ = ‖a‖) ∧ (∀ a, ‖j a‖ = ‖a‖) ∧ ∀ c : k, i (algebraMap _ _ c) = j (algebraMap _ _ c) := by
  classical
  let m : O L × O Ω →* L ⊗[k] Ω := ⟨⟨fun a => a.1.1 ⊗ₜ a.2.1, rfl⟩, by simp⟩
  let A := Subring.closure (MonoidHom.mrange m : Set (L ⊗[k] Ω))
  have mem {a b} (ha : a ∈ O L) (hb : b ∈ O Ω) : a ⊗ₜ b ∈ A := Subring.subset_closure ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have bd {t} (h : t ∈ A) : ∀ᶠ s : Finset (O Ω) in atTop, ∀ l : Ω →ₗ[k] k, (∀ b ∈ s, ‖l b‖ ≤ 1) → TensorProduct.rid k L (l.lTensor L t) ∈ O L := by
    rw [Subring.mem_closure_iff, Submonoid.closure_eq] at h
    induction h using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      filter_upwards [eventually_ge_atTop {a.2}] with s hs l hl
      simpa [show m a = a.1.1 ⊗ₜ a.2.1 from rfl, mem_O, norm_smul] using mul_le_one₀ (hl a.2 (by simpa using hs)) (norm_nonneg _) (mem_O.1 a.1.2)
    | zero => simp
    | add _ _ _ _ a b => filter_upwards [a, b] with s a b l hl; simpa only [map_add] using add_mem (a l hl) (b l hl)
    | neg _ _ a => simpa only [map_neg, neg_mem_iff] using a
  have lat : Lattice ℂ_[p] A := by
    refine ⟨fun c => Iff.trans ⟨fun h => ?_, fun h => mem h (one_mem _)⟩ ((lattice_O p L).const c), fun t => ?_⟩
    · obtain ⟨s, hs⟩ := (bd h).exists
      obtain ⟨l, l1, le⟩ | ⟨c, lt, e⟩ := farkas (K := k) s Subtype.val 1
      · simpa [l1, -mem_O] using hs l le
      obtain ⟨b, -, hb⟩ := IsUltrametricDist.exists_norm_finsetSum_le s fun b => c b • b.1
      grw [← e, norm_one, norm_smul, mem_O.1 b.2, mul_one] at hb
      exact ((lt b).not_ge hb).elim
    induction t with
    | zero => simp
    | add _ _ a b => filter_upwards [a, b] with c a b; rw [smul_add]; exact add_mem a b
    | tmul a b =>
      obtain ⟨d, b, rfl⟩ := (lattice_O p Ω).exists_eq b
      rw [← TensorProduct.smul_tmul]
      exact ((lattice_O p L).absorbs (d • a)).mono fun c h => mem h b.2
  obtain ⟨x, le, -⟩ := lat.exists_pt
  obtain ⟨F, φ, rfl⟩ := exists_geo x
  let i := φ.comp Algebra.TensorProduct.includeLeft
  let j := φ.comp (Algebra.TensorProduct.includeRight.restrictScalars ℂ_[p])
  exact ⟨F, i, j, eq_norm (x := .of i) fun a h => le _ (mem h (one_mem _)), eq_norm (x := .of j) fun a h => le _ (mem (one_mem _) h),
    fun c => congrArg φ (Algebra.TensorProduct.algebraMap_apply' c)⟩

theorem amalgamate [CompleteSpace L] [CompleteSpace Ω] (φ : R →ₐ[ℂ_[p]] L) (ψ : R →ₐ[ℂ_[p]] Ω) (h : Pt.of φ = .of ψ) :
    ∃ (F : Geo p) (i : L →ₐ[ℂ_[p]] F) (j : Ω →ₐ[ℂ_[p]] F), (∀ a, ‖i a‖ = ‖a‖) ∧ (∀ a, ‖j a‖ = ‖a‖) ∧ ∀ a, i (φ a) = j (ψ a) := by
  generalize h' : Pt.of ψ = x at h
  let _ := Pt.algebraH φ h
  let _ := Pt.algebraH ψ h'
  have : IsScalarTower ℂ_[p] x.H L := .of_algHom (Pt.liftH φ h)
  have : IsScalarTower ℂ_[p] x.H Ω := .of_algHom (Pt.liftH ψ h')
  obtain ⟨F, i, j, a, b, e⟩ := exists_compositum p L Ω x.H
  exact ⟨F, i, j, a, b, fun a => by rw [← Pt.liftH_ev φ h, ← Pt.liftH_ev ψ h']; exact e _⟩

end ArtinSoluble.L.BerkovichSpaces.BerkovichPoints

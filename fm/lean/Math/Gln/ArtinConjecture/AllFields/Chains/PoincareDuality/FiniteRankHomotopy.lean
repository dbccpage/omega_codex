import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Subdivision
noncomputable section
open Filter Topology Set Metric
namespace ArtinAllFields.Ch.PD.Top
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map)
variable {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} [MulAction Γ X] {B K : Set X} {δ : ℝ} {s t : List X}

theorem cont (h : IsLin Γ X) (γ : Γ) : Continuous fun x : X => γ • x := by
  obtain ⟨A, e⟩ := h.lin γ
  exact continuous_induced_rng.2 ((A.continuous.comp continuous_subtype_val).congr fun x => (e x).symm)

theorem vertex {x : X} (h : x ∈ s) : x ∈ hull s := subset_convexHull ℝ _ ⟨x, h, rfl⟩

theorem hull_le (h : ∀ y ∈ t, y ∈ hull s) : hull t ⊆ hull s :=
  preimage_mono (convexHull_min (image_subset_iff.2 h) (convex_convexHull _ _))

theorem hull_in (c : Cvx K) (h : ∀ y ∈ t, y ∈ K) : hull t ⊆ K := fun _ m =>
  Subtype.val_injective.mem_set_image.1 (convexHull_min (image_mono (show {x | x ∈ t} ⊆ K from h)) c m)

theorem isConvex_of_mem_iff (h : Convex ℝ X) {C : Set V} (c : Convex ℝ C) (e : ∀ x : X, x ∈ K ↔ x.1 ∈ C) : Cvx K := by
  rw [Cvx, show K = Subtype.val ⁻¹' C from Set.ext e, Subtype.image_preimage_coe]; exact h.inter c

theorem isConvex_closedBall (h : Convex ℝ X) (x : X) (δ : ℝ) : Cvx (closedBall x δ) := isConvex_of_mem_iff h (convex_closedBall x.1 δ) fun _ => Iff.rfl

theorem isConvex_preimage_smul (h : IsLin Γ X) (γ : Γ) (c : Cvx K) : Cvx {x : X | γ • x ∈ K} := by
  obtain ⟨A, e⟩ := h.lin γ
  refine isConvex_of_mem_iff h.convex (Convex.linear_preimage c A.toLinearMap) fun x => ?_
  change _ ↔ A x ∈ Subtype.val '' K
  rw [← e, Subtype.val_injective.mem_set_image]; rfl

variable (Γ) in
theorem exists_gauge (A : Type) [MulAction Γ A] : ∃ g : A → Γ, ∀ a, (∀ γ : Γ, γ • a = a → γ = 1) → ∀ γ : Γ, g (γ • a) = γ * g a := by
  obtain ⟨r, r1, r2⟩ : ∃ r : A → A, (∀ (γ : Γ) z, r (γ • z) = r z) ∧ ∀ z, ∃ g : Γ, g • r z = z :=
    ⟨fun z => (Quotient.mk (MulAction.orbitRel Γ _) z).out, fun γ z => congrArg _ (Quotient.sound ⟨γ, rfl⟩),
      fun z => (MulAction.orbitRel Γ _).symm (Quotient.mk_out z)⟩
  choose g hg using r2
  refine ⟨g, fun a fr γ => ?_⟩
  have := fr (γ⁻¹ * g (γ • a) * (g a)⁻¹) (by rw [mul_smul, mul_smul, inv_smul_eq_iff.2 (hg a).symm, ← r1 γ, hg, inv_smul_smul])
  rwa [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at this

open Pointwise in
theorem free_set (h : IsProper Γ X) (f : K.Finite) (n : K.Nonempty) (γ : Γ) (e : γ • K = K) : γ = 1 :=
  h.tf γ (finite_powers.1 ((h.proper K f.isCompact).subset (by
    rintro _ ⟨j, rfl⟩
    exact n.imp fun x m => ⟨m, (show γ ^ j • K = K from pow_mem (show γ ∈ MulAction.stabilizer Γ K from e) j).le ⟨x, m, rfl⟩⟩)))

theorem free_pt (h : IsProper Γ X) (γ : Γ) (x : X) (e : γ • x = x) : γ = 1 :=
  free_set h (finite_singleton x) (singleton_nonempty x) γ (by simpa)

open Pointwise in
theorem exists_centre (h : IsProper Γ X) [Nonempty X] : ∃ c : Set X → X, ∀ s : List X, s ≠ [] → c {x | x ∈ s} ∈ s ∧
    ∀ γ : Γ, c {x | x ∈ s.map (γ • ·)} = γ • c {x | x ∈ s} := by
  obtain ⟨g, hg⟩ := exists_gauge Γ (Set X)
  refine ⟨fun S => g S • Classical.epsilon (· ∈ (g S)⁻¹ • S), fun s n => ?_⟩
  have ne : {x | x ∈ s}.Nonempty := List.exists_mem_of_ne_nil s n
  refine ⟨(mem_inv_smul_set_iff (A := {x | x ∈ s})).1 (Classical.epsilon_spec (p := (· ∈ (g {x | x ∈ s})⁻¹ • {x | x ∈ s})) ne.smul_set), fun γ => ?_⟩
  rw [show {x | x ∈ s.map (γ • ·)} = γ • {x | x ∈ s} by simp only [List.mem_map]; rfl]
  simp only [hg _ (free_set h s.finite_toSet ne), mul_inv_rev, mul_smul, inv_smul_smul]

variable (Γ B δ) in
def Tiny (K : Set X) : Prop := ∀ q ∈ K, ∀ γ : Γ, ∀ p ∈ K, γ • p ∈ B → dist (γ • q) (γ • p) ≤ δ

variable (Γ B δ) in
def car (r : List X) : Set X := {q | ∀ γ : Γ, ∀ p ∈ hull r, γ • p ∈ B → dist (γ • q) (γ • p) ≤ δ}

variable (Γ B δ) in
structure IsNet (P H : List X → List X →₀ ℤ) : Prop where
  eqv : Eqv Γ H
  bd : ∀ s, bd (H s) = dl s - P s - cob H s
  len : ∀ s r, H s r ≠ 0 → r.length = s.length + 1
  nil : H [] = 0
  onP : ∀ r, r ≠ [] → CochainSupportedOn (car Γ B δ r) (P · r)
  onH : ∀ r, ∀ p ∈ B, p ∈ hull r → CochainSupportedOn (closedBall p δ) (H · r)
  fin : {r | (∃ p ∈ B, p ∈ hull r) ∧ ∃ s, P s r ≠ 0}.Finite

theorem ex_ne {F : List X → List X →₀ ℤ} {z : List X →₀ ℤ} {r} (h : ex F z r ≠ 0) : ∃ t, z t ≠ 0 ∧ F t r ≠ 0 := by
  rw [ex, Finsupp.linearCombination_apply, Finsupp.sum_apply] at h
  obtain ⟨t, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, by simpa using k⟩

theorem cob_ne {F : List X → List X →₀ ℤ} {r} (h : cob F s r ≠ 0) : ∃ t ⊆ s, t.length + 1 = s.length ∧ F t r ≠ 0 := by
  contrapose! h
  exact cob_mem (S := (Finsupp.applyAddHom (M := ℤ) r).ker) h

theorem eq_of_kroneckerDelta_ne_zero (h : dl s t ≠ 0) : t = s := (Finsupp.single_apply_ne_zero.1 h).1

theorem face_of (h : cob dl s t ≠ 0) : t ⊆ s ∧ t.length + 1 = s.length := by
  obtain ⟨u, a, b, c⟩ := cob_ne h
  exact eq_of_kroneckerDelta_ne_zero c ▸ ⟨a, b⟩

theorem IsNet.isOp {P H} (N : IsNet Γ B δ P H) : IsOp Γ P := by
  obtain rfl : P = fun s => dl s - FiniteDomination.bd (H s) - cob H s := funext fun s => by rw [N.bd]; abel
  refine ⟨fun γ s => ?_, by simp [N.nil], fun s => ?_, fun s r k => ?_⟩
  · simp only [map_sub, FiniteDomination.map_delta₂, N.eqv γ, FiniteDomination.bd_mp, cob_map, map_cob]
  · have : FiniteDomination.bd (FiniteDomination.bd (H s)) = 0 := FiniteDomination.listChain_linearMap_ext (FiniteDomination.bd ∘ₗ FiniteDomination.bd) 0 (by simp [map_cob]) _
    simp [cob_sub, this, map_cob]
  · obtain k | k | k : dl s r ≠ 0 ∨ FiniteDomination.bd (H s) r ≠ 0 ∨ cob H s r ≠ 0 := by simp only [Finsupp.sub_apply] at k; omega
    · rw [eq_of_kroneckerDelta_ne_zero k]
    · obtain ⟨u, a, b⟩ := ex_ne k
      have := N.len _ _ a; have := (face_of b).2; omega
    · obtain ⟨u, -, a, b⟩ := cob_ne k
      rw [N.len _ _ b, a]

theorem eqv_ht {F : List X → List X →₀ ℤ} (h : Eqv Γ F) : Eqv Γ (FiniteDomination.ht F) := fun γ =>
  FiniteDomination.rc_map _ _ (by simp) fun x s y => by rw [h γ]; simp [FiniteDomination.mp_cone]

theorem eqv_ex {F G : List X → List X →₀ ℤ} (f : Eqv Γ F) (g : Eqv Γ G) : Eqv Γ fun s => ex F (G s) := fun γ s => by
  dsimp only; rw [g γ]; exact FiniteDomination.listChain_linearMap_ext (ex F ∘ₗ mp (γ • ·)) (mp (γ • ·) ∘ₗ ex F) (by simpa using f γ) _

variable [FiniteDimensional ℝ V]

theorem exists_tiny (h : IsProper Γ X) (cp : IsCompact B) (pos : 0 < δ) {x : X} {W} (w : W ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ W ∧ IsCompact U ∧ Cvx U ∧ Tiny Γ B δ U := by
  have := h.isOpen.locallyCompactSpace
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds x
  have ev := (h.proper _ (c.union cp)).eventually_all.2 fun γ _ => Metric.tendsto_nhds.1 ((cont h.toIsLin γ).tendsto x) _ (half_pos pos)
  obtain ⟨ε, e, k⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem w n) ev)
  refine ⟨_, closedBall_mem_nhds x e, fun y m => (k m).1.1, c.of_isClosed_subset isClosed_closedBall fun y m => (k m).1.2, isConvex_closedBall h.convex _ _,
    fun q a γ p b m => ?_⟩
  have u := (k a).2 γ ⟨p, .inl (k b).1.2, .inr m⟩
  have v := (k b).2 γ ⟨p, .inl (k b).1.2, .inr m⟩
  linarith [dist_triangle_right (γ • q) (γ • p) (γ • x)]

theorem eventually_out (h : IsProper Γ X) (cp : IsCompact B) {x : X} (o : ∀ γ : Γ, γ • x ∉ B) : ∀ᶠ y in 𝓝 x, ∀ γ : Γ, γ • y ∉ B := by
  have := h.isOpen.locallyCompactSpace
  obtain ⟨C, c, n⟩ := exists_compact_mem_nhds x
  filter_upwards [n, (h.proper _ (c.union cp)).eventually_all.2 fun γ _ =>
    ((cont h.toIsLin γ).tendsto x).eventually (cp.isClosed.isOpen_compl.eventually_mem (o γ))] with y a b γ m
  exact b γ ⟨y, .inl a, .inr m⟩ m

theorem exists_move (h : IsProper Γ X) (cp : IsCompact B) (pos : 0 < δ) {C : Set X} (c : IsCompact C) :
    ∃ v : X → X, (∀ (γ : Γ) x, v (γ • x) = γ • v x) ∧ (v '' C).Finite ∧ ∀ x, ∃ K ∈ 𝓝 x, Cvx K ∧ Tiny Γ B δ K ∧ MapsTo v K K := by
  choose U nb _ cU cv ti using fun x : X => exists_tiny h cp pos (x := x) univ_mem
  obtain ⟨T, -, cov⟩ := c.elim_nhds_subcover (fun x => interior (U x)) fun x _ => interior_mem_nhds.2 (nb x)
  have cT := T.isCompact_biUnion fun j _ => cU j
  let ty (y : X) : Set (Γ × X) := {a | a.2 ∈ T ∧ a.1 • y ∈ U a.2}
  have fin : (ty '' C).Finite := ((h.proper _ (c.union cT)).prod T.finite_toSet).finite_subsets.subset
    (image_subset_iff.2 fun y m a k => ⟨⟨y, .inl m, .inr (mem_biUnion k.1 k.2)⟩, k.1⟩)
  obtain ⟨F, FC, fF, eF⟩ := exists_subset_image_finite_and (p := (· = ty '' C)).1 ⟨_, subset_rfl, fin, rfl⟩
  have (y : X) : ∃ w : X, (∀ γ : Γ, ∀ j ∈ T, γ • y ∈ U j → γ • w ∈ U j) ∧ (∀ γ : Γ, γ • y ∈ C → ∃ γ : Γ, γ • w ∈ F) ∧
      ((∀ γ : Γ, γ • y ∉ C) → w = y) := by
    by_cases! o : ∀ γ : Γ, γ • y ∉ C
    · exact ⟨y, by simp [o]⟩
    obtain ⟨g, m⟩ := o
    obtain ⟨w, f, e⟩ := eF.ge ⟨_, m, rfl⟩
    refine ⟨g⁻¹ • w, fun γ j a b => ?_, fun _ _ => ⟨g, by simpa⟩, fun o => (o g m).elim⟩
    rw [← mul_smul]; exact (e.ge (show (γ * g⁻¹, j) ∈ ty (g • y) from ⟨a, by simpa [mul_smul]⟩)).2
  choose w w1 w2 w3 using this
  obtain ⟨g, hg⟩ := exists_gauge Γ X
  have key (y : X) (γ : Γ) (j) (a : j ∈ T) (b : γ • y ∈ U j) : γ • g y • w ((g y)⁻¹ • y) ∈ U j := by
    rw [← mul_smul]; exact w1 _ _ j a (by simpa [mul_smul])
  refine ⟨fun y => g y • w ((g y)⁻¹ • y), fun γ x => by simp [hg x (free_pt h · x), mul_smul], ?_, fun x => ?_⟩
  · refine ((h.proper _ (c.union cT)).image2 (fun γ y => γ⁻¹ • y) fF).subset (image_subset_iff.2 fun y m => ?_)
    obtain ⟨j, a, b⟩ := mem_iUnion₂.1 (cov m)
    obtain ⟨γ, f⟩ := w2 ((g y)⁻¹ • y) (g y) (by simpa)
    exact ⟨γ * (g y)⁻¹, ⟨_, .inr (mem_biUnion a (key y 1 j a (by simpa using interior_subset b))), .inl (FC (by simpa [mul_smul]))⟩, _, f,
      by simp [mul_smul]⟩
  by_cases! o : ∀ γ : Γ, γ • x ∉ C
  · obtain ⟨K, a, b, -, d, e⟩ := exists_tiny h cp pos (eventually_out h c o)
    refine ⟨K, a, d, e, fun y m => ?_⟩
    dsimp only; rwa [w3 _ fun γ => by rw [← mul_smul]; exact b m _, smul_inv_smul]
  obtain ⟨γ, m⟩ := o
  obtain ⟨j, a, b⟩ := mem_iUnion₂.1 (cov m)
  exact ⟨{y | γ • y ∈ U j}, (cont h.toIsLin γ).tendsto x (mem_interior_iff_mem_nhds.1 b), isConvex_preimage_smul h.toIsLin γ (cv j),
    fun q u σ p v m => by simpa [mul_smul] using ti j _ u (σ * γ⁻¹) _ v (by simpa [mul_smul]), fun y m => key y γ j a m⟩

theorem exists_isNet (h : IsProper Γ X) (cp : IsCompact B) (pos : 0 < δ) (cδ : IsCompact (cthickening δ B)) : ∃ P H, IsNet Γ B δ P H := by
  classical
  rcases isEmpty_or_nonempty X with e | _
  · exact ⟨dl, fun _ => 0, fun _ _ => by simp, by simp, by simp, rfl, fun r n => e.elim (r.head n), fun _ p => e.elim p,
      finite_empty.subset fun r ⟨⟨p, _⟩, _⟩ => e.elim p⟩
  obtain ⟨v, ve, vf, vn⟩ := exists_move h cp pos cδ
  obtain ⟨S, op, sm⟩ := h.toIsLin.exists_sub (free_pt h) (Sm := fun t => ∃ K, Cvx K ∧ Tiny Γ B δ K ∧ MapsTo v K K ∧ ∀ y ∈ t, y ∈ K)
    ⟨fun γ t ⟨K, a, b, c, d⟩ => ⟨{y | γ⁻¹ • y ∈ K}, isConvex_preimage_smul h.toIsLin _ a,
      fun q u σ p v m => by simpa [mul_smul] using b _ u (σ * γ) _ v (by simpa [mul_smul]), fun y m => by simpa [ve] using c m,
      List.forall_mem_map.2 fun y m => by simpa using d y m⟩, fun x => (vn x).imp fun K ⟨n, a, b, c⟩ => ⟨n, fun t d => ⟨K, a, b, c, d⟩⟩⟩
  obtain ⟨c, hc⟩ := exists_centre h
  obtain ⟨Q, Qe, Q0, Qb, Qm, Qn⟩ : ∃ Q : List X → List X →₀ ℤ, Eqv Γ Q ∧ Q [] = dl [] ∧ (∀ s, bd (Q s) = cob Q s) ∧
      (∀ (K : Set X) t, (∀ y ∈ t, v y ∈ K) → Q t ∈ sp (∀ y ∈ ·, y ∈ K) t.length) ∧ ∀ t, ¬ (t.map v).Nodup → Q t = 0 := by
    refine ⟨fun t => FiniteDomination.sd (fun s => c {x | x ∈ s}) (t.map v), fun γ t => ?_, rfl, fun s => by rw [FiniteDomination.bd_sd, cob_map], fun K t k => ?_,
      fun t => FiniteDomination.sd_eq_zero c⟩
    · dsimp only
      rw [show (t.map (γ • ·)).map v = (t.map v).map (γ • ·) by simp only [List.map_map, Function.comp_def, ve]]
      exact FiniteDomination.rc_map _ _ (by simp) (fun x s y => by dsimp only; rw [FiniteDomination.mp_cone, (hc (x :: s) (by simp)).2]) _
    · rw [← List.length_map v]; exact FiniteDomination.sd_mem' fun f a n => List.forall_mem_map.2 k _ (a (hc f n).1)
  have Sm (s t : List X) (k : ∀ y ∈ t, y ∈ hull s) : S t ∈ sp (∀ y ∈ ·, y ∈ hull s) t.length := fun r m => by
    have m := Finsupp.mem_support_iff.1 m
    have l := op.len _ _ m
    exact ⟨fun y u => hull_le k ((sm t r (by rintro rfl; simp [List.length_eq_zero_iff.1 l] at u) m).2 y u), l⟩
  have small {s t : List X} (n : s ≠ []) (m : S s t ≠ 0) : ∃ K, Cvx K ∧ Tiny Γ B δ K ∧ MapsTo v K K ∧ (∀ y ∈ t, y ∈ K) ∧ ∃ q ∈ K, q ∈ hull s := by
    obtain ⟨⟨K, a, b, c, d⟩, e⟩ := sm s t n m
    obtain ⟨q, u⟩ := List.exists_mem_of_length_pos (op.len _ _ m ▸ List.length_pos_iff.2 n : 0 < t.length)
    exact ⟨K, a, b, c, d, q, d q u, e q u⟩
  have ne {s r : List X} (n : r ≠ []) (k : ex Q (S s) r ≠ 0) : s ≠ [] := by
    rintro rfl; rw [op.nil, FiniteDomination.extend_delta, Q0] at k; exact n (eq_of_kroneckerDelta_ne_zero k)
  have nil : FiniteDomination.ht S [] + ex (FiniteDomination.ht Q) (S []) = 0 := by rw [op.nil, FiniteDomination.extend_delta]; exact add_zero 0
  have Hm (s r : List X) (k : (FiniteDomination.ht S s + ex (FiniteDomination.ht Q) (S s)) r ≠ 0) :
      r.length = s.length + 1 ∧ ∀ p ∈ B, p ∈ hull r → ∃ q ∈ closedBall p δ, q ∈ hull s := by
    have n : s ≠ [] := by rintro rfl; exact k (by rw [nil]; rfl)
    obtain k | k : FiniteDomination.ht S s r ≠ 0 ∨ ex (FiniteDomination.ht Q) (S s) r ≠ 0 := by rw [Finsupp.add_apply] at k; omega
    · obtain ⟨a, b⟩ := FiniteDomination.ht_mem (Sm s) (fun _ => vertex) (Finsupp.mem_support_iff.2 k)
      exact ⟨b, fun p _ m => ⟨p, mem_closedBall_self pos.le, hull_le a m⟩⟩
    obtain ⟨t, m, k⟩ := ex_ne k
    obtain ⟨K, cv, ti, mt, tK, q, qK, qs⟩ := small n m
    obtain ⟨a, b⟩ := FiniteDomination.ht_mem (fun t k => Qm K t fun y m => mt (k y m)) tK (Finsupp.mem_support_iff.2 k)
    exact ⟨op.len _ _ m ▸ b, fun p u m => ⟨q, by simpa using ti q qK 1 p (hull_in cv a m) (by simpa), qs⟩⟩
  refine ⟨fun s => ex Q (S s), fun s => FiniteDomination.ht S s + ex (FiniteDomination.ht Q) (S s), fun γ s => ?_, fun s => ?_, fun s r k => (Hm s r k).1, nil,
    fun r n s k => ?_, fun r p a b s k => (Hm s r k).2 p a b, ?_⟩
  · rw [map_add]; exact congrArg₂ _ (eqv_ht op.eqv γ s) (eqv_ex (eqv_ht Qe) op.eqv γ s)
  · rw [map_add, FiniteDomination.bd_ht op.nil op.bd, FiniteDomination.map_ex bd, funext (FiniteDomination.bd_ht Q0 Qb), FiniteDomination.ex_sub, FiniteDomination.ex_sub, FiniteDomination.ex_id, ← FiniteDomination.ex_bd, op.bd, map_cob, cob_add]
    abel
  · obtain ⟨t, m, k'⟩ := ex_ne k
    obtain ⟨K, cv, ti, mt, tK, q, qK, qs⟩ := small (ne n k) m
    exact ⟨q, fun γ p u => ti q qK γ p (hull_in cv (Qm K t (fun y m => mt (tK y m)) (Finsupp.mem_support_iff.2 k')).1 u), qs⟩
  refine ((List.finite_length_le vf.toFinset vf.toFinset.card).image (List.map Subtype.val)).subset ?_
  rintro r ⟨⟨p, pB, pr⟩, s, k⟩
  obtain ⟨t, m, k'⟩ := ex_ne k
  obtain ⟨K, cv, ti, mt, tK, -⟩ := small (ne (by rintro rfl; simp [hull] at pr) k) m
  have pK := hull_in cv (Qm K t (fun y m => mt (tK y m)) (Finsupp.mem_support_iff.2 k')).1 pr
  have inN (y) (m : y ∈ t) : v y ∈ vf.toFinset :=
    vf.mem_toFinset.2 ⟨y, mem_cthickening_of_dist_le y p δ B pB (by simpa using ti y (tK y m) 1 p pK (by simpa)), rfl⟩
  obtain ⟨a, b⟩ := Qm vf.toFinset t inN (Finsupp.mem_support_iff.2 k')
  have nd : (t.map v).Nodup := by_contra fun n => k' (by rw [Qn t n]; rfl)
  refine ⟨r.pmap Subtype.mk a, ?_, by rw [List.map_pmap]; exact (List.pmap_eq_map _).trans (List.map_id _)⟩
  rw [mem_setOf_eq, List.length_pmap, b, ← List.length_map v, ← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_card fun y m => List.forall_mem_map.2 inN y (List.mem_toFinset.1 m)

end ArtinAllFields.Ch.PD.Top

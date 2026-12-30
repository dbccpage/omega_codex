import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
variable {p : ℕ} [Fact p.Prime] {R S ι : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z A A' : Set (Pt p R)} {Z' : Set (Pt p S)} {φ ψ χ φ' ψ' : AlexanderSpanierDeRhamCochain p R} {k l : ℤ} {x : Pt p R} {g g' : Pt p R → ℂ_[p]}

def nullIdeal (x : Pt p R) : Ideal (AlexanderSpanierDeRhamCochain p R) := ⟨(deRhamComplex.null x).toAddSubmonoid, fun a _ h => AlexanderSpanierDeRhamCochain.mul_null a h⟩
instance : (nullIdeal x).IsTwoSided := ⟨fun b h => AlexanderSpanierDeRhamCochain.null_mul h b⟩
def CochainGerm (x : Pt p R) : Type := AlexanderSpanierDeRhamCochain p R ⧸ nullIdeal x
instance : Ring (CochainGerm x) := inferInstanceAs (Ring (AlexanderSpanierDeRhamCochain p R ⧸ nullIdeal x))
instance : Algebra ℂ_[p] (CochainGerm x) := inferInstanceAs (Algebra ℂ_[p] (AlexanderSpanierDeRhamCochain p R ⧸ nullIdeal x))
def gm (x : Pt p R) : AlexanderSpanierDeRhamCochain p R →ₐ[ℂ_[p]] CochainGerm x := Ideal.Quotient.mkₐ ℂ_[p] (nullIdeal x)
theorem gm_zero : gm x φ = 0 ↔ φ ∈ deRhamComplex.null x := Ideal.Quotient.eq_zero_iff_mem (I := nullIdeal x)
theorem gm_eq : gm x φ = gm x ψ ↔ φ - ψ ∈ deRhamComplex.null x := by rw [← gm_zero, map_sub, sub_eq_zero]
theorem gm_D (h : gm x φ = gm x ψ) : gm x (AlexanderSpanierDeRhamCochain.D φ) = gm x (AlexanderSpanierDeRhamCochain.D ψ) := by
  rw [gm_eq] at *; rw [← map_sub]; exact isSoft_deRham.d_null _ _ h
theorem gm_D0 (h : gm x φ = 0) : gm x (AlexanderSpanierDeRhamCochain.D φ) = 0 := gm_zero.2 (isSoft_deRham.d_null _ _ (gm_zero.1 h))
theorem germ_map_eq_zero {y : Pt p S} (h : gm (y.comap f) φ = 0) : gm y (AlexanderSpanierDeRhamCochain.map f φ) = 0 := gm_zero.2 (AlexanderSpanierDeRhamCochain.null_map (gm_zero.1 h))
open AlexanderSpanierDeRhamCochain (reg_map deg_map reg_step deg_step D_one)
theorem gm_step {c} (h : ∀ᶠ y in 𝓝 x, g y = c) : gm x (AlexanderSpanierDeRhamCochain.step g) = c • 1 := by
  simpa [sub_eq_zero] using gm_zero.2 (AlexanderSpanierDeRhamCochain.null_step (x := x) (g := g - c • 1) (by simpa [sub_eq_zero] using h))
theorem reg_smul (c : ℂ_[p]) (h : φ ∈ deRhamComplex.reg x) : c • φ ∈ deRhamComplex.reg x := by
  rw [Algebra.smul_def, ← AlexanderSpanierDeRhamCochain.step.commutes]; exact AlexanderSpanierDeRhamCochain.reg_mul (reg_step _) h
theorem deg_smul (c : ℂ_[p]) (h : φ ∈ deRhamComplex.deg k) : c • φ ∈ deRhamComplex.deg k := Submodule.smul_mem (AlexanderSpanierCochain₃.deg Form.deg k) c h
theorem deg_mul {m} (h : φ ∈ deRhamComplex.deg k) (h' : ψ ∈ deRhamComplex.deg l) (e : k + l = m := by omega) : φ * ψ ∈ deRhamComplex.deg m := e ▸ AlexanderSpanierDeRhamCochain.deg_mul h h'
theorem reg_congr (h : ψ ∈ deRhamComplex.reg x) (e : gm x φ = gm x ψ) : φ ∈ deRhamComplex.reg x := by
  simpa using add_mem (isSoft_deRham.le x (gm_eq.1 e)) h

structure At (x : Pt p R) (φ ψ b : AlexanderSpanierDeRhamCochain p R) : Prop where
  right : ψ ∈ deRhamComplex.reg x
  reg : b ∈ deRhamComplex.reg x
  closed : gm x (AlexanderSpanierDeRhamCochain.D ψ) = 0
  eq : gm x φ = gm x ψ + gm x (AlexanderSpanierDeRhamCochain.D b)

theorem At.left {b} (h : At x φ ψ b) : φ ∈ deRhamComplex.reg x :=
  reg_congr (add_mem h.right (isSoft_deRham.d_reg _ _ h.reg)) (h.eq.trans (map_add ..).symm)
theorem At.closed' {b} (h : At x φ ψ b) : gm x (AlexanderSpanierDeRhamCochain.D φ) = 0 := by
  rw [gm_D (h.eq.trans (map_add ..).symm), map_add, AlexanderSpanierDeRhamCochain.D_D, add_zero, h.closed]

structure Coh (Z A : Set (Pt p R)) (k : ℤ) (φ ψ : AlexanderSpanierDeRhamCochain p R) : Prop where
  left : φ ∈ deRhamComplex.deg k
  right : ψ ∈ deRhamComplex.deg k
  prim : ∃ b ∈ deRhamComplex.deg (k - 1), (∀ x ∈ Z, At x φ ψ b) ∧ ∀ x ∈ Z, x ∉ A → gm x ψ = 0 ∧ gm x b = 0

namespace Coh
theorem refl (h : deRhamComplex.Cocycle Z k φ) (h0 : ∀ x ∈ Z, x ∉ A → φ ∈ deRhamComplex.null x) : Coh Z A k φ φ :=
  ⟨h.deg, h.deg, 0, zero_mem _, fun x hx => ⟨h.reg x hx, zero_mem _, gm_zero.2 (h.closed x hx), by simp⟩,
    fun x hx n => ⟨gm_zero.2 (h0 x hx n), map_zero _⟩⟩

theorem mono (h : Coh Z A k φ ψ) (hA : ∀ x ∈ Z, x ∈ A → x ∈ A') : Coh Z A' k φ ψ := by
  obtain ⟨a, a', b, d, h, n⟩ := h
  exact ⟨a, a', b, d, h, fun x hx m => n x hx (mt (hA x hx) m)⟩

theorem cast (h : Coh Z A k φ ψ) (e : k = l) : Coh Z A l φ ψ := e ▸ h

theorem null (h : Coh Z A k φ ψ) (hx : x ∈ Z) (m : x ∉ A) : gm x φ = 0 := by
  obtain ⟨-, -, b, -, h, n⟩ := h
  rw [(h x hx).eq, (n x hx m).1, gm_D0 (n x hx m).2, add_zero]

theorem symm (H : Coh Z A k φ ψ) : Coh Z A k ψ φ := by
  have ⟨a, a', b, d, h, n⟩ := H
  exact ⟨a', a, -b, neg_mem d, fun x hx => ⟨(h x hx).left, neg_mem (h x hx).reg, (h x hx).closed', by simp [(h x hx).eq]⟩,
    fun x hx m => ⟨H.null hx m, by simp [n x hx m]⟩⟩

theorem trans (h : Coh Z A k φ ψ) (h' : Coh Z A' k ψ χ) : Coh Z (A ∪ A') k φ χ := by
  obtain ⟨a, -, b, d, h, n⟩ := h
  obtain ⟨-, a', b', d', h', n'⟩ := h'
  exact ⟨a, a', b' + b, add_mem d' d, fun x hx => ⟨(h' x hx).right, add_mem (h' x hx).reg (h x hx).reg, (h' x hx).closed,
    by simp [(h x hx).eq, (h' x hx).eq, add_assoc]⟩, fun x hx m => by simp [n x hx (m ∘ .inl), n' x hx (m ∘ .inr)]⟩

theorem congr (h : Coh Z A k φ ψ) (hχ : χ ∈ deRhamComplex.deg k) (e : ∀ x ∈ Z, gm x χ = gm x φ) : Coh Z A k χ ψ := by
  obtain ⟨-, a, b, d, h, n⟩ := h
  exact ⟨hχ, a, b, d, fun x hx => { h x hx with eq := (e x hx).trans (h x hx).eq }, n⟩

theorem smul (h : Coh Z A k φ ψ) (c : ℂ_[p]) : Coh Z A k (c • φ) (c • ψ) := by
  obtain ⟨a, a', b, d, h, n⟩ := h
  exact ⟨deg_smul c a, deg_smul c a', _, deg_smul c d, fun x hx => ⟨reg_smul c (h x hx).right, reg_smul c (h x hx).reg,
    by simp [(h x hx).closed], by simp [(h x hx).eq]⟩, fun x hx m => by simp [n x hx m]⟩

theorem mul (h : Coh Z A k φ ψ) (H : Coh Z A' l φ' ψ') : Coh Z (A ∩ A') (k + l) (φ * φ') (ψ * ψ') := by
  obtain ⟨a, c, b, d, h, n⟩ := h
  have ⟨a', c', b', d', h', n'⟩ := H
  refine ⟨AlexanderSpanierDeRhamCochain.deg_mul a a', AlexanderSpanierDeRhamCochain.deg_mul c c', b * φ' + (-1 : ℂ_[p]) ^ k • (ψ * b'), add_mem (deg_mul d a') (deg_smul _ (deg_mul c d')),
    fun x hx => ?_, fun x hx m => ?_⟩
  · specialize h x hx; specialize h' x hx
    refine ⟨AlexanderSpanierDeRhamCochain.reg_mul h.right h'.right, add_mem (AlexanderSpanierDeRhamCochain.reg_mul h.reg h'.left) (reg_smul _ (AlexanderSpanierDeRhamCochain.reg_mul h.right h'.reg)), ?_, ?_⟩
    · simp [AlexanderSpanierDeRhamCochain.D_mul c, h.closed, h'.closed]
    · simp [AlexanderSpanierDeRhamCochain.D_mul c, AlexanderSpanierDeRhamCochain.D_mul d, h.closed, h'.closed', h.eq, h'.eq, smul_smul, ← mul_zpow, add_mul, mul_add]; abel
  · rcases not_and_or.1 m with m | m
    · simp [n x hx m]
    · simp [n' x hx m, H.null hx m]

theorem one : Coh Z univ 0 (1 : AlexanderSpanierDeRhamCochain p R) 1 :=
  refl ⟨by simpa using deg_step (g := (1 : Pt p R → ℂ_[p])) finite_range_const, fun x _ => by simpa using reg_step (x := x) 1,
    fun x _ => show AlexanderSpanierDeRhamCochain.D 1 ∈ _ by rw [D_one]; exact zero_mem _⟩ (by simp)

theorem list {A : ι → Set (Pt p R)} {k : ι → ℤ} {φ ψ : ι → AlexanderSpanierDeRhamCochain p R} (h : ∀ i, Coh Z (A i) (k i) (φ i) (ψ i)) :
    ∀ l : List ι, Coh Z {x | ∀ i ∈ l, x ∈ A i} (l.map k).sum (l.map φ).prod (l.map ψ).prod
  | [] => one.mono (by simp)
  | i :: l => ((h i).mul (list h l)).mono fun _ _ m => List.forall_mem_cons.2 m

theorem prod [Fintype ι] {A : ι → Set (Pt p R)} {φ ψ : ι → AlexanderSpanierDeRhamCochain p R} (h : ∀ i, Coh Z (A i) k (φ i) (ψ i)) :
    Coh Z {x | ∀ i, x ∈ A i} (k * Fintype.card ι) (AlexanderSpanierDeRhamCochain.prod φ) (AlexanderSpanierDeRhamCochain.prod ψ) :=
  ((list h Finset.univ.toList).mono (by simp)).cast (by simp [mul_comm])

theorem map (h : Coh Z A k φ ψ) (hf : MapsTo (Pt.comap f) Z' Z) : Coh Z' (Pt.comap f ⁻¹' A) k (AlexanderSpanierDeRhamCochain.map f φ) (AlexanderSpanierDeRhamCochain.map f ψ) := by
  obtain ⟨a, a', b, d, h, n⟩ := h
  refine ⟨deg_map a, deg_map a', AlexanderSpanierDeRhamCochain.map f b, deg_map d, fun x hx => ?_, fun x hx m => (n _ (hf hx) m).imp germ_map_eq_zero germ_map_eq_zero⟩
  specialize h _ (hf hx)
  refine ⟨reg_map h.right, reg_map h.reg, by rw [AlexanderSpanierDeRhamCochain.D_map, germ_map_eq_zero h.closed], ?_⟩
  rw [AlexanderSpanierDeRhamCochain.D_map, ← map_add, ← map_add, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact germ_map_eq_zero (by rw [map_sub, map_add, h.eq, sub_self])

theorem step (h : Coh Z A k φ ψ) (fin : (range g).Finite) (hc : ∀ x ∈ Z, x ∈ A → ∀ᶠ y in 𝓝 x, g y = g x) :
    Coh Z {x ∈ A | g x ≠ 0} k (AlexanderSpanierDeRhamCochain.step g * φ) (AlexanderSpanierDeRhamCochain.step g * ψ) := by
  obtain ⟨a, a', b, d, h, n⟩ := h
  have e := deg_step fin
  refine ⟨deg_mul e a, deg_mul e a', AlexanderSpanierDeRhamCochain.step g * b, deg_mul e d, fun x hx => ?_, fun x hx m => ?_⟩
  · specialize h x hx
    have : gm x (AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step g)) * gm x ψ = 0 ∧ gm x (AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step g)) * gm x b = 0 := by
      by_cases m : x ∈ A
      · rw [gm_D (ψ := g x • 1) (by simp [gm_step (hc x hx m)])]; simp [D_one]
      · simp [n x hx m]
    exact ⟨AlexanderSpanierDeRhamCochain.reg_mul (reg_step g) h.right, AlexanderSpanierDeRhamCochain.reg_mul (reg_step g) h.reg, by simp [AlexanderSpanierDeRhamCochain.D_mul e, this, h.closed],
      by simp [AlexanderSpanierDeRhamCochain.D_mul e, this, h.eq, mul_add]⟩
  · by_cases m' : x ∈ A
    · simp [gm_step (hc x hx m'), show g x = 0 from by_contra fun k => m ⟨m', k⟩]
    · simp [n x hx m']

theorem exact (h : Coh Z A k φ ψ) (hA : A ⊆ Z) (hc : IsCompact A) : deRhamComplex.Exact Z k (φ - ψ) := by
  obtain ⟨a, a', b, d, h, n⟩ := h
  exact ⟨sub_mem a a', b, ⟨d, fun x hx => (h x hx).reg, A, hA, hc, fun x hx => gm_zero.1 (n x hx.1 hx.2).2⟩,
    fun x hx => gm_eq.1 (by rw [map_sub, (h x hx).eq, add_sub_cancel_left]; rfl)⟩

theorem closed (h : Coh Z A k φ ψ) (hA : A ⊆ Z) (hc : IsCompact A) : deRhamComplex.Closed Z k ψ := by
  obtain ⟨-, a, b, -, h, n⟩ := h
  exact ⟨⟨a, fun x hx => (h x hx).right, A, hA, hc, fun x hx => gm_zero.1 (n x hx.1 hx.2).1⟩, fun x hx => gm_zero.1 (h x hx).closed⟩

theorem of_exact (h : deRhamComplex.Closed Z k φ) (e : deRhamComplex.Exact Z k (φ - ψ)) : ∃ A ⊆ Z, IsCompact A ∧ Coh Z A k φ ψ := by
  obtain ⟨⟨a, r, A, hA, cA, nA⟩, cl⟩ : deRhamComplex.Closed Z k ψ := by simpa using h.sub (isSoft_deRham.closed e)
  obtain ⟨b, ⟨d, r', B, hB, cB, nB⟩, n⟩ := e.prim
  exact ⟨_, union_subset hA hB, cA.union cB, h.deg, a, b, d, fun x hx => ⟨r x hx, r' x hx, gm_zero.2 (cl x hx),
    eq_add_of_sub_eq' ((map_sub ..).symm.trans (gm_eq.2 (n x hx)))⟩,
    fun x hx m => ⟨gm_zero.2 (nA x ⟨hx, m ∘ .inl⟩), gm_zero.2 (nB x ⟨hx, m ∘ .inr⟩)⟩⟩
end Coh

theorem exact_of_gm (h : φ ∈ deRhamComplex.deg k) (h' : ψ ∈ deRhamComplex.deg k) (e : ∀ x ∈ Z, gm x φ = gm x ψ) : deRhamComplex.Exact Z k (φ - ψ) :=
  ⟨sub_mem h h', 0, Cx.Closed.zero.toChain, fun x hx => by simpa using gm_eq.1 (e x hx)⟩

theorem exact_trans (h : deRhamComplex.Exact Z k (φ - ψ)) (h' : deRhamComplex.Exact Z k (ψ - χ)) : deRhamComplex.Exact Z k (φ - χ) := by simpa using h.add h'

theorem map_coprod [Fintype ι] (φ : ι → AlexanderSpanierDeRhamCochain p R) : AlexanderSpanierDeRhamCochain.map f (AlexanderSpanierDeRhamCochain.prod φ) = AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.map f (φ i) := by
  rw [AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map]; rfl

theorem gm_prod_zero [Fintype ι] {φ : ι → AlexanderSpanierDeRhamCochain p R} (i) (h : gm x (φ i) = 0) : gm x (AlexanderSpanierDeRhamCochain.prod φ) = 0 := by
  rw [AlexanderSpanierDeRhamCochain.prod, map_list_prod]; exact List.prod_eq_zero (by simpa using ⟨i, h⟩)
theorem gm_rim_eq_zero {r a} (h : x a ≠ r) : gm x (AlexanderSpanierDeRhamCochain.radialCocycle r a) = 0 := gm_zero.2 (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne h)
theorem gm_top {r a} (h : x a ≠ r) : gm x (AlexanderSpanierDeRhamCochain.top r a) = 0 := gm_zero.2 (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne h) _)

theorem gm_prod_step [Fintype ι] {g : ι → Pt p R → ℂ_[p]} (h : ∀ i, ∀ᶠ y in 𝓝 x, g i y = g i x) (φ : ι → AlexanderSpanierDeRhamCochain p R) :
    gm x (AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.step (g i) * φ i) = (∏ i, g i x) • gm x (AlexanderSpanierDeRhamCochain.prod φ) := by
  rw [AlexanderSpanierDeRhamCochain.prod, AlexanderSpanierDeRhamCochain.prod, ← Finset.prod_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, map_mul, ih, gm_step (h i), smul_one_mul, smul_mul_smul_comm]

theorem thin {z : ι → R} (hA : IsCompact A) {P : Pt p R → Prop} (h : ∀ x ∈ A, (∀ i, x (z i) = 0) → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝 0, ∀ x ∈ A, (∀ i, x (z i) ≤ r) → P x := by
  refine hA.eventually_forall_of_forall_eventually fun x hx => ?_
  by_cases e : ∀ i, x (z i) = 0
  · exact ((h x hx e).prod_inr_nhds _).mono fun _ k _ => k
  · obtain ⟨i, hi⟩ := not_forall.1 e
    filter_upwards [(isOpen_lt continuous_fst ((Pt.continuous_val (z i)).comp continuous_snd)).mem_nhds (x := (0, x)) ((x.nonneg _).lt_of_ne' hi)]
      with y hy k using ((k i).not_gt hy).elim

variable {V : Type} {z : ι → R} {v : V → Pt p R} {Ψ : V → ℂ_[p]}

theorem thin_const (h : IsTube Z z v Ψ g) : ∀ᶠ r in 𝓝 0, ∀ x ∈ Z, (∀ i, x (z i) ≤ r) → ∀ᶠ y in 𝓝 x, g y = g x := by
  obtain ⟨A, hA, c, n⟩ := h.supp
  have := thin (z := z) c (P := fun x => ∀ᶠ y in 𝓝 x, g y = g x) fun x hx e =>
    (h.const x (hA hx) e).eventually_nhds.mono fun y hy => by rwa [hy.self_of_nhds]
  filter_upwards [this] with r hr x hx e
  by_cases m : x ∈ A
  · exact hr x m e
  · rw [(n x ⟨hx, m⟩).eq_of_nhds]; exact n x ⟨hx, m⟩

theorem tube_supp (h : IsTube Z z v Ψ g) : ∃ A ⊆ Z, IsCompact A ∧ ∀ x ∈ Z, g x ≠ 0 → x ∈ A := by
  obtain ⟨A, hA, c, n⟩ := h.supp
  exact ⟨A, hA, c, fun x hx k => by_contra fun m => k (n x ⟨hx, m⟩).eq_of_nhds⟩

theorem thin_supp (h : IsTube Z z v Ψ g) (hv : ∀ x ∈ Z, (∀ i, x (z i) = 0) → x ∈ range v) {U} (hU : IsOpen U) (m : ∀ a, Ψ a ≠ 0 → v a ∈ U) :
    ∀ᶠ r in 𝓝 0, ∃ A ⊆ Z ∩ U, IsCompact A ∧ ∀ x ∈ Z, (∀ i, x (z i) ≤ r) → g x ≠ 0 → x ∈ A := by
  obtain ⟨A, hA, c, n⟩ := tube_supp h
  replace c := c.inter_right (isClosed_tsupport g)
  have := thin (z := z) c (P := (· ∈ U)) fun x hx e => by
    obtain ⟨a, rfl⟩ := hv x (hA hx.1) e
    refine hU.mem_nhds (m a fun k => notMem_tsupport_iff_eventuallyEq.2 ?_ hx.2)
    have := h.const _ (hA hx.1) e
    rwa [h.eq, k] at this
  filter_upwards [this] with r hr
  exact ⟨(A ∩ tsupport g) ∩ ⋂ i, {x | x (z i) ≤ r}, fun x hx => ⟨hA hx.1.1, hr x hx.1 (mem_iInter.1 hx.2 :)⟩,
    c.inter_right (isClosed_iInter fun i => isClosed_le (Pt.continuous_val _) continuous_const),
    fun x hx e k => ⟨⟨n x hx k, subset_tsupport _ k⟩, mem_iInter.2 e⟩⟩

theorem thin_eq (h : IsTube Z z v Ψ g) {T} (hT : IsClosed T) (hA : A ⊆ Z) (cA : IsCompact A) (n : ∀ x ∈ Z ∩ T, g' x ≠ 0 → x ∈ A)
    (e : ∀ x ∈ Z ∩ T, (∀ i, x (z i) = 0) → ∀ᶠ y in 𝓝 x, g' y = g x) : ∀ᶠ r in 𝓝 0, ∀ x ∈ Z ∩ T, (∀ i, x (z i) ≤ r) → g x = g' x := by
  obtain ⟨B, hB, cB, nB⟩ := tube_supp h
  have := thin (z := z) ((cA.union cB).inter_right hT) (P := fun x => g x = g' x) fun x hx k => by
    have m := union_subset hA hB hx.1
    filter_upwards [h.const x m k, e x ⟨m, hx.2⟩ k] with y a b using a.trans b.symm
  filter_upwards [this] with r hr x hx k
  by_cases m : x ∈ A ∪ B
  · exact hr x ⟨m, hx.2⟩ k
  · rw [not_imp_comm.1 (n x hx) (m ∘ .inl), not_imp_comm.1 (nB x hx.1) (m ∘ .inr)]
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr

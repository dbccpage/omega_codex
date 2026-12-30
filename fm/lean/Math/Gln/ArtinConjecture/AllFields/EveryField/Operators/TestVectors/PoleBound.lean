import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.Main
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A R B 𝒟 : Type} [CommRing A] [Algebra Λ A] [CommRing R] [Ring B] [Algebra R B] [AddCommGroup 𝒟] {u : P} {τ : 𝔰.Twist Λ A} {S : Set (Pl K)} {M : ℕ}
  {C : Submodule Λ A} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ H : GL (Fin N) (𝒦 u) → B} {t : (Af K)ˣ → A → Pole p ((F u).Idx N) → B}
open PartialKernel Filter
open Finsupp (liftAddHom)

variable (τ₀ : Off Λ 𝔰 A u) (int : ∀ x, ∃ z : Λ, τ₀.ψ x = algebraMap Λ A z)

theorem mem_of_cosets {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {m : Set G → 𝒟} (d : Kron.IsDist .univ m) {O : Subgroup G}
    (o : Kron.IsTest .univ (O : Set G)) {C : AddSubgroup 𝒟} (h : ∀ g, m ((· * g) ⁻¹' O) ∈ C) {U} (t : Kron.IsTest .univ U) (inv : ∀ a ∈ O, ∀ g ∈ U, a * g ∈ U) : m U ∈ C := by
  refine d.mem_of_cover t (𝓑 := {V | ∀ g ∈ V, V = (· * g⁻¹) ⁻¹' O}) (fun V a W b g m => by rw [a g m.1, b g m.2, Set.inter_self]) (fun V a => ?_)
    fun g m => ⟨(· * g⁻¹) ⁻¹' O, fun x k => Set.ext fun y => ?_, by simp, fun x k => by simpa using inv _ k g m⟩
  · obtain rfl | ⟨g, m⟩ := V.eq_empty_or_nonempty
    · exact ⟨⟨isCompact_empty, isOpen_empty, by simp⟩, d.empty ▸ C.zero_mem⟩
    rw [a g m]
    exact ⟨⟨(Homeomorph.mulRight g⁻¹).isCompact_preimage.2 o.1, o.2.preimage (continuous_mul_const _), by simp⟩, h _⟩
  · simpa [mul_assoc] using O.mul_mem_cancel_right (y := y * x⁻¹) k

variable (N 𝔰 u) in
theorem exists_locals (M : ℕ) [NeZero M] : ∃ O : ∀ v, Subgroup (GL (Fin N) (𝒦 v)), (∀ v, Kron.IsTest .univ (O v : Set (GL (Fin N) (𝒦 v)))) ∧
    ∀ a : ∀ v, GL (Fin N) (𝒦 v), (∀ v, a v ∈ O v) → ∃ g ∈ cong M K N, ∀ v, lo 𝔰 v g.val = (a v).val := by
  choose L hL using PartialKernel.exists_at N 𝔰
  refine ⟨fun v => (cong M K N).comap (L v).inc, fun v => ⟨(LeftInverse.isClosedEmbedding (L v).loc_inc (L v).cont_loc (L v).cont_inc).isCompact_preimage isCompact_cong, isOpen_cong.preimage (L v).cont_inc, Set.subset_univ _⟩, fun a m => ?_⟩
  suffices ∀ s : Finset P, ∃ g ∈ cong M K N, ∀ v ∈ s, lo 𝔰 v g.val = (a v).val by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert w s _ ih =>
    obtain ⟨g, k, e⟩ := ih
    refine ⟨part {𝔰.X.pl w} ((L w).inc (a w)) * part {𝔰.X.pl w}ᶜ g, mul_mem (part_mem_cong _ (m w)) (part_mem_cong _ k), fun v h => ?_⟩
    rw [Units.val_mul, map_mul, lo_part, lo_part]
    obtain rfl | n := eq_or_ne v w
    · have := congrArg Units.val ((L v).loc_inc (a v))
      rw [hL] at this
      rw [if_pos (Set.mem_singleton _), if_neg (by simp), mul_one]; exact this
    · simp [n, e v (Finset.mem_of_mem_insert_of_ne h n)]

include int

theorem nu_bound (v) {O : Subgroup (GL (Fin N) (𝒦 v))} (o : Kron.IsTest .univ (O : Set (GL (Fin N) (𝒦 v)))) :
    ∃ C : Submodule Λ A, C.FG ∧ ∀ U, Kron.IsTest .univ U → (∀ a ∈ O, ∀ g ∈ U, a * g ∈ U) → ∀ α, nu τ₀ v U α ∈ C := by
  have n := (isSetMeasure_nu τ₀ v).tendsToZeroCofinite o
  obtain ⟨C, fg, m, -⟩ := n.both
  refine ⟨C, fg, fun U t inv α => mem_of_cosets (C := C.toAddSubgroup) ((isSetMeasure_nu τ₀ v).dist α) o (fun g => ?_) t inv⟩
  have k := fs_closed (n.smul fun β => mx Λ (F v) 1 g β α) fun β => C.smul_mem _ (m β)
  by_cases h : v = u
  · simp only [nu, dif_pos h]; exact C.zero_mem
  simp only [nu, dif_neg h, mx] at k ⊢
  rw [fs_smul_ms_eq_det_inv_mul_ms_preimage _ _ (χ := psi 𝔰 τ₀.ψ v) (τ₀.bd v h).choose_spec o] at k
  obtain ⟨z, e⟩ : ∃ z : Λ, psi 𝔰 τ₀.ψ v (1 * g).det = algebraMap Λ A z := int _
  replace k := C.smul_mem z k
  rw [Algebra.smul_def, ← e, Units.mul_inv_cancel_left] at k
  simp only [one_mul] at k; exact k

variable (N) in
theorem exists_bound (M : ℕ) [NeZero M] : ∃ C : Submodule Λ A, C.FG ∧ ∀ S, wild p K ⊆ S → ∀ (s : List (MatrixSiteVertex k K N)) c, IsPartialKernelDistribution S τ₀ s c → ∀ Y, Kron.IsTest (invOn N S) Y →
    (∀ g ∈ cong M K N, ∀ y ∈ Y, (part (wild p K \ {𝔰.X.pl u}) g).val * y ∈ Y) → ∀ α, (c Y).1 α ∈ C := by
  obtain ⟨O, o, glue⟩ := exists_locals N 𝔰 M
  choose C fg hC using fun v => nu_bound τ₀ int v (o v)
  have (s : Finset P) : ∃ D : Submodule Λ A, D.FG ∧ ∀ x : P → A, (∀ v ∈ s, x v ∈ C v) → ∏ v ∈ s, x v ∈ D := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, Submodule.fg_span_singleton 1, fun _ _ => Submodule.mem_span_singleton_self _⟩
    | cons v s n ih =>
      obtain ⟨_, a, b⟩ := ih
      simp only [Finset.prod_cons, Finset.forall_mem_cons]; exact ⟨_, (fg v).mul a, fun x h => Submodule.mul_mem_mul h.1 (b x h.2)⟩
  obtain ⟨D, fg, hD⟩ := this {u}ᶜ
  refine ⟨D, fg, fun S le s c hc Y t inv α => ?_⟩
  have d : Kron.IsDist (invOn N S) fun Y => (c Y).1 α := fun U V a b j => congrArg (·.1 α) (hc.1 U V a b j)
  refine d.mem_of_cover t (Q := D.toAddSubgroup) (𝓑 := {V | ∃ b : Box 𝒦 N S, (∀ v ≠ u, ∀ a ∈ O v, ∀ g ∈ b.U v, a * g ∈ b.U v) ∧ 𝔰.box b.Y b.U = V}) ?_ ?_ fun y m => ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨⟨_, _, a.hY.inter b.hY.isClopen, fun v => (a.hU v).inter (b.hU v).isClopen⟩, fun v n x k g m => ⟨ha v n x k g m.1, hb v n x k g m.2⟩, Set.ext fun y => ?_⟩
    simp only [Set.mem_inter_iff, mem_box]
    rw [and_and_and_comm, ← forall_and]
    exact and_congr_right' (forall_congr' fun v => ⟨fun ⟨g, m, e⟩ => ⟨⟨g, m.1, e⟩, g, m.2, e⟩, fun ⟨⟨g, m, e⟩, h, n, f⟩ => ⟨g, ⟨m, Units.ext (f.symm.trans e) ▸ n⟩, e⟩⟩)
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨test_box 𝔰 b.hY b.hU, ?_⟩
    simp only [hc.2]
    split_ifs; swap; exact D.zero_mem
    refine fs_closed ((nul_cofinite_prod_poleAt (nul_cofinite_update_del (nul_cofinite_nu τ₀ b) u α)).smul _) fun β => D.smul_mem _ ?_
    rw [prod_update_poleAt, del]; split_ifs; swap; simp
    rw [one_mul]
    exact hD _ fun v m => hC v _ (b.hU v) (hb v (by simpa using m)) _
  obtain ⟨b, m, sub⟩ := box_cover 𝔰 le Y t y m
  obtain ⟨O', c, le, bot, eq⟩ : ∃ O' : ∀ v, Subgroup (GL (Fin N) (𝒦 v)), (∀ v, IsCompact (O' v : Set (GL (Fin N) (𝒦 v)))) ∧ O' ≤ O ∧ O' u = ⊥ ∧ ∀ v ≠ u, O' v = O v :=
    ⟨update O u ⊥, fun v => by obtain rfl | n := eq_or_ne v u; simp; simpa [n] using (o v).1, by simp, by simp, fun v n => update_of_ne n ..⟩
  rw [mem_box] at m
  refine ⟨_, ⟨⟨_, fun v => O' v * b.U v, b.hY, fun v => ⟨(c v).mul (b.hU v).1, (b.hU v).2.mul_left, Set.subset_univ _⟩⟩, ?_, rfl⟩,
    (mem_box 𝔰).2 ⟨m.1, fun v => (m.2 v).imp fun g => .imp_left fun k => ⟨1, one_mem _, g, k, one_mul g⟩⟩, fun z m => ?_⟩
  · rintro v n a k _ ⟨x, hx, g, hg, rfl⟩
    exact ⟨_, mul_mem ((eq v n).ge k) hx, g, hg, mul_assoc ..⟩
  obtain ⟨m, h⟩ := (mem_box 𝔰).1 m
  simp only [Set.mem_mul] at h
  choose x h e using h
  choose a ha w hw ex using h
  obtain ⟨g, k, eg⟩ := glue a⁻¹ fun v => inv_mem (le v (ha v))
  have := inv _ (inv_mem k) ((part (wild p K \ {𝔰.X.pl u}) g).val * z) (sub ((mem_box 𝔰).2 ⟨?_, fun v => ⟨w v, hw v, ?_⟩⟩))
  · rwa [map_inv, Units.inv_mul_cancel_left] at this
  · refine Set.mem_of_eq_of_mem (component_ext₂ fun w => ?_) m
    rw [component_slice, component_slice]
    exact if_ctx_congr .rfl (fun _ => rfl) fun n => by rw [map_mul, cp_part_eq_ite, if_neg (n ·.1), one_mul]
  rw [map_mul, lo_part, e, ← ex, eg]
  obtain rfl | n := eq_or_ne v u
  · rw [if_neg (·.2 rfl), Subgroup.mem_bot.1 (bot.le (ha v)), one_mul, one_mul]
  · rw [if_pos ⟨(mem_wild 𝔰).2 ⟨v, rfl⟩, by simpa⟩]; exact Units.inv_mul_cancel_left _ _

end ArtinAllFields.EF.Op.TestVectors₂

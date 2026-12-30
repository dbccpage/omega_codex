import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open InertHeckeOperators (IsLocalProductDecomposition)
variable {Γ G : Type} [Group Γ] [Group G] {M R : Rp G} {J : Subgroup G}
section one
variable {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p)
  {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ M.Y} (L : Lift σ M i Λ)
theorem up_fn {D : Submodule ℂ σ.Y} : Fn M (up M i D) := fun f a _ hy => up_le (X := (up M i D).comap f)
  (fun j hj u hu => mem_up (j := f ∘ₗ j) (fun g y => by simp [hj g y, a _]) hu) hy
include P
theorem dec (g) : ∃ c, p c = 1 ∧ g = i (p g) * c := ⟨_, P.p1 g, by group⟩
theorem ker_comm {c} (hc : p c = 1) (g y) : M.π c (M.π (i g) y) = M.π (i g) (M.π c y) := by
  rw [← Module.End.mul_apply, ← map_mul, ← (P.comm g c hc).eq, map_mul, Module.End.mul_apply]
theorem up_inv : IsInvariantSubmodule M (up M i (⊤ : Submodule ℂ σ.Y)) := fun g _ hy => up_le (X := (up M i ⊤).comap (M.π g))
  (fun j hj u _ => by
    obtain ⟨c, hc, e⟩ := dec P g
    show M.π g _ ∈ up M i ⊤
    rw [e, (P.comm _ c hc).eq, map_mul, Module.End.mul_apply, ← hj]
    exact mem_up (j := M.π c ∘ₗ j) (fun a y => by simp [hj a y, ker_comm P hc]) trivial) hy
theorem le_up {N} (hN : IsIrreducibleSubrepresentation M N) {j} (hj : j ∈ IntertwinersAlong σ M i) (j0 : j ≠ 0) (jN : ∀ y, j y ∈ N) :
    N ≤ up M i (⊤ : Submodule ℂ σ.Y) := by
  refine inf_eq_left.1 ((hN.2.2 _ inf_le_left fun g y hy => ⟨hN.2.1 g y hy.1, up_inv P g y hy.2⟩).resolve_left fun e => j0 ?_)
  exact LinearMap.ext fun y => (Submodule.eq_bot_iff _).1 e _ ⟨jN y, mem_up hj trivial⟩
include L
theorem Lift.mem_isotypic_fixed_of_fixed {y} (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (h : y ∈ UnitaryBaseChange.fx M J) : y ∈ up M i (UnitaryBaseChange.fx σ Jv) :=
  (L.fx hy).2 fun k hk => mem_fx_iff₂.1 h _ (P.iJ k hk)
theorem Lift.extension_mem_fixed_of_stable {A} (a : PreservesSubmodule (UnitaryBaseChange.fx σ Jv) A) {y} (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (h : y ∈ UnitaryBaseChange.fx M J) :
    Λ A y ∈ UnitaryBaseChange.fx M J := mem_fx_iff₂.2 fun g hg => by
  obtain ⟨c, hc, e⟩ := dec P g
  have := (P.mem hc).1 (e ▸ hg)
  rw [e, map_mul, Module.End.mul_apply, L.comm (ker_comm P hc) A y hy, mem_fx_iff₂.1 h c this.2]
  exact (L.fx (L.maps (D' := ⊤) (fun _ _ => trivial) y hy)).1 (L.maps a y (L.mem_isotypic_fixed_of_fixed P hy h)) _ this.1
theorem Lift.extension_hecke_comm (hJ : Fin' J) {A} (a : PreservesSubmodule (UnitaryBaseChange.fx σ Jv) A) {c} (hc : p c = 1) {y}
    (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (h : y ∈ UnitaryBaseChange.fx M J) : Λ A (hkL M J c y) = hkL M J c (Λ A y) := by
  choose r r1 r2 r3 using P.rep c hc
  have := (hJ c).to_subtype; have := Fintype.ofFinite (dc J c)
  have R := fun y (hy : y ∈ UnitaryBaseChange.fx M J) =>
    InertHeckeOperators.hk_eq M c r (fun a b h => Subtype.ext (by simpa [r2] using h)) (by ext; simp [r2]) hy
  rw [← hk_eq hJ, ← hk_eq hJ, R y h, R _ (L.extension_mem_fixed_of_stable P a hy h)]
  simp only [finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun b _ => (L.comm (ker_comm P (r1 b)) A y hy).symm
theorem Lift.hecke_local_eq_extension (hJ : Fin' J) (hv : Fin' Jv) (g) {y} (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (h : y ∈ UnitaryBaseChange.fx M J) :
    hkL M J (i g) y = Λ (hkL σ Jv g) y := by
  rw [L.hk hv g y hy, ← hk_eq hJ, P.heckeOperator_eq_local M g (hv g) h]; exact hk_eq (ρ := rs M i) hv g y
omit P
theorem Lift.st_inv (h : Prj M) {Y} (hY : IsInvariantSubmodule M Y) (A) {y} (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (h' : y ∈ Y) :
    Λ A y ∈ Y := by
  obtain ⟨q, a, b, c⟩ := h Y hY
  rw [← c y h', ← L.comm (fun g y => a _ y) A y hy]; exact b _
omit L
def ext (D : Submodule ℂ σ.Y) : Module.End ℂ D →ₗ[ℂ] Module.End ℂ σ.Y where
  toFun A := D.subtype ∘ₗ A ∘ₗ D.projectionOnto _ D.exists_isCompl.choose_spec
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp
theorem ext_val {D : Submodule ℂ σ.Y} (A) (y : D) : ext D A y = A y := by
  show (A _).1 = _; rw [Submodule.projectionOnto_apply_left]
theorem ext_mem {D : Submodule ℂ σ.Y} (A) (y) : ext D A y ∈ D := Subtype.prop _
theorem ext_mul {D : Submodule ℂ σ.Y} (A B) : ext D (A * B) = ext D A * ext D B :=
  LinearMap.ext fun y => (ext_val A _).symm
theorem ext_res {D : Submodule ℂ σ.Y} {A} (a : PreservesSubmodule D A) : ∀ y ∈ D, ext D (res D A) y = A y := fun y hy =>
  (ext_val _ ⟨y, hy⟩).trans (res_val a _)
include L
theorem Lift.alg {D : Submodule ℂ σ.Y} {V : Submodule ℂ M.Y} (le : V ≤ up M i D) (st : ∀ A, PreservesSubmodule D A → PreservesSubmodule V (Λ A)) :
    ∃ Λ₀ : Module.End ℂ D →ₗ[ℂ] Module.End ℂ V, (∀ x y, Λ₀ (x * y) = Λ₀ x * Λ₀ y) ∧ (∀ x, Λ₀ x = res V (Λ (ext D x))) ∧
      ∀ A, PreservesSubmodule D A → Λ₀ (res D A) = res V (Λ A) := by
  have s : ∀ x, PreservesSubmodule V (Λ (ext D x)) := fun x => st _ fun y _ => ext_mem x y
  exact ⟨{ toFun x := res V (Λ (ext D x))
           map_add' x y := by rw [map_add, map_add, res_add (s x) (s y)]
           map_smul' c x := by rw [map_smul, map_smul, res_smul (s x)]; rfl },
    fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk, ext_mul, L.mul, res_mul (s x) (s y)], fun _ => rfl,
    fun A a => res_congr fun y hy => L.congr (ext_res a) y (le hy)⟩
theorem Lift.tr {D : Submodule ℂ σ.Y} {V : Submodule ℂ M.Y} [FiniteDimensional ℂ D] [FiniteDimensional ℂ V]
    (le : V ≤ up M i D) (st : ∀ A, PreservesSubmodule D A → PreservesSubmodule V (Λ A)) {A} (a : PreservesSubmodule D A) :
    trOn V (Λ A) * Module.finrank ℂ D = trOn D A * Module.finrank ℂ V := by
  obtain ⟨Λ₀, h1, -, h3⟩ := L.alg le st
  obtain ⟨c, hc⟩ := SimpleTraceFormula.SmoothConvolutionOperator.tau (LinearMap.trace ℂ V ∘ₗ Λ₀) fun x y => by
    simp only [LinearMap.comp_apply, h1]; exact LinearMap.trace_mul_comm _ _ _
  have k : ∀ A, PreservesSubmodule D A → trOn V (Λ A) = c * trOn D A := fun A a => by
    rw [trOn_res, trOn_res, ← h3 A a, ← hc]; rfl
  rw [k A a, ← trOn_one, ← trOn_one (V := V), ← trOn_congr (A := Λ 1) fun y hy => L.one y (up_mono le_top (le hy)),
    k 1 PreservesSubmodule.one]
  ring
end one
structure ProjectorPlaceData (R : Rp G) (J : Subgroup G) (e : G → G) where
  𝒜 : Set (Module.End ℂ R.Y)
  ε : Module.End ℂ R.Y
  st : ∀ x ∈ 𝒜, PreservesSubmodule (fx R J) x
  cen : ∀ x ∈ 𝒜, ∀ X : Module.End ℂ R.Y, (∀ g, Commute X (R.π (e g))) → Commute X x
  εm : ε ∈ 𝒜
  εε : ε * ε = ε
  rk : ∀ g, ∃ c : ℂ, ε * R.π (e g) * ε = c • ε
  ne : ∀ y ∈ fx R J, y ≠ 0 → ∃ x ∈ 𝒜, ε (x y) ≠ 0
def ProjectorPlaceData.T {e : G → G} (d : ProjectorPlaceData R J e) (a : Module.End ℂ R.Y) (τ : ℂ) : Prop :=
  a ∈ d.𝒜 ∧ TF (res (fx R J) '' d.𝒜) (res _ a) (res _ d.ε) τ
theorem exists_placeData {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p)
    {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ R.Y} (L : Lift σ R i Λ) (top : up R i (⊤ : Submodule ℂ σ.Y) = ⊤)
    [FiniteDimensional ℂ (fx σ Jv)] (ne : fx σ Jv ≠ ⊥) : ∃ d : ProjectorPlaceData R J (fun g => i (p g)),
    d.𝒜 = Λ '' {A | PreservesSubmodule (fx σ Jv) A} ∧ (∀ A, PreservesSubmodule (fx σ Jv) A → d.T (Λ A) (trOn (fx σ Jv) A)) ∧
    (Module.finrank ℂ (fx σ Jv) = 1 → ∀ y ∈ fx R J, d.ε y = y) := by
  have t : ∀ y, y ∈ up R i (⊤ : Submodule ℂ σ.Y) := fun y => top ▸ trivial
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨φ, hφ⟩ : ∃ φ : σ.Y →ₗ[ℂ] ℂ, φ u = 1 := by
    obtain ⟨φ, h⟩ := not_forall.1 ((Module.forall_dual_apply_eq_zero_iff ℂ u).not.2 u0)
    exact ⟨(φ u)⁻¹ • φ, by simp [inv_mul_cancel₀ h]⟩
  have s : ∀ ψ : σ.Y →ₗ[ℂ] ℂ, PreservesSubmodule (fx σ Jv) (ψ.smulRight u) := fun ψ y _ => Submodule.smul_mem _ _ hu
  have st : ∀ A, PreservesSubmodule (fx σ Jv) A → PreservesSubmodule (fx R J) (Λ A) := fun A a y hy => L.extension_mem_fixed_of_stable P a (t y) hy
  have le : fx R J ≤ up R i (fx σ Jv) := fun y hy => L.mem_isotypic_fixed_of_fixed P (t y) hy
  have tr1 : trOn (fx σ Jv) (φ.smulRight u) = 1 := by
    rw [trOn_res, show res _ (φ.smulRight u) = (φ ∘ₗ (fx σ Jv).subtype).smulRight ⟨u, hu⟩ by
      ext y; simp [res_val (s φ)], LinearMap.trace_smulRight]; exact hφ
  refine ⟨⟨Λ '' {A | PreservesSubmodule (fx σ Jv) A}, Λ (φ.smulRight u), by rintro _ ⟨A, a, rfl⟩; exact st A a, ?_, ⟨_, s φ, rfl⟩, ?_,
    fun g => ⟨φ (σ.π (p g) u), ?_⟩, fun y hy y0 => ?_⟩, rfl, fun A a => ⟨⟨A, a, rfl⟩, ?_⟩, fun h y hy => ?_⟩
  · rintro _ ⟨A, a, rfl⟩ X hX
    exact LinearMap.ext fun y => L.comm (fun g y => by simpa [P.pi] using LinearMap.congr_fun (hX (i g)).eq y) A y (t y)
  · rw [← L.mul]; congr 1; ext; simp [hφ]
  · rw [← show Λ (σ.π (p g)) = R.π (i (p g)) from LinearMap.ext fun y => L.act _ y (t y), ← L.mul, ← L.mul, ← map_smul]
    congr 1; ext; simp [smul_smul, mul_comm]
  · obtain ⟨ψ, h⟩ := L.ne (t y) y0 u0
    refine ⟨_, ⟨_, s ψ, rfl⟩, ?_⟩
    rwa [← Module.End.mul_apply, ← L.mul, show φ.smulRight u * ψ.smulRight u = ψ.smulRight u by ext; simp [hφ]]
  · obtain ⟨Λ₀, h1, h2, h3⟩ := L.alg le st
    have := TF_of_end_lift Λ₀ h1 (res _ A) (res _ (φ.smulRight u)) (by rw [← trOn_res, tr1])
    rw [h3 A a, h3 _ (s φ), ← trOn_res] at this
    refine ⟨⟨_, ⟨A, a, rfl⟩, rfl⟩, ⟨_, ⟨_, s φ, rfl⟩, rfl⟩, fun f hf => this.2.2 f ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hf _ ⟨_, ⟨_, fun y _ => ext_mem x y, rfl⟩, (h2 x).symm⟩ _ ⟨_, ⟨_, fun z _ => ext_mem y z, rfl⟩, (h2 y).symm⟩
  · refine (L.congr (B := 1) (fun z hz => ?_) y (le hy)).trans (L.one y (t y))
    obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, hu⟩ : fx σ Jv) (fun e => u0 (congrArg Subtype.val e))).1 h ⟨z, hz⟩
    obtain rfl : c • u = z := congrArg Subtype.val e
    simp [hφ]
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
variable {G P : Type} [Group G] {R : Rp G} {J : Subgroup G} {e : P → G → G} (d : ∀ p, ProjectorPlaceData R J (e p))
  (ec : ∀ p q, p ≠ q → ∀ g g', Commute (e p g) (e q g'))
def idempotentFixedVectors (s : Set P) : Submodule ℂ R.Y := fx R J ⊓ ⨅ p ∈ s, LinearMap.eqLocus (d p).ε 1
theorem mem_idempotentFixedVectors {s y} : y ∈ idempotentFixedVectors d s ↔ y ∈ fx R J ∧ ∀ p ∈ s, (d p).ε y = y := by simp [idempotentFixedVectors]
theorem st_prod {Y : Type} [AddCommGroup Y] [Module ℂ Y] {V : Submodule ℂ Y} (a : P → Module.End ℂ Y) (l : List P)
    (h : ∀ p ∈ l, PreservesSubmodule V (a p)) : PreservesSubmodule V (l.map a).prod ∧ res V (l.map a).prod = (l.map fun p => res V (a p)).prod := by
  induction l with
  | nil => exact ⟨PreservesSubmodule.one, res_one⟩
  | cons p l ih =>
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have a := h p List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    exact ⟨a.mul this.1, by rw [res_mul a this.1, this.2]⟩
theorem prod_fix {Y : Type} [AddCommGroup Y] [Module ℂ Y] (a : P → Module.End ℂ Y) (l : List P) {y}
    (h : ∀ p ∈ l, a p y = y) : (l.map a).prod y = y := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih fun q hq => h q (List.mem_cons_of_mem _ hq), h p List.mem_cons_self]
theorem comm_prod {A : Type} [Monoid A] (a : P → A) (l : List P) {x} (h : ∀ p ∈ l, Commute x (a p)) :
    Commute x (l.map a).prod := Commute.list_prod_right _ _ fun y hy => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact h q hq
theorem prod_abs {A : Type} [Monoid A] (a : P → A) (l : List P) (c : ∀ p ∈ l, ∀ q ∈ l, Commute (a p) (a q))
    (i : ∀ p ∈ l, a p * a p = a p) : ∀ p ∈ l, a p * (l.map a).prod = (l.map a).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    intro p hp
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 hp with rfl | h
    · rw [i p hp]
    · rw [(c p hp q List.mem_cons_self).eq, mul_assoc, ih (fun a ha b hb => c a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) (fun a ha => i a (List.mem_cons_of_mem _ ha)) p h]
include ec
theorem d_pi {p q} (h : p ≠ q) {x} (hx : x ∈ (d p).𝒜) (g) : Commute x (R.π (e q g)) :=
  ((d p).cen x hx _ fun g' => (ec q p h.symm g g').map R.π).symm
theorem d_comm {p q} (h : p ≠ q) {x y} (hx : x ∈ (d p).𝒜) (hy : y ∈ (d q).𝒜) : Commute x y :=
  (d q).cen y hy x (d_pi d ec h hx)
theorem ε_comm (p q) : Commute (d p).ε (d q).ε :=
  if h : p = q then h ▸ Commute.refl _ else d_comm d ec h (d p).εm (d q).εm
theorem idempotentFixedVectors_ne_bot (ne : fx R J ≠ ⊥) (s : Finset P) : idempotentFixedVectors d s ≠ ⊥ := by
  induction s using Finset.induction_on with
  | empty => simpa [idempotentFixedVectors] using ne
  | insert p s hp ih =>
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 ih
    rw [mem_idempotentFixedVectors] at hy
    obtain ⟨x, hx, k⟩ := (d p).ne y hy.1 y0
    refine (Submodule.ne_bot_iff _).2 ⟨_, (mem_idempotentFixedVectors d).2 ⟨(d p).st _ (d p).εm _ ((d p).st x hx y hy.1), fun q hq => ?_⟩, k⟩
    rcases Finset.mem_insert.1 hq with rfl | h
    · exact LinearMap.congr_fun (d q).εε _
    · have := ((ε_comm d ec q p).mul_right (d_comm d ec (fun e : q = p => hp (e ▸ h)) (d q).εm hx)).eq
      simpa [hy.2 q h] using LinearMap.congr_fun this y
theorem prod_mem (l : List P) : ∀ y ∈ fx R J, (l.map fun p => (d p).ε).prod y ∈ idempotentFixedVectors d {p | p ∈ l} := fun y hy =>
  (mem_idempotentFixedVectors d).2 ⟨(st_prod _ l fun p _ => (d p).st _ (d p).εm).1 y hy, fun p hp => LinearMap.congr_fun
    (prod_abs _ l (fun p _ q _ => ε_comm d ec p q) (fun p _ => (d p).εε) p hp) y⟩
theorem tr_prod {K : Module.End ℂ R.Y} (sK : PreservesSubmodule (fx R J) K) (ℬ : Set (Module.End ℂ R.Y)) (l : List P) (nd : l.Nodup)
    (sB : ∀ x ∈ ℬ, PreservesSubmodule (fx R J) x ∧ ∀ p ∈ l, ∀ y ∈ (d p).𝒜, Commute x y)
    (hK : ∀ p ∈ l, ∀ x ∈ (d p).𝒜, Commute K x ∨ ∃ x' ∈ ℬ, K * x = x' * K ∧ K * x' = x * K)
    (a : P → Module.End ℂ R.Y) (τ : P → ℂ) (h : ∀ p ∈ l, (d p).T (a p) (τ p)) :
    trOn (fx R J) (K * (l.map a).prod) = (l.map τ).prod * trOn (fx R J) (K * (l.map fun p => (d p).ε).prod) := by
  have rc : ∀ {x y}, PreservesSubmodule (fx R J) x → PreservesSubmodule (fx R J) y → Commute x y → Commute (res (fx R J) x) (res _ y) := fun a b c => by
    rw [Commute, SemiconjBy, ← res_mul a b, ← res_mul b a, c.eq]
  have s1 := st_prod a l fun p hp => (d p).st _ (h p hp).1
  have s2 := st_prod _ l fun p _ => (d p).st _ (d p).εm
  have := multi (fun p => res (fx R J) '' (d p).𝒜) (fun p => res _ (a p)) (fun p => res _ (d p).ε) τ
    {X | ∀ x ∈ ℬ, Commute (res _ x) X} (LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ (res _ K))
    (fun x hx y hy z hz => (hx z hz).mul_right (hy z hz)) l nd (fun p hp => ⟨(h p hp).2, by
      rintro _ ⟨y, hy, rfl⟩ x hx; exact rc (sB x hx).1 ((d p).st y hy) ((sB x hx).2 p hp y hy)⟩) (by
      rintro p hp _ ⟨x, hx, rfl⟩ y hy
      have sx := (d p).st x hx
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rcases hK p hp x hx with c | ⟨x', b, c, c'⟩
      · rw [← mul_assoc, (rc sK sx c).eq, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
      · have s' := (sB x' b).1
        rw [← mul_assoc, ← res_mul sK sx, c, res_mul s' sK, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, ← (hy x' b).eq,
          ← mul_assoc, ← res_mul sK s', c', res_mul sx sK, mul_assoc, LinearMap.trace_mul_comm, mul_assoc]) (by
      rintro p hp q hq ne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact rc ((d p).st x hx) ((d q).st y hy) (d_comm d ec ne hx hy)) 1 (fun _ _ => Commute.one_right _)
    fun _ _ _ _ => Commute.one_right _
  rw [trOn_res, trOn_res, res_mul sK s1.1, res_mul sK s2.1, s1.2, s2.2]
  simpa using this
variable [FiniteDimensional ℂ (fx R J)]
theorem tr_G (ne : fx R J ≠ ⊥) (l : List P) (nd : l.Nodup) : ∃ m : ℕ, 1 ≤ m ∧ ∀ (a : P → Module.End ℂ R.Y) (τ : P → ℂ),
    (∀ p ∈ l, (d p).T (a p) (τ p)) → trOn (fx R J) (l.map a).prod = (l.map τ).prod * m := by
  have le : idempotentFixedVectors d {p | p ∈ l} ≤ fx R J := inf_le_left
  have := Submodule.finiteDimensional_of_le le
  refine ⟨Module.finrank ℂ (idempotentFixedVectors d {p | p ∈ l}), Nat.one_le_iff_ne_zero.2 fun h => ?_, fun a τ h => ?_⟩
  · exact idempotentFixedVectors_ne_bot d ec ne l.toFinset (by simpa using Submodule.finrank_eq_zero.1 h)
  · have := tr_prod d ec PreservesSubmodule.one ∅ l nd (by simp) (fun _ _ _ _ => .inl (Commute.one_left _)) a τ h
    rw [trOn_idem le (prod_mem d ec l) (fun y hy => prod_fix _ l ((mem_idempotentFixedVectors d).1 hy).2) PreservesSubmodule.one, trOn_one, one_mul] at this
    exact this
omit [FiniteDimensional ℂ (fx R J)]
theorem rk1 (hR : SymplecticTransfer.Irred R.π) (dec : ∀ g, ∃ S : Finset P, ∀ l : List P, l.Nodup → (∀ p ∈ S, p ∈ l) →
    ∃ j ∈ J, g = (l.map fun p => e p g).prod * j) {y} (hy : y ∈ idempotentFixedVectors d Set.univ) (y0 : y ≠ 0) :
    idempotentFixedVectors d Set.univ ≤ ℂ ∙ y := by
  rw [mem_idempotentFixedVectors] at hy
  have k : ∀ (g) (l : List P), l.Nodup → ∃ c : ℂ, (l.map fun p => (d p).ε).prod (R.π (l.map fun p => e p g).prod y) = c • y := by
    intro g l nd
    induction l with
    | nil => exact ⟨1, by simp⟩
    | cons p l ih =>
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      obtain ⟨c, hc⟩ := ih n2
      obtain ⟨c', hc'⟩ := (d p).rk g
      have := (comm_prod (fun p => (d p).ε) l fun q hq => (d_pi d ec (fun e : q = p => n1 (e ▸ hq)) (d q).εm g).symm).eq
      have h2 := LinearMap.congr_fun hc' y
      simp only [Module.End.mul_apply, hy.2 p trivial, LinearMap.smul_apply] at h2
      refine ⟨c * c', ?_⟩
      simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
      rw [← Module.End.mul_apply (List.prod _), ← this, Module.End.mul_apply, hc, map_smul, map_smul, h2, smul_smul]
  let W : Submodule ℂ R.Y :=
    { carrier := {z | ∃ S : Finset P, ∀ l : List P, l.Nodup → (∀ p ∈ S, p ∈ l) → (l.map fun p => (d p).ε).prod z ∈ ℂ ∙ y}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := fun ⟨S, a⟩ ⟨T, b⟩ => ⟨S ∪ T, fun l nd h => by
        rw [map_add]; exact add_mem (a l nd fun p hp => h p (by simp [hp])) (b l nd fun p hp => h p (by simp [hp]))⟩
      smul_mem' := fun c _ ⟨S, a⟩ => ⟨S, fun l nd h => by rw [map_smul]; exact Submodule.smul_mem _ _ (a l nd h)⟩ }
  have o : Submodule.span ℂ (Set.range fun g => R.π g y) = ⊤ := (hR.2 _ fun g z hz =>
    (Submodule.span_le (p := (Submodule.span ℂ (Set.range fun g => R.π g y)).comap (R.π g))).2 (by
      rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, by simp⟩) hz).resolve_left fun e =>
    y0 ((Submodule.eq_bot_iff _).1 e y (Submodule.subset_span ⟨1, by simp⟩))
  have w : ⊤ ≤ W := o ▸ Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩
    refine (dec g).imp fun S hS l nd h => ?_
    obtain ⟨j, hj, e⟩ := hS l nd h
    obtain ⟨c, hc⟩ := k g l nd
    beta_reduce
    rw [e, map_mul, Module.End.mul_apply, mem_fx_iff₂.1 hy.1 j hj, hc]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  intro z hz
  obtain ⟨S, hS⟩ := w (Submodule.mem_top (x := z))
  have := hS S.toList S.nodup_toList fun p hp => Finset.mem_toList.2 hp
  rwa [prod_fix _ _ fun p _ => ((mem_idempotentFixedVectors d).1 hz).2 p trivial] at this
theorem tr_sign [FiniteDimensional ℂ (fx R J)] (hR : SymplecticTransfer.Irred R.π) (dec : ∀ g, ∃ S : Finset P, ∀ l : List P, l.Nodup →
    (∀ p ∈ S, p ∈ l) → ∃ j ∈ J, g = (l.map fun p => e p g).prod * j) (ne : fx R J ≠ ⊥) {K : Module.End ℂ R.Y}
    (sK : PreservesSubmodule (fx R J) K) (KK : K * K = 1) (l : List P) (c : P → P) (hc : ∀ w ∈ l, (d (c w)).ε = K * (d w).ε * K)
    (ho : ∀ p, p ∈ l ∨ (∃ w ∈ l, p = c w) ∨ ∀ y ∈ fx R J, (d p).ε y = y) :
    ‖trOn (fx R J) (K * (l.map fun p => (d p).ε).prod)‖ = 1 := by
  set ε := (l.map fun p => (d p).ε).prod with hε
  have kk : ∀ y, K (K y) = y := LinearMap.congr_fun KK
  have sε : PreservesSubmodule (fx R J) ε := fun y hy => (prod_mem d ec l y hy).1
  have f1 : ∀ y ∈ fx R J, ∀ p ∈ l, (d p).ε (ε y) = ε y := fun y hy => ((mem_idempotentFixedVectors d).1 (prod_mem d ec l y hy)).2
  have mU : ∀ y ∈ fx R J, (∀ p ∈ l, (d p).ε y = y ∧ (d (c p)).ε y = y) → y ∈ idempotentFixedVectors d Set.univ := fun y hy h =>
    (mem_idempotentFixedVectors d).2 ⟨hy, fun p _ => by
      rcases ho p with a | ⟨w, a, rfl⟩ | a
      exacts [(h p a).1, (h w a).2, a y hy]⟩
  have kU : PreservesSubmodule (idempotentFixedVectors d Set.univ) K := fun y hy => by
    rw [mem_idempotentFixedVectors] at hy
    refine mU _ (sK y hy.1) fun p hp => ⟨?_, by simp [hc p hp, kk, hy.2 p trivial]⟩
    have := hy.2 (c p) trivial
    rw [hc p hp] at this
    simpa [kk] using congrArg K this
  have s' : PreservesSubmodule (fx R J) (K * ε * K) := (sK.mul sε).mul sK
  rw [trOn_congr (B := (K * ε * K) * (K * ε)) fun y hy => by
      simp only [Module.End.mul_apply, kk]; exact congrArg K (prod_fix _ l (f1 y hy)).symm,
    trOn_comm s' (sK.mul sε), mul_assoc, trOn_idem (U := idempotentFixedVectors d Set.univ) (P := ε * (K * ε * K)) inf_le_left (fun y hy => mU _ (sε _ (s' y hy))
      fun p hp => ⟨f1 _ (s' y hy) p hp, ?_⟩) (fun y hy => ?_) kU]
  · obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 (idempotentFixedVectors_ne_bot d ec ne (l.toFinset ∪ l.toFinset.image c))
    rw [mem_idempotentFixedVectors] at hy
    have hy' := mU y hy.1 fun p hp => ⟨hy.2 p (by simp [hp]), hy.2 _ (by simp; exact .inr ⟨p, hp, rfl⟩)⟩
    have le := rk1 d ec hR dec hy' y0
    obtain ⟨η, hη⟩ := Submodule.mem_span_singleton.1 (le (kU y hy'))
    have e : idempotentFixedVectors d Set.univ = ℂ ∙ y := le_antisymm le ((Submodule.span_singleton_le_iff_mem _ _).2 hy')
    have h2 : η * η = 1 := by
      have := kk y
      rw [← hη, map_smul, ← hη, smul_smul] at this
      exact smul_left_injective ℂ y0 (by simpa using this)
    rw [e, trOn_congr (B := η • 1) fun z hz => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      simp [← hη, smul_smul, mul_comm], trOn_smul PreservesSubmodule.one, trOn_one, finrank_span_singleton y0]
    have := congrArg norm h2
    rw [norm_mul, norm_one] at this
    simpa using (mul_self_eq_one_iff.1 this).resolve_right (by linarith [norm_nonneg η])
  · have := (comm_prod (fun p => (d p).ε) l fun q _ => ε_comm d ec (c p) q).eq
    rw [Module.End.mul_apply, ← Module.End.mul_apply (d (c p)).ε, this, Module.End.mul_apply, hc p hp]
    simp only [Module.End.mul_apply, kk, f1 _ (sK y hy) p hp]
    rfl
  · have a := prod_fix (fun p => (d p).ε) l fun p _ => ((mem_idempotentFixedVectors d).1 (kU y hy)).2 p trivial
    have b := prod_fix (fun p => (d p).ε) l fun p _ => ((mem_idempotentFixedVectors d).1 hy).2 p trivial
    simp [hε, a, b, kk]
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open InertHeckeOperators (IsLocalProductDecomposition)
section nil
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {A B : Module.End ℂ Y} {a b : ℂ} {y : Y}
def Nil (y : Y) (A : Module.End ℂ Y) (a : ℂ) : Prop := ∃ m : ℕ, ((A - a • 1) ^ m) y = 0
theorem nil_add (c : Commute A B) {m k} (hx : (A ^ m) y = 0) (hy : (B ^ k) y = 0) : ((A + B) ^ (m + k)) y = 0 := by
  rw [c.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [LinearMap.smul_apply]
  by_cases h : m ≤ p.1
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le' h
    rw [(c.pow_pow _ _).eq, e, pow_add]; simp [hx]
  · obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le' (show k ≤ p.2 by omega)
    rw [e, pow_add]; simp [hy]
theorem cs (c : Commute A B) (a : ℂ) : Commute (A - a • 1) B := c.sub_left ((Commute.one_left _).smul_left a)
theorem Nil.mul (c : Commute A B) (h : Nil y A a) (h' : Nil y B b) : Nil y (A * B) (a * b) := by
  obtain ⟨m, h⟩ := h; obtain ⟨k, h'⟩ := h'
  refine ⟨m + k, ?_⟩
  rw [show A * B - (a * b) • 1 = B * (A - a • 1) + a • (B - b • 1) by
    rw [c.eq, mul_sub, smul_sub, mul_smul]; simp]
  exact nil_add (((cs (Commute.refl B) b).symm.mul_left (cs (cs c.symm b).symm a)).smul_right a)
    (by rw [(cs c a).symm.mul_pow]; simp [h]) (by rw [smul_pow]; simp [h'])
theorem Nil.div (c : Commute A B) (b0 : b ≠ 0) (h : Nil y (A * B) (a * b)) (h' : Nil y B b) : Nil y A a := by
  obtain ⟨m, h⟩ := h; obtain ⟨k, h'⟩ := h'
  have := nil_add (B := (-a) • (B - b • 1)) ((cs (cs (c.symm.mul_right (Commute.refl B)) b).symm _).smul_right _) h
    (k := k) (by rw [smul_pow]; simp [h'])
  rw [show A * B - (a * b) • 1 + (-a) • (B - b • 1) = B * (A - a • 1) by
    rw [c.eq, mul_sub, smul_sub, mul_smul]; simp [sub_eq_add_neg, add_assoc], (cs c a).symm.mul_pow] at this
  refine ⟨m + k, Submodule.disjoint_def.1 (B.disjoint_genEigenspace b0 ⊤ ⊤) _ ?_ ?_⟩
  · refine (B.mem_maxGenEigenspace _ _).2 ⟨k, ?_⟩
    rw [← Module.End.mul_apply, ((cs (cs c a).symm b).pow_pow _ _).eq]; simp [h']
  · exact (B.mem_maxGenEigenspace _ _).2 ⟨m + k, by simpa using this⟩
variable {V : Submodule ℂ Y}
theorem nil_res (s : PreservesSubmodule V A) (hy : y ∈ V) : Nil (⟨y, hy⟩ : V) (res V A) a ↔ Nil y A a := exists_congr fun m => by
  rw [← show _ = ((A - a • 1) ^ m) y from pow_map V.subtype (V := ⊤) (fun _ _ => trivial) (fun y _ => res_val s y) a m ⟨y, hy⟩ trivial]
  simp
theorem Nil.congr (s : PreservesSubmodule V A) (hy : y ∈ V) (e : ∀ y ∈ V, A y = B y) (h : Nil y A a) : Nil y B a := by
  rwa [← nil_res (fun y h => e y h ▸ s y h) hy, ← res_congr e, nil_res s]
theorem rcomm (s : PreservesSubmodule V A) (s' : PreservesSubmodule V B) (c : ∀ y ∈ V, A (B y) = B (A y)) : Commute (res V A) (res V B) := by
  rw [Commute, SemiconjBy, ← res_mul s s', ← res_mul s' s]; exact res_congr c
theorem Nil.mul' (s : PreservesSubmodule V A) (s' : PreservesSubmodule V B) (hy : y ∈ V) (c : ∀ y ∈ V, A (B y) = B (A y)) (h : Nil y A a) (h' : Nil y B b) :
    Nil y (A * B) (a * b) := by
  rw [← nil_res (s.mul s') hy, res_mul s s']
  exact ((nil_res s hy).2 h).mul (rcomm s s' c) ((nil_res s' hy).2 h')
theorem Nil.div' (s : PreservesSubmodule V A) (s' : PreservesSubmodule V B) (hy : y ∈ V) (c : ∀ y ∈ V, A (B y) = B (A y)) (b0 : b ≠ 0)
    (h : Nil y (A * B) (a * b)) (h' : Nil y B b) : Nil y A a := by
  rw [← nil_res (s.mul s') hy, res_mul s s'] at h
  exact (nil_res s hy).1 (h.div (rcomm s s' c) b0 ((nil_res s' hy).2 h'))
end nil
variable {G : Type} [Group G] (M : Rp G) {J : Subgroup G} (hJ : Fin' J)
section one
variable {Γ : Type} [Group Γ] {Jv : Subgroup Γ} {i : Γ →* G} {p : G →* Γ} (P : IsLocalProductDecomposition J Jv i p) (hv : Fin' Jv)
include hJ P hv
theorem heckeOp_local_eq_restrict (g) : ∀ y ∈ fx M J, hkL M J (i g) y = hkL (rs M i) Jv g y := fun y hy => by
  rw [← hk_eq hJ, P.heckeOperator_eq_local M g (hv g) hy]; exact hk_eq (ρ := rs M i) hv g y
theorem heckeOp_local_mul (g) {c} (hc : p c = 1) : ∀ y ∈ fx M J, hkL M J (i g * c) y = hkL M J (i g) (hkL M J c y) := fun y hy => by
  rw [heckeOp_local_eq_restrict M hJ P hv g _ (hkL_stable_fx hJ c y hy), ← hk_eq hJ, ← hk_eq hJ, P.heckeOperator_mul M g c hc (hv g) (hJ c) hy]
  exact hk_eq (ρ := rs M i) hv g _
theorem heckeOp_local_comm (g) {c} (hc : p c = 1) : ∀ y ∈ fx M J, hkL M J (i g) (hkL M J c y) = hkL M J c (hkL M J (i g) y) :=
    fun y hy => by
  rw [heckeOp_local_eq_restrict M hJ P hv g _ (hkL_stable_fx hJ c y hy), ← hk_eq hJ, ← hk_eq hJ, ← hk_eq hJ, ← P.local_heckeOperator_comm M g c hc (hv g) (hJ c) hy]
  exact (hk_eq (ρ := rs M i) hv g _).symm
theorem nil_loc {g a y} (hy : y ∈ fx M J) : Nil y (hkL M J (i g)) a ↔ Nil y (hkL (rs M i) Jv g) a :=
  ⟨Nil.congr (hkL_stable_fx hJ _) hy (heckeOp_local_eq_restrict M hJ P hv g), Nil.congr (fun y h => heckeOp_local_eq_restrict M hJ P hv g y h ▸ hkL_stable_fx hJ _ y h) hy
    fun y h => (heckeOp_local_eq_restrict M hJ P hv g y h).symm⟩
end one
variable {ι : Type} {Gv : ι → Type} [∀ v, Group (Gv v)] {Jv : ∀ v, Subgroup (Gv v)} {i : ∀ v, Gv v →* G}
  {p : ∀ v, G →* Gv v} (P : ∀ v, IsLocalProductDecomposition J (Jv v) (i v) (p v)) (cr : ∀ u v s, u ≠ v → p u (i v s) = 1) (B : Subgroup G)
  (iB : ∀ v s, i v s ∈ B) (ext : ∀ x ∈ B, (∀ v, p v x = 1) → x = 1)
include hJ P cr iB ext
theorem nil_glob (T : Finset ι) (fv : ∀ v ∈ T, Fin' (Jv v)) (a : ι → ℂ) {y} (hy : y ∈ fx M J) : ∀ g ∈ B, (∀ v ∉ T, p v g = 1) →
    (∀ v ∈ T, Nil y (hkL M J (i v (p v g))) (a v)) → Nil y (hkL M J g) (∏ v ∈ T, a v) := by
  induction T using Finset.induction_on with
  | empty =>
    intro g hg h _
    rw [ext g hg fun v => h v (by simp)]
    exact ⟨1, by simp [← hk_eq hJ, InertHeckeOperators.heckeOperator_one₂ M hy]⟩
  | insert v T hv ih =>
    intro g hg h m
    have q : ∀ u, u ≠ v → p u ((i v (p v g))⁻¹ * g) = p u g := fun u e => by simp [cr _ _ _ e]
    have p1 := (P v).p1 g
    have f := fv v (by simp)
    have I := ih (fun u hu => fv u (by simp [hu])) _ (mul_mem (inv_mem (iB v (p v g))) hg) (fun u hu => by
      by_cases e : u = v
      · subst e; exact p1
      · rw [q u e]; exact h u (by simp [e, hu])) fun u hu => by
      rw [q u fun e => hv (e ▸ hu)]; exact m u (by simp [hu])
    rw [Finset.prod_insert hv]
    refine ((m v (by simp)).mul' (hkL_stable_fx hJ _) (hkL_stable_fx hJ _) hy (heckeOp_local_comm M hJ (P v) f _ p1) I).congr
      ((hkL_stable_fx hJ _).mul (hkL_stable_fx hJ _)) hy fun z hz => ?_
    rw [Module.End.mul_apply, ← heckeOp_local_mul M hJ (P v) f _ p1 z hz]; simp
theorem gen_iff (T : Finset ι) (fv : ∀ v ∈ T, Fin' (Jv v)) {X : Type} {Λ : Set X} {t : X → G} {χ : X → ℂ}
    {Xv : ι → Type} {Λv : ∀ v, Set (Xv v)} {tv : ∀ v, Xv v → Gv v} {χv : ∀ v, Xv v → ℂ} (q : ∀ v, X → Xv v)
    (h1 : ∀ x ∈ Λ, t x ∈ B ∧ (∀ v ∉ T, p v (t x) = 1) ∧ (∀ v ∈ T, q v x ∈ Λv v ∧ p v (t x) = tv v (q v x)) ∧
      χ x = ∏ v ∈ T, χv v (q v x) ∧ χ x ≠ 0)
    (h2 : ∀ v ∈ T, ∀ s ∈ Λv v, ∃ x ∈ Λ, ∃ x' ∈ Λ, ∃ c g', p v c = 1 ∧ t x = i v (tv v s) * c ∧ t x' = i v g' * c ∧
      χ x' = χv v s * χ x ∧ ∀ ρ : Rp (Gv v), ∀ y ∈ fx ρ (Jv v), hk ρ (Jv v) (tv v s) (hk ρ (Jv v) (tv v s) y) = hk ρ (Jv v) g' y)
    {y} : y ∈ gen M J Λ t χ ↔ y ∈ fx M J ∧ ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (i v) (Jv v) (Λv v) (tv v) (χv v) := by
  rw [mem_gen hJ]
  refine and_congr_right fun hy => ⟨fun h v hv => (mem_restrictedGenHeckeEigenspace (fv v hv)).2 ⟨fun k hk => mem_fx_iff₂.1 hy _ ((P v).iJ k hk), fun s hs => ?_⟩,
    fun h x hx => ?_⟩
  · obtain ⟨x, hx, x', hx', c, g', pc, e, e', hχ, m⟩ := h2 v hv s hs
    have f := fv v hv
    have c1 := heckeOp_local_comm M hJ (P v) f (tv v s) pc
    have m1 := heckeOp_local_mul M hJ (P v) f (tv v s) pc
    refine (nil_loc M hJ (P v) f hy).1 (Nil.div' (hkL_stable_fx hJ _) (hkL_stable_fx hJ (t x)) hy (fun z hz => ?_) (h1 x hx).2.2.2.2
      (hχ ▸ Nil.congr (hkL_stable_fx hJ _) hy (fun z hz => ?_) (h x' hx')) (h x hx))
    · rw [e, m1 z hz, m1 _ (hkL_stable_fx hJ _ z hz), c1 z hz]
    · have w := hkL_stable_fx hJ c z hz
      rw [Module.End.mul_apply, e, e', m1 z hz, heckeOp_local_mul M hJ (P v) f _ pc z hz, heckeOp_local_eq_restrict M hJ (P v) f _ _ w,
        heckeOp_local_eq_restrict M hJ (P v) f _ _ (hkL_stable_fx hJ _ _ w), heckeOp_local_eq_restrict M hJ (P v) f _ _ w]
      have := m (rs M (i v)) _ ((P v).mem_fx_comp_local M w)
      simp only [hk_eq f] at this
      exact this.symm
  · obtain ⟨a, b, c, d, -⟩ := h1 x hx
    rw [d]
    refine nil_glob M hJ P cr B iB ext T fv _ hy _ a b fun v hv => ?_
    rw [(c v hv).2]
    exact (nil_loc M hJ (P v) (fv v hv) hy).2 (((mem_restrictedGenHeckeEigenspace (fv v hv)).1 (h v hv)).2 _ (c v hv).1)
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open InertHeckeOperators (IsLocalProductDecomposition)
section mon
variable {A P : Type} [Monoid A] (κ b : P → A) (l : List P)
theorem prod_abs' {p} (hp : p ∈ l) (c : ∀ q ∈ l, Commute (b p) (b q)) (i : b p * b p = b p) :
    b p * (l.map b).prod = (l.map b).prod := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 hp with rfl | h
    · rw [i]
    · rw [(c q List.mem_cons_self).eq, mul_assoc, ih h fun a ha => c a (List.mem_cons_of_mem _ ha)]
theorem prod_cancel (nd : l.Nodup) (kk : ∀ p ∈ l, κ p * κ p = 1)
    (c : ∀ p ∈ l, ∀ q ∈ l, p ≠ q → Commute (κ p) (κ q) ∧ Commute (κ p) (b q)) :
    (l.map κ).prod * (l.map fun p => κ p * b p).prod = (l.map b).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have m : ∀ {p}, p ∈ l → p ∈ q :: l := List.mem_cons_of_mem _
    have := comm_prod κ l (x := κ q * b q) fun p hp =>
      have := c p (m hp) q List.mem_cons_self fun e => n1 (e ▸ hp)
      (this.1.mul_right this.2).symm
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ← mul_assoc (List.prod _), ← this.eq, mul_assoc,
      ih n2 (fun p hp => kk p (m hp)) fun p hp r hr => c p (m hp) r (m hr), ← mul_assoc, ← mul_assoc,
      kk q List.mem_cons_self, one_mul]
theorem prod_erase (nd : l.Nodup) {p} (hp : p ∈ l) (kk : κ p * κ p = 1) (c : ∀ q ∈ l, Commute (κ p) (κ q)) {x}
    (h : ∀ q ∈ l, q ≠ p → Commute x (κ q)) : Commute x (κ p * (l.map κ).prod) := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have m : ∀ {p}, p ∈ l → p ∈ q :: l := List.mem_cons_of_mem _
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 hp with rfl | hl
    · rw [kk, one_mul]; exact comm_prod κ l fun r hr => h r (m hr) fun e => n1 (e ▸ hr)
    · rw [(c q List.mem_cons_self).eq, mul_assoc]
      exact (h q List.mem_cons_self fun e => n1 (e ▸ hl)).mul_right (ih n2 hl (fun r hr => c r (m hr)) fun r hr => h r (m hr))
end mon
variable {G P : Type} [Group G] {R : Rp G} {J : Subgroup G} {e : P → G → G} (d : ∀ p, ProjectorPlaceData R J (e p))
  (ec : ∀ p q, p ≠ q → ∀ g g', Commute (e p g) (e q g'))
include ec in
theorem tr_H [FiniteDimensional ℂ (fx R J)] (hR : SymplecticTransfer.Irred R.π) (dec : ∀ g, ∃ S : Finset P, ∀ l : List P, l.Nodup →
    (∀ p ∈ S, p ∈ l) → ∃ j ∈ J, g = (l.map fun p => e p g).prod * j) (ne : fx R J ≠ ⊥) {k : Module.End ℂ R.Y}
    (sk : PreservesSubmodule (fx R J) k) (kk : k * k = 1) (l : List P) (nd : l.Nodup) (c : P → P) (κ b : P → Module.End ℂ R.Y) (τ : P → ℂ)
    (h1 : ∀ p ∈ l, κ p ∈ (d p).𝒜 ∧ b p ∈ (d p).𝒜 ∧ κ p * κ p = 1 ∧ (d p).T (κ p * b p) (τ p))
    (h2 : ∀ p ∈ l, (c p = p ∧ ∀ x ∈ (d p).𝒜, Commute (k * κ p) x) ∨
      (κ p = 1 ∧ c p ∉ l ∧ (d (c p)).ε = k * (d p).ε * k ∧ ∀ x ∈ (d p).𝒜, k * x * k ∈ (d (c p)).𝒜))
    (ho : ∀ p, p ∈ l ∨ (∃ w ∈ l, p = c w) ∨ ∀ y ∈ fx R J, (d p).ε y = y) :
    ‖trOn (fx R J) (k * (l.map b).prod)‖ = ‖(l.map τ).prod‖ := by
  set Q := (l.map κ).prod with hQ
  have cc : ∀ p ∈ l, ∀ q ∈ l, Commute (κ p) (κ q) := fun p hp q hq =>
    if h : p = q then h ▸ Commute.refl _ else d_comm d ec h (h1 p hp).1 (h1 q hq).1
  have c1 : ∀ p ∈ l, ∀ x ∈ (d p).𝒜, Commute x (κ p * Q) := fun p hp x hx =>
    prod_erase κ l nd hp (h1 p hp).2.2.1 (cc p hp) fun q hq n => d_comm d ec n.symm hx (h1 q hq).1
  have c2 : ∀ p ∉ l, ∀ x ∈ (d p).𝒜, Commute x Q := fun p hp x hx =>
    comm_prod κ l fun q hq => d_comm d ec (fun e : p = q => hp (e ▸ hq)) hx (h1 q hq).1
  have kQ : Commute k Q := comm_prod κ l fun p hp => by
    rcases h2 p hp with a | a
    · have := (a.2 _ (h1 p hp).1).mul_left (Commute.refl (κ p))
      rwa [mul_assoc, (h1 p hp).2.2.1, mul_one] at this
    · rw [a.1]; exact Commute.one_right _
  have QQ : Q * Q = 1 := by
    simpa using prod_cancel κ (fun _ => 1) l nd (fun p hp => (h1 p hp).2.2.1) fun p hp q hq _ => ⟨cc p hp q hq, Commute.one_right _⟩
  have KK : k * Q * (k * Q) = 1 := by rw [mul_assoc, ← mul_assoc Q, ← kQ.eq, mul_assoc, QQ, mul_one, kk]
  have sK : PreservesSubmodule (fx R J) (k * Q) := sk.mul (st_prod κ l fun p hp => (d p).st _ (h1 p hp).1).1
  have a1 : ∀ p ∈ l, (∀ x ∈ (d p).𝒜, Commute (k * κ p) x) → ∀ x ∈ (d p).𝒜, Commute (k * Q) x := fun p hp a x hx => by
    have := (a x hx).mul_left (c1 p hp x hx).symm
    rwa [mul_assoc, ← mul_assoc (κ p), (h1 p hp).2.2.1, one_mul] at this
  have a2 : ∀ p ∈ l, κ p = 1 → ∀ x ∈ (d p).𝒜, k * Q * x = k * x * k * (k * Q) := fun p hp a x hx => by
    have := (c1 p hp x hx).eq
    rw [a, one_mul] at this
    rw [mul_assoc, ← this, mul_assoc (k * x), ← mul_assoc k k, kk, one_mul, mul_assoc]
  have t := tr_prod d ec sK {x | ∃ p ∉ l, x ∈ (d p).𝒜} l nd (fun x ⟨p, hp, hx⟩ => ⟨(d p).st x hx, fun q hq y hy =>
    d_comm d ec (fun e : p = q => hp (e ▸ hq)) hx hy⟩) (fun p hp x hx => by
      rcases h2 p hp with a | a
      · exact .inl (a1 p hp a.2 x hx)
      · refine .inr ⟨_, ⟨_, a.2.1, a.2.2.2 x hx⟩, a2 p hp a.1 x hx, ?_⟩
        rw [mul_assoc, ← (c2 _ a.2.1 _ (a.2.2.2 x hx)).eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, kk, one_mul, mul_assoc])
    (fun p => κ p * b p) τ fun p hp => (h1 p hp).2.2.2
  rw [mul_assoc, hQ, prod_cancel κ b l nd (fun p hp => (h1 p hp).2.2.1) fun p hp q hq n =>
    ⟨cc p hp q hq, d_comm d ec n (h1 p hp).1 (h1 q hq).2.1⟩] at t
  rw [t, norm_mul, tr_sign d ec hR dec ne sK KK l c (fun p hp => ?_) ho, mul_one]
  rcases h2 p hp with a | a
  · rw [a.1, (a1 p hp a.2 _ (d p).εm).eq, mul_assoc, KK, mul_one]
  · rw [a.2.2.1, a2 p hp a.1 _ (d p).εm, mul_assoc _ (k * Q), KK, mul_one]
def ProjectorPlaceData.conj {e e' : G → G} (d : ProjectorPlaceData R J e) {k : Module.End ℂ R.Y} (sk : PreservesSubmodule (fx R J) k) (kk : k * k = 1)
    (h : ∀ g, ∃ g', R.π (e' g) = k * R.π (e g') * k) (h' : ∀ g, ∃ g', k * R.π (e g) * k = R.π (e' g')) : ProjectorPlaceData R J e' where
  𝒜 := (fun x => k * x * k) '' d.𝒜
  ε := k * d.ε * k
  st := by rintro _ ⟨x, hx, rfl⟩; exact (sk.mul (d.st x hx)).mul sk
  cen := by
    have cj : ∀ X Y, Commute X (k * Y * k) → Commute (k * X * k) Y := fun X Y c => by
      have := congrArg (fun Z => k * Z * k) c.eq
      simp only [mul_assoc, kk, mul_one] at this
      simp only [← mul_assoc, kk, one_mul] at this
      simpa only [Commute, SemiconjBy, ← mul_assoc] using this
    rintro _ ⟨x, hx, rfl⟩ X hX
    refine (cj x X (d.cen x hx _ fun g => ?_).symm).symm
    obtain ⟨g', e⟩ := h' g
    exact cj _ _ (e ▸ hX g')
  εm := ⟨_, d.εm, rfl⟩
  εε := by simp only [mul_assoc]; rw [← mul_assoc k k, kk, one_mul, ← mul_assoc d.ε, d.εε]
  rk g := by
    obtain ⟨g', e⟩ := h g
    obtain ⟨c, hc⟩ := d.rk g'
    refine ⟨c, ?_⟩
    rw [e, ← smul_mul_assoc, ← mul_smul_comm, ← hc]
    simp only [mul_assoc]
    rw [← mul_assoc k k, ← mul_assoc k k, kk, one_mul, one_mul]
  ne y hy y0 := by
    have kk' : ∀ y, k (k y) = y := LinearMap.congr_fun kk
    obtain ⟨x, hx, n⟩ := d.ne _ (sk y hy) fun e => y0 (by rw [← kk' y, e, map_zero])
    exact ⟨_, ⟨x, hx, rfl⟩, fun e => n (by simpa [kk'] using congrArg k e)⟩
section fix
variable {M : Rp G} {N : Submodule ℂ M.Y} (Tr : P → G → Prop)
def Step (M : Rp G) (N : Submodule ℂ M.Y) (J : Subgroup G) (p : P) : Prop := ∀ y ∈ N, y ≠ 0 → ∃ y' ∈ N, y' ≠ 0 ∧
  ∀ g ∈ J, ∃ c ∈ J, Tr p c ∧ (∀ q, Tr q g → Tr q c) ∧ (M.π c y = y → M.π g y' = y')
theorem fix_of (S : Finset P) (h : ∀ p ∈ S, Step Tr M N J p) : ∀ y ∈ N, y ≠ 0 →
    (∀ g ∈ J, (∀ p ∈ S, Tr p g) → M.π g y = y) → N ⊓ fx M J ≠ ⊥ := by
  induction S using Finset.induction_on with
  | empty => exact fun y hy y0 f => (Submodule.ne_bot_iff _).2 ⟨y, ⟨hy, mem_fx_iff₂.2 fun g hg => f g hg (by simp)⟩, y0⟩
  | insert p S _ ih =>
    intro y hy y0 f
    obtain ⟨y', a, b, c⟩ := h p (by simp) y hy y0
    refine ih (fun q hq => h q (by simp [hq])) y' a b fun g hg t => ?_
    obtain ⟨x, x1, x2, x3, x4⟩ := c g hg
    exact x4 (f x x1 fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      exacts [x2, x3 q (t q hq)])
theorem step_of {Γ : Type} [Group Γ] {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (Pl : IsLocalProductDecomposition J Jv i p)
    (hM : Prj M) (hN : IsInvariantSubmodule M N) (le : N ≤ up M i (⊤ : Submodule ℂ σ.Y)) (hσ : IsSchurIrreducible σ) (ne : fx σ Jv ≠ ⊥) {w : P}
    (t1 : ∀ c, p c = 1 → Tr w c) (t2 : ∀ g q, Tr q g → Tr q ((i (p g))⁻¹ * g)) : Step Tr M N J w := fun y hy y0 => by
  obtain ⟨Λ, L⟩ := lift (M := M) (i := i) hσ
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨φ, h⟩ := L.ne (le hy) y0 u0
  refine ⟨_, L.st_inv hM hN _ (le hy) hy, h, fun g hg => ⟨_, mul_mem (inv_mem (Pl.iJ _ (Pl.pJ g hg))) hg,
    t1 _ (Pl.p1 g), t2 g, fun e => ?_⟩⟩
  conv_lhs => rw [show g = i (p g) * ((i (p g))⁻¹ * g) by group, map_mul, Module.End.mul_apply,
    L.comm (ker_comm Pl (Pl.p1 g)) _ y (le hy), e]
  exact (L.fx (L.maps (D' := ⊤) (fun _ _ => trivial) y (le hy))).1
    (L.maps (fun z _ => Submodule.smul_mem _ _ hu) y (le hy)) _ (Pl.pJ g hg)
end fix
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open InertHeckeOperators (IsLocalProductDecomposition)
variable {G Γ : Type} [Group G] [Group Γ] {M : Rp G} {J : Subgroup G} {N V : Submodule ℂ M.Y}
section u
variable {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p) (hJ : Fin' J) (hv : Fin' Jv)
  {X : Type} {Λ : Set X} {t : X → G} {χ : X → ℂ} (ht : ∀ x ∈ Λ, p (t x) = 1)
include P hJ ht
theorem Lift.st_gen {Λ₀} (L : Lift σ M i Λ₀) {A} (a : PreservesSubmodule (UnitaryBaseChange.fx σ Jv) A) {y} (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y))
    (h : y ∈ UnitaryBaseChange.gen M J Λ t χ) : Λ₀ A y ∈ UnitaryBaseChange.gen M J Λ t χ := by
  rw [mem_gen hJ] at h ⊢
  refine ⟨L.extension_mem_fixed_of_stable P a hy h.1, fun x hx => (h.2 x hx).imp fun m e => ?_⟩
  rw [← pow_map (Λ₀ A) ((hkL_stable_of_isInvariantSubmodule hJ (up_inv P) (t x)).inf (hkL_stable_fx hJ _))
    (fun y hy => L.extension_hecke_comm P hJ a (ht x hx) hy.1 hy.2) _ _ _ ⟨hy, h.1⟩, e, map_zero]
include hv
theorem stable_genEigenspace_heckeOp (g) : PreservesSubmodule (gen M J Λ t χ) (hkL M J (i g)) :=
  st_gen hJ (hkL_stable_fx hJ _) fun x hx => heckeOp_local_comm M hJ P hv g (ht x hx)
theorem cls_tr (hM : IsSemisimpleRepresentation₂ M) (hN : IsIrreducibleSubrepresentation M N) (hσ : IsSchurIrreducible σ) [FiniteDimensional ℂ (fx σ Jv)] [FiniteDimensional ℂ (fx M J)]
    {j} (hj : j ∈ IntertwinersAlong σ M i) (j0 : j ≠ 0) (jN : ∀ y, j y ∈ N) (g) :
    trOn (Cl M N ⊓ gen M J Λ t χ) (hkL M J (i g)) * Module.finrank ℂ (fx σ Jv) =
      trOn (fx σ Jv) (hkL σ Jv g) * Module.finrank ℂ (Cl M N ⊓ gen M J Λ t χ : Submodule ℂ M.Y) ∧
    (fx σ Jv = ⊥ → Cl M N ⊓ gen M J Λ t χ = ⊥) := by
  obtain ⟨Λ₀, L⟩ := lift (M := M) (i := i) hσ
  have le : Cl M N ≤ up M i (⊤ : Submodule ℂ σ.Y) := iSup_le fun f => by
    rintro _ ⟨y, hy, rfl⟩; exact up_fn f.1 f.2 y (le_up P hN hj j0 jN hy)
  have := Submodule.finiteDimensional_of_le (inf_le_right.trans (gen_le hJ) : Cl M N ⊓ gen M J Λ t χ ≤ fx M J)
  have le' : Cl M N ⊓ gen M J Λ t χ ≤ up M i (fx σ Jv) := fun y hy => L.mem_isotypic_fixed_of_fixed P (le hy.1) (gen_le hJ hy.2)
  refine ⟨?_, fun e => le_bot_iff.1 (le'.trans (e ▸ up_le fun j _ u hu => by simp [show u = 0 from hu]))⟩
  rw [trOn_congr (V := Cl M N ⊓ gen M J Λ t χ) fun y hy => L.hecke_local_eq_extension P hJ hv g (le hy.1) (gen_le hJ hy.2)]
  exact L.tr le' (fun A a y hy => ⟨L.st_inv hM.1 (cl_inv hN.2.1) A (le hy.1) hy.1, L.st_gen P hJ ht a (le hy.1) hy.2⟩)
    (hkL_stable_fx hv g)
end u
section op
variable (hM : IsSemisimpleRepresentation₂ M) (hV : Fn M V) (hJ : Fin' J) {Ty : Submodule ℂ M.Y → Prop}
  (hT : ∀ N N', IsIrreducibleSubrepresentation M N → IsIrreducibleSubrepresentation M N' → Cl M N' = Cl M N → Ty N → Ty N') {op : Module.End ℂ M.Y} {c : ℂ} {g : G}
  (sg : PreservesSubmodule V (hkL M J g)) (ho : ∀ N, IsIrreducibleSubrepresentation M N → ∀ y ∈ N ⊓ V, op y = if Ty N then c • hkL M J g y else 0)
include hM hV hJ hT sg ho
theorem op_cl (hN : IsIrreducibleSubrepresentation M N) : ∀ y ∈ Cl M N ⊓ V, op y = (if Ty N then c • hkL M J g else 0) y := fun _ hy =>
  hM.cl_span hV hN (X := LinearMap.eqLocus op (if Ty N then c • hkL M J g else 0)) (fun N' h e y hy => by
    show op y = _
    rw [ho N' h y hy, show Ty N' ↔ Ty N from ⟨hT _ _ h hN e.symm, hT _ _ hN h e⟩]
    split_ifs <;> rfl) hy
theorem op_st (hN : IsIrreducibleSubrepresentation M N) : PreservesSubmodule (Cl M N ⊓ V) op := fun y hy => by
  rw [op_cl hM hV hJ hT sg ho hN y hy]
  split_ifs
  · exact Submodule.smul_mem _ _ ((hkL_stable_of_isInvariantSubmodule hJ (cl_inv hN.2.1) g).inf sg y hy)
  · exact Submodule.zero_mem _
theorem operator_stable : PreservesSubmodule V op := fun y hy => (hM.span_fn (Y := ⊤) (fun _ _ _ => trivial) hV).trans (iSup_le (a := V.comap op)
  fun N z hz => (op_st hM hV hJ hT sg ho N.2.1 z ⟨le_cl hz.1, hz.2⟩).2) ⟨trivial, hy⟩
theorem op_tr (hN : IsIrreducibleSubrepresentation M N) : trOn (Cl M N ⊓ V) op = if Ty N then c * trOn (Cl M N ⊓ V) (hkL M J g) else 0 := by
  rw [trOn_congr (op_cl hM hV hJ hT sg ho hN)]
  split_ifs
  · exact trOn_smul ((hkL_stable_of_isInvariantSubmodule hJ (cl_inv hN.2.1) g).inf sg) c
  · exact trOn_zero fun _ _ => rfl
variable {I : Module.End ℂ M.Y} {θ : G → G} (hθ : ∀ g, θ (θ g) = g) (hI : ∀ g y, I (M.π g y) = M.π (θ g) (I y))
  (hII : ∀ y, I (I y) = y) (sI : PreservesSubmodule V I) [FiniteDimensional ℂ V]
include hθ hI hII sI
theorem tw_term (hN : IsIrreducibleSubrepresentation M N) (ne : trOn (Cl M N ⊓ V) (I * op) ≠ 0) : Ty N ∧ N ⊓ V ≠ ⊥ ∧ ∃ k : Module.End ℂ M.Y,
    (∀ y ∈ N, k y ∈ N ∧ ∀ x, k (M.π x y) = M.π (θ x) (k y)) ∧ ∃ y ∈ N, k y ≠ 0 := by
  refine ⟨by_contra fun h => ne (trOn_zero fun y hy => by simp [op_cl hM hV hJ hT sg ho hN y hy, h]), fun e => ne ?_,
    tw_stable hθ hI hII hM hN (fun y hy => (op_st hM hV hJ hT sg ho hN y hy).1) ne⟩
  refine trOn_zero fun y hy => ?_
  rw [show y = 0 from hM.cl_span hV hN (X := ⊥) (fun N' h q z hz => ?_) hy, map_zero]
  obtain ⟨f, a, rfl⟩ := hM.1.of_le h.2.1 hN (q ▸ le_cl)
  exact irr_inj h a hN.1 z hz.1 ((Submodule.eq_bot_iff _).1 e _ ⟨⟨z, hz.1, rfl⟩, hV f a z hz.2⟩)
theorem tw_ex (ne : trOn V (I * op) ≠ 0) : ∃ N, IsIrreducibleSubrepresentation M N ∧ trOn (Cl M N ⊓ V) (I * op) ≠ 0 := by
  by_contra! z
  exact ne (hM.split0 hV (sI.mul (operator_stable hM hV hJ hT sg ho)) (fun N hN => ⟨_, tw_irr hθ hI hII hN, fun y hy =>
    tw_cl hθ hI hII _ (op_st hM hV hJ hT sg ho hN y hy).1⟩) z)
theorem tw_one {N₀} (h0 : IsIrreducibleSubrepresentation M N₀) (z : ∀ N, IsIrreducibleSubrepresentation M N → trOn (Cl M N ⊓ V) (I * op) ≠ 0 → Cl M N = Cl M N₀) :
    trOn V (I * op) = trOn (Cl M N₀ ⊓ V) (I * op) :=
  hM.split1 hV (sI.mul (operator_stable hM hV hJ hT sg ho)) (fun N hN => ⟨_, tw_irr hθ hI hII hN, fun y hy =>
    tw_cl hθ hI hII _ (op_st hM hV hJ hT sg ho hN y hy).1⟩) h0 fun N hN ne => by_contra fun h => ne (z N hN h)
end op
theorem exists_equivariant_comp_ne_zero_of_same_class (hM : IsSemisimpleRepresentation₂ M) {N N'} (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (e : Cl M N' = Cl M N) {Y : Type} [AddCommGroup Y]
    [Module ℂ Y] {j : Y →ₗ[ℂ] M.Y} (j0 : j ≠ 0) (jN : ∀ y, j y ∈ N) : ∃ f, Eqv M f ∧ f ∘ₗ j ≠ 0 ∧ ∀ y, (f ∘ₗ j) y ∈ N' := by
  obtain ⟨f, a, rfl⟩ := hM.1.of_le hN.2.1 hN' (e ▸ le_cl)
  exact ⟨f, a, fun z => j0 (LinearMap.ext fun y => irr_inj hN a hN'.1 _ (jN y) (LinearMap.congr_fun z y)),
    fun y => ⟨_, jN y, rfl⟩⟩
theorem cl_bot (hM : IsSemisimpleRepresentation₂ M) (hV : Fn M V) (hN : IsIrreducibleSubrepresentation M N) (ne : Cl M N ⊓ V ≠ ⊥) : N ⊓ V ≠ ⊥ := fun e =>
  ne (le_bot_iff.1 (hM.cl_span hV hN fun N' h q z hz => by
    obtain ⟨f, a, rfl⟩ := hM.1.of_le h.2.1 hN (q ▸ le_cl)
    exact irr_inj h a hN.1 z hz.1 ((Submodule.eq_bot_iff _).1 e _ ⟨⟨z, hz.1, rfl⟩, hV f a z hz.2⟩)))
theorem beta_iso {π : Rp G} {φ : Γ →* G} {ψ : G →* Γ} (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ x, φ (ψ x) = x) (hJ : Fin' J)
    (hv : Fin' (J.comap φ)) : fx (rs π φ) (J.comap φ) = fx π J ∧
    ∀ g, trOn (fx (rs π φ) (J.comap φ)) (hkL (rs π φ) (J.comap φ) g) = trOn (fx π J) (hkL π J (φ g)) := by
  have P : IsLocalProductDecomposition J (J.comap φ) φ ψ := ⟨h1, fun s c hc => by rw [← h2 c, hc, map_one]; exact Commute.one_right _,
    fun s h => h, fun g h => by rw [Subgroup.mem_comap, h2]; exact h⟩
  have e : fx (rs π φ) (J.comap φ) = fx π J := Submodule.ext fun y => (mem_fx_iff₂ (M := rs π φ)).trans
    (Iff.trans ⟨fun h k hk => h2 k ▸ h _ (P.pJ k hk), fun h k hk => h _ hk⟩ mem_fx_iff₂.symm)
  refine ⟨e, fun g => ?_⟩
  rw [e]
  exact (trOn_congr (heckeOp_local_eq_restrict π hJ P hv g)).symm
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
def PT : Prop := ∀ (G : Type) [Group G] (M : Rp G) (N V : Submodule ℂ M.Y) [FiniteDimensional ℂ V], IsSemisimpleRepresentation₂ M → IsIrreducibleSubrepresentation M N → Fn M V →
  ∀ (m : ℕ) (e : Fin m → M.Y →ₗ[ℂ] M.Y), (∀ i x, ∀ y ∈ N, e i (M.π x y) = M.π x (e i y)) →
  (∀ y : Fin m → M.Y, (∀ i, y i ∈ N) → ∑ i, e i (y i) = 0 → y = 0) →
  m * Module.finrank ℂ (N ⊓ V : Submodule ℂ M.Y) ≤ Module.finrank ℂ (Cl M N ⊓ V : Submodule ℂ M.Y) ∧
  ∀ (I k A : Module.End ℂ M.Y) (s : Matrix (Fin m) (Fin m) ℂ), Cl M N ≤ ⨆ i, N.map (e i) →
    (∀ j, ∀ y ∈ N, I (e j y) = ∑ i, s i j • e i (k y)) → PreservesSubmodule (N ⊓ V) k → PreservesSubmodule (N ⊓ V) A →
    (∀ f, Eqv M f → ∀ y ∈ V, A (f y) = f (A y)) → trOn (Cl M N ⊓ V) (I * A) = s.trace * trOn (N ⊓ V) (k * A)
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent.Pt

theorem trace_kron {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {m : ℕ}
    (s : Matrix (Fin m) (Fin m) ℂ) (B : Module.End ℂ W) (T : Module.End ℂ (Fin m → W))
    (hT : ∀ y i, T y i = ∑ j, s i j • B (y j)) :
    LinearMap.trace ℂ _ T = s.trace * LinearMap.trace ℂ W B := by
  have e : T = ∑ i, ∑ j, s i j • ((LinearMap.single ℂ (fun _ : Fin m => W) i) ∘ₗ B ∘ₗ (LinearMap.proj j)) := by
    refine LinearMap.ext fun y => funext fun i' => ?_
    rw [hT]
    simp [Finset.sum_apply, Pi.single_apply]
  have e2 : ∀ i j, LinearMap.trace ℂ _ ((LinearMap.single ℂ (fun _ : Fin m => W) i) ∘ₗ B ∘ₗ (LinearMap.proj j)) =
      if j = i then LinearMap.trace ℂ W B else 0 := fun i j => by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    split_ifs with h
    · subst h; congr 1; ext w; simp
    · have : LinearMap.proj j ∘ₗ LinearMap.single ℂ (fun _ : Fin m => W) i ∘ₗ B = 0 := by
        ext w; simp [Ne.symm h]
      rw [this, map_zero]
  rw [e, map_sum]
  simp only [map_sum, map_smul, e2, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.trace, Matrix.diag, Finset.sum_mul]

end UnitaryBaseChange.UnitaryDescentAscent.Pt
namespace UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.UnitaryDescentAscent.Pt

theorem pt : PT := by
  intro G _ M N V _ hSS hN hV m e he hinj
  have hNi : IsInvariantSubmodule M N := hN.2.1
  choose f hf hfe using fun i => hSS.1.ext hNi (e i) (fun g y hy => he i g y hy)
  have : FiniteDimensional ℂ ↥(N ⊓ V) := Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional ℂ ↥(Cl M N ⊓ V) := Submodule.finiteDimensional_of_le inf_le_right
  have memC : ∀ i, ∀ y ∈ N ⊓ V, f i y ∈ Cl M N ⊓ V := fun i y hy =>
    ⟨cl_fn (f i) (hf i) y (le_cl hy.1), hV (f i) (hf i) y hy.2⟩
  let Φ0 : (Fin m → ↥(N ⊓ V)) →ₗ[ℂ] M.Y := ∑ i, (f i) ∘ₗ (N ⊓ V).subtype ∘ₗ LinearMap.proj i
  have Φ0_apply : ∀ y, Φ0 y = ∑ i, f i (y i) := fun y => by simp [Φ0]
  have Φ0e : ∀ y, Φ0 y = ∑ i, e i (y i) := fun y => by
    rw [Φ0_apply]; exact Finset.sum_congr rfl fun i _ => hfe i _ (y i).2.1
  have Φ0mem : ∀ y, Φ0 y ∈ Cl M N ⊓ V := fun y => by
    rw [Φ0_apply]; exact Submodule.sum_mem _ fun i _ => memC i _ (y i).2
  let Φ : (Fin m → ↥(N ⊓ V)) →ₗ[ℂ] ↥(Cl M N ⊓ V) := LinearMap.codRestrict _ Φ0 Φ0mem
  have Φinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h0 : ∑ i, e i ((y i : M.Y)) = 0 := by
      rw [← Φ0e]; exact congrArg Subtype.val hy
    have := hinj (fun i => (y i : M.Y)) (fun i => (y i).2.1) h0
    funext i; exact Subtype.ext (congrFun this i)
  refine ⟨?_, ?_⟩
  · have := LinearMap.finrank_le_finrank_of_injective Φinj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  · intro I k A s hcl hI hk hA hAc
    let Ψ : (Fin m → ↥N) →ₗ[ℂ] M.Y := ∑ i, (e i) ∘ₗ N.subtype ∘ₗ LinearMap.proj i
    have Ψ_apply : ∀ y, Ψ y = ∑ i, e i (y i) := fun y => by simp [Ψ]
    have Ψinj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      rw [Ψ_apply] at hy
      have := hinj (fun i => (y i : M.Y)) (fun i => (y i).2) hy
      funext i; exact Subtype.ext (congrFun this i)
    have hPm : ∀ y : Fin m → ↥N, Ψ y ∈ ⨆ i, N.map (e i) := fun y => by
      rw [Ψ_apply]
      exact Submodule.sum_mem _ fun j _ => (le_iSup (fun i => N.map (e i)) j) ⟨_, (y j).2, rfl⟩
    have hP : (⨆ i, N.map (e i)) ≤ LinearMap.range Ψ := iSup_le fun i => by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨Pi.single i ⟨y, hy⟩, ?_⟩
      rw [Ψ_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have hPi : IsInvariantSubmodule M (⨆ i, N.map (e i)) := IsInvariantSubmodule.iSup fun i => by
      rintro g _ ⟨y, hy, rfl⟩; exact ⟨_, hNi g y hy, he i g y hy⟩
    obtain ⟨p, hp, hpP, hpid⟩ := hSS.1 _ hPi
    let Ψe := LinearEquiv.ofInjective Ψ Ψinj
    have pR : ∀ z, p z ∈ LinearMap.range Ψ := fun z => hP (hpP z)
    let q : Fin m → Module.End ℂ M.Y := fun i =>
      N.subtype ∘ₗ LinearMap.proj i ∘ₗ Ψe.symm.toLinearMap ∘ₗ LinearMap.codRestrict _ p pR
    have qv : ∀ i z (y : Fin m → ↥N), p z = Ψ y → q i z = y i := fun i z y h => by
      have e1 : (⟨p z, pR z⟩ : LinearMap.range Ψ) = Ψe y := Subtype.ext (by rw [LinearEquiv.ofInjective_apply]; exact h)
      show ((Ψe.symm ⟨p z, pR z⟩) i : M.Y) = y i
      rw [e1, LinearEquiv.symm_apply_apply]
    have qE : ∀ i, Eqv M (q i) := fun i g z => by
      obtain ⟨y, hy⟩ := pR z
      let y' : Fin m → ↥N := fun j => ⟨M.π g (y j), hNi g _ (y j).2⟩
      have h1 : p (M.π g z) = Ψ y' := by
        rw [hp, ← hy, Ψ_apply, Ψ_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ => (he j g _ (y j).2).symm
      rw [qv i _ y' h1, qv i z y hy.symm]
    have Φsurj : Function.Surjective Φ := by
      rintro ⟨z, hzC, hzV⟩
      obtain ⟨y, hy⟩ := hP (hcl hzC)
      have hpz : p z = Ψ y := by rw [hy]; exact hpid _ (hcl hzC)
      have yV : ∀ i, (y i : M.Y) ∈ V := fun i => qv i z y hpz ▸ hV (q i) (qE i) z hzV
      refine ⟨fun i => ⟨y i, (y i).2, yV i⟩, Subtype.ext ?_⟩
      show Φ0 _ = z
      rw [Φ0e, ← hy, Ψ_apply]
    let Φe := LinearEquiv.ofBijective Φ ⟨Φinj, Φsurj⟩
    have sKA : PreservesSubmodule (N ⊓ V) (k * A) := hk.mul hA
    let B := res (N ⊓ V) (k * A)
    let T : Module.End ℂ (Fin m → ↥(N ⊓ V)) :=
      ∑ i, ∑ j, s i j • ((LinearMap.single ℂ (fun _ : Fin m => ↥(N ⊓ V)) i) ∘ₗ B ∘ₗ LinearMap.proj j)
    have hT : ∀ y i, T y i = ∑ j, s i j • B (y j) := fun y i => by
      simp [T, Finset.sum_apply, Pi.single_apply]
    have key : ∀ y, Φ0 (T y) = I (A (Φ0 y)) := fun y => by
      have hAy : ∀ j, A (f j (y j)) = e j (A (y j)) := fun j => by
        rw [hAc (f j) (hf j) _ (y j).2.2, hfe j _ (hA _ (y j).2).1]
      rw [Φ0e, Φ0_apply, map_sum, map_sum]
      simp_rw [hAy, hI _ _ (hA _ (y _).2).1, hT]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, map_smul, res_val sKA]
      rfl
    have sIA : PreservesSubmodule (Cl M N ⊓ V) (I * A) := fun z hz => by
      obtain ⟨y, hy⟩ := Φsurj ⟨z, hz⟩
      have : z = Φ0 y := (congrArg Subtype.val hy).symm
      rw [this, Module.End.mul_apply, ← key]
      exact Φ0mem _
    rw [trOn_res, trOn_res, ← trace_kron s B T hT, ← LinearMap.trace_conj' T Φe]
    congr 1
    ext z
    obtain ⟨y, rfl⟩ := Φe.surjective z
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [res_val sIA]
    show (I * A) (Φ0 y) = Φ0 (T y)
    exact (key y).symm

end UnitaryBaseChange.UnitaryDescentAscent
end
end

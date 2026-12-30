import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter Module

namespace Clifford
variable {k G : Type} [Field k] [Group G]

section restriction
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (σ : Representation k G V)

def stabilizer (U : Submodule k V) : Subgroup G where
  carrier := {γ | ∀ v ∈ U, σ γ v ∈ U}
  one_mem' v hv := by simpa using hv
  mul_mem' ha hb v hv := by simpa using ha _ (hb v hv)
  inv_mem' {γ} h v hv := by
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective (f := (σ γ).restrict h)
      (fun a b hab => Subtype.ext ((σ.apply_bijective γ).1 (congrArg Subtype.val hab))) ⟨v, hv⟩
    obtain rfl : σ γ w = v := congrArg Subtype.val hw
    simp

def IsIrreducibleOn (K : Subgroup G) : Prop :=
  ∀ U : Submodule k V, K ≤ stabilizer σ U → U = ⊥ ∨ U = ⊤

variable {σ} {N K : Subgroup G} {U W : Submodule k V}

theorem le_stabilizer_inf (hU : N ≤ stabilizer σ U) (hW : N ≤ stabilizer σ W) :
    N ≤ stabilizer σ (U ⊓ W) := fun _ h v hv => ⟨hU h v hv.1, hW h v hv.2⟩

theorem le_stabilizer_sup (hU : N ≤ stabilizer σ U) (hW : N ≤ stabilizer σ W) :
    N ≤ stabilizer σ (U ⊔ W) := fun γ h v hv => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hU h a ha) (hW h b hb)

theorem le_stabilizer_comap (hU : N ≤ stabilizer σ U) {g : G}
    (hg : g ∈ Subgroup.normalizer (N : Set G)) : N ≤ stabilizer σ (U.comap (σ g)) := fun γ h v hv => by
  simpa using hU ((Subgroup.mem_normalizer_iff.1 hg γ).1 h) _ hv

theorem isIrreducibleOn_of_hasGram
    (h : HasGram (fun γ => LinearMap.trace k V (σ γ)) (finrank k V) .univ) : IsIrreducibleOn σ ⊤ := by
  obtain ⟨n, -, hn⟩ := h
  have independent : LinearIndependent k fun i => σ (n i) := by
    refine .of_comp (LinearMap.pi fun j => LinearMap.trace k V ∘ₗ LinearMap.mulRight k (σ (n j))) ?_
    convert Matrix.linearIndependent_rows_of_det_ne_zero hn using 1
    ext i j
    simp
  have span := independent.span_eq_top_of_card_eq_finrank' (by simp [finrank_linearMap, sq])
  refine fun U hU => or_iff_not_imp_left.2 fun h => Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨v, hv, hv0⟩ := U.ne_bot_iff.1 h
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k hv0
  have : ⊤ ≤ U.comap (LinearMap.applyₗ (R := k) (M₂ := V) v) := by
    rw [← span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hU (Subgroup.mem_top _) v hv
  simpa [hf] using this (Submodule.mem_top (x := f.smulRight w))

theorem IsIrreducibleOn.exists_isCompl (h : IsIrreducibleOn σ K)
    (hK : K ≤ Subgroup.normalizer (N : Set G)) (hU : N ≤ stabilizer σ U) :
    ∃ M, N ≤ stabilizer σ M ∧ IsCompl U M := by
  by_cases hU0 : U = ⊥
  · exact ⟨⊤, fun _ _ _ _ => trivial, hU0 ▸ isCompl_bot_top⟩
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT (fun S => N ≤ stabilizer σ S ∧ S ≠ ⊥) ⟨U, hU, hU0⟩
  obtain ⟨M, hM⟩ := exists_maximal_of_wellFoundedGT (fun M => N ≤ stabilizer σ M ∧ Disjoint U M)
    ⟨⊥, fun _ _ v hv => by simp [(Submodule.mem_bot k).1 hv], disjoint_bot_right⟩
  have translate (g : K) : S ≤ (U ⊔ M).comap (σ g) := by
    by_cases h0 : S ⊓ (U ⊔ M).comap (σ g) = ⊥
    · have : Disjoint (U ⊔ M) (S.comap (σ (g : G)⁻¹)) := Submodule.disjoint_def.2 fun v hv hv' => by
        have : σ (g : G)⁻¹ v = 0 := (Submodule.eq_bot_iff _).1 h0 _ ⟨hv', by simpa using hv⟩
        simpa using congrArg (σ g) this
      have := hM.2 ⟨le_stabilizer_sup hM.1.1 (le_stabilizer_comap hS.1.1 (hK (inv_mem g.2))),
        hM.1.2.disjoint_sup_right_of_disjoint_sup_left this⟩ le_sup_left
      exact fun v hv => Submodule.mem_sup_right (this (Submodule.mem_sup_right (by simpa using hv)))
    · exact (hS.2 ⟨le_stabilizer_inf hS.1.1
        (le_stabilizer_comap (le_stabilizer_sup hU hM.1.1) (hK g.2)), h0⟩ inf_le_left).trans inf_le_right
  have top : ⨅ g : K, (U ⊔ M).comap (σ g) = ⊤ := by
    refine (h _ fun γ hγ v hv => (Submodule.mem_iInf _).2 fun g => ?_).resolve_left
      (ne_bot_of_le_ne_bot hS.1.2 (le_iInf translate))
    simpa using (Submodule.mem_iInf _).1 hv (g * ⟨γ, hγ⟩)
  exact ⟨M, hM.1.1, hM.1.2, codisjoint_iff.2 (by simpa [End.one_eq_id] using iInf_eq_top.1 top 1)⟩

omit [FiniteDimensional k V] in
theorem det_ne_zero (σ : Representation k G V) (g : G) : (σ g).det ≠ 0 :=
  (((Group.isUnit g).map σ).map LinearMap.det).ne_zero

theorem IsIrreducibleOn.pow_finrank_eq_one {g : G} (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g))
    {T : End k V} (hT : T ≠ 0) (hN : ∀ γ ∈ N, σ γ * T = T * σ γ) {c : k}
    (hg : T * σ g = c • (σ g * T)) : c ^ finrank k V = 1 := by
  have ker : LinearMap.ker T = ⊥ := by
    refine (h _ (sup_le (fun γ hγ v hv => ?_) (Subgroup.zpowers_le.2 fun v hv => ?_))).resolve_right
      (mt LinearMap.ker_eq_top.1 hT)
    · simpa [LinearMap.mem_ker.1 hv] using (LinearMap.congr_fun (hN γ hγ) v).symm
    · simpa [LinearMap.mem_ker.1 hv] using LinearMap.congr_fun hg v
  have unit := ((LinearMap.isUnit_iff_ker_eq_bot T).2 ker).map LinearMap.det
  have := congrArg LinearMap.det hg
  rw [LinearMap.det_smul, map_mul, map_mul, mul_comm] at this
  exact (mul_eq_right₀ (mul_ne_zero (det_ne_zero σ g) unit.ne_zero)).1 this.symm

variable [IsAlgClosed k]

theorem eq_one_of_pow_eq_one [CharZero k] {θ : End k V} {m : ℕ} (hm : m ≠ 0) (hθ : θ ^ m = 1)
    (h : ∀ c v, θ.HasEigenvector c v → c = 1) : θ = 1 := by
  have semisimple : θ.IsSemisimple := End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : k) (Nat.cast_ne_zero.2 hm) one_ne_zero).squarefree
    (by simp [hθ])
  have : ⊤ ≤ θ.eigenspace 1 := by
    rw [← semisimple.iSup_eigenspace_eq_top]
    refine iSup_le fun c v hv => ?_
    by_cases h0 : v = 0
    · simp [h0]
    · rwa [← h c v ⟨hv, h0⟩]
  ext v
  simpa using this (Submodule.mem_top (x := v))

theorem IsIrreducibleOn.commute [CharZero k] {g : G} (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g))
    (hg : g ∈ Subgroup.normalizer (N : Set G)) {m : ℕ} (hm : m ≠ 0) (hgm : g ^ m ∈ N)
    (coprime : m.Coprime (finrank k V)) {T : End k V} (hT : ∀ γ ∈ N, σ γ * T = T * σ γ) :
    T * σ g = σ g * T := by
  let C := (Subalgebra.centralizer k (σ '' N)).toSubmodule
  have mem (A : End k V) : A ∈ C ↔ ∀ γ ∈ N, σ γ * A = A * σ γ := by
    simp [C, Subalgebra.mem_centralizer_iff]
  have stable : ∀ A ∈ C, σ.linHom σ g⁻¹ A ∈ C := fun A hA => (mem _).2 fun γ hγ => by
    ext v
    simpa using congrArg (σ g⁻¹)
      (LinearMap.congr_fun ((mem A).1 hA _ ((Subgroup.mem_normalizer_iff.1 hg γ).1 hγ)) (σ g v))
  let θ : End k C := (σ.linHom σ g⁻¹).restrict stable
  have apply (A : C) : A.1 * σ g = σ g * (θ A).1 := by
    ext v
    simp [θ]
  have order : θ ^ m = 1 := by
    refine LinearMap.ext fun A => Subtype.ext ?_
    rw [End.pow_restrict]
    change (σ.linHom σ g⁻¹ ^ m) A.1 = A.1
    rw [← map_pow, inv_pow]
    have := (mem A).1 A.2 _ (inv_mem hgm)
    generalize g ^ m = γ at this
    ext v
    simpa using LinearMap.congr_fun this (σ γ v)
  have : θ = 1 := eq_one_of_pow_eq_one hm order fun c A hA => by
    refine (pow_eq_one_iff_of_coprime coprime).1 ⟨smul_left_injective k hA.2 ?_,
      h.pow_finrank_eq_one (T := A.1) (by simpa using hA.2) ((mem A).1 A.2) ?_⟩
    · simpa [order] using (hA.pow_apply m).symm
    · simp [apply, hA.apply_eq_smul]
  simpa [this] using apply ⟨T, (mem T).2 hT⟩

theorem IsIrreducibleOn.of_sup_zpowers [CharZero k] {g : G}
    (h : IsIrreducibleOn σ (N ⊔ Subgroup.zpowers g)) (hg : g ∈ Subgroup.normalizer (N : Set G)) {m : ℕ}
    (hm : m ≠ 0) (hgm : g ^ m ∈ N) (coprime : m.Coprime (finrank k V)) : IsIrreducibleOn σ N := by
  intro U hU
  obtain ⟨M, hM, hUM⟩ := h.exists_isCompl (sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.2 hg)) hU
  obtain ⟨T, left, right, mem⟩ : ∃ T : End k V, (∀ v ∈ U, T v = v) ∧ (∀ v ∈ M, T v = 0) ∧ ∀ v, T v ∈ U :=
    ⟨U.projection M hUM, fun v hv => by simpa using hv, fun v hv => by simpa using hv, by simp⟩
  have := h.commute hg hm hgm coprime (T := T) fun γ hγ =>
    LinearMap.ext_on_codisjoint hUM.codisjoint (fun v hv => by simp [left v hv, left _ (hU hγ v hv)])
      fun v hv => by simp [right v hv, right _ (hM hγ v hv)]
  refine h U (sup_le hU (Subgroup.zpowers_le.2 fun v hv => ?_))
  have : T (σ g v) = σ g v := by simpa [left v hv] using LinearMap.congr_fun this v
  exact this ▸ mem _

variable {p : ℕ} {H : Subgroup G} [H.Normal]

theorem IsIrreducibleOn.of_isPGroup [CharZero k] [H.FiniteIndex] (h : IsIrreducibleOn σ ⊤) (hp : p.Prime)
    (hH : IsPGroup p (G ⧸ H)) (coprime : p.Coprime (finrank k V)) : IsIrreducibleOn σ H := by
  have := Fact.mk hp
  have := hH.isNilpotent
  suffices ∀ K : Subgroup (G ⧸ H), IsIrreducibleOn σ (K.comap (QuotientGroup.mk' H)) by
    simpa using this ⊥
  intro K
  induction K using WellFoundedGT.induction with | _ K ih
  obtain rfl | hK := eq_top_or_lt_top K
  · exact h
  obtain ⟨g, hg, hgK⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent K hK)
  obtain ⟨n, hn⟩ := hH g
  have onto := QuotientGroup.mk'_surjective H
  obtain ⟨g, rfl⟩ := onto g
  refine .of_sup_zpowers (g := g) ?_ (Subgroup.le_normalizer_comap _ hg) (pow_ne_zero n hp.ne_zero)
    (by rw [Subgroup.mem_comap, map_pow, hn]; exact K.one_mem) (coprime.pow_left n)
  rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' H)
    (le_sup_of_le_left (Subgroup.ker_le_comap _ K))]
  refine ih _ ?_
  rwa [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective onto, MonoidHom.map_zpowers,
    left_lt_sup, Subgroup.zpowers_le]

theorem IsIrreducibleOn.exists_eq_smul [Nontrivial V] (h : IsIrreducibleOn σ N) {T : End k V}
    (hT : ∀ γ ∈ N, ∀ v, T (σ γ v) = σ γ (T v)) : ∃ c : k, ∀ v, T v = c • v := by
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  have : T.eigenspace c = ⊤ := (h _ fun γ hγ v hv => by
    rw [End.mem_eigenspace_iff] at hv ⊢
    rw [hT γ hγ, hv, map_smul]).resolve_left hc
  exact ⟨c, fun v => End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)⟩

theorem IsIrreducibleOn.eq_of_det_eq [Nontrivial V] (h : IsIrreducibleOn σ H) (hH : IsPGroup p (G ⧸ H))
    (coprime : p.Coprime (finrank k V)) {σ' : Representation k G V} (agree : ∀ γ ∈ H, σ' γ = σ γ) {g : G}
    (det : (σ' g).det = (σ g).det) : σ' g = σ g := by
  obtain ⟨c, hc⟩ := h.exists_eq_smul (T := σ g⁻¹ * σ' g) fun γ hγ v => by
    simpa [agree γ hγ] using congrArg (σ g⁻¹)
      (LinearMap.congr_fun (agree _ (‹H.Normal›.conj_mem γ hγ g)) (σ' g v))
  have twist : σ' g = c • σ g := LinearMap.ext fun v => by simpa using congrArg (σ g) (hc v)
  obtain ⟨n, hn⟩ := hH g
  suffices c = 1 by rw [twist, this, one_smul]
  refine (pow_eq_one_iff_of_coprime (coprime.pow_left n)).1
    ⟨smul_left_injective k ((Group.isUnit (g ^ p ^ n)).map σ).ne_zero ?_, ?_⟩
  · simpa [twist, smul_pow] using agree (g ^ p ^ n) ((QuotientGroup.eq_one_iff _).1 hn)
  · rw [twist, LinearMap.det_smul] at det
    exact (mul_eq_right₀ (det_ne_zero σ g)).1 det

end restriction

open MainClauses.AnabelianReciprocity.ProP.Count
variable {r : ℕ} (ρ : G →* Mat r k)

variable (k r) in
def traceless : Submodule k (Mat r k) := LinearMap.ker (Matrix.traceLinearMap (Fin r) k k)

@[simp] theorem mem_traceless {X : Mat r k} : X ∈ traceless k r ↔ X.trace = 0 := Iff.rfl

theorem inv_apply (γ : G) : (ρ γ)⁻¹ = ρ γ⁻¹ := Matrix.inv_eq_right_inv (by simp [← map_mul])

theorem trace_conj (γ : G) (X : Mat r k) : (ρ γ * X * ρ γ⁻¹).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, ← map_mul]
  simp

def adjointRep : Representation k G (traceless k r) where
  toFun γ := (LinearMap.mulLeftRight k (ρ γ, ρ γ⁻¹)).restrict fun X hX => (trace_conj ρ γ X).trans hX
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun X => Subtype.ext <|
    show ρ (a * b) * X * ρ (a * b)⁻¹ = ρ a * (ρ b * X * ρ b⁻¹) * ρ a⁻¹ by simp [mul_assoc]

theorem coe_adjointRep (γ : G) (X : traceless k r) : (adjointRep ρ γ X).1 = ρ γ * X * ρ γ⁻¹ := rfl

open scoped Kronecker in
theorem toMatrix_mulLeftRight (A B : Mat r k) :
    LinearMap.toMatrix (Matrix.stdBasis k _ _) (Matrix.stdBasis k _ _) (LinearMap.mulLeftRight k (A, B)) =
      A ⊗ₖ B.transpose := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single_apply, ite_and]

variable {ρ} {H : Subgroup G} in
theorem IsIrreducibleOn.isFull (h : IsIrreducibleOn (adjointRep ρ) H) : IsFull (𝓟 (H : Set G)) ρ := by
  intro U hU stable
  simp only [eventually_principal, inv_apply] at stable
  refine (h (U.comap (traceless k r).subtype) fun γ hγ X hX => stable γ hγ X hX).imp
    (fun h => U.eq_bot_iff.2 fun X hX => ?_) fun h X hX => Submodule.eq_top_iff'.1 h ⟨X, hX⟩
  exact congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h ⟨X, hU X hX⟩ hX)

variable {ρ} {H : Subgroup G} in
theorem IsIrreducibleOn.exists_equiv (h : IsIrreducibleOn (adjointRep ρ) H)
    (dim : 1 < finrank k (traceless k r)) {ρ' : G →* Mat r k} (link : IsLinked (𝓟 (H : Set G)) ρ ρ') :
    ∃ e : traceless k r ≃ₗ[k] traceless k r, ∀ γ ∈ H, ∀ X,
      e (adjointRep ρ γ X) = adjointRep ρ' γ (e X) := by
  obtain ⟨f, hf⟩ := link
  simp only [eventually_principal, inv_apply] at hf
  have top : LinearMap.ker (Matrix.traceLinearMap _ k k ∘ₗ f.toLinearMap ∘ₗ (traceless k r).subtype) = ⊤ :=
    (h _ fun γ hγ X hX => by simpa [coe_adjointRep, hf γ hγ, trace_conj] using hX).resolve_left
      (LinearMap.ker_ne_bot_of_finrank_lt (by simpa using dim))
  have maps : ∀ X ∈ traceless k r, f.toLinearMap X ∈ traceless k r := fun X hX =>
    Submodule.eq_top_iff'.1 top ⟨X, hX⟩
  exact ⟨.ofInjectiveEndo (f.toLinearMap.restrict maps) fun X Y hXY =>
    Subtype.ext (f.injective (congrArg Subtype.val hXY)), fun γ hγ X => Subtype.ext (hf γ hγ X)⟩

variable [CharZero k] [NeZero r]

variable (k r) in
def splitting : (traceless k r × k) ≃ₗ[k] Mat r k where
  toFun x := x.1 + x.2 • 1
  invFun X := (⟨X - (X.trace / r) • 1, by simp [NeZero.ne r]⟩, X.trace / r)
  map_add' x y := by simp [add_smul, add_add_add_comm]
  map_smul' c x := by simp [mul_smul]
  left_inv x := by simp [mem_traceless.1 x.1.2, NeZero.ne r]
  right_inv X := by simp

theorem splitting_apply (x : traceless k r × k) : splitting k r x = x.1 + x.2 • 1 := rfl

variable (k r) in
theorem finrank_traceless : finrank k (traceless k r) + 1 = r ^ 2 := by
  simpa [finrank_matrix, sq] using (splitting k r).finrank_eq

theorem splitting_conj (γ : G) :
    (splitting k r).conj ((adjointRep ρ γ).prodMap .id) = LinearMap.mulLeftRight k (ρ γ, ρ γ⁻¹) := by
  refine LinearMap.ext fun X => ?_
  obtain ⟨x, rfl⟩ := (splitting k r).surjective X
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  simp [splitting_apply, coe_adjointRep, mul_add, add_mul, ← map_mul]

theorem trace_adjointRep (γ : G) :
    LinearMap.trace k _ (adjointRep ρ γ) = adjoint (fun γ => (ρ γ).trace) γ := by
  have := congrArg (LinearMap.trace k _) (splitting_conj ρ γ)
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap',
    LinearMap.trace_eq_matrix_trace k (Matrix.stdBasis k _ _), toMatrix_mulLeftRight] at this
  exact eq_sub_of_add_eq (by simpa [Matrix.trace_kronecker] using this)

theorem det_adjointRep (γ : G) : (adjointRep ρ γ).det = 1 := by
  have := congrArg LinearMap.det (splitting_conj ρ γ)
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj] at this
  rw [← LinearMap.det_toMatrix (Matrix.stdBasis k _ _), toMatrix_mulLeftRight, Matrix.det_kronecker,
    Matrix.det_transpose, ← mul_pow, ← Matrix.det_mul, ← map_mul] at this
  simpa [LinearMap.det_prodMap] using this

variable {ρ} {H : Subgroup G} in
theorem IsIrreducibleOn.span_eq_top (h : IsIrreducibleOn (adjointRep ρ) H)
    (dim : 1 < finrank k (traceless k r)) : Submodule.span k (ρ '' H) = ⊤ := by
  set A := Submodule.span k (ρ '' H)
  have mem {γ : G} (hγ : γ ∈ H) : ρ γ ∈ A := Submodule.subset_span ⟨γ, hγ, rfl⟩
  have split (x : traceless k r × k) : splitting k r x ∈ A ↔ x.1.1 ∈ A :=
    A.add_mem_iff_left (A.smul_mem _ (by simpa using mem H.one_mem))
  have stable {γ : G} (hγ : γ ∈ H) : A ≤ A.comap (LinearMap.mulLeftRight k (ρ γ, ρ γ⁻¹)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨δ, hδ, rfl⟩
    simpa using mem (mul_mem (mul_mem hγ hδ) (inv_mem hγ))
  obtain bot | top := h (A.comap (traceless k r).subtype) fun γ hγ X hX => stable hγ hX
  · have fixed {γ : G} (hγ : γ ∈ H) (X : traceless k r) : adjointRep ρ γ X = X := by
      obtain ⟨x, hx⟩ := (splitting k r).surjective (ρ γ)
      have : x.1 = 0 := (Submodule.eq_bot_iff _).1 bot _ ((split x).1 (hx ▸ mem hγ))
      have : ρ γ * X = X * ρ γ := by simp [← hx, splitting_apply, this]
      exact Subtype.ext (by simp [coe_adjointRep, this, mul_assoc, ← map_mul])
    have := nontrivial_of_finrank_pos (zero_lt_one.trans dim)
    have : IsSimpleModule k (traceless k r) :=
      { eq_bot_or_eq_top U := h U fun γ hγ X hX => by rwa [fixed hγ] }
    exact absurd (isSimpleModule_iff_finrank_eq_one.1 this) dim.ne'
  · exact Submodule.eq_top_iff'.2 ((splitting k r).surjective.forall.2 fun x =>
      (split x).2 (Submodule.eq_top_iff'.1 top x.1))

end Clifford

open Clifford in
theorem clifford : Clifford := by
  intro p r k G _ _ _ _ H _ _ ρ hp hpr hr hH gram
  have : NeZero r := ⟨hr.ne'⟩
  have rank := finrank_traceless k r
  have dim : 1 < finrank k (traceless k r) := by nlinarith [hp.two_le.trans (Nat.le_of_dvd hr hpr)]
  have := nontrivial_of_finrank_pos (zero_lt_one.trans dim)
  have coprime : p.Coprime (finrank k (traceless k r)) :=
    .coprime_dvd_left (dvd_pow hpr two_ne_zero) (by simp [← rank])
  have irreducible : IsIrreducibleOn (adjointRep ρ) H :=
    (isIrreducibleOn_of_hasGram (by simpa [trace_adjointRep, ← rank] using gram)).of_isPGroup hp hH coprime
  refine ⟨irreducible.span_eq_top dim, irreducible.isFull, fun ρ' link => funext fun g => ?_⟩
  obtain ⟨e, he⟩ := irreducible.exists_equiv dim link
  have : e.symm.conj (adjointRep ρ' g) = adjointRep ρ g :=
    irreducible.eq_of_det_eq hH coprime (σ' := e.symm.conjRingEquiv.toMonoidHom.comp (adjointRep ρ'))
      (fun γ hγ => LinearMap.ext fun X => e.symm_apply_eq.2 (he γ hγ X).symm)
      ((LinearMap.det_conj (adjointRep ρ' g) e.symm).trans (by rw [det_adjointRep, det_adjointRep]))
  rw [← trace_adjointRep, ← trace_adjointRep, ← this, LinearMap.trace_conj']

end MainClauses.AnabelianReciprocity.ProP.Density

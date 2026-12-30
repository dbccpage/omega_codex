import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Sections
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Laurent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Module Finset
open Point hiding IsExpansion

theorem exists_pairing {α β : Type} (r : α → β) {δ : ℤ} {S : Finset α} (hS : ∀ P ∈ S, ∃ Q ≠ P, r P = r Q)
    (hδ : 2 * δ ≤ #S) (H : ∀ Z : Finset α, (∀ P ∈ Z, ∃ Q ∉ Z, r P = r Q) → #Z ≤ δ) :
    ∃ (σ : α → α) (Z : Finset α), (∀ P, σ (σ P) = P) ∧ (∀ P, P ∈ S ↔ σ P ≠ P) ∧ (∀ P, r (σ P) = r P) ∧
      (∀ P ∈ Z, σ P ∉ Z) ∧ #Z = δ ∧ #S = 2 * δ := by
  classical
  obtain ⟨ρ, ρ₁, ρ₂⟩ : ∃ ρ : α → α, (∀ P, r (ρ P) = r P) ∧ ∀ P Q, r P = r Q → ρ P = ρ Q :=
    ⟨fun P => (Quotient.mk (Setoid.ker r) P).out, fun P => Quotient.mk_out (s := Setoid.ker r) P,
      fun P Q h => congrArg _ (Quotient.sound h)⟩
  have idem (P) : ρ (ρ P) = ρ P := ρ₂ _ _ (ρ₁ P)
  choose! q q₁ q₂ using hS
  obtain ⟨Z, hZ, sub⟩ : ∃ Z : Finset α, (∀ P, ρ P ∉ Z) ∧ S ⊆ Z ∪ Z.image ρ := by
    refine ⟨{P ∈ S ∪ S.image q | ρ P ≠ P}, by simp [idem], fun P hP => ?_⟩
    by_cases h : ρ P = P
    · have e := (ρ₂ _ _ (q₂ P hP)).symm.trans h
      exact mem_union_right _ (mem_image.2
        ⟨q P, mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem _ hP), e.trans_ne (q₁ P hP).symm⟩, e⟩)
    · simp [hP, h]
  have := H Z fun P _ => ⟨ρ P, hZ P, (ρ₁ P).symm⟩
  have := card_le_card sub
  have := card_union_le Z (Z.image ρ)
  have := card_image_le (s := Z) (f := ρ)
  have inj : Set.InjOn ρ Z := card_image_iff.1 (by omega)
  have eq := eq_of_subset_of_card_le sub (by omega)
  choose! τ τ₁ τ₂ using fun P (h : P ∈ Z.image ρ) => mem_image.1 h
  have τ₃ (P) (h : P ∈ Z) : ρ P ∈ Z.image ρ ∧ τ (ρ P) = P :=
    have a := mem_image_of_mem ρ h
    ⟨a, inj (τ₁ _ a) h (τ₂ _ a)⟩
  refine ⟨fun P => if P ∈ Z then ρ P else if P ∈ Z.image ρ then τ P else P, Z, ?_, ?_, ?_, ?_, by omega, by omega⟩ <;>
    generalize Z.image ρ = Y at eq τ₁ τ₂ τ₃ <;> clear * - eq τ₁ τ₂ τ₃ hZ ρ₁ <;> intro P <;>
    have := hZ P <;> have := τ₁ P <;> have := τ₂ P <;> have := τ₃ P <;> grind

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (T : Trait k) (F E : Type) [Field F] [Algebra T.K F]
  [IsFunctionField T.K F] [CommRing E] [Algebra k E] [IsFunctionRing k E]

structure Model where
  poles : Finset (Point k E)
  centre : Point k E → Place T.K F
  injOn : Set.InjOn centre poles
  large : ∀ c : Component k E, 2 * genus T.K F + 2 ≤ #(c.part poles)
  Reduces : F → E → Prop
  zero : Reduces 0 0
  add : ∀ {f f₀ h h₀}, Reduces f f₀ → Reduces h h₀ → Reduces (f + h) (f₀ + h₀)
  smul : ∀ (a : k) {f f₀}, Reduces f f₀ → Reduces (algebraMap k T.K a • f) (a • f₀)
  regular : ∀ {f f₀}, Reduces f f₀ → ∀ P ∉ poles, f₀ ∈ P.stalk 0
  exists_reduces : ∀ f ≠ 0, (∀ v : Place T.K F, f ∉ v.ring → ∃ P ∈ poles, centre P = v) →
    ∃ c : T.K, ∃ f₀ ≠ 0, Reduces (c • f) f₀
  exists_expansions : ∀ P ∈ poles, ∃ φ ψ, IsExpansion (centre P).valuation φ ∧ IsExpansion P.valuation ψ ∧
    ∀ f f₀, Reduces f f₀ → T.Specializes (φ f) (ψ f₀)
  connected : ∀ {f f₀}, Reduces f f₀ → (∀ P : Point k E, f₀ ∈ P.stalk 0) → ∃ a, algebraMap k E a = f₀
  exists_glued : ∃ S : Finset (Point k E), 2 * (genus T.K F - 1 + eulerChar k E) ≤ #S ∧
    ∀ P ∈ S, P ∉ poles ∧ ∃ Q ∉ poles, Q ≠ P ∧ ∀ f f₀, Reduces f f₀ → P.eval f₀ = Q.eval f₀

namespace Model
variable {T F E} (M : Model T F E) {f : F} {f₀ : E} {m : ℕ}

theorem valuation_le (h : M.Reduces f f₀) {P : Point k E} (hP : P ∈ M.poles) :
    P.valuation f₀ ≤ (M.centre P).valuation f := by
  obtain ⟨φ, ψ, hφ, hψ, H⟩ := M.exists_expansions P hP
  rw [← hφ.valuation_eq, ← hψ.valuation_eq]
  exact (H _ _ h).valuation_le

theorem part_nonempty (c : Component k E) : (c.part M.poles).Nonempty :=
  card_pos.1 (by have := M.large c; omega)

theorem exists_valuation_ne_zero (h : f₀ ≠ 0) : ∃ P ∈ M.poles, P.valuation f₀ ≠ 0 := by
  contrapose! h
  refine IsFunctionRing.eq_zero (k := k) _ fun c => ?_
  obtain ⟨v, hv⟩ := M.part_nonempty c
  exact v.valuation.zero_iff.1 (h ⟨c, v⟩ (Component.mem_part.1 hv))

theorem poles_nonempty : M.poles.Nonempty :=
  let ⟨_, _, h, _⟩ := M.exists_reduces 1 one_ne_zero fun v h => (h v.ring.one_mem).elim
  (M.exists_valuation_ne_zero h).imp fun _ => And.left

def divisor (m : ℕ) : Divisor T.K F := ∑ P ∈ M.poles, .single (M.centre P) m

theorem mem_sections : f ∈ sections (M.divisor m) ↔ (∀ P ∈ M.poles, (M.centre P).valuation f ≤ exp (m : ℤ)) ∧
    ∀ v : Place T.K F, f ∉ v.ring → ∃ P ∈ M.poles, M.centre P = v := by
  classical
  have (v : Place T.K F) : M.divisor m v = if ∃ P ∈ M.poles, M.centre P = v then (m : ℤ) else 0 := by
    rw [divisor, ← sum_image (f := fun v => Finsupp.single v (m : ℤ)) M.injOn]
    simp [Finsupp.single_apply]
  change (∀ v, _) ↔ _
  simp only [this, apply_ite exp, exp_zero, ← Place.valuation_le_one_iff]
  refine ⟨fun h => ⟨fun P hP => (h _).trans_eq (ite_eq_left ⟨P, hP, rfl⟩), fun v hv => ?_⟩, fun h v => ?_⟩
  · exact by_contra fun hn => hv ((h v).trans_eq (ite_eq_right hn))
  · split_ifs with hv
    · obtain ⟨P, hP, rfl⟩ := hv
      exact h.1 P hP
    · exact not_imp_comm.1 (h.2 v) hv

def reduction (U : Submodule T.K F) : Submodule k E where
  carrier := {f₀ | ∃ f ∈ U, M.Reduces f f₀}
  zero_mem' := ⟨0, zero_mem _, M.zero⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, M.add b d⟩
  smul_mem' := fun c _ ⟨_, a, b⟩ => ⟨_, U.smul_mem _ a, M.smul c b⟩

theorem reduction_le {U : Submodule T.K F} (hU : U ≤ sections (M.divisor m)) : M.reduction U ≤ space M.poles ∅ m :=
  fun _ ⟨_, hf, h⟩ =>
    mem_space_empty.2 ⟨fun P hP => (M.valuation_le h hP).trans ((M.mem_sections.1 (hU hf)).1 P hP), M.regular h⟩

theorem finrank_le {U : Submodule T.K F} (hU : U ≤ sections (M.divisor m)) :
    finrank T.K U ≤ finrank k (M.reduction U) := by
  induction hd : finrank k (M.reduction U) using Nat.strong_induction_on generalizing U with | _ d ih =>
  subst hd
  have := Submodule.finiteDimensional_of_le hU
  have := Submodule.finiteDimensional_of_le (M.reduction_le hU)
  rcases eq_or_ne U ⊥ with rfl | h
  · simp
  obtain ⟨f, hf, h⟩ := U.ne_bot_iff.1 h
  obtain ⟨c, f₀, h₀, r⟩ := M.exists_reduces f h (M.mem_sections.1 (hU hf)).2
  obtain ⟨P, hP, h₀⟩ := M.exists_valuation_ne_zero h₀
  obtain ⟨φ, ψ, hφ, hψ, H⟩ := M.exists_expansions P hP
  let Λ : U →ₗ[T.K] T.K :=
    { toFun h := (φ h).coeff (ψ f₀).order
      map_add' := by simp
      map_smul' a h := by rw [Submodule.coe_smul, Algebra.smul_def, map_mul, hφ.map_algebraMap]; simp }
  have le := U.map_subtype_le (LinearMap.ker Λ)
  have lt : M.reduction ((LinearMap.ker Λ).map U.subtype) < M.reduction U := by
    refine SetLike.lt_iff_le_and_exists.2 ⟨fun _ ⟨h, a, b⟩ => ⟨h, le a, b⟩, f₀, ⟨_, U.smul_mem c hf, r⟩, ?_⟩
    rintro ⟨_, ⟨h, e, rfl⟩, r⟩
    exact h₀ (by rw [← hψ.valuation_eq, HahnSeries.coeff_order_eq_zero.1 ((H _ _ r).coeff_eq_zero e), map_zero])
  have h₁ := Submodule.finrank_lt_finrank_of_lt lt
  have h₂ := ih _ h₁ (le.trans hU) rfl
  have h₃ := (LinearMap.range Λ).finrank_le
  have h₄ := Λ.finrank_range_add_finrank_ker
  rw [Submodule.finrank_map_subtype_eq] at h₂
  rw [finrank_self] at h₃
  omega

theorem le_finrank (m : ℕ) :
    (m * #M.poles + 1 - genus T.K F : ℤ) ≤ finrank k (M.reduction (sections (M.divisor m))) := by
  have h₁ := M.finrank_le (m := m) le_rfl
  have h₂ := defect_le (M.divisor m)
  rw [arithmeticGenus_eq, Divisor.defect, show (M.divisor m).degree = m * #M.poles by simp [divisor, mul_comm]] at h₂
  omega

theorem exists_large (S : Finset (Point k E)) :
    ∃ m, ∀ c : Component k E, 2 * genus k c.F + #(c.part S) ≤ m * #(c.part M.poles) :=
  (Finite.exists_le fun c : Component k E => 2 * genus k c.F + #(c.part S)).imp fun _ h c =>
    (h c).trans (Nat.le_mul_of_pos_right _ (M.part_nonempty c).card_pos)

structure HasFibre (X : Gluing k E) : Prop where
  notMem : ∀ P ∈ X.branches, P ∉ M.poles
  eval_partner : ∀ {f f₀}, M.Reduces f f₀ → ∀ P, (X.partner P).eval f₀ = P.eval f₀
  card : #X.branches = 2 * (genus T.K F - 1 + eulerChar k E)
  reduction_eq : ∀ m, (∀ c : Component k E, 2 * genus k c.F + #(c.part X.branches) ≤ m * #(c.part M.poles)) →
    M.reduction (sections (M.divisor m)) = nodalSpace X M.poles m

theorem exists_hasFibre : ∃ X, M.HasFibre X := by
  classical
  obtain ⟨S, card, hS⟩ := M.exists_glued
  let r (P : Point k E) :=
    (if P ∈ M.poles then some P else none, fun f f₀ (_ : M.Reduces f f₀) => P.eval f₀)
  have hr {P Q} (h : r P = r Q) (ne : Q ≠ P) : P ∉ M.poles ∧ Q ∉ M.poles := by
    have := congrArg Prod.fst h
    dsimp only [r] at this
    split_ifs at this with a b b
    exacts [(ne (Option.some.inj this).symm).elim, ⟨a, b⟩]
  have val {P Q} (h : r P = r Q) {f f₀} (a : M.Reduces f f₀) : P.eval f₀ = Q.eval f₀ :=
    congrArg (fun p => p.2 f f₀ a) h
  obtain ⟨σ, Z, σ₁, σ₂, σ₃, hZ, cardZ, cardS⟩ := exists_pairing r (S := S) (fun P hP => by
    obtain ⟨a, Q, b, ne, h⟩ := hS P hP
    exact ⟨Q, ne, by simpa [r, a, b, funext_iff] using h⟩) card fun Z hZ => by
      choose! q q₁ q₂ using hZ
      obtain ⟨m, hm⟩ := M.exists_large (Z ∪ Z.image q)
      have ne (P hP) := hr (q₂ P hP) (ne_of_mem_of_not_mem hP (q₁ P hP)).symm
      have := finrank_le_of_glued (M.reduction_le le_rfl) subset_union_left
        (forall_mem_union.2 ⟨fun P hP => (ne P hP).1, forall_mem_image.2 fun P hP => (ne P hP).2⟩)
        (fun P hP => ⟨q P, mem_union_right _ (mem_image_of_mem _ hP), q₁ P hP, fun _ ⟨_, _, a⟩ => val (q₂ P hP) a⟩) hm
      have := M.le_finrank m
      omega
  let X : Gluing k E := ⟨σ, σ₁, S, σ₂⟩
  refine ⟨X, fun P hP => (hS P hP).1, fun a P => val (σ₃ P) a, cardS, fun m hm => ?_⟩
  refine Submodule.eq_of_le_of_finrank_le (fun f₀ h => mem_nodalSpace.2
    ⟨M.reduction_le le_rfl h, fun P => h.elim fun _ a => val (σ₃ P) a.2⟩) ?_
  have sub : Z ⊆ S := fun P hP => (σ₂ P).2 (ne_of_mem_of_not_mem hP (hZ P hP)).symm
  have := finrank_le_of_glued (M := nodalSpace X M.poles m) inf_le_left sub (fun P hP => (hS P hP).1)
    (fun P hP => ⟨σ P, partner_mem (X := X) (sub hP), hZ P hP, fun _ h => ((mem_nodalSpace.1 h).2 P).symm⟩) hm
  have := M.le_finrank m
  omega

variable {M} {X : Gluing k E}

theorem HasFibre.sum_degree (h : M.HasFibre X) : ∑ c, X.degree c = 2 * genus T.K F - 2 := by
  rw [StableReduction.sum_degree, h.card]; ring

theorem HasFibre.isConnected (h : M.HasFibre X) : X.IsConnected := by
  classical
  refine ⟨⟨M.poles_nonempty.choose.component⟩, fun s ⟨c, hc⟩ hs => Set.eq_univ_of_forall fun c' => ?_⟩
  obtain ⟨e, he⟩ := exists_restrict_eq fun c : Component k E => algebraMap k c.F (if c ∈ s then 1 else 0)
  have sub (P : Point k E) (l) : e - algebraMap k E (if P.component ∈ s then 1 else 0) ∈ P.stalk l :=
    mem_of_restrict_eq_zero (by rw [map_sub, he, AlgHom.commutes, sub_self])
  have reg (P : Point k E) := (Submodule.sub_mem_iff_left _ (Point.algebraMap_mem _)).1 (sub P 0)
  obtain ⟨m, hm⟩ := M.exists_large X.branches
  obtain ⟨f, -, r⟩ := (h.reduction_eq m hm).ge (mem_nodalSpace.2
    ⟨mem_space_empty.2 ⟨fun P _ => mem_of_le (reg P), fun P _ => reg P⟩, fun P => by
      rw [eval_eq_of_sub_mem (sub _ _), eval_eq_of_sub_mem (sub _ _)]
      exact if_congr ⟨fun a => by simpa using hs _ a, hs P⟩ rfl rfl⟩)
  obtain ⟨a, rfl⟩ := M.connected r reg
  simp only [AlgHom.commutes, algebraMap.coe_inj] at he
  simpa [hc] using (he c').symm.trans (he c)

end Model
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction

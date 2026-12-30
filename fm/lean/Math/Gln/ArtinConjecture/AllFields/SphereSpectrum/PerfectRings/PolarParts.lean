import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [Fintype J] [DecidableEq J]
  [One 𝔞] [One 𝔟] (D : Kernel p E 𝔞 𝔟 k) {φ ψ : 𝔟 → k} {a : E} {g : PseudoMeasure 𝔟 k}

section
variable {U Y : Type} [AddCommGroup U] [TopologicalSpace U] [Tate U] [TopologicalSpace Y] {L : OpenAddSubgroup U} {u : U}

theorem isMeas_mul (I : (Y → k) →ₗ[k] k) {φ : Y → k} (h : IsSch φ) {f : Y → U} (c : Continuous f) : IsMeas fun ψ : U → k => I fun y => φ y * ψ (f y) :=
  ⟨fun c _ _ _ _ => by simp only [mul_add, mul_left_comm _ c, int_add, int_mul], _, IsCompact.image h.2 c, fun _ _ z =>
    (congrArg I (funext fun y => mul_eq_zero_of_ne_zero_imp_eq_zero fun n => z _ ⟨y, subset_tsupport _ n, rfl⟩)).trans (int_zero I)⟩

protected theorem IsSch.sum {ι : Type} (s : Finset ι) {f : ι → U → k} (h : ∀ i, IsSch (f i)) : IsSch fun y => ∑ i ∈ s, f i y := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ _ (fun _ _ => IsSch.add) .zero fun i _ => h i

variable (k) in
theorem exists_eq_sum (l : IsCompact (L : Set U)) {C : Set U} (c : IsCompact C) :
    ∃ s : Finset U, ∀ φ : U → k, tsupport φ ⊆ C → (∀ t ∈ L, Periodic φ t) → φ = fun y => ∑ a ∈ s, φ a * cs k L a y := by
  obtain ⟨K, c, le⟩ := Tate.large _ (l.union c)
  refine (exists_part k L c).imp fun s e φ z q => funext fun y => ?_
  by_cases h : y ∈ K
  · exact e y h φ fun t m => q t m y
  · have z (y) (n : y ∉ K) : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => n (le (.inr (z h)))
    rw [z y h, Finset.sum_eq_zero]
    exact fun a _ => mul_eq_zero_of_ne_zero_imp_eq_zero fun n => if_neg fun m => h (by simpa using add_mem (le (.inl m)) (not_not.1 (mt (z a) n)))

def periods {A : Type} (f : U → A) : AddSubgroup U := ⟨⟨⟨{t | Periodic f t}, Periodic.add_period⟩, periodic_with_period_zero f⟩, Periodic.neg⟩

theorem isClosed_periods {ψ : U → k} (c : Continuous ψ) : IsClosed {t | Periodic ψ t} := by
  simp only [Periodic, Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

variable (p L u) in
structure IsLat : Prop where
  compact : IsCompact (L : Set U)
  mem : u ∈ L
  cyc : ∀ y ∈ L, ∃ i : ℤ, ∃ z ∈ L, y = i • u + p • z

theorem IsLat.eq_zero (l : IsLat p L u) {F : Type} [FunLike F (U → k) k] [LinearMapClass F k (U → k) k] (I : F) {ψ : U → k} (s : IsSch ψ) (q : Periodic ψ u)
    (inv : ∀ t ∈ L, (I fun y => ψ (y + t)) = I ψ) (z : ∀ a, I (cs k L a) = 0) : I ψ = 0 := by
  let Q := L.1 ⧸ (periods ψ).addSubgroupOf L.1
  have : Finite Q := finite_quot l.compact ⟨periods ψ, AddSubgroup.isOpen_of_mem_nhds _ s.per⟩
  have := Fintype.ofFinite Q
  have ne : (Fintype.card Q : k) ≠ 0 := fun h => by
    obtain ⟨x, o⟩ := exists_prime_addOrderOf_dvd_card p ((CharP.cast_eq_zero_iff k p _).1 h)
    have : Injective fun x : Q => p • x := Finite.injective_iff_surjective.2 <| QuotientAddGroup.mk_surjective.forall.2 fun y => by
      obtain ⟨i, z, m, e⟩ := l.cyc y y.2
      refine ⟨(⟨z, m⟩ : L.1), ((QuotientAddGroup.eq_iff_sub_mem (y := p • (⟨z, m⟩ : L.1))).2 (?_ : y.1 - p • z ∈ periods ψ)).symm⟩
      rw [e, add_sub_cancel_right]; exact q.zsmul i
    rw [this (a₁ := x) (a₂ := 0) (by simp only [← o, addOrderOf_nsmul_eq_zero, smul_zero]), addOrderOf_zero] at o
    exact hp.1.ne_one o.symm
  have t := IsSch.sum .univ fun x : Q => s.move x.out.1
  obtain ⟨r, e⟩ := exists_eq_sum k l.compact t.2
  have := congrArg I (e _ le_rfl fun t m y => Fintype.sum_equiv (.addLeft (QuotientAddGroup.mk ⟨t, m⟩ : Q)) _ _ fun x => by
    obtain ⟨h, e⟩ := QuotientAddGroup.mk_out_eq_mul ((periods ψ).addSubgroupOf L.1) (⟨t, m⟩ + x.out)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at e
    exact ((congrArg (fun a : L.1 => ψ (y + a)) e).trans (by simpa [add_assoc] using h.2 (y + t + x.out))).symm)
  simpa [int_sum, int_mul, z, fun x : L.1 => inv x x.2, ne] using this
end

theorem IsLine.approx (l : IsLine p E 𝔟) {Q : 𝔟 → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) (y : 𝔟) : ∃ (a : E) (t : _), Q t ∧ y = a • 1 + t := by
  obtain ⟨a, m⟩ := l.dense.mem_nhds ((continuous_sub_left y).tendsto' y 0 (sub_self y) h)
  exact ⟨a, _, m, by simp⟩

variable (E) in
theorem exists_rat {Q : 𝔟 → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) : ∃ a : E, a ≠ 0 ∧ Q (a • 1) :=
  let ⟨n, ne, q⟩ := absorb_one 1 h
  ⟨n, Nat.cast_ne_zero.2 ne, by rwa [Nat.cast_smul_eq_nsmul]⟩

theorem IsLine.exists_lat (l : IsLine p E 𝔟) {Q : 𝔟 → Prop} (h : ∀ᶠ t in 𝓝 0, Q t) : ∃ (a : E) (L : _), a ≠ 0 ∧ IsLat p L (a • 1) ∧ ∀ t ∈ L, Q t := by
  obtain ⟨L, c, one, -, cyc⟩ := l.lattice
  obtain ⟨n, ne, q⟩ := absorb c h
  have a : (n : E) ≠ 0 := Nat.cast_ne_zero.2 ne
  refine ⟨n, L.comap (DistribSMul.toAddMonoidHom 𝔟 (n : E)⁻¹) (continuous_const_smul _), a,
    ⟨(Homeomorph.smulOfNeZero _ (inv_ne_zero a)).isCompact_preimage.2 c, show (n : E)⁻¹ • _ ∈ L by simpa [ne], fun y m => ?_⟩, fun t m => by simpa [← Nat.cast_smul_eq_nsmul E, ne] using q _ m⟩
  obtain ⟨i, z, m, e : (n : E)⁻¹ • y = _⟩ := cyc _ m
  exact ⟨i, (n : E) • z, show (n : E)⁻¹ • _ ∈ L by simpa [ne], by rw [(inv_smul_eq_iff₀ a).1 e]; module⟩

namespace IsTrace
variable {β : E → (𝔟 → k) →ₗ[k] k} (h : IsTrace β) (l : IsLine p E 𝔟)
include h

theorem swap (a b : E) (s : IsSch φ) : β a (dif (b • 1) φ) = β b (dif (a • 1) φ) := by
  have := h.add a b φ s
  rw [add_comm a, h.add b a φ s] at this
  unfold dif; rw [int_sub, int_sub]; linear_combination this

include l

theorem inv (s : IsSch φ) (q : Periodic φ (a • 1)) (t) : (β a fun y => φ (y + t)) = β a φ := by
  obtain ⟨b, t, m, rfl⟩ := l.approx s.per t
  simp only [← add_assoc, m _]
  rw [← sub_eq_zero, ← int_sub]; exact (h.swap a b s).trans (by rw [dif_eq_zero.2 q, map_zero])

theorem ne_at (a0 : a ≠ 0) : ∃ φ, IsSch φ ∧ Periodic φ (a • 1) ∧ β a φ ≠ 0 := by
  obtain ⟨b, φ, s', q, n⟩ := h.ne
  obtain ⟨ψ, s, rfl⟩ := s'.exists_dif (l.wild k a0)
  refine ⟨_, s.dif (b • 1), fun y => ?_, by rwa [h.swap a b s]⟩
  have := congrFun q y
  simp only [dif, Pi.zero_apply] at this ⊢; rw [add_right_comm]; linear_combination this

theorem cs_eq {L} (t : IsLat p L (a • (1 : 𝔟))) (q : ∀ t ∈ L, Periodic φ t) (y) : (β a fun z => φ z * cs k L y z) = φ y * β a (cs k L 0) := by
  rw [← h.inv l (isSch_cs t.compact 0) (cs_per t.mem) (-y), ← int_mul]; congr 1; ext z
  simp only [cs, ← sub_eq_add_neg, sub_zero]; split_ifs with m
  exacts [by simpa using q _ m y, by simp]

theorem cs_ne (a0 : a ≠ 0) {L} (t : IsLat p L (a • (1 : 𝔟))) : β a (cs k L 0) ≠ 0 := fun z => by
  obtain ⟨φ, s, q, n⟩ := h.ne_at l a0
  exact n (t.eq_zero _ s q (fun t _ => h.inv l s q t) fun y => by simpa [z] using h.cs_eq (φ := fun _ => 1) l t (fun _ _ _ => rfl) y)

end IsTrace

namespace Kernel

theorem katz_eq {φ : 𝔞 × 𝔟 → k} (h : IsSch φ) (c : Continuous ψ) : D.katz φ ψ = D.μ fun y => φ y * ψ y.2 := of_apply (isMeas_mul _ h continuous_snd) c

def bern (a : E) (φ : 𝔟 → k) : Meas 𝔟 k := .of fun ψ => D.β a fun l => φ l * ψ l

theorem bern_eq (h : IsSch φ) (c : Continuous ψ) : D.bern a φ ψ = D.β a fun l => φ l * ψ l := of_apply (isMeas_mul _ h continuous_id) c

theorem pol_spec (h : IsSch φ) (q : Periodic φ (a • 1)) : ps (D.bern a φ) = τ k (a • 1) * D.pol φ := by
  obtain ⟨b, b0, r⟩ := exists_rat E h.per
  have u := (D.line𝔟.wild k b0).isUnit
  obtain ⟨g, e⟩ := u.dvd (a := ps (D.bern b φ))
  refine Classical.epsilon_spec (p := fun g => ∀ a : E, Periodic φ (a • 1) → ps (D.bern a φ) = τ k (a • 1) * g) ⟨g, fun a q => u.mul_left_cancel ?_⟩ a q
  rw [mul_left_comm, ← e, τ, τ, ← map_mul, ← map_mul]; congr 1; ext ψ c
  have := D.trβ.swap a b (h.mul c)
  unfold dif at this; simp only [q _, r _, int_sub] at this
  meas []; meas [D.bern_eq h, this]

theorem pol_lin (c : k) (h : IsSch φ) (g : IsSch ψ) : D.pol (fun y => c * φ y + ψ y) = c • D.pol φ + D.pol ψ := by
  have s : IsSch fun y => c * φ y + ψ y := (h.smul c).add g
  obtain ⟨a, a0, q, r, t⟩ := exists_rat E (Eventually.and h.per (.and g.per s.per))
  refine (D.line𝔟.wild k a0).isUnit.mul_left_cancel ?_
  rw [mul_add, mul_smul_comm, ← D.pol_spec h q, ← D.pol_spec g r, ← D.pol_spec s t, ← map_smul, ← map_add]; congr 1; ext
  meas [D.bern_eq, add_mul, mul_assoc]

@[simp] theorem pol_zero : D.pol (fun _ => 0) = 0 := by simpa using D.pol_lin 1 (φ := fun _ => 0) (ψ := fun _ => 0) .zero .zero

theorem pol_mul (c : k) (h : IsSch φ) : D.pol (fun y => c * φ y) = c • D.pol φ := by simpa using D.pol_lin c (ψ := fun _ => 0) h .zero

theorem pol_sum {ι : Type} (s : Finset ι) (c : ι → k) {f : ι → 𝔟 → k} (h : ∀ i, IsSch (f i)) : D.pol (fun y => ∑ i ∈ s, c i * f i y) = ∑ i ∈ s, c i • D.pol (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => simp only [Finset.sum_cons, ← ih]; exact D.pol_lin _ (h i) (.sum s fun i => (h i).smul _)

theorem τ_pol (h : IsSch φ) {L : OpenAddSubgroup 𝔟} (q : ∀ t ∈ L, Periodic φ t) {t} (m : t ∈ L) : τ k t * D.pol φ ∈ reg 𝔟 k := by
  have r (a : E) (m : a • 1 ∈ L) : τ k (a • 1) * D.pol φ ∈ reg 𝔟 k := ⟨_, D.pol_spec h (q _ m)⟩
  obtain ⟨a, a0, n⟩ := exists_rat E (Q := (· ∈ L)) L.mem_nhds_zero
  refine (D.line𝔟.wild k a0).mul_mem (r a n) fun ψ c z => ?_
  have : Periodic ψ t := closure_minimal (t := {t | Periodic ψ t}) (by rintro _ ⟨a, m, rfl⟩; exact z _ (r a m)) (isClosed_periods c)
    (D.line𝔟.dense.subset_closure_image_preimage_of_isOpen L.isOpen m)
  meas [this.eq]

theorem pol_mem (h : IsSch φ) : D.pol φ ∈ pole 𝔟 k :=
  let ⟨L, _, q⟩ := exists_small h.per
  eventually_of_mem L.mem_nhds_zero fun _ => D.τ_pol h q

theorem eq_zero_of_pol (h : IsSch φ) (r : D.pol φ ∈ reg 𝔟 k) (y) : φ y = 0 := by
  obtain ⟨a, L, a0, l, q⟩ := D.line𝔟.exists_lat h.per
  have := Meas.dvd_iff.1 (((D.line𝔟.wild k a0).mem_reg (D.pol_spec h (q _ l.mem))).1 r) (cs k L y) continuous_cs (cs_per l.mem)
  rw [D.bern_eq h continuous_cs, D.trβ.cs_eq D.line𝔟 l q] at this
  exact (mul_eq_zero.1 this).resolve_right (D.trβ.cs_ne D.line𝔟 a0 l)

theorem exists_pol (h : g ∈ pole 𝔟 k) : ∃ φ, IsSch φ ∧ g - D.pol φ ∈ reg 𝔟 k := by
  obtain ⟨a, L, a0, l, r⟩ := D.line𝔟.exists_lat h
  obtain ⟨θ, e⟩ := mem_reg.1 (r _ l.mem)
  obtain ⟨K, c, le, o⟩ := θ.supp_grp l.compact
  let φ (y) := θ (cs k L y) / D.β a (cs k L 0)
  have q (t) (m : t ∈ L) : Periodic φ t := fun y => by
    unfold φ; congr 2; ext z; rw [← cs_per m z]; simp [cs]
  have s : IsSch φ := .of (isPer_of L q).const.continuous c fun y n => by
    unfold φ; rw [o _ continuous_cs fun z m => if_neg fun h => n (by simpa using sub_mem m (le h)), zero_div]
  have e : ps (θ - D.bern a φ) = τ k (a • 1) * (g - D.pol φ) := by rw [map_sub, e, D.pol_spec s (q _ l.mem), mul_sub]
  refine ⟨φ, s, ((D.line𝔟.wild k a0).mem_reg e).2 (dirac_sub_one_dvd_of_periodic_schwartz fun ψ u v => l.eq_zero _ u v (fun t m => res_inv e ?_ u.1 v) fun y => ?_)⟩
  · rw [mul_sub]; exact sub_mem (r t m) (D.τ_pol s q m)
  · rw [Meas.sub_apply, D.bern_eq s continuous_cs, D.trβ.cs_eq D.line𝔟 l q, div_mul_cancel₀ _ (D.trβ.cs_ne D.line𝔟 a0 l), sub_self]

theorem pol_move (h : IsSch φ) (t) : ps (δ k t) * D.pol φ - D.pol (fun y => φ (y - t)) ∈ reg 𝔟 k := by
  obtain ⟨a, a0, q⟩ := exists_rat E h.per
  have s := h.comp (· - t) (· + t)
  refine ((D.line𝔟.wild k a0).mem_reg (θ := δ k t * D.bern a φ - D.bern a fun y => φ (y - t)) ?_).2 (Meas.dvd_iff.2 fun ψ c r => ?_)
  · rw [map_sub, map_mul, D.pol_spec h q, D.pol_spec s (q.sub_const t)]; ring
  · meas []; meas [D.bern_eq, ← D.trβ.inv D.line𝔟 (s.mul c) ((q.sub_const t).mul r) t]

end Kernel
end ArtinAllFields.SphereSpectrum.PerfectRings

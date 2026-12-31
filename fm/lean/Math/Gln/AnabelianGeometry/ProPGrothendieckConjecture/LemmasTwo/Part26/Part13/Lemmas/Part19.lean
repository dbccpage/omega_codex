import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
theorem p1_fin {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G] (g : IsPGroup p G) (m : ℕ) (pm : ¬ p ∣ m) (c : Monoid.End G) (h : c ^ m = 1) (fc : ∀ f : G →* Multiplicative (ZMod p), ∀ d, f (c d) = f d) : c = 1 := by
  induction m using induction_on_primes with
  | zero => exact absurd (dvd_zero p) pm
  | one => simpa using h
  | prime_mul q m hq i =>
    refine i (fun o => pm (o.mul_left q)) ?_
    rw [mul_comm, pow_mul] at h
    replace fc : ∀ f : G →* Multiplicative (ZMod p), ∀ d, f ((c ^ m) d) = f d := fun f => by
      clear * - fc
      induction m with
      | zero => exact fun _ => rfl
      | succ m i => exact fun d => by rw [pow_succ]; exact (i _).trans (fc f d)
    generalize c ^ m = c at h fc
    by_contra n
    obtain ⟨ψ, a, b⟩ := HyperbolicCurves.gr_char g (K := MonoidHom.eqLocus c (MonoidHom.id G)) fun o => n (MonoidHom.ext fun d => o.ge (Subgroup.mem_top d))
    refine b (top_unique fun y _ => ?_)
    classical
    have := Fact.mk hq
    have := Fintype.ofFinite {d // ψ d = ψ y}
    let u : Function.End {d // ψ d = ψ y} := fun d => ⟨c d, (fc ψ d).trans d.2⟩
    have e : ∀ (j : ℕ) d, ((u ^ j) d).1 = (c ^ j) d := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j i => exact fun d => by rw [pow_succ, pow_succ]; exact i _
    obtain ⟨k, o⟩ := IsPGroup.iff_card.1 (g.to_subgroup ψ.ker)
    have t := Equiv.Perm.card_fixedPoints_modEq (f := u) (p := q) (n := 1) (funext fun d => Subtype.ext (by rw [e, pow_one, h]; rfl))
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (show {d // ψ d = ψ y} ≃ ψ.ker from ψ.fiberEquivKer y), o] at t
    obtain ⟨d, w⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun z : Fintype.card u.fixedPoints = 0 => pm (((Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.1 (z ▸ t)))) ▸ dvd_mul_right _ _))
    exact d.2.symm.trans (a (congrArg Subtype.val w))
theorem p1_holds : P1 := by
  intro p hp X c pq fc d
  refine ⟨⟨_, trivial⟩, Subgroup.mem_sInf.2 fun O ⟨o1, o2, e, o3⟩ => ?_, rfl⟩
  let i : X.P →* (⊤ : Subgroup X.P) := (MonoidHom.id _).codRestrict _ fun _ => trivial
  obtain ⟨W₀, w1, -, w2, w3⟩ := T1.G.exists_stable_open_normal_subgroup_subset pq (o1.preimage (continuous_id.subtype_mk _ : Continuous i)) O.one_mem
  let W : Subgroup X.P := ⨅ j : ℕ, O.comap (i.comp (c ^ j).toMonoidHom)
  have : W.Normal := Subgroup.normal_iInf_normal fun _ => o2.comap _
  have op : IsOpen (W : Set X.P) := Subgroup.isOpen_mono (fun y u => Subgroup.mem_iInf.2 fun j => w3 (by
    induction j with
    | zero => exact u
    | succ j k => rw [pow_succ']; exact w2 _ k)) w1
  have := W.quotient_finite_of_isOpen op
  have := QuotientGroup.discreteTopology op
  obtain ⟨m, pm, h⟩ := pq.2 ⟨W, op⟩
  let u : Monoid.End (X.P ⧸ W) := QuotientGroup.map W W c.toMonoidHom fun y u => Subgroup.mem_iInf.2 fun j => by simpa [pow_succ] using Subgroup.mem_iInf.1 u (j + 1)
  have k : ∀ (j : ℕ) (y : X.P), (u ^ j) y = ((c ^ j) y : X.P) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j i => exact fun d => by rw [pow_succ, pow_succ]; exact i _
  have q : ∀ {a b : X.P}, (a : X.P ⧸ W) = b ↔ a * b⁻¹ ∈ W := fun {a b} => by rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  have := p1_fin (fun y => QuotientGroup.induction_on y fun y => ⟨e, (QuotientGroup.eq_one_iff (y ^ p ^ e)).2 (Subgroup.mem_iInf.2 fun j => by rw [Subgroup.mem_comap, map_pow, ← o3]; exact O.pow_index_mem _)⟩) m pm u
    (MonoidHom.ext fun y => QuotientGroup.induction_on y fun y => (k m y).trans (q.2 (h y))) fun f y => QuotientGroup.induction_on y (fc (f.comp (QuotientGroup.mk' W)) ((continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk))
  exact Subgroup.mem_iInf.1 (q.1 (DFunLike.congr_fun this (d : X.P ⧸ W))) 0
end ProPGrothendieck.MotivicMarkedExtensions.T1.M

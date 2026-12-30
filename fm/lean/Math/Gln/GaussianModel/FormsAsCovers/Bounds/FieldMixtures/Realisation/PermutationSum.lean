import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.MatrixUnits
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.InnerSymmetries

namespace FormsAsCovers.Bound.Field.Realise

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Tuples.Stab
open RamanujanBound.DeFinettiTheory (moved orders power Power.op Power.op_mul Power.range_op Power.rk_sum eventually_mem_orders)

variable {N M : Lin} [Ranked N] [Ranked M]

theorem op_eq {x y : Op N} (h : ‖x - y‖ = 0) : x = y :=
  sub_eq_zero.1 (Op.ext fun v => congrFun ((rk_eq_zero.1 h).le (x := fun _ => _) (Op.mem_range.2 ⟨v, rfl⟩)) ())

theorem exists_limit {I : Type} (l : Filter I) [l.NeBot] (N : I → Lin) [∀ i, Ranked (N i)] : ∃ (M : Lin) (_ : Ranked M) (π : (∀ i, Op (N i)) →+* Op M),
    (∀ {x r}, (∀ᶠ i in l, ‖x i‖ = r) → ‖π x‖ = r) ∧ ∀ {x y}, (∀ᶠ i in l, x i = y i) → π x = π y := by
  let Λ := ultra (.of l) N
  obtain ⟨π, e⟩ := RamanujanBound.exists_action_lim Λ (Pi.evalRingHom fun i => Op (N i)) fun _ => trivial
  have norm {x : ∀ i, Op (N i)} {r} (h : ∀ᶠ i in l, ‖x i‖ = r) : ‖π x‖ = r := by
    rw [← Op.rk_range, show (π x).range = Λ.lim fun i => (x i).range by simp [Op.range, e]]
    exact tendsto_nhds_unique (Λ.tendsto_rk _) ((tendsto_nhds_of_eventually_eq h).mono_left (Ultrafilter.of_le l))
  exact ⟨_, _, π, norm, fun h => op_eq (map_sub π .. ▸ norm (h.mono fun _ e => by simp [e, ← Op.rk_range]))⟩

variable (N M) in
structure Orders where
  D : (Laurent.Sym → Op N) →+* Op M
  τ : Laurent.Sym → Op M
  τ_one : τ 1 = 1
  τ_mul {π σ : Laurent.Sym} : (moved π).Finite → (moved σ).Finite → τ π * τ σ = τ (π * σ)
  τ_D {π : Laurent.Sym} (f) : (moved π).Finite → τ π * D f = D (fun g => f (g * π)) * τ π
  norm {f r} : (∀ g, ‖f g‖ = r) → ‖D f‖ = r

variable (N) in
theorem exists_orders : ∃ (M : Lin) (_ : Ranked M), Nonempty (Orders N M) := by
  classical
  obtain ⟨M, _, Λ, norm, eq⟩ := exists_limit atTop fun I : Finset Site => power N (orders I)
  let D : (Laurent.Sym → Op N) →+* ∀ I, Op (power N (orders I)) := ⟨⟨⟨fun f _ => Power.op (f ·.1) id, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  refine ⟨M, _, Λ.comp D, fun π => Λ fun I => if h : π ∈ orders I then Power.op 1 (· * ⟨π, h⟩) else 1, (eq (.of_forall fun _ => ?_)).trans Λ.map_one,
    fun p q => ?_, fun f p => ?_, fun h => norm (.of_forall fun I => ?_)⟩
  · rw [dite_eq_left (one_mem _)]; rfl
  · refine (Λ.map_mul ..).symm.trans (eq (((eventually_mem_orders p).and (eventually_mem_orders q)).mono fun I h => ?_))
    rw [Pi.mul_apply, dite_eq_left h.1, dite_eq_left h.2, dite_eq_left (mul_mem h.1 h.2)]; rfl
  · simp only [RingHom.comp_apply, ← map_mul]
    exact eq ((eventually_mem_orders p).mono fun I h => by simp only [Pi.mul_apply, dite_eq_left h]; rfl)
  · change rk (Power.op _ id).range = _
    simp [Power.range_op, Power.rk_sum, h]

theorem exists_exchange {A G : Type} [Ring A] [Norm A] [Hall.IsRank A] [Fintype G] [DecidableEq G] (E F : MatrixUnits G A) (c : ∀ i j k l, Commute (F.e i j) (E.e k l)) :
    ∃ χ : A →+* A, (∀ x, ‖χ x‖ = ‖x‖) ∧ (∀ i j, χ (F.e i j) = E.e i j) ∧ ∀ x, (∀ i j, Commute (E.e i j) x) → (∀ i j, Commute (F.e i j) x) → χ x = x := by
  obtain ⟨U, e⟩ : ∃ U, U = ∑ i, ∑ j, E.e i j * F.e j i := ⟨_, rfl⟩
  have key (i j) : U * F.e i j * U = E.e i j := by
    have (p q r s) (x) : E.e p q * (E.e r s * x) = if q = r then E.e p s * x else 0 := by simp [← mul_assoc, E.mul]
    simp [e, Finset.sum_mul, Finset.mul_sum, mul_assoc, (c ..).left_comm, F.mul, this]
    rw [← Finset.mul_sum, F.sum, mul_one]
  have one : U * U = 1 := by
    have := Finset.sum_congr (s₁ := .univ) rfl fun i _ => key i i
    rwa [← Finset.sum_mul, ← Finset.mul_sum, E.sum, F.sum, mul_one] at this
  refine ⟨MulSemiringAction.toRingHom (ConjAct Aˣ) A (ConjAct.toConjAct ⟨U, U, one, one⟩), fun x => (Hall.IsRank.mid U x U).antisymm
    (le_of_eq_of_le (by simp only [mul_assoc, one, mul_one]; rw [← mul_assoc, one, one_mul]) (Hall.IsRank.mid U (U * x * U) U)), key, fun x a b => show U * x * U = x from ?_⟩
  rw [show U * x = x * U from e ▸ Commute.sum_left _ _ _ fun i _ => .sum_left _ _ _ fun j _ => (a i j).mul_left (b j i), mul_assoc, one, mul_one]

variable {𝔄 : Type} [Ring 𝔄] [MulSemiringAction Laurent.Sym 𝔄] (O : Orders N M) (ρ : 𝔄 →+* Op N)

def Orders.act (r : Laurent.Sym → Laurent.Sym) : 𝔄 →+* Op M := O.D.comp (RingHom.pi fun g => ρ.comp (MulSemiringAction.toRingHom _ _ (r g)))

theorem Orders.act_apply (r a) : O.act ρ r a = O.D fun g => ρ (r g • a) := rfl

theorem Orders.untwist (symm : ∀ (g : Laurent.Sym) a, ‖ρ (g • a)‖ = ‖ρ a‖) {G : Type} [Group G] [Fintype G] [DecidableEq G] (m : G →* Laurent.Sym)
    (inj : Function.Injective m) (fin : ∀ g, (moved (m g)).Finite) (E : MatrixUnits G 𝔄) : ∃ χ : 𝔄 →+* Op M, (∀ a, ‖χ a‖ = ‖ρ a‖) ∧
      (∀ a, (∀ g i j, Commute (E.e i j) (m g • a)) → χ (∑ g, E.e g g * m g • a) = O.act ρ id a) ∧ ∀ σ, χ (∑ g, E.e g (g * σ)) = O.τ (m σ) := by
  choose κ hκ using fun π : Laurent.Sym => MonoidHom.mem_range.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (π : _ ⧸ m.range)))
  have shift (π σ) : κ (π * m σ) = κ π * σ := inj (by rw [hκ, map_mul, hκ, QuotientGroup.mk_mul_of_mem π (s := m.range) ⟨σ, rfl⟩, mul_assoc])
  obtain ⟨p, hp⟩ : ∃ p : G → Op M, ∀ g, p g = O.D fun π => if κ π = g then 1 else 0 := ⟨_, fun _ => rfl⟩
  have sum : ∑ g, p g = 1 := by simp only [hp, ← map_sum]; exact (congrArg _ (funext (by simp))).trans O.D.map_one
  have pp (g h) : p g * p h = if g = h then p g else 0 := by
    simp only [hp, ← map_mul, ← O.D.map_zero, ← apply_ite O.D]; congr 1; funext π; split <;> simp <;> grind
  have move (σ g) : O.τ (m σ) * p g = p (g * σ⁻¹) * O.τ (m σ) := by simp only [hp, O.τ_D _ (fin σ), shift, eq_mul_inv_iff_mul_eq]
  let F : MatrixUnits G (Op M) := ⟨fun g h => p g * O.τ (m (g⁻¹ * h)), fun i j k l => by
    rw [mul_assoc, ← mul_assoc (O.τ _), move, mul_assoc, O.τ_mul (fin _) (fin _), ← mul_assoc, pp, ← map_mul]
    by_cases h : j = k
    · simp [h, mul_assoc]
    · simp [h, ← mul_assoc, mul_inv_eq_one, Ne.symm h], by simp [O.τ_one, sum]⟩
  let ψ := O.act ρ fun π => π * (m (κ π))⁻¹
  have comm (a i j) : Commute (F.e i j) (ψ a) := .mul_left (hp i ▸ .map (funext (by simp)) O.D)
    ((O.τ_D _ (fin _)).trans (congrArg (O.D · * _) (funext fun π => congrArg (fun g : Laurent.Sym => ρ (g • a)) (by simp only [shift]; simp [mul_assoc]))))
  obtain ⟨χ, norm, swap, fix⟩ := exists_exchange F (E.map ψ) fun _ _ _ _ => (comm ..).symm
  replace swap (i j) : χ (ψ (E.e i j)) = p i * O.τ (m (i⁻¹ * j)) := swap i j
  refine ⟨χ.comp ψ, fun a => (norm _).trans (O.norm fun _ => symm _ a), fun a c => ?_, fun σ => by simp [swap, ← Finset.sum_mul, sum]⟩
  simp only [RingHom.comp_apply, map_sum, map_mul, swap, inv_mul_cancel, m.map_one, O.τ_one, mul_one, fun g => fix _ (comm _) fun i j => (c g i j).map ψ]
  simp only [hp, ψ, O.act_apply, ← map_mul, ← map_sum]; congr 1; funext π; simp [mul_smul]

end FormsAsCovers.Bound.Field.Realise

import Gln.GaussianModel.AllRanks.Chart.Field.Lift
import Gln.GaussianModel.AllRanks.Chart.Sheets
import Gln.GaussianModel.AllRanks.Chain.Structure

namespace Grand.Tube.OverField
open Matrix 𝔸 NumberField Filter
noncomputable section
variable {n : ℕ} {N : Window} {U : Chart n N} {c : Chain n} {t : ℝ} {x : Coord n}

def Pure (d : Datum n N) : Prop := ∃ p : ℕ, p.Prime ∧ ∀ m : ℕ, ¬p ∣ m → m ∣ N.size → ∀ t, (t, 0) ∈ d.atoms → ∀ i, (m : ℤ) ∣ t i

theorem pure_clean (k : GL (Fin n) (ZMod N.size)) : Pure (.clean k) := ⟨2, Nat.prime_two, fun _ _ v t m i =>
  (Int.natCast_dvd_natCast.2 v).trans <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <|
    congrFun (mulVec_injective_of_isUnit k.isUnit (a₁ := fun i => (t i : ZMod N.size)) (a₂ := 0) (by simpa [Datum.mem_atoms] using m)) i⟩

theorem pure_of_mem (m : c ∈ U.patch) : Pure U.datum :=
  (Chart.exists_leg m).imp fun _ h => ⟨h.1, fun m z v t k => h.2.2 m z v t 0 (by rwa [smul_zero])⟩

theorem ev_eq_zero {p q : ℕ} [h : Fact p.Prime] (hq : q.Prime) (z : p ≠ q) {y : Fin n → 𝔸f} (l : Chain.IsLocal q y) (i) : ev p (y i) = 0 := by
  have k := (((continuous_ev p).comp (continuous_apply i)).norm.tendsto 0).comp l
  simpa [Function.comp_def, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes h.out hq).2 z)] using k

variable [HasField n] {R : Type} [CommRing R] [Algebra ℚ R] {ρ ρ' : FieldAction n} {β : GL (Fin n) ℚ}

theorem exists_conj (ρ : FieldAction n) (β : GL (Fin n) ℚ) : ∃ ρ' : FieldAction n, ∀ a, ρ' a * β = β * ρ a :=
  ⟨(MulSemiringAction.toAlgHom ℚ _ (ConjAct.toConjAct β)).comp ρ, fun _ => β.inv_mul_cancel_right _⟩

variable (R) in
theorem on_conj (h : ∀ a, ρ' a * β = β * ρ a) (a) : ρ'.on R a * β.1.map (algebraMap ℚ R) = β.1.map (algebraMap ℚ R) * ρ.on R a := by
  simp only [FieldAction.on_eq, ← Matrix.map_mul, h]

theorem on_mult (a) : FieldAction.on (mult n) R a = multIn n R a := (multIn_eq n R a).symm

theorem linear_conj (h : ∀ a, ρ' a * β = β * ρ a) {K : Matrix (Fin n) (Fin n) R} : Linear ρ' K ↔ Linear ρ (K * β.1.map (algebraMap ℚ R)) := forall_congr' fun a => by
  rw [mul_assoc, ← on_conj R h, ← mul_assoc, ← mul_assoc]; exact (GeneralLinearGroup.map (algebraMap ℚ R) β).mul_left_inj.symm

theorem linear_iff (h : ∀ a, ρ a * β = β * mult n a) {K : Matrix (Fin n) (Fin n) R} : Linear ρ K ↔ ∀ a, Commute (K * β.1.map (algebraMap ℚ R)) (multIn n R a) :=
  (linear_conj h).trans (forall_congr' fun a => by rw [on_mult]; rfl)

theorem Linear.over {g : Matrix (Fin n) (Fin n) ℝ} (h : Linear ρ g) : (Coord.mk g 0 0).Over ρ := ⟨h, Classical.arbitrary _, by simp⟩

structure HasAction (U : Chart n N) (ρ : FieldAction n) : Prop where
  coord : ∃ x ∈ U.box, x.Over ρ
  stable : Stable ρ U.datum
  pure : Pure U.datum

variable (n) in
theorem exists_unique : ∃ L ≠ 0, ∀ {N : Window} {U : Chart n N} {ρ ρ'}, L ∣ N.size → HasAction U ρ → HasAction U ρ' → ρ' = ρ := by
  choose q a A int e using fun i => exists_order (fieldBasis n i)
  choose m₀ rigid using fun i => exists_rigid (a i)
  obtain ⟨k, hk⟩ := Finite.exists_le m₀
  refine ⟨2 ^ k * 3 ^ k, by positivity, fun {N U ρ ρ'} dv ⟨⟨x, hx, u⟩, s, p, hp, pure⟩ ⟨⟨y, hy, v⟩, s', _⟩ => AlgHom.toLinearMap_injective <| (fieldBasis n).ext fun i => ?_⟩
  have ⟨m, l, z, dv⟩ : ∃ m, k ≤ m ∧ ¬p ∣ m ∧ m ∣ N.size := by
    by_cases z : p ∣ 2 ^ k
    · exact ⟨3 ^ k, (Nat.lt_pow_self (by norm_num)).le, fun w => hp.ne_one (Nat.eq_one_of_dvd_coprimes (.pow k k (by norm_num)) z w), dvd_of_mul_left_dvd dv⟩
    · exact ⟨2 ^ k, Nat.lt_two_pow_self.le, z, dvd_of_mul_right_dvd dv⟩
  obtain ⟨B, b, s⟩ := s (int i)
  obtain ⟨B', b', s'⟩ := s' (int i)
  choose δ hδ using fun j => pure m z dv (B'.col j - B.col j) (by simpa using U.datum.atoms.sub_mem (s' _ (single_mem_atoms _ j)) (s _ (single_mem_atoms _ j)))
  rw [e, map_smul, map_smul]
  exact congrArg _ (rigid i m ((hk i).trans l) hx u hy v (of δ)ᵀ fun r j => by simpa [← b, ← b'] using congrArg (Int.cast : ℤ → ℚ) (hδ j r))

theorem exists_action (m : U.Meets c t x) (f : c.IsFixed) : ∃ ρ, x.Over ρ ∧ HasAction U ρ ∧
    (∃ K : Matrix (Fin n) (Fin n) Zhat, K.map N.residue = U.datum.cell ∧ ∀ (p : ℕ) [Fact p.Prime], p ≠ c.leg → Linear ρ ((K.map Zhat.subtype).map (ev p))) ∧
    (U.datum.tors = ⊥ → ∃ K : Matrix (Fin n) (Fin n) Zhat, K.map N.residue = U.datum.cell ∧ Linear ρ (K.map Zhat.subtype)) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · have h : U.IsSharp c := ⟨m.patch, s⟩
    obtain ⟨Γ, k, zero⟩ := covers_of_image (g := .mkOfDetNeZero _ h.det_ne_zero) (h.meets_iff_atoms.1 ⟨x, m⟩).2 fun i => f.int_mem_group _ s ⟨_, i⟩
    obtain ⟨ρ, lin, st⟩ := k.exists_action
    have v : x.Over ρ := m.eq_mk s ▸ lin.over
    exact ⟨ρ, v, ⟨⟨x, m.mem, v⟩, st, pure_of_mem m.patch⟩, k.exists_cols.imp fun K r => ⟨r.1, fun p _ z => k.linear_ev lin st r.2 _ fun y l =>
      ev_eq_zero c.leg_prime z (c.isLocal_of_mem_group _ s m.time (zero y l) rfl)⟩, k.exists_linear lin st⟩
  obtain ⟨b, k⟩ := Chart.exists_isBlurred m.patch s
  obtain ⟨mem, γ, rfl, e⟩ := (Chart.meets_iff_blurred k).1 m
  obtain ⟨ρ₀, h⟩ := f.exists_isLinear k
  obtain ⟨ρ, conj⟩ := exists_conj ρ₀ (.map (Int.castRingHom ℚ) γ)⁻¹
  replace conj (a) := (SemiconjBy.units_inv_symm_left_iff.1 (conj a).symm).eq.symm
  have cast (R : Type) [CommRing R] [Algebra ℚ R] : (GeneralLinearGroup.map (Int.castRingHom ℚ) γ).1.map (algebraMap ℚ R) = γ.1.map Int.cast := by ext; simp
  obtain ⟨i, hi⟩ := b.primitive
  obtain ⟨l, hl⟩ : ∃ l : GL (Fin n) Zhat, l.1 = b.gf * γ.1.map Int.cast := ⟨⟨b.gf, i, mul_eq_one_comm.1 hi, hi⟩ * .map (Int.castRingHom _) γ, rfl⟩
  have map {S : Type} [CommRing S] (f : Zhat →+* S) : l.1.map f = b.gf.map f * γ.1.map Int.cast := by rw [hl, Matrix.map_mul]; congr 1; ext; simp
  have lin : Linear ρ (l.1.map Zhat.subtype) := by
    rw [map, ← cast, ← linear_conj conj]
    refine fun a => ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, show (Pi.single j 1 : Fin n → 𝔸f) = ratToFinite (Pi.single j 1) by ext; simp [Pi.single_apply]]
    exact .trans (congrArg _ (funext fun i => (RingHom.map_mulVec (algebraMap ℚ 𝔸f) (ρ₀ a) _ i).symm)) (h.fin_eq a _)
  rw [← map] at e
  have v : ((b.flow (t / c.z)).coords.act γ).Over ρ := by
    refine ⟨by have := (linear_conj conj (K := b.g)).1 h.g_mul; rwa [cast] at this, c.place, fun a => ⟨fun u => ?_, ?_⟩⟩
    · have := on_conj ℝ conj a
      rw [cast] at this
      simp only [Coord.q_act, quad_conj, BallForms.coords_q, BlurredBall.flow, BallForms.flow, quad_smul]
      rw [mulVec_mulVec, ofInt, ← this, ← mulVec_mulVec, ← quad_conj, FieldAction.on_eq, h.q_eq, quad_smul, mul_left_comm]
    · simp only [Coord.q'_act, BallForms.coords_q', BlurredBall.flow, BallForms.flow, Matrix.mul_smul, Matrix.smul_mul, h.q'_eq]
      exact smul_comm ..
  refine ⟨ρ, v, ⟨⟨_, mem, v⟩, by rw [e]; exact lin.stable, pure_of_mem m.patch⟩, ⟨l.1, by rw [e], fun p _ _ a => ?_⟩, fun _ => ⟨l.1, by rw [e], lin⟩⟩
  rw [← map_multIn n (ev p), ← Matrix.map_mul, ← lin a, Matrix.map_mul]
  congr 1; ext; simp [FieldAction.on_eq]

end
end Grand.Tube.OverField

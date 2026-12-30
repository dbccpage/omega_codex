import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology
section
variable {p : ℕ} [Fact p.Prime]
theorem isUnit_natCast_padicInt_of_not_dvd {m : ℕ} (h : ¬ p ∣ m) : IsUnit (m : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun c => h (Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd (p := p) m).1 (by simpa using c)))))
theorem v4_z {x : ℤ_[p]} (h : ∀ i : ℕ, (p : ℤ_[p]) ^ i ∣ x) : x = 0 :=
  PadicInt.ext_of_toZModPow.1 fun n => by
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h n
theorem v4_c1 {Q : Type} (T Z : Submodule ℤ_[p] (Q → ℤ_[p])) (γ : Q → Q) (st : ∀ E ∈ T, E ∘ γ ∈ T)
    (h1 : ∀ E ∈ T, ∃ z ∈ Z, ∃ t ∈ T, E ∘ γ - E = z + (p : ℤ_[p]) • t) (h2 : ∀ z ∈ Z, z ∘ γ = z)
    (h3 : ∀ j : ℕ, ∃ m, ¬ p ∣ m ∧ ∀ E ∈ T, ∀ d, (p : ℤ_[p]) ^ j ∣ E (γ^[m] d) - E d) {E : Q → ℤ_[p]} (hE : E ∈ T) : E ∘ γ = E := by
  have cl : ∀ m : ℕ, ∀ E ∈ T, ∃ t ∈ T, E ∘ γ^[m] - E = (m : ℤ_[p]) • (E ∘ γ - E) + (p : ℤ_[p]) • (t ∘ γ - t) := fun m => by
    induction m with
    | zero => exact fun E _ => ⟨0, T.zero_mem, by ext d; simp⟩
    | succ m ih =>
      intro E hE
      obtain ⟨t1, ht1, e1⟩ := ih _ (st E hE)
      obtain ⟨z, hz, t0, ht0, e0⟩ := h1 E hE
      refine ⟨(m : ℤ_[p]) • t0 + t1, T.add_mem (T.smul_mem _ ht0) ht1, funext fun d => ?_⟩
      have a1 := congrFun e1 d
      have a2 := congrFun e0 (γ d)
      have a3 := congrFun e0 d
      have a4 := congrFun (h2 z hz) d
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Function.iterate_succ, Nat.cast_succ] at a1 a2 a3 a4 ⊢
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      linear_combination a1 + (m : ℤ_[p]) * (a2 - a3 + a4)
  have dv : ∀ i : ℕ, ∀ E ∈ T, ∀ d, (p : ℤ_[p]) ^ i ∣ E (γ d) - E d := fun i => by
    induction i with
    | zero => exact fun _ _ _ => by simp
    | succ i ih =>
      intro E hE d
      obtain ⟨m, pm, hm⟩ := h3 (i + 1)
      obtain ⟨t, ht, e⟩ := cl m E hE
      have a := congrFun e d
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at a
      have b : (p : ℤ_[p]) ^ (i + 1) ∣ (m : ℤ_[p]) * (E (γ d) - E d) := by
        rw [show (m : ℤ_[p]) * (E (γ d) - E d) = (E (γ^[m] d) - E d) - (p : ℤ_[p]) * (t (γ d) - t d) by rw [a]; ring]
        exact dvd_sub (hm E hE d) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih t ht d))
      exact ((isUnit_natCast_padicInt_of_not_dvd pm).dvd_mul_left).1 b
  exact funext fun d => sub_eq_zero.1 (v4_z fun i => dv i E hE d)
theorem v4_lift {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] (D : Subgroup P) (cD : IsClosed (D : Set P)) (W : OpenNormalSubgroup P) (i : ¬ p ∣ W.toSubgroup.index)
    {d : P} (hd : d ∈ D) : ∃ d' ∈ D, d' ∈ B.ProPQuotientKernel p (⊤ : Subgroup P) ∧ d⁻¹ * d' ∈ W.toSubgroup := by
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  have N0 : W.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => d ^ p ^ (W.toSubgroup.index.totient * k)) atTop)
  have cl : ∀ S : Set P, IsClosed S → (∀ᶠ k : ℕ in atTop, d ^ p ^ (W.toSubgroup.index.totient * k) ∈ S) → z ∈ S := fun S c h => isClosed_iff_clusterPt.1 c z (hz.mono (le_principal_iff.2 (mem_map.2 h)))
  refine ⟨z, cl D cD (Eventually.of_forall fun k => D.pow_mem hd _), Subgroup.mem_map.2 ⟨⟨z, Subgroup.mem_top z⟩, Subgroup.mem_sInf.2 fun O hO => ?_, rfl⟩,
    cl {y | d⁻¹ * y ∈ W.toSubgroup} (W.toOpenSubgroup.isClosed.preimage (continuous_const.mul continuous_id)) (Eventually.of_forall fun k => QuotientGroup.eq.1 ?_)⟩
  · obtain ⟨oO, nO, e, he⟩ := hO
    refine cl {y | (⟨y, Subgroup.mem_top y⟩ : (⊤ : Subgroup P)) ∈ O} ((O.isClosed_of_isOpen oO).preimage (Continuous.subtype_mk continuous_id _)) (eventually_atTop.2 ⟨e, fun k hk => ?_⟩)
    obtain ⟨c, hc⟩ := pow_dvd_pow p (hk.trans (Nat.le_mul_of_pos_left k (Nat.totient_pos.2 (Nat.pos_of_ne_zero N0))))
    show (⟨d ^ p ^ (W.toSubgroup.index.totient * k), _⟩ : (⊤ : Subgroup P)) ∈ O
    have : (⟨d ^ p ^ (W.toSubgroup.index.totient * k), Subgroup.mem_top _⟩ : (⊤ : Subgroup P)) = ((⟨d, Subgroup.mem_top d⟩ : (⊤ : Subgroup P)) ^ O.index) ^ c := Subtype.ext (by
      rw [he, ← pow_mul, ← hc]; rfl)
    rw [this]
    exact O.pow_mem (O.pow_index_mem _) c
  · have o : (d : P ⧸ W.toSubgroup) ^ W.toSubgroup.index = 1 := by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact W.toSubgroup.pow_index_mem d
    have m : p ^ (W.toSubgroup.index.totient * k) % W.toSubgroup.index = 1 % W.toSubgroup.index := by
      have := (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 i)).pow k
      rwa [← pow_mul, one_pow] at this
    rw [QuotientGroup.mk_pow, pow_eq_pow_mod _ o, m, ← pow_eq_pow_mod _ o, pow_one]
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

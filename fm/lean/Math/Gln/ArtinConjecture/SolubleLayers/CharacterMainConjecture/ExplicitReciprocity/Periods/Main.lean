import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.TeichmullerLift
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.LogarithmLimit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open PadicHodge
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ ν X Y : Type} [Fintype ι] [Fintype κ] [Fintype ν] {z : P.Roots p}

namespace ReciprocityPeriods

variable (z) in
theorem mu_spec : ∃ y : Fl p, (IsTilt y fun n => (z.ζ n : ℂ_[p])) ∧ Rec.mu z = aD p (tm y) - 1 :=
  ⟨_, Classical.epsilon_spec (exists_isTilt (r := fun n => (z.ζ n : ℂ_[p])) (fun n => by
    rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, P.Roots.ζ, P.Roots.ζ, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul,
      nsmul_eq_mul, pow_succ, ← div_div, mul_div_cancel₀ _ (NeZero.ne _)]) (by simp [P.Roots.ζ, (z.ker 1).2])),
    by rw [Rec.mu, map_sub, map_one, ainfToDeRham_eq_aD]⟩

variable (z) in
theorem mu_assoc : Associated (Rec.mu z) (G.xiBdRPlus p) := by
  obtain ⟨y, h, e⟩ := mu_spec z
  simp only [isTilt_iff, PadicComplex.coe_eq] at h
  have a : (rt 1 y ^ p).untilt = 1 := Subtype.ext (by rw [tiltRoot_succ_pow, h]; simp [P.Roots.ζ, (z.ker 1).2])
  have b : ((rt 1 y).untilt : ℂ_[p]) ≠ 1 := by
    rw [h, Ne, map_eq_one_iff _ (RingHom.injective _), P.Roots.ζ, Units.val_eq_one, z.ker]
    simpa using (Fact.out : p.Prime).one_lt
  have m := tm_sub_one_mul_xt (rt 1 y)
  rw [tiltRoot_succ_pow, tiltRoot_zero] at m
  rw [e, ← (aD p).map_one, ← map_sub, ← m, map_mul]
  refine (associated_unit_mul_left _ _ ?_).trans ((associated_xt_xi a fun e => b (by rw [e]; rfl)).map (aD p))
  rwa [G.D_unit, map_sub, map_sub, G.thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, map_one, map_one, sub_ne_zero]

theorem indep (d : Emb p K → ℂ_[p]) (h : ∀ a, Algebra.trace ℚ_[p] K a = 1 → ∑ τ, d τ * τ a = 0) : ∀ τ, d τ = 0 := by
  refine Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap ℚ_[p] K ℂ_[p]) d ?_
  have h : ∀ a, Algebra.trace ℚ_[p] K a = 1 → (∑ τ, d τ • τ.toLinearMap) a = 0 := by simpa using h
  generalize ∑ τ, d τ • τ.toLinearMap = L at h
  obtain ⟨b, hb⟩ := Algebra.trace_surjective ℚ_[p] K 1
  ext a
  simpa [h b hb] using h (a + (1 - Algebra.trace ℚ_[p] K a) • b) (by simp [hb])

end ReciprocityPeriods

namespace Disc
variable {D : Disc p ι X} {f g : X → ℂ_[p]} {x : X} {c c' : ℂ_[p]}

theorem isPeriod_iff : D.IsPeriod z (CompletedUnramifiedField p K) f x c ↔
    ∃ (g : D.holIn (CompletedUnramifiedField p K)) (b : BdRPlus p), g.1 = f ∧ thD p b = c ∧ D.lift K x g = Rec.mu z * b :=
  ⟨fun ⟨h, _, b, l, e, t⟩ => ⟨⟨f, h⟩, b, rfl, ReciprocityPeriods.hasTheta_iff.1 t, l.eq ▸ e⟩,
    fun ⟨g, b, h, t, e⟩ => h ▸ ⟨g.2, _, b, isLift_lift, e, ReciprocityPeriods.hasTheta_iff.2 t⟩⟩

variable (K D) in
theorem existsUnique_isLift (x : X) : ∃! ev, D.IsLift (CompletedUnramifiedField p K) x ev := ⟨_, isLift_lift, fun _ h => h.eq⟩
variable (z) in
theorem existsUnique_isPeriod (hf : f ∈ D.holIn (CompletedUnramifiedField p K)) (h : f x = 0) : ∃! c, D.IsPeriod z (CompletedUnramifiedField p K) f x c := by
  obtain ⟨b, e⟩ := (ReciprocityPeriods.mu_assoc z).dvd.trans ((G.thetaBdR_eq_zero_iff_xi_dvd _).1 ((theta_lift_eq (x := x) ⟨f, hf⟩).trans h))
  refine ⟨_, isPeriod_iff.2 ⟨⟨f, hf⟩, b, rfl, rfl, e⟩, fun c h => ?_⟩
  obtain ⟨f, b', rfl, rfl, e'⟩ := isPeriod_iff.1 h
  rw [mul_left_cancel₀ ((ReciprocityPeriods.mu_assoc z).ne_zero_iff.2 G.xB_ne_zero) (e.symm.trans e')]
theorem IsPeriod.eq_zero (h : D.IsPeriod z (CompletedUnramifiedField p K) f x c) : f x = 0 := by
  obtain ⟨f, b, rfl, rfl, e⟩ := isPeriod_iff.1 h
  rw [← theta_lift_eq, G.thetaBdR_eq_zero_iff_xi_dvd, e]; exact (ReciprocityPeriods.mu_assoc z).symm.dvd.mul_right _
theorem IsPeriod.unique (h : D.IsPeriod z (CompletedUnramifiedField p K) f x c) (h' : D.IsPeriod z (CompletedUnramifiedField p K) f x c') : c = c' :=
  (existsUnique_isPeriod z h.1 h.eq_zero).unique h h'
theorem IsPeriod.add (h : D.IsPeriod z (CompletedUnramifiedField p K) f x c) (h' : D.IsPeriod z (CompletedUnramifiedField p K) g x c') :
    D.IsPeriod z (CompletedUnramifiedField p K) (f + g) x (c + c') := by
  obtain ⟨f, b, rfl, rfl, e⟩ := isPeriod_iff.1 h
  obtain ⟨g, b', rfl, rfl, e'⟩ := isPeriod_iff.1 h'
  exact isPeriod_iff.2 ⟨f + g, b + b', rfl, map_add .., by rw [map_add, e, e', mul_add]⟩
theorem IsPeriod.sum {σ : Type} (s : Finset σ) {f : σ → X → ℂ_[p]} {c : σ → ℂ_[p]} (h : ∀ i, D.IsPeriod z (CompletedUnramifiedField p K) (f i) x (c i)) :
    D.IsPeriod z (CompletedUnramifiedField p K) (∑ i ∈ s, f i) x (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact isPeriod_iff.2 ⟨0, 0, rfl, map_zero _, by rw [map_zero, mul_zero]⟩
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h a).add ih
theorem IsPeriod.mul (h : D.IsPeriod z (CompletedUnramifiedField p K) f x c) (hg : g ∈ D.holIn (CompletedUnramifiedField p K)) :
    D.IsPeriod z (CompletedUnramifiedField p K) (g * f) x (g x * c) := by
  obtain ⟨f, b, rfl, rfl, e⟩ := isPeriod_iff.1 h
  exact isPeriod_iff.2 ⟨⟨g, hg⟩ * f, D.lift K x ⟨g, hg⟩ * b, rfl, by rw [map_mul, theta_lift_eq], by rw [map_mul, e, mul_left_comm]⟩
theorem IsPeriod.comp {E : Disc p κ Y} {φ : Y → X} {y : Y} (h : D.IsPeriod z (CompletedUnramifiedField p K) f (φ y) c) (hφ : E.IsMor D (CompletedUnramifiedIntegers p K) φ) :
    E.IsPeriod z (CompletedUnramifiedField p K) (f ∘ φ) y c := by
  obtain ⟨f, b, rfl, rfl, e⟩ := isPeriod_iff.1 h
  exact isPeriod_iff.2 ⟨(hφ.mono inf_le_left).hom f, b, rfl, rfl, by rw [lift_comp, e]⟩

open Filter in open scoped Nat ReciprocityPeriods in
theorem IsPeriod.isPeriod_plog (h : D.IsPeriod z (CompletedUnramifiedField p K) (f - 1) x c) (hf : f ∈ D.int) : D.IsPeriod z (CompletedUnramifiedField p K) (fun y => P.padicLogarithm (f y)) x c := by
  have f1 : f x = 1 := sub_eq_zero.1 h.eq_zero
  have fW : f ∈ D.holIn (CompletedUnramifiedField p K) := by simpa using add_mem h.1 (one_mem _)
  have H (n : ℕ) : D.IsPeriod z (CompletedUnramifiedField p K) (fun y => (f y ^ (n !) - 1) / n !) x c := by
    convert (h.mul (sum_mem (t := .range n !) fun i _ => pow_mem fW i)).mul (const_mem (inv_mem_Wf (natCast_mem _ n !))) using 1
    · rw [geom_sum_mul]; ext y; simp [div_eq_inv_mul]
    · simp [f1, n.factorial_ne_zero]
  have u : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ y, D.rad y ≤ ρ → ‖P.padicLogarithm (f y) - (f y ^ (n !) - 1) / (n ! : ℂ_[p])‖ ≤ ε := fun ρ l ε e => by
    obtain ⟨B, l, b⟩ := exists_bound_lt (sub_mem hf (one_mem _)) (x₀ := x) (by simp [f1]) l
    exact (Metric.tendstoUniformlyOn_iff.1 (ReciprocityPeriods.tendstoUniformlyOn_padicLog (p := p) l) ε e).mono fun n h y hy => by
      rw [← dist_eq_norm]; exact (h _ (b y hy)).le
  have m : (fun y => P.padicLogarithm (f y)) ∈ D.holIn (CompletedUnramifiedField p K) := Approx.mem fun ρ l ε e => let ⟨n, h⟩ := (u ρ l ε e).exists; ⟨_, (H n).1, h⟩
  choose g b eg eb e using fun n => isPeriod_iff.1 (H n)
  have t := (lift_cont (x := x)).tendsto (g := g) (f := ⟨_, m⟩) fun ε e => (u _ (D.rad_lt x) ε e).mono fun n h y hy => by
    rw [eg, norm_sub_rev]; exact h y hy
  have d : G.xiBdRPlus p ^ 2 ∣ _ := (ReciprocityPeriods.isClosed_dvd 2).mem_of_tendsto (t.sub_const (Rec.mu z * b 0)) (.of_forall fun n => by
    rw [Set.mem_setOf_eq, e, ← mul_sub, sq]
    exact mul_dvd_mul (ReciprocityPeriods.mu_assoc z).symm.dvd (by rw [← G.thetaBdR_eq_zero_iff_xi_dvd, map_sub, eb, eb, sub_self]))
  rw [sq, ← ((ReciprocityPeriods.mu_assoc z).mul_right _).dvd_iff_dvd_left] at d
  obtain ⟨d, hd⟩ := d
  exact isPeriod_iff.2 ⟨⟨_, m⟩, b 0 + G.xiBdRPlus p * d, rfl, by rw [map_add, map_mul, G.thetaBdR_xi, zero_mul, add_zero, eb], by linear_combination hd⟩
end Disc

theorem Cover.per_of_ne (G : Cover p K ι) {v : G.X} {τ : Emb p K} (h : G.q τ v ≠ 0) : G.per z v τ = G.q τ v := if_neg h

variable (z) in
theorem Cover.isPeriod_per (G : Cover p K ι) {v : G.X} {τ : Emb p K} (h : G.q τ v = 0) :
    G.D.IsPeriod z (CompletedUnramifiedField p K) (G.q τ) v (G.per z v τ) := by
  rw [Cover.per, if_pos h]; exact Classical.epsilon_spec (Disc.existsUnique_isPeriod z (G.q_mem τ) h).exists

theorem Cover.per_comp (G : Cover p K ι) (G' : Cover p K κ) {D : Disc p ν X} {φ : X → G.X} {ψ : X → G'.X} {g : X → ℂ_[p]} {τ : Emb p K}
    (hφ : D.IsMor G.D (CompletedUnramifiedIntegers p K) φ) (hg : g ∈ D.holIn (CompletedUnramifiedField p K)) (hψ : D.IsMor G'.D (CompletedUnramifiedIntegers p K) ψ) (e : ∀ x, G.q τ (φ x) = g x * G'.q τ (ψ x))
    {x : X} (h : g x ≠ 0) : G.per z (φ x) τ = g x * G'.per z (ψ x) τ := by
  by_cases q : G'.q τ (ψ x) = 0
  · refine ((G.isPeriod_per z (v := φ x) (τ := τ) (by rw [e, q, mul_zero])).comp hφ).unique ?_
    rw [show G.q τ ∘ φ = g * G'.q τ ∘ ψ from funext e]
    exact ((G'.isPeriod_per z q).comp hψ).mul hg
  · rw [G'.per_of_ne q, G.per_of_ne (by rw [e]; exact mul_ne_zero h q), e]

variable (z) in
theorem Cover.per_smul (G : Cover p K ι) {a : K} (ha : a ≠ 0) (v : G.X) (τ : Emb p K) :
    G.per z (a • v) τ = τ a * G.per z v τ := by
  exact G.per_comp G (G.smul_mor a) (Disc.const_mem (LF.emb_mem_Wf τ a)) Disc.isMor_id (G.q_smul τ a) (x := v) ((map_ne_zero τ).2 ha)

variable (z) in
theorem Mul.per_map {G₁ : Cover p K ι} {G₂ : Cover p K κ} {G : Cover p K ν} (m : Mul G₁ G₂ G) {x : G₁.X} {y : G₂.X}
    {τ : Emb p K} (h : G₁.q τ x ≠ 0 ∨ G₂.q τ y ≠ 0) : G.per z (m.map x y) τ = G₁.per z x τ * G₂.per z y τ := by
  obtain h | h := h
  · rw [G₁.per_of_ne h]
    exact G.per_comp G₂ m.mor (Disc.isMor_fst.comp_mem (G₁.q_mem τ)) Disc.isMor_snd (fun _ => m.q_map τ _ _) (x := (x, y)) h
  · rw [G₂.per_of_ne h, mul_comm]
    exact G.per_comp G₁ m.mor (Disc.isMor_snd.comp_mem (G₂.q_mem τ)) Disc.isMor_fst (fun _ => (m.q_map τ _ _).trans (mul_comm _ _)) (x := (x, y)) h

theorem Cover.IsMult.per {G : Cover p K ι} {w c} (h : G.IsMult w c) {v : G.X} (hv : ∀ a : K, w (a • v) = psi z a)
    (τ : Emb p K) : G.per z v τ = (c τ)⁻¹ := by
  have H (a : K) (ha : Algebra.trace ℚ_[p] K a = 1) : G.D.IsPeriod z (CompletedUnramifiedField p K) (∑ τ, (fun _ => c τ * τ a) * G.q τ) v 1 := by
    have m (a : K) := (G.smul_mor a).comp_mem h.mem
    obtain ⟨y, hy, e⟩ := ReciprocityPeriods.mu_spec z
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let f (n : ℕ) : G.D.holIn (CompletedUnramifiedField p K) := ⟨_, Disc.holIn_mono inf_le_left (m ((1 / (p : ℚ_[p]) ^ n) • a))⟩
    have t := Disc.lift_teich (x := v) f y (fun n => Subtype.ext <| funext fun x => by
      change w (_ • x) ^ p = w (_ • x)
      rw [← AddChar.map_nsmul_eq_pow, ← smul_assoc, ← smul_assoc, nsmul_eq_mul, pow_succ, ← div_div, mul_div_cancel₀ _ (NeZero.ne _)])
      (by simpa only [f, Function.comp_apply, hv, psi, map_smul, ha, smul_eq_mul, mul_one, P.Roots.ζ] using hy)
    convert Disc.IsPeriod.isPeriod_plog (f := (f 0).1) (z := z) (x := v) (Disc.isPeriod_iff.2 ⟨f 0 - 1, 1, rfl, map_one _, by rw [map_sub, t, e, map_one, mul_one]⟩)
      (Disc.holIn_mono inf_le_right (m _)) using 1
    ext x; simp [f, h.log, G.q_smul, mul_assoc]
  have q0 (τ) : G.q τ v = 0 := (mul_eq_zero.1 (ReciprocityPeriods.indep (fun τ => c τ * G.q τ v) (fun a ha => by
    simpa [mul_right_comm] using (H a ha).eq_zero) τ)).resolve_left (h.c_ne τ)
  refine eq_inv_of_mul_eq_one_right (sub_eq_zero.1 (ReciprocityPeriods.indep (fun τ => c τ * G.per z v τ - 1) (fun a ha => ?_) τ))
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, ← trace_eq_sum_embeddings, ha, map_one, sub_eq_zero, mul_right_comm _ (G.per z v _)]
  exact (Disc.IsPeriod.sum _ fun τ => (G.isPeriod_per z (q0 τ)).mul (Disc.const_mem (mul_mem (h.c_mem τ) (LF.emb_mem_Wf τ a)))).unique (H a ha)

end ArtinSoluble.C.Rec

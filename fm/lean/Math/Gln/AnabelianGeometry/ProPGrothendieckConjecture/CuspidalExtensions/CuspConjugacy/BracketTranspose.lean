import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspConjugacy.InvariantPairing

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)

def k2_D {j k : ℕ} (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))) : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
  φ.comap ⟨fun t => Fin.snoc t 1, continuous_id.finSnoc continuous_const⟩ - φ.comap ⟨fun t => Fin.cons 1 t, continuous_const.finCons continuous_id⟩

theorem k2_c1 (t : ℤ_[p]) : A.c t ∈ Λ.H 1 := by rw [Λ.one]; exact map_lastCusp_eq_one A t

theorem exists_conj_mul_cusp_inv_mem_filtration_succ (cl : TupleFunctionalLemma) (h1 : Λ.J1) (h2 : Λ.J2) (j : ℕ) (w : P) (h : w * (A.c 1)⁻¹ ∈ Λ.H (j + 2))
    (hk : ∀ k (φ : LocallyConstant (Fin (j + 2) → F) _), (∀ t, φ (Fin.snoc t 1) = φ (Fin.cons 1 t)) → Λ.pr (j + 2) (w * (A.c 1)⁻¹) k φ = 0) :
    ∃ f ∈ A.N, f * w * f⁻¹ * (A.c 1)⁻¹ ∈ Λ.H (j + 3) := by
  have ho := Λ.ms _ _ h
  obtain ⟨m, m1, m2⟩ := functionalsExtendToMeasures_holds p (Fin (j + 1) → F) Unit (fun k ψ r => ∃ φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k)),
      (∀ t, ψ () t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) ∧ r = Λ.pr (j + 2) (w * (A.c 1)⁻¹) k φ)
    (by rintro k _ ⟨φ, a, rfl⟩; exact hk k φ fun t => sub_eq_zero.1 (a t).symm)
    (by
      rintro k ψ ψ' _ _ ⟨φ, a, rfl⟩ ⟨φ', a', rfl⟩
      exact ⟨φ + φ', fun t => by simp only [Pi.add_apply, LocallyConstant.add_apply, a, a']; ring, (ho.1 _ _ _).symm⟩)
    (by
      rintro k k' θ ψ ψ' _ ⟨φ, a, rfl⟩ b
      exact ⟨φ.map θ, fun t => by simp [a, b], (ho.2 k k' θ _ _ fun _ => rfl).symm⟩)
  let m0 : TestFunctionFunctional p (Fin (j + 1) → F) := fun k ψ => m () k (ψ - LocallyConstant.const _ (ψ 1))
  have z0 : IsPadicMeasure₂ m0 := ⟨fun k φ ψ => Eq.trans (congrArg (m () k) (by ext t; change φ t + ψ t - (φ 1 + ψ 1) = φ t - φ 1 + (ψ t - ψ 1); ring)) ((m1 ()).1 k _ _),
    fun k k' θ φ ψ h => (m1 ()).2 k k' θ _ _ fun t => by change ψ t - ψ 1 = θ (φ t - φ 1); simp [h]⟩
  have e0 : ∀ k (φ : LocallyConstant _ (ZMod (p ^ k))) (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))),
      (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) → Λ.pr (j + 2) (w * (A.c 1)⁻¹) k φ = m0 k ψ := fun k φ ψ a => by
    have := m2 k (fun _ => ψ) _ ⟨φ, a, rfl⟩
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    have e : (Fin.snoc (1 : Fin (j + 1) → F) 1 : Fin (j + 2) → F) = Fin.cons 1 1 := by
      have e1 : (Fin.snoc (1 : Fin (j + 1) → F) 1 : Fin (j + 2) → F) = 1 := funext fun i => Fin.lastCases (by simp) (by simp) i
      rw [e1]; exact funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [← this]
    refine congrArg (m () k) ?_
    ext t; change _ = ψ t - ψ 1; simp [a 1, e]
  have pm := (cl p F j m0 _ ⟨z0, fun k r => by simpa [m0] using (m1 ()).1 k 0 0⟩ e0).1 ((h1 _ _ ho).2 ⟨_, h, rfl⟩)
  obtain ⟨f, hf, e⟩ := (h1 j m0 z0).1 pm
  have fN := inv_mem (k2_N Λ _ hf)
  refine ⟨f⁻¹, fN, ?_⟩
  have h3 := (Λ.no _).conj_mem _ h f⁻¹
  have h4 : f⁻¹ * A.c 1 * f⁻¹⁻¹ * (A.c 1)⁻¹ ∈ Λ.H (j + 2) := by
    convert inv_mem (Λ.comm _ _ (map_lastCusp_eq_one A 1) _ (inv_mem hf)) using 1; group
  rw [show f⁻¹ * w * f⁻¹⁻¹ * (A.c 1)⁻¹ = f⁻¹ * (w * (A.c 1)⁻¹) * f⁻¹⁻¹ * (f⁻¹ * A.c 1 * f⁻¹⁻¹ * (A.c 1)⁻¹) by group]
  refine (Λ.ker _ _ (mul_mem h3 h4)).2 fun k φ => ?_
  rw [Λ.mul _ _ _ _ h3 _ h4, filtration_pr_conj₂ Λ _ k φ φ _ _ h fun t => by rw [show A.φ f⁻¹ = 1 from fN]; simp, h2 j _ (inv_mem hf) 1 k φ (k2_D φ) fun _ => rfl,
    filtration_pr_inv₂ Λ _ _ _ _ hf, e, e0 k φ (k2_D φ) fun _ => rfl]
  simp

theorem k2_kap (cl : TupleFunctionalLemma) (h2 : Λ.J2) (j : ℕ) (u : ℤ_[p]ˣ) (κ : P) (hκ : κ ∈ A.N) (h : κ * A.c u * κ⁻¹ * (A.c u)⁻¹ ∈ Λ.H (j + 2))
    (k) (φ : LocallyConstant (Fin (j + 2) → F) _) (hφ : ∀ t, φ (Fin.snoc t 1) = φ (Fin.cons 1 t)) : Λ.pr (j + 2) (κ * A.c u * κ⁻¹ * (A.c u)⁻¹) k φ = 0 := by
  rw [← Λ.one] at hκ
  obtain ⟨a, ha⟩ := Mz_exists_total_mass (Λ.ms _ _ hκ)
  have e : κ * A.c u * κ⁻¹ * (A.c u)⁻¹ = κ * A.c (-a) * A.c u * (κ * A.c (-a))⁻¹ * (A.c u)⁻¹ := by
    rw [mul_assoc κ (A.c (-a)), ← lastCusp_add, add_comm, lastCusp_add]; group
  have h0 := mul_mem hκ (k2_c1 Λ (-a))
  have m0 : ∀ l, κ * A.c (-a) ∈ Λ.H (l + 1) → M0 (Λ.pr (l + 1) (κ * A.c (-a))) := fun l hl => ⟨Λ.ms _ _ hl, by
    cases l with
    | zero => intro k r; rw [Λ.mul _ _ _ _ hκ _ (k2_c1 Λ _), ha, Λ.pt]; simp
    | succ l =>
      obtain ⟨b, hb⟩ := Mz_exists_total_mass (Λ.ms _ _ hl)
      have : b * ((l + 2).factorial : ℤ_[p]) = 0 := padicInt_eq_zero_of_toZModPow _ fun k => by
        rw [map_mul, map_natCast, ← hb]
        exact Λ.lie l _ hl k (fun _ => 1) _ (IsLocallyConstant.const _) fun t => by simp
      intro k r
      rw [hb, (mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_zero, zero_mul]⟩
  rw [e] at h ⊢
  generalize κ * A.c (-a) = x at h h0 m0
  have hl : ∀ l, l ≤ j → x ∈ Λ.H (l + 1) := fun l => by
    induction l with
    | zero => exact fun _ => h0
    | succ l ih =>
      intro hj
      have h1 := ih (by omega)
      refine (Λ.ker _ _ h1).2 ((cl p F l _ (fun _ _ => 0) (m0 l h1) fun k φ ψ hψ => k2_can u ?_).2 fun _ _ => rfl)
      rw [← h2 l x h1 u k φ ψ hψ, (Λ.ker _ _ (filtration_antitone₂ Λ (by omega) h)).1 (filtration_antitone₂ Λ (by omega) h), mul_zero]
  rw [h2 j x (hl j le_rfl) u k φ (LocallyConstant.const _ 0) fun t => by simp [hφ], (m0 j (hl j le_rfl)).2, mul_zero]

theorem leadingMeasure_eq_zero_of_snoc_eq_cons (cl : TupleFunctionalLemma) (h2 : Λ.J2) (S : ProPSurfaceGroup p g n F) (z : Multiplicative ℤ_[p] →ₜ* P) (β : lastCuspAutGroup A) (hu : ¬ IsOfFinOrder β.1.2.2)
    (κ : P) (hκ : κ ∈ A.N) (e3 : β.1.1 (z (ofAdd 1)) = κ * z (ofAdd (β.1.2.2 : ℤ_[p])) * κ⁻¹)
    (j : ℕ) (h : z (ofAdd 1) * (A.c 1)⁻¹ ∈ Λ.H (j + 2)) (k) (φ : LocallyConstant (Fin (j + 2) → F) _) (hφ : ∀ t, φ (Fin.snoc t 1) = φ (Fin.cons 1 t)) :
    Λ.pr (j + 2) (z (ofAdd 1) * (A.c 1)⁻¹) k φ = 0 := by
  obtain ⟨s1, s2⟩ := Λ.en _ _ _ (En_lastCuspAutGroup A β) _ _ h
  set u := β.1.2.2
  obtain ⟨t1, t2⟩ := k2_ht Λ _ z (A.T.c (Fin.last n)) h u
  change _ * (A.c u)⁻¹ ∈ _ at t1
  have e4 : β.1.1.toMonoidHom (z (ofAdd 1) * (A.c 1)⁻¹) = κ * (z (ofAdd (u : ℤ_[p])) * (A.c u)⁻¹) * κ⁻¹ * (κ * A.c u * κ⁻¹ * (A.c u)⁻¹) := by
    change β.1.1 _ = _
    rw [map_mul, map_inv, β.2.2.2.1 1, e3, mul_one]; simp only [u]; group
  have t3 := (Λ.no _).conj_mem _ t1 κ
  have k1 : κ * A.c u * κ⁻¹ * (A.c u)⁻¹ ∈ Λ.H (j + 2) := by
    rw [e4] at s1; exact (Subgroup.mul_mem_cancel_left _ t3).1 s1
  have hτ : Continuous fun t : Fin (j + 2) → F => β.1.2.1 ∘ t := continuous_pi fun i => (continuous_lastCuspAutGroup_induced A β).comp (continuous_apply i)
  refine measure_eq_zero_of_scaledPullback_invariant (fun s t => ∃ r : Fin (j + 1) → F, s = Fin.snoc r 1 ∧ t = Fin.cons 1 r) _ _ (u ^ (j + 1)) (Λ.ms _ _ h) hτ (fun H => hu (H.of_pow (by simp))) ?_
    (fun k φ => by simpa using k2_per S 1 _ (continuous_lastCuspAutGroup_induced A β) φ) (fun k φ ψ h1 => k2_tw (Λ.ms _ _ h) _ hτ u _ k φ ψ ?_) k φ (by rintro _ _ ⟨r, rfl, rfl⟩; exact hφ r)
  · rintro _ _ ⟨r, rfl, rfl⟩
    exact ⟨β.1.2.1 ∘ r, by rw [Fin.comp_snoc, map_one], by rw [Fin.comp_cons, map_one]⟩
  · rw [← s2 k φ (gsT _ _ hτ φ) fun _ => rfl, e4, Λ.mul _ _ _ _ t3 _ k1, k2_kap Λ cl h2 j u κ hκ k1 k φ fun t => h1 _ _ ⟨_, rfl, rfl⟩,
      filtration_pr_conj₂ Λ _ k φ φ _ _ t1 fun t => by simp [show A.φ κ = 1 from hκ], add_zero]
    exact (t2 k φ fun t => by rw [show A.φ (A.T.c (Fin.last n) (ofAdd 1)) = 1 from map_lastCusp_eq_one A 1, one_smul]).symm

theorem k2_new1 (lx : SurfaceGroupPairLemma) (w d : P) (hw : A.φ w = 1) (hd : A.φ d = 1) (ea : PowersAgreeOnCharacters p A.φ.toMonoidHom w d) : w * d⁻¹ ∈ Λ.H 2 := by
  have h0 : w * d⁻¹ ∈ A.N := mul_mem hw (inv_mem hd)
  refine (Λ.ker 1 _ (Λ.one ▸ h0)).2 fun k ψ => ?_
  obtain ⟨T, ⟨U, u0, u1, u2⟩, -, t2⟩ := lx p g n P F A Λ k ψ
  obtain ⟨l, l1, l2⟩ := t2 _ u0
  have hd : d ^ 1 ∈ U.comap A.φ.toMonoidHom := by change A.φ _ ∈ U; rw [pow_one, hd]; exact one_mem _
  have hw : w ^ 1 ∈ U.comap A.φ.toMonoidHom := by change A.φ _ ∈ U; rw [pow_one, hw]; exact one_mem _
  have := l2 (⟨_, hw⟩ * ⟨_, hd⟩⁻¹) (show w ^ 1 * (d ^ 1)⁻¹ ∈ A.N by simpa using h0)
  rw [map_mul, map_inv, ea _ k l 1 hw hd u1 u2 l1, mul_inv_cancel] at this
  have : Λ.pr 1 (w ^ 1 * (d ^ 1)⁻¹) k ψ = 0 := this.symm
  simpa using this

theorem mem_kernel_of_conj_aut_oneParameter_eq (z : Multiplicative ℤ_[p] →ₜ* P) (β : lastCuspAutGroup A) (q : P) (e3 : q * β.1.1 (z (ofAdd 1)) * q⁻¹ = z (ofAdd (β.1.2.2 : ℤ_[p])))
    (h : z (ofAdd 1) * (A.c 1)⁻¹ ∈ Λ.H 2) : q ∈ A.N := by
  obtain ⟨s1, -⟩ := Λ.en _ _ _ (En_lastCuspAutGroup A β) _ _ h
  set u := β.1.2.2
  obtain ⟨t1, -⟩ := k2_ht Λ _ z (A.T.c (Fin.last n)) h u
  change _ * (A.c u)⁻¹ ∈ _ at t1
  change β.1.1 _ ∈ _ at s1
  rw [map_mul, map_inv, β.2.2.2.1 1, mul_one] at s1
  have h3 : q * A.c u * q⁻¹ * (A.c u)⁻¹ ∈ Λ.H 2 := by
    rw [← e3] at t1
    convert mul_mem (inv_mem ((Λ.no 2).conj_mem _ s1 q)) t1 using 1; simp only [u]; group
  by_contra hq
  obtain ⟨U, hU, h1, h2⟩ := exists_isClopen_of_totally_separated (show A.φ q ≠ 1 from hq)
  let φ : LocallyConstant (Fin 1 → F) (ZMod (p ^ 1)) := (LocallyConstant.indicator (LocallyConstant.const F 1) hU).comap ⟨fun t => t 0, continuous_apply 0⟩
  have c1 := k2_c1 Λ u
  have := (Λ.ker 1 _ (Λ.anti 1 h3)).1 h3 1 φ
  rw [Λ.mul _ _ _ _ ((Λ.no 1).conj_mem _ c1 q) _ (inv_mem c1), filtration_pr_inv₂ Λ _ _ _ _ c1,
    filtration_pr_conj₂ Λ _ 1 φ (gsT 1 (A.φ q • ·) (continuous_const_smul _) φ) _ _ c1 fun _ => rfl, Λ.pt, Λ.pt, add_neg_eq_zero] at this
  have := k2_can u this
  rw [scaledTestFunction_apply, map_one, one_mul, show φ 1 = 0 from LocallyConstant.indicator_of_notMem _ hU h2,
    show φ (A.φ q • 1) = 1 from LocallyConstant.indicator_of_mem _ hU (by simpa using h1)] at this
  have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  exact one_ne_zero ‹(1 : ZMod (p ^ 1)) = 0›
end ProPGrothendieck.CuspidalExtension

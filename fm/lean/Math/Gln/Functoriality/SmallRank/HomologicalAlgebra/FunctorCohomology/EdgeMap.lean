import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs

open Function
universe u u'
namespace PerfectRingCohomology
noncomputable section
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {σ : R →+* R'}
def Kill (c : R) (N : Type*) [AddCommGroup N] [Module R N] : Prop := ∀ x : N, c • x = 0
section
variable {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']
def InjUp (c : R) (f : N →ₛₗ[σ] N') : Prop := ∀ y, f y = 0 → c • y = 0
def SurjUp (c : R) (f : N →ₛₗ[σ] N') : Prop := ∀ z, ∃ y, f y = σ c • z
theorem InjUp.mono {c c' : R} {f : N →ₛₗ[σ] N'} (h : InjUp c f) (e : c ∣ c') : InjUp c' f := by
  obtain ⟨a, rfl⟩ := e
  intro y hy; rw [mul_comm, mul_smul, h y hy, smul_zero]
theorem SurjUp.mono {c c' : R} {f : N →ₛₗ[σ] N'} (h : SurjUp c f) (e : c ∣ c') : SurjUp c' f := by
  obtain ⟨a, rfl⟩ := e
  intro z; obtain ⟨y, hy⟩ := h z
  exact ⟨a • y, by rw [f.map_smulₛₗ, hy, smul_smul, map_mul, mul_comm]⟩
theorem IsoUpS.mono {c c' : R} {f : N →ₛₗ[σ] N'} (h : IsoUpS c f) (e : c ∣ c') : IsoUpS c' f :=
  ⟨InjUp.mono h.1 e, SurjUp.mono h.2 e⟩
theorem Kill.mono {c c' : R} (h : Kill c N) (e : c ∣ c') : Kill c' N := by
  obtain ⟨a, rfl⟩ := e
  intro y; rw [mul_comm, mul_smul, h y, smul_zero]
end
namespace Couple
variable {K : Couple.{u} R} {K' : Couple.{u'} R'} {c : R}
theorem Hom.injUp_of_double_filtration (φ : Hom σ K K') (q : ℕ) : ∀ a,
    (∀ q' a', q' ≤ q → q' + a' = q + a → InjUp c (φ.f q' a')) →
    (∀ q' a', q' < q → q' + a' + 1 = q + a → SurjUp c (φ.f q' a')) →
    InjUp (c ^ (2 * q + 1)) (φ.e q a) := by
  induction q with
  | zero =>
    intro a h _ x hx
    apply K.inj
    rw [map_smul, map_zero, pow_one]
    exact h 0 a le_rfl rfl _ (by rw [φ.hr, hx, map_zero])
  | succ q ih =>
    intro a h h' x hx
    obtain ⟨y, hy⟩ := (K.exD q a (c • x)).1 (by
      rw [map_smul]; exact h _ a le_rfl rfl _ (by rw [φ.hr, hx, map_zero]))
    obtain ⟨w', hw'⟩ := (K'.exS q a (φ.e _ _ y)).1 (by
      rw [← φ.hδ, hy, map_smulₛₗ, hx, smul_zero])
    obtain ⟨w, hw⟩ := h' q a (by omega) (by omega) w'
    have := ih (a + 1) (fun q' a' e e' => h q' a' (by omega) (by omega))
      (fun q' a' e e' => h' q' a' (by omega) (by omega)) (c • y - K.s _ _ w) (by
        rw [map_sub, map_smulₛₗ, φ.hs, hw, map_smul, hw', sub_self])
    have := congrArg (K.δ q a) this
    rw [map_smul, map_sub, (K.exS q a).apply_apply_eq_zero, sub_zero, map_smul, hy, map_zero,
      smul_smul, smul_smul] at this
    rw [← this]; congr 1; ring
theorem Hom.surjUp_of_double_filtration (φ : Hom σ K K') (q : ℕ) : ∀ a,
    (∀ q' a', q' ≤ q → q' + a' = q + a → SurjUp c (φ.f q' a')) →
    (∀ q' a', q' ≤ q → q' + a' = q + a + 1 → 0 < a' → InjUp c (φ.f q' a')) →
    SurjUp (c ^ ((q + 1) * (q + 2))) (φ.e q a) := by
  have key : ∀ q a, SurjUp c (φ.f q a) → InjUp (c ^ (2 * q + 1)) (φ.e q (a + 1)) → ∀ z, ∃ x,
      K'.r q a (φ.e q a x - σ (c ^ (2 * q + 2)) • z) = 0 := by
    intro q a h h' z
    obtain ⟨y, hy⟩ := h (K'.r q a z)
    obtain ⟨x, hx⟩ := (K.exA q a (c ^ (2 * q + 1) • y)).1 (by
      rw [map_smul]
      exact h' _ (by rw [φ.hs, hy, map_smul, (K'.exA q a).apply_apply_eq_zero, smul_zero]))
    exact ⟨x, by rw [map_sub, ← φ.hr, hx, map_smulₛₗ, hy, map_smul, smul_smul, ← map_mul,
      ← pow_succ, sub_self]⟩
  induction q with
  | zero =>
    intro a h h' z
    obtain ⟨x, hx⟩ := key 0 a (h _ _ le_rfl rfl) (φ.injUp_of_double_filtration 0 _
      (fun q' a' e e' => h' q' a' e e' (by omega)) fun q' a' e => by omega) z
    exact ⟨x, sub_eq_zero.1 (K'.inj _ (hx.trans (map_zero _).symm))⟩
  | succ q ih =>
    intro a h h' z
    obtain ⟨x, hx⟩ := key (q + 1) a (h _ _ le_rfl rfl) (φ.injUp_of_double_filtration _ _
      (fun q' a' e e' => h' q' a' e e' (by omega)) fun q' a' e e' => h q' a' e.le (by omega)) z
    obtain ⟨w', hw'⟩ := (K'.exD q a _).1 hx
    obtain ⟨w, hw⟩ := ih (a + 1) (fun q' a' e e' => h q' a' (by omega) (by omega))
      (fun q' a' e e' => h' q' a' (by omega) (by omega)) w'
    refine ⟨c ^ ((q + 1) * (q + 2)) • x - K.δ _ _ w, ?_⟩
    rw [map_sub, φ.hδ, hw, map_smulₛₗ, map_smul, hw', smul_sub, sub_sub_cancel, smul_smul, ← map_mul]
    congr 2; ring
theorem Hom.fl (φ : Hom σ K K') (h : ∀ q a, IsoUpS c (φ.f q a)) (q a : ℕ) :
    IsoUpS (c ^ ((q + 1) * (q + 2))) (φ.e q a) :=
  ⟨(φ.injUp_of_double_filtration q a (fun _ _ _ _ => (h _ _).1) fun _ _ _ _ => (h _ _).2).mono
    (pow_dvd_pow _ (by nlinarith)),
    φ.surjUp_of_double_filtration q a (fun _ _ _ _ => (h _ _).2) fun _ _ _ _ _ => (h _ _).1⟩
theorem Hom.bijective_abutment_of_bijective (φ : Hom σ K K') (h : ∀ q a, Bijective (φ.f q a)) (q a : ℕ) :
    Bijective (φ.e q a) := by
  have := φ.fl (c := 1) (fun q a => (isoUpS_one _).2 (h q a)) q a
  rwa [one_pow, isoUpS_one] at this
variable (K)
theorem D_surj (a : ℕ) : ∀ q n (e : q + a = n), (∀ q' a', q < q' → q' + a' = n → Kill c (K.A q' a')) →
    SurjUp (c ^ a) (K.D a q n e) := by
  induction a with
  | zero => rintro q _ rfl _ z; exact ⟨z, by simp [D]⟩
  | succ a ih =>
    intro q n e h z
    obtain ⟨y, hy⟩ := ih (q + 1) n (by omega) (fun q' a' e => h q' a' (by omega)) z
    obtain ⟨x, hx⟩ := (K.exD q a (c • y)).1 (by rw [map_smul]; exact h _ _ (by omega) (by omega) _)
    refine ⟨x, ?_⟩
    change K.D a _ _ _ (K.δ _ _ x) = _
    rw [hx, map_smul, hy, smul_smul, pow_succ']; rfl
theorem D_ker (a : ℕ) : ∀ q n (e : q + a = n),
    (∀ q' a', q < q' → q' + a' + 1 = n → Kill c (K.A q' a')) →
    ∀ x, K.D a q n e x = 0 → c ^ (a - 1) • x ∈ K.B q a := by
  induction a with
  | zero => rintro q _ rfl _ x hx; rw [show x = 0 from hx, smul_zero]; exact zero_mem _
  | succ a ih =>
    intro q n e h x hx
    have := ih (q + 1) n (by omega) (fun q' a' e => h q' a' (by omega)) _ hx
    refine (K.exS q a _).1 ?_
    rw [map_smul]
    cases a with
    | zero => exact this
    | succ a =>
      obtain ⟨y, hy⟩ := this
      have e := congrArg (K.s _ _) (h (q + 1) a (by omega) (by omega) y)
      rw [map_smul, hy, map_zero, smul_smul, ← pow_succ'] at e
      exact e
theorem r_B {q a : ℕ} {x : K.E q a} (h : x ∈ K.B q a) : K.r q a x ∈ (K.row q).B a := by
  cases a with
  | zero => rw [show x = 0 from h, map_zero]; exact zero_mem _
  | succ a => obtain ⟨y, rfl⟩ := h; exact ⟨y, rfl⟩
theorem edge_crit {q a n : ℕ} (e : q + a = n)
    (h : ∀ q' a', q < q' → q' + a' + 1 = n → Kill c (K.A q' a')) (c' : R) (x : K.E q a)
    (hx : c' • K.D a q n e x = 0) : (c ^ (a - 1) * c') • K.r q a x ∈ (K.row q).B a := by
  have := K.r_B (K.D_ker a q n e h (c' • x) (by rw [map_smul, hx]))
  rwa [map_smul, map_smul, smul_smul] at this
theorem edge_iso (h : ∀ q a, Kill c (K.A (q + 1) a)) (a : ℕ) : IsoUp (c ^ a) (K.edge a) := by
  have h' : ∀ q a, 0 < q → Kill c (K.A q a) := fun q a e => by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'; exact h q a
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨z, rfl⟩ := (K.row 0).cl_surj a y
    obtain ⟨x, rfl⟩ := (K.cyc a).surjective z
    have := K.edge_crit (zero_add a) (fun q' a' e _ => h' q' a' e) 1 x
      (by rw [one_smul]; exact (K.edge_cl a x).symm.trans hy)
    rw [← map_smul, Cx.cl_eq_zero]
    obtain ⟨b, hb⟩ := pow_dvd_pow c (Nat.sub_le a 1)
    rw [hb, mul_comm, mul_smul, ← mul_one (c ^ (a - 1))]
    exact Submodule.smul_mem _ b this
  · obtain ⟨x, hx⟩ := K.D_surj a 0 a (zero_add a) (fun q' a' e _ => h' q' a' e) z
    exact ⟨_, (K.edge_cl a x).trans hx⟩
theorem edge_bij (h : ∀ q a (x : K.A (q + 1) a), x = 0) (a : ℕ) : Bijective (K.edge a) := by
  have := K.edge_iso (c := 1) (fun q a x => by rw [h q a x, smul_zero]) a
  rwa [one_pow, ← isoUpS_iff, isoUpS_one] at this
abbrev Q (q a : ℕ) : Type u := K.E q a ⧸ K.B q a
def quotientToSecondPage (q a : ℕ) : K.Q q a →ₗ[R] (K.row q).H a :=
  Submodule.mapQ _ _ (K.rz q a) fun _ h => K.r_B h
def δQ (q a : ℕ) : K.Q q (a + 1) →ₗ[R] K.Q (q + 1) a :=
  Submodule.liftQ _ ((K.B _ _).mkQ ∘ₗ K.δ q a) (by
    rintro _ ⟨y, rfl⟩
    change (K.B _ _).mkQ (K.δ _ _ (K.s _ _ y)) = 0
    rw [(K.exS q a).apply_apply_eq_zero, map_zero])
theorem B_of_r {q a : ℕ} {x : K.E q a} (h : K.r q a x ∈ (K.row q).B a) :
    ∃ y ∈ K.B q a, K.r q a (x - y) = 0 := by
  cases a with
  | zero => exact ⟨0, zero_mem _, by rw [sub_zero]; exact h⟩
  | succ a => obtain ⟨y, hy⟩ := h; exact ⟨_, ⟨y, rfl⟩, by rw [map_sub, ← hy]; exact sub_self _⟩
theorem rQ_zero_injective (a : ℕ) : Injective (K.quotientToSecondPage 0 a) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, hy, e⟩ := K.B_of_r (((K.row 0).cl_eq_zero (K.rz 0 a x)).1 hx)
  rw [sub_eq_zero.1 (K.inj a (e.trans (map_zero _).symm))]
  exact (Submodule.Quotient.mk_eq_zero _).2 hy
theorem exQ (q a : ℕ) : Exact (K.δQ q a) (K.quotientToSecondPage (q + 1) a) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := K.B_of_r (((K.row _).cl_eq_zero (K.rz _ a x)).1 hx)
    obtain ⟨w, hw⟩ := (K.exD q a _).1 e
    refine ⟨(K.B _ _).mkQ w, ?_⟩
    change (K.B _ _).mkQ (K.δ _ _ w) = _
    rw [hw, map_sub, (Submodule.Quotient.mk_eq_zero _).2 hy |> (show (K.B _ _).mkQ y = 0 from ·),
      sub_zero]
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    rw [← hw]
    refine ((K.row _).cl_eq_zero (K.rz _ a (K.δ _ _ w))).2 ?_
    change K.r _ _ (K.δ _ _ w) ∈ _
    rw [(K.exD q a).apply_apply_eq_zero]; exact zero_mem _
theorem ssQ (S : Serre.{u} R) (q : ℕ) : ∀ a,
    (∀ b a', b ≤ q → b + a' = q + a → S.P ((K.row b).H a')) → S.P (K.Q q a) := by
  induction q with
  | zero =>
    intro a h
    exact S.ext (0 : PUnit.{u + 1} →ₗ[R] _) (K.quotientToSecondPage 0 a)
      ((LinearMap.exact_zero_iff_injective _ _).2 (K.rQ_zero_injective a)) (S.zero _ inferInstance)
      (h _ _ le_rfl rfl)
  | succ q ih =>
    intro a h
    exact S.ext _ _ (K.exQ q a) (ih _ fun b a' e e' => h b a' (by omega) (by omega))
      (h _ _ le_rfl rfl)
theorem ss (S : Serre.{u} R) (q : ℕ) (h : ∀ b a, b + a = q → S.P ((K.row b).H a)) :
    S.P (K.E q 0) :=
  S.ext (0 : PUnit.{u + 1} →ₗ[R] _) (K.B q 0).mkQ ((LinearMap.exact_zero_iff_injective _ _).2
    (LinearMap.ker_eq_bot.1 (Submodule.ker_mkQ _))) (S.zero _ inferInstance)
    (K.ssQ S q 0 fun b a _ e => h b a e)
theorem kill_quotient_of_kill_row (q : ℕ) : ∀ a, (∀ b a', b ≤ q → b + a' = q + a → Kill c ((K.row b).H a')) →
    Kill (c ^ (q + 1)) (K.Q q a) := by
  induction q with
  | zero => intro a h x; apply K.rQ_zero_injective; rw [map_smul, map_zero, zero_add, pow_one]; exact h _ _ le_rfl rfl _
  | succ q ih =>
    intro a h x
    obtain ⟨w, hw⟩ := (K.exQ q a (c • x)).1 (by rw [map_smul]; exact h _ _ le_rfl rfl _)
    rw [pow_succ, mul_smul, ← hw, ← map_smul, ih _ (fun b a' e e' => h b a' (by omega) (by omega)),
      map_zero]
theorem kill_abutment_of_kill_row (q : ℕ) (h : ∀ b a, b + a = q → Kill c ((K.row b).H a)) :
    Kill (c ^ (q + 1)) (K.E q 0) := fun x =>
  (Submodule.Quotient.mk_eq_zero (K.B q 0)).1 (K.kill_quotient_of_kill_row q 0 (fun b a _ e => h b a e) ((K.B q 0).mkQ x))
theorem lift_cyc (q a : ℕ) (h : ∀ b a', b ≤ q → b + a' = q + a + 2 → Kill c ((K.row b).H a'))
    (z : (K.row (q + 1)).Z a) : ∃ x, K.r (q + 1) a x = c ^ (q + 1) • (show K.A (q + 1) a from z.1) := by
  obtain ⟨w, hw⟩ := (K.exD q (a + 1) (K.s _ _ z.1)).1 z.2
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero (K.B q (a + 2))).1
    (K.kill_quotient_of_kill_row q (a + 2) h ((K.B _ _).mkQ w))
  refine (K.exA _ _ _).1 ?_
  rw [map_smul, ← hw, ← map_smul]
  exact (congrArg (K.δ _ _) hy).symm.trans ((K.exS _ _).apply_apply_eq_zero _)
end Couple
end
end PerfectRingCohomology

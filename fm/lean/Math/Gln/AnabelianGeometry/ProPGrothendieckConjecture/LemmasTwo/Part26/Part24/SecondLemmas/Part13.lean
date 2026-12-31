import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem o3_th {K : Type} [CommMonoid K] {θ ζ : K} {m : ℕ} (h : θ ^ p ^ (m + 1) = 1) (hζ : θ ^ p ^ m = ζ) (e : ℤ_[p]) : θ ^ ((p : ℤ_[p]) ^ m * e).appr (m + 1) = ζ ^ e.appr 1 := by
  rw [g2_ap h (a := p ^ m * e.appr 1) (by
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (by simpa using g2_as e 1)), pow_mul, hζ]
theorem exists_primitiveRoot_pow_prime_pow_eq {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (m : ℕ) : ∃ θ : Qb p, θ ^ p ^ m = ζ ∧ IsPrimitiveRoot θ (p ^ (m + 1)) := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq ζ (pow_pos hp.1.pos m)
  have h1 : θ ^ p ^ (m + 1) = 1 := by rw [pow_succ, pow_mul, hθ, z.1]
  obtain ⟨k, km, hk⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one h1)
  rcases Nat.lt_or_ge k (m + 1) with lt | ge
  · exact absurd (hθ.symm.trans (orderOf_dvd_iff_pow_eq_one.1 (hk ▸ pow_dvd_pow p (Nat.lt_succ_iff.1 lt)))) (z.ne_one hp.1.one_lt)
  · exact ⟨θ, hθ, by rw [← le_antisymm km ge, ← hk]; exact IsPrimitiveRoot.orderOf θ⟩
theorem smodEq_maximalIdeal_pow_iff_pow_dvd_sub (m : ℕ) (x y : ℤ_[p]) : x ≡ y [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ m • ⊤ : Submodule ℤ_[p] ℤ_[p])] ↔ (p : ℤ_[p]) ^ m ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem exists_padicInt_limit_of_pow_dvd_sub_succ (f : ℕ → ℤ_[p]) (h : ∀ m, (p : ℤ_[p]) ^ m ∣ f (m + 1) - f m) : ∃ L, ∀ m, (p : ℤ_[p]) ^ m ∣ L - f m := by
  have mono : ∀ m n, m ≤ n → (p : ℤ_[p]) ^ m ∣ f m - f n := fun m n le => Nat.le_induction (by simp) (fun n hn ih => by
    have := dvd_sub ih ((pow_dvd_pow _ hn).trans (h n))
    rwa [sub_sub_sub_cancel_right] at this) n le
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p]) (f := f) (fun {m n} le => (smodEq_maximalIdeal_pow_iff_pow_dvd_sub m _ _).2 (mono m n le))
  exact ⟨L, fun m => by have := (smodEq_maximalIdeal_pow_iff_pow_dvd_sub m _ _).1 (hL m); rwa [← dvd_neg, neg_sub] at this⟩
theorem o3_z0 {x : ℤ_[p]} (h : ∀ m, (p : ℤ_[p]) ^ m ∣ x) : x = 0 :=
  IsHausdorff.haus (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p]) x fun n => (smodEq_maximalIdeal_pow_iff_pow_dvd_sub n x 0).2 (by simpa using h n)
theorem o3_lim {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (u : ∀ α β, ∃! E : Q → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) (Es : ℕ → Q → ℤ_[p]) (hE : ∀ m, Es m ∈ HomClassModule p)
    (h : ∀ m d, (p : ℤ_[p]) ^ m ∣ Es (m + 1) d - Es m d) : ∃ Z ∈ HomClassModule p, ∀ m d, (p : ℤ_[p]) ^ m ∣ Z d - Es m d := by
  choose L hL using fun x : Q => exists_padicInt_limit_of_pow_dvd_sub_succ (fun m => Es m x) fun m => h m x
  obtain ⟨Z, ⟨hZ, za, zb⟩, -⟩ := u (L ∘ a) (L ∘ b)
  refine ⟨Z, hZ, fun m d => ?_⟩
  choose α hα using fun j => hL (a j) m
  choose β hβ using fun j => hL (b j) m
  obtain ⟨F, ⟨hF, fa, fb⟩, -⟩ := u α β
  have e : Z = Es m + (p : ℤ_[p]) ^ m • F := (u (L ∘ a) (L ∘ b)).unique ⟨hZ, za, zb⟩ ⟨(HomClassModule p).add_mem (hE m) ((HomClassModule p).smul_mem _ hF), funext fun j => by
      show Es m (a j) + (p : ℤ_[p]) ^ m * F (a j) = L (a j)
      rw [show F (a j) = α j from congrFun fa j, ← hα j]; ring, funext fun j => by
      show Es m (b j) + (p : ℤ_[p]) ^ m * F (b j) = L (b j)
      rw [show F (b j) = β j from congrFun fb j, ← hβ j]; ring⟩
  rw [e]
  exact ⟨F d, by show Es m d + (p : ℤ_[p]) ^ m * F d - Es m d = _; ring⟩
variable {X : Fr p} {H : Subgroup X.P} {s : X.P} (hs : s ∈ Subgroup.normalizer (H : Set X.P)) {ζ : Qb p}
theorem o3_up (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (oH : IsOpen (H : Set X.P)) (z : IsPrimitiveRoot ζ p) {g : ℕ} {a b : Fin g → H} (sf : IsProPSurfaceGroup p a b) (u : ∀ α β, ∃! E : H → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β)
    {l : ℕ} (hl : l.Prime) (lp : l ≠ p) (sl : s ^ l ∈ H) {k : Type} [Field k] {Y : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {r : X.T.KK → Y.F} {K : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k Y.F} {γ : Y.F ≃ₐ[k] Y.F} (Q : lineReductionProperty X H s l Y d r K γ)
    (sp : CurvesPositiveChar.TraceZeroRegularForms K γ l ⊆ Submodule.span k {m | ∃ f, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l f ∧ m = r (X.D f / f)}) {E : H → ℤ_[p]} (hE : E ∈ HomClassModule p) (hN : (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E = 0) (m : ℕ)
    (hI : ∀ d : H, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ^ m ∣ E d) :
    ∃ w ∈ HomClassModule p, (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) w = 0 ∧ ∀ d : H, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ^ (m + 1) ∣ E d - (p : ℤ_[p]) ^ m * w d := by
  obtain ⟨θ, hζ, hθ⟩ := exists_primitiveRoot_pow_prime_pow_eq z m
  obtain ⟨y, y0, kr⟩ := exists_kummer_root_of_mem_homClassModule oH hθ hE
  obtain ⟨-, -, -, -, sur, -⟩ := km p X ⟨H, oH⟩ _ rfl
  have ζ0 : ∀ n : ℕ, ζ ^ n ≠ 0 := fun n => pow_ne_zero _ (z.ne_zero hp.1.ne_zero)
  have yL : y ^ p ^ (m + 1) ∈ fx (Qb p) X.T.af H := (tower_mem_fixedField_iff X.T _ _).2 fun d hd => by
    rw [map_pow, kr ⟨d, hd⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, hθ.1, one_pow, one_smul]
  obtain ⟨zz, nz, iz⟩ := Q.2.2.2 sp m y (((ly p X ⟨H, oH⟩ (p ^ (m + 1)) _ (pow_ne_zero _ hp.1.ne_zero) rfl).2.2.2.1 _).2 ⟨pow_ne_zero _ y0, yL, y, rfl⟩) (o3_n0 hs hθ.1 kr hN) (fun δ hδ => by
    obtain ⟨d, dH, hd⟩ := sur δ
    obtain ⟨e, he⟩ := hI ⟨d, dH⟩ fun a h => by rw [← hd]; exact hδ a h
    rw [hd, map_pow, kr ⟨d, dH⟩, he, o3_th hθ.1 hζ, smul_pow, ← pow_mul, mul_comm, pow_mul, z.1, one_pow, one_smul])
  have z0 : zz ≠ 0 := fun q => nz.1.1 (by rw [q, zero_pow hp.1.ne_zero])
  obtain ⟨w, hw, Nw, kw⟩ := o3_b2 hs oH z sf u hl lp sl z0 nz
  refine ⟨w, hw, Nw, fun d hd => ?_⟩
  have fx' : X.T.af d (y / zz) = y / zz := iz (AlgEquiv.ofRingEquiv (f := X.T.af d.1) fun a => (tower_mem_fixedField_iff X.T _ _).1 a.2 d d.2) hd
  rw [map_div₀, kr, kw, div_eq_div_iff (smul_ne_zero (ζ0 _) z0) z0, smul_mul_assoc, mul_smul_comm] at fx'
  have eq : θ ^ (E d).appr (m + 1) = ζ ^ (w d).appr 1 := smul_left_injective (Qb p) (mul_ne_zero y0 z0) fx'
  have hm : θ ^ (E d).appr (m + 1) = θ ^ (E d - (p : ℤ_[p]) ^ m * w d).appr (m + 1) * θ ^ ((p : ℤ_[p]) ^ m * w d).appr (m + 1) := by
    have := (g2c hθ.1).map_mul (ofAdd (E d - (p : ℤ_[p]) ^ m * w d)) (ofAdd ((p : ℤ_[p]) ^ m * w d))
    rw [← ofAdd_add, sub_add_cancel] at this
    exact this
  rw [eq, o3_th hθ.1 hζ] at hm
  exact (g2_c1 hθ _).1 ((mul_eq_right₀ (ζ0 _)).1 hm.symm)
theorem o3_lift (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (oH : IsOpen (H : Set X.P)) (z : IsPrimitiveRoot ζ p) {g : ℕ} {a b : Fin g → H} (sf : IsProPSurfaceGroup p a b) (u : ∀ α β, ∃! E : H → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β)
    {l : ℕ} (hl : l.Prime) (lp : l ≠ p) (sl : s ^ l ∈ H) {k : Type} [Field k] {Y : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {r : X.T.KK → Y.F} {K : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k Y.F} {γ : Y.F ≃ₐ[k] Y.F} (Q : lineReductionProperty X H s l Y d r K γ)
    (sp : CurvesPositiveChar.TraceZeroRegularForms K γ l ⊆ Submodule.span k {m | ∃ f, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l f ∧ m = r (X.D f / f)}) {E : H → ℤ_[p]} (hE : E ∈ HomClassModule p) (hN : (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E = 0)
    (hI : ∀ d : H, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ∣ E d) :
    ∃ Z ∈ HomClassModule p, (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) Z = 0 ∧ (∀ d : H, d.1 ∈ X.TowerInertiaSet X.v → Z d = 0) ∧ ∀ d, (p : ℤ_[p]) ∣ Z d - E d := by
  let R : ℕ → (H → ℤ_[p]) → Prop := fun m E' => E' ∈ HomClassModule p ∧ (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E' = 0 ∧ ∀ d : H, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ^ (m + 1) ∣ E' d
  have step : ∀ m E', R m E' → ∃ E'', R (m + 1) E'' ∧ ∀ d, (p : ℤ_[p]) ^ (m + 1) ∣ E'' d - E' d := fun m E' ⟨x1, x2, x3⟩ => by
    obtain ⟨w, hw, Nw, q⟩ := o3_up hs km ly oH z sf u hl lp sl Q sp x1 x2 (m + 1) x3
    exact ⟨E' - (p : ℤ_[p]) ^ (m + 1) • w, ⟨(HomClassModule p).sub_mem x1 ((HomClassModule p).smul_mem _ hw), by rw [map_sub, map_smul, x2, Nw, smul_zero, sub_zero], fun d hd => q d hd⟩, fun d => ⟨-w d, by
      show E' d - (p : ℤ_[p]) ^ (m + 1) * w d - E' d = _
      ring⟩⟩
  let F : (m : ℕ) → {E' // R m E'} := fun m => Nat.rec ⟨E, hE, hN, by simpa using hI⟩ (fun m x => ⟨(step m x.1 x.2).choose, (step m x.1 x.2).choose_spec.1⟩) m
  have Fs : ∀ m d, (p : ℤ_[p]) ^ (m + 1) ∣ (F (m + 1)).1 d - (F m).1 d := fun m => (step m (F m).1 (F m).2).choose_spec.2
  obtain ⟨Z, hZ, zl⟩ := o3_lim u (fun m => (F m).1) (fun m => (F m).2.1) fun m d => (pow_dvd_pow _ (Nat.le_succ m)).trans (Fs m d)
  refine ⟨Z, hZ, funext fun d => o3_z0 fun m => ?_, fun d hd => o3_z0 fun m => ?_, fun d => ?_⟩
  · have e0 : ∑ j ∈ Finset.range l, (F m).1 ((conjugationOnSubgroup hs ^ j : MulAut H) d) = 0 := by rw [← o3_ev, (F m).2.2.1]; rfl
    rw [o3_ev, ← sub_zero (∑ j ∈ Finset.range l, Z _), ← e0, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => zl m _
  · have := dvd_add (zl m d) ((pow_dvd_pow _ (Nat.le_succ m)).trans ((F m).2.2.2 d hd))
    rwa [sub_add_cancel] at this
  · have := dvd_add (zl 1 d) (show (p : ℤ_[p]) ^ 1 ∣ (F 1).1 d - E d from Fs 0 d)
    rwa [sub_add_sub_cancel, pow_one] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

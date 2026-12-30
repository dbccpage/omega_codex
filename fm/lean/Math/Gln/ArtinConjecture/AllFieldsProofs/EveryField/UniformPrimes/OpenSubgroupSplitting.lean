import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem OpenSubgroupSplitting.split {G : Type} [Group G] {K H L : Subgroup G} (hH : H ≤ K)
    (hn : ∀ h ∈ K, ∀ u ∈ L, h * u * h⁻¹ ∈ L) (hsup : H ⊔ L = K) :
    ∀ x ∈ K, ∃ w ∈ H, ∃ l ∈ L, x = w * l := by
  intro x hx
  rw [← hsup] at hx
  have key : ∀ x ∈ H ⊔ L, ∃ w ∈ H, ∃ l ∈ L, x = w * l := by
    intro x hx
    rw [Subgroup.sup_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨x, hx, 1, L.one_mem, (mul_one x).symm⟩
      · exact ⟨1, H.one_mem, x, hx, (one_mul x).symm⟩
    | one => exact ⟨1, H.one_mem, 1, L.one_mem, (mul_one 1).symm⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨w, hw, l, hl, rfl⟩ := ihx
      obtain ⟨w', hw', l', hl', rfl⟩ := ihy
      refine ⟨w * w', H.mul_mem hw hw', w'⁻¹ * l * w'⁻¹⁻¹ * l', L.mul_mem ?_ hl', by group⟩
      exact hn _ (K.inv_mem (hH hw')) _ hl
    | inv x _ ihx =>
      obtain ⟨w, hw, l, hl, rfl⟩ := ihx
      refine ⟨w⁻¹, H.inv_mem hw, w * l⁻¹ * w⁻¹, hn _ (hH hw) _ (L.inv_mem hl), by group⟩
  exact key x hx

theorem OpenSubgroupSplitting.pair_one {G M : Type} [Group G] [AddCommGroup M] (ρ' : Representation ℤ G M) (y : G → M)
    (hc : ∀ u v, y (u * v) = y u + ρ' u (y v)) : y 1 = 0 ∧ ρ' 1 = 1 := by
  refine ⟨?_, map_one _⟩
  have := hc 1 1
  rw [one_mul, map_one, Module.End.one_apply] at this
  exact (add_eq_left.1 this.symm)

theorem OpenSubgroupSplitting.pair_mul {G M : Type} [Group G] [AddCommGroup M] (ρ' : Representation ℤ G M) (y : G → M)
    (hc : ∀ u v, y (u * v) = y u + ρ' u (y v)) {u v : G} (hu : y u = 0 ∧ ρ' u = 1) (hv : y v = 0 ∧ ρ' v = 1) :
    y (u * v) = 0 ∧ ρ' (u * v) = 1 := by
  refine ⟨?_, by rw [map_mul, hu.2, hv.2, mul_one]⟩
  rw [hc, hu.1, hv.1, map_zero, add_zero]

theorem OpenSubgroupSplitting.pair_inv {G M : Type} [Group G] [AddCommGroup M] (ρ' : Representation ℤ G M) (y : G → M)
    (hc : ∀ u v, y (u * v) = y u + ρ' u (y v)) {u : G} (hu : y u = 0 ∧ ρ' u = 1) :
    y u⁻¹ = 0 ∧ ρ' u⁻¹ = 1 := by
  have h1 := (OpenSubgroupSplitting.pair_one ρ' y hc).1
  refine ⟨?_, ?_⟩
  · have := hc u⁻¹ u
    rw [inv_mul_cancel, h1, hu.1, map_zero, add_zero] at this
    exact this.symm
  · calc ρ' u⁻¹ = ρ' u⁻¹ * ρ' u := by rw [hu.2, mul_one]
      _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem OpenSubgroupSplitting.pair_pow {G M : Type} [Group G] [AddCommGroup M] (ρ' : Representation ℤ G M) (y : G → M)
    (hc : ∀ u v, y (u * v) = y u + ρ' u (y v)) {u : G} (hu : y u = 0 ∧ ρ' u = 1) (m : ℕ) :
    y (u ^ m) = 0 ∧ ρ' (u ^ m) = 1 := by
  induction m with
  | zero => simpa using OpenSubgroupSplitting.pair_one ρ' y hc
  | succ m ih => rw [pow_succ]; exact OpenSubgroupSplitting.pair_mul ρ' y hc ih hu

theorem OpenSubgroupSplitting.pair_conj {G M : Type} [Group G] [AddCommGroup M] (ρ' : Representation ℤ G M) (y : G → M)
    (hc : ∀ u v, y (u * v) = y u + ρ' u (y v)) (h : G) {u : G} (hu : y u = 0 ∧ ρ' u = 1) :
    y (h * u * h⁻¹) = 0 ∧ ρ' (h * u * h⁻¹) = 1 := by
  have h1 := (OpenSubgroupSplitting.pair_one ρ' y hc).1
  refine ⟨?_, by rw [map_mul, map_mul, hu.2, mul_one, ← map_mul, mul_inv_cancel, map_one]⟩
  have e1 := hc (h * u) h⁻¹
  have e2 := hc h u
  have e3 := hc h h⁻¹
  rw [mul_inv_cancel, h1] at e3
  rw [e2, hu.1, map_zero, add_zero, map_mul, Module.End.mul_apply, hu.2, Module.End.one_apply, ← e3] at e1
  exact e1

theorem OpenSubgroupSplitting.of_mem_smul_top {I : Ideal R} {x y : Mat n R} (h : x - y ∈ I • (⊤ : Submodule R (Mat n R))) :
    MatrixCongruent I x y := fun i k => by
  let f : Mat n R →ₗ[R] R :=
    { toFun := fun z => z i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have := IsCont.map_mem_smul f (N := ⊤) (P := ⊤) (fun _ _ => trivial) h
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at this
  exact this

section
variable {D : Setting p} {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R}

theorem OpenSubgroupSplitting.exists_U0 (cont : IsCont R ρ) :
    ∃ U₀ : LimitField p, (U₀ : Subgroup (𝔾 p)) ≤ D.K.G ∧
      ∀ u : D.K.G, (u : 𝔾 p) ∈ U₀ → MatrixCongruent (Ring.jacobson R) (ρ u) (ρ 1) := by
  obtain ⟨V, hV⟩ := Aux.AuxiliaryPrimeExistence₃.exists_open (cont.eventually_mem_top 1 (1 : D.K.G))
  refine ⟨V.toOpenSubgroup ⊓ D.K.K, fun x hx => hx.2, fun u hu => ?_⟩
  simpa [pow_one] using OpenSubgroupSplitting.of_mem_smul_top (hV u hu.1)

theorem OpenSubgroupSplitting.adjointAction_eq_self_of_congruent_one (hρ : IsAdm I₁ 𝔟 J ρ) {N : ℕ} (g : D.K.G) (h1 : MatrixCongruent I₁ (ρ g) 1) (h2 : MatrixCongruent I₁ (ρ g⁻¹) 1)
    (m : slB n 𝔟 (lvl J N)) : adB hρ N g m = m := by
  apply Subtype.ext
  have hm : EntriesInIdealImage₂ 𝔟 (m : Mat n (R ⧸ lvl J N)) := m.2.1
  rw [adjointAction_apply₂, MCong.red_mul (hρ.le_lvl N) h1 hm, red_one, one_mul, MCong.mul_red (hρ.le_lvl N) h2 hm, red_one,
    mul_one]

theorem OpenSubgroupSplitting.dual_eq_one (hρ : IsAdm I₁ 𝔟 J ρ) {N a : ℕ}
    {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))}
    (hd : Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval) (g : D.K.G) (heps : eps p (g : 𝔾 p) = 1)
    (h1 : MatrixCongruent I₁ (ρ g) 1) (h2 : MatrixCongruent I₁ (ρ g⁻¹) 1) : ρ' g = 1 := by
  ext f m
  have h := hd.equiv g (adB hρ N g⁻¹ m) f
  rw [AddMonoidHom.eval_apply_apply, AddMonoidHom.eval_apply_apply] at h
  have hm : adB hρ N g (adB hρ N g⁻¹ m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hm] at h
  rw [h, heps, Units.val_one, pmul_one hd.toIsPairing.tors, OpenSubgroupSplitting.adjointAction_eq_self_of_congruent_one hρ g⁻¹ h2 (by simpa using h1)]
  rfl
end

namespace OpenSubgroupSplitting

structure Datum (D : Setting p) (𝔟 J : Ideal R) (n : ℕ) where
  N : ℕ
  a : ℕ
  ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))
  y : D.K.G → (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))

omit [Fact p.Prime] in
theorem pow_smul_eq_zero [IsLocalRing R] (hp : ¬ IsUnit (p : R)) (𝔟 J : Ideal R) (M : ℕ)
    (m : slB n 𝔟 (lvl J M)) : p ^ M • m = 0 := by
  have hj : (p : R) ∈ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]; exact hp
  have hM : ((p : R)) ^ M ∈ lvl J M := Ideal.mem_sup_right (Ideal.pow_mem_pow hj M)
  apply Subtype.ext
  ext i k
  show (p ^ M • (m : Mat n (R ⧸ lvl J M))) i k = (0 : R ⧸ lvl J M)
  rw [Matrix.smul_apply, nsmul_eq_mul]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((m : Mat n (R ⧸ lvl J M)) i k)
  rw [← hr, show ((p ^ M : ℕ) : R ⧸ lvl J M) = Ideal.Quotient.mk (lvl J M) ((p : R) ^ M) by simp, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hM

theorem one_add_pow_eq_one {A : Type} [Ring A] {q : ℕ} (hq : q.Prime) (X : A) {K e : ℕ} (hX : X ^ K = 0)
    (he : ((q ^ e : ℕ) : A) = 0) : (X + 1) ^ q ^ (e + K) = 1 := by
  rw [(Commute.one_right X).add_pow, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    by_cases hjK : K ≤ j
    · rw [pow_eq_zero_of_le hjK hX, zero_mul, zero_mul]
    · have hjle : j ≤ q ^ (e + K) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hsum := Nat.factorization_choose_prime_pow_add_factorization hq hjle hj0
      have hlt := Nat.factorization_lt q hj0
      have hdv : q ^ e ∣ (q ^ (e + K)).choose j :=
        (Nat.pow_dvd_pow q (by omega)).trans (Nat.ordProj_dvd _ q)
      obtain ⟨c, hc⟩ := hdv
      rw [hc, Nat.cast_mul, he, zero_mul, mul_zero]
  · intro h; simp at h

theorem sum_pow_mul {A : Type} [Ring A] {T : A} {m : ℕ} (hT : T ^ m = 1) (r : ℕ) :
    ∑ i ∈ Finset.range (m * r), T ^ i = (r : A) * ∑ i ∈ Finset.range m, T ^ i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ i, T ^ (m * r + i) = T ^ i := fun i => by rw [pow_add, pow_mul, hT, one_pow, one_mul]
    simp only [this]
    rw [Nat.cast_succ, add_mul, one_mul]

theorem unipotent_pow {A : Type} [Ring A] {q : ℕ} (hq : q.Prime) {T : A} {K e : ℕ} (hX : (T - 1) ^ K = 0)
    (he : ((q ^ e : ℕ) : A) = 0) : T ^ q ^ (e + K + e) = 1 ∧ ∑ i ∈ Finset.range (q ^ (e + K + e)), T ^ i = 0 := by
  have h1 : T ^ q ^ (e + K) = 1 := by
    have := one_add_pow_eq_one hq (T - 1) hX he
    rwa [sub_add_cancel] at this
  refine ⟨?_, ?_⟩
  · rw [pow_add, pow_mul, h1, one_pow]
  · rw [pow_add, sum_pow_mul h1, he, zero_mul]


section gens
variable {D : Setting p} {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ)

theorem dual_apply {N a : ℕ} {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))}
    (hd : Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval) (g : D.K.G) (f : slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))
    (m : slB n 𝔟 (lvl J N)) : ρ' g f m = pmul ((eps p (g : 𝔾 p) : ℤ_[p])) (f (adB hρ N g⁻¹ m)) := by
  have h := hd.equiv g (adB hρ N g⁻¹ m) f
  rw [AddMonoidHom.eval_apply_apply, AddMonoidHom.eval_apply_apply] at h
  have hm : adB hρ N g (adB hρ N g⁻¹ m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rwa [hm] at h

theorem red_mul_mem {I L K : Ideal R} {E : Mat n R} (hE : ∀ i j, E i j ∈ L) {X : Mat n (R ⧸ I)}
    (hX : ∀ i j, X i j ∈ K.map (Ideal.Quotient.mk I)) : ∀ i j, (red I E * X) i j ∈ (L * K).map (Ideal.Quotient.mk I) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun l _ => ?_
  obtain ⟨x, hx, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hX l j)
  simp only [red, Matrix.map_apply]
  rw [← e, ← map_mul]
  exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_mul (hE i l) hx)

theorem mul_red_mem {I L K : Ideal R} {E : Mat n R} (hE : ∀ i j, E i j ∈ L) {X : Mat n (R ⧸ I)}
    (hX : ∀ i j, X i j ∈ K.map (Ideal.Quotient.mk I)) : ∀ i j, (X * red I E) i j ∈ (L * K).map (Ideal.Quotient.mk I) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun l _ => ?_
  obtain ⟨x, hx, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hX i l)
  simp only [red, Matrix.map_apply]
  rw [← e, ← map_mul]
  exact Ideal.mem_map_of_mem _ (by rw [mul_comm x]; exact Ideal.mul_mem_mul (hE l j) hx)

theorem adjointAction_sub_one_pow_eq_zero {N : ℕ} (g : D.K.G) (hg : MatrixCongruent (Ring.jacobson R) (ρ g) (ρ 1))
    (hg' : MatrixCongruent (Ring.jacobson R) (ρ g⁻¹) (ρ 1)) : (adB hρ N g - 1) ^ N = 0 := by
  set jac := Ring.jacobson R
  let F : ℕ → slB n 𝔟 (lvl J N) → Prop := fun k m =>
    ∀ i j, (m : Mat n (R ⧸ lvl J N)) i j ∈ (jac ^ k * 𝔟).map (Ideal.Quotient.mk (lvl J N))
  have hE : ∀ i j, (ρ g - ρ 1) i j ∈ jac := fun i j => by simpa [Matrix.sub_apply] using hg i j
  have hE' : ∀ i j, (ρ g⁻¹ - ρ 1) i j ∈ jac := fun i j => by simpa [Matrix.sub_apply] using hg' i j
  have hjk : ∀ k, jac * (jac ^ k * 𝔟) = jac ^ (k + 1) * 𝔟 := fun k => by rw [← mul_assoc, ← pow_succ']
  have hmono : ∀ k, (jac ^ (k + 1) * 𝔟).map (Ideal.Quotient.mk (lvl J N)) ≤ (jac ^ k * 𝔟).map (Ideal.Quotient.mk (lvl J N)) :=
    fun k => Ideal.map_mono (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ k)))
  have step : ∀ k m, F k m → F (k + 1) ((adB hρ N g - 1) m) := by
    intro k m hm
    have hb : EntriesInIdealImage₂ 𝔟 (m : Mat n (R ⧸ lvl J N)) := m.2.1
    set X := (m : Mat n (R ⧸ lvl J N)) with hXdef
    have e1 : red (lvl J N) (ρ g) * X = X + red (lvl J N) (ρ g - ρ 1) * X := by
      rw [red_sub, sub_mul, MCong.red_mul (hρ.le_lvl N) hρ.one hb, red_one, one_mul]; abel
    have hb1 : EntriesInIdealImage₂ 𝔟 (X + red (lvl J N) (ρ g - ρ 1) * X) := by
      rw [← e1]; exact hb.mul_left _
    have e2 : (X + red (lvl J N) (ρ g - ρ 1) * X) * red (lvl J N) (ρ g⁻¹) =
        (X + red (lvl J N) (ρ g - ρ 1) * X) + (X + red (lvl J N) (ρ g - ρ 1) * X) * red (lvl J N) (ρ g⁻¹ - ρ 1) := by
      rw [red_sub _ (ρ g⁻¹) (ρ 1), mul_sub, MCong.mul_red (hρ.le_lvl N) hρ.one hb1, red_one, mul_one]; abel
    have hval : (((adB hρ N g - 1) m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) =
        red (lvl J N) (ρ g - ρ 1) * X + (X + red (lvl J N) (ρ g - ρ 1) * X) * red (lvl J N) (ρ g⁻¹ - ρ 1) := by
      rw [LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, adjointAction_apply₂, ← hXdef, e1, e2]; abel
    intro i j
    rw [hval, Matrix.add_apply]
    have h1 := red_mul_mem hE hm i j
    rw [hjk] at h1
    have hX1 : ∀ i j, (X + red (lvl J N) (ρ g - ρ 1) * X) i j ∈ (jac ^ k * 𝔟).map (Ideal.Quotient.mk (lvl J N)) := by
      intro i j
      rw [Matrix.add_apply]
      refine add_mem (hm i j) (hmono k ?_)
      have := red_mul_mem hE hm i j
      rwa [hjk] at this
    have h2 := mul_red_mem hE' hX1 i j
    rw [hjk] at h2
    exact add_mem h1 h2
  have hall : ∀ k m, F k (((adB hρ N g - 1) ^ k) m) := by
    intro k
    induction k with
    | zero =>
      intro m i j
      simp only [pow_zero, Module.End.one_apply, one_mul]
      exact m.2.1 i j
    | succ k ih =>
      intro m
      rw [pow_succ', Module.End.mul_apply]
      exact step k _ (ih m)
  apply LinearMap.ext; intro m; apply Subtype.ext; ext i j
  have h := hall N m i j
  have hbot : (jac ^ N * 𝔟).map (Ideal.Quotient.mk (lvl J N)) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact (show jac ^ N * 𝔟 ≤ jac ^ N from Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr).trans
      (le_sup_right : jac ^ N ≤ J ⊔ jac ^ N)
  rw [hbot, Ideal.mem_bot] at h
  rw [LinearMap.zero_apply]
  exact h

def pre {N a : ℕ} (φ : Module.End R (slB n 𝔟 (lvl J N))) : Module.End ℤ (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) where
  toFun f := f.comp φ.toAddMonoidHom
  map_add' f g := AddMonoidHom.add_comp _ _ _
  map_smul' z f := by ext m; simp

theorem pre_pow {N a : ℕ} (φ : Module.End R (slB n 𝔟 (lvl J N))) (k : ℕ) :
    (pre (p := p) (a := a) φ) ^ k = pre (φ ^ k) := by
  induction k with
  | zero => ext f m; simp [pre]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ']
    ext f m; simp [pre]

theorem exists_nilp [CA.IsCNL R] (hp : ¬ IsUnit (p : R)) (U₀ : LimitField p)
    (hU₀K : (U₀ : Subgroup (𝔾 p)) ≤ D.K.G) (hU₀ : ∀ u : D.K.G, (u : 𝔾 p) ∈ U₀ → MatrixCongruent (Ring.jacobson R) (ρ u) (ρ 1))
    (d : Datum D 𝔟 J n) (hd : Dual.IsDual (adB hρ d.N) d.ρ' AddMonoidHom.eval) :
    ∀ h : D.K.G, (h : 𝔾 p) ∈ U₀ → (d.ρ' h - 1) ^ (d.N + d.N) = 0 := by
  intro h hh
  set c : ZMod (p ^ d.a) := PadicInt.toZModPow d.a (eps p (h : 𝔾 p) : ℤ_[p]) with hc
  let Ec : Module.End ℤ (slB n 𝔟 (lvl J d.N) →+ ZMod (p ^ d.a)) :=
    { toFun := fun f => c • f, map_add' := fun f g => smul_add c f g, map_smul' := fun z f => by ext m; simp; ring }
  let Ec' : Module.End ℤ (slB n 𝔟 (lvl J d.N) →+ ZMod (p ^ d.a)) :=
    { toFun := fun f => (c - 1) • f, map_add' := fun f g => smul_add _ f g, map_smul' := fun z f => by ext m; simp; ring }
  let P := pre (p := p) (a := d.a) (adB hρ d.N h⁻¹)
  have hρh : d.ρ' h = Ec * P := by
    ext f m
    rw [dual_apply hρ hd, pmul_zmod]
    rfl
  have hcomm : Commute Ec P := by
    ext f m
    show c * f (adB hρ d.N h⁻¹ m) = c * f (adB hρ d.N h⁻¹ m)
    rfl
  have hEE : Ec - 1 = Ec' := by
    ext f m
    show c * f m - f m = (c - 1) * f m
    ring
  have hpow' : ∀ k : ℕ, ∀ f, (Ec' ^ k) f = (c - 1) ^ k • f := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih => intro f; rw [pow_succ, Module.End.mul_apply, ih, pow_succ]; ext m; simp [Ec', mul_comm, mul_assoc]; ring
  have hE : (Ec - 1) ^ d.N = 0 := by
    obtain ⟨t, ht⟩ := D.K.mu (h : 𝔾 p) h.2
    have hc' : c - 1 = (p : ZMod (p ^ d.a)) * PadicInt.toZModPow d.a t := by
      rw [hc, ← map_one (PadicInt.toZModPow d.a), ← map_sub, ht, map_mul, map_natCast]
    rw [hEE]; ext f m; rw [hpow']
    have hz : (p : ZMod (p ^ d.a)) ^ d.N * f m = 0 := by
      have := congrArg f (OpenSubgroupSplitting.pow_smul_eq_zero hp 𝔟 J d.N m)
      rw [map_nsmul, map_zero, nsmul_eq_mul, Nat.cast_pow] at this
      exact this
    show (c - 1) ^ d.N * f m = 0
    rw [hc', mul_pow, mul_right_comm, hz, zero_mul]
  have hhinv : ((h⁻¹ : D.K.G) : 𝔾 p) ∈ U₀ := by simpa using inv_mem hh
  have hP : (P - 1) ^ d.N = 0 := by
    have e1 : P - 1 = pre (p := p) (a := d.a) (adB hρ d.N h⁻¹ - 1) := by
      ext f m; simp [P, pre]
    rw [e1, pre_pow, adjointAction_sub_one_pow_eq_zero hρ h⁻¹ (hU₀ _ hhinv) (by simpa using hU₀ _ hh)]
    ext f m; simp [pre]
  have hsplit : d.ρ' h - 1 = Ec * (P - 1) + (Ec - 1) := by
    rw [hρh, mul_sub, mul_one, sub_add_sub_cancel]
  have hc2 : Commute Ec (P - 1) := hcomm.sub_right (Commute.one_right Ec)
  have hc3 : Commute (Ec * (P - 1)) (Ec - 1) :=
    Commute.mul_left ((Commute.refl Ec).sub_right (Commute.one_right Ec)) (hc2.symm.sub_right (Commute.one_right (P - 1)))
  have hx : (Ec * (P - 1)) ^ d.N = 0 := by rw [hc2.mul_pow, hP, mul_zero]
  rw [hsplit]
  exact hc3.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hx hE (by omega)

theorem exists_pow_mem [CA.IsCNL R] (hp : ¬ IsUnit (p : R)) (U₀ : LimitField p)
    (hU₀K : (U₀ : Subgroup (𝔾 p)) ≤ D.K.G) (hU₀ : ∀ u : D.K.G, (u : 𝔾 p) ∈ U₀ → MatrixCongruent (Ring.jacobson R) (ρ u) (ρ 1))
    (d : Datum D 𝔟 J n) (hd : Dual.IsDual (adB hρ d.N) d.ρ' AddMonoidHom.eval) (hy : d.y ∈ DiscreteCohomology.Z1 d.ρ' ⊤) :
    ∀ h : D.K.G, (h : 𝔾 p) ∈ U₀ →
      d.ρ' (h ^ p ^ (d.N + (d.N + d.N) + d.N)) = 1 ∧ d.y (h ^ p ^ (d.N + (d.N + d.N) + d.N)) = 0 := by
  have hK := exists_nilp hρ hp U₀ hU₀K hU₀ d hd
  have he : ((p ^ d.N : ℕ) : Module.End ℤ (slB n 𝔟 (lvl J d.N) →+ ZMod (p ^ d.a))) = 0 := by
    ext f m
    rw [Module.End.natCast_apply, AddMonoidHom.nsmul_apply, ← map_nsmul, OpenSubgroupSplitting.pow_smul_eq_zero hp 𝔟 J d.N m, map_zero]
    rfl
  intro h hh
  obtain ⟨h1, h2⟩ := unipotent_pow (Fact.out : p.Prime) (hK h hh) he
  have hpow : ∀ m : ℕ, d.y (h ^ m) = (∑ i ∈ Finset.range m, d.ρ' h ^ i) (d.y h) := by
    intro m
    induction m with
    | zero => simp [DiscreteCohomology.Z1.map_one hy]
    | succ m ih =>
      rw [pow_succ, hy.2 _ _ (Subgroup.mem_top _) (Subgroup.mem_top _), ih, Finset.sum_range_succ,
        LinearMap.add_apply, map_pow]
  refine ⟨by rw [map_pow, h1], ?_⟩
  rw [hpow, h2, LinearMap.zero_apply]
end gens

end OpenSubgroupSplitting

theorem OpenSubgroupSplitting.exists_pow {D : Setting p} (A : D.Cls) [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)]
    (hp : ¬ IsUnit (p : R)) {I₁ 𝔟 J : Ideal R} (S : A.Level) {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ)
    (U₀ : LimitField p) (hU₀K : (U₀ : Subgroup (𝔾 p)) ≤ D.K.G)
    (hU₀ : ∀ u : D.K.G, (u : 𝔾 p) ∈ U₀ → MatrixCongruent (Ring.jacobson R) (ρ u) (ρ 1)) (N : ℕ) :
    ∃ k : ℕ, ∀ M ≤ N, ∀ (a : ℕ) (ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J M) →+ ZMod (p ^ a))),
        Dual.IsDual (adB hρ M) ρ' AddMonoidHom.eval → ∀ y ∈ Dual.Z1S ρ' S.1.set,
          ∀ h : D.K.G, (h : 𝔾 p) ∈ U₀ → ρ' (h ^ p ^ k) = 1 ∧ y (h ^ p ^ k) = 0 := by
  refine ⟨N + (N + N) + N, fun M hM a ρ' hD y hy h hh => ?_⟩
  have hc : ∀ u v : D.K.G, y (u * v) = y u + ρ' u (y v) :=
    fun u v => hy.1.2 u v (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h0 := OpenSubgroupSplitting.exists_pow_mem hρ hp U₀ hU₀K hU₀ ⟨M, a, ρ', y⟩ hD hy.1 h hh
  have e : h ^ p ^ (N + (N + N) + N) =
      (h ^ p ^ (M + (M + M) + M)) ^ p ^ ((N + (N + N) + N) - (M + (M + M) + M)) := by
    rw [← pow_mul, ← pow_add]; congr 2; omega
  rw [e]
  have := OpenSubgroupSplitting.pair_pow ρ' y hc (u := h ^ p ^ (M + (M + M) + M)) ⟨h0.2, h0.1⟩ (p ^ ((N + (N + N) + N) - (M + (M + M) + M)))
  exact ⟨this.2, this.1⟩

end ArtinAllFieldsProofs.UniformLevel

import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerNesbitt

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Intertwiner

open Module

variable {S S₀ M N A : Type} [CommRing S] [CommRing S₀] [AddCommGroup M] [Module S M] [AddCommGroup N]
  [Module S₀ N] [Ring A] [Algebra S A] {j : S →+* S₀} {n : ℕ} {s : S} {t : S₀} {f g : M →ₛₗ[j] N}
  {ρ : A →ₐ[S] End S M} {ρ₀ : A →+* End S₀ N}

def IsPrimitive (f : M →ₛₗ[j] N) : Prop := ∀ π : S₀, Prime π → ∃ (m : M) (l : Dual S₀ N), ¬ π ∣ l (f m)

variable (ρ₀ t) in
def SpansRankOne : Prop := ∀ (l : Dual S₀ N) (u : N), ∃ z, ρ₀ z = t • l.smulRight u

variable (ρ ρ₀ f) in
structure IsGenerator : Prop where
  comm : ∀ z m, f (ρ z m) = ρ₀ z (f m)
  mem_vanishing : ∀ m, f m = 0 → m ∈ vanishing M j
  exists_ne_zero : ∃ (m : M) (l : Dual S₀ N), l (f m) ≠ 0
  primitive : IsPrimitive f

theorem IsGenerator.exists_apply_eq (hf : IsGenerator f ρ ρ₀) (ht : SpansRankOne t ρ₀) (m : M)
    (l : Dual S₀ N) (u : N) : ∃ m', f m' = (t * l (f m)) • u := by
  obtain ⟨z, hz⟩ := ht l u
  exact ⟨ρ z m, by simp [hf.comm, hz, mul_smul]⟩

theorem exists_dual_ne_zero [IsReflexive S₀ N] {v : N} (hv : v ≠ 0) : ∃ l : Dual S₀ N, l v ≠ 0 := by
  contrapose! hv
  exact (evalEquiv S₀ N).map_eq_zero_iff.1 (LinearMap.ext hv)

variable [IsDomain S₀]

theorem exists_dvd_map (hj : j.IsIntegral) {a : S₀} (ha : a ≠ 0) : ∃ b, j b ≠ 0 ∧ a ∣ j b := by
  algebraize [j]
  obtain ⟨b, h, h'⟩ := SetLike.exists_of_lt (Ideal.IsIntegral.under_lt_under (R := S) (I := ⊥)
    (J := Ideal.span {a}) (by simpa [bot_lt_iff_ne_bot]))
  exact ⟨b, h', Ideal.mem_span_singleton.1 h⟩

variable [UniqueFactorizationMonoid S₀]

theorem dvd_of_forall_prime {a b : S₀} (hb : b ≠ 0) (h : ∀ π : S₀, Prime π → ∃ x, ¬ π ∣ x ∧ b ∣ x * a) :
    b ∣ a := by
  obtain ⟨b, a, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors b hb a
  refine mul_dvd_mul_left c (IsUnit.dvd (by_contra fun hu => ?_))
  obtain ⟨π, hπ, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hu (right_ne_zero_of_mul hb)
  obtain ⟨x, hx, h⟩ := h π hπ.prime
  rw [mul_left_comm, mul_dvd_mul_iff_left (left_ne_zero_of_mul hb)] at h
  exact hx (hπb.trans (hab.dvd_of_dvd_mul_right h))

omit [IsDomain S₀] in
theorem exists_not_dvd (hj : j.IsIntegral) {I : Ideal S₀} (hI : ∀ π : S₀, Prime π → ∃ x ∈ I, ¬ π ∣ x)
    {π : S ⧸ RingHom.ker j} (hπ : Prime π) : ∃ x, j x ∈ I ∧ ¬ π ∣ Ideal.Quotient.mk _ x := by
  have hi : j.kerLift.IsIntegral := .tower_top (Ideal.Quotient.mk _) _ hj
  algebraize [j.kerLift]
  by_contra! h
  have := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  obtain ⟨Q, hIQ, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {π}) I <| by
    rintro ⟨x⟩ hx
    exact Ideal.mem_span_singleton.2 (h x hx)
  have key (a : S₀) : a ≠ 0 → a ∈ Q → ∃ ϖ ∈ Q, Prime ϖ ∧ ϖ ∣ a := by
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ a ha => exact fun _ h => (hQ.ne_top (Q.eq_top_of_isUnit_mem h ha)).elim
    | h₃ a ϖ ha hϖ ih =>
      exact fun _ h => (hQ.mem_or_mem h).elim (fun h => ⟨ϖ, h, hϖ, dvd_mul_right ..⟩)
        fun h => (ih ha h).imp fun _ h => ⟨h.1, h.2.1, h.2.2.mul_left _⟩
  obtain ⟨ϖ, hϖQ, hϖ, hd⟩ := key (j.kerLift π) ((map_ne_zero_iff _ j.kerLift_injective).2 hπ.ne_zero)
    (e.ge (Ideal.mem_span_singleton_self π))
  have := (Ideal.span_singleton_prime hϖ.ne_zero).2 hϖ
  obtain ⟨x, hx, hϖx⟩ := hI ϖ hϖ
  have hlt : Ideal.span {ϖ} < Q := lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).2 hϖQ)
    fun h => hϖx (Ideal.mem_span_singleton.1 (h (hIQ hx)))
  refine (Ideal.IsIntegral.under_lt_under (R := S ⧸ RingHom.ker j) hlt).not_ge ?_
  rw [e, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_span_singleton.2 hd

variable [IsReflexive S₀ N]

theorem exists_isGenerator_of_ne_zero (hf : ∀ z m, f (ρ z m) = ρ₀ z (f m))
    (hZ : ∀ m, f m = 0 → m ∈ vanishing M j) {m : M} {l : Dual S₀ N} (h : l (f m) ≠ 0) :
    ∃ g : M →ₛₗ[j] N, IsGenerator g ρ ρ₀ := by
  induction e : l (f m) using (wellFounded_dvdNotUnit (α := S₀)).induction generalizing f with
  | h c ih =>
  by_cases! hp : ∀ π : S₀, Prime π → ∃ (m : M) (l : Dual S₀ N), ¬ π ∣ l (f m)
  · exact ⟨f, hf, hZ, ⟨m, l, h⟩, hp⟩
  obtain ⟨π, hπ, hd⟩ := hp
  choose g hg using fun m => ReflexiveModule.exists_eq_smul_of_forall_dvd (hd m)
  have inj {u v : N} (h : π • u = π • v) : u = v := smul_right_injective N hπ.ne_zero h
  have h' : l (g m) ≠ 0 := fun h' => h (by simp [hg, h'])
  refine ih (l (g m)) ⟨h', π, hπ.irreducible.not_isUnit, by simp [← e, hg, mul_comm]⟩
    (f := ⟨⟨g, fun x y => inj (by simp [← hg])⟩, fun a x => inj (by simp [smul_comm π, ← hg])⟩)
    (fun z x => inj ?_) (fun x (hx : g x = 0) => hZ x (by simp [hg, hx])) h' rfl
  simpa [hg] using hf z x

theorem exists_isGenerator [IsDomain S] [CharZero S₀] [IsNoetherian S M] [Module.Finite S₀ N]
    (hj : j.IsIntegral) (F : DualFamily M n s) (hs : j s ≠ 0) (hM : finrank S M ≠ 0)
    (hρ₀ : ∀ a v, ρ₀ (algebraMap S A a) v = j a • v) (htr : ∀ z, ρ₀ z = 0 → j (F.trace (ρ z)) = 0)
    (ht : SpansRankOne t ρ₀) (ht₀ : t ≠ 0) {u : Fin n → N}
    (hu : ∀ a : Fin n → S, ∑ i, j (a i) • u i = 0 → ∀ i, j (a i) = 0) :
    ∃ f : M →ₛₗ[j] N, IsGenerator f ρ ρ₀ := by
  have hZ := vanishing_ne_top F hs hM
  obtain ⟨f, hf, h⟩ := exists_semilinear ρ ρ₀ F hs hZ hρ₀ htr (hu := hu) fun v hv u => by
    obtain ⟨l, hl⟩ := exists_dual_ne_zero (S₀ := S₀) hv
    obtain ⟨b, hb, c, hc⟩ := exists_dvd_map hj (mul_ne_zero ht₀ hl)
    obtain ⟨z, hz⟩ := ht l (c • u)
    exact ⟨z, b, hb, by simp [hz, hc, mul_smul]⟩
  obtain ⟨m, -, hm⟩ := SetLike.exists_of_lt hZ.lt_top
  obtain ⟨l, hl⟩ := exists_dual_ne_zero (S₀ := S₀) (mt (h m) hm)
  exact exists_isGenerator_of_ne_zero hf h hl

theorem IsGenerator.exists_unit (hf : IsGenerator f ρ ρ₀) (F : DualFamily M n s) (hs : j s ≠ 0)
    (ht : SpansRankOne t ρ₀) (ht₀ : t ≠ 0) (hg : ∀ z m, g (ρ z m) = ρ₀ z (g m))
    (hr : ∀ m, ∃ m', g m' = f m) : ∃ w : S₀, IsUnit w ∧ ∀ m, g m = w • f m := by
  obtain ⟨m₀, l₀, h₀⟩ := hf.exists_ne_zero
  have key (m) (l : Dual S₀ N) : l (f m) * l₀ (g m₀) = l₀ (f m₀) * l (g m) := by
    obtain ⟨z, hz⟩ := ht l (l₀ (f m₀) • f m₀)
    obtain ⟨z', hz'⟩ := ht l₀ (l (f m) • f m₀)
    have := congrArg l₀ <| eq_zero_of_mem_vanishing F hs g <| hf.mem_vanishing (ρ z m - ρ z' m₀) <| by
      simp [hf.comm, hz, hz', smul_comm (l (f m))]
    simp only [map_sub, hg, hz, hz', LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul,
      smul_eq_mul, map_zero] at this
    exact mul_left_cancel₀ (mul_ne_zero ht₀ h₀) (by linear_combination -this)
  obtain ⟨w, hw⟩ : l₀ (f m₀) ∣ l₀ (g m₀) := dvd_of_forall_prime h₀ fun π hπ =>
    let ⟨m, l, h⟩ := hf.primitive π hπ
    ⟨_, h, _, key m l⟩
  have e (m) (l : Dual S₀ N) : l (g m) = w * l (f m) :=
    mul_left_cancel₀ h₀ (by rw [← key, hw]; ring)
  have hd (m) (l : Dual S₀ N) : w ∣ l (f m) := (hr m).elim fun m' h => ⟨_, h ▸ e m' l⟩
  refine ⟨w, isUnit_of_dvd_one (dvd_of_forall_prime (ne_zero_of_dvd_ne_zero h₀ (hd _ _)) fun π hπ => ?_),
    fun m => (evalEquiv S₀ N).injective (LinearMap.ext fun l => by simpa using e m l)⟩
  obtain ⟨m, l, h⟩ := hf.primitive π hπ
  exact ⟨_, h, (hd m l).mul_right _⟩

omit [IsReflexive S₀ N] in
theorem exists_divisible [UniqueFactorizationMonoid (S ⧸ RingHom.ker j)] (hj : j.IsIntegral)
    (hZ : ∀ m, f m = 0 → m ∈ vanishing M j) {v : N} {a : S₀} (ha : a ≠ 0)
    (hav : ∀ c : S₀, ∃ m, f m = a • c • v)
    (h : ∀ π : S₀, Prime π → ∃ a : S₀, ¬ π ∣ a ∧ ∀ c : S₀, ∃ m, f m = a • c • v) :
    ∃ b m, j b ≠ 0 ∧ f m = j b • v ∧ ∀ l : Dual S M, ∃ c, j (l m) = j b * j c := by
  have := RingHom.ker_isPrime j
  let I : Ideal S₀ :=
    { carrier := {a | ∀ c : S₀, ∃ m, f m = a • c • v}
      zero_mem' _ := ⟨0, by simp⟩
      add_mem' h h' c :=
        let ⟨m, hm⟩ := h c
        let ⟨m', hm'⟩ := h' c
        ⟨m + m', by simp [hm, hm', add_smul]⟩
      smul_mem' b a h c := (h (b * c)).imp fun m hm => by rw [hm, smul_eq_mul]; module }
  obtain ⟨b, hb, c, hc⟩ := exists_dvd_map hj ha
  obtain ⟨m, hm⟩ := hav c
  rw [← mul_smul, ← hc] at hm
  refine ⟨b, m, hb, hm, fun l => ?_⟩
  obtain ⟨⟨c⟩, hc⟩ : Ideal.Quotient.mk (RingHom.ker j) b ∣ Ideal.Quotient.mk _ (l m) := by
    refine dvd_of_forall_prime (mt Ideal.Quotient.eq_zero_iff_mem.1 hb) fun π hπ => ?_
    obtain ⟨x, hx, hπx⟩ := exists_not_dvd hj (I := I) (fun π hπ => (h π hπ).imp fun _ => And.symm) hπ
    obtain ⟨m', hm'⟩ := hx 1
    refine ⟨_, hπx, Ideal.Quotient.mk _ (l m'), j.kerLift_injective ?_⟩
    simpa [sub_eq_zero] using mem_vanishing.1
      (hZ (x • m - b • m') (by simp [hm, hm', smul_comm (j x)])) l
  exact ⟨c, (congrArg j.kerLift hc).trans (map_mul ..)⟩

theorem IsGenerator.exists_eq_smul [UniqueFactorizationMonoid (S ⧸ RingHom.ker j)]
    (hf : IsGenerator f ρ ρ₀) (hj : j.IsIntegral) (F : DualFamily M n s) (ht : SpansRankOne t ρ₀)
    (v : N) : ∃ m, f m = j s • t • v := by
  have key (m) (l : Dual S₀ N) (c : S₀) : ∃ m', f m' = l (f m) • c • t • v :=
    (hf.exists_apply_eq ht m l (c • v)).imp fun _ h => by rw [h]; module
  obtain ⟨m₀, l₀, h₀⟩ := hf.exists_ne_zero
  obtain ⟨b, m, hb, hm, h⟩ := exists_divisible hj hf.mem_vanishing h₀ (key m₀ l₀) fun π hπ =>
    let ⟨m, l, h⟩ := hf.primitive π hπ
    ⟨_, h, key m l⟩
  choose c hc using h
  refine ⟨∑ i, c (F.form i) • F.vec i, smul_right_injective N hb ?_⟩
  have := congrArg f (F.sum_eq m)
  simp only [map_sum, map_smulₛₗ, hc, mul_smul, ← Finset.smul_sum, hm] at this ⊢
  rw [this, smul_comm]

theorem IsGenerator.bijective [IsDomain S] [IsReflexive S M] (hf : IsGenerator f ρ ρ₀)
    (hj : Function.Bijective j) (ht : SpansRankOne t ρ₀) (ht₀ : t ≠ 0)
    (h : ∀ π : S₀, Prime π → ∃ t, ¬ π ∣ t ∧ SpansRankOne t ρ₀) : Function.Bijective f := by
  have : UniqueFactorizationMonoid (S ⧸ RingHom.ker j) :=
    (RingHom.quotientKerEquivOfSurjective hj.2).symm.toMulEquiv.uniqueFactorizationMonoid ‹_›
  refine ⟨(injective_iff_map_eq_zero f).2 fun m hm => by_contra fun h => ?_, fun v => ?_⟩
  · obtain ⟨l, hl⟩ := exists_dual_ne_zero (S₀ := S) h
    exact hl ((map_eq_zero_iff j hj.1).1 (Intertwiner.mem_vanishing.1 (hf.mem_vanishing m hm) l))
  obtain ⟨m₀, l₀, h₀⟩ := hf.exists_ne_zero
  obtain ⟨b, m, hb, hm, h⟩ := exists_divisible (j.isIntegral_of_surjective hj.2) hf.mem_vanishing
    (mul_ne_zero ht₀ h₀) (fun c => hf.exists_apply_eq ht m₀ l₀ (c • v)) fun π hπ =>
      let ⟨m, l, hm⟩ := hf.primitive π hπ
      let ⟨t, hπt, ht⟩ := h π hπ
      ⟨_, hπ.not_dvd_mul hπt hm, fun c => hf.exists_apply_eq ht m l (c • v)⟩
  obtain ⟨k, rfl⟩ := ReflexiveModule.exists_eq_smul_of_forall_dvd (a := b) (m := m) fun l =>
    (h l).imp fun c hc => hj.1 (by simpa using hc)
  exact ⟨k, smul_right_injective N hb (by simpa using hm)⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Intertwiner

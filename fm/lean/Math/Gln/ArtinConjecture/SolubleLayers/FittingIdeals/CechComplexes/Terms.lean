import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Nakayama
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Hypotheses
noncomputable section
namespace ArtinSoluble.R.Glue
open Function Bundle ArtinSoluble.Cech
variable {S H M K : Type} [CommRing S] [Group H] [AddCommGroup M] [Module S M] [AddCommGroup K] [Module S K] {v : S}
  {N : Subgroup H} {p : ℕ}

structure Ind (v : S) (N : Subgroup H) (ρ : H → M →ₗ[S] M) : Prop where
  nice : Nice v M
  fix : ∀ g ∈ N, ∀ x, ρ g x = x
  out : ∀ [Fintype (H ⧸ N)], ∃ θ : M →ₗ[S] M, ∀ x, ∑ q : H ⧸ N, ρ q.out (θ (ρ q.out⁻¹ x)) = x

structure Desc (ρ : H → M →ₗ[S] M) (r : K →ₗ[S] M) : Prop where
  inj : Injective r
  inv : ∀ x, (∀ g, ρ g x = x) → ∃ y, r y = x

structure Red (v : S) (π : M →ₗ[S] K) : Prop where
  surj : Surjective π
  ker : ∀ x, π x = 0 ↔ ∃ y, v • y = x

theorem Red.kill {π : M →ₗ[S] K} (h : Red v π) (x : K) : v • x = 0 := by
  obtain ⟨x, rfl⟩ := h.surj x
  rw [← map_smul, h.ker]; exact ⟨x, rfl⟩

theorem Red.mk' {π : M →ₗ[S] K} (s : Surjective π) (k : ∀ x : K, v • x = 0) (h : ∀ x, π x = 0 → ∃ y, v • y = x) : Red v π :=
  ⟨s, fun x => ⟨h x, by rintro ⟨y, rfl⟩; simp [k]⟩⟩

theorem Ind.retract {ρ : H → M →ₗ[S] M} {σ : H → K →ₗ[S] K} (h : Ind v N ρ) (i : K →ₗ[S] M) (r : M →ₗ[S] K)
    (e : ∀ x, r (i x) = x) (hi : ∀ g x, i (σ g x) = ρ g (i x)) (hr : ∀ g x, r (ρ g x) = σ g (r x)) : Ind v N σ where
  nice := h.nice.retract i r e
  fix g hg x := by simpa [hr, e] using congrArg r (h.fix g hg (i x))
  out := by
    intro _
    obtain ⟨θ, hθ⟩ := h.out
    exact ⟨r ∘ₗ θ ∘ₗ i, fun x => by simpa [hr, e, hi] using congrArg r (hθ (i x))⟩

theorem Ind.pi {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] {ρ : ∀ i, H → M i →ₗ[S] M i}
    (h : ∀ i, Ind v N (ρ i)) : Ind v N fun g => LinearMap.pi fun i => ρ i g ∘ₗ LinearMap.proj i where
  nice := .pi fun i => (h i).nice
  fix g hg x := funext fun i => (h i).fix g hg (x i)
  out := by
    intro _
    choose θ hθ using fun i => (h i).out
    exact ⟨LinearMap.pi fun i => θ i ∘ₗ LinearMap.proj i, fun x => funext fun i => by simp [hθ]⟩

theorem Ind.unit (ρ : H → Unit →ₗ[S] Unit) : Ind v N ρ :=
  ⟨⟨fun a => ⟨a, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl, ⟨0, fun _ => rfl⟩⟩

theorem nice_of_complete (c : IsAdicComplete (.span {v}) M) (tf : ∀ x : M, v • x = 0 → x = 0)
    (nat : ∀ n : ℕ, n ≠ 0 → ∃ (e : ℕ) (h : S), n = v ^ e * h ∧ ∀ x : M, h • x = 0 → ∃ y, v • y = x) : Nice v M := by
  have zero {x : M} (h : ∀ m : ℕ, ∃ y, v ^ m • y = x) : x = 0 := c.haus' x fun m => modPow_eq_zero.2 (h m)
  refine ⟨fun a => ?_, fun x hx => zero fun m => ⟨x m, ?_⟩, tf, fun n hn x hx => ?_⟩
  · obtain ⟨L, hL⟩ := c.prec' (fun m => ∑ k ∈ Finset.range m, v ^ k • a k)
      ((AdicCompletion.isAdicCauchy_iff (.span {v}) M fun m => ∑ k ∈ Finset.range m, v ^ k • a k).2 fun m =>
        (SModEq.sub_mem.2 (mem_pow_smul.2 ⟨a m, by simp [Finset.sum_range_succ]⟩)).symm)
    choose x hx using fun m => mem_pow_smul.1 (SModEq.sub_mem.1 (hL m).symm)
    refine ⟨x, fun n => (IsSMulRegular.of_right_eq_zero_of_smul tf).pow n ?_⟩
    simp only [smul_add, smul_smul, ← pow_succ, hx, Finset.sum_range_succ]; abel
  · induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, ← hx, ih]
  · obtain ⟨e, h, E, k⟩ := nat n hn
    have reg (e : ℕ) (y : M) : v ^ e • y = 0 → y = 0 := ((IsSMulRegular.of_right_eq_zero_of_smul tf).pow e).right_eq_zero_of_smul
    replace hx : h • x = 0 := reg e _ (by rwa [smul_smul, ← E, Nat.cast_smul_eq_nsmul])
    refine zero fun m => ?_
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨y, rfl⟩ := ih
      obtain ⟨z, rfl⟩ := k y (reg m _ (by rwa [smul_comm]))
      exact ⟨z, by rw [pow_succ, mul_smul]⟩

theorem RingHyp.nice (h : RingHyp p v) : Nice v S :=
  nice_of_complete h.complete h.regular fun n hn => (h.nat n hn).imp fun _ => Exists.imp fun _ k =>
    ⟨k.1, fun x (e : _ * x = 0) => (k.2 x (by simp [e])).imp fun _ => Eq.symm⟩

theorem Red.loc {π : M →ₗ[S] K} (h : Red v π) (T : Submonoid S) : Red v (locMap T π) := by
  refine ⟨IsLocalizedModule.map_surjective _ _ _ _ h.surj, fun x => ?_⟩
  refine (locMap_exact (f := LinearMap.lsmul S M v) h.ker x).trans (exists_congr fun y => ?_)
  induction y using LocalizedModule.induction_on; simp [LocalizedModule.smul'_mk]

theorem loc_regular {s : S} (h : ∀ x : M, s • x = 0 → x = 0) {T : Submonoid S} (x : LocalizedModule T M) : s • x = 0 → x = 0 := by
  induction x using LocalizedModule.induction_on
  simp only [LocalizedModule.smul'_mk, mk_eq_zero]
  exact Exists.imp fun t k => ⟨k.1, h _ (by rw [smul_comm, k.2])⟩

theorem hat_dense (x : AdicCompletion (.span {v}) M) (m : ℕ) : ∃ y z, x = AdicCompletion.of _ M y + v ^ m • z := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval _ M m x)
  obtain ⟨z, hz⟩ := (mem_pow_smul (u := v) (m := m) (x := x - AdicCompletion.of _ M y)).1 (by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton v), LinearMap.mem_ker, map_sub, ← hy]
    exact sub_self _)
  exact ⟨y, z, by simp [hz]⟩

theorem Red.hat {π : M →ₗ[S] K} {m : ℕ} (h : Red (v ^ m) π) : Red (v ^ m) (hatLift π h.kill) := by
  refine .mk' (h.surj.forall.2 fun x => ⟨AdicCompletion.of _ M x, rfl⟩) h.kill fun x hx => ?_
  obtain ⟨y, z, rfl⟩ := hat_dense x m
  rw [map_add, map_smul, h.kill, add_zero] at hx
  obtain ⟨y, rfl⟩ := (h.ker y).1 hx
  exact ⟨AdicCompletion.of _ M y + z, by simp⟩

theorem hat_regular (h : ∀ x : M, v • x = 0 → x = 0) (x : AdicCompletion (.span {v}) M) (hx : v • x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  ext m
  obtain ⟨y, hy⟩ := (modPow_eq_zero (u := v) (m := m + 1) (x := v • x (m + 1))).1 (congrArg (·.1 (m + 1)) hx)
  exact Eq.trans (x.2 m.le_succ) (modPow_eq_zero.2 ⟨y, sub_eq_zero.1 (h _ (by rw [smul_sub, smul_smul, ← pow_succ', hy, sub_self]))⟩)

variable {R : Type} [CommRing R] [Algebra R S] {u : R} {f : Fin 5 → R}

theorem red_mkQ (v : S) : Red v (Submodule.mkQ (Ideal.span {v})) :=
  ⟨Submodule.mkQ_surjective _, fun x => (Ideal.Quotient.eq_zero_iff_dvd v x).trans (exists_congr fun _ => eq_comm)⟩

theorem red_red (I) : Red (algebraMap R S u) ((Coeff.red u f S).app I) := by
  have h : Red (algebraMap R S u ^ 1) (Submodule.mkQ (Ideal.span {algebraMap R S u})) := by rw [pow_one]; exact red_mkQ _
  have : Red (algebraMap R S u ^ 1) ((Coeff.red u f S).app I) := (h.loc _).hat
  rwa [pow_one] at this

theorem RingHyp.nice_hat (h : RingHyp p (algebraMap R S u)) (I) : Nice (algebraMap R S u) ((Coeff.hat u f S).M I) := by
  refine nice_of_complete (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
    (hat_regular (loc_regular (M := S) h.regular)) fun n hn => (h.nat n hn).imp fun _ => Exists.imp fun s k =>
      ⟨k.1, fun x e => ((red_red I).ker x).1 (loc_regular (s := s) ?_ _ (by rw [← map_smul, e, map_zero]))⟩
  exact Ideal.Quotient.mk_surjective.forall.2 fun y e =>
    (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (k.2 y ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 e))

theorem ind_fn {I : Type} (h : Nice v M) (B N : Subgroup H) [hN : N.Normal] (le : N ≤ B) (Q : Finset I)
    (ρ : B → fn S N Q M →ₗ[S] fn S N Q M) (hρ : ∀ g x, (ρ g x).1 = act g.1 x.1) : Ind v (N.subgroupOf B) ρ := by
  classical
  refine ⟨(Nice.pi fun _ => .pi fun _ => h).retract (Submodule.subtype _)
    ⟨⟨fun x => ⟨fun i g => (if i ∈ Q then 1 else 0 : S) • x i (g : H ⧸ N).out, fun i hi g => by simp [hi],
      fun i g n hn => by rw [QuotientGroup.mk_mul_of_mem g hn]⟩, fun _ _ => Subtype.ext (funext₂ fun _ _ => smul_add ..)⟩,
      fun s x => Subtype.ext (funext₂ fun i _ => smul_comm _ s (x i _))⟩ fun x => ?_,
    fun g hg x => Subtype.ext ((hρ g x).trans (IsFn.act_eq x.2 hg)), ?_⟩
  · ext i g
    by_cases hi : i ∈ Q <;> simp [hi, IsFn.out x.2, IsFn.supp x.2]
  intro _
  obtain ⟨b, hb⟩ : ∃ b : H → B, ∀ (g : B) x, b (g * x) = g * b x := by
    obtain ⟨T, hT, -⟩ := B.exists_isComplement_right 1
    exact ⟨fun x => (hT.equiv x).1, fun g x => congrArg Prod.fst (hT.equiv_mul_left g x)⟩
  have hb' x n (hn : n ∈ N) : (b (x * n) : B ⧸ N.subgroupOf B) = b x := by
    have k := hN.conj_mem n hn x
    have := hb ⟨_, le k⟩ x
    simp only [inv_mul_cancel_right] at this
    rw [this, QuotientGroup.mk_mul, mul_eq_right]; exact (QuotientGroup.eq_one_iff _).2 k
  obtain ⟨θ, hθ⟩ : ∃ θ : fn S N Q M →ₗ[S] fn S N Q M,
      ∀ x i g, (θ x).1 i g = (if (b g : B ⧸ N.subgroupOf B) = 1 then 1 else 0 : S) • x.1 i g :=
    ⟨⟨⟨fun x => ⟨fun i g => (if (b g : B ⧸ N.subgroupOf B) = 1 then 1 else 0 : S) • x.1 i g,
      fun i hi g => by simp [IsFn.supp x.2 i hi], fun i g n hn => by rw [hb' g n hn, IsFn.inv x.2 i g n hn]⟩,
      fun _ _ => Subtype.ext (funext₂ fun _ _ => smul_add ..)⟩,
      fun s x => Subtype.ext (funext₂ fun i g => smul_comm _ s (x.1 i g))⟩, fun _ _ _ => rfl⟩
  refine ⟨θ, fun x => ?_⟩
  ext i g
  simp only [Submodule.coe_sum, Finset.sum_apply, hρ, act_apply, hθ, ← Subgroup.coe_inv, hb]
  simp [inv_mul_eq_one]

end ArtinSoluble.R.Glue

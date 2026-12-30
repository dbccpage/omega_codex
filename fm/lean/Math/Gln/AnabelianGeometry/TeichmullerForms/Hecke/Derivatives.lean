import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Purity
open Filter Topology

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {I : Ideal B} {n : ℕ} {f : B}

variable (k) in
def VanishesTo (I : Ideal B) : ℕ → B → Prop
  | 0, _ => True
  | n + 1, f => f ∈ I ∧ ∀ D : Derivation k B B, VanishesTo I n (D f)

theorem VanishesTo.of_forall {ι : Type} {J : ι → Ideal B} (hJ : ∀ b, (∀ i, b ∈ J i) → b ∈ I)
    (h : ∀ i, VanishesTo k (J i) n f) : VanishesTo k I n f := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih => exact ⟨hJ _ fun i => (h i).1, fun D => ih fun i => (h i).2 D⟩

theorem derivation_mem_pow (D : Derivation k B B) (h : f ∈ I ^ (n + 1)) : D f ∈ I ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by simpa using add_mem ha hb
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (pow_succ' I n ▸ Ideal.mul_mem_mul hb (ih ha))

theorem vanishesTo_of_mul_mem_pow {Q : Ideal B} (hQ : Q.IsPrime) (hle : Q ≤ I) {c : B} (hc : c ∉ Q)
    (h : c * f ∈ Q ^ n) : VanishesTo k I n f := by
  induction n generalizing c f with
  | zero => trivial
  | succ n ih =>
    refine ⟨hle ((hQ.mem_or_mem (Ideal.pow_le_self n.succ_ne_zero h)).resolve_left hc),
      fun D => ih (hQ.mul_notMem hc hc) ?_⟩
    have : c * c * D f = c * D (c * f) - D c * (c * f) := by simp only [D.leibniz, smul_eq_mul]; ring
    exact this ▸ sub_mem (Ideal.mul_mem_left _ _ (derivation_mem_pow D h))
      (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right n.le_succ h))

variable (k B) in
theorem exists_partialDerivatives [Algebra.FormallySmooth k B] :
    ∃ T : Derivation k B (B →₀ B), ∀ (M : Type) [CommRing M] (φ : B →+* M) (δ : B → M),
      (∀ a b, δ (a + b) = δ a + δ b) → (∀ a b, δ (a * b) = φ a * δ b + φ b * δ a) →
      (∀ c, δ (algebraMap k B c) = 0) → ∀ b, δ b = ∑ x ∈ (T b).support, φ (T b x) * δ x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id
    (KaehlerDifferential.linearCombination_surjective k B)
  refine ⟨s.compDer (KaehlerDifferential.D k B), fun M _ φ δ hadd hmul hc b => ?_⟩
  let := φ.toAlgebra
  let := (φ.comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B M := .of_algebraMap_eq' rfl
  let E : Derivation k B M := .mk' ⟨⟨δ, hadd⟩, fun c b => by
    change δ (c • b) = φ (algebraMap k B c) * δ b
    rw [Algebra.smul_def, hmul, hc, mul_zero, add_zero]⟩ hmul
  have := congrArg (fun l => E.liftKaehlerDifferential (l (KaehlerDifferential.D k B b))) hs.symm
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at this
  exact this

theorem eq_bot_of_derivation_mem [CharZero k] [Algebra.Smooth k B] [IsDomain B] (χ : B →ₐ[k] k)
    (hI : I ≤ RingHom.ker χ) (h : ∀ D : Derivation k B B, ∀ f ∈ I, D f ∈ I) : I = ⊥ := by
  have := Algebra.FiniteType.isNoetherianRing k B
  set m := RingHom.ker χ
  obtain ⟨T, hT⟩ := exists_partialDerivatives k B
  let u : B → B := fun b => b - algebraMap k B (χ b)
  have hu : ∀ b, u b ∈ m := fun b => by simp [u, m]
  obtain ⟨E, hE⟩ : ∃ E : Derivation k B B, ∀ b, E b = ∑ x ∈ (T b).support, T b x * u x :=
    ⟨(Finsupp.linearCombination B u).compDer T, fun _ => rfl⟩
  have h1 : ∀ b ∈ m, E b - b ∈ m ^ 2 := fun b hb => by
    have := hT _ (Ideal.Quotient.mk (m ^ 2)) (fun b => Ideal.Quotient.mk _ (u b))
      (fun a b => by simp only [u, map_add, map_sub]; ring) (fun a b => by
        rw [← map_mul, ← map_mul, ← map_add, eq_comm, Ideal.Quotient.eq, sq]
        convert Ideal.mul_mem_mul (hu a) (hu b) using 1
        simp only [u, map_mul]; ring) (by simp [u]) b
    rw [← Ideal.Quotient.eq, hE, map_sum]
    simp only [map_mul, ← this]
    simp [u, show χ b = 0 from hb]
  have hn : ∀ n : ℕ, ∀ b ∈ m ^ n, E b - n * b ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact fun b _ => by simpa [hE] using m.sum_mem fun x _ => m.mul_mem_left (T b x) (hu x)
    | succ n ih =>
      intro b hb
      rw [pow_succ] at hb
      refine Submodule.mul_induction_on hb (fun a ha b hb => ?_) fun a b ha hb => ?_
      · have : E (a * b) - (n + 1 : ℕ) * (a * b) = (E a - n * a) * b + a * (E b - b) := by
          simp only [E.leibniz, smul_eq_mul]; push_cast; ring
        rw [this]
        exact add_mem (pow_succ m _ ▸ Ideal.mul_mem_mul (ih a ha) hb)
          ((pow_add m n 2).ge (Ideal.mul_mem_mul ha (h1 b hb)))
      · rw [map_add, mul_add, add_sub_add_comm]
        exact add_mem ha hb
  have hle : ∀ n : ℕ, I ≤ m ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hI
    | succ n ih =>
      intro b hb
      have hEb : E b ∈ m ^ (n + 1 + 1) := by
        rw [hE, pow_succ]
        exact Ideal.sum_mem _ fun x _ =>
          Ideal.mul_mem_mul (ih (h ((Finsupp.lapply (R := B) x).compDer T) b hb)) (hu x)
      have hunit := (Nat.cast_ne_zero (R := k).2 n.succ_ne_zero).isUnit.map (algebraMap k B)
      rw [map_natCast] at hunit
      exact (Ideal.unit_mul_mem_iff_mem _ hunit).1 ((Submodule.sub_mem_iff_right _ hEb).1 (hn _ b (ih hb)))
  rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isDomain m (RingHom.ker_ne_top χ)]
  exact le_iInf fun n => (hle n).trans (Ideal.pow_le_pow_right n.le_succ)

theorem VanishesTo.isBigO [Algebra.FormallySmooth k B] {φ : ℂ → B →+* ℂ} {ι : k → ℂ}
    (h : VanishesTo k (RingHom.ker (φ 0)) n f) (hφ : ∀ b, AnalyticAt ℂ (φ · b) 0)
    (hι : ∀ s c, φ s (algebraMap k B c) = ι c) : (φ · f) =O[𝓝 0] fun s : ℂ => s ^ n := by
  suffices n ≤ analyticOrderAt (φ · f) 0 by
    obtain ⟨u, hu, e⟩ := (natCast_le_analyticOrderAt (hφ f)).1 this
    refine EventuallyEq.trans_isBigO e ?_
    simpa using (Asymptotics.isBigO_refl (fun s : ℂ => s ^ n) _).mul (hu.continuousAt.tendsto.isBigO_one ℂ)
  obtain ⟨T, hT⟩ := exists_partialDerivatives k B
  have hd : ∀ b, ∀ᶠ s in 𝓝 0, DifferentiableAt ℂ (φ · b) s := fun b =>
    (hφ b).eventually_analyticAt.mono fun _ e => e.differentiableAt
  have chain : ∀ b, deriv (φ · b) =ᶠ[𝓝 0] ∑ x ∈ (T b).support, (φ · (T b x)) * deriv (φ · x) := fun b => by
    let germ : (ℂ → ℂ) →+* Germ (𝓝 (0 : ℂ)) ℂ := Germ.coeRingHom _
    refine Germ.coe_eq.1 ((hT _ (germ.comp (RingHom.pi φ)) (fun b => germ (deriv (φ · b)))
      (fun a b => Germ.coe_eq.2 ?_) (fun a b => Germ.coe_eq.2 ?_) (fun c => Germ.coe_eq.2 ?_) b).trans
        (map_sum germ (fun x => (φ · (T b x)) * deriv (φ · x)) _).symm)
    · filter_upwards [hd a, hd b] with s ha hb
      simp [ha, hb]
    · filter_upwards [hd a, hd b] with s ha hb
      simp [ha, hb, add_comm, mul_comm]
    · simp [hι]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e := (hφ f).analyticOrderAt_deriv_add_one
    simp only [show φ 0 f = 0 from h.1, sub_zero] at e
    rw [← e, analyticOrderAt_congr (chain f), Nat.cast_succ]
    gcongr
    refine Finset.sum_induction _ (fun u : ℂ → ℂ => n ≤ analyticOrderAt u 0)
      (fun _ _ ha hb => (le_min ha hb).trans le_analyticOrderAt_add)
      (le_top.trans (analyticOrderAt_eq_top.2 (.of_forall fun _ => rfl)).ge) fun x _ => ?_
    rw [analyticOrderAt_mul (hφ _) (hφ x).deriv]
    exact le_add_right (ih (h.2 ((Finsupp.lapply (R := B) x).compDer T)))

end MainClauses.AnabelianReciprocity.Forms.Hecke.Purity

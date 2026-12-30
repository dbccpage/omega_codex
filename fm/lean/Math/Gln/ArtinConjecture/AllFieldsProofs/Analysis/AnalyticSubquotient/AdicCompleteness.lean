import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.TorsionFree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.CompleteQuotients
open ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients

variable {R : Type*} [CommRing R]

theorem quot_complete {V : Type*} [AddCommGroup V] [Module R V] (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) V]
    (tf : ∀ v : V, p • v = 0 → v = 0) (lo hi : Submodule R V)
    (clo : ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ lo) → f ∈ lo)
    (chi : ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ hi) → f ∈ hi) :
    IsAdicComplete (Ideal.span {(p : R)}) (hi ⧸ lo.comap hi.subtype) := by
  have tfR : ∀ v : V, (p : R) • v = 0 → v = 0 := fun v h => tf v (by rwa [← Nat.cast_smul_eq_nsmul R])
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    refine clo _ fun e => ?_
    obtain ⟨z, hz⟩ := (smodEq_iff _ _ _ _).1 (hx e)
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [sub_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, cast_pow_smul] at hz
    exact ⟨g, hz⟩
  · intro s hs
    have step : ∀ n, ∃ y : hi, s n - s (n + 1) = (p : R) ^ n • Submodule.Quotient.mk y := by
      intro n
      obtain ⟨z, hz⟩ := (smodEq_iff _ _ _ _).1 (hs (Nat.le_succ n))
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨y, hz⟩
    choose b hb using step
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (s 0)
    let F : ℕ → hi := fun n => Nat.rec (motive := fun _ => hi) a (fun k Fk => Fk - (p : R) ^ k • b k) n
    have Fs : ∀ n, F (n + 1) = F n - (p : R) ^ n • b n := fun n => rfl
    have hF : ∀ n, (Submodule.Quotient.mk (F n) : hi ⧸ lo.comap hi.subtype) = s n := by
      intro n
      induction n with
      | zero => exact ha
      | succ n ih =>
        rw [Fs, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ih, ← hb, sub_sub_cancel]
    have hS : ∀ m n, m ≤ n → ∃ S : hi, (F m : V) - F n = (p : R) ^ m • (S : V) := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact ⟨0, by simp⟩
      | succ n hmn ih =>
        obtain ⟨S, hS⟩ := ih
        refine ⟨S + (p : R) ^ (n - m) • b n, ?_⟩
        rw [Fs, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, smul_add, Submodule.coe_smul, smul_smul, ← pow_add,
          Nat.add_sub_cancel' hmn, ← hS]
        abel
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {(p : R)}) V)
      (f := fun n => (F n : V)) fun {m n} hmn => by
        obtain ⟨S, hS⟩ := hS m n hmn
        exact (smodEq_iff _ _ _ _).2 ⟨S, hS⟩
    choose h hh using fun n => (smodEq_iff _ _ _ _).1 (hL n)
    have hLhi : L ∈ hi := by
      refine chi L fun e => ⟨-h e, ?_⟩
      have : L - p ^ e • -h e = (F e : V) := by
        rw [smul_neg, sub_neg_eq_add, ← cast_pow_smul (R := R), ← hh e]; abel
      rw [this]; exact (F e).2
    have hhi : ∀ n, h n ∈ hi := by
      intro n
      refine chi (h n) fun e => ⟨h (n + e), ?_⟩
      obtain ⟨S, hS'⟩ := hS n (n + e) (Nat.le_add_right n e)
      have key : h n - p ^ e • h (n + e) = S := by
        rw [← cast_pow_smul (R := R)]
        apply sub_eq_zero.1
        apply eq_zero_of_pow_smul_eq_zero₂ tfR n
        rw [smul_sub, smul_sub, smul_smul, ← pow_add, ← hh, ← hh, ← hS']
        abel
      rw [key]; exact S.2
    refine ⟨Submodule.Quotient.mk ⟨L, hLhi⟩, fun n => (smodEq_iff _ _ _ _).2 ⟨Submodule.Quotient.mk ⟨h n, hhi n⟩, ?_⟩⟩
    rw [← hF, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul]
    exact hh n

theorem end_complete {M : Type*} [AddCommGroup M] [Module R M] (r : R) [IsAdicComplete (Ideal.span {r}) M]
    (tf : ∀ v : M, r • v = 0 → v = 0) : IsAdicComplete (Ideal.span {r}) (Module.End R M) := by
  have haus := (inferInstance : IsHausdorff (Ideal.span {r}) M)
  have uniq : ∀ a b : M, (∀ n, ∃ z, a - b = r ^ n • z) → a = b := fun a b h =>
    sub_eq_zero.1 (haus.haus (a - b) fun n => (smodEq_iff _ _ _ _).2 (by rw [sub_zero]; exact h n))
  refine { haus' := ?_, prec' := ?_ }
  · intro φ hφ
    refine LinearMap.ext fun m => ?_
    refine haus.haus (φ m) fun n => (smodEq_iff _ _ _ _).2 ?_
    obtain ⟨ψ, hψ⟩ := (smodEq_iff _ _ _ _).1 (hφ n)
    refine ⟨ψ m, ?_⟩
    rw [sub_zero] at hψ
    rw [sub_zero, hψ, LinearMap.smul_apply]
  · intro φ hφ
    have cau : ∀ m : M, ∃ L : M, ∀ n, φ n m ≡ L [SMOD (Ideal.span {r} ^ n • ⊤ : Submodule R M)] := fun m =>
      IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {r}) M) (f := fun n => φ n m) fun {a b} hab => by
        obtain ⟨ψ, hψ⟩ := (smodEq_iff _ _ _ _).1 (hφ hab)
        exact (smodEq_iff _ _ _ _).2 ⟨ψ m, by rw [← LinearMap.sub_apply, hψ, LinearMap.smul_apply]⟩
    choose Lf hLf using cau
    have hL' : ∀ n m, ∃ z, φ n m - Lf m = r ^ n • z := fun n m => (smodEq_iff _ _ _ _).1 (hLf m n)
    let Lφ : Module.End R M :=
      { toFun := Lf
        map_add' := fun a b => uniq _ _ fun n => by
          obtain ⟨z1, e1⟩ := hL' n (a + b)
          obtain ⟨z2, e2⟩ := hL' n a
          obtain ⟨z3, e3⟩ := hL' n b
          refine ⟨z2 + z3 - z1, ?_⟩
          rw [smul_sub, smul_add, ← e1, ← e2, ← e3, map_add]
          abel
        map_smul' := fun c a => uniq _ _ fun n => by
          obtain ⟨z1, e1⟩ := hL' n (c • a)
          obtain ⟨z2, e2⟩ := hL' n a
          refine ⟨c • z2 - z1, ?_⟩
          rw [smul_sub, smul_comm, ← e2, ← e1, map_smul, RingHom.id_apply, smul_sub]
          abel }
    refine ⟨Lφ, fun n => (smodEq_iff _ _ _ _).2 ?_⟩
    obtain ⟨U, hU⟩ := exists_div tf n (φ n - Lφ) fun m => hL' n m
    exact ⟨U, LinearMap.ext fun m => by rw [hU, LinearMap.smul_apply]⟩

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.CompleteQuotients

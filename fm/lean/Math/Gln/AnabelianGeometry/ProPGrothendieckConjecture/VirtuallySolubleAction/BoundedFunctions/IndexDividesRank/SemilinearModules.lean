import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Submodule Polynomial
theorem finrank_eq_finrank_mul_finrank_of_tower {B S N : Type} [CommRing B] [CommRing S] [IsDomain B] [IsDomain S] [Algebra B S] [Module.Free B S] [Module.Finite B S] [AddCommGroup N] [Module B N] [Module S N] [IsScalarTower B S N]
    [Module.Finite S N] : finrank B N = finrank B S * finrank S N := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := S) (M := N) le_rfl
  let F := span S (Set.range v)
  have b : Basis _ S F := Basis.span hv
  have : Module.Finite B N := .trans S N
  have := Module.Free.of_basis b
  have z : finrank B (N ⧸ F.restrictScalars B) = 0 := finrank_eq_zero_iff.2 fun n => by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
    obtain ⟨a, a0, m⟩ := exists_smul_mem_of_le_of_finrank_le (S := F) (T := ⊤) le_top (by rw [finrank_top, finrank_eq_card_basis b]; simp) (mem_top (x := n))
    obtain ⟨r, r0, t, d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero a0)
    exact ⟨r, r0, (Quotient.mk_eq_zero _).2 (show r • n ∈ F by rw [← algebraMap_smul S, d, mul_comm, mul_smul]; exact F.smul_mem _ m)⟩
  rw [← finrank_quotient_add_finrank (F.restrictScalars B), z, zero_add]
  exact (finrank_mul_finrank B S F).symm.trans (by rw [finrank_eq_card_basis b]; simp)
variable {U R S O V : Type} [Group U] [CommRing R] [CommRing S]
def dvdSemilinearRank (i : O → U) (σ : U → R →+* R) (χ : O → R) (d : ℕ) : Prop := ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] (T : ∀ u, N →ₛₗ[σ u] N),
  (∀ u v n, T (u * v) n = T u (T v n)) → (∀ o n, T (i o) n = χ o • n) → d ∣ finrank R N
theorem exists_semilinear_action_on_subquotient {σ : U → R →+* R} {M : Type} [AddCommGroup M] [Module R M] (T : ∀ u, M →ₛₗ[σ u] M) (ml : ∀ u v n, T (u * v) n = T u (T v n)) (P : Submodule R M) (P' : Submodule R P)
    (h : ∀ u, ∀ n ∈ P, T u n ∈ P) (h' : ∀ u, ∀ n ∈ P', (T u).restrict (h u) n ∈ P') : ∃ T' : ∀ u, (P ⧸ P') →ₛₗ[σ u] P ⧸ P', (∀ u v n, T' (u * v) n = T' u (T' v n)) ∧
      ∀ u (a : R), (∀ n : P, (T u).restrict (h u) n - a • n ∈ P') → ∀ n, T' u n = a • n :=
  ⟨fun u => P'.mapQ P' ((T u).restrict (h u)) (h' u), fun u v n => n.induction_on _ fun n => congrArg Submodule.Quotient.mk (Subtype.ext (ml u v n)),
    fun _ _ e n => n.induction_on _ fun n => (Submodule.Quotient.eq _).2 (e n)⟩
theorem semilinear_map_mem_ideal_smul_top {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M] (T : M →ₛₗ[σ] M) {I : Ideal R} (h : ∀ r ∈ I, σ r ∈ I) : ∀ n ∈ (I • ⊤ : Submodule R M), T n ∈ (I • ⊤ : Submodule R M) := fun _ m =>
  smul_induction_on (p := fun n => T n ∈ (I • ⊤ : Submodule R M)) m (fun r a n _ => by rw [map_smulₛₗ]; exact smul_mem_smul (h r a) trivial) fun _ _ a b => by rw [map_add]; exact add_mem a b
variable [IsDomain S] {j : R →+* S} {i : O → U} {i' : V → U} {σ : U → R →+* R} {τ : U → S →+* S} {χ : O → R} {χ' : V → S} {g : U} {γ : S} {q d : ℕ}
  (c : ∀ u r, j (σ u r) = τ u (j r)) (fx : ∀ r, τ g (j r) = j r) (ha : ∃ a, i a = g ^ q ∧ j (χ a) = γ ^ q) (gn : ∀ s, ∃ r : Fin q → R, ∑ k, j (r k) * γ ^ k.1 = s)
  (fr : ∀ r : Fin q → R, ∑ k, j (r k) * γ ^ k.1 = 0 → ∀ k, j (r k) = 0) (hv : ∀ v, ∃ (o : O) (k : ℕ), i' v = i o * g ^ k ∧ χ' v = j (χ o) * γ ^ k) (cj : ∀ u, ∃ v, u * g = i' v * u ∧ τ u γ = χ' v)
  (h1 : ∃ o, i o = 1 ∧ χ o = 1) (H : dvdSemilinearRank i' τ χ' d)
include c fx ha gn fr hv cj h1 H
theorem mul_dvd_finrank_of_semilinear_action (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] [Module (R ⧸ RingHom.ker j) N] (hs : ∀ r (n : N), Ideal.Quotient.mk (RingHom.ker j) r • n = r • n) (T : ∀ u, N →ₛₗ[σ u] N)
    (ml : ∀ u v n, T (u * v) n = T u (T v n)) (ho : ∀ o n, T (i o) n = χ o • n) : q * d ∣ finrank (R ⧸ RingHom.ker j) N := by
  set B := R ⧸ RingHom.ker j
  let _ : Algebra B S := j.kerLift.toAlgebra
  have := j.kerLift_injective.isDomain _
  have sj : Function.Surjective (Ideal.Quotient.mk (RingHom.ker j)) := Ideal.Quotient.mk_surjective
  have eq : ∀ {r r'}, j r = j r' → ∀ n : N, r • n = r' • n := fun {r r'} e n => by rw [← hs, ← hs r', Ideal.Quotient.eq.2 ((RingHom.sub_mem_ker_iff _).2 e)]
  let b : Basis (Fin q) B S := .mk (v := fun k => γ ^ k.1) (Fintype.linearIndependent_iff.2 fun r e k => by
    choose r' hr using fun k => sj (r k)
    rw [← hr, Ideal.Quotient.eq_zero_iff_mem]
    exact fr r' (.trans (Finset.sum_congr rfl fun k _ => by rw [← hr]; rfl) e) k) fun s _ => by
      obtain ⟨r, rfl⟩ := gn s
      exact sum_mem fun k _ => smul_mem _ (Ideal.Quotient.mk _ (r k) : B) (subset_span ⟨k, rfl⟩)
  let pb : PowerBasis B S := ⟨γ, q, b, fun k => Basis.mk_apply ..⟩
  let G : End B N := ⟨(T g).toAddHom, sj.forall.2 fun r n => by
    show T g _ = Ideal.Quotient.mk _ r • T g n
    rw [hs, hs, map_smulₛₗ, eq ((c g r).trans (fx r))]⟩
  have pw : ∀ (k : ℕ) n, T (g ^ k) n = (G ^ k) n := fun k => by
    induction k with
    | zero => obtain ⟨o, a, b⟩ := h1; intro n; rw [pow_zero, ← a, ho, b, one_smul]; rfl
    | succ k ih => intro n; rw [pow_succ, ml, ih, pow_succ]; rfl
  obtain ⟨a, a1, a2⟩ := ha
  have q0 : q ≠ 0 := pb.dim_ne_zero
  have mp : minpoly B γ = X ^ q - C (Ideal.Quotient.mk _ (χ a)) := (minpoly.unique' B γ (monic_X_pow_sub_C _ q0) (by simp [← a2]; exact sub_self _) fun P l => or_iff_not_imp_left.2 fun n e =>
    (pb.dim_le_degree_of_root n e).not_gt (by rwa [degree_X_pow_sub_C (Nat.pos_of_ne_zero q0)] at l)).symm
  let β := pb.lift G (by
    rw [show pb.gen = γ from rfl, mp]
    ext n
    simpa [← pw, hs, sub_eq_zero] using a1 ▸ ho a n)
  let _ : Module S N := Module.compHom N β.toRingHom
  have s1 : ∀ r (n : N), j r • n = r • n := fun r n => (LinearMap.congr_fun (β.commutes (Ideal.Quotient.mk _ r)) n).trans (hs r n)
  have s2 : ∀ (k : ℕ) (n : N), γ ^ k • n = T (g ^ k) n := fun k n => by
    rw [pw]
    exact LinearMap.congr_fun ((map_pow β γ k).trans (congrArg (· ^ k) (pb.lift_gen ..))) n
  have s3 : ∀ v n, T (i' v) n = χ' v • n := fun v n => by
    obtain ⟨o, k, e, e'⟩ := hv v
    rw [e, e', ml, ho, mul_smul, s1, s2]
  have : IsScalarTower B S N := .of_algebraMap_smul (sj.forall.2 fun r n => (s1 r n).trans (hs r n).symm)
  have : Module.Finite S N := by
    let _ := j.toAlgebra
    have : IsScalarTower R S N := .of_algebraMap_smul s1
    exact .of_restrictScalars_finite R S N
  have := Module.Free.of_basis b
  have := pb.finite
  rw [finrank_eq_finrank_mul_finrank_of_tower (S := S), pb.finrank]
  refine Nat.mul_dvd_mul_left q (H N (fun u => ⟨(T u).toAddHom, fun s n => show T u _ = _ • T u n from ?_⟩) ml s3)
  obtain ⟨v, e, e'⟩ := cj u
  have : ∀ (k : ℕ) n, T u (γ ^ k • n) = τ u γ ^ k • T u n := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro n; rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, ← pow_one γ, s2, pow_one, pow_one, ← ml, e, ml, s3, e']
  obtain ⟨r, rfl⟩ := gn s
  simp only [Finset.sum_smul, map_sum, mul_smul, s1, map_smulₛₗ, this, map_mul, ← c, map_pow]
theorem dvdSemilinearRank_mul_of_graded_pieces [IsNoetherianRing R] (hf : ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (𝔭 : Ideal R), 𝔭 = RingHom.ker j →
    (∀ n, q * d ∣ finrank (R ⧸ 𝔭) (↥(𝔭 ^ n • ⊤ : Submodule R M) ⧸ (𝔭 • ⊤ : Submodule R ↥(𝔭 ^ n • ⊤ : Submodule R M)))) → q * d ∣ finrank R M) : dvdSemilinearRank i σ χ (q * d) := fun M _ _ _ T ml ho => hf M _ rfl fun n => by
  have k : ∀ u, RingHom.ker j ≤ (RingHom.ker j).comap (σ u) := fun u r m => (c u r).trans (by rw [show j r = 0 from m, map_zero])
  obtain ⟨T', a, b⟩ := exists_semilinear_action_on_subquotient T ml (RingHom.ker j ^ n • ⊤) (RingHom.ker j • ⊤) (fun u => semilinear_map_mem_ideal_smul_top _ ((Ideal.pow_right_mono (k u) n).trans (Ideal.le_comap_pow _ n))) fun u => semilinear_map_mem_ideal_smul_top _ (k u)
  exact mul_dvd_finrank_of_semilinear_action c fx ha gn fr hv cj h1 H _ (fun _ _ => rfl) T' a fun o => b _ _ fun n => by rw [sub_eq_zero.2 (Subtype.ext (ho o n))]; exact zero_mem _
end ProPGrothendieck.VirtuallySolubleAction

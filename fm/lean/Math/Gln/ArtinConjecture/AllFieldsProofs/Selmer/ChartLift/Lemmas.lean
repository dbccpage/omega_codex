import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.SetTheoreticLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ChartEquationLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

section Tau
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁}

theorem tau_mem_I (v : F.Prime) (hv : v.place ∉ pPlaces p) : ((tau v : F.G) : 𝔾 p) ∈ v.place.I := by
  classical
  have hex : ∃ g : F.G, Place.IsTau F.G v.place ↑g ∧ (v.place.I ≤ F.G → v.place.tame ↑g = 1) := by
    by_cases hI : v.place.I ≤ F.G
    · obtain ⟨τ, hτI, hτ1⟩ := Place.tame_surjOn hv 1
      refine ⟨⟨τ, hI hτI⟩, ⟨Subgroup.mem_inf.2 ⟨hτI, hI hτI⟩, fun σ _ => ?_⟩, fun _ => hτ1⟩
      show v.place.tame τ ∣ v.place.tame σ
      rw [hτ1]; exact one_dvd _
    · obtain ⟨τ, hτ⟩ := Cheb.exists_isTau F.K v.place
      exact ⟨⟨τ, (Subgroup.mem_inf.1 hτ.1).2⟩, hτ, fun h => absurd h hI⟩
  have hs := Classical.epsilon_spec hex
  unfold tau
  exact (Subgroup.mem_inf.1 hs.1.1).1

theorem tau_mem_inertiaOff (S : F.Lev) (v : F.Prime) (hv : v ∉ S.primes) : tau v ∈ inertiaOff F.G S.set := by
  have hvS : v.place ∉ S.set := fun h => hv ((Fld.Lev.mem_primes S).2 h)
  have hvp : v.place ∉ pPlaces p := fun h => hvS (S.isLevel.pPlaces_subset h)
  exact ⟨v.place, hvS, tau_mem_I v hvp⟩

end Tau

section Alg
variable {n : ℕ} {A Q B : Type} [CommRing A] [CommRing Q] [CommRing B]

theorem mapMatrix_smul (f : A →+* B) (r : A) (M : Mat n A) : f.mapMatrix (r • M) = f r • f.mapMatrix M := by
  ext i k; simp

variable (ψ : A →+* B) (ρ : A →+* Q) (ι : Q →+ B)

theorem mul_iota (hsm : ∀ r a, ψ r * ι a = ι (ρ r * a)) (M : Mat n A) (N : Mat n Q) :
    ψ.mapMatrix M * ι.mapMatrix N = ι.mapMatrix (ρ.mapMatrix M * N) := by
  ext i k
  simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => hsm _ _

theorem iota_mul (hsm : ∀ r a, ψ r * ι a = ι (ρ r * a)) (N : Mat n Q) (M : Mat n A) :
    ι.mapMatrix N * ψ.mapMatrix M = ι.mapMatrix (N * ρ.mapMatrix M) := by
  ext i k
  simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, hsm, mul_comm]

theorem iota_iota (hsq : ∀ a b, ι a * ι b = 0) (N N' : Mat n Q) : ι.mapMatrix N * ι.mapMatrix N' = 0 := by
  ext i k; simp [Matrix.mul_apply, hsq]

theorem smul_iota (hsm : ∀ r a, ψ r * ι a = ι (ρ r * a)) (r : A) (N : Mat n Q) :
    ψ r • ι.mapMatrix N = ι.mapMatrix (ρ r • N) := by
  ext i k; simp [hsm]

theorem iota_smul (hsm : ∀ r a, ψ r * ι a = ι (ρ r * a)) (d : Q) (M : Mat n A) :
    ι d • ψ.mapMatrix M = ι.mapMatrix (d • ρ.mapMatrix M) := by
  ext i k; simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [mul_comm, hsm, mul_comm]

theorem iota_smul_iota (hsq : ∀ a b, ι a * ι b = 0) (d : Q) (N : Mat n Q) : ι d • ι.mapMatrix N = 0 := by
  ext i k; simp [hsq]

theorem sum_shift (Y K : Mat n Q) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), Y ^ i * K * Y ^ (a + 1 - 1 - i) =
      Y * ∑ i ∈ Finset.range a, Y ^ i * K * Y ^ (a - 1 - i) + K * Y ^ a := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : a + 1 - 1 - (i + 1) = a - 1 - i := by omega
    rw [e, pow_succ']
    simp only [mul_assoc]
  · simp

theorem pow_sq (hsm : ∀ r a, ψ r * ι a = ι (ρ r * a)) (hsq : ∀ a b, ι a * ι b = 0) (Y : Mat n A) (K : Mat n Q)
    (a : ℕ) : (ψ.mapMatrix Y + ι.mapMatrix K) ^ a = (ψ.mapMatrix Y) ^ a +
      ι.mapMatrix (∑ i ∈ Finset.range a, (ρ.mapMatrix Y) ^ i * K * (ρ.mapMatrix Y) ^ (a - 1 - i)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', ih, add_mul, mul_add, mul_add, ← pow_succ', mul_iota ψ ρ ι hsm, iota_iota ι hsq, add_zero,
      ← map_pow ψ.mapMatrix Y a, iota_mul ψ ρ ι hsm, map_pow, add_assoc, ← map_add, sum_shift]

theorem chart_sum (hsm : ∀ r a, ψ r * ι a = ι (ρ r * a)) (hsq : ∀ a b, ι a * ι b = 0) (Y : Mat n A) (K : Mat n Q)
    (e : Fin (n + 1) → A) (d : Fin (n + 1) → Q) :
    ∑ i, (ψ (e i) + ι (d i)) • (ψ.mapMatrix Y + ι.mapMatrix K) ^ i.1 =
      ∑ i, ψ (e i) • (ψ.mapMatrix Y) ^ i.1 + ι.mapMatrix (chartLin (ρ.mapMatrix Y + 1) (fun i => ρ (e i)) d K) := by
  have term : ∀ i : Fin (n + 1), (ψ (e i) + ι (d i)) • (ψ.mapMatrix Y + ι.mapMatrix K) ^ i.1 =
      ψ (e i) • (ψ.mapMatrix Y) ^ i.1 + (ι.mapMatrix (d i • (ρ.mapMatrix Y) ^ i.1) +
        ι.mapMatrix (ρ (e i) • ∑ j ∈ Finset.range i.1, (ρ.mapMatrix Y) ^ j * K * (ρ.mapMatrix Y) ^ (i.1 - 1 - j))) := by
    intro i
    rw [pow_sq ψ ρ ι hsm hsq, add_smul, smul_add, smul_add, ← map_pow ψ.mapMatrix Y i.1, iota_smul ψ ρ ι hsm,
      smul_iota ψ ρ ι hsm, iota_smul_iota ι hsq, map_pow, add_zero, map_pow]
    abel
  rw [Finset.sum_congr rfl fun i _ => term i, Finset.sum_add_distrib, Finset.sum_add_distrib, chartLin,
    add_sub_cancel_right, map_add, map_sum, map_sum]

end Alg

section Univ
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p} {E₁ : ImagQuad p} {F : Fld E₁}

theorem uSol_chart (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (v : TamePrime F) :
    (uSol c S).x (tau v.1) = 1 + ∑ i, (uSol c S).η v i • ((uSol c S).x (frob v.1) - 1) ^ i.1 := by
  classical
  have hnt : Nontrivial (U c S) := inferInstance
  have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 hnt
  have hQ := (univ L c hc S hne).2.2 ⊥ bot_ne_top
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (U c S))) := fun a b h => by
    rw [Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at h; exact h
  have hm : Function.Injective (fun M : Mat n (U c S) => M.map (Ideal.Quotient.mk (⊥ : Ideal (U c S)))) :=
    Matrix.map_injective hinj
  apply hm
  have h := hQ.chart v
  simp only [Sol.map] at h
  show ((uSol c S).x (tau v.1)).map _ = (1 + ∑ i, (uSol c S).η v i • ((uSol c S).x (frob v.1) - 1) ^ i.1).map _
  rw [h]
  symm
  rw [← RingHom.mapMatrix_apply, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapMatrix_smul, map_pow, map_sub, map_one, RingHom.mapMatrix_apply]

end Univ

end ArtinAllFieldsProofs.ChartEquationLift

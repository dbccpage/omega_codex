import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.EtaleExtension
set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing Filter

noncomputable section
namespace ArtinGaloisProofs.DerivationAdicApproximation

theorem der_pow_mem {T K : Type} [CommRing T] [CommRing K] (eT : T →+* K) (heT : Function.Injective eT) (c : K)
    (D : Derivation ℤ K K) (δ : T → T) (hδ : ∀ a, eT (δ a) = c * D (eT a)) (M : Ideal T) :
    ∀ l : ℕ, ∀ x ∈ M ^ (l + 1), δ x ∈ M ^ l := by
  have hadd : ∀ x y, δ (x + y) = δ x + δ y := fun x y => heT (by simp [hδ, mul_add])
  have hmul : ∀ x y, δ (x * y) = x * δ y + y * δ x := fun x y => heT (by
    simp only [map_add, map_mul, hδ, Derivation.leibniz, smul_eq_mul]; ring)
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro x hx
    rw [Submodule.pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [hmul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [Submodule.pow_succ, mul_comm b]
      exact Ideal.mul_mem_mul (ih a ha) hb
    | add a _ b _ ha hb => rw [hadd]; exact add_mem ha hb

theorem mem_of_close {T ι : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] [Fintype ι]
    (M : Submodule T (ι → T)) (v : ι → T)
    (h : ∀ l : ℕ, ∃ w ∈ M, ∀ i, v i - w i ∈ maximalIdeal T ^ l) : v ∈ M := by
  classical
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot T,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := (ι → T) ⧸ M) (maximalIdeal T) (maximalIdeal.isMaximal T).ne_top,
    Submodule.mem_iInf]
  intro l
  obtain ⟨w, hw, hwl⟩ := h l
  have : Submodule.Quotient.mk v = M.mkQ (∑ i, (v i - w i) • Pi.single i (1 : T)) := by
    rw [show (∑ i, (v i - w i) • Pi.single i (1 : T)) = v - w from (pi_eq_sum_univ' (v - w)).symm, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    simpa using hw
  rw [this, map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]; exact Submodule.smul_mem_smul (hwl i) Submodule.mem_top

theorem det_sub_mem {T : Type} [CommRing T] (I : Ideal T) {N : ℕ} (A B : Matrix (Fin N) (Fin N) T)
    (h : ∀ r c, A r c - B r c ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext r c
  exact Ideal.Quotient.eq.2 (h r c)

def divSub {T R K ι : Type} [CommRing T] [CommRing R] [CommRing K] [Fintype ι] (u : T →+* R) (e : R →+* K)
    (q c : K) (α : ι → K) : Submodule T (ι → T) where
  carrier := {v | ∃ z, c * ∑ l, α l * e (u (v l)) = q * e z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro v w ⟨z, hz⟩ ⟨z', hz'⟩
    refine ⟨z + z', ?_⟩
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hz, hz']
  smul_mem' := by
    rintro t v ⟨z, hz⟩
    refine ⟨u t * z, ?_⟩
    rw [map_mul, mul_left_comm, ← hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

end ArtinGaloisProofs.DerivationAdicApproximation

namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGaloisProofs.DerivationAdicApproximation

theorem r15_2a_holds : ExcellentCoverEtaleStep := by
  intro _ hB _ p _ O _ _ m T _ _ 𝔓 _ hC hp Φ h hh hEt N x d hx hd a hyp
  obtain ⟨hdom, -, hloc, hfin, -⟩ := hC
  haveI := hdom
  haveI := hloc
  haveI := hfin
  haveI := hEt
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite (MvPowerSeries (Fin m) O) T
  obtain ⟨⟨-, hl', hcpl⟩, hinj, hunit, -⟩ := hB T 𝔓
  haveI := hl'
  haveI := hcpl
  have heT : Function.Injective Φ.eT := Φ.inj.comp (hinj hdom)
  have hne : ∀ t : T, t ≠ 0 → Φ.eT t ≠ 0 := fun t ht h0 => ht (heT (by rw [h0, map_zero]))
  have hD : ∀ i s, Φ.D i (Φ.eT (algebraMap _ T s)) = Φ.eT (algebraMap _ T (CompatibilityTheory.MvPowerSeries.pderiv O i s)) := fun i s => by
    have hs : ∀ s, Φ.eT (algebraMap _ T s) = Φ.e (Φ.σ (toHat _ s)) := fun s => by
      rw [Φ.hσ.2]; rfl
    rw [hs, hs]; exact Φ.ext i s
  choose k hk using fun i =>
    exists_pow_mul_mem h Φ.eT (hne h hh) (CompatibilityTheory.MvPowerSeries.pderiv O i) (Φ.D i) (hD i)
  let K := Finset.univ.sup k
  have hK : ∀ i t, ∃ b, Φ.eT b = Φ.eT h ^ K * Φ.D i (Φ.eT t) := fun i t => by
    obtain ⟨b, hb⟩ := hk i t
    refine ⟨h ^ (K - k i) * b, ?_⟩
    rw [map_mul, map_pow, hb, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  choose δ hδ using hK
  obtain ⟨a₀, ha₀⟩ := exists_cluster (p := p) (O := O) (m := m) a
  refine ⟨a₀, by simpa only [Cluster, IsLocalRing.ringJacobson_eq_maximalIdeal] using ha₀, fun i => ?_⟩
  let mn : (Fin N → T) → Fin (N + 1) → T := fun b l =>
    (-1) ^ (l : ℕ) * (Matrix.of fun r c => δ (i (l.succAbove c)) (b r)).det
  let α : Fin (N + 1) → Φ.𝕂 := fun l => Φ.D (i l) (Φ.e x)
  have hw : ∀ b : Fin N → T, (Φ.eT h ^ K) ^ N * Φ.wedge (Fin.cons (Φ.e x) fun r => Φ.eT (b r)) i
      = ∑ l, α l * Φ.eT (mn b l) := fun b => by
    rw [Frame.wedge, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : Φ.eT.mapMatrix (Matrix.of fun r c => δ (i (l.succAbove c)) (b r))
        = (Φ.eT h ^ K) • Matrix.submatrix (Matrix.of fun r s =>
          Φ.D (i s) ((Fin.cons (Φ.e x) fun r => Φ.eT (b r) : Fin (N + 1) → Φ.𝕂) r)) Fin.succ l.succAbove := by
      ext r c; simp [hδ]
    simp only [mn, α, map_mul, map_pow, map_neg, map_one, RingHom.map_det, this, Matrix.det_smul, Fintype.card_fin,
      Matrix.of_apply, Fin.cons_zero]
    ring
  set C := Φ.eT d * (Φ.e x)⁻¹ with hCdef
  have hc0 : C ≠ 0 := mul_ne_zero (hne d hd) (inv_ne_zero (hx.map Φ.e).ne_zero)
  have hE : ∀ n : ℕ, ∃ z, C * ∑ l, α l * Φ.eT (mn a₀ l) = (p : Φ.𝕂) ^ n * Φ.e z := by
    intro n
    refine mem_of_close (divSub (toHat 𝔓) Φ.e ((p : Φ.𝕂) ^ n) C α) (mn a₀) fun l => ?_
    obtain ⟨j, hj, hjn⟩ := frequently_atTop.1 (ha₀ (l + 1)) n
    refine ⟨mn (a j), ?_, fun q => ?_⟩
    · obtain ⟨z, hz⟩ := hyp j i
      refine ⟨toHat 𝔓 (h ^ (K * N)) * ((p : Hat 𝔓) ^ (j - n) * z), ?_⟩
      show C * ∑ l, α l * Φ.eT (mn (a j) l) = _
      rw [← hw, mul_left_comm, hz, show j = n + (j - n) by omega, pow_add, Nat.add_sub_cancel_left]
      simp only [map_mul, map_pow, map_natCast, Frame.eT, RingHom.comp_apply, pow_mul]
      ring
    · rw [← mul_sub]
      refine Ideal.mul_mem_left _ _ (det_sub_mem _ _ _ fun r c => ?_)
      simp only [Matrix.of_apply]
      have := der_pow_mem Φ.eT heT _ (Φ.D _) (δ (i (q.succAbove c))) (hδ _) (maximalIdeal T) l _
        (neg_mem (hjn r))
      rw [neg_sub] at this
      convert this using 1
      exact heT (by simp only [map_sub, hδ, mul_sub])
  choose z hz using hE
  have hp' : (p : Hat 𝔓) ∈ maximalIdeal (Hat 𝔓) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← map_natCast (toHat 𝔓), hunit]
    exact not_not.2 hp
  have hz0 : z 0 = 0 := IsHausdorff.haus' (I := maximalIdeal (Hat 𝔓)) _ fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have : z 0 = (p : Hat 𝔓) ^ n * z n := Φ.inj (by
      rw [map_mul, map_pow, map_natCast, ← hz n, hz 0, pow_zero, one_mul])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp' n)
  have := hz 0
  rw [← hw, hz0, map_zero, mul_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hc0
  · exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ (hne h hh)))

end ArtinGalois.ReciprocityTheoremAssembly

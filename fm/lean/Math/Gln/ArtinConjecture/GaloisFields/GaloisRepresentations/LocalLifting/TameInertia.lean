import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.TameCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.CommutingLift
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Lift IsLocalRing

section unip
variable {B : Type} [CommRing B] {n : ℕ}

def EntriesInIdeal₃ (J : Ideal B) (X : Matrix (Fin n) (Fin n) B) : Prop := ∀ i j, X i j ∈ J

theorem entriesInIdeal_mul {I J : Ideal B} {X Y : Matrix (Fin n) (Fin n) B} (hX : EntriesInIdeal₃ I X) (hY : EntriesInIdeal₃ J Y) :
    EntriesInIdeal₃ (I * J) (X * Y) := fun a b => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_mul (hX a c) (hY c b)

theorem entriesInIdeal_pow_sub_one {J : Ideal B} {Z : Matrix (Fin n) (Fin n) B} (hZ : EntriesInIdeal₃ J (Z - 1)) (k : ℕ) :
    EntriesInIdeal₃ J (Z ^ k - 1) := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    have e : Z ^ (k + 1) - 1 = (Z ^ k - 1) * Z + (Z - 1) := by rw [pow_succ]; noncomm_ring
    rw [e]; intro i j
    rw [Matrix.add_apply]
    exact J.add_mem (ent_mul_left ih Z i j) (hZ i j)

theorem unip_step {p : ℕ} {I : Ideal B} (hp : (p : B) ∈ I) {N : ℕ} {Z : Matrix (Fin n) (Fin n) B}
    (hZ : EntriesInIdeal₃ (I ^ (N + 1)) (Z - 1)) : EntriesInIdeal₃ (I ^ (N + 2)) (Z ^ p - 1) := by
  have hZ1 : EntriesInIdeal₃ I (Z - 1) := fun i j => Ideal.pow_le_self (by omega) (hZ i j)
  set W := ∑ i ∈ Finset.range p, (Z ^ i - 1)
  have hs : (∑ i ∈ Finset.range p, Z ^ i) = W + p • (1 : Matrix (Fin n) (Fin n) B) := by
    simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]; abel
  have e : Z ^ p - 1 = p • (Z - 1) + W * (Z - 1) := by
    rw [← geom_sum_mul, hs, add_mul, smul_mul_assoc, one_mul, add_comm]
  have hW : EntriesInIdeal₃ I W := fun i j => by
    simp only [W, Matrix.sum_apply]; exact Ideal.sum_mem _ fun k _ => entriesInIdeal_pow_sub_one hZ1 k i j
  rw [e]; intro i j
  rw [Matrix.add_apply]
  refine Ideal.add_mem _ ?_ ?_
  · rw [Matrix.smul_apply, nsmul_eq_mul, pow_succ' I (N + 1)]
    exact Ideal.mul_mem_mul hp (hZ i j)
  · have := entriesInIdeal_mul hW hZ i j
    rwa [← pow_succ'] at this

theorem unip {p : ℕ} {I : Ideal B} (hp : (p : B) ∈ I) {Z : Matrix (Fin n) (Fin n) B} (hZ : EntriesInIdeal₃ I (Z - 1))
    (N : ℕ) : EntriesInIdeal₃ (I ^ (N + 1)) (Z ^ (p ^ N) - 1) := by
  induction N with
  | zero => simpa using hZ
  | succ N ih =>
    have := unip_step hp ih
    rwa [← pow_mul, ← pow_succ] at this
end unip

theorem semidirectGL_mk_one_pow {n : ℕ} {A : Type} [CommRing A] (X : GL (Fin n) A) (k : ℕ) :
    (⟨X, 1⟩ : GeneralLinearSemidirectSign n A) ^ k = ⟨X ^ k, 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, semidirectGL_mk_mul_mk, pow_succ, one_mul]; rfl

theorem zpow_red {Δ : Type} [Group Δ] (c : Δ) (M : ℕ) (hc : c ^ M = 1) (k : ℤ) : c ^ k = c ^ (k % (M : ℤ)) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod k M]
  rw [zpow_add, zpow_mul, zpow_natCast, hc, one_zpow, one_mul]

theorem blockIdempotent_map {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (i k : Fin n) :
    eb n B i k = f (eb n A i k) := by
  simp only [eb, Matrix.diagonal_apply]; split_ifs <;> simp

theorem cong_lift {n : ℕ} {A : Type} [CommRing A] [IsLocalRing A] {J : Ideal A}
    [IsLocalRing (A ⧸ J)] {e : Matrix (Fin n) (Fin n) A} {e0 : Matrix (Fin n) (Fin n) (A ⧸ J)}
    (hmap : (Ideal.Quotient.mk J).mapMatrix e = e0) (h : Cong (Ring.jacobson (A ⧸ J)) e0 (eb n (A ⧸ J))) :
    Cong (Ring.jacobson A) e (eb n A) := fun i k => by
  have h1 := h i k
  rw [ringJacobson_eq_maximalIdeal] at h1 ⊢
  rw [← hmap, blockIdempotent_map (Ideal.Quotient.mk J) i k, RingHom.mapMatrix_apply, Matrix.map_apply, ← map_sub] at h1
  by_contra hc
  have hu := (IsLocalRing.notMem_maximalIdeal.1 hc).map (Ideal.Quotient.mk J)
  exact (mem_maximalIdeal _).1 h1 hu

theorem tame_key {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {I : Ideal A} (hpA : (p : A) ∈ I)
    {n : ℕ} {F : Fld} {P : Ideal Zb} {τ : G} (hτ : ArtinGalois.Newton.TameGen p F P τ) (ρ : G → GL (Fin p) A)
    (hρ : IsHom (loc F P) ρ) (hcont : LocalLiftingRing.Cont (loc F P) (I) ρ)
    (hun : ∀ g ∈ Ine P ⊓ Gal F, EntriesInIdeal₃ (I) ((ρ g).val - 1)) (hτp : ρ τ ^ (p ^ n) = 1)
    (t : G → ZMod (p ^ n)) (thom : ∀ a ∈ loc F P, ∀ b ∈ loc F P, t (a * b) = t a + t b) (tτ : t τ = 1)
    (tsm : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P, g ∈ Gal N → t g = 0) (j : ℕ) :
    ∀ σ ∈ Ine P ⊓ Gal F, CongrModIdealPow (I) j (ρ σ).val (ρ τ ^ (t σ).val).val := by
  intro σ hσ
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨hpn.ne'⟩
  let md := Matrix.GeneralLinearGroup.map (n := Fin p) (Ideal.Quotient.mk (I ^ j))
  let f : G → GL (Fin p) (A ⧸ I ^ j) × Multiplicative (ZMod (p ^ n)) :=
    fun g => (md (ρ g), Multiplicative.ofAdd (t g))
  have hH : ∀ g ∈ Ine P ⊓ Gal F, g ∈ loc F P := fun g hg => LocalLiftingRing.B.mem_loc_of_mem_inertia hg
  have hf : IsHom (Ine P ⊓ Gal F) f := fun a ha b hb => by
    simp only [f, hρ a (hH a ha) b (hH b hb), map_mul, thom a (hH a ha) b (hH b hb), ofAdd_add, Prod.mk_mul_mk]
  obtain ⟨U, hU, hUs⟩ := hcont j
  obtain ⟨N1, hN1, hN1U⟩ := LocalLiftingRing.nhds_Gal hU
  obtain ⟨Nt, hNt, ht0⟩ := tsm
  have sf : ArtinGalois.Newton.IsLocallyConstantOnSubgroup (Ine P ⊓ Gal F) f := ⟨N1 ⊔ Nt, AutomorphyLiftingStatement.fd_sup hN1 hNt, fun g hg u hu => by
    have hu1 : u ∈ Gal N1 := CharactersWithLocalConditions.Gal_anti le_sup_left hu.2
    have hu2 : u ∈ Gal Nt := CharactersWithLocalConditions.Gal_anti le_sup_right hu.2
    rw [hf g hg u hu.1]
    have e1 : md (ρ u) = 1 := by
      rw [← map_one md]
      refine (cg_iff_map j _ _).1 fun a b => ?_
      have := hUs u (hN1U hu1) (hH u hu.1) a b
      rwa [Matrix.sub_apply] at this
    simp only [f, e1, ht0 u (hH u hu.1) hu2, ofAdd_zero]
    exact Prod.ext (mul_one _) (mul_one _)⟩
  have tor : ∀ g ∈ Ine P ⊓ Gal F, ∃ a : ℕ, f g ^ p ^ a = 1 := fun g hg => ⟨j + n, by
    have h1 : md (ρ g) ^ p ^ (j + n) = 1 := by
      rw [← map_pow, ← map_one md]
      refine (cg_iff_map j _ _).1 fun a b => ?_
      have := unip hpA (hun g hg) (j + n) a b
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact Ideal.pow_le_pow_right (by omega) this
    have h2 : Multiplicative.ofAdd (t g) ^ p ^ (j + n) = 1 := by
      have h0 : ((p ^ (j + n) : ℕ) : ZMod (p ^ n)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p (by omega))
      rw [← ofAdd_nsmul, nsmul_eq_mul, h0, zero_mul, ofAdd_zero]
    simp only [f, Prod.pow_mk, h1, h2]; rfl⟩
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hτ.2 _ f hf sf tor σ hσ)
  have hz1 : md (ρ τ) ^ z = md (ρ σ) := congrArg Prod.fst hz
  have hz2 : z • t τ = t σ := by
    have := congrArg (fun x => Multiplicative.toAdd x.2) hz
    simpa [f] using this
  rw [tτ, zsmul_eq_mul, mul_one] at hz2
  refine (cg_iff_map j _ _).2 ?_
  change md (ρ σ) = md (ρ τ ^ (t σ).val)
  have hc : md (ρ τ) ^ (p ^ n) = 1 := by rw [← map_pow, hτp, map_one]
  rw [← hz1, zpow_red _ _ hc, map_pow, ← zpow_natCast, ← hz2, ZMod.val_intCast]

end ArtinGaloisProofs.LocalAuxiliaryPrimes

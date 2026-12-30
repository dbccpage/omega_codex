import Gln.Functoriality.SmallRank.GaloisRepresentations.FermatFibre.Weights
import Gln.Functoriality.SmallRank.GaloisRepresentations.FermatFibre.InducedForm
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
open _root_.TotallyRealModularity.D.w.FermatQuadraticExtension (CMExtensionUnramifiedAway DihedralDatumUnramifiedAway)
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

theorem inv_of_neg (h : RankTwoDworkParameters N) {z : Qb} (hz : z ^ N = 1) : z ^ (-1 : ZMod N).val = z⁻¹ := by
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow (by have := h.2; omega)] at hz
    exact zero_ne_one hz
  rw [zmod_val_neg_one_dwork h]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (by have := h.2; omega), hz])

theorem mem_gal_cyc_or_inv_on_rootsOfUnity (h : RankTwoDworkParameters N) {g : G} (hg : g ∈ Gal (K0 N 2 (N - 1))) : g ∈ Gal (cyc N) ∨ ∀ z : Qb, z ^ N = 1 → g z = z⁻¹ := by
  have := neZ h
  obtain ⟨a, ha, om⟩ := G.base_field_acts_through_subgroup N 2 (N - 1) h.1 g hg
  rcases (inA_iff_eq_one_or_neg_one h).1 ha with rfl | rfl
  · left
    refine mem_Gal_cyc.2 fun z hz => ?_
    rw [om z hz, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := h.2; omega), pow_one]
  · right
    exact fun z hz => by rw [om z hz, inv_of_neg h hz]

theorem not_cyc (h : RankTwoDworkParameters N) {g : G} (hg : ∀ z : Qb, z ^ N = 1 → g z = z⁻¹) : g ∉ Gal (cyc N) := fun m => by
  have := neZ h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have e : ζ = ζ⁻¹ := (mem_Gal_cyc.1 m ζ hζ.pow_eq_one).symm.trans (hg ζ hζ.pow_eq_one)
  have z0 : ζ ≠ 0 := hζ.ne_zero (by have := h.2; omega)
  have e2 : ζ ^ 2 = 1 := by
    rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ z0
  have := hζ.dvd_of_pow_eq_one 2 e2
  have := Nat.le_of_dvd two_pos this
  have := h.2
  omega

theorem cmExtensionUnramifiedAway_sup_cyclotomic (h : RankTwoDworkParameters N) {K : Fld} (tK : TR K) (fK : FiniteDimensional ℚ K) (hK : K0 N 2 (N - 1) ≤ K) : CMExtensionUnramifiedAway N K (K ⊔ cyc N) := by
  have N0 : 0 < N := by have := h.2; omega
  have oc : ∀ {g : G}, g ∈ Gal K → g ∉ Gal (K ⊔ cyc N) → ∀ z : Qb, z ^ N = 1 → g z = z⁻¹ := fun {g} hg n => by
    rcases mem_gal_cyc_or_inv_on_rootsOfUnity h (Gal_anti hK hg) with c | c
    · exact absurd (by rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨hg, c⟩) n
    · exact c
  refine ⟨tK, le_sup_left, fd_sup fK (fd_cyc N0), fun g hg g' hg' n n' => ?_, fun c hc m => ?_, fun P hP NP x hx => ?_⟩
  · rw [Gal_sup]
    refine Subgroup.mem_inf.2 ⟨mul_mem hg hg', mem_Gal_cyc.2 fun z hz => ?_⟩
    have w : z⁻¹ ^ N = 1 := by rw [inv_pow, hz, inv_one]
    show g (g' z) = z
    rw [oc hg' n' z hz, oc hg n _ w, inv_inv]
  · rw [Gal_sup] at m
    exact not_cyc h (fun z hz => complexConj_apply_rootOfUnity hc N0.ne' hz) (Subgroup.mem_inf.1 m).2
  · rw [Gal_sup]
    refine Subgroup.mem_inf.2 ⟨hx.2, mem_Gal_cyc.2 fun z hz => ?_⟩
    let y : Zb := ⟨z, IsIntegral.of_pow N0 (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) NP (NumberField.RingOfIntegers.ext hz) hx.1)

theorem diagonalConst_inv {A : Type} [CommRing A] (d : Fin 2 → Aˣ) (g : G) :
    (TensorProductLifting.dg (fun i (_ : G) => d i) g)⁻¹ = TensorProductLifting.dg (fun i (_ : G) => (d i)⁻¹) g := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, TensorProductLifting.diagonalCharacters_val₂, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_mul_diagonal]
  simp

theorem diagonal_conj_apply₂ {A : Type} [CommRing A] (d : Fin 2 → Aˣ) (g : G) (X : GL (Fin 2) A) (i i' : Fin 2) :
    (TensorProductLifting.dg (fun i (_ : G) => d i) g * X * (TensorProductLifting.dg (fun i (_ : G) => d i) g)⁻¹).val i i' =
      (d i : A) * X.val i i' * ((d i')⁻¹ : Aˣ) := by
  rw [diagonalConst_inv, Units.val_mul, Units.val_mul, TensorProductLifting.diagonalCharacters_val₂, TensorProductLifting.diagonalCharacters_val₂, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem tw_val {A : Type} [CommRing A] {n : ℕ} (r : Rep n A) (θ : G → Aˣ) (g : G) (i i' : Fin n) :
    (TensorProductLifting.tw r θ g).val i i' = (θ g : A) * (r g).val i i' := by
  have t : (TensorProductLifting.tw r θ g).val = (TensorProductLifting.dg (fun _ : Fin n => θ) g).val * (r g).val := rfl
  rw [t, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_mul]

theorem iso_tw {n : ℕ} {H : Subgroup G} {r r' : Rep n (Ol l)} (θ : G → (Ol l)ˣ) (h : Iso H r r') :
    Iso H (TensorProductLifting.tw r θ) (TensorProductLifting.tw r' θ) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X, fun g hg => Units.ext ?_⟩
  have c : Commute X (TensorProductLifting.dg (fun _ : Fin n => θ) g) := by
    have v : (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (θ g : Ol l) • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
      rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]
    refine Units.ext ?_
    show X.val * (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (TensorProductLifting.dg (fun _ : Fin n => θ) g).val * X.val
    rw [v]; simp
  have : TensorProductLifting.tw r' θ g = X * TensorProductLifting.tw r θ g * X⁻¹ := by
    show TensorProductLifting.dg (fun _ : Fin n => θ) g * r' g = X * (TensorProductLifting.dg (fun _ : Fin n => θ) g * r g) * X⁻¹
    rw [hX g hg]
    calc _ = (TensorProductLifting.dg (fun _ : Fin n => θ) g * X) * r g * X⁻¹ := by group
      _ = (X * TensorProductLifting.dg (fun _ : Fin n => θ) g) * r g * X⁻¹ := by rw [c.eq]
      _ = _ := by group
  rw [this]

theorem off_N {P : Ideal Zb} (hP : P.IsMaximal) {N : ℕ} (N0 : N ≠ 0) (h : ∀ p ∈ N.primeFactors, (p : Zb) ∉ P) : (N : Zb) ∉ P := by
  induction N using Nat.recOnMul with
  | zero => exact absurd rfl N0
  | one => simpa using fun m => hP.ne_top ((Ideal.eq_top_iff_one _).2 m)
  | prime p hp => exact h p (by simp [hp.primeFactors])
  | mul a b ha hb =>
    have a0 : a ≠ 0 := left_ne_zero_of_mul N0
    have b0 : b ≠ 0 := right_ne_zero_of_mul N0
    rw [Nat.cast_mul]
    intro m
    rcases hP.isPrime.mem_or_mem m with m | m
    · exact ha a0 (fun p hp => h p (Nat.primeFactors_mono (Dvd.intro _ rfl) N0 hp)) m
    · exact hb b0 (fun p hp => h p (Nat.primeFactors_mono (Dvd.intro_left _ rfl) N0 hp)) m

end TotallyRealModularity.D.w

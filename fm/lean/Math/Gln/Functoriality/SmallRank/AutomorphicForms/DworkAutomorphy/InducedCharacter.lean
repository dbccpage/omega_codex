import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CyclotomicCyclicStep
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

lemma u_ne (par : Par N n u) (j : ℕ) : (u : ZMod N) ^ j ≠ 0 := fun e => by
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  have h6 : ((u : ZMod N) ^ j) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]
  rw [e, zero_pow par.np.ne_zero] at h6
  have : Fact (1 < N) := ⟨by have := par.three; omega⟩
  exact zero_ne_one h6

lemma a_ne (par : Par N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (k : ZMod N) : lab N n u k + b ≠ 0 := fun e => by
  obtain ⟨j, hjn, hj⟩ := hb
  have e1 : lab N n u k = (u : ZMod N) ^ j := by rw [← hj]; exact eq_neg_of_add_eq_zero_left e
  unfold lab at e1
  split_ifs at e1 with h
  · exact u_ne par j e1.symm
  · exact h (.inr ⟨j, hjn, e1⟩)

lemma a_sum (par : Par N n u) (hN : N.Prime) (b : ZMod N) :
    ∑ i : Fin N, (lab N n u (i.val : ZMod N) + b) = 0 := by
  have : NeZero N := ⟨hN.ne_zero⟩
  rw [Finset.sum_add_distrib, M.TwistedCountIntegrality.sum_fin par]
  simp

lemma hom_conj {H : Subgroup G} {A : Type} [CommGroup A] {θ : G → A} (hθ : IsHom H θ) {m y : G}
    (hm : m ∈ H) (hy : y ∈ H) : θ (m * y * m⁻¹) = θ y := by
  have h1 : θ 1 = 1 := by
    have := hθ 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : θ m * θ m⁻¹ = 1 := by rw [← hθ _ hm _ (inv_mem hm), mul_inv_cancel, h1]
  rw [hθ _ (mul_mem hm hy) _ (inv_mem hm), hθ _ hm _ hy, mul_comm (θ m), mul_assoc, h2, mul_one]

lemma kummerCocycle_conj_eq_inv {t γ : Qb} {c g : G} (hN : 0 < N) (hc : GreenbergWilesCohomology.Conj c) (ht : ∀ c', GreenbergWilesCohomology.Conj c' → c' t = t) (t0 : t ≠ 0)
    (hγ : γ ^ N = t) (hgt : g t = t) (hg : g ∈ Gal (cyc N)) :
    (c * g * c⁻¹) γ / γ = (g γ / γ)⁻¹ ∧ (g γ / γ) ^ N = 1 := by
  have γ0 : γ ≠ 0 := fun e => t0 (by rw [← hγ, e, zero_pow hN.ne'])
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hz : (g γ / γ) ^ N = 1 := by rw [div_pow, ← map_pow, hγ, hgt, div_self t0]
  refine ⟨?_, hz⟩
  set z := g γ / γ with hzd
  have gγ : g γ = z * γ := by rw [hzd]; field_simp
  have z0 : z ≠ 0 := fun e => by rw [e, zero_pow hN.ne'] at hz; exact zero_ne_one hz
  set γ' := c γ with hγ'
  have hγ'0 : γ' ≠ 0 := by simpa [hγ'] using γ0
  have hξ : (γ' / γ) ^ N = 1 := by rw [div_pow, hγ', ← map_pow, hγ, ht c hc, div_self t0]
  have gγ' : g γ' = z * γ' := by
    have e1 : γ' = (γ' / γ) * γ := by field_simp
    have e2 : g (γ' / γ) = γ' / γ := mem_Gal_cyc.1 hg _ hξ
    calc g γ' = g ((γ' / γ) * γ) := by rw [← e1]
      _ = (γ' / γ) * (z * γ) := by rw [map_mul, e2, gγ]
      _ = z * γ' := by field_simp
  have cc : c (c γ) = γ := by
    have := congrArg (fun f : G => f γ) (hf.conj_sq hc)
    simpa [AlgEquiv.mul_apply] using this
  have cz : c z = z⁻¹ := SolubleExtensionTower.conj_root hc hN hz
  have : (c * g * c⁻¹) γ = z⁻¹ * γ := by
    rw [ci, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hγ', gγ', map_mul, cz, hγ', cc]
  rw [this]
  field_simp

lemma inducing_char_conj_dual_prime {jl : Qb →+* Ql l} (J : Jac l jl) (par : Par N n u) (hN : N.Prime) (hlN : ¬ l ∣ N)
    (hK0 : K0 N n u ≤ K) (fM : Fd (K ⊔ cyc N)) {t : Qb} (htK : t ∈ kp K) (t0 : t ≠ 0)
    {θ χ : G → (Ol l)ˣ} {b e : ZMod N} (hb : MemPowersMod N n u (-b)) (hθ : IsRep (Gal (K ⊔ cyc N)) (c1 θ))
    (hform : ∀ γ : Qb, γ ^ N = t → ∀ g ∈ Gal (K ⊔ cyc N), ((θ g : Ol l) : Ql l) =
        ((J.th N N (fun i => lab N n u (i.val : ZMod N) + b) g : Ol l) : Ql l) * jl (g γ / γ) ^ e.val)
    (hχd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) :
    ∀ s ∈ Gal (kp (K ⊔ cyc N)), s ∉ Gal (K ⊔ cyc N) → ∀ g ∈ Gal (K ⊔ cyc N),
      eps l g ^ (2 * hf n) * ((((θ g * χ g : (Ol l)ˣ) : Ol l) : Ql l) *
        (((θ (s * g * s⁻¹) * χ (s * g * s⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) = 1 := by
  intro s hs hsM g hg
  set a : Fin N → ZMod N := fun i => lab N n u (i.val : ZMod N) + b with ha
  have : Fact N.Prime := ⟨hN⟩
  have hθh := hi.c1_hom hθ
  obtain ⟨c, hc⟩ := hu.conj_ex
  have hcM : c ∉ Gal (K ⊔ cyc N) := fM.1.cx c hc
  have hcp : c ∈ Gal (kp (K ⊔ cyc N)) := hu.conj_mem hc
  have hm : s * c ∈ Gal (K ⊔ cyc N) := fM.1.two s hs c hcp hsM hcM
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hy : c * g * c⁻¹ ∈ Gal (K ⊔ cyc N) := by
    have := hf.inv_conj_mem_gal_of_fd fM (inv_mem hcp) hg
    simpa using this
  have e1 : s * g * s⁻¹ = (s * c) * (c * g * c⁻¹) * (s * c)⁻¹ := by
    have : c * c = 1 := hf.conj_sq hc
    rw [ci]
    simp only [mul_inv_rev, ci, mul_assoc]
    rw [← mul_assoc c c, this, one_mul, ← mul_assoc c c, this, one_mul]
  have hgc : g ∈ Gal (cyc N) := Gal_sup_le_right hg
  have hgK : g ∈ Gal K := Gal_sup_le_left hg
  have tK : t ∈ K := (inf_le_left : kp K ≤ K) htK
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq t hN.pos
  obtain ⟨k1, hz⟩ := kummerCocycle_conj_eq_inv hN.pos hc (hf.mem_maximalRealSubfield_iff₂.1 htK).2 t0 hγ (mem_Gal.1 hgK t tK) hgc
  have hsK : s ∉ Gal K := fun h => hsM (key_fd par hN hK0 hs h)
  have hχ := hχd s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs) hsK g hgK
  have h2 : 2 ≤ N := hN.two_le
  have d := J.dual N N a hN.pos hlN h2 (fun i => a_ne par hb _) (a_sum par hN b) g hgc
  have cj := J.conj N N a hN.pos hlN h2 (fun i => a_ne par hb _) (a_sum par hN b) c hc g hgc
  rw [cj] at d
  have hsθ : θ (s * g * s⁻¹) = θ (c * g * c⁻¹) := by rw [e1]; exact hom_conj hθh hm hy
  have f1 := hform γ hγ g hg
  have f2 := hform γ hγ _ hy
  rw [k1] at f2
  have z0 : jl (g γ / γ) ≠ 0 := by
    intro e0
    have := congrArg jl hz
    rw [map_pow, e0, zero_pow hN.ne_zero, map_one] at this
    exact zero_ne_one this
  have hnN : n + 1 ≤ N := by
    have h1 : n ∣ N - 1 := by
      have := ZMod.orderOf_dvd_card_sub_one (p := N) (a := (u : ZMod N)) (by simpa using u_ne par 1)
      rwa [par.ord] at this
    have h3 := par.three
    have h0 : 0 < N - 1 := by omega
    have := Nat.le_of_dvd h0 h1
    omega
  have odd : Odd n := par.np.odd_of_ne_two par.n2
  have e2 : (2 * hf n : ℤ) = ((n - 1 : ℕ) : ℤ) := by
    obtain ⟨k, rfl⟩ := odd
    simp [hf]
  rw [e2, zpow_natCast, hsθ]
  have n0 := par.np.pos
  have e3 : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e3, pow_add] at d
  have hk : (jl (g γ / γ)) ^ e.val * (jl (g γ / γ)⁻¹) ^ e.val = 1 := by
    rw [map_inv₀, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ z0)]
  simp only [Units.val_mul, MulMemClass.coe_mul] at *
  rw [f1, f2]
  generalize ((J.th N N a g : Ol l) : Ql l) = T at d ⊢
  generalize ((J.th N N a (c * g * c⁻¹) : Ol l) : Ql l) = T' at d ⊢
  generalize jl (g γ / γ) ^ e.val = A at hk ⊢
  generalize jl (g γ / γ)⁻¹ ^ e.val = B at hk ⊢
  generalize ((χ g : Ol l) : Ql l) = X at hχ ⊢
  generalize ((χ (s * g * s⁻¹) : Ol l) : Ql l) = Y at hχ ⊢
  generalize eps l g ^ (n - 1) = E1 at d ⊢
  generalize eps l g ^ (N - n - 1) = E2 at d hχ
  linear_combination (E1 * T * T' * A * B) * hχ + (E1 * T * T' * E2) * hk + d

lemma rep_mul {H H' : Subgroup G} {θ χ : G → (Ol l)ˣ} (hle : H' ≤ H) (hθ : IsRep H' (c1 θ)) (hχ : IsRep H (c1 χ)) :
    IsRep H' (c1 fun g => θ g * χ g) := by
  have e : (c1 fun g => θ g * χ g) = TensorProductLifting.tw (c1 θ) χ := by
    funext g
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    obtain rfl : i = j := Subsingleton.elim _ _
    simp [TensorProductLifting.tw, TensorProductLifting.dg, mul_comm]
  rw [e]
  exact AutomorphicRepresentationsGL.rep_tw hθ (TensorProductLifting.isRep_diagonalCharacters_iff.1 (hu.isRep_mono hle hχ) 0)

variable {M : Fld} {σ : Fin n → G} {θ χ : G → (Ol l)ˣ} {W0 W₁ : Rep n (Ol l)}

lemma ind_tw (hχ : IsHom (Gal K) χ) (hMK : Gal M ≤ Gal K) (hσ : ∀ i, σ i ∈ Gal K) (I : TensorProductLifting.IsInd K M σ θ W0)
    (I1 : TensorProductLifting.IsInd K M σ (fun g => θ g * χ g) W₁) {g : G} (hg : g ∈ Gal K) :
    TensorProductLifting.tw W0 χ g = TensorProductLifting.dg (fun i _ => χ (σ i)) 1 * W₁ g * (TensorProductLifting.dg (fun i _ => χ (σ i)) 1)⁻¹ := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  have hD : ((TensorProductLifting.dg (fun i _ => χ (σ i)) (1 : G) : GL (Fin n) (Ol l))⁻¹).val =
      Matrix.diagonal fun i => ((χ (σ i))⁻¹ : (Ol l)ˣ).val := rfl
  have hD' : (TensorProductLifting.dg (fun i _ => χ (σ i)) (1 : G) : GL (Fin n) (Ol l)).val =
      Matrix.diagonal fun i => (χ (σ i)).val := rfl
  rw [Units.val_mul, Units.val_mul, hD, hD', Matrix.mul_diagonal, Matrix.diagonal_mul, I1 g hg i j]
  have hT : (TensorProductLifting.tw W0 χ g).val i j = (χ g).val * (W0 g).val i j := by
    simp [TensorProductLifting.tw, TensorProductLifting.dg, Matrix.diagonal_mul]
  rw [hT, I g hg i j]
  split_ifs with h
  · have hx : χ ((σ i)⁻¹ * g * σ j) = (χ (σ i))⁻¹ * χ g * χ (σ j) := by
      have h1 : χ (σ i) * χ (σ i)⁻¹ = 1 := by
        rw [← hχ _ (hσ i) _ (inv_mem (hσ i)), mul_inv_cancel]
        have := hχ 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at this
        exact mul_eq_left.1 this.symm
      rw [hχ _ (mul_mem (inv_mem (hσ i)) hg) _ (hσ j), hχ _ (inv_mem (hσ i)) _ hg]
      rw [eq_inv_of_mul_eq_one_right h1]
    rw [Units.val_mul, hx]
    simp only [Units.val_mul]
    have a1 : (χ (σ i)).val * ((χ (σ i))⁻¹).val = 1 := by simp
    have a2 : (χ (σ j)).val * ((χ (σ j))⁻¹).val = 1 := by simp
    linear_combination (-(χ g).val * (θ ((σ i)⁻¹ * g * σ j)).val * (χ (σ j)).val * ((χ (σ j))⁻¹).val) * a1 +
      (-(χ g).val * (θ ((σ i)⁻¹ * g * σ j)).val) * a2
  · simp

lemma iso_tw (hχ : IsHom (Gal K) χ) (hMK : Gal M ≤ Gal K) (hσ : ∀ i, σ i ∈ Gal K) (I : TensorProductLifting.IsInd K M σ θ W0)
    (I1 : TensorProductLifting.IsInd K M σ (fun g => θ g * χ g) W₁) {R : Rep n (Ol l)} {X : GL (Fin n) (Ol l)}
    (hX : ∀ g ∈ Gal K, R g = X * W0 g * X⁻¹) : Iso (Gal K) W₁ (TensorProductLifting.tw R χ) := by
  refine ⟨X * TensorProductLifting.dg (fun i _ => χ (σ i)) 1, fun g hg => ?_⟩
  have h1 : TensorProductLifting.tw R χ g = X * TensorProductLifting.tw W0 χ g * X⁻¹ := by
    apply Units.ext
    have hs : (TensorProductLifting.dg (fun _ => χ) g : GL (Fin n) (Ol l)).val = (χ g).val • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
      refine Matrix.ext fun i j => ?_
      simp [TensorProductLifting.dg, Matrix.diagonal_apply, Matrix.one_apply]
    simp only [TensorProductLifting.tw, Units.val_mul, hX g hg, hs]
    simp [Matrix.mul_assoc]
  rw [h1, ind_tw hχ hMK hσ I I1 hg]
  group

def tch (σ : Fin n → G) (ϕ : G → (Ol l)ˣ) : Fin n → G → (Ol l)ˣ := fun i h => ϕ ((σ i)⁻¹ * h * σ i)

lemma W_diag {ϕ : G → (Ol l)ˣ} (hMK : Gal M ≤ Gal K) (hcn : Gal M ≤ Gal (cyc N)) (hσ : ∀ i, σ i ∈ Gal K)
    (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M)
    (hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j) (I1 : TensorProductLifting.IsInd K M σ ϕ W₁) {g : G}
    (hg : g ∈ Gal M) : W₁ g = TensorProductLifting.dg (tch σ ϕ) g := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  have hd : (TensorProductLifting.dg (tch σ ϕ) g : GL (Fin n) (Ol l)).val = Matrix.diagonal fun i => (tch σ ϕ i g).val := rfl
  rw [hd]
  by_cases h : i = j
  · subst h
    have hm : (σ i)⁻¹ * g * σ i ∈ Gal M := by simpa using hnor _ (inv_mem (hσ i)) g hg
    rw [I1 g (hMK hg) i i, if_pos hm]
    simp [tch]
  · rw [FrobeniusMonomialShape.diag_cyc hcn hinj I1 (hMK hg) (hcn hg) i j h]
    simp [Matrix.diagonal_apply, h]

end CyclotomicCyclicStep
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime]

def uc (j : Qb →+* Ql l) (a : G → (Ol l)ˣ) : PadicHodge.Γ l → (Ql l)ˣ := fun γ =>
  Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom (a (PadicHodge.res j γ))

lemma pullback_diagonalRep (j : Qb →+* Ql l) (a : Fin n → G → (Ol l)ˣ) :
    PadicHodge.localPullbackRep j (TensorProductLifting.dg a) = PadicHodge.dgL fun i => uc j (a i) := by
  funext γ
  apply Units.ext
  refine Matrix.ext fun x y => ?_
  simp [PadicHodge.localPullbackRep, PadicHodge.dgL, uc, gen, TensorProductLifting.dg, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma res_comp (j : Qb →+* Ql l) (σ : G) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp (σ : Qb →+* Qb)) γ = σ⁻¹ * PadicHodge.res j γ * σ := by
  refine AlgEquiv.ext fun x => ?_
  have h1 := PadicHodge.res_spec (j.comp (σ : Qb →+* Qb)) γ x
  have h2 := PadicHodge.res_spec j γ (σ x)
  have h3 : σ (PadicHodge.res (j.comp (σ : Qb →+* Qb)) γ x) = PadicHodge.res j γ (σ x) := by
    apply j.injective
    rw [h2]
    simpa using h1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h3, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

lemma localSubgroup_comp_conj₂ {K M : Fld} {j : Qb →+* Ql l} {σ : G} {P : Ideal Zb} (hσ : σ ∈ Gal K) (hMK : Gal M ≤ Gal K)
    (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M) :
    PadicHodge.localGaloisComap (j.comp (σ : Qb →+* Qb)) M (σ⁻¹ • P) = PadicHodge.localGaloisComap j M P := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, res_comp]
  set r := PadicHodge.res j γ
  have D : σ⁻¹ * r * σ ∈ Dec (σ⁻¹ • P) ↔ r ∈ Dec P := by
    simp only [Dec, MulAction.mem_stabilizer_iff, mul_smul, smul_inv_smul, smul_left_cancel_iff]
  have Gm : σ⁻¹ * r * σ ∈ Gal M ↔ r ∈ Gal M := ⟨fun h => by
    simpa [mul_assoc] using hnor σ hσ _ h, fun h => by simpa using hnor _ (inv_mem hσ) r h⟩
  simp only [AutomorphyLiftingStatement.loc, Subgroup.mem_inf, D, Gm]

lemma ind_comp {j : Qb →+* Ql l} {P : Ideal Zb} (hj : PadicHodge.Ind j P) (σ : G) :
    PadicHodge.Ind (j.comp (σ : Qb →+* Qb)) (σ⁻¹ • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hj]
  rfl

lemma ind_uniq {j : Qb →+* Ql l} {P P' : Ideal Zb} (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j P') : P = P' :=
  Ideal.ext fun x => by rw [h x, h' x]

variable {K M : Fld} {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

theorem loc_dat (hL : PadicHodge.T.HodgeTateDeRhamProperties l) (hT : PadicHodge.T.Trans l) (fM : FiniteDimensional ℚ M) (hMK : Gal M ≤ Gal K)
    (hiso : Iso (Gal K) W₁ R) (hdiag : ∀ g ∈ Gal M, W₁ g = TensorProductLifting.dg (tch σ ϕ) g)
    {P : Ideal Zb} {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P)
    (hcr : PadicHodge.D.cris n l K P R) (hdr : PadicHodge.D.dR n l K P R (eta l n)) (hK : FiniteDimensional ℚ K) :
    (∀ i, PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun _ : Fin 1 => uc j (tch σ ϕ i)) ∧
      PadicHodge.DeR (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun _ : Fin 1 => uc j (tch σ ϕ i))) ∧
    PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun i => uc j (tch σ ϕ i)) 1 (Finset.univ.val.map fun i : Fin n => (i.val : ℤ)) ∧
    IsOpen (PadicHodge.localGaloisComap j M P : Set (PadicHodge.Γ l)) := by
  obtain ⟨Y, hY⟩ := hiso
  have op := (hT.op P j M hj fM).1
  have cr : PadicHodge.Crys (PadicHodge.localGaloisComap j K P) (PadicHodge.localPullbackRep j R) := hcr.2 j hj
  have dR := hdr.2 j hj
  have key : ∀ g ∈ PadicHodge.localGaloisComap j M P, PadicHodge.dgL (fun i => uc j (tch σ ϕ i)) g =
      gn Y⁻¹ * PadicHodge.localPullbackRep j R ((1 : PadicHodge.Γ l)⁻¹ * g * 1) * (gn Y⁻¹)⁻¹ := fun g hg => by
    have hgM : PadicHodge.res j g ∈ Gal M := hg.2
    have e : PadicHodge.localPullbackRep j (TensorProductLifting.dg (tch σ ϕ)) g = PadicHodge.dgL (fun i => uc j (tch σ ϕ i)) g := by rw [pullback_diagonalRep]
    rw [← e]
    simp only [inv_one, one_mul, mul_one, PadicHodge.localPullbackRep, gen, gn]
    rw [← hdiag _ hgM, hY _ (hMK hgM)]
    simp only [map_mul, map_inv]
    group
  have rs := hL.res n (PadicHodge.localGaloisComap j K P) (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j R) (PadicHodge.dgL fun i => uc j (tch σ ϕ i))
    (gn Y⁻¹) 1 op (fun g hg => by simpa using (show g ∈ PadicHodge.localGaloisComap j K P from ⟨hg.1, hMK hg.2⟩)) key
  have c' := rs.1 cr
  have d' := rs.2.2.1 dR.1
  have ht := rs.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ dR.1)
  have dg := hL.diag n _ (fun i => uc j (tch σ ϕ i)) op
  refine ⟨fun i => ⟨dg.1.1 c' i, dg.2.1.1 d' i⟩, ?_, op⟩
  refine (ht.2 1 _).1 ?_
  rw [mul_one]
  exact dR.2

theorem ht_data (hL : PadicHodge.T.HodgeTateDeRhamProperties l) (hT : PadicHodge.T.Trans l) (fK : FiniteDimensional ℚ K)
    (fM : FiniteDimensional ℚ M) (hMK : Gal M ≤ Gal K) (hn : 0 < n) (hσK : ∀ i, σ i ∈ Gal K)
    (hσ0 : σ ⟨0, hn⟩ = 1) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M)
    (hϕ : IsRep (Gal M) (c1 ϕ)) (hiso : Iso (Gal K) W₁ R) (hdiag : ∀ g ∈ Gal M, W₁ g = TensorProductLifting.dg (tch σ ϕ) g)
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R (eta l n)) :
    ∃ w : (Qb →+* Ql l) → ℤ,
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (c1 ϕ) ∧
        PadicHodge.D.dR 1 l M P (c1 ϕ) fun j => {w j}) ∧
      ∀ j : Qb →+* Ql l, (Finset.univ.val.map fun i => w (j.comp (σ i : Qb →+* Qb))) =
        Finset.univ.val.map fun i : Fin n => (i.val : ℤ) := by
  have pull : ∀ (j : Qb →+* Ql l) (a : G → (Ol l)ˣ), PadicHodge.localPullbackRep j (c1 a) = PadicHodge.dgL fun _ : Fin 1 => uc j a :=
    fun j a => pullback_diagonalRep j fun _ => a
  have t0 : ∀ j, uc j (tch σ ϕ ⟨0, hn⟩) = uc j ϕ := fun j => by
    funext γ
    simp [uc, tch, hσ0]
  have ex : ∀ j : Qb →+* Ql l, ∃ a : ℤ, ∀ P : Ideal Zb, PadicHodge.Ind j P →
      PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (c1 ϕ)) 1 {a} := fun j => by
    obtain ⟨P, hP, hl, hj⟩ := hT.ind j
    obtain ⟨hc, hd⟩ := hloc P hP hl
    obtain ⟨h1, -, -⟩ := loc_dat hL hT fM hMK hiso hdiag hj hc hd fK
    have h2 := (h1 ⟨0, hn⟩).2
    rw [t0] at h2
    obtain ⟨-, h3⟩ := hL.hodgeTateOfDeRham _ _ _ h2
    obtain ⟨m, hm, h4⟩ := h3 1
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hm
    refine ⟨a, fun P' hj' => ?_⟩
    rw [← ind_uniq hj hj', pull]
    exact h4
  choose w hw using ex
  refine ⟨w, fun P hP hl => ?_, fun j => ?_⟩
  · obtain ⟨hc, hd⟩ := hloc P hP hl
    have lc : PadicHodge.Loc l M P (c1 ϕ) := ⟨fM, hP, hl, hϕ.mono inf_le_right⟩
    refine ⟨⟨lc, fun j hj => ?_⟩, lc, fun j hj => ⟨?_, hw j P hj⟩⟩
    all_goals
      obtain ⟨h1, -, -⟩ := loc_dat hL hT fM hMK hiso hdiag hj hc hd fK
      have h2 := h1 ⟨0, hn⟩
      rw [t0] at h2
      rw [pull]
    · exact h2.1
    · exact h2.2
  · obtain ⟨P, hP, hl, hj⟩ := hT.ind j
    obtain ⟨hc, hd⟩ := hloc P hP hl
    obtain ⟨h1, h2, op⟩ := loc_dat hL hT fM hMK hiso hdiag hj hc hd fK
    have hi : ∀ i, PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.dgL fun _ : Fin 1 => uc j (tch σ ϕ i)) 1 {w (j.comp (σ i : Qb →+* Qb))} :=
      fun i => by
        have h3 := hw _ _ (ind_comp hj (σ i))
        rw [localSubgroup_comp_conj₂ (hσK i) hMK hnor, pull] at h3
        have e : uc (j.comp (σ i : Qb →+* Qb)) ϕ = uc j (tch σ ϕ i) := by
          funext γ
          simp [uc, tch, res_comp]
        rwa [e] at h3
    have h4 := (hL.diag n _ (fun i => uc j (tch σ ϕ i)) op).2.2 1 (fun i => w (j.comp (σ i : Qb →+* Qb)))
      fun i => ⟨hL.hodgeTateOfDeRham _ _ _ (h1 i).2, hi i⟩
    exact Multiset.ext.2 fun i => by rw [h4 i, h2 i]

end CyclotomicCyclicStep
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

lemma actsOnRootsOfUnityByPow_pow_of_prime {g : G} {a : ZMod N} (hN : N.Prime) (hg : ActsOnRootsOfUnityByPow N g a) (k : ℕ) : ActsOnRootsOfUnityByPow N (g ^ k) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact actsByPow_one_of_mem_gal_cyclotomic_prime hN (one_mem _)
  | succ k ih => rw [pow_succ, pow_succ]; exact actsOnRootsOfUnityByPow_mul₂ hN.pos ih hg

lemma pow_rep (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) {g₀ g : G} (h₀ : g₀ ∈ Gal K)
    (hne : g₀ ∉ Gal (K ⊔ cyc N)) (hg : g ∈ Gal K) : ∃ k : ℕ, (g₀ ^ k)⁻¹ * g ∈ Gal (K ⊔ cyc N) := by
  have : Fact N.Prime := ⟨hN⟩
  have : NeZero n := ⟨par.np.ne_zero⟩
  obtain ⟨i₀, hi₀⟩ := ex_i par hN hK0 h₀
  obtain ⟨i, hi⟩ := ex_i par hN hK0 hg
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  set a : ZMod N := (u : ZMod N) ^ i₀.val with ha
  have a1 : a ≠ 1 := fun e => hne (mem_Gal_sup.2 ⟨h₀, mem_gal_cyclotomic_of_actsByPow_one_prime hN (e ▸ hi₀)⟩)
  have an : a ^ n = 1 := by rw [ha, ← pow_mul, mul_comm, pow_mul, h5, one_pow]
  have ao : orderOf a = n := by
    rcases (Nat.dvd_prime par.np).1 (orderOf_dvd_of_pow_eq_one an) with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) a1
    · exact h
  have hp : IsPrimitiveRoot a n := ao ▸ IsPrimitiveRoot.orderOf a
  obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one (ξ := (u : ZMod N) ^ i.val)
    (by rw [← pow_mul, mul_comm, pow_mul, h5, one_pow])
  refine ⟨k, mem_Gal_sup.2 ⟨mul_mem (inv_mem (pow_mem h₀ k)) hg, mem_Gal_cyc.2 fun z hz => ?_⟩⟩
  have h1 := actsOnRootsOfUnityByPow_pow_of_prime hN hi₀ k z hz
  have h2 := hi z hz
  rw [AlgEquiv.mul_apply, h2, ← hk, ← h1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

lemma inertia_le_gal_cyclotomic_prime {P : Ideal Zb} (hP : P.IsMaximal) (hN : N.Prime) (hNP : (N : Zb) ∉ P) : Ine P ≤ Gal (cyc N) :=
  fun g hg => mem_Gal_cyc.2 fun z hz => by
    have := hP.isPrime
    let y : Zb := ⟨z, IsIntegral.of_pow hN.pos (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) hNP (NumberField.RingOfIntegers.ext hz) hg)

variable {M : Fld} {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

lemma one_ind (hn : 0 < n) (hσ0 : σ ⟨0, hn⟩ = 1) (I1 : TensorProductLifting.IsInd K M σ ϕ W₁) {g : G} (hg : g ∈ Gal K)
    (h : W₁ g = 1) : g ∈ Gal M ∧ ϕ g = 1 := by
  have e := I1 g hg ⟨0, hn⟩ ⟨0, hn⟩
  rw [h, hσ0] at e
  simp only [inv_one, one_mul, mul_one, Units.val_one, Matrix.one_apply_eq] at e
  by_cases hM : g ∈ Gal M
  · refine ⟨hM, Units.ext ?_⟩
    rw [if_pos hM] at e
    exact e.symm
  · rw [if_neg hM] at e
    exact absurd e one_ne_zero

lemma one_iso {H : Subgroup G} (hiso : Iso H W₁ R) {g : G} (hg : g ∈ H) (h : R g = 1) : W₁ g = 1 := by
  obtain ⟨Y, hY⟩ := hiso
  have := hY g hg
  rw [h] at this
  have h2 : Y * W₁ g = Y := by
    have := congrArg (· * Y) this
    simpa using this.symm
  simpa using h2

lemma conj_all (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) {P : Ideal Zb} {g₀ : G}
    (hσ : ∀ i, σ i ∈ Gal K) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ cyc N), g * x * g⁻¹ ∈ Gal (K ⊔ cyc N))
    (hϕ : IsHom (Gal (K ⊔ cyc N)) ϕ) (h₀ : g₀ ∈ loc K P) (hne : g₀ ∉ Gal (K ⊔ cyc N))
    (hc : ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), ϕ (g₀⁻¹ * h * g₀) = ϕ h) :
    ∀ i, ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), tch σ ϕ i h = ϕ h := by
  have hgK : g₀ ∈ Gal K := h₀.2
  have step : ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), g₀⁻¹ * h * g₀ ∈ Ine P ⊓ Gal (K ⊔ cyc N) := fun h hh => by
    have e : g₀ • P = P := h₀.1
    refine ⟨hf.inv_conj_mem_inertia_of_smul (e.symm ▸ hh.1), ?_⟩
    simpa using hnor _ (inv_mem hgK) h hh.2
  have ind : ∀ k : ℕ, ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), (g₀ ^ k)⁻¹ * h * g₀ ^ k ∈ Ine P ⊓ Gal (K ⊔ cyc N) ∧
      ϕ ((g₀ ^ k)⁻¹ * h * g₀ ^ k) = ϕ h := by
    intro k
    induction k with
    | zero => intro h hh; simpa using hh
    | succ k ih =>
      intro h hh
      obtain ⟨h1, h2⟩ := ih h hh
      have e : (g₀ ^ (k + 1))⁻¹ * h * g₀ ^ (k + 1) = g₀⁻¹ * ((g₀ ^ k)⁻¹ * h * g₀ ^ k) * g₀ := by
        rw [pow_succ]; group
      rw [e]
      exact ⟨step _ h1, (hc _ h1).trans h2⟩
  intro i h hh
  obtain ⟨k, hk⟩ := pow_rep par hN hK0 hgK hne (hσ i)
  obtain ⟨h1, h2⟩ := ind k h hh
  have e : (σ i)⁻¹ * h * σ i = ((g₀ ^ k)⁻¹ * σ i)⁻¹ * ((g₀ ^ k)⁻¹ * h * g₀ ^ k) * ((g₀ ^ k)⁻¹ * σ i)⁻¹⁻¹ := by
    group
  simp only [tch]
  rw [e, hom_conj hϕ (inv_mem hk) h1.2, h2]

lemma ne_conj (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {ϑ : G → ℂˣ}
    (hσ : ∀ i, σ i ∈ Gal K) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ cyc N), g * x * g⁻¹ ∈ Gal (K ⊔ cyc N))
    (hϕ : IsHom (Gal (K ⊔ cyc N)) ϕ) (hP : P.IsMaximal) (hNP : (N : Zb) ∉ P) (hiso : Iso (Gal K) W₁ R)
    (hdiag : ∀ g ∈ Gal (K ⊔ cyc N), W₁ g = TensorProductLifting.dg (tch σ ϕ) g)
    (hT : Tm K P N ϑ) (hord : orderOf (GaloisComparison.qq K P : ZMod N) = n)
    (hI : InT ι K P R (charPowerOrbit n (GaloisComparison.qq K P) ϑ)) :
    ∀ g ∈ loc K P, g ∉ Gal (K ⊔ cyc N) → ∃ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), ϕ (g⁻¹ * h * g) ≠ ϕ h := by
  intro g₀ h₀ hne
  by_contra hcon
  push Not at hcon
  have all := conj_all par hN hK0 hσ hnor hϕ h₀ hne hcon
  obtain ⟨h, hh, ho⟩ := hT.2.2.2
  have hhM : h ∈ Ine P ⊓ Gal (K ⊔ cyc N) := ⟨hh.1, mem_Gal_sup.2 ⟨hh.2, inertia_le_gal_cyclotomic_prime hP hN hNP hh.1⟩⟩
  have hW : (W₁ h).val = ((ϕ h : (Ol l)ˣ) : Ol l) • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
    rw [hdiag h hhM.2]
    refine Matrix.ext fun i j => ?_
    have hd : (TensorProductLifting.dg (tch σ ϕ) h : GL (Fin n) (Ol l)).val = Matrix.diagonal fun i => (tch σ ϕ i h).val := rfl
    rw [hd, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, all i h hhM]
    split_ifs <;> simp
  obtain ⟨Y, hY⟩ := hiso
  obtain ⟨χ', Y₂, hm, hd⟩ := hI
  have hR : (R h).val = ((ϕ h : (Ol l)ˣ) : Ol l) • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
    rw [hY h hh.2, Units.val_mul, Units.val_mul, hW]
    simp
  have hS : (Y₂ * gen R h * Y₂⁻¹).val = (((ϕ h : (Ol l)ˣ) : Ol l) : Ql l) • (1 : Matrix (Fin n) (Fin n) (Ql l)) := by
    have : (gen R h).val = (((ϕ h : (Ol l)ˣ) : Ol l) : Ql l) • (1 : Matrix (Fin n) (Fin n) (Ql l)) := by
      refine Matrix.ext fun i j => ?_
      simp only [gen, Matrix.GeneralLinearGroup.val_map_apply, hR]
      simp [Matrix.one_apply]
      split_ifs <;> simp
    simp [Units.val_mul, this]
  have ev : ∀ i, χ' i h = ι (((ϕ h : (Ol l)ˣ) : Ol l) : Ql l) := fun i => by
    have e := congrFun (congrFun (hd h hh) i) i
    rw [hS] at e
    simpa using e.symm
  have n1 : 1 < n := par.np.one_lt
  have mem : ∀ j < n, (fun g => ((ϑ g ^ GaloisComparison.qq K P ^ j : ℂˣ) : ℂ)) ∈ Finset.univ.val.map χ' := fun j hj => by
    rw [hm]
    exact Multiset.mem_map.2 ⟨j, Multiset.mem_range.2 hj, rfl⟩
  obtain ⟨i0, -, e0⟩ := Multiset.mem_map.1 (mem 0 par.np.pos)
  obtain ⟨i1, -, e1⟩ := Multiset.mem_map.1 (mem 1 n1)
  have f0 := congrFun e0 h
  have f1 := congrFun e1 h
  rw [ev] at f0 f1
  simp only [pow_zero, pow_one] at f0 f1
  have e : ϑ h ^ GaloisComparison.qq K P = ϑ h ^ 1 := Units.ext (by simpa using f1.symm.trans f0)
  rw [pow_eq_pow_iff_modEq, ho] at e
  have : (GaloisComparison.qq K P : ZMod N) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 e
  rw [this, orderOf_one] at hord
  omega

end CyclotomicCyclicStep
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep

theorem automorphic_induction_supercuspidal (hAiT : da.AiT) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hUp : PolarisedDeformation.K.Up) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLo : PolarisedDeformation.K.Lo)
    (hGl : BaseChangeAndInduction.Glob) {l m : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K] [NumberField M] (ι : Ql l ≃+* ℂ)
    {σ : Fin m → G} {θ : G → (Ol l)ˣ} {e : ℤ} (hs : Step m K M) (hmem : ∀ j, σ j ∈ Gal K)
    (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (hθ : IsRep (Gal M) (c1 θ)) {χ : Cusp M (Fin 1)}
    (hχc : IsUnitaryConjSelfDual χ) (hχa : IsAttachedIntegerExponent χ ι e (c1 θ))
    (hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)})
    {P₀ : Ideal Zb} (hP₀ : P₀.IsMaximal) (hl₀ : (l : Zb) ∉ P₀) (hn₀ : da.Nsp K M P₀)
    (hd₀ : ∀ g ∈ loc K P₀, g ∉ Gal M → ∃ h ∈ Ine P₀ ⊓ Gal M, θ (g⁻¹ * h * g) ≠ θ h)
    {W : Rep m (Ol l)} (hW : TensorProductLifting.IsInd K M σ θ W) (hWr : IsRep (Gal K) W) :
    ∃ π : Cusp K (Fin m), π.Unitary ∧ IsUnitaryConjSelfDual π ∧ IsAttachedIntegerExponent π ι e W ∧
      (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ (g • P)) → Sph π P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → da.Nsp K M P →
        (∀ g ∈ loc K P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, θ (g⁻¹ * h * g) ≠ θ h) → IsSupercuspidalAt₂ π P) ∧
      ∃ (h : K ≤ M) (hB : 0 < m) (B' : AutomorphicTensorProduct.Isob M), AutomorphicTensorProduct.Unit B' ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hB} B' ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
          IsUnlinkedPrincipalSeriesIsobaric B' P (∑ j, {fun g => ι ((θ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l)}) := by
  have hK := hs.1
  have hM := hs.2.1
  have tKM : FieldTower₃ K M := .single ⟨m, hs⟩
  obtain ⟨A₀, hA₀c, hA₀a, hA₀i, hA₀l⟩ := hi.triv_form hCh hSim hLo K ι hK
  obtain ⟨A, hAu, hbc⟩ := hBc l 1 K M ι A₀ 0 (c1 fun _ => 1) one_pos tKM hA₀c.1 hA₀a (hi.irr_one _ _)
  have UA := hUp 1 K M A₀ A hK tKM hA₀c.1 hAu hbc
  have hLocalExponentialFactor : ∀ P : Ideal Zb, P.IsMaximal → Sph A P ∧ IsUnlinkedPrincipalSeries A P {fun _ => 1} := fun P hP =>
    ⟨(UA.2.2.2.2.2.2 P).2.1 (hA₀l P hP).1, (UA.2.2.2.2.2.2 P).2.2.2.1 _ (hA₀l P hP).2⟩
  let t : G → ℂ := fun g => ι ((θ g : Ol l) : Ql l)
  let tU : G → ℂˣ := fun g => Units.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))).toMonoidHom (θ g)
  have htU : IsHom (Gal M) tU := fun a ha b hb => by
    simp only [tU]; rw [hi.c1_hom hθ a ha b hb, map_mul]
  have ns : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → da.Nsp K M P →
      (∀ g ∈ loc K P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, θ (g⁻¹ * h * g) ≠ θ h) → da.SupercuspidalAtNonSplitPlace K A χ t P :=
    fun P hP hl hn hd => by
      refine ⟨hn, hi.sc_one hGl A hP, hPSU P hP hl, {fun _ => 1},
        ((hLo 1 M A P one_pos hM hAu).2.2.2.2.2.2.2.1 _ (hLocalExponentialFactor P hP).2).1, fun g hg hgM => ?_⟩
      obtain ⟨h, hh, hne⟩ := hd g hg hgM
      refine ⟨_, Multiset.mem_singleton_self _, fun ξ' hξ' => ⟨h, hh, ?_⟩⟩
      rw [Multiset.mem_singleton.1 hξ']
      simp only [one_mul, t]
      exact fun e => hne (Units.ext (Subtype.ext (ι.injective e)))
  obtain ⟨B, hBu, hBc', hBatt, hBinf, hBloc, hBpsi⟩ := hAiT 1 m K M σ A₀ A χ hK tKM (hi.step_normal hs) hmem hcos
    hA₀c.1 hAu hχc.1 hbc ⟨P₀, t, ns P₀ hP₀ hl₀ hn₀ hd₀⟩
  have key : ∃ π : Cusp K (Fin (1 * m)), π.Unitary ∧ IsUnitaryConjSelfDual π ∧ (∀ hN : m = 1 * m, IsAttachedIntegerExponent π ι e (hi.repCastRank hN W)) ∧
      (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ (g • P)) → Sph π P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → da.Nsp K M P →
        (∀ g ∈ loc K P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, θ (g⁻¹ * h * g) ≠ θ h) → IsSupercuspidalAt₂ π P) ∧
      ∃ (h : K ≤ M) (hB : 0 < 1 * m) (B' : AutomorphicTensorProduct.Isob M), AutomorphicTensorProduct.Unit B' ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hB} B' ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
          IsUnlinkedPrincipalSeriesIsobaric B' P (∑ j, {fun g => ι ((θ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l)}) := by
    refine ⟨B, hBu, hBc' (UA.2.1 hA₀c) hχc, fun hN => ?_, fun φ => ?_, fun P hP hI hχs => ?_,
      fun P hP hl hn hd => (hBloc P hP).2.2.1 t (ns P hP hl hn hd), ?_⟩
    · have := (hBatt l ι e θ W hχa hW hWr).2 0 (c1 fun _ => 1) hA₀a
      rwa [zero_add, hi.tensor_trivial_eq_repCastRank] at this
    · rw [hBinf φ, hA₀i φ]
      simp [multisetSumset]
    · exact (hBloc P hP).1 hI fun g hg => ⟨(hLocalExponentialFactor _ (WeilDeligneTheory.max_smul g hP)).1, hχs g hg⟩
    · obtain ⟨h, hB, B', hB'u, hwbc, hpsi⟩ := hBpsi
      refine ⟨h, hB, B', hB'u, hwbc, fun P hP hl => ?_⟩
      have := hpsi P tU {fun _ => 1} htU (.inr fun g hg =>
        hPSU (g • P) (WeilDeligneTheory.max_smul g hP) (fun h' => hl ((hi.nat_smul_mem g l).1 h'))) (hLocalExponentialFactor P hP).2
      simpa [tU] using this
  rw [one_mul] at key
  obtain ⟨π, hu, hc, ha, hi', hl, hp, hq⟩ := key
  exact ⟨π, hu, hc, by simpa [hi.repCastRank_rfl] using ha rfl, hi', hl, hp, hq⟩

variable {l N n u : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

lemma prime_in {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have := hP
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

lemma nonsplit_cyclotomic_of_orderOf_residueCard (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) (fK : FiniteDimensional ℚ K) {P : Ideal Zb}
    (hP : P.IsMaximal) (hNP : (N : Zb) ∉ P) (hord : orderOf (GaloisComparison.qq K P : ZMod N) = n) :
    da.Nsp K (K ⊔ cyc N) P := by
  have := hP.isPrime
  obtain ⟨φ, hφ⟩ := exists_frob K P
  have hne : φ ∉ Gal (K ⊔ cyc N) := fun h => by
    have h1 : ActsOnRootsOfUnityByPow N φ (GaloisComparison.qq K P : ZMod N) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root hNP hφ hz
    have h2 := actsOnRootsOfUnityByPow_unique_of_prime hN h1 (actsByPow_one_of_mem_gal_cyclotomic_prime hN (Gal_sup_le_right h))
    rw [h2, orderOf_one] at hord
    exact par.np.one_lt.ne hord
  intro g hg
  obtain ⟨k, hk⟩ := pow_rep par hN hK0 hφ.1 hne hg
  refine ⟨φ ^ k, pow_mem (WeilDeligneTheory.frob_loc hφ) k, ?_⟩
  simpa using inv_mem hk

end CyclotomicCyclicStep

namespace T
open CyclotomicCyclicStep

theorem fermatFibreInducedAutomorphy_of_laws (hAiT : da.AiT) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim)
    (hLo : PolarisedDeformation.K.Lo) (hGl : BaseChangeAndInduction.Glob) (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p)
    (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : DworkFamily.T.FermatFibreInducedAutomorphy := by
  intro N n u l _ jl ιl Jl Fl K _ c χ D par hN hlN fd hK0 hc hc0 dv hD hTy hχ hχd hloc hun
  have n0 : 0 < n := par.np.pos
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  obtain ⟨P₀, hP₀D, -⟩ := hD
  have hNP : ∀ P ∈ D, (N : Zb) ∉ P := fun P hPD h => by
    obtain ⟨-, -, -, hP, -, -, -, tc, -, -⟩ := hTy P hPD
    exact hN.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc (ha.prime_dvd_residue_card fdK hP hN h))
  obtain ⟨-, -, tl, hP₀, hlP₀, ϑ₀, T₀, tc₀, hto₀, tI₀⟩ := hTy P₀ hP₀D
  have := hP₀.isPrime
  obtain ⟨φ, hφ⟩ := exists_frob K P₀
  obtain ⟨σ₁, hσ₁⟩ := FrobeniusMonomialShape.exists_sig hN n0 (hNP P₀ hP₀D) hφ par.ord hto₀
  let σ : Fin n → G := Function.update σ₁ ⟨0, n0⟩ 1
  have hσ0 : σ ⟨0, n0⟩ = 1 := Function.update_self ..
  have hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := fun i => by
    by_cases h : i = ⟨0, n0⟩
    · subst h
      rw [hσ0]
      exact ⟨one_mem _, by simpa using actsByPow_one_of_mem_gal_cyclotomic_prime hN (one_mem _)⟩
    · simp only [σ, Function.update_of_ne h]
      exact hσ₁ i
  have hσK : ∀ i, σ i ∈ Gal K := fun i => (hσ i).1
  obtain ⟨θ, b, e, hb, -, hθ, hform, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have fM : Fd (K ⊔ cyc N) := fd_M par hN fd hK0
  have : NumberField (K ⊔ cyc N : Fld) := hu.nf fM
  have fdM : FiniteDimensional ℚ (K ⊔ cyc N : Fld) := inferInstance
  have hMK : Gal (K ⊔ cyc N) ≤ Gal K := Gal_sup_le_left
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  set ϕ : G → (Ol l)ˣ := fun g => θ g * χ g with hϕd
  have hϕ : IsRep (Gal (K ⊔ cyc N)) (c1 ϕ) := rep_mul hMK hθ hχ
  have hϕh := hi.c1_hom hϕ
  have hχh := hi.c1_hom hχ
  have cos := cos_M par hN hK0 hσ
  obtain ⟨W₁, I1, hW₁⟩ := hi.ind_ex hσK cos hϕ
  have iso : Iso (Gal K) W₁ (TensorProductLifting.tw (Fl.R c 0) χ) := iso_tw hχh hMK hσK hI I1 hX
  have hNl : l ≠ N := fun e => hlN (e ▸ dvd_rfl)
  have hine : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N) := fun P hP hPD g hg => by
    by_cases hl : (l : Zb) ∈ P
    · exact mem_Gal_sup.2 ⟨hg.2, unram_cyc Fact.out hN hNl P hP hl hg.1⟩
    · exact (one_ind n0 hσ0 I1 hg.2 (one_iso iso hg.2 (hun P hP hPD hl g hg))).1
  have hram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N) := fun P hP => by
    by_cases hPD : P ∈ D
    · exact .inl (dv.spl P hPD)
    · exact .inr (hine P hP hPD)
  have st : Step n K (K ⊔ cyc N) := step_M par hN fd hK0 hσ hram
  have nor := hi.step_normal st
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    FrobeniusMonomialShape.sig_inj hN par.ord (fun i => (hσ i).2) h
  have hdiag : ∀ g ∈ Gal (K ⊔ cyc N), W₁ g = TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) g := fun g hg =>
    W_diag hMK hcn hσK nor hinj I1 hg
  obtain ⟨w, hw1, hw2⟩ := ht_data (hL l) (hT l) fdK fdM hMK n0 hσK hσ0 nor hϕ iso hdiag
    fun P hP hl => ⟨(hloc P hP hl).2.1, (hloc P hP hl).2.2⟩
  obtain ⟨κ, κc, κa, κi, κl, -⟩ := hCh l (K ⊔ cyc N) ιl (hf n) ϕ w fM hϕ
    (inducing_char_conj_dual_prime Jl par hN hlN hK0 fM hc hc0 hb hθ hform hχd) fun P hP hl => (hw1 P hP hl).2
  have hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries κ P {fun g => ιl ((ϕ g : Ol l) : Ql l)} :=
    fun P hP hl => (κl P hP).1 hl
  have hnsp : ∀ P ∈ D, da.Nsp K (K ⊔ cyc N) P := fun P hPD => by
    obtain ⟨-, -, -, hP, -, -, -, -, hto, -⟩ := hTy P hPD
    exact nonsplit_cyclotomic_of_orderOf_residueCard par hN hK0 fdK hP (hNP P hPD) hto
  have hne : ∀ P ∈ D, ∀ g ∈ loc K P, g ∉ Gal (K ⊔ cyc N) →
      ∃ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), ϕ (g⁻¹ * h * g) ≠ ϕ h := fun P hPD => by
    obtain ⟨-, -, -, hP, -, ϑ, Tm, -, hto, tI⟩ := hTy P hPD
    exact ne_conj par hN hK0 hσK nor hϕh hP (hNP P hPD) iso hdiag Tm hto tI
  obtain ⟨π, pu, pc, pa, pinf, psph, psc, hKM, hB', B', hB'u, hwbc, hpsi⟩ := automorphic_induction_supercuspidal hAiT hBc hUp hCh hSim hLo hGl ιl st hσK cos hϕ κc κa hPSU hP₀ hlP₀
    (hnsp P₀ hP₀D) (hne P₀ hP₀D) I1 hW₁
  have hN0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne_zero]; exact hc0.symm
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 hN0) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hcp : ∀ g ∈ Gal K, (gen W₁ g).val.charpoly = (gen (TensorProductLifting.tw (Fl.R c 0) χ) g).val.charpoly := fun g hg => by
    obtain ⟨Y, hY⟩ := iso
    have e1 : gen (TensorProductLifting.tw (Fl.R c 0) χ) g = gn Y * gen W₁ g * (gn Y)⁻¹ := by
      simp only [gen, gn, hY g hg, map_mul, map_inv]
    rw [e1, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  obtain ⟨B, hB⟩ := dv.fin
  have att : IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    (hAt l n K ιl π (hf n) W₁ n0 pu pa).2.2.2.2.1 _ hr hcp ⟨insert l B, fun P hP hoff => by
      have hPD : P ∉ D := fun h => hB P h fun p hp => hoff p (Finset.mem_insert_of_mem hp)
      exact hun P hP hPD (hoff l (Finset.mem_insert_self _ _) Fact.out)⟩
  have hineD : ∀ P ∈ D, Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N) := fun P hPD g hg => by
    obtain ⟨p, hp, hpP⟩ := prime_in (dv.max P hPD)
    exact mem_Gal_sup.2 ⟨hg.2, unram_cyc hp hN (fun e => hNP P hPD (e ▸ hpP)) P (dv.max P hPD) hpP hg.1⟩
  refine ⟨π, ⟨pc, ?_⟩, att, fun P hP hPD => psph P hP (hine P hP hPD) fun g hg => ?_, fun P hPD =>
    psc P (dv.max P hPD) (dv.ne P hPD) (hnsp P hPD) (hne P hPD), fun P hPD =>
    ⟨_, K ⊔ cyc N, inferInstance, hKM, n0, B', .single ⟨n, st⟩, hineD P hPD, hB'u, hwbc,
      hpsi P (dv.max P hPD) (dv.ne P hPD)⟩⟩
  · refine (kb.weight_zero_iff_arith_progression_one π).2 fun ψ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
    have e1 : rsC K Φ = ψ := RingHom.ext hΦ
    have hκi : ∀ φ : Qb →+* ℂ, κ.inf (rsC (K ⊔ cyc N) φ) = {((hf n - w (ιl.symm.toRingHom.comp φ) : ℤ) : ℂ)} :=
      fun φ => by have := κi (ιl.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
    rw [← e1, pinf Φ]
    simp_rw [hκi]
    rw [hi.sum_single']
    have h2 := hw2 (ιl.symm.toRingHom.comp Φ)
    have h3 := congrArg (Multiset.map fun x : ℤ => ((hf n - x : ℤ) : ℂ)) h2
    simp only [Multiset.map_map, Function.comp_def] at h3
    rw [← mh1.map_neg_eq_arithProgression (par.np.odd_of_ne_two par.n2) 1]
    refine Eq.trans ?_ (h3.trans ?_)
    · refine Multiset.map_congr rfl fun i _ => ?_
      rw [RingHom.comp_assoc]
    · refine Multiset.map_congr rfl fun i _ => ?_
      push_cast
      ring
  · have hgP : g • P ∉ D := fun h => hPD (by
      have := dv.inv _ h g⁻¹ (inv_mem (Gal_anti inf_le_left hg))
      simpa using this)
    have hQ : (g • P).IsMaximal := WeilDeligneTheory.max_smul g hP
    by_cases hl : (l : Zb) ∈ g • P
    · exact ((κl _ hQ).2 hl).2 (hw1 _ hQ hl).1
    · have q := hLo 1 (K ⊔ cyc N) κ (g • P) one_pos fM κc.1
      refine q.2.2.2.1.2 ?_
      refine (q.2.2.2.2.2.2.2.1 _ ((κl _ hQ).1 hl)).2.2.1 _ (Multiset.Rel.cons (fun x hx => ?_) Multiset.Rel.zero)
      have hxK : x ∈ Ine (g • P) ⊓ Gal K := ⟨hx.1, hMK hx.2⟩
      have h2 := (one_ind n0 hσ0 I1 hxK.2 (one_iso iso hxK.2 (hun _ hQ hgP hl x hxK))).2
      simp [h2]

end T
end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.RootOfUnityExponent
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicCyclicStep
variable {l N n u : ℕ} [Fact l.Prime] {K : Fld}

lemma one_lt (par : Par N n u) : 1 < N := by have := par.three; omega

lemma ex_prim (hN : 1 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma actsOnRootsOfUnityByPow_unique_of_one_lt (hN : 1 < N) {g : G} {a b : ZMod N} (ha : ActsOnRootsOfUnityByPow N g a) (hb : ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h : ζ ^ a.val = ζ ^ b.val := by rw [← ha ζ hζ.pow_eq_one, hb ζ hζ.pow_eq_one]
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma actsByPow_one_of_mem_gal_cyclotomic (hN : 1 < N) {g : G} (h : g ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N g 1 := fun z hz => by
  have : Fact (1 < N) := ⟨hN⟩
  rw [mem_Gal_cyc.1 h z hz, ZMod.val_one, pow_one]

lemma mem_gal_cyclotomic_of_actsByPow_one (hN : 1 < N) {g : G} (h : ActsOnRootsOfUnityByPow N g 1) : g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
  have : Fact (1 < N) := ⟨hN⟩
  rw [h z hz, ZMod.val_one, pow_one]

lemma ex_i (par : Par N n u) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) :
    ∃ i : Fin n, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  obtain ⟨a, ⟨j, hj, e⟩, ha⟩ := DworkFamily.G.k0a N n u par g (Gal_anti hK0 hg)
  exact ⟨⟨j, hj⟩, e ▸ ha⟩

lemma sig_inj (hN : 1 < N) (hu : orderOf (u : ZMod N) = n) {σ : Fin n → G}
    (hσ : ∀ i : Fin n, ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) {i j : Fin n}
    (h : (σ i)⁻¹ * σ j ∈ Gal (cyc N)) : i = j := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 := mem_Gal_cyc.1 h ζ hζ.pow_eq_one
  have h2 : σ j ζ = σ i ζ := by
    have := congrArg (σ i) h1
    rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  rw [hσ j ζ hζ.pow_eq_one, hσ i ζ hζ.pow_eq_one] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 : (u : ZMod N) ^ j.val = (u : ZMod N) ^ i.val := ZMod.val_injective N h3
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N)) (by simp [hu])
    (by simp [hu]) h4
  exact (Fin.ext h5).symm

lemma n_lt (par : Par N n u) : n + 1 ≤ N := by
  have hN := one_lt par
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hu : IsUnit (u : ZMod N) := by
    have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
    exact (isUnit_pow_iff par.np.ne_zero).1 (h5 ▸ isUnit_one)
  obtain ⟨v, hv⟩ := hu
  have h1 : orderOf v = n := by rw [← orderOf_units, hv, par.ord]
  have h2 : orderOf v ∣ Nat.card (ZMod N)ˣ := orderOf_dvd_natCard v
  have h3 : Nat.card (ZMod N)ˣ = N.totient := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have h4 := Nat.le_of_dvd (Nat.totient_pos.2 (zero_lt_one.trans hN)) (h3 ▸ h2)
  have h5 := Nat.totient_lt N hN
  omega

lemma cos_M (par : Par N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) := by
  intro g hg
  have hc : ∀ j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) → (σ j)⁻¹ * g ∈ Gal (cyc N) := fun j h => Gal_sup_le_right h
  obtain ⟨i, hi⟩ := ex_i par hK0 hg
  refine ⟨i, ?_, fun j hj => ?_⟩
  · refine mem_Gal_sup.2 ⟨mul_mem (inv_mem (hσ i).1) hg, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · have h1 : (σ i)⁻¹ * g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
      rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h2 := mul_mem h1 (inv_mem (hc j hj))
    have : (σ i)⁻¹ * σ j ∈ Gal (cyc N) := by simpa [mul_assoc] using h2
    exact (sig_inj hN par.ord (fun i => (hσ i).2) this).symm

lemma key_fd (par : Par N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {g : G}
    (hg : g ∈ Gal (kp (K ⊔ cyc N))) (hgK : g ∈ Gal K) : g ∈ Gal (K ⊔ cyc N) := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (zero_lt_one.trans hN).ne'
  have hζM : ζ ∈ (K ⊔ cyc N : Fld) :=
    (le_sup_right : cyc N ≤ K ⊔ cyc N) (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  have hy : ζ + ζ⁻¹ ∈ kp (K ⊔ cyc N) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hζM (inv_mem hζM), fun c hc => by
    rw [map_add, map_inv₀, SolubleExtensionTower.conj_root hc (zero_lt_one.trans hN) hζ.pow_eq_one, inv_inv, add_comm]⟩
  have fix := mem_Gal.1 hg _ hy
  rw [map_add, map_inv₀] at fix
  set w := g ζ with hw
  have w0 : w ≠ 0 := by simpa [hw] using ζ0
  have e : (w - ζ) * (w - ζ⁻¹) = 0 := by
    field_simp at fix ⊢
    linear_combination fix
  obtain ⟨i, hi⟩ := ex_i par hK0 hgK
  have hiζ := hi ζ hζ.pow_eq_one
  set a : ZMod N := (u : ZMod N) ^ i.val with ha
  have h3 : 3 ≤ N := par.three
  rcases mul_eq_zero.1 e with h | h
  · have h1 : ζ ^ a.val = ζ ^ 1 := by rw [← hiζ, pow_one, ← hw]; exact sub_eq_zero.1 h
    have h2 : a.val = 1 := hζ.pow_inj (ZMod.val_lt _) (by omega) h1
    refine mem_Gal_sup.2 ⟨hgK, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [hi z hz, h2, pow_one]
  · exfalso
    have h1 : ζ ^ (a.val + 1) = 1 := by
      rw [pow_succ, ← hiζ, ← hw, sub_eq_zero.1 h, inv_mul_cancel₀ ζ0]
    have h2 : ((a.val + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hζ.dvd_of_pow_eq_one _ h1)
    have h3' : a = -1 := by
      have : a + 1 = 0 := by simpa using h2
      exact eq_neg_of_add_eq_zero_left this
    have un : a ^ n = 1 := by
      have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
      rw [ha, ← pow_mul, mul_comm, pow_mul, h5, one_pow]
    have odd : Odd n := par.np.odd_of_ne_two par.n2
    rw [h3', odd.neg_one_pow] at un
    have h4 : ((2 : ℕ) : ZMod N) = 0 := by
      have : (2 : ZMod N) = 0 := by linear_combination -un
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h4)
    omega

theorem fd_M (par : Par N n u) (hN : 1 < N) (hK : Fd K) (hK0 : K0 N n u ≤ K) : Fd (K ⊔ cyc N) := by
  have fK := hK.1.fd
  have fC : FiniteDimensional ℚ (cyc N) := M.MonodromyTraceIdentity.fd_cyc (zero_lt_one.trans hN)
  have kL : Gal (kp (K ⊔ cyc N)) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le_sup_left)
  have key := fun g hg hgK => key_fd (g := g) par hN hK0 hg hgK
  refine ⟨⟨hf.totallyReal_maximalRealSubfield₂ _, inf_le_left, inferInstance, fun g hg h hh gn hn => ?_, fun c hc m => ?_,
    fun P _ g hg => ?_⟩, ?_, ?_⟩
  · exact key _ (mul_mem hg hh) (hK.1.two g (kL hg) h (kL hh) (fun z => gn (key g hg z))
      (fun z => hn (key h hh z)))
  · exact hK.1.cx c hc (Gal_anti le_sup_left m)
  · exact key g hg.2 (hK.1.unr P ‹_› ⟨hg.1, kL hg.2⟩)
  · obtain ⟨E, a, b, c⟩ := hK.2.1
    exact ⟨E, a, b.trans le_sup_left, c⟩
  · obtain ⟨m, x, a, b, c⟩ := hK.2.2
    exact ⟨m, x, a, (le_sup_left : K ≤ K ⊔ cyc N) b, c⟩

theorem step_M (par : Par N n u) (hN : 1 < N) (hK : Fd K) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val))
    (hram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N)) :
    Step n K (K ⊔ cyc N) := by
  have ex : ∀ g ∈ Gal K, ∃ i : ℕ, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i) := fun g hg => by
    obtain ⟨i, hi⟩ := ex_i par hK0 hg
    exact ⟨i.val, hi⟩
  let e : G → ℕ := fun g => if h : g ∈ Gal K then (ex g h).choose else 0
  have he : ∀ g (h : g ∈ Gal K), ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ e g) := fun g h => by
    simp only [e, dif_pos h]
    exact (ex g h).choose_spec
  have mod : ∀ a b : ℕ, (u : ZMod N) ^ a = (u : ZMod N) ^ b → (a : ZMod n) = b := fun a b h => by
    have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
    obtain ⟨v, hv⟩ : IsUnit (u : ZMod N) := (isUnit_pow_iff par.np.ne_zero).1 (h5 ▸ isUnit_one)
    have h6 : v ^ a = v ^ b := Units.ext (by simpa [hv] using h)
    rw [pow_eq_pow_iff_modEq, ← orderOf_units, hv, par.ord] at h6
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h6
  have mod' : ∀ a : ℕ, (a : ZMod n) = 0 → (u : ZMod N) ^ a = 1 := fun a h => by
    rw [← orderOf_dvd_iff_pow_eq_one, par.ord]
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  refine ⟨hK, fd_M par hN hK hK0, par.np, le_sup_left,
    ⟨fun g => Multiplicative.ofAdd ((e g : ℕ) : ZMod n), fun a ha b hb => ?_, fun g hg => ?_, ?_⟩, ?_⟩
  · have h1 := actsOnRootsOfUnityByPow_mul₂ (zero_lt_one.trans hN) (he a ha) (he b hb)
    rw [← pow_add] at h1
    have h2 := actsOnRootsOfUnityByPow_unique_of_one_lt hN (he _ (mul_mem ha hb)) h1
    beta_reduce
    rw [← ofAdd_add, mod _ _ h2]
    push_cast
    rfl
  · constructor
    · intro h
      have h0 : ((e g : ℕ) : ZMod n) = 0 := Multiplicative.ofAdd.injective h
      have h1 := he g hg
      rw [mod' _ h0] at h1
      exact mem_Gal_sup.2 ⟨hg, mem_gal_cyclotomic_of_actsByPow_one hN h1⟩
    · intro h
      have h1 := actsOnRootsOfUnityByPow_unique_of_one_lt hN (he g hg) (actsByPow_one_of_mem_gal_cyclotomic hN (Gal_sup_le_right h))
      have h2 := mod (e g) 0 (by simpa using h1)
      simp only [Nat.cast_zero] at h2
      beta_reduce
      rw [h2]
      rfl
  · have h1 : 1 < n := par.np.one_lt
    refine ⟨σ ⟨1, h1⟩, (hσ _).1, ?_⟩
    have h2 := actsOnRootsOfUnityByPow_unique_of_one_lt hN (he _ (hσ ⟨1, h1⟩).1) (hσ ⟨1, h1⟩).2
    have h3 := mod _ _ h2
    beta_reduce
    rw [h3]
    simp
  · exact hram


lemma a_sum (par : Par N n u) (hN : 1 < N) (b : ZMod N) :
    ∑ i : Fin N, (lab N n u (i.val : ZMod N) + b) = 0 := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  rw [Finset.sum_add_distrib, M.TwistedCountIntegrality.sum_fin par]
  simp

lemma inducing_char_conj_dual {jl : Qb →+* Ql l} (J : Jac l jl) (par : Par N n u) (hN : 1 < N) (hlN : ¬ l ∣ N)
    (hK0 : K0 N n u ≤ K) (fM : Fd (K ⊔ cyc N)) {t : Qb} (htK : t ∈ kp K) (t0 : t ≠ 0)
    {θ χ : G → (Ol l)ˣ} {b e : ZMod N} (hb : MemPowersMod N n u (-b)) (hθ : IsRep (Gal (K ⊔ cyc N)) (c1 θ))
    (hform : ∀ γ : Qb, γ ^ N = t → ∀ g ∈ Gal (K ⊔ cyc N), ((θ g : Ol l) : Ql l) =
        ((J.th N N (fun i => lab N n u (i.val : ZMod N) + b) g : Ol l) : Ql l) * jl (g γ / γ) ^ e.val)
    (hχd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      ((χ g : Ol l) : Ql l) * ((χ (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1)) :
    ∀ s ∈ Gal (kp (K ⊔ cyc N)), s ∉ Gal (K ⊔ cyc N) → ∀ g ∈ Gal (K ⊔ cyc N),
      eps l g ^ (2 * hf n) * ((((θ g * χ g : (Ol l)ˣ) : Ol l) : Ql l) *
        (((θ (s * g * s⁻¹) * χ (s * g * s⁻¹) : (Ol l)ˣ) : Ol l) : Ql l)) = 1 := by
  intro s hs hsM g hg
  set a : Fin N → ZMod N := fun i => lab N n u (i.val : ZMod N) + b with ha
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hθh := hi.c1_hom hθ
  obtain ⟨c, hc⟩ := hu.conj_ex
  have hcM : c ∉ Gal (K ⊔ cyc N) := fM.1.cx c hc
  have hcp : c ∈ Gal (kp (K ⊔ cyc N)) := hu.conj_mem hc
  have hm : s * c ∈ Gal (K ⊔ cyc N) := fM.1.two s hs c hcp hsM hcM
  have ci : c⁻¹ = c := hf.conj_inv hc
  have hy : c * g * c⁻¹ ∈ Gal (K ⊔ cyc N) := by
    have := hf.inv_conj_mem_gal_of_fd fM (inv_mem hcp) hg
    simpa using this
  have e1 : s * g * s⁻¹ = (s * c) * (c * g * c⁻¹) * (s * c)⁻¹ := by
    have : c * c = 1 := hf.conj_sq hc
    rw [ci]
    simp only [mul_inv_rev, ci, mul_assoc]
    rw [← mul_assoc c c, this, one_mul, ← mul_assoc c c, this, one_mul]
  have hgc : g ∈ Gal (cyc N) := Gal_sup_le_right hg
  have hgK : g ∈ Gal K := Gal_sup_le_left hg
  have tK : t ∈ K := (inf_le_left : kp K ≤ K) htK
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq t (zero_lt_one.trans hN)
  obtain ⟨k1, hz⟩ := kummerCocycle_conj_eq_inv (zero_lt_one.trans hN) hc (hf.mem_maximalRealSubfield_iff₂.1 htK).2 t0 hγ (mem_Gal.1 hgK t tK) hgc
  have hsK : s ∉ Gal K := fun h => hsM (key_fd par hN hK0 hs h)
  have hχ := hχd s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs) hsK g hgK
  have h2 : 2 ≤ N := hN
  have d := J.dual N N a (zero_lt_one.trans hN) hlN h2 (fun i => a_ne par hb _) (a_sum par hN b) g hgc
  have cj := J.conj N N a (zero_lt_one.trans hN) hlN h2 (fun i => a_ne par hb _) (a_sum par hN b) c hc g hgc
  rw [cj] at d
  have hsθ : θ (s * g * s⁻¹) = θ (c * g * c⁻¹) := by rw [e1]; exact hom_conj hθh hm hy
  have f1 := hform γ hγ g hg
  have f2 := hform γ hγ _ hy
  rw [k1] at f2
  have z0 : jl (g γ / γ) ≠ 0 := by
    intro e0
    have := congrArg jl hz
    rw [map_pow, e0, zero_pow (zero_lt_one.trans hN).ne', map_one] at this
    exact zero_ne_one this
  have hnN : n + 1 ≤ N := n_lt par
  have odd : Odd n := par.np.odd_of_ne_two par.n2
  have e2 : (2 * hf n : ℤ) = ((n - 1 : ℕ) : ℤ) := by
    obtain ⟨k, rfl⟩ := odd
    simp [hf]
  rw [e2, zpow_natCast, hsθ]
  have n0 := par.np.pos
  have e3 : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e3, pow_add] at d
  have hk : (jl (g γ / γ)) ^ e.val * (jl (g γ / γ)⁻¹) ^ e.val = 1 := by
    rw [map_inv₀, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ z0)]
  simp only [Units.val_mul, MulMemClass.coe_mul] at *
  rw [f1, f2]
  generalize ((J.th N N a g : Ol l) : Ql l) = T at d ⊢
  generalize ((J.th N N a (c * g * c⁻¹) : Ol l) : Ql l) = T' at d ⊢
  generalize jl (g γ / γ) ^ e.val = A at hk ⊢
  generalize jl (g γ / γ)⁻¹ ^ e.val = B at hk ⊢
  generalize ((χ g : Ol l) : Ql l) = X at hχ ⊢
  generalize ((χ (s * g * s⁻¹) : Ol l) : Ql l) = Y at hχ ⊢
  generalize eps l g ^ (n - 1) = E1 at d ⊢
  generalize eps l g ^ (N - n - 1) = E2 at d hχ
  linear_combination (E1 * T * T' * A * B) * hχ + (E1 * T * T' * E2) * hk + d


end DworkFamily.F.RootOfUnityExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.RootOfUnityExponent
open PolarisedDeformation DworkFamily DworkFamily.CyclotomicCyclicStep
variable {l N n u e : ℕ} [Fact l.Prime] {K : Fld}

lemma pow_gen {M : Type} [Monoid M] {x : M} {n i : ℕ} (hn : n.Prime) (h5 : x ^ n = 1) (a1 : x ^ i ≠ 1) :
    ∃ k, (x ^ i) ^ k = x := by
  have c : Nat.Coprime i n := ((Nat.Prime.coprime_iff_not_dvd hn).2 fun ⟨m, hm⟩ =>
    a1 (by rw [hm, pow_mul, h5, one_pow])).symm
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime c hn.one_lt
  exact ⟨m, by rw [← pow_mul, pow_eq_pow_mod _ h5, hm.2, pow_one]⟩

lemma actsOnRootsOfUnityByPow_pow {g : G} {a : ZMod N} (hN : 1 < N) (hg : ActsOnRootsOfUnityByPow N g a) (k : ℕ) : ActsOnRootsOfUnityByPow N (g ^ k) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact actsByPow_one_of_mem_gal_cyclotomic hN (one_mem _)
  | succ k ih => rw [pow_succ, pow_succ]; exact actsOnRootsOfUnityByPow_mul₂ (zero_lt_one.trans hN) ih hg

lemma pow_rep (par : Par N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {g₀ g : G} (h₀ : g₀ ∈ Gal K)
    (hne : g₀ ∉ Gal (K ⊔ cyc N)) (hg : g ∈ Gal K) : ∃ k : ℕ, (g₀ ^ k)⁻¹ * g ∈ Gal (K ⊔ cyc N) := by
  have : NeZero n := ⟨par.np.ne_zero⟩
  obtain ⟨i₀, hi₀⟩ := ex_i par hK0 h₀
  obtain ⟨i, hi⟩ := ex_i par hK0 hg
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  set a : ZMod N := (u : ZMod N) ^ i₀.val with ha
  have a1 : a ≠ 1 := fun e => hne (mem_Gal_sup.2 ⟨h₀, mem_gal_cyclotomic_of_actsByPow_one hN (e ▸ hi₀)⟩)
  obtain ⟨k₀, hk₀⟩ := pow_gen par.np h5 a1
  obtain ⟨k, hk⟩ : ∃ k, a ^ k = (u : ZMod N) ^ i.val := ⟨k₀ * i.val, by rw [pow_mul a, hk₀]⟩
  refine ⟨k, mem_Gal_sup.2 ⟨mul_mem (inv_mem (pow_mem h₀ k)) hg, mem_Gal_cyc.2 fun z hz => ?_⟩⟩
  have h1 := actsOnRootsOfUnityByPow_pow hN hi₀ k z hz
  have h2 := hi z hz
  rw [AlgEquiv.mul_apply, h2, ← hk, ← h1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

lemma inertia_le_gal_cyclotomic {P : Ideal Zb} (hP : P.IsMaximal) (hN : 1 < N) (hNP : (N : Zb) ∉ P) : Ine P ≤ Gal (cyc N) :=
  fun g hg => mem_Gal_cyc.2 fun z hz => by
    have := hP.isPrime
    let y : Zb := ⟨z, IsIntegral.of_pow (zero_lt_one.trans hN) (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) hNP (NumberField.RingOfIntegers.ext hz) hg)

variable {M : Fld} {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

lemma pow_n (par : Par N n u) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) : g ^ n ∈ Gal (K ⊔ cyc N) := by
  have hN := one_lt par
  obtain ⟨i, hi⟩ := ex_i par hK0 hg
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  have h1 := actsOnRootsOfUnityByPow_pow hN hi n
  rw [← pow_mul, mul_comm, pow_mul, h5, one_pow] at h1
  exact mem_Gal_sup.2 ⟨pow_mem hg n, mem_gal_cyclotomic_of_actsByPow_one hN h1⟩

lemma ex_sig (par : Par N n u) (hK0 : K0 N n u ≤ K) {g₀ : G} (h₀ : g₀ ∈ Gal K) (hne : g₀ ∉ Gal (K ⊔ cyc N)) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have hN := one_lt par
  have : NeZero n := ⟨par.np.ne_zero⟩
  obtain ⟨i₀, hi₀⟩ := ex_i par hK0 h₀
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  set a : ZMod N := (u : ZMod N) ^ i₀.val with ha
  have a1 : a ≠ 1 := fun e => hne (mem_Gal_sup.2 ⟨h₀, mem_gal_cyclotomic_of_actsByPow_one hN (e ▸ hi₀)⟩)
  obtain ⟨k, hk⟩ := pow_gen par.np h5 a1
  refine ⟨fun i => g₀ ^ (k * i.val), fun i => ⟨pow_mem h₀ _, ?_⟩⟩
  have e1 : a ^ (k * i.val) = (u : ZMod N) ^ i.val := by rw [pow_mul a, hk]
  rw [← e1]
  exact actsOnRootsOfUnityByPow_pow hN hi₀ _

lemma frob_ne (par : Par N n u) (he : e.Prime) (heN : e ∣ N) {P : Ideal Zb} [P.IsPrime] (heP : (e : Zb) ∉ P) {φ : G}
    (hφ : IsFrob K P φ) (hord : orderOf (GaloisComparison.qq K P : ZMod e) = n) : φ ∉ Gal (K ⊔ cyc N) := fun h => by
  have h1 : ActsOnRootsOfUnityByPow e φ (GaloisComparison.qq K P : ZMod e) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root heP hφ hz
  have h2 : φ ∈ Gal (cyc e) := mem_Gal_cyc.2 fun z hz => by
    obtain ⟨m, rfl⟩ := heN
    exact mem_Gal_cyc.1 (Gal_sup_le_right h) z (by rw [pow_mul, hz, one_pow])
  have h3 := actsOnRootsOfUnityByPow_unique_of_one_lt he.one_lt h1 (actsByPow_one_of_mem_gal_cyclotomic he.one_lt h2)
  rw [h3, orderOf_one] at hord
  exact par.np.one_lt.ne hord

lemma nonsplit_cyclotomic_of_orderOf_of_dvd [NumberField K] (par : Par N n u) (he : e.Prime) (heN : e ∣ N) (hK0 : K0 N n u ≤ K) {P : Ideal Zb}
    (hP : P.IsMaximal) (heP : (e : Zb) ∉ P) (hord : orderOf (GaloisComparison.qq K P : ZMod e) = n) :
    da.Nsp K (K ⊔ cyc N) P := by
  have := hP.isPrime
  obtain ⟨φ, hφ⟩ := exists_frob K P
  have hne := frob_ne par he heN heP hφ hord
  intro g hg
  obtain ⟨k, hk⟩ := pow_rep par (one_lt par) hK0 hφ.1 hne hg
  refine ⟨φ ^ k, pow_mem (WeilDeligneTheory.frob_loc hφ) k, ?_⟩
  simpa using inv_mem hk

lemma cop (par : Par N n u) (he : e.Prime) {q : ℕ} (hord : orderOf (q : ZMod e) = n) : Nat.gcd e n = 1 := by
  have : Fact e.Prime := ⟨he⟩
  have q0 : (q : ZMod e) ≠ 0 := fun h0 => by
    have := pow_orderOf_eq_one (q : ZMod e)
    rw [hord, h0, zero_pow par.np.ne_zero] at this
    exact zero_ne_one this
  have h1 : n ∣ e - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one q0
  have h2 := he.two_le
  have h3 := Nat.le_of_dvd (by omega) h1
  exact (Nat.coprime_primes he par.np).2 (by omega)

lemma hom_pow {H : Subgroup G} {A : Type} [Monoid A] {θ : G → A} (hθ : IsHom H θ) {x : G} (hx : x ∈ H) (k : ℕ) :
    θ (x ^ (k + 1)) = θ x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, hθ _ (pow_mem hx _) _ hx, ih, ← pow_succ]

variable {σ : Fin n → G} {ϕ : G → (Ol l)ˣ} {W₁ R : Rep n (Ol l)}

lemma conj_all (par : Par N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {P : Ideal Zb} {g₀ : G}
    (hσ : ∀ i, σ i ∈ Gal K) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ cyc N), g * x * g⁻¹ ∈ Gal (K ⊔ cyc N))
    (hϕ : IsHom (Gal (K ⊔ cyc N)) ϕ) (h₀ : g₀ ∈ loc K P) (hne : g₀ ∉ Gal (K ⊔ cyc N))
    (hc : ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), ϕ (g₀⁻¹ * h * g₀) = ϕ h) :
    ∀ i, ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), CyclotomicCyclicStep.tch σ ϕ i h = ϕ h := by
  have hgK : g₀ ∈ Gal K := h₀.2
  have step : ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), g₀⁻¹ * h * g₀ ∈ Ine P ⊓ Gal (K ⊔ cyc N) := fun h hh => by
    have e : g₀ • P = P := h₀.1
    refine ⟨hf.inv_conj_mem_inertia_of_smul (e.symm ▸ hh.1), ?_⟩
    simpa using hnor _ (inv_mem hgK) h hh.2
  have ind : ∀ k : ℕ, ∀ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), (g₀ ^ k)⁻¹ * h * g₀ ^ k ∈ Ine P ⊓ Gal (K ⊔ cyc N) ∧
      ϕ ((g₀ ^ k)⁻¹ * h * g₀ ^ k) = ϕ h := by
    intro k
    induction k with
    | zero => intro h hh; simpa using hh
    | succ k ih =>
      intro h hh
      obtain ⟨h1, h2⟩ := ih h hh
      have e : (g₀ ^ (k + 1))⁻¹ * h * g₀ ^ (k + 1) = g₀⁻¹ * ((g₀ ^ k)⁻¹ * h * g₀ ^ k) * g₀ := by
        rw [pow_succ]; group
      rw [e]
      exact ⟨step _ h1, (hc _ h1).trans h2⟩
  intro i h hh
  obtain ⟨k, hk⟩ := pow_rep par hN hK0 hgK hne (hσ i)
  obtain ⟨h1, h2⟩ := ind k h hh
  have e : (σ i)⁻¹ * h * σ i = ((g₀ ^ k)⁻¹ * σ i)⁻¹ * ((g₀ ^ k)⁻¹ * h * g₀ ^ k) * ((g₀ ^ k)⁻¹ * σ i)⁻¹⁻¹ := by
    group
  simp only [CyclotomicCyclicStep.tch]
  rw [e, hom_conj hϕ (inv_mem hk) h1.2, h2]

lemma ne_conj (par : Par N n u) (he : e.Prime) (hK0 : K0 N n u ≤ K) {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {ϑ : G → ℂˣ}
    (hσ : ∀ i, σ i ∈ Gal K) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ cyc N), g * x * g⁻¹ ∈ Gal (K ⊔ cyc N))
    (hϕ : IsHom (Gal (K ⊔ cyc N)) ϕ) (hiso : Iso (Gal K) W₁ R)
    (hdiag : ∀ g ∈ Gal (K ⊔ cyc N), W₁ g = TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) g)
    (hT : Tm K P e ϑ) (hord : orderOf (GaloisComparison.qq K P : ZMod e) = n)
    (hI : InT ι K P R (charPowerOrbit n (GaloisComparison.qq K P) ϑ)) :
    ∀ g ∈ loc K P, g ∉ Gal (K ⊔ cyc N) → ∃ h ∈ Ine P ⊓ Gal (K ⊔ cyc N), ϕ (g⁻¹ * h * g) ≠ ϕ h := by
  intro g₀ h₀ hne
  by_contra hcon
  push Not at hcon
  have all := conj_all par (one_lt par) hK0 hσ hnor hϕ h₀ hne hcon
  obtain ⟨x, hx, ho⟩ := hT.2.2.2
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
  have hϑ : ϑ (x ^ n) = ϑ x ^ n := hm ▸ hom_pow hT.1 hx m
  obtain ⟨h, hdef⟩ : ∃ h, h = x ^ n := ⟨_, rfl⟩
  rw [← hdef] at hϑ
  have hh : h ∈ Ine P ⊓ Gal K := hdef ▸ pow_mem hx n
  have hhM : h ∈ Ine P ⊓ Gal (K ⊔ cyc N) := ⟨hh.1, hdef ▸ pow_n par hK0 hx.2⟩
  have hW : (W₁ h).val = ((ϕ h : (Ol l)ˣ) : Ol l) • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
    rw [hdiag h hhM.2]
    refine Matrix.ext fun i j => ?_
    have hd : (TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) h : GL (Fin n) (Ol l)).val = Matrix.diagonal fun i => (CyclotomicCyclicStep.tch σ ϕ i h).val := rfl
    rw [hd, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, all i h hhM]
    split_ifs <;> simp
  obtain ⟨Y, hY⟩ := hiso
  obtain ⟨χ', Y₂, hm', hd⟩ := hI
  have hR : (R h).val = ((ϕ h : (Ol l)ˣ) : Ol l) • (1 : Matrix (Fin n) (Fin n) (Ol l)) := by
    rw [hY h hh.2, Units.val_mul, Units.val_mul, hW]
    simp
  have hS : (Y₂ * gen R h * Y₂⁻¹).val = (((ϕ h : (Ol l)ˣ) : Ol l) : Ql l) • (1 : Matrix (Fin n) (Fin n) (Ql l)) := by
    have : (gen R h).val = (((ϕ h : (Ol l)ˣ) : Ol l) : Ql l) • (1 : Matrix (Fin n) (Fin n) (Ql l)) := by
      refine Matrix.ext fun i j => ?_
      simp only [gen, Matrix.GeneralLinearGroup.val_map_apply, hR]
      simp [Matrix.one_apply]
      split_ifs <;> simp
    simp [Units.val_mul, this]
  have ev : ∀ i, χ' i h = ι (((ϕ h : (Ol l)ˣ) : Ol l) : Ql l) := fun i => by
    have e := congrFun (congrFun (hd h hh) i) i
    rw [hS] at e
    simpa using e.symm
  have n1 : 1 < n := par.np.one_lt
  have mem : ∀ j < n, (fun g => ((ϑ g ^ GaloisComparison.qq K P ^ j : ℂˣ) : ℂ)) ∈ Finset.univ.val.map χ' := fun j hj => by
    rw [hm']
    exact Multiset.mem_map.2 ⟨j, Multiset.mem_range.2 hj, rfl⟩
  obtain ⟨i0, -, e0⟩ := Multiset.mem_map.1 (mem 0 par.np.pos)
  obtain ⟨i1, -, e1⟩ := Multiset.mem_map.1 (mem 1 n1)
  have f0 := congrFun e0 h
  have f1 := congrFun e1 h
  rw [ev] at f0 f1
  simp only [pow_zero, pow_one] at f0 f1
  have eq : ϑ h ^ GaloisComparison.qq K P = ϑ h ^ 1 := Units.ext (by simpa using f1.symm.trans f0)
  rw [hϑ, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, ho] at eq
  have eq' := Nat.ModEq.cancel_left_of_coprime (cop par he hord) eq
  have : (GaloisComparison.qq K P : ZMod e) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 eq'
  rw [this, orderOf_one] at hord
  omega

lemma comm_T {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {X : Multiset (G → ℂ)} (hR : IsHom (Gal K) R) (hI : InT ι K P R X)
    {g h : G} (hg : g ∈ Ine P ⊓ Gal K) (hh : h ∈ Ine P ⊓ Gal K) : R (g⁻¹ * h * g) = R h := by
  obtain ⟨χ', Y, -, hd⟩ := hI
  have c1 : (Y * gen R g * Y⁻¹) * (Y * gen R h * Y⁻¹) = (Y * gen R h * Y⁻¹) * (Y * gen R g * Y⁻¹) := by
    apply Units.ext
    apply Matrix.map_injective ι.injective
    have m : ∀ A B : GL (Fin n) (Ql l), (A * B).val.map ι = A.val.map ι * B.val.map ι := fun A B => by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, map_sum]
    beta_reduce
    rw [m (Y * gen R g * Y⁻¹), m (Y * gen R h * Y⁻¹), hd g hg, hd h hh, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => mul_comm _ _)
  have c2 : gen R g * gen R h = gen R h * gen R g := by
    have : Y * (gen R g * gen R h) * Y⁻¹ = Y * (gen R h * gen R g) * Y⁻¹ := by
      have e1 : ∀ a b : GL (Fin n) (Ql l), (Y * a * Y⁻¹) * (Y * b * Y⁻¹) = Y * (a * b) * Y⁻¹ := fun a b => by group
      rw [← e1, ← e1]
      exact c1
    exact mul_left_cancel (mul_right_cancel this)
  have c3 : R g * R h = R h * R g := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    have e1 := congrArg (fun x : GL (Fin n) (Ql l) => x.val i j) c2
    simp only [gen, ← map_mul, Matrix.GeneralLinearGroup.val_map_apply] at e1
    exact (IsFractionRing.injective (Ol l) (Ql l)) e1
  have ha : g⁻¹ * h * g ∈ Gal K := mul_mem (mul_mem (inv_mem hg.2) hh.2) hg.2
  have e2 : g * (g⁻¹ * h * g) = h * g := by group
  have e3 := hR g hg.2 _ ha
  rw [e2, hR h hh.2 g hg.2, ← c3] at e3
  exact (mul_left_cancel e3).symm

lemma inertia_le_gal_sup_cyclotomic_of_inertialType (par : Par N n u) (he : e.Prime) (hK0 : K0 N n u ≤ K) {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {ϑ : G → ℂˣ}
    (hn : 0 < n) (hσ0 : σ ⟨0, hn⟩ = 1)
    (hσ : ∀ i, σ i ∈ Gal K) (hnor : ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ cyc N), g * x * g⁻¹ ∈ Gal (K ⊔ cyc N))
    (hϕ : IsHom (Gal (K ⊔ cyc N)) ϕ) (hR : IsHom (Gal K) R) (hiso : Iso (Gal K) W₁ R)
    (hdiag : ∀ g ∈ Gal (K ⊔ cyc N), W₁ g = TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) g)
    (hT : Tm K P e ϑ) (hord : orderOf (GaloisComparison.qq K P : ZMod e) = n)
    (hI : InT ι K P R (charPowerOrbit n (GaloisComparison.qq K P) ϑ)) : Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N) := by
  intro g hg
  by_contra gM
  have gl : g ∈ loc K P := ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩
  obtain ⟨h, hh, hne⟩ := ne_conj par he hK0 hσ hnor hϕ hiso hdiag hT hord hI g gl gM
  have hhK : h ∈ Ine P ⊓ Gal K := ⟨hh.1, Gal_sup_le_left hh.2⟩
  have ha : g⁻¹ * h * g ∈ Gal (K ⊔ cyc N) := by simpa using hnor _ (inv_mem hg.2) h hh.2
  have e1 := comm_T hR hI hg hhK
  obtain ⟨Y, hY⟩ := hiso
  rw [hY _ (Gal_sup_le_left ha), hY _ hhK.2] at e1
  have e2 : W₁ (g⁻¹ * h * g) = W₁ h := mul_left_cancel (mul_right_cancel e1)
  rw [hdiag _ ha, hdiag _ hh.2] at e2
  have e3 := congrArg (fun x : GL (Fin n) (Ol l) => x.val ⟨0, hn⟩ ⟨0, hn⟩) e2
  have hd : ∀ y, (TensorProductLifting.dg (CyclotomicCyclicStep.tch σ ϕ) y : GL (Fin n) (Ol l)).val = Matrix.diagonal fun i => (CyclotomicCyclicStep.tch σ ϕ i y).val :=
    fun _ => rfl
  simp only [hd, Matrix.diagonal_apply_eq, CyclotomicCyclicStep.tch, hσ0, inv_one, one_mul, mul_one] at e3
  exact hne (Units.ext e3)

lemma nat_notin {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hlN : ¬ l ∣ N) : (N : Zb) ∉ P := fun h => by
  have c : IsCoprime (l : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hlN)
  obtain ⟨a, b, e⟩ := c.map (Int.castRingHom Zb)
  simp only [eq_intCast, Int.cast_natCast] at e
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (e ▸ P.add_mem (P.mul_mem_left _ hl) (P.mul_mem_left _ h)))

end DworkFamily.F.RootOfUnityExponent
end
end

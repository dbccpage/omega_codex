import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GaloisActionAndScalings
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibreModel
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser EigenProjectorConjugation
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}

theorem up_one {R : Type} [CommRing R] : up (M := M) (1 : R) = fun _ => 1 := by
  funext k
  by_cases h : k = 0
  · subst h; exact up_zero _
  · exact up_ne _ h

variable (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem residualMonodromy_specialisation_conj (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht0 : t0 ≠ 0) (ht : t0 ^ (M + 1) ≠ 1) :
    ∃ X : GL (Fin n) (kl l), ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      residualMonodromy₂ hM l j n u g = X * red (SymmetrisedCharLattice.R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹ := by
  have hd := dwork_rank_vanishing_of_fermat_allRanks hM hp hl h0
  set c : Qb := (t0 ^ (M + 1))⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ht0)
  have ht' : (1 : Qb) ^ (M + 1) ≠ c := by
    rw [one_pow, hcdef]
    exact fun e => ht (inv_eq_one.1 e.symm)
  let w : Qbˣ := Units.mk0 t0⁻¹ (inv_ne_zero ht0)
  have h1 : c = (w : Qb) ^ (M + 1) := by simp [w, hcdef]
  have h2 : (1 : Qb) = t0 * w := by simp [w, ht0]
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u c 1) w h1 h2 (M - 1)
  obtain ⟨X, hX⟩ := genericFibre_matrix_conj_fibre hM hp hl h0 hc ht' hd e a b d
  refine ⟨DworkFamily.rd X, fun g σ hg hdc => ?_⟩
  obtain ⟨a', z, D⟩ := g0_of p hdc hg
  have hσ := dec_t p hdc D.gt
  have hz0 := z_ne D.zz
  have hσc : σ c = c := by
    rw [hcdef, map_inv₀, map_pow, hσ, mul_pow, D.zz, one_mul]
  have hgal : σ ∈ Gal (k0 (M := M) n u c 1) := mem_k0 (mem_gal_K0_succ_of_actsOnRootsOfUnityByPow hp D.ia D.om) hσc (map_one σ)
  have Eγ := (fibre_galoisAction_statement_allRanks l hM n u c 1 hp).1 σ hgal
  rw [← up_one] at Eγ
  have key := G' g σ z 1 _ (aG hM g) hdc D.zz D.gt (genericAut_actsByPermSubstitution_of_data hM D) Eγ (by
    change t0⁻¹ * z⁻¹ = 1 * σ t0⁻¹
    rw [map_inv₀, hσ, one_mul, mul_inv, mul_comm])
  have e1 := hX _ _ (lin3G hM l j hp hl D (M - 1)).1 key
  have hR : SymmetrisedCharLattice.R l hM n u j c 1 σ = fm l hM n u j c 1 (pb l (gm hM n u c 1 σ) (M - 1)) := by
    unfold SymmetrisedCharLattice.R
    rw [if_pos ⟨hc, ht'⟩]
  change DworkFamily.rd (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1]
  change _ = DworkFamily.rd X * DworkFamily.rd (SymmetrisedCharLattice.R l hM n u j c 1 σ) * (DworkFamily.rd X)⁻¹
  rw [hR]
  simp only [DworkFamily.rd, map_mul, map_inv]

theorem spec0G (p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) :
    ∃ X : GL (Fin n) (kl l), ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → residualMonodromy₂ hM l j n u g = X * DworkFamily.rd (SymmetrisedCharLattice.V0 l hM n u j σ z) * X⁻¹ := by
  have hd := dwork_rank_vanishing_of_fermat_allRanks hM hp hl h0
  have ht : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u 1 0) 1 (by simp) (by simp) (M - 1)
  obtain ⟨X, hX⟩ := genericFibre_matrix_conj_fibre hM hp hl h0 one_ne_zero ht hd e a b d
  refine ⟨DworkFamily.rd X, fun g σ z hg hdc hgz => ?_⟩
  obtain ⟨a', z', D⟩ := g0_of p hdc hg
  obtain rfl : z' = z := constantHom_injective (mul_right_cancel₀ tt_ne (D.gt.symm.trans hgz))
  have hz0 := z_ne D.zz
  have hgal : σ ∈ Gal (k0 (M := M) n u 1 0) := mem_k0 (mem_gal_K0_succ_of_actsOnRootsOfUnityByPow hp D.ia D.om) (map_one σ) (map_zero σ)
  have Eg := (fibre_galoisAction_statement_allRanks l hM n u 1 0 hp).1 σ hgal
  have sd : IsSub (iq hM n u 1 0) (up z'⁻¹) 1 ((fA hM n u 1 0).d z'⁻¹) :=
    isSub_substitution_dworkForm (iqH hM n u 1 0) (up z'⁻¹) 1 rfl (fun k => by
      by_cases h : k = 0
      · subst h; rw [up_zero, inv_pow, D.zz, inv_one]
      · rw [up_ne _ h, one_pow]) (zero_mul _)
  have Ec := (isSub_iff.1 sd).2.comp Eg
  have s1 : (RingHom.id Qb).comp (σ : Qb →+* Qb) = σ := RingHom.id_comp _
  have s2 : (fun k : Fin (M + 1) => up z'⁻¹ ((1 : Equiv.Perm (Fin (M + 1))) k) * (RingHom.id Qb) 1) = up z'⁻¹ := by
    funext k
    simp
  rw [s1, s2, mul_one] at Ec
  have key := G' g σ z' z'⁻¹ _ (aG hM g) hdc D.zz D.gt (genericAut_actsByPermSubstitution_of_data hM D) Ec (by
    change (1 : Qb) * z'⁻¹ = z'⁻¹ * σ 1
    rw [map_one, one_mul, mul_one])
  have e1 := hX _ _ (lin3G hM l j hp hl D (M - 1)).1 key
  change DworkFamily.rd (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1, cohomologyPullback_comp₂]
  simp only [DworkFamily.rd, map_mul, map_inv]
  rfl
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace ScalingEigenbasis
open SymmetrisedCharLattice EigenProjectorAlgebra

section arith
variable {M n u : ℕ}

theorem pow_cong {z : Qb} {N : ℕ} (hz : z ^ N = 1) {m m' : ℕ} (h : (m : ZMod N) = m') : z ^ m = z ^ m' := by
  rw [pow_eq_pow_mod m hz, pow_eq_pow_mod m' hz, (ZMod.natCast_eq_natCast_iff' m m' N).1 h]

theorem inv_pow_cong {z : Qb} {N : ℕ} (hz : z ^ N = 1) {m m' : ℕ} (h : ((m + m' : ℕ) : ZMod N) = 0) :
    (z⁻¹) ^ m = z ^ m' := by
  rw [inv_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, pow_cong hz (m' := 0) (by simpa using h), pow_zero]

theorem H_pow {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (s : ℕ) : (fun k => ξ k ^ s) ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by rw [← pow_mul, mul_comm, pow_mul, h.1, one_pow], by rw [Finset.prod_pow, h.2, one_pow]⟩

theorem pow_pow_H {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) {c c' : ℕ} (hc : ((c * c' : ℕ) : ZMod (M + 1)) = 1) :
    (fun k => (ξ k ^ c) ^ c') = ξ := by
  funext k
  rw [← pow_mul, pow_cong (h.1 k) (m' := 1) (by simpa using hc), pow_one]

theorem sum_pow {X : Type*} [AddCommMonoid X] {s s' : ℕ} (hs : ((s * s' : ℕ) : ZMod (M + 1)) = 1)
    (f : (Fin (M + 1) → Qb) → X) : ∑ ξ ∈ DiagonalGroupFinset M, f (fun k => ξ k ^ s) = ∑ ξ ∈ DiagonalGroupFinset M, f ξ := by
  have h1 : ((s' * s : ℕ) : ZMod (M + 1)) = 1 := by rwa [mul_comm]
  refine Finset.sum_nbij' (fun ξ k => ξ k ^ s) (fun ξ k => ξ k ^ s') ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_pow (mem_HF.1 h) s)
  · exact fun ξ h => mem_HF.2 (H_pow (mem_HF.1 h) s')
  · exact fun ξ h => pow_pow_H (mem_HF.1 h) hs
  · exact fun ξ h => pow_pow_H (mem_HF.1 h) h1
  · exact fun _ _ => rfl

theorem sum_inv {X : Type*} [AddCommMonoid X] (f : (Fin (M + 1) → Qb) → X) :
    ∑ ξ ∈ DiagonalGroupFinset M, f ξ⁻¹ = ∑ ξ ∈ DiagonalGroupFinset M, f ξ := by
  refine Finset.sum_nbij' (fun ξ => ξ⁻¹) (fun ξ => ξ⁻¹) ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_inv (mem_HF.1 h))
  · exact fun ξ h => mem_HF.2 (H_inv (mem_HF.1 h))
  · exact fun ξ _ => inv_inv ξ
  · exact fun ξ _ => inv_inv ξ
  · exact fun _ _ => rfl

theorem memPowersMod_mul_succ₂ (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {a b : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a)
    (hb : DworkFamily.MemPowersMod (M + 1) n u b) : DworkFamily.MemPowersMod (M + 1) n u (a * b) := by
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨k, _, rfl⟩ := hb
  refine ⟨(i + k) % n, Nat.mod_lt _ h.np.pos, ?_⟩
  rw [← pow_add, ← pow_mod_orderOf, h.ord]

theorem memPowersMod_succ_exists_right_inv (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) :
    ∃ b', DworkFamily.MemPowersMod (M + 1) n u b' ∧ b * b' = 1 := by
  obtain ⟨i, hi, rfl⟩ := hb
  refine ⟨(u : ZMod (M + 1)) ^ ((n - i) % n), ⟨_, Nat.mod_lt _ h.np.pos, rfl⟩, ?_⟩
  have e : (u : ZMod (M + 1)) ^ ((n - i) % n) = (u : ZMod (M + 1)) ^ (n - i) := by
    rw [← h.ord, pow_mod_orderOf]
  rw [e, ← pow_add, Nat.add_sub_cancel' hi.le]
  have := pow_orderOf_eq_one (u : ZMod (M + 1))
  rwa [h.ord] at this

theorem label_succ_mul_left (h : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a) (k : ZMod (M + 1)) :
    DworkFamily.lab (M + 1) n u (a * k) = a * DworkFamily.lab (M + 1) n u k := by
  obtain ⟨a', ha', e⟩ := memPowersMod_succ_exists_right_inv h ha
  have h0 : a * k = 0 ↔ k = 0 := ⟨fun h1 => by
    have := congrArg (a' * ·) h1
    simpa [← mul_assoc, mul_comm a' a, e] using this, fun h1 => by simp [h1]⟩
  have hA : DworkFamily.MemPowersMod (M + 1) n u (a * k) ↔ DworkFamily.MemPowersMod (M + 1) n u k := ⟨fun h' => by
    have := memPowersMod_mul_succ₂ h ha' h'
    rwa [← mul_assoc, mul_comm a' a, e, one_mul] at this, memPowersMod_mul_succ₂ h ha⟩
  unfold DworkFamily.lab
  simp only [h0, hA]
  split_ifs <;> simp

theorem natCast_labelNat_eq_label (k : Fin (M + 1)) :
    ((DworkFamily.labelNat (M + 1) n u k : ℕ) : ZMod (M + 1)) = DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) :=
  ZMod.natCast_zmod_val _
end arith

section ops
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

def WeightedGroupAverage₂ (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (f : (Fin (M + 1) → Qb) → Ql l) : W →ₗ[Ql l] W :=
  ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ • ∑ ξ ∈ DiagonalGroupFinset M, f ξ • D ξ

variable {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}

theorem weightedGroupAverage_congr₂ {f g : (Fin (M + 1) → Qb) → Ql l} (h : ∀ ξ ∈ DiagonalRootsProdOne M, f ξ = g ξ) : WeightedGroupAverage₂ D f = WeightedGroupAverage₂ D g := by
  unfold WeightedGroupAverage₂
  congr 1
  exact Finset.sum_congr rfl fun ξ hξ => by rw [h ξ (mem_HF.1 hξ)]

theorem weightedGroupAverage_conj₂ (φ : (Fin (M + 1) → Qb) → (Fin (M + 1) → Qb))
    (hφ : ∀ g : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W), ∑ ξ ∈ DiagonalGroupFinset M, g (φ ξ) = ∑ ξ ∈ DiagonalGroupFinset M, g ξ)
    (A A' : W →ₗ[Ql l] W) (h : ∀ ξ ∈ DiagonalRootsProdOne M, A' ∘ₗ D (φ ξ) ∘ₗ A = D ξ) (f : (Fin (M + 1) → Qb) → Ql l) :
    A' ∘ₗ WeightedGroupAverage₂ D f ∘ₗ A = WeightedGroupAverage₂ D (fun ξ => f (φ ξ)) := by
  unfold WeightedGroupAverage₂
  rw [LinearMap.smul_comp, LinearMap.comp_smul, sum_comp', comp_sum', ← hφ (fun ξ => A' ∘ₗ (f ξ • D ξ) ∘ₗ A)]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, h ξ (mem_HF.1 hξ)]

theorem weightedGroupAverage_adjoint₂ (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (h : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (D ξ⁻¹ x) y = B x (D ξ y))
    (f : (Fin (M + 1) → Qb) → Ql l) (x y : W) : B (WeightedGroupAverage₂ D (fun ξ => f ξ⁻¹) x) y = B x (WeightedGroupAverage₂ D f y) := by
  have e : WeightedGroupAverage₂ D (fun ξ => f ξ⁻¹) = ((Nat.card (DiagonalRootsProdOne M) : Ql l))⁻¹ • ∑ ξ ∈ DiagonalGroupFinset M, f ξ • D ξ⁻¹ := by
    unfold WeightedGroupAverage₂
    rw [← sum_inv (fun ξ => f ξ • D ξ⁻¹)]
    simp only [inv_inv]
  rw [e]
  unfold WeightedGroupAverage₂
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun ξ hξ => by rw [h ξ (mem_HF.1 hξ)]

theorem trace_adj [FiniteDimensional (Ql l) W] (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (S S' : W →ₗ[Ql l] W) (h : ∀ x y, B (S' x) y = B x (S y)) :
    LinearMap.trace (Ql l) W S' = LinearMap.trace (Ql l) W S := by
  have hinj : Function.Injective B :=
    (injective_iff_map_eq_zero B).2 fun x hx => hB x fun y => by rw [hx]; rfl
  have hbij : Function.Bijective (show W →ₗ[Ql l] Module.Dual (Ql l) W from B) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj⟩
  let e : W ≃ₗ[Ql l] Module.Dual (Ql l) W := LinearEquiv.ofBijective _ hbij
  have h1 : e.conj S' = Module.Dual.transpose (R := Ql l) S := by
    ext φ w
    obtain ⟨x, rfl⟩ := e.surjective φ
    simp [LinearEquiv.conj_apply, e, h, Module.Dual.transpose_apply]
  rw [← LinearMap.trace_conj' S' e, h1, LinearMap.trace_transpose']
end ops
end ScalingEigenbasis
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace ScalingEigenbasis
open SymmetrisedCharLattice EigenProjectorAlgebra

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem natCast_neg_mul_labelNat_add_eq_zero (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a) (hu : IsUnit a)
    (k : Fin (M + 1)) : (((-a).val * DworkFamily.labelNat (M + 1) n u k + DworkFamily.labelNat (M + 1) n u (pm M a k) : ℕ) : ZMod (M + 1)) = 0 := by
  rw [Nat.cast_add, Nat.cast_mul, natCast_labelNat_eq_label, natCast_labelNat_eq_label, EigenProjectorAlgebra.natCast_val_mulPerm hu, label_succ_mul_left hp ha, ZMod.natCast_zmod_val]
  ring

theorem characterValue_substitutions_eq (j : Qb →+* Ql l) (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a)
    (hu : IsUnit a) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) :
    diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ((fun k => ξ (pm M a k))⁻¹ k) ^ (-a).val) =
      diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
  have key : ∀ k, j (((fun k => ξ (pm M a k))⁻¹ k) ^ (-a).val) ^ DworkFamily.labelNat (M + 1) n u k =
      j (ξ (pm M a k)) ^ DworkFamily.labelNat (M + 1) n u (pm M a k) := fun k => by
    rw [← map_pow, ← map_pow, ← pow_mul]
    exact congrArg j (inv_pow_cong (hξ.1 _) (natCast_neg_mul_labelNat_add_eq_zero hp ha hu k))
  unfold diagonalCharValue
  rw [← Equiv.prod_comp (pm M a) (fun k => j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k)]
  exact Finset.prod_congr rfl fun k _ => key k

theorem symmetrisedLatticePolarisation_aux₂ {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l)
    (a t t' : ZMod (M + 1)) (Gs Gs' G G' : W →ₗ[Ql l] W) (e : Ql l)
    (hs : Sys l n u L D P) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hBD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (D ξ x) (D ξ y) = B x y)
    (hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (P b x) (P b y) = B x y)
    (ha : DworkFamily.MemPowersMod (M + 1) n u a) (ht : DworkFamily.MemPowersMod (M + 1) n u t) (htt : t * t' = 1)
    (hNs : Nrm l n u D P (-a) Gs) (hs1 : Gs ∘ₗ Gs' = LinearMap.id) (hs2 : Gs' ∘ₗ Gs = LinearMap.id)
    (hN : Nrm l n u D P t G) (hG1 : G ∘ₗ G' = LinearMap.id) (hG2 : G' ∘ₗ G = LinearMap.id)
    (hBG : ∀ x y, e * B (G x) (G y) = B x y) :
    e * LinearMap.trace (Ql l) W (P t' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D) =
      LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D) := by
  have := hs.fd
  have hp := hs.par
  have tc : ∀ f g : W →ₗ[Ql l] W, LinearMap.trace (Ql l) W (f ∘ₗ g) = LinearMap.trace (Ql l) W (g ∘ₗ f) :=
    fun f g => LinearMap.trace_mul_comm _ f g
  obtain ⟨a', ha', haa⟩ := memPowersMod_succ_exists_right_inv hp ha
  obtain ⟨t'', ht'', e2⟩ := memPowersMod_succ_exists_right_inv hp ht
  have ett : t'' = t' := by
    calc t'' = t'' * (t * t') := by rw [htt, mul_one]
      _ = (t * t'') * t' := by ring
      _ = t' := by rw [e2, one_mul]
  subst ett
  have hu : IsUnit a := ⟨⟨a, a', haa, by rw [mul_comm]; exact haa⟩, rfl⟩
  have hPP : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → b * b' = 1 → P b ∘ₗ P b' = LinearMap.id :=
    fun b b' hb hb' h => by rw [← hs.Pm b b' hb hb', h, hs.P1]
  have hG'c : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → G' ∘ₗ P b = P b ∘ₗ G' := fun b hb => by
    calc G' ∘ₗ P b = G' ∘ₗ P b ∘ₗ (G ∘ₗ G') := by rw [hG1, LinearMap.comp_id]
      _ = G' ∘ₗ (P b ∘ₗ G) ∘ₗ G' := by simp only [LinearMap.comp_assoc]
      _ = (G' ∘ₗ G) ∘ₗ P b ∘ₗ G' := by rw [← hN.1 b hb]; simp only [LinearMap.comp_assoc]
      _ = P b ∘ₗ G' := by rw [hG2, LinearMap.id_comp]
  set f0 := diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) with hf0
  have hE : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D = WeightedGroupAverage₂ D f0 := eigenProjector_eq_sum j _ D
  rw [hE]
  have hss : (((-a).val * (-a').val : ℕ) : ZMod (M + 1)) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_mul_neg, haa]
  have E1 : Gs' ∘ₗ WeightedGroupAverage₂ D f0 ∘ₗ Gs = WeightedGroupAverage₂ D (fun ξ => f0 (fun k => ξ k ^ (-a).val)) :=
    weightedGroupAverage_conj₂ (fun ξ k => ξ k ^ (-a).val) (fun g => sum_pow hss g) Gs Gs' (fun ξ hξ => by
      rw [← hNs.2 ξ hξ, ← LinearMap.comp_assoc, hs2, LinearMap.id_comp]) f0
  set f1 : (Fin (M + 1) → Qb) → Ql l := fun ξ => f0 (fun k => ξ k ^ (-a).val) with hf1
  have T1 : LinearMap.trace (Ql l) W (P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage₂ D f0) =
      LinearMap.trace (Ql l) W (P t'' ∘ₗ G ∘ₗ WeightedGroupAverage₂ D f1) := by
    have hc : Gs ∘ₗ P t'' = P t'' ∘ₗ Gs := hNs.1 t'' ht''
    have e1 : P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage₂ D f0 = Gs ∘ₗ (P t'' ∘ₗ G ∘ₗ Gs' ∘ₗ WeightedGroupAverage₂ D f0) := by
      calc P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage₂ D f0 = (P t'' ∘ₗ Gs) ∘ₗ (G ∘ₗ Gs' ∘ₗ WeightedGroupAverage₂ D f0) := by
            simp only [LinearMap.comp_assoc]
        _ = _ := by rw [← hc]; simp only [LinearMap.comp_assoc]
    rw [e1, tc, ← E1]
    simp only [LinearMap.comp_assoc]
  have hDinv : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (D ξ⁻¹ x) y = B x (D ξ y) := fun ξ hξ x y => by
    have h1 : D ξ⁻¹ ∘ₗ D ξ = LinearMap.id := by
      rw [← hs.Dm _ (H_inv hξ) _ hξ]
      have : ξ⁻¹ * ξ = fun _ => 1 := by
        funext k
        simp [H_ne hξ k]
      rw [this, hs.D1]
    have h2 := hBD _ (H_inv hξ) x (D ξ y)
    rw [← h2, ← LinearMap.comp_apply (D ξ⁻¹) (D ξ), h1, LinearMap.id_apply]
  set f2 : (Fin (M + 1) → Qb) → Ql l := fun ξ => f1 ξ⁻¹ with hf2
  have T2 : e * LinearMap.trace (Ql l) W (P t'' ∘ₗ G ∘ₗ WeightedGroupAverage₂ D f1) =
      LinearMap.trace (Ql l) W (WeightedGroupAverage₂ D f2 ∘ₗ G' ∘ₗ P t) := by
    rw [← smul_eq_mul, ← map_smul]
    refine (trace_adj B hB _ _ fun x y => ?_).symm
    have g1 : ∀ w, G (G' w) = w := fun w => LinearMap.congr_fun hG1 w
    have p1 : ∀ w, P t'' (P t w) = w := fun w => LinearMap.congr_fun (hPP t'' t ht'' ht (by rw [mul_comm]; exact e2)) w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [weightedGroupAverage_adjoint₂ B hDinv f1, ← hBG, g1, ← hBP t'' ht'', p1]
  have E3 : P a ∘ₗ WeightedGroupAverage₂ D f2 ∘ₗ P a' = WeightedGroupAverage₂ D (fun ξ => f2 (fun k => ξ (pm M a k))) :=
    weightedGroupAverage_conj₂ (fun ξ k => ξ (pm M a k)) (fun g => sum_diagonalGroupFinset_comp_perm (pm M a) g) (P a') (P a) (fun ξ hξ => by
      rw [← LinearMap.comp_assoc, ← hs.PD a ha ξ hξ, LinearMap.comp_assoc, hPP a a' ha ha' haa, LinearMap.comp_id]) f2
  have E4 : WeightedGroupAverage₂ D (fun ξ => f2 (fun k => ξ (pm M a k))) = WeightedGroupAverage₂ D f0 :=
    weightedGroupAverage_congr₂ fun ξ hξ => characterValue_substitutions_eq j hp ha hu hξ
  have hPt : P a' ∘ₗ P t ∘ₗ P a = P t := by
    rw [← hs.Pm t a ht ha, ← hs.Pm a' _ ha' (memPowersMod_mul_succ₂ hp ht ha)]
    congr 1
    calc a' * (t * a) = (a * a') * t := by ring
      _ = t := by rw [haa, one_mul]
  have T3 : LinearMap.trace (Ql l) W (WeightedGroupAverage₂ D f2 ∘ₗ G' ∘ₗ P t) =
      LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ WeightedGroupAverage₂ D f0) := by
    rw [← E4, ← E3]
    calc LinearMap.trace (Ql l) W (WeightedGroupAverage₂ D f2 ∘ₗ G' ∘ₗ P t)
        = LinearMap.trace (Ql l) W ((G' ∘ₗ P t) ∘ₗ WeightedGroupAverage₂ D f2) := tc _ _
      _ = LinearMap.trace (Ql l) W ((P t ∘ₗ G') ∘ₗ WeightedGroupAverage₂ D f2) := by rw [hG'c t ht]
      _ = LinearMap.trace (Ql l) W (((P a' ∘ₗ P t ∘ₗ P a) ∘ₗ G') ∘ₗ WeightedGroupAverage₂ D f2) := by rw [hPt]
      _ = LinearMap.trace (Ql l) W (P a' ∘ₗ (P t ∘ₗ (P a ∘ₗ G') ∘ₗ WeightedGroupAverage₂ D f2)) := by
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace (Ql l) W (P a' ∘ₗ (P t ∘ₗ (G' ∘ₗ P a) ∘ₗ WeightedGroupAverage₂ D f2)) := by rw [hG'c a ha]
      _ = LinearMap.trace (Ql l) W ((P t ∘ₗ (G' ∘ₗ P a) ∘ₗ WeightedGroupAverage₂ D f2) ∘ₗ P a') := tc _ _
      _ = _ := by simp only [LinearMap.comp_assoc]
  rw [T1, T2, T3]
end ScalingEigenbasis

end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace ScalingEigenbasis
open SymmetrisedCharLattice EigenProjectorAlgebra

variable {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem gen_line (Λ : Submodule (Ol l) W) (hfg : Λ.FG) (v : W) (p : W →ₗ[Ql l] W)
    (hp : ∀ x ∈ Λ, p x ∈ Λ) (hl : ∀ x ∈ Λ, ∃ c : Ql l, p x = c • v)
    (hne : ∃ x ∈ Λ, p x ≠ 0) :
    ∃ w ∈ Λ, (∃ c : Ql l, c ≠ 0 ∧ w = c • v) ∧ ∀ x ∈ Λ, ∃ d : Ol l, p x = d • w := by
  obtain ⟨S, hS⟩ := hfg
  have hSΛ : ∀ s ∈ S, s ∈ Λ := fun s hs => hS ▸ Submodule.subset_span hs
  have h1 : ∀ x, ∃ c : Ql l, x ∈ Λ → p x = c • v := fun x => by
    by_cases hx : x ∈ Λ
    · obtain ⟨c, hc⟩ := hl x hx
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose cf hcf using h1
  have h2 : ∃ s ∈ S, cf s ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hx, hx0⟩ := hne
    refine hx0 ?_
    have hle : Λ ≤ (LinearMap.ker p).restrictScalars (Ol l) := by
      rw [← hS, Submodule.span_le]
      intro s hs
      have := hcf s (hSΛ s hs)
      rw [hcon s hs, zero_smul] at this
      exact this
    exact hle hx
  obtain ⟨s1, hs1, hs1c⟩ := h2
  obtain ⟨g, hgS, hmax⟩ := Finset.exists_max_image S (fun s => (Ol l).valuation (cf s)) ⟨s1, hs1⟩
  have hg0 : cf g ≠ 0 := fun e => by
    have := hmax s1 hs1
    simp only [e, map_zero, le_zero_iff] at this
    exact hs1c ((map_eq_zero _).1 this)
  refine ⟨p g, hp g (hSΛ g hgS), ⟨cf g, hg0, hcf g (hSΛ g hgS)⟩, ?_⟩
  have hle : Λ ≤ (Submodule.span (Ol l) {p g}).comap ((p.restrictScalars (Ol l))) := by
    rw [← hS, Submodule.span_le]
    intro s hs
    have hd : cf s / cf g ∈ Ol l := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax s hs) zero_le'
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hd⟩, ?_⟩
    show (cf s / cf g) • p g = p s
    rw [hcf g (hSΛ g hgS), hcf s (hSΛ s hs), smul_smul, div_mul_cancel₀ _ hg0]
  intro x hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hle hx)
  exact ⟨d, hd.symm⟩

theorem basis_of_proj {n : ℕ} (Λ : Submodule (Ol l) W) (hfg : Λ.FG) (v : Fin n → W)
    (hv : LinearIndependent (Ql l) v) (π : Fin n → (W →ₗ[Ql l] W)) (hπΛ : ∀ m, ∀ x ∈ Λ, π m x ∈ Λ)
    (hπv : ∀ m m', π m (v m') = if m = m' then v m else 0)
    (hΛ : ∀ x ∈ Λ, x ∈ Submodule.span (Ql l) (Set.range v))
    (hv' : ∀ m, v m ∈ Submodule.span (Ql l) (Λ : Set W)) :
    ∃ b : Module.Basis (Fin n) (Ol l) Λ, ∀ m, ∃ c : Ql l, (b m : W) = c • v m := by
  have hco : ∀ x ∈ Λ, ∃ c : Fin n → Ql l, x = ∑ i, c i • v i := fun x hx => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Ql l)).1 (hΛ x hx)
    exact ⟨c, hc.symm⟩
  have hπc : ∀ (c : Fin n → Ql l) m, π m (∑ i, c i • v i) = c m • v m := fun c m => by
    simp [map_sum, hπv]
  have hne : ∀ m, ∃ x ∈ Λ, π m x ≠ 0 := fun m => by
    by_contra hcon
    push_neg at hcon
    have hle : Submodule.span (Ql l) (Λ : Set W) ≤ LinearMap.ker (π m) :=
      Submodule.span_le.2 fun x hx => hcon x hx
    have h1 := hle (hv' m)
    rw [LinearMap.mem_ker, hπv, if_pos rfl] at h1
    exact hv.ne_zero m h1
  have hgen := fun m => gen_line Λ hfg (v m) (π m) (hπΛ m) (fun x hx => by
    obtain ⟨c, rfl⟩ := hco x hx
    exact ⟨c m, hπc c m⟩) (hne m)
  choose w hwΛ hwc hwd using hgen
  choose c hc0 hcw using hwc
  let w' : Fin n → Λ := fun m => ⟨w m, hwΛ m⟩
  have hli : LinearIndependent (Ol l) w' := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 : ∑ m, ((g m : Ql l) * c m) • v m = 0 := by
      have := congrArg (Subtype.val) hg
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul, Submodule.coe_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      show _ = (g m : Ql l) • w m
      rw [hcw m, smul_smul]
    have h2 := Fintype.linearIndependent_iff.1 hv _ h1 i
    exact Subtype.ext ((mul_eq_zero.1 h2).resolve_right (hc0 i))
  have hsp : ⊤ ≤ Submodule.span (Ol l) (Set.range w') := by
    rintro ⟨x, hx⟩ -
    choose d hd using fun m => hwd m x hx
    refine (Submodule.mem_span_range_iff_exists_fun (Ol l)).2 ⟨d, Subtype.ext ?_⟩
    obtain ⟨cc, hcc⟩ := hco x hx
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    show ∑ m, d m • w m = x
    simp only [← hd]
    conv_rhs => rw [hcc]
    rw [hcc]
    exact Finset.sum_congr rfl fun m _ => hπc cc m
  refine ⟨Module.Basis.mk hli hsp, fun m => ⟨c m, ?_⟩⟩
  rw [Module.Basis.mk_apply]
  exact hcw m
end ScalingEigenbasis
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace ScalingEigenbasis
open SymmetrisedCharLattice EigenProjectorAlgebra

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem inv_natCast_succ_mem_integers₂ (hl : ¬ l ∣ M + 1) : (((M + 1 : ℕ) : Ql l))⁻¹ ∈ Ol l := by
  have h1 : ‖((M + 1 : ℕ) : Ql l)‖ = 1 := by
    have : ((M + 1 : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) ((M + 1 : ℕ) : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends l _).trans ?_
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl)
  have h2 : ‖(((M + 1 : ℕ) : Ql l))⁻¹‖ = 1 := by
    rw [norm_inv, h1, inv_one]
  have h3 : (Valued.v : Valuation (Ql l) NNReal) (((M + 1 : ℕ) : Ql l))⁻¹ = 1 := by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.coe_injective (by simpa using h2)
  exact (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq h3)

theorem root_ne {z : Qb} (hz : z ^ (M + 1) = 1) : z ≠ 0 := fun e => by
  rw [e, zero_pow (Nat.succ_ne_zero _)] at hz
  exact zero_ne_one hz

theorem char_sum (j : Qb →+* Ql l) {c c' : ℕ} (hc : c < M + 1) (hc' : c' < M + 1) (hne : c ≠ c') :
    ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z⁻¹) ^ c * (j z) ^ c' = 0 := by
  obtain ⟨ζ, hζ⟩ := prim M
  have hζ1 : ζ ^ (M + 1) = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := root_ne hζ1
  set f : Qb → Ql l := fun z => (j z⁻¹) ^ c * (j z) ^ c' with hf
  have h1 : ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), f (ζ * z) =
      ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), f z := by
    refine Finset.sum_nbij' (fun z => ζ * z) (fun z => ζ⁻¹ * z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact T_mem.2 (by rw [mul_pow, hζ1, T_mem.1 hz, one_mul])
    · intro z hz
      exact T_mem.2 (by rw [mul_pow, inv_pow, hζ1, T_mem.1 hz, inv_one, one_mul])
    · intro z _
      exact inv_mul_cancel_left₀ hζ0 z
    · intro z _
      exact mul_inv_cancel_left₀ hζ0 z
    · exact fun _ _ => rfl
  have h2 : ∀ z, f (ζ * z) = f ζ * f z := fun z => by
    simp only [hf, mul_inv, map_mul, mul_pow]
    ring
  simp only [h2, ← Finset.mul_sum] at h1
  have h3 : f ζ ≠ 1 := fun e => by
    have e1 : j ((ζ⁻¹) ^ c * ζ ^ c') = 1 := by
      rw [map_mul, map_pow, map_pow]
      exact e
    have e2 : (ζ⁻¹) ^ c * ζ ^ c' = 1 := j.injective (by rw [e1, map_one])
    have e3 : ζ ^ c' = ζ ^ c := by
      rw [inv_pow] at e2
      exact (inv_mul_eq_one₀ (pow_ne_zero _ hζ0)).1 e2 |>.symm
    exact hne (hζ.pow_inj hc' hc e3).symm
  have h4 : (f ζ - 1) * ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), f z = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h3)

def prj (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (M c : ℕ) : W →ₗ[Ql l] W :=
  (((M + 1 : ℕ) : Ql l))⁻¹ • ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), ((j z⁻¹) ^ c) • Z z

theorem prj_eig (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) {c c' : ℕ} (hc : c < M + 1) (hc' : c' < M + 1)
    {v : W} (hv : ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z) ^ c' • v) :
    prj j Z M c v = if c = c' then v else 0 := by
  have e : prj j Z M c v = ((((M + 1 : ℕ) : Ql l))⁻¹ *
      ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z⁻¹) ^ c * (j z) ^ c') • v := by
    simp only [prj, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hv z (T_mem.1 hz), smul_smul]
  rw [e]
  split_ifs with h
  · subst h
    have h1 : ∀ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z⁻¹) ^ c * (j z) ^ c = 1 := fun z hz => by
      rw [← mul_pow, ← map_mul, inv_mul_cancel₀ (root_ne (T_mem.1 hz)), map_one, one_pow]
    have h2 : (Polynomial.nthRootsFinset (M + 1) (1 : Qb)).card = M + 1 := by
      have := T_card M
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    rw [Finset.sum_congr rfl h1, Finset.sum_const, h2, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero M), one_smul]
  · rw [char_sum j hc hc' h, mul_zero, zero_smul]

theorem prj_mem (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (c : ℕ) (hl : ¬ l ∣ M + 1) (Λ : Submodule (Ol l) W)
    (h : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ x ∈ Λ, Z z x ∈ Λ) {x : W} (hx : x ∈ Λ) : prj j Z M c x ∈ Λ := by
  simp only [prj, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Λ.smul_mem ⟨_, inv_natCast_succ_mem_integers₂ hl⟩ (sum_mem fun z hz => ?_)
  have hz1 : z ^ (M + 1) = 1 := T_mem.1 hz
  have hr : (j z⁻¹) ^ c ∈ Ol l :=
    pow_mem (mem_integers_of_pow_succ_eq_one₂ l (N := M) (by rw [← map_pow, inv_pow, hz1, inv_one, map_one])) _
  exact Λ.smul_mem ⟨_, hr⟩ (h z hz1 x hx)

theorem val_pow_ne (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {m m' : Fin n} (h : m ≠ m') :
    ((u : ZMod (M + 1)) ^ m.val).val ≠ ((u : ZMod (M + 1)) ^ m'.val).val := fun e => by
  have e1 := ZMod.val_injective (M + 1) e
  have hU : orderOf (u_unit hp).unit = n := by
    rw [← orderOf_units, IsUnit.unit_spec]
    exact hp.ord
  have e2 : (u_unit hp).unit ^ m.val = (u_unit hp).unit ^ m'.val :=
    Units.ext (by simpa using e1)
  have := pow_injOn_Iio_orderOf (x := (u_unit hp).unit)
  rw [hU] at this
  exact h (Fin.ext (this m.2 m'.2 e2))

theorem exists_eigenbasis_symmetrisedLattice (h2 : T.SymmetrisedLatticeFree) (h3 : T.SymmetrisedLatticeAutTrace) {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (hs : Sys l n u L D P)
    (hZN : ∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) (hZ1 : Z 1 = LinearMap.id)
    (hZm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z')
    (hZL : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ v ∈ L, Z z v ∈ L)
    (hfr : Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u D P) = n)
    (hev : ∀ m < n, ∃ v ∈ SymmetrisedEigenspace₂ l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v) :
    ∃ b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P), ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n,
      Z z (b m : W) = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : W) := by
  have := hs.fd
  have hp := hs.par
  have hev' : ∀ m : Fin n, ∃ v ∈ SymmetrisedEigenspace₂ l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • v := fun m => hev m m.2
  choose v hvS hv0 hvZ using hev'
  have hπv : ∀ m m', prj j Z M ((u : ZMod (M + 1)) ^ (m : Fin n).val).val (v m') = if m = m' then v m else 0 := by
    intro m m'
    rw [prj_eig j Z (ZMod.val_lt _) (ZMod.val_lt _) (hvZ m')]
    by_cases h : m = m'
    · subst h
      simp
    · rw [if_neg h, if_neg (val_pow_ne hp h)]
  have hli : LinearIndependent (Ql l) v := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 := congrArg (prj j Z M ((u : ZMod (M + 1)) ^ i.val).val) hg
    simp only [map_sum, map_smul, hπv, map_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h1
    exact (smul_eq_zero.1 h1).resolve_right (hv0 i)
  have hspan : Submodule.span (Ql l) (Set.range v) = SymmetrisedEigenspace₂ l j n u D P := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨m, rfl⟩
      exact hvS m
    · rw [finrank_span_eq_card hli, hfr, Fintype.card_fin]
  have hRestrictionMapsStabilizers : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ x ∈ SymmetrisedEigenlattice₂ l j n u L D P, Z z x ∈ SymmetrisedEigenlattice₂ l j n u L D P := by
    intro z hz x hx
    have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
    have hz0 : z ≠ 0 := root_ne hz
    have i1 : Z z ∘ₗ Z z⁻¹ = LinearMap.id := by rw [← hZm z _ hz hz', mul_inv_cancel₀ hz0, hZ1]
    have i2 : Z z⁻¹ ∘ₗ Z z = LinearMap.id := by rw [← hZm _ z hz' hz, inv_mul_cancel₀ hz0, hZ1]
    have hA : DworkFamily.MemPowersMod (M + 1) n u 1 := ⟨0, hp.np.pos, by simp⟩
    exact ((h3 l j 1 1 (Z z) (Z z⁻¹) hs hA (one_mul 1) (hZN z hz) (hZN _ hz') i1 i2 (hZL z hz) (hZL _ hz')).1.2 x).2 hx
  obtain ⟨b0⟩ := (h2 l j hs).1
  have hb0 := ((h2 l j hs).2 b0).2
  obtain ⟨b, hb⟩ := basis_of_proj (SymmetrisedEigenlattice₂ l j n u L D P) (symmetrisedLattice_fg₂ j hs) v hli
    (fun m => prj j Z M ((u : ZMod (M + 1)) ^ m.val).val)
    (fun m x hx => prj_mem j Z _ hs.lN _ hRestrictionMapsStabilizers hx) hπv
    (fun x hx => by rw [hspan]; exact hx.2)
    (fun m => by
      have h1 := hvS m
      rw [← hb0] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨i, rfl⟩
      exact (b0 i).2)
  refine ⟨b, fun z hz m => ?_⟩
  obtain ⟨c, hc⟩ := hb m
  rw [hc, map_smul, hvZ m z hz, smul_comm]
end ScalingEigenbasis
end DworkFamily.DworkGeometryAllRanks
end
end
section

namespace DworkFamily.DworkGeometryAllRanks

open ScalingEigenbasis in
theorem symmetrisedLatticePolarisation_of_basicFacts (_h1 : T.EigenProjectorBasicFacts) : T.SymmetrisedLatticePolarisation := by
  intro l _ M n u W _ _ L D P j B a t t' Gs Gs' G G' e hs hB hBD hBP ha ht htt hNs hs1 hs2 hN hG1 hG2 hBG
  exact symmetrisedLatticePolarisation_aux₂ j B a t t' Gs Gs' G G' e hs hB hBD hBP ha ht htt hNs hs1 hs2 hN hG1 hG2 hBG

open ScalingEigenbasis in
theorem symmetrisedLatticeEigenbasis_of_free (_h1 : T.EigenProjectorBasicFacts) (h2 : T.SymmetrisedLatticeFree) (h3 : T.SymmetrisedLatticeAutTrace) : T.SymmetrisedLatticeEigenbasis := by
  intro l _ M n u W _ _ L D P j Z hs hZN hZ1 hZm hZL hfr hev
  exact exists_eigenbasis_symmetrisedLattice h2 h3 j Z hs hZN hZ1 hZm hZL hfr hev
end DworkFamily.DworkGeometryAllRanks

end

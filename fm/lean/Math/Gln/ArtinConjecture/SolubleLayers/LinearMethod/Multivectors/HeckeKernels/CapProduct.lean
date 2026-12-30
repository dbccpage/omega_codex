import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.Commutation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors.HeckeKernels
open Op hiding Level
open Op.AdelicRules
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂ cpt)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {S : Set (RamanujanSelberg.Pl K)} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N}
  {R δ I : Type} [Field R] [Fintype δ] [DecidableEq δ] {L L' : Op.Level K N R δ} {k : Op.Ker K N R δ δ} {η : AdelicCochain K N R δ}

def capBilinearMap (f : Chain K N) : AdelicCochain K N R δ →ₗ[R] Op.Ker K N R δ δ →ₗ[R] AdelicCochain K N R δ := by
  refine .mk₂ R (fun η k => cap f k η) ?_ ?_ ?_ ?_ <;> intros <;> funext s a <;> obtain ⟨n, m, s', t, a', -, e⟩ := exists_cap_eq f s <;>
    simp only [Pi.add_apply, Pi.smul_apply, e, add_vecMul, vecMul_add, smul_vecMul, vecMul_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (m _) (_ : R)]
theorem cap_eq (f) : cap f k η = capBilinearMap f η k := rfl

variable (R) in
def coboundaryEnd {M : Type} [AddCommGroup M] [Module R M] : Module.End R (List I → M) :=
  ⟨⟨cob, fun _ _ => funext fun _ => Z.K.cob_add ..⟩, fun r c => funext fun _ => Z.K.cob_smul (c := c) r⟩

theorem coboundaryEnd_apply {M : Type} [AddCommGroup M] [Module R M] (c : List I → M) : coboundaryEnd R c = cob c := rfl

theorem shift_cor {G A : Type} [Group G] [Ring A] [Fintype I] {U U' : Subgroup G} (σ : U →* A) (σ' : U' →* A) (y : G) (M : A)
    (conj : ∀ u' : U', ∃ u : U, u.1 = y⁻¹ * u' * y ∧ M * σ' u' = σ u * M) (j : I → U) (reps : ∀ u : U, ∃! i, y * ((j i)⁻¹ * u).1 * y⁻¹ ∈ U') :
    ∃ c : G → A, (∀ u : U, σ u * c (y * u) = M) ∧ (∀ (u : U) (u' : U'), c (u.1 * y⁻¹ * u')⁻¹ = σ u * M * σ' u') ∧ StandardTests.Reps U c {()} (fun _ => y) ∧
      StandardTests.Reps U' (c ·⁻¹) .univ (fun i => (j i).1 * y⁻¹) ∧ ∀ (u' : U') (u : U) (x : G), σ u * c (u' * x * u) * σ' u' = c x := by
  obtain ⟨c, v, sp⟩ : ∃ c : G → A, (∀ u : U, c (y * u) = σ u⁻¹ * M) ∧ ∀ x, c x ≠ 0 → ∃ u : U, y * u = x :=
    ⟨Function.extend (fun u : U => y * u) (σ ·⁻¹ * M) 0, ((mul_right_injective y).comp Subtype.val_injective).extend_apply _ _,
      fun x => Not.imp_symm (Function.extend_apply' _ _ x)⟩
  have r : StandardTests.Reps U c {()} fun _ => y := ⟨by simp, fun x n => (sp x n).elim fun u e => ⟨(), by simp, e ▸ (QuotientGroup.mk_mul_of_mem _ u.2).symm⟩⟩
  have C (u' : U') (u : U) (x : G) : σ u * c (u' * x * u) * σ' u' = c x := by
    obtain ⟨a, ha, e⟩ := conj u'
    obtain ⟨b, rfl⟩ | n := em (∃ b : U, y * b = x)
    · rw [show u'.1 * (y * b) * u = y * (a * b * u).1 by simp only [Subgroup.coe_mul, ha, mul_assoc, mul_inv_cancel_left], v, v]
      simp only [mul_assoc, e]; simp only [← mul_assoc, ← σ.map_mul]; congr 2; group
    rw [Not.imp_symm (sp x) n, Not.imp_symm (sp (u' * x * u)) fun ⟨b, e⟩ => n ⟨a⁻¹ * b * u⁻¹, ?_⟩, mul_zero, zero_mul]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ha, eq_inv_mul_of_mul_eq e]; group
  replace reps (u : U) : ∃! i, (QuotientGroup.mk ((j i).1 * y⁻¹) : _ ⧸ U') = QuotientGroup.mk (u.1 * y⁻¹) := by simpa [QuotientGroup.eq, mul_assoc] using reps u
  have r' : StandardTests.Reps U' (c ·⁻¹) .univ fun i => (j i).1 * y⁻¹ := ⟨fun a _ b _ e => (reps (j b)).unique e rfl, fun x n => (sp _ n).elim fun u e => by
    simpa [← inv_eq_iff_eq_inv.2 e] using (reps u⁻¹).exists⟩
  refine ⟨c, by simp [v, ← mul_assoc, ← map_mul], fun u u' => ?_, r, r', C⟩
  rw [← C u' 1]; simpa using congrArg (· * σ' u') (v u⁻¹)

variable (L) in
def exacts : Submodule R (AdelicCochain K N R δ) := (Slant.co L).map (coboundaryEnd R)

theorem of_htpy {F} (h : NullHtpy L L' F) (m : L'.IsCo η) (c : cob η = 0) : F η ∈ exacts L :=
  h.elim fun D h => ⟨D η, (h η m).1, by rw [(h η m).2, c, map_zero, add_zero]; rfl⟩

variable (hk : IsKer L L' (top K N) k) (cl : cob k = 0) (hf : IsFund f)
include hk cl hf

theorem exact_cap (h : η ∈ exacts L') : capBilinearMap (f L'.U) η k ∈ exacts L := by
  obtain ⟨θ, m, rfl⟩ := h
  exact ⟨_, hk.isCo_cap _ θ, hk.cob_cap cl hf m⟩

theorem class_cap {ϰ ϰ'} (fin : S.Finite) (std : L.IsStd p S ϰ) (std' : L'.IsStd p S ϰ')
    (eq : ∀ w ∈ tame p K \ S, ∀ y τ a a', ∑ h ∈ StandardTests.orb y, k τ (a * finitePlaceInclusion₂ w h.out) a' = ∑ h ∈ StandardTests.orb y⁻¹, k τ a (a' * finitePlaceInclusion₂ w h.out))
    {H} (h : IsClass L'.IsCo H η) : IsClass L.IsCo H (cap (f L'.U) k η) := by
  refine ⟨hk.isCo_cap _ _, fun s n => funext fun a => ?_, by rw [hk.cob_cap cl hf h.mem, h.closed, cap_eq, map_zero]; rfl, ?_⟩
  · obtain ⟨_, m, s', t, a', l, e⟩ := exists_cap_eq (f L'.U) s
    simp [e, h.deg _ ((l _).trans_ne n)]
  filter_upwards [h.eig, fin.compl_mem_cofinite, (Ideal.finite_factors (I := .span {(p : 𝓞 K)}) (by simp [NeZero.ne p])).compl_mem_cofinite] with w eig ws wp ϖ hϖ j hj
  have hw : w ∈ tame p K \ S := ⟨by simpa [tame] using wp, ws⟩
  refine (eig ϖ hϖ j hj).imp fun n => ?_
  generalize (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) = y, eigen w (H w) j = e
  obtain ⟨c, C, hc, v, r, -⟩ := StandardTests.exists_cor std hw y
  obtain ⟨c', C', hc', v', -, r'⟩ := StandardTests.exists_cor std' hw y
  have ker t a a' : ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L'.U, c' x.out⁻¹ * k t a (a' * x.out) = ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L.U, k t (a * x.out) a' * c x.out := by
    have r1 := fun u => hk.right u 1 t
    have r2 := fun u => hk.right 1 u t
    simp only [MonoidHom.map_one, OneMemClass.coe_one, mul_one, one_mul] at r1 r2
    rw [r.finsum (fun x => k t (a * x) a' * c x) (fun h => k t (a * finitePlaceInclusion₂ w h.out) a' * c (finitePlaceInclusion₂ w h.out)) (by simp +contextual) fun h u => by
        rw [(StandardTests.cor_mul C u _).1, ← mul_assoc a, r1, mul_assoc, ← mul_assoc (L.σ u), ← L.σ.map_mul, mul_inv_cancel, L.σ.map_one, one_mul],
      r'.finsum (fun x => c' x⁻¹ * k t a (a' * x)) (fun h => c' (finitePlaceInclusion₂ w h.out)⁻¹ * k t a (a' * finitePlaceInclusion₂ w h.out)) (by simp +contextual) fun h u => by
        rw [(StandardTests.cor_mul C' u _).2, ← mul_assoc a', mul_assoc (c' _), r2]]
    refine (Finset.sum_congr rfl fun h m => ?_).trans ((eq w hw y t a a').symm.trans (Finset.sum_congr rfl fun h m => ?_))
    · rw [← StandardTests.localEmbedding_inv, v', if_pos (by simpa only [inv_inv] using (StandardTests.memDoubleCoset_out_of_mem_orbit m).inv), one_smul, one_mul]
    · rw [v, if_pos (StandardTests.memDoubleCoset_out_of_mem_orbit m), one_smul, mul_one]
  suffices ∀ η θ, L'.IsCo η → cob η = 0 → L.IsCo θ → θ - cap (f L'.U) k η ∈ exacts L → (fun θ => sph w y θ - e • θ)^[n] η ∈ exacts L' →
      (fun θ => sph w y θ - e • θ)^[n] θ ∈ exacts L from this _ _ h.mem h.closed (hk.isCo_cap (f L'.U) η) (by simp)
  induction n with intro η θ m z m' d ex
  | zero => exact ((exacts L).sub_mem_iff_left (exact_cap hk cl hf ex)).1 d
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ex ⊢
    rw [← hc' η m] at ex; rw [← hc θ m']
    refine ih _ _ ((Slant.co L').sub_mem (C'.isCo_hecke m) ((Slant.co L').smul_mem e m)) ?_ ((Slant.co L).sub_mem (C.isCo_hecke m') ((Slant.co L).smul_mem e m')) ?_ ex
    · rw [← coboundaryEnd_apply (R := R), LinearMap.map_sub, LinearMap.map_smul, coboundaryEnd_apply, coboundaryEnd_apply, C'.cob_hecke, z]; funext s a; simp [hecke]
    have h1 := of_htpy (C'.cap_hecke hk cl hf) m z
    simp only [ker, ← C.hecke_cap] at h1
    have h2 : hecke L.U c θ - hecke L.U c (cap (f L'.U) k η) ∈ exacts L := by
      obtain ⟨b, m, e : cob b = _⟩ := d
      obtain ⟨T, hT⟩ := Slant.exists_finset' L.neat C.compact
      have (η : AdelicCochain K N R δ) s a : hecke L.U c η s a = ∑ x ∈ T, η s (a * x.out) ᵥ* c x.out := hT _ fun _ z => by rw [z, vecMul_zero]
      exact ⟨_, C.isCo_hecke m, (C.cob_hecke b).trans (by funext s a; simp only [e, Pi.sub_apply, this, sub_vecMul, Finset.sum_sub_distrib])⟩
    convert sub_mem (sub_mem h2 h1) ((exacts L).smul_mem e d) using 1
    simp only [cap_eq, LinearMap.map_sub₂, LinearMap.map_smul₂, smul_sub]; abel

theorem cap_shift [Fintype I] (y : FiniteAdelicGeneralLinear₂ K N) (M : Matrix δ δ R) (conj : ∀ u' : L'.U, ∃ u : L.U, u.1 = y⁻¹ * u' * y ∧ M * L'.σ u' = L.σ u * M)
    (j : I → L.U) (reps : ∀ u : L.U, ∃! i, y * ((j i)⁻¹ * u).1 * y⁻¹ ∈ L'.U) (m : L.IsCo η) (z : cob η = 0) :
    capBilinearMap (f L'.U) (fun s a => η s (a * y) ᵥ* M) k - capBilinearMap (f L.U) η (∑ i, fun t a a' => L.σ (j i) * M * k t a (a' * ((j i).1 * y⁻¹))) ∈ exacts L := by
  obtain ⟨c, v, v', r, r', C⟩ := shift_cor L.σ L'.σ y M conj j reps
  have e1 : hecke L.U c η = fun s a => η s (a * y) ᵥ* M := funext₂ fun s a =>
    (r.finsum (fun x => η s (a * x) ᵥ* c x) (fun _ => η s (a * y) ᵥ* M) (by simp +contextual) fun _ u => by
      rw [← mul_assoc, m.right u s (a * y), vecMul_vecMul, v]).trans (Finset.sum_singleton _ _)
  have e2 t a a' := r'.finsum (fun x => c x⁻¹ * k t a (a' * x)) (fun i => L.σ (j i) * M * k t a (a' * ((j i).1 * y⁻¹))) (by simp +contextual) fun i u => by
    have r2 := hk.right 1 u t a (a' * ((j i).1 * y⁻¹))
    simp only [MonoidHom.map_one, OneMemClass.coe_one, mul_one] at r2
    rw [v', ← r2]; simp only [mul_assoc]
  simpa only [e1, e2, ← cap_eq, Finset.sum_fn] using of_htpy ((IsCor.mk (r.compact L.neat.compact) C).cap_hecke hk cl hf) m z

end ArtinSoluble.L.Multivectors.HeckeKernels

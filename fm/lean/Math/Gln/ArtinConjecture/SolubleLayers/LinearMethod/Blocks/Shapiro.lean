import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.RestrictionCorestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {K' K'' : PField p} [FiniteDimensional ℚ_[p] K']
  {R n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {s t : Weil p}

section
variable [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K' R n}

theorem Conj.pull_self {δ : Kˣ →ₜ* Rˣ} {w : weil K} (h : Conj w.1 (ofChar δ) (ofChar δ)) (x : H δ) : (δ (recip w) : R) • h.pull x = x :=
  Pull.pull_self h x

theorem IsPeriod.exact {ρ₁ : ContinuousWeilRep K R m} {ρ₂ : ContinuousWeilRep K R k} {X : Matrix n m R} {Y : Matrix k n R}
    (a : IsPeriod (X.map (algebraMap R _)) ρ₁ ρ) (b : IsPeriod (Y.map (algebraMap R _)) ρ ρ₂) (i : Function.Injective X.mulVec)
    (e : Function.Exact X.mulVec Y.mulVec) (s : Function.Surjective Y.mulVec) : Function.Exact a.mul b.mul :=
  Pull.exact a b i e s

theorem Conj.shapiro (h : Conj 1 ρ ρ') {τ : ContinuousWeilRep K' R m} {Y : Matrix m n R} (a : IsPeriod (Y.map (algebraMap R _)) ρ' τ)
    (b : Function.Bijective fun (v : n → R) (g : weil K ⧸ (weil K').subgroupOf (weil K)) => Y *ᵥ ρ g.out⁻¹ *ᵥ v) :
    Function.Bijective (a.mul ∘ₗ h.pull) :=
  Pull.shapiro h a (Subgroup.ext fun _ => (Pull.mem_hom h).trans (by simp [Subgroup.mem_subgroupOf])) b
end

variable [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  {δ : Kˣ →ₜ* Rˣ} {δ' : K'ˣ →ₜ* Rˣ} {j : K →ₐ[ℚ_[p]] K'}

variable (p) in
include p in
theorem Pull.isUnit_nat (n : ℕ) (h : n ≠ 0) : IsUnit (n : R) :=
  map_natCast (algebraMap (PadicAlgCl p) R) n ▸ (Nat.cast_ne_zero.2 h).isUnit.map _

open Classical in
theorem Pull.emb_recip (h : ∀ x : K, gal s x = j x) (σ : Emb p K) (w : weil K') :
    σ (recip ⟨_, conj_mem h w⟩) = ∏ τ : Emb p K' with τ.comp j = σ, τ (recip w) := by rw [recip_conj h]; exact LocalCharacterWeights.emb_norm j σ _

theorem Pull.wt_conj (h : ∀ x : K, gal s x = j x) (k : Conj s (ofChar δ) (ofChar δ')) (τ : Emb p K') : wt δ' τ = wt δ (τ.comp j) := by
  let := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) R
  exact wt_norm δ j δ' (recip_surjective.forall.2 fun w => (char_hom k w).symm.trans (congrArg δ (recip_conj h w))) τ

theorem Pull.exp_zero (F : Frame K) (hp : p ≠ 2) {σ : Emb p K} (h : wt δ σ = ((0 : ℕ) : R)) : F.exp δ σ = 0 := by
  obtain ⟨x, c, pol, one⟩ := F.exists_isPolar hp h
  rw [← one_smul R (F.exp δ σ), ← one, ← F.cls_isPolar hp h pol, cls_eq_zero (F.isPolar_mem hp pol)]
  exact ⟨fun _ => x, funext₂ fun w _ => by simpa [cob_apply, tw_apply] using (pol w).symm⟩

theorem Pull.exists_ev (F : Frame K) (hp : p ≠ 2) (σ : Emb p K) : ∃ e : Per p R →ₐ[R] R, (∀ x, e x = fontaineMap (F.pt σ • x)) ∧
    (∀ τ, e (F.ell R τ) = cp p R (F.per σ τ)) ∧ e (F.ell R σ) = 0 :=
  ⟨(AlgHom.ofLinearMap fontaineMap.toLinearMap fontaineMap_one fontaineMap_mul).comp (MulSemiringAction.toAlgHom R (Per p R) (F.pt σ)), fun _ => rfl,
    F.fontaineMap_smul_ell hp σ, (F.fontaineMap_smul_ell hp σ σ).trans (by rw [(F.per_eq_zero hp σ σ).2 rfl, map_zero])⟩

theorem Conj.pull_injective {ρ : ContinuousWeilRep K R n} {ρ' : ContinuousWeilRep K' R n} (h : Conj s ρ ρ') : Function.Injective h.pull :=
  Pull.injective (Pull.isUnit_nat p) h

theorem Conj.mem_range_iff (h : Conj 1 (ofChar δ) (ofChar δ')) (g : ∀ w : weil K, Conj w.1 (ofChar δ') (ofChar δ')) (x : H δ') :
    x ∈ LinearMap.range h.pull ↔ ∀ w, (δ (recip w) : R) • (g w).pull x = x := by
  refine ⟨by rintro ⟨y, rfl⟩ w; exact Pull.fix_pull h g (by simp) w y, fun e => ?_⟩
  have := Pull.norm_mem h g (by simp) x
  simp only [e, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R] at this
  exact (Submodule.smul_mem_iff_of_isUnit _ (Pull.isUnit_nat p _ Fintype.card_ne_zero)).1 (LinearMap.mem_range.2 this)

theorem sum_pull_bijective {ι : Type} [Fintype ι] {δ : ι → Kˣ →ₜ* Rˣ} (h : ∀ i, Conj s (ofChar (δ i)) (ofChar δ'))
    (d : Pairwise fun i i' => ∃ u, IsUnit ((δ i u : R) - δ i' u)) (c : Fintype.card ι * Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] K') :
    Function.Bijective fun x : ∀ i, H (δ i) => ∑ i, (h i).pull (x i) :=
  have : Nontrivial R := NormOneClass.nontrivial
  Pull.sum_bijective (Pull.isUnit_nat p) h d c

open Classical in
theorem Frame.exists_smul_l (F : Frame K) (F' : Frame K') (hp : p ≠ 2) (h : ∀ x : K, gal s x = j x) (σ : Emb p K) :
    ∃ c : ℂ_[p], c ≠ 0 ∧ s • F.l σ = c • ∏ σ' : Emb p K' with σ'.comp j = σ, F'.l σ' := by
  obtain ⟨a, e⟩ := (F'.eigen_iff hp (k := fun τ => if τ.comp j = σ then 1 else 0) (s • F.l σ)).1 fun w => by
    have := congrArg (s • ·) (F.smul_l σ ⟨_, conj_mem h w⟩)
    simp only [mul_smul, smul_inv_smul, Pull.emb_recip h] at this
    simp only [pow_ite, pow_one, pow_zero, ← Finset.prod_filter]
    exact this.trans (smul_comm _ _ _)
  have : ∀ τ, F'.ell ℂ_[p] τ = F'.l τ := fun τ => by
    have : ∀ f (k : IsHom p f), f = RingHom.id ℂ_[p] → Per.map k (F'.l τ) = F'.l τ := by rintro _ k rfl; simp
    exact this _ _ (DFunLike.coe_injective (UniformSpace.Completion.ext (isHom_scalarMap p _).cont continuous_id cp_coe_eq_algebraMap))
  simp only [pow_ite, pow_one, pow_zero, ← Finset.prod_filter, this] at e
  exact ⟨a, fun z => F.l_ne σ ((smul_eq_zero_iff_eq s).1 (by rw [e, z, zero_smul])), e⟩

open Classical in
theorem Frame.pull_exp (F : Frame K) (F' : Frame K') (hp : p ≠ 2) (h : ∀ x : K, gal s x = j x) :
    ∃ (w : Emb p K' → weil K) (c : Emb p K' → ℂ_[p]ˣ), (∀ σ', F'.pt σ' * s = F.pt (σ'.comp j) * w σ') ∧
    ∀ (R : Type) [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
      (δ : Kˣ →ₜ* Rˣ) (δ' : K'ˣ →ₜ* Rˣ) (k : Conj s (ofChar δ) (ofChar δ')) (σ : Emb p K) (n : ℕ), wt δ σ = n →
      k.pull (F.exp δ σ) = ∑ σ' : Emb p K' with σ'.comp j = σ, (cp p R (c σ') ^ n * δ (recip (w σ'))⁻¹) • F'.exp δ' σ' := by
  obtain ⟨w, hw⟩ : ∃ w : Emb p K' → weil K, ∀ τ, F'.pt τ * s = F.pt (τ.comp j) * (w τ).1 :=
    ⟨fun τ => ⟨(F.pt (τ.comp j))⁻¹ * (F'.pt τ * s), WeilDegreesDigits.inv_mul_mem.2 fun x => by simp [h, Frame.gal_pt]⟩, by simp⟩
  choose a a0 ha using F.exists_smul_l F' hp h
  let S (σ : Emb p K) : Finset (Emb p K') := {τ | τ.comp j = σ}
  have P0 : ∀ τ : Emb p K', ∏ υ ∈ S (τ.comp j) \ {τ}, F'.per τ υ ≠ 0 := fun τ =>
    Finset.prod_ne_zero_iff.2 fun υ m z => by simp [(F'.per_eq_zero hp τ υ).1 z] at m
  refine ⟨w, fun τ => .mk0 ((a (τ.comp j))⁻¹ * algebraMap _ ℂ_[p] (τ.comp j (recip (w τ))) / _)
    (div_ne_zero (mul_ne_zero (inv_ne_zero (a0 _)) ((map_ne_zero _).2 ((map_ne_zero _).2 (Units.ne_zero _)))) (P0 τ)), hw, ?_⟩
  intro R _ _ _ _ _ δ δ' k σ n wn
  have wn' : ∀ τ ∈ S σ, wt δ' τ = n := fun τ m => by rw [Pull.wt_conj h k, (Finset.mem_filter.1 m).2, wn]
  obtain rfl | n0 := eq_or_ne n 0
  · rw [Pull.exp_zero F hp wn, map_zero, Finset.sum_eq_zero fun τ m => by rw [Pull.exp_zero F' hp (wn' τ m), smul_zero]]
  obtain ⟨x, c, pol, one⟩ := F.exists_isPolar hp wn
  have prod : ∏ τ ∈ S σ, F'.ell R τ = cp p R (a σ)⁻¹ • s • F.ell R σ := by
    simpa only [map_prod, Per.map_smul, Per.map_act, Frame.ell] using congrArg (Per.map (isHom_scalarMap p R)) ((eq_inv_smul_iff₀ (a0 σ)).2 (ha σ).symm)
  obtain ⟨t, C, ex, pols, ec⟩ := Pull.partial_fractions (fun v : weil K' => MulSemiringAction.toAlgHom R (Per p R) v.1) (S σ)
    ((exists_weil_emb σ).elim fun v e => ⟨(gal (v * s⁻¹)).toAlgHom.comp K'.val, Finset.mem_filter.2 ⟨by simp, by ext y; simp [← h, e]⟩⟩)
    (fun τ => F'.ell R τ ^ n) (fun τ _ ne => (F'.isCoprime_ell hp τ ne).pow) (fun τ => IsLeftRegular.pow n (F'.isClosedEmbedding_mul hp τ).injective)
    (fun τ v => algebraMap _ R (τ (recip v) ^ n)⁻¹) (fun τ v => by
      rw [map_pow, MulSemiringAction.toAlgHom_apply, F'.smul_ell, smul_pow, smul_smul, ← map_pow (algebraMap _ R), ← map_mul,
        inv_mul_cancel₀ (by simp), map_one, one_smul])
    (fun v => δ' (recip v)) (cp p R (a σ)⁻¹ ^ n • s • x) (fun v => s • c (Pull.hom k v) ()) fun v => by
      rw [Finset.prod_pow, prod, smul_pow, smul_mul_assoc, ← smul_pow', ← smul_mul', pol, Pull.char_hom, ← map_prod, Finset.prod_inv_distrib,
        Finset.prod_pow, ← show σ (recip (Pull.hom k v)) = ∏ τ ∈ S σ, τ (recip v) from Pull.emb_recip h σ v]
      simp only [smul_sub, smul_comm s (_ : R), Pull.hom_val, mul_smul (_ : Weil p), smul_inv_smul, map_smul, MulSemiringAction.toAlgHom_apply]
      rw [smul_comm]
  have pols : ∀ τ ∈ S σ, F'.IsPolar δ' τ n (t τ) fun v _ => C τ v := pols
  have : k.pull (F.exp δ σ) = ∑ τ ∈ S σ, cls _ fun v _ => C τ v := by
    rw [← one_smul R (F.exp δ σ), ← one, ← F.cls_isPolar hp wn pol, k.pull_cls (F.isPolar_mem hp pol), ← Finset.sum_coe_sort,
      ← Pull.cls_sum fun τ : S σ => F'.isPolar_mem hp (pols τ τ.2)]
    exact congrArg _ (funext₂ fun v _ => by rw [Finset.sum_apply, Finset.sum_apply]; exact (ec v).trans (Finset.sum_coe_sort _ _).symm)
  refine this.trans (Finset.sum_congr rfl fun τ m => (F'.cls_isPolar hp (wn' τ m) (pols τ m)).trans (congrArg (· • F'.exp δ' τ) ?_))
  obtain rfl := (Finset.mem_filter.1 m).2
  obtain ⟨e, he, -, z⟩ := Pull.exists_ev (R := R) F hp (τ.comp j)
  obtain ⟨e', he', l, z'⟩ := Pull.exists_ev (R := R) F' hp τ
  have h₁ := congrArg e (pol (w τ)); have h₂ := congrArg e' ex
  rw [map_mul, map_pow, z, zero_pow n0, zero_mul, map_sub, map_smul, he x, one, smul_eq_mul, eq_comm, sub_eq_zero] at h₁
  rw [map_sum, Finset.sum_eq_single_of_mem τ m fun υ _ ne => by
    rw [map_mul, map_prod, Finset.prod_eq_zero (i := τ) (by simp [S, ne.symm]) (by simp [z', n0]), mul_zero]] at h₂
  rw [map_smul, he', ← mul_smul, hw, mul_smul, ← he, Finset.prod_pow, map_mul, map_pow, map_prod] at h₂
  simp only [l, ← map_prod, smul_eq_mul] at h₂
  have h₃ : (δ (recip (w τ))⁻¹ : R) * algebraMap _ R (τ.comp j (recip (w τ)) ^ n) = _ := left_inv_eq_right_inv (by
    rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ (by simp)]; simp) h₁
  refine (((P0 τ).isUnit.map (cp p R)).pow n).mul_left_inj.1 ?_
  rw [← he', ← h₂, ← h₃, mul_right_comm, ← mul_pow, ← map_mul, Units.val_mk0, div_mul_cancel₀ _ (P0 τ), map_mul, map_pow,
    show ∀ y, cp p R (algebraMap (PadicAlgCl p) _ y) = _ from cp_coe_eq_algebraMap]
  ring

end ArtinSoluble.L.Blk

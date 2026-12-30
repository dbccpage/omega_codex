import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.TestVectors
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
noncomputable section
namespace ArtinSoluble.L.Multivectors.FarAux
open Filter Topology C.Rec Loc
open Matrix.GeneralLinearGroup (scalar)
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {δ : Kˣ →ₜ* ℂ_[p]ˣ}
  {R : Type} [CommRing R] [Algebra ℂ_[p] R]

variable (K) in
def primeUnit₅ : Kˣ := .mk0 p (Nat.cast_ne_zero.2 hp.out.ne_zero)

section
variable {N : ℕ} {F : Model 𝔈 K} {𝒱 : Weight N} {α : EndValuedBanachSpace F 𝒱} (Λ : Line K N)

theorem nebentypusIndicator_of_mem (x : Λ.J) : nebentypusIndicator Λ.J Λ.ϰ x = (Λ.ϰ x : ℂ_[p])⁻¹ := (Subtype.val_injective.extend_apply ..).trans (by simp)
theorem nebentypusIndicator_of_notMem (x) (h : x ∉ Λ.J) : nebentypusIndicator Λ.J Λ.ϰ x = 0 := Function.extend_apply' _ _ _ fun ⟨y, e⟩ => h (e ▸ y.2)

theorem isCc_nebentypusIndicator : IsCc (nebentypusIndicator Λ.J Λ.ϰ) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, .intro (K := Λ.J) (isCompact_iff_compactSpace.2 Λ.compactSpace) (nebentypusIndicator_of_notMem Λ)⟩
  by_cases h : x ∈ Λ.J
  · exact (Λ.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, h⟩).ge <| (Λ.smooth.eventually_eq ⟨x, h⟩).mono fun y e =>
      (nebentypusIndicator_of_mem Λ y).trans (e ▸ (nebentypusIndicator_of_mem Λ ⟨x, h⟩).symm)
  · filter_upwards [(Λ.J.isClosed_of_isOpen Λ.isOpen).compl_mem_nhds h] with y k
    rw [nebentypusIndicator_of_notMem Λ x h, nebentypusIndicator_of_notMem Λ y k]

theorem mem_cpt {g} (h : g ∈ Λ.J) : g ∈ Vec.cpt K N := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have le {g} (h : g ∈ Λ.J) : ‖g.1.det‖ ≤ 1 := by
    rw [Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
    rw [norm_units_zsmul, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => Λ.int g h _ _
  refine ⟨Λ.int g h, (le h).antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (le (inv_mem h))))⟩
  rw [← norm_mul, ← Matrix.det_mul, g.mul_inv, Matrix.det_one, norm_one]

theorem has_t {s} (h : F.PosOn s 𝒱 δ) : Λ.Has δ (Λ.t F 𝒱 s δ) := by
  have key (g k : Λ.J) : tr δ g k (Λ.t F 𝒱 s δ) = ((Λ.ϰ g : ℂ_[p]) * Λ.ϰ k)⁻¹ • Λ.t F 𝒱 s δ := by
    rw [eq_inv_smul_iff₀ (by simp)]
    ext u v a
    refine .trans ?_ (congrFun₂ ((h.isTest_t (isCc_nebentypusIndicator Λ)).2 g k a) u v)
    simp only [tr, Pi.smul_apply, ZeroAtInftyContinuousMap.smul_apply, Symb.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Model.act_t_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rintro (_ | _) k
  exacts [(key 1 k⁻¹).trans (by simp), (key k⁻¹ 1).trans (by simp)]

variable {Λ}

theorem proj_eq (h : Λ.Has δ α) : Λ.proj δ α = α := by
  simp only [Line.proj, Line.mean, h _ _, inv_smul_smul₀ (Units.ne_zero _), avg_const]

theorem level (h : Λ.Has δ α) : ∃ c, Level δ c α := by
  refine (hasBasis_cong.mem_iff.1 (Λ.isOpen.isOpenMap_subtype_val.image_mem_nhds (Λ.smooth.eventually_eq 1))).imp fun c k s g m => ?_
  obtain ⟨x, e : Λ.ϰ x = _, rfl⟩ := k m
  rw [h s x, e, map_one, Units.val_one, one_smul]

def dil (n : ℕ) (α : EndValuedBanachSpace F 𝒱) : EndValuedBanachSpace F 𝒱 := fun u v => F.pull (scalar (Fin N) (primeUnit₅ K ^ n)) 1 (α u v)

theorem coe_scalar (u : Kˣ) : (scalar (Fin N) u).1 = u.1 • 1 := (Matrix.smul_one_eq_diagonal _).symm

theorem dil_apply (n : ℕ) (u v a) : dil n α u v a = dilate n (α u v) a := by
  rw [← 𝔈.op_zpow, ← F.mulMat_zpow, dil, Model.pull, ← 𝔈.op_eq_pull (F.isUnit_mulMat _ _), coe_scalar, zpow_natCast, Units.val_one,
    Units.val_pow_eq_pow_val, primeUnit₅, Units.val_mk0]

theorem has_dil (h : Λ.Has δ α) (n : ℕ) : Λ.Has δ (dil n α) := fun s k => by
  have c (g : GL (Fin N) K) (u) : scalar (Fin N) u * g = g * scalar (Fin N) u := Units.ext (Algebra.commutes u.1 g.1)
  have e (g l) : tr δ g l (dil n α) = dil n (tr δ g l α) := by
    funext u v; simp only [tr, dil, map_sum, map_smul, F.pull_pull, c, one_mul, mul_one]
  rw [show move δ s k (dil n α) = dil n (move δ s k α) by cases s <;> exact e _ _, h]
  exact funext₂ fun u v => map_smul (F.pull _ _) _ _

theorem nebentypus_centre_eq_prod {η : Fin N → Kˣ →* Rˣ} {ω} (h : Λ.IsSph η ω) (u : Kˣ) (hu : ‖(u : K)‖ = 1) :
    algebraMap ℂ_[p] R (Λ.ϰ ⟨_, Λ.cen u hu⟩) = ∏ i, (η i u : R) := by
  have n1 : ‖Algebra.norm ℚ_[p] (u : K)‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]
    exact Finset.prod_eq_one fun σ _ => (LocalCharacterWeights.norm_emb σ _).trans hu
  rw [Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (ne_zero_of_eq_one n1)),
    zpow_eq_one_iff_right₀ p.cast_nonneg (mod_cast hp.out.ne_one), neg_eq_zero] at n1
  simpa [h.one, borel, modul, n1, Algebra.smul_def] using (h.isSph_equivariant_onSide false ⟨_, Λ.cen u hu⟩ 1).symm.trans (h.centre u 1)

end

variable {W : Basic} {F : Model 𝔈 K} {𝒱 : Weight W.N} {α : EndValuedBanachSpace F 𝒱} {Λ : Line K W.N} {η : Fin W.N → Kˣ →* Rˣ} {ω : GL (Fin W.N) K → R}

theorem deg (h : 𝒱.IsBasic W) : W.N * 𝒱.shift + (∑ i, 𝒱.hw i : ℕ) = (∑ i : Fin W.N, i.rev.1 : ℕ) := by
  have a := 𝒱.two_mul_deg 0
  have b (n : ℕ) : 2 * ∑ i : Fin n, (i.1 : ℤ) = n ^ 2 - n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Fin.sum_univ_castSucc]; linarith
  rw [h.doubledWeightSize_eq_size, Basic.size] at a
  rw [Fin.rev_bijective.sum_comp Fin.val, Nat.cast_sum, Nat.cast_sum]; linarith [b W.N]

theorem loc_p (h : 𝒱.IsBasic W) : 𝒱.loc δ (scalar _ (primeUnit₅ K)) =
    ((δ (primeUnit₅ K) : ℂ_[p]) ^ W.N * ((p : ℂ_[p]) ^ ∑ i : Fin W.N, i.rev.1) ^ Module.finrank ℚ_[p] K) • 1 := by
  have r (f : K →+* ℂ_[p]) : 𝒱.rep ((scalar _ (primeUnit₅ K)).map f) = ((p : ℂ_[p]) ^ ∑ i : Fin W.N, i.rev.1) • 1 := by
    have : ((scalar (Fin W.N) (primeUnit₅ K)).map f).1 = (p : ℂ_[p]) • 1 :=
      (Matrix.diagonal_map (map_zero f)).trans (by simp only [Matrix.smul_one_eq_diagonal]; exact congrArg _ (funext fun _ => map_natCast f p))
    generalize (scalar (Fin W.N) (primeUnit₅ K)).map f = g at this
    show ((g.det ^ 𝒱.shift : ℂ_[p]ˣ) : ℂ_[p]) • 𝒱.ρ g.1 = _
    rw [← zpow_natCast, ← deg h, Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply, this, 𝒱.ρ_smul, smul_smul, map_one,
      zpow_add₀ (Nat.cast_ne_zero.2 hp.out.ne_zero), zpow_mul, zpow_natCast, zpow_natCast]
    simp
  rw [mul_smul]
  refine congrArg₂ (· • · : ℂ_[p] → 𝒱.End K ℂ_[p] → _) (by simp) ?_
  simp only [r]
  rw [← (𝒱.tens (S := Emb p K) (R := ℂ_[p])).map_one]
  ext u v
  simp [Weight.tens, Finset.prod_mul_distrib, -Fin.val_rev, -map_one]

theorem form_dil {A : Type} [AddCommGroup A] [Module ℂ_[p] A] [Module R A] [IsScalarTower ℂ_[p] R A] (h𝒱 : 𝒱.IsBasic W) (sph : Λ.IsSph η ω)
    {ℓ : EndValuedBanachSpace F 𝒱 → A} (hℓ : Λ.IsForm δ ω ℓ) (sm : ∀ (c : ℂ_[p]) α, ℓ (c • α) = c • ℓ α) (h : Λ.Has δ α) (n : ℕ) :
    ℓ α = ((δ (primeUnit₅ K) : ℂ_[p]) ^ W.N • ∏ i, (η i (primeUnit₅ K) : R)) ^ n • ℓ (dil n α) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  induction n with
  | zero => rw [pow_zero, one_smul]; exact congrArg ℓ (funext₂ fun u v => by simp [dil, F.pull_one])
  | succ n ih =>
    rw [ih, pow_succ _ n, mul_smul, show dil (n + 1) α = dil 1 (dil n α) from funext₂ fun u v => by
      simp only [dil, F.pull_pull, pow_add, map_mul, mul_one]]
    replace h := has_dil h n
    generalize dil n α = β at h
    congr 1
    have e := loc_p (δ := δ) h𝒱
    generalize hc : (δ (primeUnit₅ K) : ℂ_[p]) ^ W.N * _ = c at e
    have c0 : c ≠ 0 := by simp [← hc, hp.out.ne_zero]
    replace e : 𝒱.loc δ (scalar _ (primeUnit₅ K))⁻¹ = c⁻¹ • 1 := by
      rw [eq_inv_smul_iff₀ c0, ← smul_one_mul, ← e, ← map_mul, mul_inv_cancel, map_one]
    replace e : move δ true (scalar _ (primeUnit₅ K)) (dil 1 β) = c⁻¹ • β := by
      funext u v
      simp only [move, tr, e, dil, F.pull_pull, pow_one, mul_inv_cancel, mul_one, F.pull_one, map_one]
      simp [Matrix.one_apply, ite_smul]
    have k : Λ.Has δ (c⁻¹ • β) := fun s k => by
      rw [smul_comm, ← h s k]; funext u v
      cases s <;> simp only [move, tr, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm c⁻¹]
    have cb {X : Type} [AddCommGroup X] [Module R X] (g : GL (Fin W.N) K) (b : R) (f : _ → X) :
        comb (Finsupp.single g (1 : R) - Finsupp.single 1 b) f = f g - b • f 1 := by
      rw [comb, ← Finsupp.linearCombination_apply, map_sub]; simp
    have := hℓ _ _ (level (has_dil h 1)).choose_spec true _ fun y =>
      (cb (scalar _ (primeUnit₅ K)) (borel η true fun _ => primeUnit₅ K) _).trans (by simp [sph.centre])
    rw [cb, sub_eq_zero, e, show move δ true 1 (dil 1 β) = dil 1 β by simpa using has_dil h 1 true 1,
      proj_eq k, proj_eq (has_dil h 1), sm, inv_smul_eq_iff₀ c0, ← smul_assoc] at this
    have m : modul (primeUnit₅ K).1 = ((p : ℂ_[p]) ^ Module.finrank ℚ_[p] K)⁻¹ := by
      rw [modul, show (primeUnit₅ K).1 = algebraMap ℚ_[p] K p from (map_natCast _ p).symm, Algebra.norm_algebraMap]; simp
    rw [this, borel, Finset.prod_smul, smul_smul, Finset.prod_pow_eq_pow_sum, m, ← hc, inv_pow, pow_right_comm]
    simp only [if_true]
    rw [mul_inv_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ p0))]

end ArtinSoluble.L.Multivectors.FarAux

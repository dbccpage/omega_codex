import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Contraction
noncomputable section
namespace ArtinSoluble.C.Rec
open Ops Function Matrix

namespace Ops
variable {k σ W : Type} [Field k] [CharZero k] [Fintype σ] [DecidableEq σ] [AddCommGroup W] [Module k W] {m n : ℕ}

theorem alt_mem (f : (σ → k) [⋀^Fin m]→ₗ[k] W) (S : Submodule k W) (h : ∀ I, Injective I → (f fun i => Pi.single (I i) 1) ∈ S) (c) :
    f c ∈ S := by
  have : S.mkQ.compAlternatingMap f = 0 := (Pi.basisFun k σ).ext_alternating fun I hI => by simpa using h I hI
  simpa using DFunLike.congr_fun this c

theorem alt_eq (f g : (σ → k) [⋀^Fin m]→ₗ[k] W)
    (h : ∀ I, Injective I → (f fun i => Pi.single (I i) 1) = g fun i => Pi.single (I i) 1) (c) : f c = g c :=
  sub_eq_zero.1 (alt_mem (f - g) ⊥ (fun I hI => sub_eq_zero.2 (h I hI)) c)

variable (k) in
theorem exists_alt (F : (Fin m → σ) → W) (h : ∀ I (s : Equiv.Perm (Fin m)), Injective I → F (I ∘ s) = Equiv.Perm.sign s • F I) :
    ∃ f : (σ → k) [⋀^Fin m]→ₗ[k] W, ∀ I, Injective I → (f fun i => Pi.single (I i) 1) = F I := by
  obtain ⟨f, e⟩ : ∃ f : MultilinearMap k (fun _ : Fin m => σ → k) W, ∀ I, (f fun i => Pi.single (I i) 1) = F I :=
    ⟨∑ I, ((MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap fun i => LinearMap.proj (I i)).smulRight (F I), fun I => by
      simp [Pi.single_apply, Finset.prod_boole, ← funext_iff]⟩
  refine ⟨(Fintype.card (Equiv.Perm (Fin m)) : k)⁻¹ • f.alternatization, fun I hI => ?_⟩
  have (s : Equiv.Perm (Fin m)) : Equiv.Perm.sign s • (f.domDomCongr s fun i => Pi.single (I i) 1) = F I := by
    rw [MultilinearMap.domDomCongr_apply, e, ← comp_def I s, h I s hI, smul_smul, Int.units_mul_self, one_smul]
  simp only [AlternatingMap.smul_apply, MultilinearMap.alternatization_apply, this, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

variable (k) in
def minor {σ : Type} (J : Fin m → σ) : (σ → k) [⋀^Fin m]→ₗ[k] k := detRowAlternating.compLinearMap (LinearMap.funLeft k k J)

theorem minor_apply {σ : Type} (J : Fin m → σ) (c) : minor k J c = (Matrix.of fun i l => c i (J l)).det := rfl

variable (k W m n) in
theorem exists_minors : ∃ (S : Type) (_ : Fintype S) (J : S → Fin m → Fin n), ∀ (f : (Fin n → k) [⋀^Fin m]→ₗ[k] W) c,
    f c = ∑ s, minor k (J s) c • f fun i => Pi.single (J s i) 1 := by
  refine ⟨Set.powersetCard (Fin n) m, inferInstance, fun s => Set.powersetCard.ofFinEmbEquiv.symm s, fun f c => ?_⟩
  have := congrArg (exteriorPower.alternatingMapLinearEquiv f) (((Pi.basisFun k (Fin n)).exteriorPower m).sum_repr (exteriorPower.ιMulti k m c))
  simp only [map_sum, map_smul, exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.ιMulti_family, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, comp_def, Pi.basisFun_apply] at this
  rw [← this]; simp [minor_apply]

theorem det_mem {A : Type} [CommRing A] (R : Subring A) {B : Matrix σ σ A} (h : ∀ i j, B i j ∈ R) : B.det ∈ R := by
  rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
end Ops

namespace Tower
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {N j : ℕ} (T : Tower U N) (z : P.Roots p)
  {art : Kˣ →ₜ* 𝒢} {χ : Char p 𝒢} {k : Emb p K → ℤ}

theorem vec_eq (h : j ≤ N) {I I'} (hI : Injective I) (e : ∀ i, ∃ l, I' l = I i) : T.vec h I = T.vec h I' := by
  induction j with
  | zero => exact congrArg _ (funext fun i => (e i).elim fun l e => e.symm.trans (congrArg I' (by omega)))
  | succ j ih =>
    obtain ⟨l, hl⟩ := e 0
    rw [← T.vec_succ h I 0, ← T.vec_succ h I' l, hl]
    refine congrArg _ (ih _ (hI.comp Fin.succAbove_right_injective) fun i => ?_)
    obtain ⟨a, ha⟩ := e i.succ
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := l) fun e => Fin.succ_ne_zero i (hI (by rw [← ha, e, hl]))
    exact ⟨b, ha⟩

def Y (h : j ≤ N) (χ : K → ℂ_[p]) (k : Emb p K → ℤ) : (Emb p K → ℂ_[p]) [⋀^Fin (j + 1)]→ₗ[ℂ_[p]] M p (Fin (j + 1)) :=
  Classical.epsilon fun f => ∀ I, Injective I → (f fun i => Pi.single (I i) 1) = T.F z h χ k I

theorem Y_single (h : j ≤ N) (hχ : χ.Pos art k) :
    ∀ I, Injective I → (T.Y z h (χ.on art) k fun i => Pi.single (I i) 1) = T.F z h (χ.on art) k I :=
  Classical.epsilon_spec <| exists_alt ℂ_[p] (T.F z h (χ.on art) k) fun I s hI => by
    rw [F, T.vec_eq h (I' := I) (hI.comp s.injective) fun i => ⟨_, rfl⟩, Cover.F,
      ((T.isBase_vec h hI).fractionHypotheses_smooth hχ.1 fun _ => hχ.2 _).frac_perm, smul_comm]; rfl

variable {I : Fin (N + 1) → Emb p K} (hI : Bijective I) {gen : Char p 𝒢 → M p (Fin (N + 1))} {γ : Char p 𝒢 → (Emb p K → ℤ) → ℂ_[p]}
  (hg : IsFam (CompletedUnramifiedIntegers p K) gen)
  (hγ : ∀ χ k, χ.Pos art k → gen χ - γ χ k • T.F z le_rfl (χ.on art) k I ∈ (T.G N le_rfl).cob U (χ.on art U.π))
  (μ : Fin (N + 1) → Char p 𝒢 → M p (Fin 1) →L[ℂ_[p]] ℂ_[p]) (hμ : ∀ l, (T.G 0 N.zero_le).IsForm U art (μ l))
  {d : Char p 𝒢 → ℂ_[p]} (hd : ∀ χ k, χ.Pos art k → d χ = γ χ k * (Matrix.of fun i l => T.leg z art (μ l) χ k (I i)).det)
include hI hg hγ hμ hd

theorem exists_dual (h : j ≤ N) (J : Fin (j + 1) → Fin (N + 1)) : ∃ Z, IsFam (CompletedUnramifiedIntegers p K) Z ∧ ∀ χ k, χ.Pos art k →
    ∀ e : Fin (N + 1) → Emb p K → ℂ_[p], (∀ a l, e a ⬝ᵥ T.leg z art (μ l) χ k = if a = l then 1 else 0) →
      Z χ - d χ • T.Y z h (χ.on art) k (e ∘ J) ∈ (T.G j h).cob U (χ.on art U.π) := by
  induction h using Nat.decreasingInduction with
  | self =>
    let B : Matrix _ _ ℂ_[p] := .of fun i l => if J i = l then 1 else 0
    have hB : B.det ∈ CompletedUnramifiedIntegers p K := det_mem _ fun i l => by simp only [B, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    refine ⟨_, Ops.smul_mem (iwasawaFunctionRing₂.const_mem hB) hg, fun χ k hχ e he => ?_⟩
    have top := alt_eq (T.Y z le_rfl (χ.on art) k) ((minor ℂ_[p] I).smulRight (T.F z le_rfl (χ.on art) k I)) (fun I' hI' => by
      let s : Equiv.Perm (Fin (N + 1)) := .ofBijective _ ((Equiv.ofBijective I hI).symm.injective.comp hI').bijective_of_finite
      have : (fun i => (Pi.single (I' i) 1 : _ → ℂ_[p])) = (fun i => Pi.single (I i) 1) ∘ s := by
        funext i; simp [s, Equiv.ofBijective_apply_symm_apply]
      have h1 : (Matrix.of fun i l => (Pi.single (I i) 1 : _ → ℂ_[p]) (I l)) = 1 := by
        ext i l; simp [Pi.single_apply, Matrix.one_apply, hI.1.eq_iff, eq_comm]
      rw [this, AlternatingMap.map_perm, AlternatingMap.map_perm, T.Y_single z _ hχ _ hI.1, AlternatingMap.smulRight_apply,
        minor_apply, h1, det_one, one_smul]) (e ∘ J)
    have : B = (Matrix.of fun i l => (e ∘ J) i (I l)) * .of fun i l => T.leg z art (μ l) χ k (I i) := by
      ext i l; exact (he _ _).symm.trans (hI.sum_comp _).symm
    convert Submodule.smul_mem _ B.det (hγ χ k hχ) using 1
    rw [top, hd χ k hχ, AlternatingMap.smulRight_apply, minor_apply, this, det_mul]
    module
  | of_succ j h ih =>
    obtain ⟨a, ha⟩ : ∃ a, ∀ i, J i ≠ a := by
      by_contra! H
      have := Fintype.card_le_of_surjective J H
      simp at this; omega
    obtain ⟨Z, hZ, H⟩ := ih (Fin.cons a J)
    obtain ⟨f, f1, f2, f3⟩ := T.exists_step z h (hμ a)
    refine ⟨_, f1 Z hZ, fun χ k hχ e he => ?_⟩
    obtain ⟨L, hL⟩ : ∃ L : (Emb p K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ c, L c = c ⬝ᵥ T.leg z art (μ a) χ k :=
      ⟨Fintype.linearCombination ℂ_[p] (T.leg z art (μ a) χ k), fun _ => rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : (Emb p K → ℂ_[p]) [⋀^Fin (j + 2)]→ₗ[ℂ_[p]] M p (Fin (j + 1)), ∀ c,
        G c = ∑ i : Fin (j + 2), ((-1) ^ (i : ℕ) * L (c i)) • T.Y z h.le (χ.on art) k fun l => c (i.succAbove l) :=
      ⟨.alternatizeUncurryFin (L.smulRight (T.Y z h.le (χ.on art) k)), fun c => by
        rw [AlternatingMap.alternatizeUncurryFin_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℂ_[p], ← smul_smul]; push_cast; rfl⟩
    have step := alt_mem ((f χ).toLinearMap.compAlternatingMap (T.Y z (j := j + 1) h (χ.on art) k) - G) ((T.G j h.le).cob U (χ.on art U.π))
    simp only [AlternatingMap.sub_apply, LinearMap.compAlternatingMap_apply, ContinuousLinearMap.coe_coe, hG, hL] at step
    replace step := step (fun I hI => by
      have (i : Fin (j + 2)) := T.Y_single z h.le hχ _ (hI.comp (Fin.succAbove_right_injective (p := i)))
      simp only [Function.comp_apply] at this
      simpa only [T.Y_single z _ hχ _ hI, this, single_dotProduct, _root_.one_mul] using f3 χ k hχ I hI) (e ∘ Fin.cons a J)
    rw [Fin.sum_univ_succ, Fintype.sum_eq_zero _ fun i => by simp [he, ha]] at step
    convert add_mem (f2 χ _ (H χ k hχ e he)) (Submodule.smul_mem _ (d χ) step) using 1
    simp [he, smul_sub]; rfl

theorem exists_chart (h : j ≤ N) (hdm : d ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) :
    ∃ y : Char p 𝒢 → (Fin (N + 1) → ℂ_[p]) [⋀^Fin (j + 1)]→ₗ[ℂ_[p]] M p (Fin (j + 1)),
      (∀ u : Char p 𝒢 → _ → _ → ℂ_[p], (∀ i l, (u · i l) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) → IsFam (CompletedUnramifiedIntegers p K) fun χ => y χ (u χ)) ∧
      ∀ χ k, χ.Pos art k → ∀ c : Fin (j + 1) → Emb p K → ℂ_[p],
        y χ (fun i l => c i ⬝ᵥ T.leg z art (μ l) χ k) - d χ ^ 2 • T.Y z h (χ.on art) k c ∈ (T.G j h).cob U (χ.on art U.π) := by
  choose Z hZ H using T.exists_dual z hI hg hγ μ hμ hd h
  obtain ⟨S, _, J, hJ⟩ := exists_minors ℂ_[p] (M p (Fin (j + 1))) (j + 1) (N + 1)
  obtain ⟨y, hy⟩ : ∃ y : Char p 𝒢 → (Fin (N + 1) → ℂ_[p]) [⋀^Fin (j + 1)]→ₗ[ℂ_[p]] M p (Fin (j + 1)),
      ∀ χ c, y χ c = d χ • ∑ s, minor ℂ_[p] (J s) c • Z (J s) χ :=
    ⟨fun χ => d χ • (Fintype.linearCombination ℂ_[p] fun s => Z (J s) χ).compAlternatingMap (.pi fun s => minor ℂ_[p] (J s)), fun _ _ => rfl⟩
  refine ⟨y, fun u hu => ?_, fun χ k hχ c => ?_⟩
  · simp only [hy]
    refine Ops.smul_mem hdm fun a => ?_
    convert sum_mem (t := .univ) fun s _ => mul_mem (det_mem _ (B := .of fun i l => (u · i (J s l))) fun _ _ => hu _ _) (hZ (J s) a) using 1
    funext χ
    simp [Symb.sum_apply, minor_apply, det_apply']
  by_cases h0 : d χ = 0
  · simp [hy, h0]
  let B : Matrix (Emb p K) _ ℂ_[p] := .of fun σ l => T.leg z art (μ l) χ k σ
  have inj : Injective B.vecMulLinear := (injective_iff_map_eq_zero _).2 fun c hc =>
    hI.2.injective_comp_right (eq_zero_of_vecMul_eq_zero (v := c ∘ I) (right_ne_zero_of_mul (hd χ k hχ ▸ h0))
      (funext fun l => (hI.sum_comp fun σ => c σ * B σ l).trans (congrFun hc l)))
  obtain ⟨L, hL⟩ : ∃ L : (Emb p K → ℂ_[p]) ≃ₗ[ℂ_[p]] Fin (N + 1) → ℂ_[p], ∀ c l, c ⬝ᵥ T.leg z art (μ l) χ k = L c l :=
    ⟨LinearMap.linearEquivOfInjective _ inj (by rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_of_bijective hI]), fun _ _ => rfl⟩
  have := hJ ((T.Y z h (χ.on art) k).compLinearMap L.symm.toLinearMap) fun i => L (c i)
  simp only [AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe, L.symm_apply_apply] at this
  simp only [hL]
  rw [hy, this, sq, ← smul_smul, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.smul_mem _ _ (sum_mem fun s _ => ?_)
  rw [smul_comm (d χ), ← smul_sub]
  exact Submodule.smul_mem _ _ (H (J s) χ k hχ (fun a => L.symm (Pi.single a 1)) fun a l => by simp [hL, Pi.single_apply, eq_comm])

end Tower
end ArtinSoluble.C.Rec

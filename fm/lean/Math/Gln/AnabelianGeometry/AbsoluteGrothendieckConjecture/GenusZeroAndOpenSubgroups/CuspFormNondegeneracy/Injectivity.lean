import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.Induction

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} {x : Fin n → F}
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}

theorem comap_hom_eq_zero_of_vanishes_on_generators (hD : Dbl p x A B i i' r t c0) (hr : ∀ c, r (t c) = 1)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) {m : ℕ} {cu : Fin (m + 1) → Fin n}
    {τ : Fin (m + 1) → F} {μ : Fin (m + 1) → ℕ} {y : Fin (m + 1) → V} (hC : CuspData x V cu τ μ y)
    (L : V.comap r → ZMod p) (hL : L ∈ locallyConstantHomsZMod p (V.comap r))
    (h1 : ∀ (v : V) hv, L ⟨i v, hv⟩ = 0) (h2 : ∀ (v : V) hv, L ⟨i' v, hv⟩ = 0)
    (h3 : ∀ e hv, L ⟨i (τ e) * t (cu e) * (i' (τ e))⁻¹, hv⟩ = 0) : L = 0 := by
  classical
  obtain ⟨hPD, -, hic, hic', hrc, hri, hri', ht0, hix, huniv, -⟩ := hD
  have hW : IsOpen ((V.comap r : Subgroup D) : Set D) := hV.preimage hrc
  have hfin : Finite (D ⧸ V.comap r) := Subgroup.quotient_finite_of_isOpen _ hW
  obtain ⟨Lm, hLm⟩ : ∃ Lm : V.comap r →* Multiplicative (ZMod p), Lm = contHomZModToMultiplicative p L hL := ⟨_, rfl⟩
  have hLmv : ∀ w, Lm w = Multiplicative.ofAdd (L w) := fun w => by rw [hLm]; rfl
  obtain ⟨K, hKdef⟩ : ∃ K : Subgroup D, K = Lm.ker.map (V.comap r).subtype := ⟨_, rfl⟩
  have hK : ∀ d (hd : d ∈ V.comap r), L ⟨d, hd⟩ = 0 → d ∈ K := fun d hd h => by
    rw [hKdef]
    exact ⟨⟨d, hd⟩, MonoidHom.mem_ker.2 (by rw [hLmv, h]; rfl), rfl⟩
  have hK' : ∀ d (hd : d ∈ V.comap r), d ∈ K → Lm ⟨d, hd⟩ = 1 := by
    intro d hd hdK
    rw [hKdef] at hdK
    obtain ⟨w, hw, rfl⟩ := hdK
    exact MonoidHom.mem_ker.1 hw
  have hK'' : ∀ d (hd : d ∈ V.comap r), Lm ⟨d, hd⟩ = 1 → d ∈ K := fun d hd h => by
    rw [hKdef]
    exact ⟨⟨d, hd⟩, MonoidHom.mem_ker.2 h, rfl⟩
  have hKi : ∀ f ∈ V, i f ∈ K := fun f hf =>
    hK _ (by rw [Subgroup.mem_comap, hri]; exact hf) (h1 ⟨f, hf⟩ _)
  have hKi' : ∀ f ∈ V, i' f ∈ K := fun f hf =>
    hK _ (by rw [Subgroup.mem_comap, hri']; exact hf) (h2 ⟨f, hf⟩ _)
  have hKs : ∀ e, i (τ e) * t (cu e) * (i' (τ e))⁻¹ ∈ K := fun e =>
    hK _ (by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hri, hri', hr, mul_one, mul_inv_cancel]
      exact V.one_mem) (h3 e _)
  have hx0 : i (x c0) = i' (x c0) := by
    have := hix c0
    rw [ht0] at this
    simpa using this
  have hKb : ∀ f, (i f)⁻¹ * i' f ∈ K := by
    intro f
    obtain ⟨e, ⟨hce, v, hv, a, hs⟩, -⟩ := hC.2.2 c0 f⁻¹
    have hf : f = (v * τ e * x c0 ^ a)⁻¹ := by rw [← hs, inv_inv]
    have e1 : (i f)⁻¹ * i' f = i v * (i (τ e) * t (cu e) * (i' (τ e))⁻¹) * (i' v)⁻¹ := by
      rw [hf, hce, ht0]
      simp only [map_inv, map_mul, map_pow, hx0]
      group
    rw [e1]
    exact K.mul_mem (K.mul_mem (hKi v hv) (hKs e)) (K.inv_mem (hKi' v hv))
  have hKb' : ∀ f, (i' f)⁻¹ * i f ∈ K := fun f => by
    have := K.inv_mem (hKb f)
    rwa [mul_inv_rev, inv_inv] at this
  have hA : ∀ ρ' ρ z : F, (i ρ')⁻¹ * i z * i ρ ∈ V.comap r → (i ρ')⁻¹ * i z * i ρ ∈ K := by
    intro ρ' ρ z hm
    have e : (i ρ')⁻¹ * i z * i ρ = i (ρ'⁻¹ * z * ρ) := by simp only [map_mul, map_inv]
    rw [e] at hm ⊢
    rw [Subgroup.mem_comap, hri] at hm
    exact hKi _ hm
  have hB : ∀ ρ' ρ z : F, (i ρ')⁻¹ * i' z * i ρ ∈ V.comap r → (i ρ')⁻¹ * i' z * i ρ ∈ K := by
    intro ρ' ρ z hm
    have hm' : ρ'⁻¹ * z * ρ ∈ V := by
      rw [Subgroup.mem_comap] at hm
      simpa only [map_mul, map_inv, hri, hri'] using hm
    have e : (i ρ')⁻¹ * i' z * i ρ =
        ((i ρ')⁻¹ * i' ρ') * i' (ρ'⁻¹ * z * ρ) * ((i' ρ)⁻¹ * i ρ) := by
      simp only [map_mul, map_inv]
      group
    rw [e]
    exact K.mul_mem (K.mul_mem (hKb _) (hKi' _ hm')) (hKb' _)
  have hT : ∀ (ρ' ρ : F) (c : Fin n), (i ρ')⁻¹ * t c * i ρ ∈ V.comap r →
      (i ρ')⁻¹ * t c * i ρ ∈ K := by
    intro ρ' ρ c hm
    have hm' : ρ'⁻¹ * ρ ∈ V := by
      rw [Subgroup.mem_comap] at hm
      simpa only [map_mul, map_inv, hri, hr, mul_one] using hm
    obtain ⟨e, ⟨hce, v, hv, a, hs⟩, -⟩ := hC.2.2 c ρ⁻¹
    have hpow : i (x c) ^ a * t c = t c * i' (x c) ^ a := by
      rw [hix, conj_pow]; group
    have hi1 : (i ρ)⁻¹ = i v * i (τ e) * i (x c) ^ a := by
      rw [← map_inv, hs]; simp only [map_mul, map_pow]
    have hi2 : (i' ρ)⁻¹ = i' v * i' (τ e) * i' (x c) ^ a := by
      rw [← map_inv, hs]; simp only [map_mul, map_pow]
    have e2 : i v * i (τ e) * t c * i' (x c) ^ a = (i ρ)⁻¹ * t c := by
      rw [hi1, mul_assoc (i v * i (τ e)) (i (x c) ^ a), hpow, ← mul_assoc]
    have e3 : (i ρ')⁻¹ * t c * i ρ = (i ρ')⁻¹ * i ρ * i v *
        (i (τ e) * t (cu e) * (i' (τ e))⁻¹) * (i' v)⁻¹ * ((i' ρ)⁻¹ * i ρ) := by
      rw [hce, hi2]
      calc (i ρ')⁻¹ * t c * i ρ = (i ρ')⁻¹ * i ρ * ((i ρ)⁻¹ * t c) * i ρ := by group
        _ = (i ρ')⁻¹ * i ρ * (i v * i (τ e) * t c * i' (x c) ^ a) * i ρ := by rw [e2]
        _ = _ := by group
    have hq : (i ρ')⁻¹ * i ρ ∈ K := by
      have := hKi _ hm'
      simpa only [map_mul, map_inv] using this
    rw [e3]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hq (hKi v hv)) (hKs e))
      (K.inv_mem (hKi' v hv))) (hKb' _)
  obtain ⟨σ, hσi⟩ : ∃ σ : D ⧸ V.comap r → D, ∀ q, σ q = i (r q.out) := ⟨_, fun _ => rfl⟩
  have hσ : ∀ q, ((σ q : D) : D ⧸ V.comap r) = q := by
    intro q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [hσi, QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv, hri, inv_mul_cancel]
    exact V.one_mem
  have hTp : IsPGroup p (monomialPermSubgroup D (D ⧸ V.comap r) (Multiplicative (ZMod p))) :=
    monomialPermSubgroup_pgroup p (isPGroup_multiplicative_zmod₃ p) (exists_pow_prime_pow_smul_quotient_eq p hPD _ hW)
  have hTP : ProP p (monomialPermSubgroup D (D ⧸ V.comap r) (Multiplicative (ZMod p))) := finite_isPGroup_proP p hTp
  have hact : Continuous (monomialFirstFactorAction : D →* monomialPermSubgroup D (D ⧸ V.comap r) (Multiplicative (ZMod p))) := by
    rw [← inducedMonomialHom_triv (V.comap r) σ hσ]
    exact inducedMonomialHom_cont (V.comap r) σ hσ hW 1 (IsLocallyConstant.const 1)
  obtain ⟨h0, -, huq⟩ := huniv (monomialPermSubgroup D (D ⧸ V.comap r) (Multiplicative (ZMod p))) hTP
    (monomialFirstFactorAction.comp i) (monomialFirstFactorAction.comp i') (fun c => monomialFirstFactorAction (t c)) (hact.comp hic) (hact.comp hic')
    (by rw [ht0, map_one]) (fun c => by
      simp only [MonoidHom.comp_apply]
      rw [hix, map_mul, map_mul, map_inv])
  have hcoc : ∀ d, (∀ q, (σ (d • q))⁻¹ * d * σ q ∈ K) →
      inducedMonomialHom (V.comap r) σ hσ Lm d = monomialFirstFactorAction d := by
    intro d hd
    apply Subtype.ext; ext1 ⟨q, a⟩
    rw [inducedMonomialHom_apply, monomialFirstFactorAction_apply]
    have e : inducedActionCocycle (V.comap r) σ hσ Lm d q = 1 := hK' _ _ (hd q)
    rw [e, one_mul]
  have heq : inducedMonomialHom (V.comap r) σ hσ Lm = monomialFirstFactorAction := by
    rw [huq (inducedMonomialHom (V.comap r) σ hσ Lm) ⟨inducedMonomialHom_cont (V.comap r) σ hσ hW Lm
        (by rw [hLm]; exact mh_isLocallyConstant p L hL),
      fun z => hcoc _ (fun q => by
        have := inducedActionCocycle_mem (V.comap r) σ hσ (i z) q
        rw [hσi, hσi] at this ⊢
        exact hA _ _ _ this),
      fun z => hcoc _ (fun q => by
        have := inducedActionCocycle_mem (V.comap r) σ hσ (i' z) q
        rw [hσi, hσi] at this ⊢
        exact hB _ _ _ this),
      fun c => hcoc _ (fun q => by
        have := inducedActionCocycle_mem (V.comap r) σ hσ (t c) q
        rw [hσi, hσi] at this ⊢
        exact hT _ _ _ this)⟩,
      huq monomialFirstFactorAction ⟨hact, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]
  funext w
  obtain ⟨q0, hq0⟩ : ∃ q0 : D ⧸ V.comap r, q0 = ((1 : D) : D ⧸ V.comap r) := ⟨_, rfl⟩
  have hw := congrArg (fun f : D →* monomialPermSubgroup D (D ⧸ V.comap r) (Multiplicative (ZMod p)) =>
    ((f (w : D) : Equiv.Perm ((D ⧸ V.comap r) × Multiplicative (ZMod p))) (q0, 1)).2) heq
  beta_reduce at hw
  rw [inducedMonomialHom_apply, monomialFirstFactorAction_apply] at hw
  have hw' : inducedActionCocycle (V.comap r) σ hσ Lm w q0 = 1 := by simpa using hw
  have hmem : (σ ((w : D) • q0))⁻¹ * w * σ q0 ∈ K := hK'' _ (inducedActionCocycle_mem (V.comap r) σ hσ w q0) hw'
  have hwq : (w : D) • q0 = q0 := by rw [hq0]; exact smul_one_coset_of_mem _ _ w.2
  rw [hwq] at hmem
  have hσ0 : σ q0 ∈ K := by
    have h5 := hσ q0
    conv_rhs at h5 => rw [hq0]
    have h6 := QuotientGroup.eq.1 h5
    rw [mul_one, inv_mem_iff, hσi, Subgroup.mem_comap, hri] at h6
    rw [hσi]
    exact hKi _ h6
  have hwK : (w : D) ∈ K := by
    have := K.mul_mem (K.mul_mem hσ0 hmem) (K.inv_mem hσ0)
    have e : σ q0 * ((σ q0)⁻¹ * w * σ q0) * (σ q0)⁻¹ = w := by group
    rwa [e] at this
  have h7 := hK' w w.2 hwK
  rw [hLmv] at h7
  exact Multiplicative.ofAdd.injective h7
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular

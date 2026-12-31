import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion

noncomputable section
open PadicHodge
open scoped TensorProduct

namespace ArtinSoluble.P.Fn

variable {p : ℕ} [Fact p.Prime] {U U' : Type} [AddCommGroup U] [Module (Qp p) U] [AddCommGroup U'] [Module (Qp p) U']
  {H H' : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} {ρ' : Γ p → Module.End (Qp p) U'} {e : BdRScalarExtension p} {b : Bool}
  {c d : Γ p → U} {c' : Γ p → U'} {t : Γ p} {f : ℕ} {τ : ZMod f}

theorem one_mem_bcrisFrobeniusInvariants : 1 ∈ BcrisFrobeniusInvariants p :=
  Cris.mem_bcrisFrobeniusInvariants_iff.2 ⟨1, map_one _, map_one _⟩

theorem galois_mem_bcrisFrobeniusInvariants (t : Γ p) {x} (h : x ∈ BcrisFrobeniusInvariants p) : σD t x ∈ BcrisFrobeniusInvariants p := by
  obtain ⟨b, hb, rfl⟩ := Cris.mem_bcrisFrobeniusInvariants_iff.1 h
  exact Cris.mem_bcrisFrobeniusInvariants_iff.2 ⟨σB t b, by rw [← W.galois_frobenius_comm_bcris, hb], Cris.incl_σ t b⟩

theorem σD_idem (f0 : 0 < f) (h : Over f t 0) : algClosureTensorMap (σD t) (idem p f τ) = idem p f τ := by
  rw [idem, map_smul]
  refine congrArg _ (finsum_mem_induction (fun x : BdRScalarExtension p => algClosureTensorMap (σD t) x = x) (map_zero _)
    (fun _ _ a b => by rw [map_add, a, b]) fun ⟨a, x⟩ ⟨h1, h2⟩ => ?_)
  dsimp only at h1 h2
  have hx : x ^ p ^ f = x := by rw [← pow_sub_one_mul (NeZero.ne _), h1, one_mul]
  have ha : t a = a := by
    simpa using h a ((algebraMap _ ℂ_[p]).injective (by
      rw [map_pow]; change (a : ℂ_[p]) ^ _ = a
      rw [← h2, ← SubmonoidClass.coe_pow, ← map_pow, hx]))
  have u : (σF t x).untilt = x.untilt := Subtype.ext (by
    rw [untilt_σF]; change σC t x.untilt = x.untilt
    rw [h2]; exact (UniformSpace.Completion.mapRingHom_coe _ a).trans (congrArg _ ha))
  have : ∀ n, σP t (PreTilt.coeff n x) = PreTilt.coeff n x := fun n => by
    induction n with
    | zero =>
      exact (PreTilt.mk_untilt_eq_coeff_zero (σF t x)).symm.trans (u ▸ PreTilt.mk_untilt_eq_coeff_zero x)
    | succ n ih => rw [← hx, map_pow, ← mul_pow_sub_one f0.ne', pow_mul, PreTilt.coeff_pow_p, map_pow, ih]
  have : σA t (tm x) = tm x := (WittVector.map_teichmuller p (σF t) x).trans (congrArg _ (Perfection.ext this))
  rw [algClosureTensorMap, Algebra.TensorProduct.map_tmul]
  refine congrArg _ ((W.sD_d t _).trans (congrArg _ ?_))
  rw [G.σDp_alg, ainfExtension_algebraMap, this]

theorem idem_mem (u : U) : idem p f τ ⊗ₜ u ∈ per U (Bplus p) := by
  rw [idem, ← TensorProduct.smul_tmul']
  refine Submodule.smul_mem _ _ (finsum_mem_induction (fun x : BdRScalarExtension p => x ⊗ₜ[Qp p] u ∈ per U (Bplus p)) ?_ (fun _ _ a b => ?_)
    fun z _ => ?_)
  · rw [TensorProduct.zero_tmul]; exact zero_mem _
  · rw [TensorProduct.add_tmul]; exact add_mem a b
  · rw [TensorProduct.tmul_eq_smul_one_tmul (z.1 ^ p ^ τ.val)⁻¹, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, u, rfl⟩)

theorem tensorMap_galois_one (x : BdRScalarExtension p) : algClosureTensorMap (σD 1) x = x := by
  rw [show σD (1 : Γ p) = AlgHom.id _ _ from AlgHom.ext PeriodModulesAndTowers.PeriodRingRegularity.sD_one, algClosureTensorMap, Algebra.TensorProduct.map_id]; rfl

theorem tensorMap_galois_mul (s t : Γ p) (x : BdRScalarExtension p) : algClosureTensorMap (σD (s * t)) x = algClosureTensorMap (σD s) (algClosureTensorMap (σD t) x) := by
  rw [show σD (s * t) = (σD s).comp (σD t) from AlgHom.ext (W.sD_mul s t), algClosureTensorMap, Algebra.TensorProduct.map_id_comp]; rfl

def tr (t : Γ p) (F : U →ₗ[Qp p] U') : BdRScalarExtension p ⊗[Qp p] U →ₗ[Qp p] BdRScalarExtension p ⊗[Qp p] U' := TensorProduct.map (algClosureTensorMap (σD t)).toLinearMap F

theorem tr_tmul (F : U →ₗ[Qp p] U') (x : BdRScalarExtension p) (u : U) : tr t F (x ⊗ₜ u) = algClosureTensorMap (σD t) x ⊗ₜ F u := rfl

theorem tr_mem {S : Set (BdR p)} (hS : ∀ x ∈ S, σD t x ∈ S) (F : U →ₗ[Qp p] U') : per U S ≤ (per U' S).comap (tr t F) :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, u, rfl⟩; exact Submodule.subset_span ⟨_, hS x hx, F u, rfl⟩)

theorem deRham_transport {F : U →ₗ[Qp p] U'} {g g'} (h : g' * t = t * g) (k : ∀ u, ρ' g' (F u) = F (ρ g u)) (x) :
    deRhamTensorRep ρ' g' (tr t F x) = tr t F (deRhamTensorRep ρ g x) := by
  refine LinearMap.congr_fun (f := tr g' (ρ' g') ∘ₗ tr t F) (g := tr t F ∘ₗ tr g (ρ g)) (TensorProduct.ext' fun x u => ?_) x
  simp only [LinearMap.comp_apply, tr_tmul, ← tensorMap_galois_mul, h, k]

theorem tr_smul (F : U →ₗ[Qp p] U') (e : BdRScalarExtension p) (x) : tr t F (e • x) = algClosureTensorMap (σD t) e • tr t F x := by
  induction x with
  | zero => rw [smul_zero, LinearMap.map_zero, smul_zero]
  | tmul x u => simp only [TensorProduct.smul_tmul', tr_tmul, smul_eq_mul, map_mul]
  | add x y a b => simp only [smul_add, LinearMap.map_add, a, b]

theorem transport' (h : bif b then KerExpStar H ρ e c else ImExp H ρ e c) (he : algClosureTensorMap (σD t) e = e) (F : U →ₗ[Qp p] U')
    (k : ∀ g' ∈ H', ∃ g ∈ H, g' * t = t * g ∧ (∀ u, ρ' g' (F u) = F (ρ g u)) ∧ c' g' = F (c g)) :
    bif b then KerExpStar H' ρ' e c' else ImExp H' ρ' e c' := by
  have pl := tr_mem (t := t) (S := Bplus p) (by rintro _ ⟨x, rfl⟩; exact ⟨_, (W.sD_d t x).symm⟩) F
  have key : ∀ {e : BdRScalarExtension p} {u}, algClosureTensorMap (σD t) e = e → (∀ g ∈ H, e ⊗ₜ c g = deRhamTensorRep ρ g u - u) →
      ∀ g ∈ H', e ⊗ₜ c' g = deRhamTensorRep ρ' g (tr t F u) - tr t F u := fun he h g' hg' => by
    obtain ⟨g, hg, a, b, c⟩ := k g' hg'
    rw [deRham_transport a b, ← LinearMap.map_sub, ← h g hg, tr_tmul, he, c]
  cases b
  · obtain ⟨a, u, hu, h1, h2⟩ := h
    refine ⟨tr t F a, _, tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants t) F hu, ?_, key (map_one _) h2⟩
    rw [← he, ← tr_smul, ← LinearMap.map_sub]; exact pl h1
  · obtain ⟨u, hu, h⟩ := h
    exact ⟨_, pl hu, key he h⟩

def hod (b : Bool) (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (e : BdRScalarExtension p) : Submodule (Qp p) (Γ p → U) where
  carrier := {c | bif b then KerExpStar H ρ e c else ImExp H ρ e c}
  zero_mem' := by
    have : ∀ e : BdRScalarExtension p, ∀ g ∈ H, e ⊗ₜ (0 : U) = deRhamTensorRep ρ g 0 - 0 := fun _ _ _ => by
      rw [TensorProduct.tmul_zero, LinearMap.map_zero, sub_self]
    cases b
    exacts [⟨0, 0, zero_mem _, by rw [smul_zero, sub_self]; exact zero_mem _, this 1⟩, ⟨0, zero_mem _, this e⟩]
  add_mem' {c d} := by
    have : ∀ {e : BdRScalarExtension p} {u v}, (∀ g ∈ H, e ⊗ₜ c g = deRhamTensorRep ρ g u - u) → (∀ g ∈ H, e ⊗ₜ d g = deRhamTensorRep ρ g v - v) →
        ∀ g ∈ H, e ⊗ₜ (c g + d g) = deRhamTensorRep ρ g (u + v) - (u + v) := fun a b g hg => by
      rw [TensorProduct.tmul_add, a g hg, b g hg, LinearMap.map_add, add_sub_add_comm]
    cases b
    · rintro ⟨a, u, hu, h1, h2⟩ ⟨b, v, hv, k1, k2⟩
      exact ⟨a + b, _, add_mem hu hv, by rw [smul_add, add_sub_add_comm]; exact add_mem h1 k1, this h2 k2⟩
    · rintro ⟨u, hu, h⟩ ⟨v, hv, k⟩
      exact ⟨_, add_mem hu hv, this h k⟩
  smul_mem' a c h := transport' h (tensorMap_galois_one e) (a • LinearMap.id) fun g hg => ⟨g, hg, by simp⟩

theorem mem_hodge_of_conj (h : c ∈ hod b H ρ e) (he : algClosureTensorMap (σD t) e = e) (F : U →ₗ[Qp p] U')
    (k : ∀ g' ∈ H', ∃ g ∈ H, g' * t = t * g ∧ (∀ u, ρ' g' (F u) = F (ρ g u)) ∧ c' g' = F (c g)) : c' ∈ hod b H' ρ' e :=
  transport' h he F k

theorem mem_hodge_of_map (h : c ∈ hod b H ρ e) (F : U →ₗ[Qp p] U')
    (k : ∀ g ∈ H', g ∈ H ∧ (∀ u, ρ' g (F u) = F (ρ g u)) ∧ c' g = F (c g)) : c' ∈ hod b H' ρ' e :=
  mem_hodge_of_conj h (tensorMap_galois_one e) F fun g hg => ⟨g, (k g hg).1, by simp, (k g hg).2⟩

theorem mem_hodge_congr (h : c ∈ hod b H ρ e) (k : ∀ g ∈ H, d g = c g) : d ∈ hod b H ρ e :=
  mem_hodge_of_map h .id fun g hg => ⟨hg, fun _ => rfl, k g hg⟩

theorem coboundaries_le_hodge (f0 : 0 < f) (hf : IsExt f H) : B1 H ρ ≤ hod b H ρ (idem p f τ) := by
  rintro c ⟨u, h⟩
  have : ∀ {e : BdRScalarExtension p}, ∀ g ∈ H, algClosureTensorMap (σD g) e = e → e ⊗ₜ c g = tr g (ρ g) (e ⊗ₜ u) - e ⊗ₜ u := fun g hg he => by
    rw [tr_tmul, he, h g hg, TensorProduct.tmul_sub]
  cases b
  · refine ⟨0, 1 ⊗ₜ u, Submodule.subset_span ⟨1, one_mem_bcrisFrobeniusInvariants, u, rfl⟩, ?_, fun g hg => this g hg (map_one _)⟩
    rw [smul_zero, sub_zero]; exact Submodule.subset_span ⟨1, ⟨1, map_one _⟩, u, rfl⟩
  · exact ⟨_, idem_mem u, fun g hg => this g hg (σD_idem f0 (hf.2 g hg))⟩

theorem hasBePeriod_of_injective (h : HasBePeriod H ρ) (F : U →ₗ[Qp p] U') (i : Function.Injective F)
    (k : ∀ g ∈ H, ∀ u, ρ' g (F u) = F (ρ g u)) : HasBePeriod H ρ' := by
  obtain ⟨x, hx, n, h⟩ := h
  refine ⟨tr 1 F x, tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants 1) F hx, fun h0 => n ?_, fun g hg => by rw [deRham_transport (by simp) (k g hg), h g hg]⟩
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : tr 1 G ∘ₗ tr 1 F = .id := TensorProduct.ext' fun x u => by
    simp only [LinearMap.comp_apply, tr_tmul, tensorMap_galois_one]; exact congrArg _ (LinearMap.congr_fun hG u)
  have := LinearMap.congr_fun this x
  rwa [LinearMap.comp_apply, h0, LinearMap.map_zero, eq_comm] at this

theorem hasBePeriod_of_fixed {u : U} (n : u ≠ 0) (h : ∀ g ∈ H, ρ g u = u) : HasBePeriod H ρ := by
  have i : Function.Injective (algebraMap ℤ_[p] (Qp p)) := (algebraMap ℚ_[p] (Qp p)).injective.comp Subtype.val_injective
  have : Nontrivial (BdRScalarExtension p) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ i
    ((W.fZ p).comp_algebraMap ▸ (W.fZ p).injective.comp i)
  refine ⟨1 ⊗ₜ u, Submodule.subset_span ⟨1, one_mem_bcrisFrobeniusInvariants, u, rfl⟩, ?_, fun g hg => (tr_tmul (ρ g) 1 u).trans (by rw [map_one, h g hg])⟩
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff _ _ u).not.2 n

end ArtinSoluble.P.Fn

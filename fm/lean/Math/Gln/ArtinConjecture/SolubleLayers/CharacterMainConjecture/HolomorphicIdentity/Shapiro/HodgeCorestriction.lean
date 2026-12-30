import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.MonomialRepresentations
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.ExponentialFunctoriality
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.Idempotent
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
open PadicHodge P P.Fn
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (Qp p) U] {H N : Subgroup (Γ p)}
  {ρ ρ' : Γ p → Module.End (Qp p) U} {c c' : Γ p → U} {f : ℕ} {b : Bool} {t : Γ p}

theorem σ_plus (t : Γ p) : ∀ x ∈ Bplus p, σD t x ∈ Bplus p := by rintro _ ⟨x, rfl⟩; exact ⟨_, (W.sD_d t x).symm⟩

theorem dR_eq_tr (g) : deRhamTensorRep ρ g = tr g (ρ g) := rfl

theorem Acts.acts_deRham (A : Acts H ρ) : Acts (U := BdRScalarExtension p ⊗[Qp p] U) H (deRhamTensorRep ρ) := fun a x b y =>
  LinearMap.congr_fun (g := P.deRhamTensorRep ρ a ∘ₗ P.deRhamTensorRep ρ b) (TensorProduct.ext' fun e u => by simp only [LinearMap.comp_apply, dR_eq_tr, tr_tmul, tensorMap_galois_mul, A a x b y])

theorem mem_hod_of_finite_index (f0 : 0 < f) (hf : IsExt f H) (fin : N.relIndex H ≠ 0) (A : Acts H ρ) (z : Coc H ρ c) (h : c ∈ hod b N ρ (idem p f 0)) :
    c ∈ hod b H ρ (idem p f 0) := by
  have fix : ∀ g ∈ H, algClosureTensorMap (σD g) (idem p f 0) = idem p f 0 := fun g m => σD_idem f0 (hf.2 g m)
  have co := fun e (k : ∀ g ∈ H, algClosureTensorMap (σD g) e = e) => cores (U := BdRScalarExtension p ⊗[Qp p] U) (c := fun g => e ⊗ₜ c g) fin A.acts_deRham fun a x b y => by
    simp only [dR_eq_tr, tr_tmul, k a x, z a x b y, TensorProduct.tmul_add]
  have n0 {Q : Type} [Fintype Q] (o : Q) : (Fintype.card Q : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨o⟩).ne'
  cases b
  · obtain ⟨a, u, hu, h1, h2⟩ := h
    obtain ⟨Q, _, r, o, m, -, e⟩ := co 1 (fun _ _ => map_one _) u h2
    refine (Submodule.smul_mem_iff _ (n0 o)).1 ⟨∑ q, deRhamTensorRep ρ (r q) a, _, sum_mem fun q _ => sub_mem (tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants _) _ hu)
      (Submodule.subset_span ⟨1, one_mem_bcrisFrobeniusInvariants, _, rfl⟩), ?_, fun g hg => (TensorProduct.tmul_smul _ _ _).trans (e g hg)⟩
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun q _ => ?_
    rw [sub_right_comm, ← fix _ (m q), dR_eq_tr, ← tr_smul, ← LinearMap.map_sub]
    exact sub_mem (tr_mem (σ_plus _) _ h1) (Submodule.subset_span ⟨1, ⟨1, map_one _⟩, _, rfl⟩)
  · obtain ⟨u, hu, h⟩ := h
    obtain ⟨Q, _, r, o, -, -, e⟩ := co _ fix u h
    refine (Submodule.smul_mem_iff _ (n0 o)).1 ⟨_, ?_, fun g hg => (TensorProduct.tmul_smul _ _ _).trans (e g hg)⟩
    exact sum_mem fun q _ => sub_mem (tr_mem (σ_plus _) _ hu) (idem_mem _)

def Cond.hod (b : Bool) (f0 : 0 < f) (hf : IsExt f H) : Cond (Qp p) H where
  sub N ρ := Fn.hod b N ρ (idem p f 0)
  map F h := mem_hodge_of_map h F
  cob l ρ u := mem_hodge_of_map (coboundaries_le_hodge (ρ := ρ) f0 hf ⟨u, fun _ _ => rfl⟩) .id fun _ m => ⟨l m, fun _ => rfl, rfl⟩
  cor := mem_hod_of_finite_index f0 hf

theorem mem_hod_conj_idem (f0 : 0 < f) {τ τ'} (o : ∀ s, P.Over f (s * t) τ ↔ P.Over f s τ') (h : c ∈ hod b H ρ (idem p f τ))
    (k : ∀ g ∈ N, t⁻¹ * g * t ∈ H ∧ ρ' g = ρ (t⁻¹ * g * t) ∧ c' g = c (t⁻¹ * g * t)) : c' ∈ hod b N ρ' (idem p f τ') := by
  have he : algClosureTensorMap (σD t) (idem p f τ) = idem p f τ' := DeRhamPeriods₂.component_ext fun s => DeRhamPeriods₂.component_galoisAction.trans (by rw [DeRhamPeriods₂.component_idempotent f0, DeRhamPeriods₂.component_idempotent f0, o])
  have pl := tr_mem (σ_plus t) (.id (M := U))
  have key : ∀ {e e' : BdRScalarExtension p} {u}, algClosureTensorMap (σD t) e = e' → (∀ g ∈ H, e ⊗ₜ c g = deRhamTensorRep ρ g u - u) →
      ∀ g ∈ N, e' ⊗ₜ c' g = deRhamTensorRep ρ' g (tr t .id u) - tr t .id u := fun he h g hg => by
    obtain ⟨a, b, c⟩ := k g hg
    rw [deRham_transport (F := .id) (g := t⁻¹ * g * t) (ρ := ρ) (by group) (LinearMap.congr_fun b), ← LinearMap.map_sub, ← h _ a, tr_tmul, he, c]; rfl
  cases b
  · obtain ⟨a, u, hu, h1, h2⟩ := h
    refine ⟨tr t .id a, _, tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants t) .id hu, ?_, key (map_one _) h2⟩
    rw [← he, ← tr_smul, ← LinearMap.map_sub]; exact pl h1
  · obtain ⟨u, hu, h⟩ := h
    exact ⟨_, pl hu, key he h⟩

variable {χ : Γ p → (Qp p)ˣ} {π : U →ₗ[Qp p] Qp p} {v : U} (S : Summand H N ρ (fun g => χ g) π v)
include S

theorem Summand.period (h : HasBePeriod N (ofChar χ)) : HasBePeriod H ρ := by
  obtain ⟨x, m, n, e⟩ := h
  let j := LinearMap.toSpanSingleton (Qp p) U v
  obtain ⟨y, a, b, c⟩ := trace (U := BdRScalarExtension p ⊗[Qp p] U) (M := BdRScalarExtension p ⊗[Qp p] Qp p) S.fin S.acts.acts_deRham (tr 1 j x) fun g h => by
    rw [deRham_transport (ρ := ofChar χ) (g := g) (by simp) (by simp [j, S.incl g h, DeRhamPeriods₂.ofChar_apply, smul_smul, mul_comm]), e g h]
  refine ⟨y, b _ fun g _ => tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants _) _ (tr_mem (fun _ => galois_mem_bcrisFrobeniusInvariants _) _ m), ?_, a⟩
  rintro rfl
  obtain ⟨x, rfl⟩ := DeRhamPeriods₂.one.surjective x
  have := c (tr 1 π)
  simp only [DeRhamPeriods₂.one_apply, dR_eq_tr, tr_tmul, tensorMap_galois_one, show j 1 = v from one_smul _ _, S.one, LinearMap.map_zero] at this n
  exact n (this fun g a b => by rw [S.off g a b, TensorProduct.tmul_zero]).symm

theorem Summand.generic (h : Generic H ρ) : ¬ HasBePeriod N (ofChar (epsL / χ)) := by
  have mul : ∀ a ∈ N, ∀ b ∈ N, (χ (a * b) : Qp p) = χ a * χ b := fun a x b y => by
    simpa only [S.proj _ (N.mul_mem x y), S.proj a x, S.proj b y, S.one, mul_one] using congrArg π (S.acts a (S.le x) b (S.le y) v)
  have inv : ∀ g ∈ N, (χ g⁻¹ : Qp p) = (χ g : Qp p)⁻¹ := fun g m => eq_inv_of_mul_eq_one_left (by
    rw [← mul _ (inv_mem m) g m]; simpa using mul 1 N.one_mem 1 N.one_mem)
  refine mt (Summand.period (π := LinearMap.applyₗ v) (v := π) ⟨S.le, S.fin, fun a x b y l => ?_, fun g m l => ?_, fun g m => ?_, S.one, fun g m n => ?_⟩) h
  · ext; simp [twist, S.acts _ (inv_mem y) _ (inv_mem x), DeRhamPeriods₂.ε_mul]; ring
  · simp [twist, S.incl _ (inv_mem m), inv g m]; ring
  · ext; simp [twist, S.proj _ (inv_mem m), inv g m]; ring
  · simp [twist, S.off _ (inv_mem m) (mt N.inv_mem_iff.1 n)]

end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂

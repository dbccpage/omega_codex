import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalTatePairing
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
noncomputable section
namespace ArtinSoluble.C.FamDual
open IsLocalRing LocalPair Model Demushkin
open scoped TensorProduct Matrix
variable {G Λ k M N F : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Fintype k] [DecidableEq k]
  [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {χ χ' : G →* Λ}

structure IsContinuousCocycle₂ (χ : G →* Λ) (h : G → M) : Prop where
  mul : ∀ a b, h (a * b) = h a + χ a • h b
  cont : IsCont Λ h
lemma IsContinuousCocycle₂.map {h : G → M} (c : IsContinuousCocycle₂ χ h) (f : M →ₗ[Λ] N) : IsContinuousCocycle₂ χ fun g => f (h g) := ⟨by simp [c.mul], c.cont.map f⟩

variable (k χ) in
structure DemushkinPresentation where
  x : k → G
  r : k → Λ
  u : G → k → Λ
  one : ∀ i, u (x i) = Pi.single i 1
  iff : ∀ (M : Type) [AddCommGroup M] [Module Λ M], Killed Λ M → ∀ h : G → M, Coc χ h ↔ Demushkin.Sol x r u h

namespace DemushkinPresentation
variable (P : DemushkinPresentation k χ)
abbrev Q := (k → Λ) ⧸ Λ ∙ P.r
def U (g : G) : P.Q := Submodule.mkQ _ (P.u g)
lemma sum_U (v : k → Λ) : ∑ i, v i • P.U (P.x i) = Submodule.mkQ _ v := by
  simp only [U, ← map_smul, ← map_sum, P.one]; congr 1; ext; simp [Pi.single_apply]
lemma cc : IsContinuousCocycle₂ χ P.U := by
  have c (M : Type) [AddCommGroup M] [Module Λ M] (h) (f : P.Q →ₗ[Λ] M) := (P.iff M h fun g => f (P.U g)).2 (by
    simp only [Demushkin.Sol, ← map_smul, ← map_sum, sum_U]
    exact ⟨(congrArg f ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _))).trans f.map_zero, fun _ => rfl⟩)
  exact ⟨fun a b => eq_of_killed Λ fun Y _ _ h f => by simpa using (c Y h f).1 a b, isCont_iff_of_finite.2 fun n t =>
    ((c _ (killed_quot n) (fil Λ P.Q n).mkQ).2.eventually_eq t).mono fun _ h => (Submodule.Quotient.eq _).1 h⟩
def lin (a : k → M) (h : ∑ i, P.r i • a i = 0) : P.Q →ₗ[Λ] M := Submodule.liftQSpanSingleton _ (Fintype.linearCombination Λ a) h
lemma cc_sum (a : k → M) (h : ∑ i, P.r i • a i = 0) : IsContinuousCocycle₂ χ fun g => ∑ i, P.u g i • a i := P.cc.map (P.lin a h)
lemma sol {h : G → M} (c : IsContinuousCocycle₂ χ h) : Demushkin.Sol P.x P.r P.u h := by
  obtain ⟨V, fg, m, -⟩ := c.cont
  have := Module.Finite.iff_fg.2 fg
  lift h to G → V using m
  have c : IsContinuousCocycle₂ χ h := ⟨fun a b => Subtype.ext (c.mul a b), .of_injective V.subtype V.injective_subtype c.cont⟩
  have s (Y : Type) [AddCommGroup Y] [Module Λ Y] (z : Killed Λ Y) (f : V →ₗ[Λ] Y) := (P.iff Y z _).1 ⟨(c.map f).mul, z.const (c.map f).cont⟩
  have s : Demushkin.Sol P.x P.r P.u h :=
    ⟨eq_of_killed Λ fun Y _ _ z f => by simpa using (s Y z f).1, fun g => eq_of_killed Λ fun Y _ _ z f => by simpa using (s Y z f).2 g⟩
  simpa only [Demushkin.Sol, Subtype.ext_iff, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using s
lemma univ {h : G → M} (c : IsContinuousCocycle₂ χ h) : ∃ l : P.Q →ₗ[Λ] M, h = fun g => l (P.U g) := ⟨P.lin _ (P.sol c).1, funext (P.sol c).2⟩

def proj (t : k → Λ) (i : k) (g : G) : Λ := P.r ⬝ᵥ t * P.u g i - P.u g ⬝ᵥ t * P.r i
lemma cc_proj (t i) : IsContinuousCocycle₂ χ (P.proj t i) := by
  have e (v : k → Λ) : ∑ j, v j • (Pi.single i (P.r ⬝ᵥ t) - P.r i • t : k → Λ) j = P.r ⬝ᵥ t * v i - v ⬝ᵥ t * P.r i := by
    change v ⬝ᵥ _ = _; rw [dotProduct_sub]; simp [mul_comm]
  have c := P.cc_sum _ ((e _).trans (sub_self _)); simp only [e] at c; exact c
end DemushkinPresentation

variable [IsAdicComplete (maximalIdeal Λ) Λ] {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p} (e : LG K w ≃ₜ* G) [CommRing F] [Algebra Λ F]
def cup (c h : G → F) (a b : LG K w) : F := c (e a) * (h (e (a * b)) - h (e a))
lemma pair_eq (c h : G → F) : pair Λ (fun g (_ : Unit) => c (e g)) (fun g _ => h (e g)) = inv Λ (cup e c h) :=
  by unfold pair cup; simp only [dotProduct, Fintype.sum_unique, Pi.sub_apply]

lemma inv_padic [Algebra ℤ_[p] Λ] [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] Λ F] (fin : Module.Finite ℤ_[p] (IsScalarTower.toAlgHom ℤ_[p] Λ F).range)
    {c : LG K w → LG K w → F} (h : IsTwo Λ c) : inv ℤ_[p] c = inv Λ c := by
  obtain ⟨V, fg, c, t, rfl⟩ : ∃ V : Submodule Λ F, V.FG ∧ ∃ c' : LG K w → LG K w → V, IsTwo Λ c' ∧ c = fun a b => V.subtype (c' a b) :=
    ⟨_, h.cont.fg_span, _, h.toSpan, rfl⟩
  have := Module.Finite.iff_fg.2 fg
  have t' : IsTwo ℤ_[p] c := ⟨PadicInt.p_nonunit, t.cont.restrict_padic (IsScalarTower.toAlgHom ℤ_[p] Λ F)
    fun r z x => Subtype.ext ((Algebra.smul_def r x.1).trans (mul_eq_zero_of_left z _)), fun a b d => by
      rw [t.rel, epsA_eq_map_eps t.p_mem (algebraMap _ _), epsA_eq_map_eps PadicInt.p_nonunit (.id _), algebraMap_smul]; rfl⟩
  rw [t.inv_map]
  refine (t'.inv_map (V.subtype.restrictScalars _)).trans (congrArg V.subtype (eq_of_killed Λ fun Y _ _ z f => ?_))
  let _ := Module.compHom Y (algebraMap ℤ_[p] Λ)
  have : IsScalarTower ℤ_[p] Λ Y := .of_algebraMap_smul fun _ _ => rfl
  rw [← t.inv_map, (t.map f).inv_disc z]
  refine (t'.inv_map (f.restrictScalars _)).symm.trans ((t'.map _).inv_disc (z.imp fun n z r m => z (algebraMap _ _ r) ?_))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 (P.jacobson_pow (p := p) n ▸ m)
  rw [map_mul, map_pow, map_natCast, ringJacobson_eq_maximalIdeal]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow t.p_mem n)

variable (hp : (p : Λ) ∈ nonunits Λ) (hε : ∀ g : LG K w, epsA Λ (g : 𝔾 p) = χ (e g) * χ' (e g)) (P : DemushkinPresentation k χ) (P' : DemushkinPresentation k χ')
include hp hε

lemma exists_matrix : ∃ B : Matrix k k Λ, ∀ (F : Type) [CommRing F] [Algebra Λ F] (c h : G → F), IsContinuousCocycle₂ χ' c → IsContinuousCocycle₂ χ h →
    IsTwo Λ (cup e c h) ∧ inv Λ (cup e c h) = ∑ i, ∑ j, B i j • (c (P'.x i) * h (P.x j)) := by
  have t : IsTwo Λ fun a b : LG K w => P'.U (e a) ⊗ₜ[Λ] (P.U (e (a * b)) - P.U (e a)) := by
    have c := P.cc.cont.comp (map_continuous e)
    refine ⟨hp, ((P'.cc.cont.comp (map_continuous e)).comp continuous_fst).map₂ ((c.comp continuous_mul).sub (c.comp continuous_fst)) (TensorProduct.mk Λ _ _), fun a b d => ?_⟩
    simp only [map_mul, P.cc.mul, P'.cc.mul, add_sub_cancel_left, hε, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module
  have s (T : P'.Q ⊗[Λ] P.Q) : ∃ B : Matrix k k Λ, T = ∑ i, ∑ j, B i j • (P'.U (P'.x i) ⊗ₜ P.U (P.x j)) := by
    induction T with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b => obtain ⟨A, rfl⟩ := a; obtain ⟨B, rfl⟩ := b; exact ⟨A + B, by simp [add_smul, Finset.sum_add_distrib]⟩
    | tmul a b =>
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a; obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
      exact ⟨fun i j => a i * b j, by rw [← P.sum_U, ← P'.sum_U, TensorProduct.sum_tmul]; simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]⟩
  refine (s (inv Λ fun a b : LG K w => P'.U (e a) ⊗ₜ[Λ] (P.U (e (a * b)) - P.U (e a)))).imp fun B hB F _ _ c h a b => ?_
  obtain ⟨l', rfl⟩ := P'.univ a
  obtain ⟨l, rfl⟩ := P.univ b
  obtain ⟨f, hf⟩ : ∃ f : P'.Q ⊗[Λ] P.Q →ₗ[Λ] F, ∀ a b, l' a * l b = f (a ⊗ₜ b) := ⟨LinearMap.mul' Λ F ∘ₗ TensorProduct.map l' l, fun _ _ => rfl⟩
  unfold cup; simp only [← map_sub l, hf]
  exact ⟨t.map f, by rw [t.inv_map, hB]; simp only [map_sum, map_smul]⟩

theorem exists_dual (one : ∀ g, residue Λ (χ g) = 1) (one' : ∀ g, residue Λ (χ' g) = 1) (r0 : ∀ i, residue Λ (P'.r i) = 0) (cont : IsCont Λ χ') (t t' : k → Λ) :
    ∃ E' : k → G → Λ, (∀ l, IsContinuousCocycle₂ χ' (E' l)) ∧ ∀ (F : Type) [Field F] [Algebra Λ F], (∃ g, algebraMap Λ F (P.r ⬝ᵥ t * P'.r ⬝ᵥ t' * (χ' g - 1)) ≠ 0) →
      ∀ c : G → F, IsContinuousCocycle₂ χ' c → ∀ g, algebraMap Λ F (χ' g) = 1 →
        ∑ l, E' l g • inv Λ (cup e c fun g => algebraMap Λ F (P.proj t l g)) = (P.r ⬝ᵥ t * P'.r ⬝ᵥ t') • c g := by
  obtain ⟨B, hB⟩ := exists_matrix e hp hε P P'
  have unit : IsUnit B.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; intro z
    obtain ⟨b, b0, hb⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
    obtain ⟨c, hc, rfl⟩ : ∃ c : G → ResidueField Λ, IsContinuousCocycle₂ χ' c ∧ c ∘ P'.x = b :=
      ⟨_, P'.cc_sum b (by simp [Algebra.smul_def, r0]), by ext; simp [P'.one, Pi.single_apply]⟩
    obtain ⟨x, hx⟩ := exists_cobd_left (A := Λ) (K := K) (S := ∅) (ρ := (1 : MatRep _ Unit (ResidueField Λ))) (h := fun g _ => c (e g))
      ⟨hp, fun _ _ => IsCont.const (1 : ResidueField Λ), fun _ _ => rfl⟩
      ⟨fun a b => by ext; simp [hc.mul, Algebra.smul_def, one'], .pi fun _ => hc.cont.comp (map_continuous e), by simp⟩ fun h hh => by
        have d : IsContinuousCocycle₂ χ fun g => h (e.symm g) () := ⟨e.surjective.forall.2 fun a b => by
          simpa [hh.mul, hε, Algebra.smul_def, one, one'] using (eps_dot hp ((1 : MatRep K.toSubgroup Unit _).res inf_le_right) a 1 (h (e.symm b))).symm,
          (hh.cont.apply ()).comp (map_continuous e.symm)⟩
        have s := (pair_eq e _ _).trans (hB _ _ _ hc d).2
        simp only [e.symm_apply_apply] at s
        refine s.trans (Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => ?_))
        simp only [← smul_mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left (by simpa [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm] using congrFun hb j) _
    exact b0 (funext fun i => by simpa using (congrFun₂ hx (e.symm (P'.x i)) ()).symm)
  obtain ⟨E, cE, hE⟩ : ∃ E : k → G → Λ, (∀ l, IsContinuousCocycle₂ χ' (E l)) ∧ ∀ i g, ∑ l, B i l * E l g = P'.proj t' i g := by
    have c : IsContinuousCocycle₂ χ' fun g i => P'.proj t' i g := ⟨fun a b => funext fun i => (P'.cc_proj t' i).mul a b, .pi fun i => (P'.cc_proj t' i).cont⟩
    refine ⟨_, fun l => (c.map B⁻¹.mulVecLin).map (.proj l), fun i g => ?_⟩
    change (B *ᵥ B⁻¹ *ᵥ fun i => P'.proj t' i g) i = _; simp [unit]
  refine ⟨E, cE, fun F _ _ ⟨g₀, ne⟩ c hc g g1 => ?_⟩
  have cP (l) : IsContinuousCocycle₂ χ fun g => algebraMap Λ F (P.proj t l g) := (P.cc_proj t l).map (Algebra.linearMap Λ F)
  have key {c : G → F} (hc : IsContinuousCocycle₂ χ' c) (g) : ∑ l, E l g • inv Λ (cup e c fun g => algebraMap Λ F (P.proj t l g)) =
      (P.r ⬝ᵥ t * P'.r ⬝ᵥ t') • c g - (∑ l, E l g * P.r l) • ∑ i, (B i ⬝ᵥ t) • c (P'.x i) := by
    have a (i l) : ∑ j, B i j * P.proj t l (P.x j) = B i l * P.r ⬝ᵥ t - B i ⬝ᵥ t * P.r l := by
      simp [DemushkinPresentation.proj, P.one, mul_sub, Pi.single_apply, ← mul_assoc, ← Finset.sum_mul, dotProduct]
    have b (i) : ∑ l, E l g * (B i l * P.r ⬝ᵥ t - B i ⬝ᵥ t * P.r l) = P.r ⬝ᵥ t * P'.proj t' i g - (∑ l, E l g * P.r l) * B i ⬝ᵥ t := by
      rw [← hE, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    conv_lhs => simp only [(hB F _ _ hc (cP _)).2, mul_comm (c _), ← Algebra.smul_def, smul_smul, ← Finset.sum_smul, a, Finset.smul_sum]
    rw [Finset.sum_comm]; simp only [← Finset.sum_smul, b]
    simp only [DemushkinPresentation.proj, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, (P'.sol hc).1, ← (P'.sol hc).2, smul_zero, sub_zero]
  have z (l) : inv Λ (cup e (fun g => algebraMap Λ F (χ' g - 1)) fun g => algebraMap Λ F (P.proj t l g)) = 0 :=
    inv_cobd hp ((cP l).cont.comp (map_continuous e)) fun a b => by simp [cup, (P.cc_proj t l).mul, hε, Algebra.smul_def]; ring
  have cb := key (c := fun g => algebraMap Λ F (χ' g - 1)) ⟨fun a b => by simp [Algebra.smul_def]; ring, (cont.sub (.const 1)).map (Algebra.linearMap Λ F)⟩
  simp only [z, smul_zero, Finset.sum_const_zero] at cb
  have n := cb g
  rw [map_sub _ (χ' g), g1, map_one, sub_self, smul_zero, zero_sub, zero_eq_neg, Algebra.smul_def, mul_eq_zero] at n
  rw [key hc, sub_eq_self, Algebra.smul_def, n.resolve_right fun z => ne ?_, zero_mul]
  have n := cb g₀; rwa [z, smul_zero, sub_zero, Algebra.smul_def, ← map_mul, eq_comm] at n
end ArtinSoluble.C.FamDual

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.InverseTranspose
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ}

theorem scalarMatrix_mul_comm₄ {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin n) A) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  have e : (RamanujanSelberg.blockScalarDiagonal (n := n) n z).val = (z : A) • (1 : Matrix (Fin n) (Fin n) A) := by
    show Matrix.diagonal _ = _
    rw [Matrix.smul_one_eq_diagonal]
    exact congrArg _ (funext fun a => if_pos a.isLt)
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, e, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem hecke_top {ψ : RamanujanSelberg.G F n → ℂ} (hK : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g)
    (z : (v.adicCompletion F)ˣ) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal n z) ψ g = ψ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n z)) := by
  set t : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal n z
  have h1 : MulAction.orbit (RamanujanSelberg.KO v n) (t : _ ⧸ RamanujanSelberg.KO v n) = {(t : _ ⧸ RamanujanSelberg.KO v n)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨k, rfl⟩
    show ((k.1 * t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n) = _
    rw [← scalarMatrix_mul_comm₄, QuotientGroup.eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem k.2
  rw [RamanujanSelberg.hecke, h1, finsum_mem_singleton]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) t
  rw [hk, map_mul, ← mul_assoc, hK _ k.2]

def thQ (v : RamanujanSelberg.Pl F) (n : ℕ) : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n →
    GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n :=
  Quotient.map' th fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact invTranspose_mem_maximalCompact h

theorem invTransposeQuot_mk (g : GL (Fin n) (v.adicCompletion F)) : thQ v n g = (th g : _ ⧸ RamanujanSelberg.KO v n) := rfl

theorem invTransposeQuot_invTransposeQuot (x : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) : thQ v n (thQ v n x) = x := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [invTransposeQuot_mk, invTransposeQuot_mk, th_th]

theorem invTransposeQuot_mem_orbit {t : GL (Fin n) (v.adicCompletion F)} {x} (h : x ∈ MulAction.orbit (RamanujanSelberg.KO v n) (t : _ ⧸ RamanujanSelberg.KO v n)) :
    thQ v n x ∈ MulAction.orbit (RamanujanSelberg.KO v n) (th t : _ ⧸ RamanujanSelberg.KO v n) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨⟨th k.1, invTranspose_mem_maximalCompact k.2⟩, ?_⟩
  show _ = thQ v n ((k.1 * t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n)
  rw [invTransposeQuot_mk, map_mul]
  rfl

theorem hecke_th {ψ : RamanujanSelberg.G F n → ℂ} (hK : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g)
    (t : GL (Fin n) (v.adicCompletion F)) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v t (du ψ) g = RamanujanSelberg.hecke v (th t) ψ (th g) := by
  refine finsum_mem_eq_of_bijOn (thQ v n) ⟨fun x h => invTransposeQuot_mem_orbit h, fun x _ y _ e => ?_, fun y h => ?_⟩ fun x _ => ?_
  · rw [← invTransposeQuot_invTransposeQuot x, e, invTransposeQuot_invTransposeQuot]
  · exact ⟨thQ v n y, by simpa [th_th] using invTransposeQuot_mem_orbit h, invTransposeQuot_invTransposeQuot y⟩
  · rw [dualForm_apply, map_mul, th_jFin]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) (th x.out)
    have e : thQ v n x = (th x.out : _ ⧸ RamanujanSelberg.KO v n) := by rw [← invTransposeQuot_mk, QuotientGroup.out_eq']
    rw [e, hk, map_mul, ← mul_assoc, hK _ k.2]

theorem hecke_mul {ψ : RamanujanSelberg.G F n → ℂ} (hK : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g)
    (z : (v.adicCompletion F)ˣ) (t : GL (Fin n) (v.adicCompletion F)) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal n z * t) ψ g = RamanujanSelberg.hecke v t ψ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n z)) := by
  set c : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal n z
  refine finsum_mem_eq_of_bijOn (fun x => c⁻¹ • x) ⟨?_, fun x _ y _ e => MulAction.injective c⁻¹ e, ?_⟩ fun x _ => ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    show ((k.1 * t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n) = ((c⁻¹ * (k.1 * (c * t)) : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n)
    rw [← mul_assoc k.1 c, ← scalarMatrix_mul_comm₄ z k.1, mul_assoc c, inv_mul_cancel_left]
  · rintro _ ⟨k, rfl⟩
    refine ⟨(k.1 * (c * t) : GL (Fin n) (v.adicCompletion F)), ⟨k, rfl⟩, ?_⟩
    show ((c⁻¹ * (k.1 * (c * t)) : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n) = ((k.1 * t : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n)
    rw [← mul_assoc k.1 c, ← scalarMatrix_mul_comm₄ z k.1, mul_assoc c, inv_mul_cancel_left]
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) (c⁻¹ * x.out)
    have e : c⁻¹ • x = ((c⁻¹ * x.out : GL (Fin n) (v.adicCompletion F)) : _ ⧸ RamanujanSelberg.KO v n) := by
      conv_lhs => rw [← QuotientGroup.out_eq' x]
      rfl
    show _ = ψ (g * RamanujanSelberg.finitePlaceEmbedding v c * RamanujanSelberg.finitePlaceEmbedding v (c⁻¹ • x).out)
    rw [e, hk, mul_assoc g, ← map_mul, ← mul_assoc c, mul_inv_cancel_left, map_mul, ← mul_assoc, hK _ k.2]

theorem esymm_top (a : Multiset ℂ) : a.esymm (Multiset.card a) = a.prod := by
  induction a using Multiset.induction_on with
  | empty => simp [Multiset.esymm]
  | cons x a ih => simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_eq_empty] at ih ⊢

theorem satake_dualForm {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v (du φ) (a.map (·⁻¹)) := by
  obtain ⟨hc, hK, hT⟩ := h
  refine ⟨by rw [Multiset.card_map, hc], fun k hk g => by rw [dualForm_apply, dualForm_apply, map_mul, th_jFin, hK _ (invTranspose_mem_maximalCompact hk)],
    fun ϖ hϖ i hi g => ?_⟩
  by_cases h0 : φ = 0
  · subst h0
    simp [RamanujanSelberg.hecke, dualForm_apply]
  have hz : ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) = a.prod * φ g := fun g => by
    rw [← hecke_top hK, hT ϖ hϖ n le_rfl g, Nat.sub_self, mul_zero, pow_zero, one_mul]
    congr 1
    exact (congrArg a.esymm hc.symm).trans (esymm_top a)
  have hp : a.prod ≠ 0 := fun e => h0 <| funext fun g => by
    have := hz (g * (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ))⁻¹)
    rwa [inv_mul_cancel_right, e, zero_mul] at this
  have hzi : ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹)) = a.prod⁻¹ * φ g := fun g => by
    have := hz (g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹))
    rw [mul_assoc, ← map_mul, show RamanujanSelberg.blockScalarDiagonal (n := n) n ϖ⁻¹ * RamanujanSelberg.blockScalarDiagonal n ϖ = 1 from Units.ext (by
      show Matrix.diagonal _ * Matrix.diagonal _ = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F))
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext c; simp [c.isLt]), map_one, mul_one] at this
    rw [this, inv_mul_cancel_left₀ hp]
  have h2 := hT ϖ hϖ (n - i) (Nat.sub_le _ _) (th g * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹))
  rw [Nat.sub_sub_self hi, hzi, mul_comm (n - i) i] at h2
  rw [hecke_th hK, inverseTranspose_dia_mul hi]
  refine Eq.trans ?_ (h2.trans ?_)
  · exact hecke_mul hK ϖ⁻¹ _ _
  · have e := NormFunctor.EsymmOfInverses.esymm_inv a (fun e => hp (Multiset.prod_eq_zero e)) i (hc ▸ hi)
    rw [hc] at e
    rw [dualForm_apply, ← mul_assoc, mul_assoc _ _ a.prod⁻¹, ← e, mul_inv_cancel_right₀ hp]

theorem good_dualForm : Good (n := n) (th : RamanujanSelberg.G F n →* RamanujanSelberg.G F n) 1 (Equiv.refl _) fun _ a => a.map (·⁻¹) where
  cusp _ h := isCuspForm_dualForm h
  sat _ := Eventually.of_forall fun _ _ h => satake_dualForm h
  surj g := ⟨th g, th_th g⟩
  ne _ := one_ne_zero

theorem complexCharacter_inv₂ (k : ℤ) (u z : ℂ) : AutomorphicRepresentationsGL.chC k u z⁻¹ = AutomorphicRepresentationsGL.chC (-k) (-u) z := by
  unfold AutomorphicRepresentationsGL.chC
  have h1 : ((‖z‖ : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (norm_nonneg z)]; exact Real.pi_ne_zero.symm
  rw [norm_inv, Complex.ofReal_inv, ← inv_div_inv, inv_inv, inv_inv, ← inv_div z, _root_.inv_zpow', Complex.inv_cpow _ _ h1,
    ← Complex.cpow_neg, mul_neg]

theorem th_jInf (w : InfinitePlace F) (e : w.Completion ≃+* ℂ) (x : GL (Fin n) ℂ) :
    th (RamanujanSelberg.infinitePlaceEmbedding w e x) = RamanujanSelberg.infinitePlaceEmbedding w e (th x) := th_emb _ _

def dX (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Classical.choose (AutomorphicRepresentationsGL.Loc.star_exp X)

theorem infinite_transfer_invTranspose (a : Fin n → ℤ × ℂ) :
    InfMv (th : GL (Fin n) ℂ →* GL (Fin n) ℂ) dX (fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)
      (fun i => AutomorphicRepresentationsGL.chC (-(a i.rev).1) (-(a i.rev).2)) where
  ku _ h := AutomorphicRepresentationsGL.Loc.starGL_mem_unitaryMaximalCompact h
  exp X t := Classical.choose_spec (AutomorphicRepresentationsGL.Loc.star_exp X) t
  inv := th_th
  principalSeriesCompMemSpan f hf := Submodule.subset_span (AutomorphicRepresentationsGL.Loc.mem_prin_congr (fun i x hx => by simp [complexCharacter_inv₂]) (AutomorphicRepresentationsGL.Loc.comp_starGL_mem_prin hf))

end ArtinGaloisProofs.F8B_tw

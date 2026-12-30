import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.LocalScalars
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.NormRelations
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Multivectors
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂ twist
open Blk (H twist Off Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {V : Values B W}
  {S S₁ T T₁ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] {Λ Λ₁ C A I : Type} [Fintype I] {a : 𝔾 p}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₁] [IsLocalRing Λ₁] [IsNoetherianRing Λ₁] [PComplete p Λ₁] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₁) Λ₁]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {𝔏 𝔏₁ : Locals p} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {ν₁ : Ch L₁}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}
  {ν : Ch L}

theorem fits_edge : EdgeOf (edge B L S) (localToClassGroup B L S) := by
  have inert (v : B.PrimesAboveP L) (u : v.Kˣ) (h : ‖u.1‖ = 1) : (B.loc L v.emb (art _ u)).1 ∈ (B.place v.emb).I :=
    B.dec_mem_I.2 (hasDeg_artinMap (by rw [h, one_pow, pow_zero]))
  have mem (v : B.PrimesAboveP L) (u : v.Kˣ) (h : ‖u.1‖ = 1) : localToClassGroup B L S v u ∈ (edge B L S).D :=
    Subgroup.mem_iSup_of_mem (B.place v.emb) (Subgroup.mem_iSup_of_mem ((B.isReps L).mem v) ⟨_, inert v u h, rfl⟩)
  refine ⟨fun v => ⟨B.sign v.emb, fun u h => ?_⟩, le_antisymm ?_ ((Subgroup.closure_le _).2 fun _ ⟨v, u, h, e⟩ => e ▸ mem v u h)⟩
  · replace h : ‖u.1‖ = 1 := by
      simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := u.1.1) (y := -1) (lt_max_of_lt_right (by simpa [sub_eq_add_neg] using h))
    have := ((ClassFieldTheory₃.Model.val_eq (cyclotomicCharacter_artinMap u)).2 0).1 (by rw [ClassFieldTheory₃.norm_norm, h, one_pow, pow_zero])
    refine ⟨mem v u h, ?_⟩
    rw [B.edge_ℓ, B.comp_apply, Base.HasEll.ellOn_apply, toAdd_ofAdd, B.ell_inertia (inert v u h), B.coe_loc, B.eps_dec, cyclotomicCharacter_artinMap, this]
    simp [Units.smul_def]
  refine iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨v, g, hg, rfl⟩ := (B.isReps L).surj w hw
  replace hx := Place.mem_I_smul.1 hx
  obtain ⟨s, hs⟩ := B.mem_D.1 (Place.I_le_D _ hx)
  lift g to L.toSubgroup using hg
  obtain ⟨s, rfl, d⟩ := (Blk.exists_weil_iff s 0).2 (B.dec_mem_I.1 (hs ▸ hx))
  have : gal s ∈ v.K.fixingSubgroup := by rw [B.fixingSubgroup_fld]; exact show B.dec _ (gal s) ∈ L.toSubgroup from hs ▸ (g⁻¹ * x * g).2
  lift s to weil v.K using this
  refine Subgroup.subset_closure ⟨v, recip s, (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := v.K)).ne').1
    ((Blk.norm_recip s).trans (by simp [d])), (Blk.onUnits_recip _ s).trans ?_⟩
  simp [show B.loc L v.emb (Blk.weilToGalois s) = g⁻¹ * x * g from Subtype.ext hs]

variable (C) in
include C in
theorem MultivectorRatioHypotheses.base_apply (v i u) : (base W ν η v i u : A) =
    η v i u * algebraMap ℂ_[p] A (B.comp v.emb ν u) * algebraMap (PadicAlgCl p) A (algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] u.1)) ^ W.top := by
  have e : ⇑(Blk.cp p A) = ⇑(algebraMap ℂ_[p] A) := UniformSpace.Completion.ext (Blk.isHom_scalarMap p A).cont (continuous_algebraMap _ _) fun a => by
    rw [Blk.cp_coe_eq_algebraMap, IsScalarTower.algebraMap_apply ℂ_[p] C A, IsScalarTower.algebraMap_apply (PadicAlgCl p) C A, IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C]; rfl
  let f : (v.Kˣ →ₜ* Aˣ) →* A := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
  change f (_ * _ * _) = _
  rw [f.map_mul, f.map_pow, map_prod, Algebra.norm_eq_prod_embeddings, map_prod, ← e]; rfl

theorem Link.conj_blk {v w s i i'} (l : Link a v w s) (hL : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup)
    (h : Conj s (ofChar (η v i')) (ofChar (η₁ w i))) {χ : Chars (Cl L.toSubgroup S) C} {χ₁ : Chars (Cl L₁.toSubgroup S₁) C}
    (res : ∀ g : L₁.toSubgroup, whole ν χ ⟨_, hL g g.2⟩ = whole ν₁ χ₁ g) :
    Conj s (ofChar (blk (base W ν η) (localToClassGroup B L S) χ v i')) (ofChar (blk (base W ν₁ η₁) (localToClassGroup B L₁ S₁) χ₁ w i)) := by
  obtain ⟨l, hl, e⟩ := l
  lift l to L.toSubgroup using hl
  refine ⟨h.conj_mem, fun x => Matrix.ext fun _ _ => ?_⟩
  have r := congrArg (algebraMap C A) (res (B.loc L₁ w.emb (Blk.weilToGalois x)))
  rw [show (⟨_, hL _ (B.loc L₁ w.emb (Blk.weilToGalois x)).2⟩ : L.toSubgroup) = l⁻¹ * B.loc L v.emb (Blk.weilToGalois ⟨_, h.conj_mem x⟩) * l from Subtype.ext (by
    change a * (w.emb⁻¹ * B.dec₀ (gal x.1) * w.emb) * a⁻¹ = l.1⁻¹ * (v.emb⁻¹ * B.dec₀ (gal (s⁻¹ * x.1 * s)) * v.emb) * l
    generalize x.1 = y
    simp [e, mul_assoc])] at r
  simp only [whole, map_mul, map_inv, inv_mul_cancel_comm, ← IsScalarTower.algebraMap_apply ℂ_[p] C A] at r
  have n : Algebra.norm ℚ_[p] (recip ⟨_, h.conj_mem x⟩).1 = Algebra.norm ℚ_[p] (recip x).1 := by simp [Blk.algNorm_recip]
  simp only [Blk.ofChar_apply, blk, Blk.twist_apply, MultivectorRatioHypotheses.base_apply C, n, ContinuousMonoidHom.comp_toFun, localToClassGroup, Base.comp, Blk.onUnits_recip]
  rw [show (η v i' (recip ⟨_, h.conj_mem x⟩) : A) = η₁ w i (recip x) from congrFun₂ (h.eq x) () (), mul_right_comm _ (_ ^ _), mul_assoc (η₁ w i _ : A), r]; ring

namespace Multivector
variable (Z : Multivector C V 𝔏 X ν ι η) (hS : Wide B X.S₀ ν S)

include Z in
theorem base_ne (v) : Pairwise fun i j => ∃ u, IsUnit ((base W ν η v i u : A) - base W ν η v j u) := fun i j n => (Z.distinct v n).imp fun u h => by
  simp only [base, ContinuousMonoidHom.mul_apply, Units.val_mul, ← sub_mul]; exact (h.mul (Units.isUnit _)).mul (Units.isUnit _)

include Z hS

theorem base_wt (v i) (σ : Emb p v.K) : wt (base W ν η v i) σ = (W.top : ℤ) := by
  classical
  let _ : NormedAlgebra ℚ_[p] A := .restrictScalars ℚ_[p] (PadicAlgCl p) A
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) A := .of_algebraMap_eq' rfl
  obtain ⟨n, n0, e⟩ := (Z.hasΘ S hS).1.fix.fin.exists_pow_eq_one
  have fin : IsOfFinOrder (Blk.push (Blk.cp p A) (Blk.isHom_scalarMap p A).cont (B.comp v.emb ν)) := isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0,
    ContinuousMonoidHom.ext fun u => Units.ext (by simpa [B.comp_apply] using congrArg (fun χ : Ch L => Blk.cp p A (χ (B.loc L v.emb (art _ u)))) e)⟩
  have em (τ : Emb p v.K) : wt (Blk.emb A τ) σ = _ := wt_char τ σ
  rw [base, wt_mul, wt_mul, wt_pow, wt_prod, wt_of_finOrder _ fin, wt_of_smooth (by simpa only [map_one] using (Z.smooth v i).eventually_eq 1 : ∀ᶠ u in 𝓝 1, η v i u = 1)]
  simp [em]

theorem isMult (prim : HasPrim V X ν S) : IsMult (edge B L S) (localToClassGroup B L S)
    (fun χ => Z.z S χ _ (ePos (fun v : B.PrimesAboveP L => 𝔏.Fr v.K) true (blk (base W ν η) (localToClassGroup B L S) χ))) ((edge B L S).val ι (V.Θ X ν S true)) := by
  obtain ⟨T, _, le, pr⟩ := prim
  obtain ⟨s, c, H⟩ := Z.boundary (hS.mono le) pr
  refine (isMult_ePos (by linarith [B.seven_le]) fits_edge (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) true (fun v i σ => ⟨_, Z.base_wt hS v i σ⟩) (fun χ => Z.z S χ _)
    fun χ => (Z.analytic S hS).alt χ _).trans (.of_near (s := fun χ => s true fun v => χ.comp (localToClassGroup B L S v)) (fun χ ψ h => c _ _ _ fun v u n => ?_)
      ((H S le hS).2.mono fun χ e => (e.2 true).trans (by simp)))
  simp [h _ (fits_edge.mem n)]

end Multivector
end ArtinSoluble.L.Multivectors

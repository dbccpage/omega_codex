import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Sh
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function CentralScalarChains
variable {p N M : ℕ} [Fact p.Prime]

namespace CentralScalarChains
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {T : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {z : (Af K)ˣ}
  {B : Blk N M K}

theorem sum_val : ∑ i : Fin N, i.1 = N.choose 2 := by rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]
theorem sum_rev : ∑ i : Fin N, i.rev.1 = N.choose 2 := (Equiv.sum_comp Fin.revPerm Fin.val).trans sum_val

theorem wt_const_eq_inv_prod_mul_eps_pow : X.wt T δ (fun _ => z) = ((∏ i, δ i (part T z)) * eps p .univ R (part T z) ^ N.choose 2)⁻¹ := by
  have (z : (Af K)ˣ) : eps p .univ R z = eps p X.P R z * eps p X.Pᶜ R z := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  simp only [Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, Pi.evalMonoidHom_apply,
    Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_val, sum_rev, this, mul_pow, mul_assoc]

theorem isTri_ctr (z) : X.IsTri (ctr N X z) fun _ => z := fun _ _ _ => rfl

theorem ind_off {H : Type} [Group H] {𝔅 : Set (GA K N × H × R)} (m : (sca N z, 1, 1) ∈ 𝔅) {V} (f : indSub 𝔅 V) : indRho 𝔅 V (sca N z) f = f :=
  Subtype.ext (funext fun a => (ind_rho (scalar_comm₂ z) m f a).trans (by simp))

theorem ps_rho_ctr_eq_smul (e : part T z = z) (f) : (ps X T δ).ρ (ctr N X z) f = ((∏ i, δ i z) * eps p .univ R z ^ N.choose 2).1 • f :=
  Subtype.ext <| funext <| ind_rho (𝔅 := psRel X T δ) (g := ()) (ctr_mul_comm z) ⟨fun _ => z, by simpa only [part_ctr_eq_ctr_part, e] using isTri_ctr z, by rw [wt_const_eq_inv_prod_mul_eps_pow, e]; rfl⟩ f

theorem mem_grp_par_of_central_character (fin : B.V.Finite) (le : B.V ⊆ T) {δ' : Fin M → (Af K)ˣ →* Rˣ} (d : ∀ v ∈ B.V, ∀ i a, δ' i (part {v} a) = δ (B.idx v i) (part {v} a))
    (e : part T z = z) {π t I} {ψ χ : (Af K)ˣ →* Rˣ} (m : part B.V z ∈ grp X π t I (ψ * ∏ i, δ' i)) (k : χ z = ψ (part B.V z) * ∏ i, δ i z) :
    z ∈ grp X ((onComplexes (par X T δ B)).obj π) t I χ := by
  have ev {N} (v z) : (evG v (ctr N X z)).val = .diagonal fun _ => Par.nv X v z := Matrix.ext fun i j => Par.ev_nat i j
  obtain ⟨u, tr⟩ : ∃ u, B.IsTri X (ctr N X z) (ctr M X (part B.V z)) u := ⟨fun i => part {v | ¬ B.Has v i} z, Par.isTri_iff.2 fun v => by
    simp only [ev, Par.bl, Par.dl, Par.localValue_part, Matrix.submatrix_diagonal _ _ (Par.idx_mono B v).injective]
    exact ⟨Matrix.blockTriangular_diagonal _, by split_ifs <;> rfl, by simp⟩⟩
  have w := Par.wt_block X fin le d tr (isTri_ctr _) (isTri_ctr _)
  simp only [wt_const_eq_inv_prod_mul_eps_pow, e, part_part, Set.inter_self, mul_inv_eq_iff_eq_mul] at w
  obtain ⟨c, ec, a⟩ := m
  have := a.ind (𝔅 := parRel X T δ B) (c' := ((X.wt T δ u)⁻¹ * Par.nu R X B (ctr M X (part B.V z))).1) (ctr_mul_comm (X := X) z)
    ⟨u, by simpa only [part_ctr_eq_ctr_part, e], by rw [Par.nu_eq X fin, finprod_mem_eq_finite_toFinset_prod _ fin]⟩
  refine ⟨c / (∏ i, δ' i (part B.V z)) * ∏ i, δ i z, ?_, ?_⟩
  · simp only [map_mul, map_div, ec, k, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, mul_div_cancel_right]
  · rw [← Units.val_mul, w] at this
    convert this using 2
    exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv, ofMul_div]; abel)

end CentralScalarChains

namespace Num
variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev}

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {y : Datum N Λ S} (ok : y.st.Ok) {t : ℕ} {I : Ideal Λ} {Ω Ω' ψ : S.H →* Λˣ}

variable {D} in
theorem WildCentre.congr {τ : Tower N D.K (TruncatedStageRing Λ)} (h : D.WildCentre τ t I Ω) (e : Ω'.comp (D.toH S) = Ω.comp (D.toH S)) : D.WildCentre τ t I Ω' :=
  ⟨h.off, by simpa only [MonoidHom.comp_assoc, e] using h.mem⟩

include ok

theorem chrs_part_eq_atSt {v} (w : v ∈ wild p D.K) (i k z) : D.stageCharacter₂ y.st i k (part {v} z) = atSt (y.δ k) i.1 (D.toH S (part {v} z)) :=
  .trans (by rw [part_part, Set.inter_eq_right.2 (by simpa)]) (D.stageCharacter_part_wild ok i k (part {v} z))

theorem centre_ord : D.WildCentre (D.ordWild y.st) t I (∏ k, y.δ k) where
  off i z e := one_ind (b := fun _ => id) <| ind_off (𝔅 := psRel _ _ _) ⟨1, by simp [part_scalar₂, e, Side.IsTri], by simp⟩
  mem i v w z := ⟨∏ k, D.stageCharacter₂ y.st i k (part {v} z), by simp [D.chrs_part_eq_atSt ok w], .strict (one_ind (ps_rho_ctr_eq_smul (by rw [part_part, Set.inter_eq_right.2 (by simpa)])))⟩

theorem centre_blk {B : Blk N M D.K} (le : B.V ⊆ wild p _) (o : Fin M → Fin N) (ho : ∀ v ∈ B.V, ∀ k, B.idx v k = o k) {π : Tower M D.K (TruncatedStageRing Λ)}
    (off : ∀ z, ψ (D.toH S (part B.V z)) = ψ (D.toH S z))
    (h : ∀ i, ∀ v ∈ B.V, ∀ z, part {v} z ∈ grp D.X (π i) t (I.map (algebraMap _ _)) ((atSt (ψ * ∏ k, y.δ (o k)) i.1).comp (D.toH S))) :
    D.WildCentre ((D.blkWild y.st B).obj π) t I (ψ * ∏ k, y.δ k) where
  off i z e _ := ind_off (𝔅 := parRel _ _ _ _) ⟨1, by simpa [part_scalar₂, e] using Par.tri_one, by simp⟩
  mem i v w z := by
    refine mem_grp_par_of_central_character ((D.isLev S 0).finite.subset (le.trans (D.isLev S 0).wild)) le (δ' := fun k => (atSt (y.δ (o k)) i.1).comp (D.toH S)) (ψ := (atSt ψ i.1).comp (D.toH S))
      (fun v m k a => by rw [ho v m, D.chrs_part_eq_atSt ok (le m)]; rfl) (by rw [part_part, Set.inter_eq_right.2 (by simpa)]) ?_ (by simp [D.chrs_part_eq_atSt ok w, off])
    by_cases m : v ∈ B.V
    · rw [part_part, Set.inter_eq_right.2 (by simpa)]
      convert h i v m z using 2
      ext1; simp
    · simp [part_part, Set.inter_singleton_eq_empty.2 m]

end ArtinAllFields.EF.Sh.Num

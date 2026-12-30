import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.Corestriction
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.PlaceAction

set_option autoImplicit false
open scoped Matrix Pointwise

noncomputable section
namespace ArtinGaloisProofs.CorestrictionAverage
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
open ArtinGalois.Data (PlaceOfAlgebraicClosure ccOf DecompositionGroupAt₂ IsSamePlace LieOverSamePlace IsContinuousOneCocycle Coh)

lemma cocycle_map_one {l d : ℕ} {ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)} {D : Subgroup AbsGaloisRat} {c : AbsGaloisRat → Fin d → ZMod l}
    (h1 : ρ 1 = 1) (hc : ∀ a ∈ D, ∀ b ∈ D, c (a * b) = c a + ρ a *ᵥ c b) : c 1 = 0 := by
  have := hc 1 D.one_mem 1 D.one_mem
  rw [mul_one, h1, Matrix.one_mulVec] at this
  simpa using this

lemma cocycle_conj_of_map_eq_one {l d : ℕ} {ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)} {D : Subgroup AbsGaloisRat} {c : AbsGaloisRat → Fin d → ZMod l}
    (hρ : ∀ a ∈ D, ∀ b ∈ D, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)
    (hc : ∀ a ∈ D, ∀ b ∈ D, c (a * b) = c a + ρ a *ᵥ c b)
    {x u : AbsGaloisRat} (hx : x ∈ D) (hu : u ∈ D) (hu1 : ρ u = 1) : c (x * u * x⁻¹) = ρ x *ᵥ c u := by
  have hi := D.inv_mem hx
  have e1 := hc (x * u) (D.mul_mem hx hu) x⁻¹ hi
  have e2 := hc x hx u hu
  have e3 := hc x hx x⁻¹ hi
  rw [mul_inv_cancel, cocycle_map_one h1 hc] at e3
  rw [e1, e2, hρ x hx u hu, hu1, mul_one]
  calc c x + ρ x *ᵥ c u + ρ x *ᵥ c x⁻¹ = ρ x *ᵥ c u + (c x + ρ x *ᵥ c x⁻¹) := by abel
    _ = ρ x *ᵥ c u := by rw [← e3, add_zero]

lemma conj_set_eq (W : Subgroup AbsGaloisRat) (s : AbsGaloisRat) :
    ((W.comap (MulAut.conj s).toMonoidHom : Subgroup AbsGaloisRat) : Set AbsGaloisRat) = {x : AbsGaloisRat | s * x * s⁻¹ ∈ W} := by
  ext x; simp [MulAut.conj_apply]

lemma conj_sub_open {W : Subgroup AbsGaloisRat} (hW : IsOpen (W : Set AbsGaloisRat)) (s : AbsGaloisRat) :
    IsOpen ((W.comap (MulAut.conj s).toMonoidHom : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
  rw [conj_set_eq]; exact conj_open hW s

section red
variable {l d : ℕ} [Fact l.Prime] (F : Fld) (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
  (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) (N : Subgroup AbsGaloisRat) (hNH : N ≤ Gal F)
  (hNn : ∀ h ∈ Gal F, ∀ x ∈ N, h * x * h⁻¹ ∈ N) (hN1 : ∀ x ∈ N, ρ x = 1)
  [Fintype (Gal F ⧸ N.subgroupOf (Gal F))]
include hρ hNH hNn hN1

theorem isContinuousOneCocycle_corestriction (hNo : IsOpen (N : Set AbsGaloisRat)) (y : AbsGaloisRat → Fin d → ZMod l)
    (hy : ∀ a ∈ N, ∀ b ∈ N, y (a * b) = y a + y b)
    (W : Subgroup AbsGaloisRat) (hW : IsOpen (W : Set AbsGaloisRat)) (hy0 : ∀ h ∈ N, h ∈ W → y h = 0) :
    IsContinuousOneCocycle ρ (Gal F) (cor ρ (Gal F) N y) := by
  refine ⟨corestriction_cocycle ρ (Gal F) N hρ hN1 hNH y hy, ?_⟩
  let U : Subgroup AbsGaloisRat := N ⊓ ⨅ q : Gal F ⧸ N.subgroupOf (Gal F),
    W.comap (MulAut.conj ((q.out : Gal F) : AbsGaloisRat)⁻¹).toMonoidHom
  have hUo : IsOpen (U : Set AbsGaloisRat) := by
    simp only [U, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hNo.inter (isOpen_iInter_of_finite fun q => conj_sub_open hW _)
  obtain ⟨E, hE, hEU⟩ := open_field U hUo
  refine ⟨E, hE, fun a ha h hh => ?_⟩
  have hhU : h ∈ U := hEU ▸ hh.2
  have hhN : h ∈ N := hhU.1
  have hhW := Subgroup.mem_iInf.1 hhU.2
  rw [corestriction_cocycle ρ (Gal F) N hρ hN1 hNH y hy a ha h hh.1, cor_N ρ (Gal F) N hNn hNH y hhN]
  rw [Finset.sum_eq_zero fun q _ => ?_, Matrix.mulVec_zero, add_zero]
  have h1 := hhW q
  simp only [Subgroup.mem_comap] at h1
  have h2 : ((q.out : Gal F) : AbsGaloisRat)⁻¹ * h * ((q.out : Gal F) : AbsGaloisRat) ∈ N := by
    simpa using hNn _ ((Gal F).inv_mem (q.out).2) h hhN
  rw [hy0 _ h2 h1, Matrix.mulVec_zero]

theorem loc_coh (hn : ((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l) ≠ 0)
    (D : Subgroup AbsGaloisRat) (hDH : D ≤ Gal F) (y cv : AbsGaloisRat → Fin d → ZMod l)
    (hy : ∀ a ∈ N, ∀ b ∈ N, y (a * b) = y a + y b)
    (hcv : ∀ a ∈ D, ∀ b ∈ D, cv (a * b) = cv a + ρ a *ᵥ cv b)
    (hpres : ∀ q : Gal F ⧸ N.subgroupOf (Gal F), ∀ x ∈ N,
      ((q.out : Gal F) : AbsGaloisRat) * x * ((q.out : Gal F) : AbsGaloisRat)⁻¹ ∈ D →
      ρ ((q.out : Gal F) : AbsGaloisRat) *ᵥ y x = ((Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) : ℕ) : ZMod l)⁻¹ •
        cv (((q.out : Gal F) : AbsGaloisRat) * x * ((q.out : Gal F) : AbsGaloisRat)⁻¹)) :
    Coh ρ D (cor ρ (Gal F) N y) cv := by
  have : (N.subgroupOf (Gal F)).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hNn g g.2 n hn⟩
  let f : D →* Gal F ⧸ N.subgroupOf (Gal F) := (QuotientGroup.mk' _).comp (Subgroup.inclusion hDH)
  have e := QuotientGroup.quotientKerEquivRange f
  have : Finite (D ⧸ f.ker) := Finite.of_equiv _ e.toEquiv.symm
  have hdvd : Nat.card (D ⧸ f.ker) ∣ Fintype.card (Gal F ⧸ N.subgroupOf (Gal F)) := by
    rw [Nat.card_congr e.toEquiv, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _
  have hc : ((Nat.card (D ⧸ f.ker) : ℕ) : ZMod l) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hn ((ZMod.natCast_eq_zero_iff _ _).2 (h0.trans hdvd))
  have hloc := cor_loc ρ (Gal F) N hNn hNH D hn y cv hpres
  obtain ⟨m, hm⟩ := avg ρ D f.ker hc (fun g => cor ρ (Gal F) N y g - cv g) (fun a ha b hb => by
      rw [corestriction_cocycle ρ (Gal F) N hρ hN1 hNH y hy a (hDH ha) b (hDH hb), hcv a ha b hb, Matrix.mulVec_sub]
      abel)
    (fun k hk => by
      have hk' : (k : AbsGaloisRat) ∈ N := by
        have := (QuotientGroup.eq_one_iff _).1 hk
        rw [Subgroup.mem_subgroupOf] at this
        exact this
      rw [hloc k k.2 hk', sub_self])
  exact ⟨m, hm⟩

end red

end ArtinGaloisProofs.CorestrictionAverage

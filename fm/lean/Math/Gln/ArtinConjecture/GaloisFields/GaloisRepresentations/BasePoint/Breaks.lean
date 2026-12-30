import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.DecompositionGroups

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8 stepWeights IndRep)
noncomputable section
namespace ArtinGaloisProofs.InducedRepresentationBreaks
open ArtinGaloisProofs.InducedHodgeTateWeightStep

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6}

theorem same_E (d3 : I3 p d1 d2) {P : Ideal Zb} (h : LieOverSamePlace d2.k P d3.v0 ∨ LieOverSamePlace d2.k P d3.v1) :
    LieOverSamePlace d2.E P d3.P := by
  have le : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
  rcases h with h | h
  · exact (samePl_mono le h).trans d3.e0
  · exact (samePl_mono le h).trans d3.e1

theorem ind_gam {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) (γ : Γ p) :
    Ind ((γ : Ql p →+* Ql p).comp j) P := by
  have hd : res j γ ∈ DecompositionGroupAt P := ((ctx p).tr.range P j hj).le ⟨γ, rfl⟩
  have e : (γ : Ql p →+* Ql p).comp j = j.comp (res j γ : Qb →+* Qb) :=
    RingHom.ext fun x => (res_spec' j γ x).symm
  rw [e]
  have h := ind_comp hj (res j γ)
  rwa [show (res j γ)⁻¹ • P = P from inv_mem hd] at h

theorem break_iff_weight_lt (h11 : ArtinGalois.Data.B1_1) (d8 : I8 d7) {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    (hv : LieOverSamePlace d2.k P d3.v0 ∨ LieOverSamePlace d2.k P d3.v1) (i : ℕ) (i0 : 0 < i) (ip : i < p) :
    ArtinGalois.Data.Break (localGaloisSubgroup j d7.kk P) (pullbackToLocalGalois j d8.r0) d4.κ i ↔
      ∃ I : Finset (Fin p), I.card = i ∧ ∀ τ, Ind τ P → ∀ a ∈ I, ∀ b ∉ I,
        d8.w (τ.comp (d8.s a : Qb →+* Qb)) < d8.w (τ.comp (d8.s b : Qb →+* Qb)) := by
  have C := ctx p
  have hP : Over p P := ind_max C hj
  have fk := finiteDimensional_extensionField d7
  have oH := open_loc C d7.kk hj fk
  have e0 := j_on_E d3 hj (same_E d3 hv)
  have conj : ∀ g, g ∈ DecompositionGroupAt P → g ∈ Gal d7.kk → ∀ a, (d8.s a)⁻¹ * g * d8.s a ∈ Gal d7.frakKCompositumM := fun g hd hk a =>
    mem_gal_compositum_of_mem_decomposition d7 (ind_max C (ind_comp hj (d8.s a))) (dec_conj _ hd)
      (mul_mem (mul_mem (inv_mem (d8.cos.1 a)) hk) (d8.cos.1 a))
  have le : ∀ a, localGaloisSubgroup j d7.kk P ≤ localGaloisSubgroup (j.comp (d8.s a : Qb →+* Qb)) d7.frakKCompositumM ((d8.s a)⁻¹ • P) := fun a g hg => by
    refine mem_locR.2 ?_
    rw [res_comp']
    exact ⟨dec_conj _ (mem_locR.1 hg).1, conj _ (mem_locR.1 hg).1 (mem_locR.1 hg).2 a⟩
  have ea : ∀ a, ∀ x ∈ d2.E, (j.comp (d8.s a : Qb →+* Qb)) x = d3.j x := fun a x hx => by
    rw [← e0 x hx]
    exact congrArg j (gal_iff.1 (d8.cos.1 a) x (((le_sup_left.trans le_sup_left).trans le_sup_left : d2.E ≤ d7.kk) hx))
  let χ : Fin p → LocalGaloisMatrixFunction p 1 := fun a => pullbackToLocalGalois (j.comp (d8.s a : Qb →+* Qb)) d8.ψ
  let wt : Fin p → Γ p → ℤ := fun a γ => d8.w (((γ : Ql p →+* Ql p).comp j).comp (d8.s a : Qb →+* Qb))
  have hb : ((p : ℤ) - 1) / 2 = (d3.b : ℤ) := by
    have := d3.hb
    omega
  refine (h11 p p d4.κ (localGaloisSubgroup j d7.kk P) χ (pullbackToLocalGalois j d8.r0) wt d4.pos oH ?_ ?_ ?_ ?_ i i0 ip).trans ?_
  · intro a
    have hq := ind_comp hj (d8.s a)
    obtain ⟨F', -, fd, -, cr, -⟩ := d8.hψ.2.2.2.2 _ (ind_max C hq) _ hq (ea a)
    have o' := open_loc C F' hq fd
    have oI : IsOpen ((localGaloisSubgroup (j.comp (d8.s a : Qb →+* Qb)) F' ((d8.s a)⁻¹ • P) ⊓ localGaloisSubgroup j d7.kk P : Subgroup (Γ p)) : Set (Γ p)) :=
      o'.inter oH
    exact Or.inr ⟨_, inf_le_right, oI, (loc_move C 1 oI inf_le_left fun g _ => by simp [χ]).1 cr⟩
  · intro a γ
    exact ((ht_pos d8 (ind_comp hj (d8.s a)) (ea a)).move oH (le a) fun g _ => rfl).2 γ
  · intro g hg
    have h := mem_locR.1 hg
    change (IndRep d8.s d7.frakKCompositumM d8.ψ (res j g)).val = _
    rw [val_indRep_diag d8.hψ.1 d8.cos h.2 (conj _ h.1 h.2)]
    simp [χ, pullbackToLocalGalois, res_comp']
  · intro γ
    rw [hb]
    exact d8.dist P hP hv _ (ind_gam hj γ)
  · refine exists_congr fun I => and_congr_right fun _ => ⟨fun h τ hτ => ?_, fun h γ => h _ (ind_gam hj γ)⟩
    obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal hP.1 hj hτ
    rw [show τ = (γ : Ql p →+* Ql p).comp j from RingHom.ext fun x => (hγ x).symm]
    exact h γ

theorem least (d8 : I8 d7) {P : Ideal Zb} (hP : Over p P) (hv : LieOverSamePlace d2.k P d3.v0) :
    ∃ a₀, ∀ τ, Ind τ P → ∀ b, b ≠ a₀ →
      d8.w (τ.comp (d8.s a₀ : Qb →+* Qb)) < d8.w (τ.comp (d8.s b : Qb →+* Qb)) := by
  have C := ctx p
  obtain ⟨Pv, oPv, hkk, hw⟩ := d8.small P hP hv
  have := finiteDimensional_extensionField d7
  have := hP.1
  have := oPv.1
  obtain ⟨g, hg, e⟩ := trans_F d7.kk P Pv hkk.symm
  obtain ⟨a, ha⟩ := d8.cos.2.2 g⁻¹ (inv_mem hg)
  refine ⟨a, fun τ hτ b hb => ?_⟩
  have hs : LieOverSamePlace d7.frakKCompositumM ((d8.s a)⁻¹ • P) Pv := by
    have h := same_smul ha Pv
    rw [e, ← mul_smul, inv_mul_cancel_right] at h
    rwa [← e] at h
  have h0 := hw _ _ (ind_comp hτ (d8.s a)) (by simpa [e] using hs)
  have hd := d8.dist P hP (Or.inl hv) τ hτ
  have hn : (stepWeights d3.b d4.κ).Nodup :=
    (Finset.Icc _ _).nodup.map fun x y hxy => mul_right_cancel₀ (Int.ne_of_gt (by exact_mod_cast d4.pos)) hxy
  rw [← hd] at hn
  have ne : d8.w (τ.comp (d8.s b : Qb →+* Qb)) ≠ d8.w (τ.comp (d8.s a : Qb →+* Qb)) := fun h =>
    hb (Multiset.inj_on_of_nodup_map hn b (Finset.mem_univ b) a (Finset.mem_univ a) h)
  have hm : d8.w (τ.comp (d8.s b : Qb →+* Qb)) ∈ stepWeights d3.b d4.κ :=
    hd ▸ Multiset.mem_map_of_mem (fun a => d8.w (τ.comp (d8.s a : Qb →+* Qb))) (Finset.mem_univ b)
  obtain ⟨x, hx, ex⟩ := Multiset.mem_map.1 hm
  have hx' := (Finset.mem_Icc.1 (Finset.mem_def.2 hx)).1
  rw [h0] at ne ⊢
  refine lt_of_le_of_ne ?_ ne.symm
  rw [← ex, ← neg_mul]
  exact mul_le_mul_of_nonneg_right hx' (by positivity)

end ArtinGaloisProofs.InducedRepresentationBreaks

open ArtinGaloisProofs.InducedRepresentationBreaks ArtinGaloisProofs.InducedHodgeTateWeightStep in
theorem ArtinGalois.BNodes.seedSingleBreak_holds : ArtinGalois.BNodes.SeedSingleBreak := by
  unfold ArtinGalois.BNodes.SeedSingleBreak
  intro h11 p _ d1 d2 d3 d4 d5 d6 d7 d8
  have C := ctx p
  refine ⟨fun P hP hv j' hj i => ⟨fun hb => ?_, fun hi => ?_⟩, fun P hP hv j' hj i hb => ?_⟩
  · obtain ⟨I, hc, hI⟩ := (break_iff_weight_lt h11 d8 hj (Or.inl hv) i hb.1 hb.2.1).1 hb
    by_contra hne
    obtain ⟨τ, hτ, a, ha, a', ha', hlt⟩ := d8.large P hP (Or.inl hv) I
      (fun _ => by have := hb.1; omega) (by have := hb.1; omega) (by have := hb.2.1; omega)
    exact lt_asymm hlt (hI τ hτ a ha a' ha')
  · subst hi
    obtain ⟨a₀, h⟩ := least d8 hP hv
    refine (break_iff_weight_lt h11 d8 hj (Or.inl hv) 1 one_pos (Fact.out : p.Prime).one_lt).2
      ⟨{a₀}, Finset.card_singleton a₀, fun τ hτ a ha b hb => ?_⟩
    rw [Finset.mem_singleton] at ha hb
    subst ha
    exact h τ hτ b hb
  · obtain ⟨I, hc, hI⟩ := (break_iff_weight_lt h11 d8 hj (Or.inr hv) i hb.1 hb.2.1).1 hb
    obtain ⟨τ, hτ, a, ha, a', ha', hlt⟩ := d8.large P hP (Or.inr hv) I
      (fun h0 => absurd (h0.symm.trans hv) d3.ne) (by have := hb.1; omega) (by have := hb.2.1; omega)
    exact lt_asymm hlt (hI τ hτ a ha a' ha')

import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.GammaComparison
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

section span
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : Hyps a ε r) {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F)

def Gen : Set (VirtualWeilClass (lf v) × VirtualWeilClass (lf v)) :=
  {p | ∃ (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A X : Fam F), IsCmp r F ρ A X ∧ p = (cls H.ha (A.fin v), cls H.ha (X.fin v))}

def CompanionPairSpan : AddSubgroup (VirtualWeilClass (lf v) × VirtualWeilClass (lf v)) := AddSubgroup.closure (Gen H v)

theorem classTrace_neg {x : LocalCorrespondence.LF} (f : VirtualWeilClass x) : trC (-f) = - trC f := by
  have := classTrace_add f (-f); rw [add_neg_cancel] at this
  have h0 : trC (0 : VirtualWeilClass x) = 0 := by simp [trC]
  rw [h0] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem classInner_twist_eq_of_mem_span {p q : VirtualWeilClass (lf v) × VirtualWeilClass (lf v)} (hp : p ∈ CompanionPairSpan H v) (hq : q ∈ CompanionPairSpan H v) (z : ℂ) :
    ip p.1 (twC H.ha z q.1) = ip p.2 (twC H.ha z q.2) := by
  induction hq using AddSubgroup.closure_induction with
  | mem q hq =>
    induction hp using AddSubgroup.closure_induction with
    | mem p hp =>
      obtain ⟨n, ρ, A, X, h, rfl⟩ := hp
      obtain ⟨n', ρ', A', X', h', rfl⟩ := hq
      exact iso_cmp H h h' v z
    | zero => simp [classInner_zero_left]
    | add p p' _ _ h1 h2 => simp only [Prod.fst_add, Prod.snd_add, classInner_add_left, h1, h2]
    | neg p _ h1 => simp only [Prod.fst_neg, Prod.snd_neg, class_ip_neg_left, h1]
  | zero => simp [twC, classInner_comm _ (0 : VirtualWeilClass (lf v)), classInner_zero_left]
  | add q q' _ _ h1 h2 => simp only [Prod.fst_add, Prod.snd_add, classTwist_add, classInner_add_right, h1, h2]
  | neg q _ h1 => simp only [Prod.fst_neg, Prod.snd_neg, classTwist_neg, classInner_neg_right, h1]

theorem dim_eq_of_mem_span {p : VirtualWeilClass (lf v) × VirtualWeilClass (lf v)} (hp : p ∈ CompanionPairSpan H v) : trC p.1 1 = trC p.2 1 := by
  induction hp using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨n, ρ, A, X, h, rfl⟩ := hp
    simp only [classTrace_class_one, cmp_n h]
  | zero => simp [trC]
  | add p p' _ _ h1 h2 => simp only [Prod.fst_add, Prod.snd_add, classTrace_add, Pi.add_apply, h1, h2]
  | neg p _ h1 => simp only [Prod.fst_neg, Prod.snd_neg, classTrace_neg, Pi.neg_apply, h1]

theorem classDet_eq_of_mem_span {p : VirtualWeilClass (lf v) × VirtualWeilClass (lf v)} (hp : p ∈ CompanionPairSpan H v) (w : (lf v).W) : ClassDet p.1 w = ClassDet p.2 w := by
  induction hp using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨n, ρ, A, X, h, rfl⟩ := hp
    simp only
    rw [← cls_det H.ha H.hR H.sum, ← cls_det H.ha H.hR H.sum, det_cmp H h v w]
  | zero => simp [classDet_zero]
  | add p p' _ _ h1 h2 => simp only [Prod.fst_add, Prod.snd_add, classDet_add, h1, h2]
  | neg p _ h1 => simp only [Prod.fst_neg, Prod.snd_neg, classDet_neg, h1]

theorem support_irreducible_of_mem_span {p : VirtualWeilClass (lf v) × VirtualWeilClass (lf v)} (hp : p ∈ CompanionPairSpan H v) :
    (∀ c, p.1 c ≠ 0 → c ∈ IrreducibleTraces (lf v)) ∧ ∀ c, p.2 c ≠ 0 → c ∈ IrreducibleTraces (lf v) := by
  induction hp using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨n, ρ, A, X, h, rfl⟩ := hp
    exact ⟨fun c hc => by_contra fun h' => hc (cls_out H.ha _ c h'), fun c hc => by_contra fun h' => hc (cls_out H.ha _ c h')⟩
  | zero => simp
  | add p p' _ _ h1 h2 =>
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · by_contra h'
      have e1 : p.1 c = 0 := by_contra fun hh => h' (h1.1 c hh)
      have e2 : p'.1 c = 0 := by_contra fun hh => h' (h2.1 c hh)
      exact hc (by simp [e1, e2])
    · by_contra h'
      have e1 : p.2 c = 0 := by_contra fun hh => h' (h1.2 c hh)
      have e2 : p'.2 c = 0 := by_contra fun hh => h' (h2.2 c hh)
      exact hc (by simp [e1, e2])
  | neg p _ h1 => exact ⟨fun c hc => h1.1 c (by simpa using hc), fun c hc => h1.2 c (by simpa using hc)⟩

theorem eventually_gamma_eq_of_mem_span {p q : VirtualWeilClass (lf v) × VirtualWeilClass (lf v)} (hp : p ∈ CompanionPairSpan H v) (hq : q ∈ CompanionPairSpan H v) (D : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W)
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) (z : ℂ) :
    ∀ᶠ s in cocountable, Gam ε D Φ (VirtualTwistedTensor H.ha z p.1 q.1) s = Gam ε D Φ (VirtualTwistedTensor H.ha z p.2 q.2) s := by
  have hM := epsilonIsMonomial_of H v D Φ hΦ
  induction hq using AddSubgroup.closure_induction with
  | mem q hq =>
    induction hp using AddSubgroup.closure_induction with
    | mem p hp =>
      obtain ⟨n, ρ, A, X, h, rfl⟩ := hp
      obtain ⟨n', ρ', A', X', h', rfl⟩ := hq
      exact gam_cmp H h h' v D Φ hΦ z
    | zero => exact Eventually.of_forall fun s => by simp [class_Pz_zero_left]
    | add p p' _ _ h1 h2 =>
      filter_upwards [h1, h2, Gam_add hM H.lz hΦ (VirtualTwistedTensor H.ha z p.1 q.1) (VirtualTwistedTensor H.ha z p'.1 q.1),
        Gam_add hM H.lz hΦ (VirtualTwistedTensor H.ha z p.2 q.2) (VirtualTwistedTensor H.ha z p'.2 q.2)] with s e1 e2 e3 e4
      simp only [Prod.fst_add, Prod.snd_add, class_Pz_add_left]
      rw [e3, e4, e1, e2]
    | neg p _ h1 =>
      filter_upwards [h1, Gam_neg hM H.lz hΦ (VirtualTwistedTensor H.ha z p.1 q.1), Gam_neg hM H.lz hΦ (VirtualTwistedTensor H.ha z p.2 q.2)]
        with s e1 e2 e3
      simp only [Prod.fst_neg, Prod.snd_neg, class_Pz_neg_left]
      rw [e2, e3, e1]
  | zero => exact Eventually.of_forall fun s => by simp [class_Pz_zero_right]
  | add q q' _ _ h1 h2 =>
    filter_upwards [h1, h2, Gam_add hM H.lz hΦ (VirtualTwistedTensor H.ha z p.1 q.1) (VirtualTwistedTensor H.ha z p.1 q'.1),
      Gam_add hM H.lz hΦ (VirtualTwistedTensor H.ha z p.2 q.2) (VirtualTwistedTensor H.ha z p.2 q'.2)] with s e1 e2 e3 e4
    simp only [Prod.fst_add, Prod.snd_add, class_Pz_add_right]
    rw [e3, e4, e1, e2]
  | neg q _ h1 =>
    filter_upwards [h1, Gam_neg hM H.lz hΦ (VirtualTwistedTensor H.ha z p.1 q.1), Gam_neg hM H.lz hΦ (VirtualTwistedTensor H.ha z p.2 q.2)]
      with s e1 e2 e3
    simp only [Prod.fst_neg, Prod.snd_neg, class_Pz_neg_right]
    rw [e2, e3, e1]

end span
end ArtinGaloisProofs.WeilDeligneLocalComparison

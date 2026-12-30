import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.CharacterStabiliserLemmas

open Filter Topology Function
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP CharacterStabilisers
namespace CorP

theorem prod_eq_one {D X M : Type} [Group D] [MulAction D X] [Fintype X] [CommGroup M] (c : D → X → M) (m : ∀ g h x, c (g * h) x = c g x * c h (g⁻¹ • x))
    (t : ∀ g x, g⁻¹ • x = x → c g x = 1) (g : D) : ∏ x, c g x = 1 := by
  have (x : X) : ∃ k : D, k⁻¹ • x = (Quotient.mk (MulAction.orbitRel D X) x).out := by
    obtain ⟨k, e⟩ := Quotient.mk_out (s := MulAction.orbitRel D X) x
    exact ⟨k⁻¹, by simpa using e⟩
  choose k e using this
  have q (x) : c g x = c (k x) x / c (k (g⁻¹ • x)) (g⁻¹ • x) := by
    rw [eq_div_iff_mul_eq', ← m, ← mul_inv_cancel_left (k x) (g * _), m, t _ ((k x)⁻¹ • x), mul_one]
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul, mul_inv_rev, mul_smul, e, e]
    exact congrArg _ (Quotient.sound ⟨g⁻¹, rfl⟩)
  simp only [q, Finset.prod_div_distrib, div_eq_one]
  exact (Equiv.prod_comp (MulAction.toPerm g⁻¹) fun x => c (k x) x).symm

theorem prod_eq_one' {D E X M : Type} [Group D] [Group E] [MulAction E X] [Fintype X] [CommGroup M] (π : D →* E) (c : D → X → M)
    (m : ∀ g h x, c (g * h) x = c g x * c h ((π g)⁻¹ • x)) (t : ∀ g x, (π g)⁻¹ • x = x → c g x = 1) (g : D) : ∏ x, c g x = 1 :=
  @prod_eq_one D X M _ (MulAction.compHom X π) _ _ c (fun g h x => (m g h x).trans (by rw [← map_inv]; rfl)) (fun g x e => t g x (by rw [← map_inv]; exact e)) g

theorem out_mem {G : Type} [Group G] (U : Subgroup G) (g : G) (x : G ⧸ U) : x.out⁻¹ * g * (g⁻¹ • x).out ∈ U := by
  rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_mk]
  simp

theorem corestriction_apply₃ {G : Cpt} {A : Subgroup G} [A.Normal] (U : Subgroup G) [Fintype (G ⧸ U)] (θ : CircleCharacters A → CircleCharacters A) (y a) :
    trc U θ y a = ∏ x : G ⧸ U, act x.out (θ (act x.out⁻¹ y)) a := by
  rw [trc, finprod_eq_prod_of_fintype, MonoidHom.finsetProd_apply]
end CorP
open CorP

theorem s_cor : St_cor := by
  intro G G' Γ _ γ γ' S hS Φ al Q A U nA Y θ up st o ⟨F, hF⟩
  have h := al.1
  obtain ⟨-, -, AZ, ΦQ, AQ, onto, sg⟩ := id up
  have : Fintype (G ⧸ U) := @Fintype.ofFinite _ (U.quotient_finite_of_isOpen o)
  choose r' hr using onto
  let r (x : G ⧸ U) : G × G' := (x.out, r' x.out)
  let w (p : G × G') (x : G ⧸ U) := (r x)⁻¹ * p * r (p.1⁻¹ • x)
  have wQ {p} (m : p ∈ Q) (x) : w p x ∈ Q := mul_mem (mul_mem (inv_mem (hr _)) m) (hr _)
  have H {p} (m : p ∈ Q) (x) {y} (hy : y ∈ Y) := hF _ (wQ m x) (out_mem U p.1 x) _ (st x.out⁻¹ y hy)
  have co {p q} (m : p ∈ Q) (n : q ∈ Q) (x) {y} (hy : y ∈ Y) : F (w (p * q) x) (act x.out⁻¹ y) =
      F (w p x) (act x.out⁻¹ y) * F (w q (p.1⁻¹ • x)) (act (p.1⁻¹ • x).out⁻¹ (act p.1⁻¹ y)) := by
    rw [show w (p * q) x = w p x * w q (p.1⁻¹ • x) by simp [w, mul_assoc, mul_smul], (H m x hy).2.1 _ (wQ n _) (out_mem U q.1 _), act_act, act_act]
    simp [w, r, mul_assoc]
  refine ⟨fun p y => ∏ x, F (w p x) (act x.out⁻¹ y), fun p pQ _ y hy => ⟨fun y' hy' => ?_, fun q qQ _ => ?_, fun a e => ?_, fun s f => ?_⟩⟩
  · simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => (H pQ x hy).1 _ (st _ _ hy')
  · simp only [co pQ qQ _ hy, Finset.prod_mul_distrib]
    exact congrArg _ (Equiv.prod_comp (MulAction.toPerm p.1⁻¹) fun x : G ⧸ U => F (w q x) (act x.out⁻¹ (act p.1⁻¹ y)))
  · rw [corestriction_apply₃]
    refine Finset.prod_congr rfl fun x _ => (H pQ x hy).2.2.1 _ ?_
    have : p.1⁻¹ • x = x := by
      rw [inv_smul_eq_iff, ← x.out_eq', MulAction.Quotient.smul_mk]
      exact QuotientGroup.eq.2 (G0_le o (AZ (by simpa [e, mul_assoc] using nA.conj_mem' _ a.2 x.out)).1)
    simp only [w, this]
    ext <;> simp [r, e]
  · have zQ : zpowers p ≤ Q := Subgroup.zpowers_le.2 pQ
    have zf : zpowers p ≤ (fix y).comap (MonoidHom.fst G G') := Subgroup.zpowers_le.2 f
    refine prod_eq_one' ((MonoidHom.fst G G').comp (zpowers p).subtype) (fun g x => F (w g x) (act x.out⁻¹ y)) (fun g k x => ?_) (fun g x e => ?_) ⟨p, Subgroup.mem_zpowers p⟩
    · have := co (zQ g.2) (zQ k.2) x hy
      rwa [show act g.1.1⁻¹ y = y from (fix y).inv_mem (zf g.2)] at this
    · have e' : w g x = (r x)⁻¹ * g * (r x)⁻¹⁻¹ := by simp only [w, show g.1.1⁻¹ • x = x from e, inv_inv]
      refine (H (zQ g.2) x hy).2.2.2 (e' ▸ sig_conj hS (sig_mem hS h s (Subgroup.mem_sup_left g.2)) (upto_le hS h up (inv_mem (hr _)))) ?_
      conv_rhs => rw [← show act g.1.1 y = y from zf g.2]
      simp [e', act_act, r]

end GeneralLinearForms.Unique

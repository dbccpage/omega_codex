import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.CoprimeExponents

open Subgroup
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Unique.Image
open FlatP

theorem mem_of_kills (h44 : St_dual) (A : Cpt) (X : Subgroup (A →* Circle)) (c : ∀ y ∈ X, Continuous y) (χ : A →* Circle) (k : Continuous χ)
    (h : (⨅ y ∈ X, MonoidHom.ker y) ≤ χ.ker) : χ ∈ X := by
  let N : Subgroup A := ⨅ y ∈ X, MonoidHom.ker y
  have : N.Normal := normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance
  have cl : IsClosed (N : Set A) := by
    simp only [N, coe_iInf]
    exact isClosed_iInter fun y => isClosed_iInter fun m => isClosed_singleton.preimage (c y m)
  have q := QuotientGroup.isQuotientMap_mk N
  refine (h44 (A.quot N cl) (X.comap (QuotientGroup.mk' N).compHom') fun y m => q.continuous_iff.2 (c _ m)).2 (fun a t => ?_) (QuotientGroup.lift N χ h) (q.continuous_iff.2 k)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  exact (QuotientGroup.eq_one_iff a).2 (mem_iInf.2 fun y => mem_iInf.2 fun m => t (QuotientGroup.lift N y (iInf₂_le y m)) m)

theorem s_good (h44 : St_dual) (h61 : St_flat) (h73 : St_order) (h74 : St_eig) (h75 : St_sylow) (h76 : St_mix) : St_good := by
  intro G _ d ρ i
  obtain ⟨O, e, rfl, pm, oc, kl, pr⟩ := h74 G d ρ i
  have e0 : 0 < e := Nat.pos_of_mul_pos_left i.1
  obtain ⟨e₁, e₂, ee, co, sq, od⟩ := h73 e e0
  refine ⟨fun s a m => kl ⟨a, m.1⟩ fun χ t => ?_, fun hi c => ?_⟩
  · obtain rfl : e₂ = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p d => p.not_isUnit (s l (pow_two l ▸ (sq l p d).mul_left _))
    simpa using (od G χ (oc χ t)).2 ⟨a, m.1⟩ m
  obtain ⟨X₁, g₁, a₁⟩ := h61 G hi
  obtain ⟨X, g, mX⟩ := h76 G _ X₁ _ e₁ e₂ co g₁ (h75 G (O.image (· ^ e₁)) e₂ hi (by
    simp only [Permuted, Finset.forall_mem_image]
    exact fun χ t => ⟨(pm χ t).1.pow e₁, fun g => act_pow g χ e₁ ▸ Finset.mem_image_of_mem (· ^ e₁) ((pm χ t).2 g)⟩) (Nat.pos_of_mul_pos_left (ee ▸ e0)) (by
    simp only [Finset.forall_mem_image]
    exact fun χ t => by rw [← pow_mul, ← ee, (od G χ (oc χ t)).1]) fun l p d => Finset.card_image_le.trans_lt (c.elim (fun c => by have := pr c; have := p.pos; omega) fun c =>
      lt_of_mul_lt_mul_right (a := l ^ 2) (((Nat.mul_le_mul_left _ (Nat.le_of_dvd e0 (sq l p d))).trans_lt (c l p ((sq l p d).mul_left _))).trans_eq (by ring)) (Nat.zero_le _)))
  refine ⟨X, g, ?_⟩
  rintro _ ⟨a, m, rfl⟩
  refine kl a fun χ t => mem_iInf.1 (mem_iInf.1 m χ) (mX χ (ee ▸ (od G χ (oc χ t)).1) ?_ (subset_closure (Finset.mem_image_of_mem (· ^ e₁) t)))
  exact mem_of_kills h44 (G.sub _ g₁.1) X₁ g₁.2.2.1 _ ((pm χ t).1.pow e₂) fun b k => (od G χ (oc χ t)).2 b (a₁.le ⟨b, k, rfl⟩)

end GeneralLinearForms.Unique.Image

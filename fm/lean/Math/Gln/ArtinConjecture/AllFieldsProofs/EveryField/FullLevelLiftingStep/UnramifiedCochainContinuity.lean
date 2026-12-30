import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.CochainCongruences
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section Inv
variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} {T : Type} [TopologicalSpace T]

theorem isCont_matInv {h : T → Mat n R} (a : IsCont R h) (hu : ∀ t, IsUnit (h t).det) :
    IsCont R fun t => (h t)⁻¹ := by
  have hent : ∀ i j, IsCont R fun t => h t i j := fun i j => (a.apply i).apply j
  have hdet : IsCont R fun t => (h t).det := IsCont.det hent
  have hadj : IsCont R fun t => (h t).adjugate := by
    refine IsCont.pi fun i => IsCont.pi fun j => ?_
    simp only [Matrix.adjugate_apply]
    refine IsCont.det fun k l => ?_
    by_cases hk : k = j
    · simp only [Matrix.updateRow_apply, hk, if_true]; exact IsCont.const _
    · simp only [Matrix.updateRow_apply, hk, if_false]; exact hent k l
  have hinv : IsCont R fun t => Ring.inverse (h t).det := by
    rw [isCont_self_iff] at hdet ⊢
    intro m t
    filter_upwards [hdet m t] with s hs
    have e : Ring.inverse (h s).det - Ring.inverse (h t).det =
        Ring.inverse (h s).det * -((h s).det - (h t).det) * Ring.inverse (h t).det := by
      have h1 := Ring.inverse_mul_cancel _ (hu s)
      have h2 := Ring.mul_inverse_cancel _ (hu t)
      linear_combination (Ring.inverse (h t).det) * h1 - (Ring.inverse (h s).det) * h2
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (neg_mem hs))
  exact (hinv.smul hadj).congr fun t => (Matrix.inv_def _).symm

theorem kern_smul_eq_zero {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R)
    (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) : r • m = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show r • (b : Mat n R) ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule
  have hb := b.2
  refine Submodule.smul_induction_on hb (fun s hs a ha => ?_) (fun y z hy hz => ?_)
  · rw [smul_smul]; exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) ha
  · rw [smul_add]; exact add_mem hy hz

end Inv

section K1
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

def Hyp.K1 (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : Subgroup (𝔾 p) where
  carrier := {m | m ∈ D.k ∧ ∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x (g * m)) (x g)}
  one_mem' := ⟨one_mem D.k, fun g _ => ⟨0, zero_mem _, by rw [mul_one, add_zero, one_mul]⟩⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun g hg => by
    rw [← mul_assoc]; exact cong_trans Ideal.mul_le_left (hb.2 _ (mul_mem hg ha.1)) (ha.2 g hg)⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun g hg => by
    have h1 := ha.2 (g * a⁻¹) (mul_mem hg (inv_mem ha.1))
    rw [inv_mul_cancel_right] at h1
    exact cong_symm H.b_le h1⟩

theorem Hyp.K1_le (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : H.K1 ≤ D.k.toSubgroup := fun _ h => h.1

theorem Hyp.mem_K1 (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {w : Place p} (hw : w ∉ Z) {j : 𝔾 p} (hjI : j ∈ w.I)
    (hj : j ∈ D.k) : j ∈ H.K1 := by
  refine ⟨hj, fun g hg => ?_⟩
  obtain ⟨f, hf, e1⟩ := H.hx.unr w hw j hjI hj
  obtain ⟨e', he', e2⟩ := H.hx.mul g hg j hj
  have hN := H.nrm_x hg
  refine ⟨(1 + e') * (1 + x g * f * (x g)⁻¹) - 1,
    one_add_mul_one_add_mem Ideal.mul_le_left he' (conj_mem_smul hN hf), ?_⟩
  rw [e2, e1, mul_one, add_sub_cancel, mul_assoc (1 + e'), conj_mul_self hN.1]

theorem Hyp.K1_eq (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : (H.K1 : Set (𝔾 p)) = Subtype.val ''
    ⋂ g : D.k.toSubgroup, {m : D.k.toSubgroup | x ((g : 𝔾 p) * m) * (x g)⁻¹ - 1 ∈ 𝔟 • 𝒜.toSubmodule} := by
  ext m
  simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hm
    exact ⟨⟨m, hm.1⟩, fun g => (cong_iff (H.det_x g.2)).1 (hm.2 g g.2), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.2, fun g hg => (cong_iff (H.det_x hg)).2 (hm ⟨g, hg⟩)⟩

theorem Hyp.compactSpace_K1 (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : CompactSpace H.K1 := by
  have hc : IsClosed (⋂ g : D.k.toSubgroup,
      {m : D.k.toSubgroup | x ((g : 𝔾 p) * m) * (x g)⁻¹ - 1 ∈ 𝔟 • 𝒜.toSubmodule}) :=
    isClosed_iInter fun g => by
      have hg : IsCont R fun m : D.k.toSubgroup => x ((g : 𝔾 p) * m) * (x g)⁻¹ - 1 :=
        ((H.hx.cont.comp (continuous_const_mul g)).mul (IsCont.const _)).sub (IsCont.const _)
      exact hg.isClosed_mem _
  refine isCompact_iff_compactSpace.mp ?_
  rw [H.K1_eq]
  exact hc.isCompact.image continuous_subtype_val

def Hyp.F (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (q : D.k.toSubgroup × H.K1) :
    Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) :=
  Submodule.Quotient.mk ⟨x ((q.1 : 𝔾 p) * q.2) * (x q.1)⁻¹ - 1,
    (cong_iff (H.det_x q.1.2)).1 (q.2.2.2 q.1 q.1.2)⟩

theorem Hyp.isLocallyConstant_F (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : IsLocallyConstant H.F := by
  have hinv : IsCont R fun g : D.k.toSubgroup => (x g)⁻¹ := isCont_matInv H.hx.cont fun g => H.det_x g.2
  have h1 : Continuous fun q : D.k.toSubgroup × H.K1 => q.1 * (⟨q.2, H.K1_le q.2.2⟩ : D.k.toSubgroup) :=
    continuous_fst.mul ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hmat : IsCont R fun q : D.k.toSubgroup × H.K1 => x ((q.1 : 𝔾 p) * q.2) * (x q.1)⁻¹ - 1 :=
    ((H.hx.cont.comp h1).mul (hinv.comp continuous_fst)).sub (IsCont.const _)
  have hb : IsCont R fun q : D.k.toSubgroup × H.K1 =>
      (⟨x ((q.1 : 𝔾 p) * q.2) * (x q.1)⁻¹ - 1, (cong_iff (H.det_x q.1.2)).1 (q.2.2.2 q.1 q.1.2)⟩ : IdealSmulOrder 𝒜 𝔟) :=
    IsCont.of_injective (IdealSmulOrder 𝒜 𝔟).subtype (IdealSmulOrder 𝒜 𝔟).injective_subtype hmat
  exact (hb.map (BA₀ 𝒜 𝔟 (IsLocalRing.maximalIdeal R)).mkQ).isLocallyConstant (n := 1) fun r hr m => by
    rw [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal] at hr
    exact kern_smul_eq_zero hr m

theorem Hyp.exists_U (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : ∃ U : OpenNormalSubgroup (𝔾 p),
    ∀ (a u : D.k.toSubgroup) (m u' : H.K1), (u : 𝔾 p) ∈ U → (u' : 𝔾 p) ∈ U → H.F (a * u, m * u') = H.F (a, m) := by
  have := H.compactSpace_K1
  obtain ⟨U₁, h₁⟩ := Selmer.uniform_right (H := D.k.toSubgroup) (T := H.K1) H.isLocallyConstant_F
  obtain ⟨U₂, h₂⟩ := Selmer.uniform_right (H := H.K1) (T := D.k.toSubgroup)
    (H.isLocallyConstant_F.comp_continuous continuous_swap)
  exact ⟨U₁ ⊓ U₂, fun a u m u' hu hu' => (h₁ u hu.1 a _).trans (h₂ u' hu'.2 m a)⟩

end K1

end ArtinAllFieldsProofs.OrderLiftingStep

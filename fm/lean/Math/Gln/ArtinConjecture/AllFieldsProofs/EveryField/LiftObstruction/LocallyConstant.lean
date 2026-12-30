import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LiftObstruction.MatrixIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction
open ArtinSoluble ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ}

theorem exists_open_const {H : Subgroup (𝔾 p)} (oH : IsOpen (H : Set (𝔾 p))) {X : Type} {f : 𝔾 p → X}
    (hf : IsLocallyConstant fun g : H => f g) :
    ∃ N : Subgroup (𝔾 p), IsOpen (N : Set (𝔾 p)) ∧ N ≤ H ∧ ∀ a ∈ H, ∀ k ∈ N, f (a * k) = f a := by
  classical
  have cH : IsClosed (H : Set (𝔾 p)) := H.isClosed_of_isOpen oH
  have key : ∀ a : H, ∃ W : OpenSubgroup (𝔾 p), ∀ w ∈ W, (a : 𝔾 p) * w ∈ H ∧ f (a * w) = f a := by
    intro a
    set C : Set (𝔾 p) := (Subtype.val : H → 𝔾 p) '' {h : H | f h = f a}
    have oC : IsOpen C := oH.isOpenMap_subtype_val _ (hf.isOpen_fiber _)
    have eC : C = (H : Set (𝔾 p)) ∩ ((Subtype.val : H → 𝔾 p) '' {h : H | f h = f a}ᶜ)ᶜ := by
      ext g; constructor
      · rintro ⟨h, hh, rfl⟩
        refine ⟨h.2, ?_⟩
        rintro ⟨h', hh', e⟩
        exact hh' ((congrArg f e).trans hh)
      · rintro ⟨hg, hn⟩
        refine ⟨⟨g, hg⟩, ?_, rfl⟩
        by_contra hc
        exact hn ⟨⟨g, hg⟩, hc, rfl⟩
    have cC : IsClosed C := by
      rw [eC]
      exact cH.inter (oH.isOpenMap_subtype_val _ (hf.isClosed_fiber (f a)).isOpen_compl).isClosed_compl
    set Z : Set (𝔾 p) := (fun w => (a : 𝔾 p) * w) ⁻¹' C
    have cZ : IsClopen Z := ⟨cC.preimage (continuous_const_mul _), oC.preimage (continuous_const_mul _)⟩
    have hZ : (1 : 𝔾 p) ∈ Z := ⟨a, rfl, by simp⟩
    obtain ⟨W, hW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one cZ hZ
    refine ⟨W, fun w hw => ?_⟩
    obtain ⟨h, hh, e⟩ := hW hw
    simp only at e
    refine ⟨e ▸ h.2, ?_⟩
    rw [← hh]; exact congrArg f e.symm
  choose W hW using key
  obtain ⟨t, ht⟩ := (cH.isCompact).elim_finite_subcover (fun a : H => (fun w => (a : 𝔾 p) * w) '' (W a : Set (𝔾 p)))
    (fun a => isOpenMap_mul_left _ _ (W a).isOpen) (fun g hg => Set.mem_iUnion.2 ⟨⟨g, hg⟩, 1, (W _).one_mem, mul_one _⟩)
  let N : Subgroup (𝔾 p) := H ⊓ ⨅ i ∈ t, (W i).toSubgroup
  have memN : ∀ k, k ∈ N ↔ k ∈ H ∧ ∀ i ∈ t, k ∈ W i := fun k => by
    simp only [N, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  refine ⟨N, ?_, inf_le_left, ?_⟩
  · have oV : IsOpen ((H : Set (𝔾 p)) ∩ ⋂ i ∈ t, (W i : Set (𝔾 p))) :=
      oH.inter (isOpen_biInter_finset (s := t) fun i _ => (W i).isOpen)
    have oneV : (1 : 𝔾 p) ∈ (H : Set (𝔾 p)) ∩ ⋂ i ∈ t, (W i : Set (𝔾 p)) :=
      ⟨H.one_mem, Set.mem_iInter₂.2 fun i _ => (W i).one_mem⟩
    refine Subgroup.isOpen_of_mem_nhds N (Filter.mem_of_superset (oV.mem_nhds oneV) ?_)
    rintro k ⟨h1, h2⟩
    exact (memN k).2 ⟨h1, fun i hi => Set.mem_iInter₂.1 h2 i hi⟩
  · intro a ha k hk
    have hta := ht ha
    simp only [Set.mem_iUnion, Set.mem_image] at hta
    obtain ⟨i, hi, w, hw, rfl⟩ := hta
    have hk' := ((memN k).1 hk).2 i hi
    rw [mul_assoc, (hW i _ ((W i).mul_mem hw hk')).2, (hW i w hw).2]

theorem isLocallyConstant_of_const {H N : Subgroup (𝔾 p)} (oN : IsOpen (N : Set (𝔾 p))) {X : Type} {f : 𝔾 p → X}
    (h : ∀ a ∈ H, ∀ k ∈ N, f (a * k) = f a) : IsLocallyConstant fun g : H => f g := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{g' : H | (g : 𝔾 p)⁻¹ * g' ∈ N}, oN.preimage (by fun_prop), by simp [N.one_mem], fun g' hg' => ?_⟩
  have := h g g.2 _ hg'
  rwa [mul_inv_cancel_left] at this


theorem exists_K {n : ℕ} {R : Type} [CommRing R] {H : Subgroup (𝔾 p)} (oH : IsOpen (H : Set (𝔾 p))) {I : Ideal R}
    {x : 𝔾 p → ArtinAllFields.Gal.Mat n R} (cont : IsLocallyConstant fun g : H => x g)
    (mulI : ∀ a ∈ H, ∀ b ∈ H, x (a * b) - x a * x b ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    ∃ K : Subgroup (𝔾 p), IsOpen (K : Set (𝔾 p)) ∧ K ≤ H ∧ (∀ g ∈ H, ∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧
      (∀ a ∈ H, ∀ k ∈ K, x (a * k) - x a ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) ∧
      ∀ k ∈ H, (∀ a ∈ H, x (a * k) - x a ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) → k ∈ K := by
  set J := (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))
  let K : Subgroup (𝔾 p) :=
    { carrier := {k | k ∈ H ∧ ∀ a ∈ H, x (a * k) - x a ∈ J}
      mul_mem' := by
        rintro k k' ⟨hk, h⟩ ⟨hk', h'⟩
        refine ⟨H.mul_mem hk hk', fun a ha => ?_⟩
        have := J.add_mem (h' (a * k) (H.mul_mem ha hk)) (h a ha)
        rwa [sub_add_sub_cancel, mul_assoc] at this
      one_mem' := ⟨H.one_mem, fun a _ => by simp⟩
      inv_mem' := by
        rintro k ⟨hk, h⟩
        refine ⟨H.inv_mem hk, fun a ha => ?_⟩
        have := J.neg_mem (h (a * k⁻¹) (H.mul_mem ha (H.inv_mem hk)))
        rwa [inv_mul_cancel_right, neg_sub] at this }
  obtain ⟨N, oN, NH, hN⟩ := exists_open_const oH cont
  refine ⟨K, Subgroup.isOpen_mono (H₁ := N) (fun k hk => ⟨NH hk, fun a ha => by rw [hN a ha k hk, sub_self]; exact J.zero_mem⟩) oN, fun k hk => hk.1, ?_, fun a ha k hk => hk.2 a ha, fun k hk h => ⟨hk, h⟩⟩
  rintro g hg k ⟨hk, h⟩
  refine ⟨H.mul_mem (H.mul_mem hg hk) (H.inv_mem hg), fun a ha => ?_⟩
  have ag : a * g ∈ H := H.mul_mem ha hg
  have h1 := mulI (a * g * k) (H.mul_mem ag hk) g⁻¹ (H.inv_mem hg)
  have h2 := mul_right_mem (h (a * g) ag) (x g⁻¹)
  have h3 := mulI (a * g) ag g⁻¹ (H.inv_mem hg)
  have := J.sub_mem (J.add_mem h1 h2) h3
  rw [mul_inv_cancel_right] at this
  have e : a * (g * k * g⁻¹) = a * g * k * g⁻¹ := by simp only [mul_assoc]
  rw [e]; convert this using 1; rw [sub_mul]; abel

open Classical in
def yOf (H K : Subgroup (𝔾 p)) {X : Type} (x : 𝔾 p → X) (g : 𝔾 p) : X :=
  if hg : g ∈ H then x ((Quotient.out (QuotientGroup.mk ⟨g, hg⟩ : H ⧸ K.subgroupOf H) : H) : 𝔾 p) else x g

theorem yOf_mul {H K : Subgroup (𝔾 p)} (KH : K ≤ H) {X : Type} (x : 𝔾 p → X) {a k : 𝔾 p} (ha : a ∈ H) (hk : k ∈ K) :
    yOf H K x (a * k) = yOf H K x a := by
  have hak : a * k ∈ H := H.mul_mem ha (KH hk)
  have e : (QuotientGroup.mk ⟨a * k, hak⟩ : H ⧸ K.subgroupOf H) = QuotientGroup.mk ⟨a, ha⟩ := by
    rw [QuotientGroup.eq]
    show ((⟨a * k, hak⟩ : H)⁻¹ * ⟨a, ha⟩ : H).1 ∈ K
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_mul_cancel_right]
    exact K.inv_mem hk
  simp only [yOf, dif_pos hak, dif_pos ha, e]

theorem yOf_eq {H K : Subgroup (𝔾 p)} {X : Type} (x : 𝔾 p → X) {a : 𝔾 p} (ha : a ∈ H) :
    ∃ k ∈ K, k ∈ H ∧ yOf H K x a = x (a * k) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf H) ⟨a, ha⟩
  refine ⟨h.1.1, h.2, h.1.2, ?_⟩
  simp only [yOf, dif_pos ha]
  rw [hh]; rfl

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction

import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.LiftingObstruction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CongruenceLift.MatrixFunction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CongruenceLift.GrunwaldWang
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem lift {H : LimitField p} (hp : p ≠ 2) (fxH : IsFixedField H.toSubgroup) (hC : TotallyComplex H.toSubgroup)
    {S : Set (Place p)} (hS : ArtinSoluble.IsLevel H.toSubgroup S) (hSf : ∀ w ∈ S, w.IsFixed)
    {σ : Type} [Fintype σ] {v : σ → Place p} (hv : ArtinSoluble.IsReps H.toSubgroup S v)
    {n : ℕ} {R : Type} [CommRing R] [Finite R] {𝔫 I I' : Ideal R} (hI : I' ≤ I) (hI𝔫 : I ≤ 𝔫) (h𝔫 : 𝔫 * I ≤ I') (hp𝔫 : (p : R) ∈ 𝔫) {x : 𝔾 p → Mat n R} (res : ∀ g ∈ H, ∀ i k, (x g - 1) i k ∈ 𝔫)
    (cont : IsLocallyConstant fun g : H => x g) (fx : ∀ g ∈ H, toAbsoluteGalois p g = 1 → Cong (I • ⊤) (x g) 1)
    (mul : ∀ g ∈ H, ∀ h ∈ H, Cong (I • ⊤) (x (g * h)) (x g * x h))
    (unr : ∀ w ∉ S, ∀ g ∈ w.I ⊓ H.toSubgroup, Cong (I • ⊤) (x g) 1)
    (ℓ : σ → 𝔾 p → Mat n R) (ℓcont : ∀ i, IsLocallyConstant fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => ℓ i g)
    (ℓfx : ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, toAbsoluteGalois p g = 1 → Cong (I' • ⊤) (ℓ i g) 1)
    (ℓx : ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, Cong (I • ⊤) (ℓ i g) (x g))
    (ℓmul : ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, ∀ h ∈ (v i).D ⊓ H.toSubgroup, Cong (I' • ⊤) (ℓ i (g * h)) (ℓ i g * ℓ i h))
    (X : Finset ℕ) :
    ∃ (x' : 𝔾 p → Mat n R) (Q : Finset ℕ), p ∉ Q ∧ Disjoint Q X ∧ IsLocallyConstant (fun g : H => x' g) ∧
      (∀ g ∈ H, toAbsoluteGalois p g = 1 → Cong (I' • ⊤) (x' g) 1) ∧ (∀ g ∈ H, Cong (I • ⊤) (x' g) (x g)) ∧
      (∀ g ∈ H, ∀ h ∈ H, Cong (I' • ⊤) (x' (g * h)) (x' g * x' h)) ∧
      (∀ w ∉ S, w.IsFixed → w ∉ above p Q → ∀ g ∈ w.I ⊓ H.toSubgroup, Cong (I' • ⊤) (x' g) 1) ∧
      ∀ i, ∃ e ∈ (I • ⊤ : Submodule R (Mat n R)), ∀ g ∈ (v i).D ⊓ H.toSubgroup, Cong (I' • ⊤) ((1 + e) * x' g) (ℓ i g * (1 + e)) := by
  classical
  obtain ⟨η, θ, d⟩ := LiftAlg.exists_idem' (n := n) hI𝔫 h𝔫
  have res' : ∀ g ∈ H, LiftAlg.qm 𝔫 (x g) = 1 := fun g hg =>
    (LiftAlg.quotientMatrix_eq_iff₂.2 fun i k => by simpa using res g hg i k).trans (map_one (LiftAlg.qm 𝔫))
  have kerA : ∀ {z : Mat n R}, LiftAlg.qm 𝔫 z = 1 → ∀ {k : Mat n (R ⧸ I')}, LiftCore.fac hI k = 0 →
      k * LiftAlg.qm I' z = k ∧ LiftAlg.qm I' z * k = k := fun hz _ hk => LiftCore.ker_mul hI h𝔫 hz hk
  have kk : ∀ {a b : Mat n (R ⧸ I')}, LiftCore.fac hI a = 0 → LiftCore.fac hI b = 0 → a * b = 0 := fun {a b} ha hb => by
    obtain ⟨m, rfl⟩ := LiftAlg.matrixQuotientMap_surjective b
    have hm : LiftAlg.qm 𝔫 (1 + m) = 1 := by
      rw [LiftCore.factor_quotientMatrix, ← map_zero (LiftAlg.qm I)] at hb
      rw [map_add, LiftAlg.quotientMatrix_eq_mono hI𝔫 hb, map_zero, map_one, add_zero]
    have h := (kerA hm ha).1
    rwa [map_add, map_one, mul_add, mul_one, add_eq_left] at h
  have mulI : ∀ g ∈ H, ∀ h ∈ H, LiftAlg.qm I (x (g * h)) = LiftAlg.qm I (x g) * LiftAlg.qm I (x h) := fun g hg h hh => by
    rw [LiftAlg.quotientMatrix_eq_of_congruent (mul g hg h hh), map_mul]
  have one : LiftAlg.qm I (x 1) = 1 := by rw [LiftAlg.quotientMatrix_eq_of_congruent (fx 1 (one_mem _) (map_one _)), map_one]
  have loc : ∀ w ∈ S, ∃ ℓ' : 𝔾 p → Mat n R,
      IsLocallyConstant (fun g : (w.D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => ℓ' g) ∧
      (∀ g ∈ w.D ⊓ H.toSubgroup, toAbsoluteGalois p g = 1 → Cong (I' • ⊤) (ℓ' g) 1) ∧
      (∀ g ∈ w.D ⊓ H.toSubgroup, Cong (I • ⊤) (ℓ' g) (x g)) ∧
      ∀ g ∈ w.D ⊓ H.toSubgroup, ∀ h ∈ w.D ⊓ H.toSubgroup, Cong (I' • ⊤) (ℓ' (g * h)) (ℓ' g * ℓ' h) := fun w hw => by
    obtain ⟨i, h, hh, rfl⟩ := hv.surj w hw
    obtain ⟨k, hk, ek⟩ : ∃ k, LiftCore.fac hI k = 0 ∧ LiftAlg.qm I' (x h) * LiftAlg.qm I' (x h⁻¹) = 1 + k :=
      ⟨_, by rw [map_sub, map_mul, LiftCore.factor_quotientMatrix, LiftCore.factor_quotientMatrix, ← mulI h hh _ (inv_mem hh), mul_inv_cancel, one, map_one, sub_self],
        (add_sub_cancel _ _).symm⟩
    let P' := LiftAlg.qm I' (x h⁻¹) * (1 - k)
    have PP : LiftAlg.qm I' (x h) * P' = 1 := by
      rw [← mul_assoc, ek, add_mul, one_mul, mul_sub, mul_one, kk hk hk, sub_zero, sub_add_cancel]
    have PP' : P' * LiftAlg.qm I' (x h) = 1 := mul_eq_one_comm.1 PP
    have mc : ∀ g ∈ (h • v i).D ⊓ H.toSubgroup, h⁻¹ * g * h ∈ (v i).D ⊓ H.toSubgroup := fun g hg =>
      ⟨Place.mem_D_smul.1 hg.1, H.toSubgroup.mul_mem (H.toSubgroup.mul_mem (H.toSubgroup.inv_mem hh) hg.2) hh⟩
    obtain ⟨y, y0, -, -, -, y1, y2, y3⟩ := LiftCore.realise hI hI𝔫 d x ((h • v i).D ⊓ H.toSubgroup)
      (fun g hg => res' g hg.2) (cont.comp_continuous (f := fun g : ((h • v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => (⟨g.1, g.2.2⟩ : H)) (by fun_prop))
      (fun g hg => fx g hg.2) (fun a ha b hb => mul a ha.2 b hb.2)
      (fun g => LiftAlg.qm I' (x h) * LiftAlg.qm I' (ℓ i (h⁻¹ * g * h)) * P')
      (((ℓcont i).comp_continuous (f := fun g : ((h • v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) =>
        (⟨h⁻¹ * g.1 * h, mc g g.2⟩ : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p))))
        (by fun_prop)).comp fun a => LiftAlg.qm I' (x h) * LiftAlg.qm I' a * P')
      (fun g hg h1 => by
        rw [LiftAlg.quotientMatrix_eq_of_congruent (ℓfx i _ (mc g hg) (by simp [h1])), map_one, mul_one, PP])
      (fun g hg => by
        have hx := LiftAlg.quotientMatrix_eq_of_congruent (ℓx i _ (mc g hg))
        have hP : LiftCore.fac hI P' = LiftAlg.qm I (x h⁻¹) := by simp [P', map_sub, hk]
        rw [map_mul, map_mul, LiftCore.factor_quotientMatrix, LiftCore.factor_quotientMatrix, hP, hx, ← mulI _ hh _ (mc g hg).2,
          ← mulI _ (mul_mem hh (mc g hg).2) _ (inv_mem hh)]
        congr 2; group)
      (fun a ha b hb => by
        rw [show h⁻¹ * (a * b) * h = (h⁻¹ * a * h) * (h⁻¹ * b * h) by group,
          LiftAlg.quotientMatrix_eq_of_congruent (ℓmul i _ (mc a ha) _ (mc b hb)), map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc P', PP', one_mul])
    exact ⟨y, y0, y1, y2, y3⟩
  obtain ⟨x₁, Q₁, hp₁, hX₁, c₁, fx₁, x₁x, mul₁, unr₁⟩ :=
    lifting_obstruction_central_step hp fxH hC hS hSf hI hI𝔫 h𝔫 hp𝔫 res cont fx mul unr loc X
  let G : 𝔾 p → Mat n (R ⧸ I') := fun g => LiftAlg.qm I' (x₁ g)
  have G1 : ∀ g ∈ H, LiftCore.fac hI (G g) = LiftAlg.qm I (x g) := fun g hg => by
    rw [LiftCore.factor_quotientMatrix, LiftAlg.quotientMatrix_eq_of_congruent (x₁x g hg)]
  have Gn : ∀ g ∈ H, LiftAlg.qm 𝔫 (x₁ g) = 1 := fun g hg => by
    rw [LiftAlg.quotientMatrix_eq_mono hI𝔫 (LiftAlg.quotientMatrix_eq_of_congruent (x₁x g hg)), res' g hg]
  have Gm : ∀ g ∈ H, ∀ h ∈ H, G (g * h) = G g * G h := fun g hg h hh => by
    simp only [G]; rw [LiftAlg.quotientMatrix_eq_of_congruent (mul₁ g hg h hh), map_mul]
  have hT : IsPrimeSet H.toSubgroup (above p X \ S) := by
    refine IsPrimeSet.diff ⟨fun g _ w ⟨l, hl, e⟩ => ⟨l, hl, (Place.char_smul g w).trans e⟩, ?_⟩ hS.1.1
    exact (X.finite_toSet.image fun l : ℕ => (Filter.Germ.const l : Filter.Germ (NatHyperfilter : Filter ℕ) ℕ)).subset
      (by rintro _ ⟨w, ⟨l, hl, e⟩, rfl⟩; exact ⟨l, hl, e.symm⟩)
  obtain ⟨m, u, hu⟩ := hT.exists_reps
  let K : AddSubgroup (Mat n (R ⧸ I')) := (LiftCore.fac hI).toAddMonoidHom.ker
  let dd : σ ⊕ Fin m → 𝔾 p → K := fun j g => match j with
    | .inl i => if h : g ∈ (v i).D ⊓ H.toSubgroup then
        ⟨LiftAlg.qm I' (ℓ i g) - G g, by
          show LiftCore.fac hI _ = 0
          rw [map_sub, G1 g h.2, LiftCore.factor_quotientMatrix, LiftAlg.quotientMatrix_eq_of_congruent (ℓx i g h), sub_self]⟩ else 0
    | .inr _ => 0
  have hd : ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, (dd (.inl i) g).1 = LiftAlg.qm I' (ℓ i g) - G g := fun i g hg => by
    show ((if h : g ∈ (v i).D ⊓ H.toSubgroup then _ else (0 : K)) : K).1 = _
    rw [dif_pos hg]
  have Kmul : ∀ (k : K), ∀ g ∈ H, k.1 * G g = k ∧ G g * k.1 = k := fun k g hg => kerA (Gn g hg) k.2
  have hK : ∀ a : K, p • a = 0 := fun a => by
    obtain ⟨m', hm'⟩ := LiftAlg.matrixQuotientMap_surjective a.1
    have hI' : LiftAlg.qm I m' = LiftAlg.qm I 0 := by
      rw [map_zero, ← LiftCore.factor_quotientMatrix hI, hm']; exact a.2
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← hm', ← map_nsmul, ← map_zero (LiftAlg.qm I'), LiftAlg.quotientMatrix_eq_iff₂]
    intro i k
    rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.zero_apply, sub_zero]
    exact h𝔫 (Ideal.mul_mem_mul hp𝔫 (by simpa using LiftAlg.quotientMatrix_eq_iff₂.1 hI' i k))
  have : Finite (Mat n R) := Matrix.instFinite R
  have : Finite (Mat n (R ⧸ I')) := Finite.of_surjective _ LiftAlg.matrixQuotientMap_surjective
  have : Finite K := Finite.of_injective _ Subtype.val_injective
  obtain ⟨ξ, B, ξc, ξfx, ξadd, ξunr, ξd⟩ := GrunwaldWangTorsion.exists_hom (K := K) fxH (Sum.elim v u)
    (fun j => match j with
      | .inl i => hSf _ (hv.mem i)
      | .inr j => let ⟨l, _, e⟩ := (hu.mem j).1; ⟨l, e⟩)
    (fun i j g hg e => match i, j, e with
      | .inl i, .inl j, e => congrArg Sum.inl (hv.inj i j g hg e)
      | .inr i, .inr j, e => congrArg Sum.inr (hu.inj i j g hg e)
      | .inl i, .inr j, e => absurd ((hS.1.1.smul_mem_iff hg).2 (hv.mem i)) (e ▸ (hu.mem j).2)
      | .inr i, .inl j, e => absurd ((hS.1.1.smul_mem_iff hg).1 (e ▸ hv.mem j)) (hu.mem i).2)
    hK dd
    (fun j => match j with
      | .inl i => IsLocallyConstant.desc (fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => dd (.inl i) g) Subtype.val (by
          have h2 : IsLocallyConstant fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => LiftAlg.qm I' (ℓ i g) - G g :=
            (ℓcont i).comp₂ (c₁.comp_continuous (f := fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => (⟨g.1, g.2.2⟩ : H)) (by fun_prop))
              fun a b => LiftAlg.qm I' a - LiftAlg.qm I' b
          convert h2 using 1
          exact funext fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => hd i g.1 g.2) Subtype.val_injective
      | .inr _ => IsLocallyConstant.const 0)
    (fun j => match j with
      | .inl i => fun g hg h hh => Subtype.ext (by
          have eg : LiftAlg.qm I' (ℓ i g) = G g + (dd (.inl i) g).1 := by rw [hd i g hg]; abel
          have eh : LiftAlg.qm I' (ℓ i h) = G h + (dd (.inl i) h).1 := by rw [hd i h hh]; abel
          rw [hd i _ (mul_mem hg hh), LiftAlg.quotientMatrix_eq_of_congruent (ℓmul i g hg h hh), map_mul, eg, eh, Gm g hg.2 h hh.2,
            add_mul, mul_add, mul_add, (Kmul _ h hh.2).1, (Kmul _ g hg.2).2, kk (dd (.inl i) g).2 (dd (.inl i) h).2,
            AddSubgroup.coe_add]
          abel)
      | .inr _ => fun g hg h hh => (add_zero 0).symm)
  let G' : 𝔾 p → Mat n (R ⧸ I') := fun g => G g + (ξ g).1
  have G'1 : ∀ g ∈ H, LiftCore.fac hI (G' g) = LiftAlg.qm I (x g) := fun g hg => by
    rw [map_add, G1 g hg, show LiftCore.fac hI (ξ g).1 = 0 from (ξ g).2, add_zero]
  obtain ⟨y, y0, qy, ey, vy, y1, y2, y3⟩ := LiftCore.realise hI hI𝔫 d x H.toSubgroup res' cont fx mul G'
    (c₁.comp₂ ξc fun a b => LiftAlg.qm I' a + b.1)
    (fun g hg h1 => by simp only [G', G]; rw [LiftAlg.quotientMatrix_eq_of_congruent (fx₁ g hg h1), ξfx g hg h1, map_one, AddSubgroup.coe_zero, add_zero])
    G'1
    (fun g hg h hh => by
      simp only [G']
      rw [Gm g hg h hh, ξadd g hg h hh, add_mul, mul_add, mul_add, (Kmul _ h hh).1, (Kmul _ g hg).2,
        kk (ξ g).2 (ξ h).2, AddSubgroup.coe_add]
      abel)
  refine ⟨y, ((Q₁ ∪ B) \ X).erase p, Finset.notMem_erase _ _,
    Finset.disjoint_left.2 fun l hl => (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hl)).2,
    y0, y1, y2, y3, fun w hwS hwf hwQ g hg => ?_, fun i => ⟨-(η • 1), ?_, fun g hg => ?_⟩⟩
  ·
    obtain ⟨u', hu', eu⟩ := unr w hwS g hg
    obtain ⟨l, hl⟩ := hwf
    have char' : ∀ T : Finset ℕ, w ∈ above p T → l ∈ T := fun T ⟨l', h', e⟩ => by
      rwa [Filter.Germ.const_inj.1 (hl.symm.trans e)]
    have lp : l ≠ p := fun e => hwS (hS.2 (show w.char = _ by rw [hl, e]))
    have hξ : ξ g = 0 := by
      by_cases hlX : l ∈ X
      · obtain ⟨j, h, hh, e⟩ := hu.surj w ⟨⟨l, hlX, hl⟩, hwS⟩
        subst e
        have h0 := ξd (.inr j) (h⁻¹ * g * h) ⟨(Place.I_le_D _) (Place.mem_I_smul.1 hg.1), H.toSubgroup.mul_mem (H.toSubgroup.mul_mem (H.toSubgroup.inv_mem hh) hg.2) hh⟩
        have hc : ξ (h * (h⁻¹ * g * h)) = ξ (g * h) := by congr 1; group
        rw [ξadd h hh _ (H.toSubgroup.mul_mem (H.toSubgroup.mul_mem (H.toSubgroup.inv_mem hh) hg.2) hh), ξadd g hg.2 h hh, h0] at hc
        simpa [dd] using hc.symm
      · refine ξunr w ⟨l, hl⟩ (fun hB => hwQ ⟨l, Finset.mem_erase.2 ⟨lp, Finset.mem_sdiff.2
          ⟨Finset.mem_union_right _ (char' B hB), hlX⟩⟩, hl⟩) g hg
    have h1 : Cong (I' • ⊤) (x₁ g) 1 := unr₁ w hwS ⟨l, hl⟩ (fun hQ => hwQ ⟨l, Finset.mem_erase.2 ⟨lp, Finset.mem_sdiff.2
      ⟨Finset.mem_union_left _ (char' Q₁ hQ), Finset.disjoint_left.1 hX₁ (char' Q₁ hQ)⟩⟩, hl⟩) g hg
    exact LiftAlg.cong_of d le_rfl (by rw [qy g hg.2]; simp only [G', G]; rw [LiftAlg.quotientMatrix_eq_of_congruent h1, hξ, AddSubgroup.coe_zero, add_zero])
      (map_one _) (ey g) (LiftAlg.mem_smul_top.1 hu') (by rw [vy, eu])
  · exact Submodule.neg_mem _ (Submodule.smul_mem_smul d.ηI trivial)
  ·
    obtain ⟨v', hv', ev⟩ := ℓx i g hg
    obtain ⟨U, hU⟩ := (d.nilI v' (LiftAlg.mem_smul_top.1 hv')).isUnit_one_add
    have el : (1 : Mat n R) + -(η • 1) = (1 - η) • 1 := by rw [sub_smul, one_smul, sub_eq_add_neg]
    have qq : LiftAlg.qm I' (η • (1 : Mat n R)) = 0 :=
      LiftAlg.matrixQuotientMap_eq_zero_iff.2 (Submodule.smul_mem_smul d.ηI' trivial)
    have νη : (θ - η) * (1 - η) = θ - η := by linear_combination d.ηη - d.θη
    have key : LiftAlg.qm I' (y g) = LiftAlg.qm I' (ℓ i g) := by
      rw [qy g hg.2]; simp only [G']
      rw [show ξ g = dd (.inl i) g from ξd (.inl i) g hg, hd i g hg]; abel
    have hu'' : ∀ a b, ((↑U⁻¹ : Mat n R) - 1) a b ∈ I := by
      rw [← LiftAlg.mem_smul_top, ← LiftAlg.matrixQuotientMap_eq_zero_iff, map_sub, map_one, sub_eq_zero]
      have : LiftAlg.qm I (U : Mat n R) = 1 := by
        rw [hU, map_add, map_one, LiftAlg.matrixQuotientMap_eq_zero_iff.2 (Submodule.smul_mem _ _ hv'), add_zero]
      have h2 := congrArg (LiftAlg.qm I) (Units.mul_inv U)
      rwa [map_mul, this, one_mul, map_one] at h2
    refine LiftAlg.cong_of d le_rfl ?_ ?_ ?_ hu'' ?_
    · rw [map_mul, map_mul, map_add, map_neg, qq, neg_zero, add_zero, map_one, one_mul, mul_one, key]
    · rw [map_mul, map_add, map_neg, LiftAlg.matrixQuotientMap_eq_zero_iff.2 (Submodule.smul_mem_smul (hI𝔫 d.ηI) trivial), neg_zero,
        add_zero, map_one, mul_one, LiftAlg.quotientMatrix_eq_mono hI𝔫 (LiftAlg.quotientMatrix_eq_of_congruent (ℓx i g hg)), res' g hg.2]
    · rw [el, smul_mul_assoc, one_mul, smul_comm η, ey, smul_zero]
    · rw [el, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, add_sub_cancel, mul_smul_comm, smul_smul, smul_smul,
        νη, vy, ev, ← mul_assoc, ← smul_mul_assoc]
      have : (θ - η) • ((↑U⁻¹ : Mat n R) * (1 + v')) = (θ - η) • (1 : Mat n R) := by
        conv_lhs => rw [← νη, mul_smul, ← mul_smul_comm, smul_add]
        rw [show (1 - η) • (1 : Mat n R) + (1 - η) • v' = (U : Mat n R) - η • 1 by rw [hU, sub_smul 1 η (1 : Mat n R), one_smul]; abel,
          mul_sub, Units.inv_mul, smul_sub, mul_smul_comm, mul_one, smul_smul, show (θ - η) * η = 0 by linear_combination d.θη - d.ηη,
          zero_smul, sub_zero]
      rw [this, smul_mul_assoc, one_mul]

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation

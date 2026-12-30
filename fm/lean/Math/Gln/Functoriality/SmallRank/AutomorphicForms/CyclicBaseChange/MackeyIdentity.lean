import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Compositum
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.DegreeOnePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
theorem nthRoots1 (a : ℂ) : nthRoots 1 a = {a} := by
  simp [nthRoots, pow_one, roots_X_sub_C]
theorem bind_one (M : Multiset ℂ) : M.bind (nthRoots 1) = M := by
  simp only [nthRoots1]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.cons_bind, ih]; rfl
theorem roots_sq {d : ℕ} (hd : Odd d) {a : ℂ} (ha : a ≠ 0) : (nthRoots d a).map (· ^ 2) = nthRoots d (a ^ 2) := by
  have d0 : 0 < d := hd.pos
  have nd : ((nthRoots d a).map (· ^ 2)).Nodup := by
    refine Multiset.Nodup.map_on (fun x hx y hy e => ?_) (nthRoots_nodup d0 ha)
    have hx' := (mem_nthRoots d0).1 hx
    have hy' := (mem_nthRoots d0).1 hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
    · exact h
    · rw [h, hd.neg_pow, hy'] at hx'
      exact absurd (by linear_combination (-1 / 2 : ℂ) * hx') ha
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset nd).2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hx' := (mem_nthRoots d0).1 hx
    exact (mem_nthRoots d0).2 (by rw [← pow_mul, mul_comm, pow_mul, hx'])
  · rw [Multiset.card_map, card_nthRoots' d0, card_nthRoots' d0]
theorem roots_two (a : ℂ) : (nthRoots 2 a).map (· ^ 2) = {a, a} := by
  have : (nthRoots 2 a).map (· ^ 2) = Multiset.replicate 2 a := by
    refine Multiset.eq_replicate.2 ⟨by rw [Multiset.card_map, card_nthRoots' two_pos], fun b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    exact (mem_nthRoots two_pos).1 hx
  rw [this]; rfl
theorem bind_sq {d : ℕ} (hd : Odd d) {M : Multiset ℂ} (hM : ∀ a ∈ M, a ≠ 0) :
    (M.map (· ^ 2)).bind (nthRoots d) = (M.bind (nthRoots d)).map (· ^ 2) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a ha => (roots_sq hd (hM a ha)).symm
theorem bind_two (M : Multiset ℂ) : (M.bind (nthRoots 2)).map (· ^ 2) = M + M := by
  rw [Multiset.map_bind]
  simp only [roots_two]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.cons_bind, ih]
    simp [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons]
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem placeUnder_placeUnder_square (h₁ : k ≤ k₁) (h₃ : k₁ ≤ k₁') (h : k ≤ k') (h₂ : k' ≤ k₁') (w₁ : AutomorphicTensorProduct.Pl k₁') :
    und h₁ (und h₃ w₁) = und h (und h₂ w₁) := by rw [← placeUnder_trans₂, ← placeUnder_trans₂]
theorem fd_rel (h₁ : k ≤ k₁) (h₃ : k₁ ≤ k₁') (h : k ≤ k') (h₂ : k' ≤ k₁') (w₁ : AutomorphicTensorProduct.Pl k₁') :
    fd h₁ (und h₃ w₁) * fd h₃ w₁ = fd h (und h₂ w₁) * fd h₂ w₁ := by rw [← fd_trans, ← fd_trans]
theorem card_placesOver_of_split (P : AutomorphicTensorProduct.Places) {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
    (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v) : (ov C.le v).card = d := by
  have := hv
  unfold SplitIn at this
  rwa [ncard_places_above_eq_card_ov, relfinrank_cyc C hd] at this
end BaseChangeAndInduction.CompositumBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem mackey (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂)
    (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') (v₁ : AutomorphicTensorProduct.Pl k₁) (M : AutomorphicTensorProduct.Pl k' → Multiset ℂ)
    (hM : ∀ w ∈ ov C.le (und C₁.le v₁), ∀ a ∈ M w, a ≠ 0)
    (U : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := und C₁.le v₁) (lch η (und C₁.le v₁)))
    (F : ∑ w ∈ ov C.le (und C₁.le v₁), fd C.le w = d) (F₃ : ∑ w₁ ∈ ov C₃.le v₁, fd C₃.le w₁ = d) :
    ∑ w₁ ∈ ov C₃.le v₁, ((M (und C₂.le w₁)).map (· ^ fd C₂.le w₁)).bind (nthRoots (fd C₃.le w₁)) =
      (∑ w ∈ ov C.le (und C₁.le v₁), (M w).bind (nthRoots (fd C.le w))).map (· ^ fd C₁.le v₁) := by
  obtain ⟨v, hv⟩ : ∃ v, v = und C₁.le v₁ := ⟨_, rfl⟩
  rw [← hv] at hM U F ⊢
  obtain ⟨i, i', hc⟩ := comp_eta C C₁ C₂ C₃ hd hne
  obtain ⟨h1, h2⟩ := hc v v₁ hv.symm
  have rel := fun w₁ => fd_rel C₁.le C₃.le C.le C₂.le w₁
  have urel := fun w₁ => placeUnder_placeUnder_square C₁.le C₃.le C.le C₂.le w₁
  have u1 : ∀ w₁ ∈ ov C₃.le v₁, und C.le (und C₂.le w₁) = v := fun w₁ h => by
    rw [← urel, mem_placesOver₆.1 h, hv]
  by_cases sv : SplitIn C.le v
  · have e1 : lch η v = 1 := (splitIn_iff P C hd v).1 sv
    have s3 : SplitIn C₃.le v₁ := (splitIn_iff P C₃ hd v₁).2 (by rw [h1, e1, characterCompNorm_one]; exact one_pow (M := Chr (ptV k₁ v₁)) i)
    have f3 : ∀ w₁ ∈ ov C₃.le v₁, fd C₃.le w₁ = 1 := fun w₁ h => fd_split P C₃ hd (mem_placesOver₆.1 h) s3
    have f2 : ∀ w₁ ∈ ov C₃.le v₁, fd C₂.le w₁ = fd C₁.le v₁ := fun w₁ h => by
      have := rel w₁
      rw [f3 w₁ h, mem_placesOver₆.1 h, fd_split P C hd (u1 w₁ h) sv] at this
      omega
    have im : ov C.le v = (ov C₃.le v₁).image (und C₂.le) := by
      ext w; rw [Finset.mem_image, mem_placesOver₆]; constructor
      · intro hw
        obtain ⟨w₁, a, b⟩ := going_up C C₁ C₂ C₃ hd hne (v₁ := v₁) (w := w) (by rw [hw, hv])
        exact ⟨w₁, mem_placesOver₆.2 a, b⟩
      · rintro ⟨w₁, h, rfl⟩; exact u1 w₁ h
    have inj : Set.InjOn (und C₂.le) (ov C₃.le v₁ : Set _) := by
      apply Finset.card_image_iff.1; rw [← im, card_placesOver_of_split P C hd sv, card_placesOver_of_split P C₃ hd s3]
    rw [multiset_map_finset_sum₇, im, Finset.sum_image inj]
    refine Finset.sum_congr rfl fun w₁ h => ?_
    rw [f3 w₁ h, bind_one, f2 w₁ h, fd_split P C hd (u1 w₁ h) sv, bind_one]
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd v).1 sv
    rw [hw] at F hM ⊢
    simp only [Finset.sum_singleton] at F ⊢
    have uw : ∀ w₁ ∈ ov C₃.le v₁, und C₂.le w₁ = w := fun w₁ h => by
      have : und C₂.le w₁ ∈ ov C.le v := mem_placesOver₆.2 (u1 w₁ h)
      rw [hw] at this; exact Finset.mem_singleton.1 this
    have hMw := hM w (Finset.mem_singleton_self w)
    have hf := TwistActionPoleCount.fd_12 C₁ v v₁ hv.symm
    have d2 := hd.two_le
    by_cases s3 : SplitIn C₃.le v₁
    · have f3 : ∀ w₁ ∈ ov C₃.le v₁, fd C₃.le w₁ = 1 := fun w₁ h => fd_split P C₃ hd (mem_placesOver₆.1 h) s3
      have key : ∀ w₁ ∈ ov C₃.le v₁, fd C₁.le v₁ = 2 ∧ d = 2 ∧ fd C₂.le w₁ = 1 := fun w₁ h => by
        have r := rel w₁
        rw [f3 w₁ h, uw w₁ h, F, mul_one, mem_placesOver₆.1 h] at r
        have p2 := fd_pos C₂.le w₁
        rcases hf with e | e
        · rw [e] at r; nlinarith
        · rw [e] at r
          have : d * fd C₂.le w₁ = 2 := r.symm
          have hdv : d ∣ 2 := ⟨_, this.symm⟩
          have : d = 2 := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1 hdv
          subst this
          exact ⟨e, rfl, by omega⟩
      obtain ⟨w₀, hw₀⟩ := placesOver_nonempty C₃.le v₁
      obtain ⟨e1, e2, -⟩ := key w₀ hw₀
      have L : ∀ w₁ ∈ ov C₃.le v₁, ((M (und C₂.le w₁)).map (· ^ fd C₂.le w₁)).bind (nthRoots (fd C₃.le w₁)) = M w := fun w₁ h => by
        rw [f3 w₁ h, bind_one, (key w₁ h).2.2, uw w₁ h]; simp
      rw [Finset.sum_congr rfl L, Finset.sum_const, card_placesOver_of_split P C₃ hd s3, F, e1, e2, bind_two, two_nsmul]
    · obtain ⟨w₁, h₁⟩ := (not_splitIn_iff_placesOver_eq_singleton P C₃ hd v₁).1 s3
      rw [h₁] at F₃ ⊢
      simp only [Finset.sum_singleton] at F₃ ⊢
      have m₁ : w₁ ∈ ov C₃.le v₁ := by rw [h₁]; exact Finset.mem_singleton_self _
      have r := rel w₁
      rw [F₃, uw w₁ m₁, F, mem_placesOver₆.1 m₁] at r
      have e2 : fd C₂.le w₁ = fd C₁.le v₁ := by
        have : d * fd C₁.le v₁ = d * fd C₂.le w₁ := by rw [← r]; ring
        exact (Nat.eq_of_mul_eq_mul_left hd.pos this).symm
      rw [F₃, uw w₁ m₁, F, e2]
      rcases hf with f | f
      · rw [f]; simp
      · rw [f]
        rcases hd.eq_two_or_odd' with e | e
        · exfalso
          subst e
          have c1 : cN C₁.le v₁ (lch η v) = 1 := by
            refine LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext (characterCompNorm_of_unramified hv.symm U) (fun _ _ => rfl) (Units.ext ?_)
            refine (char_norm_uniformizer hv.symm _ U).trans ?_
            rw [f]
            have e2 := DFunLike.congr_fun (localCharacter_pow_degree_eq_one P C hd v) (SymplecticTransfer.unif v)
            exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val ((MonoidHom.pow_apply _ _ _).symm.trans e2))
          exact s3 ((splitIn_iff P C₃ hd v₁).2 (by rw [h1, c1]; exact one_pow (M := Chr (ptV k₁ v₁)) i))
        · exact bind_sq e hMw
end BaseChangeAndInduction.CompositumBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
def pOf (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') : Cl (ptV k' w) → Cl (ptV k v) :=
  if hx : ∃ e, IsSplitCompletionIso (incl h) v w e then pull hx.choose.toRingHom else fun _ => ch 1
theorem pOf_eq {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (he : IsSplitCompletionIso (incl h) v w e) : pOf h v w = pull e.toRingHom := by
  have hx : ∃ e, IsSplitCompletionIso (incl h) v w e := ⟨e, he⟩
  rw [pOf, dif_pos hx, isSplitCompletionIso_unique hx.choose_spec he]
theorem localSupport_eq_sum_of_exactInductionAtSplit {h : k ≤ k'} {B : Isob k'} {A : Isob k} (e : ExactInductionAtSplit h B A) (v : AutomorphicTensorProduct.Pl k)
    (hx : ∀ w ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v w e) :
    isobaricSupport A v = ∑ w ∈ ov h v, (isobaricSupport B w).map (pOf h v w) :=
  e v (pOf h v) fun w hw => by obtain ⟨e, he⟩ := hx w hw; exact ⟨e, he, pOf_eq he⟩
theorem hasAutomorphicInduction_mem (hW : WeakLiftFormalProperties) (h : k ≤ k') : ∀ B : Isob k', (∀ b ∈ B, HasAutomorphicInduction h {b}) → AutomorphicTensorProduct.Unit B → HasAutomorphicInduction h B := by
  intro B
  induction B using Multiset.induction_on with
  | empty => exact fun _ _ => ⟨0, TwistActionPoleCount.unit_zero', TwistActionPoleCount.isWeakInduction_zero h, TwistActionPoleCount.exactInductionAtSplit_zero h⟩
  | cons b B ih =>
    intro hc uB
    obtain ⟨A1, u1, w1, e1⟩ := hc b (Multiset.mem_cons_self b B)
    obtain ⟨A2, u2, w2, e2⟩ := ih (fun b' h' => hc b' (Multiset.mem_cons_of_mem h'))
      (TwistActionPoleCount.unit_le uB (Multiset.le_cons_self B b))
    refine ⟨A1 + A2, TwistActionPoleCount.unit_add u1 u2, ?_, ?_⟩
    · have := ((hW k k' h A1 A2 {b} B).1 w1).1 w2
      rwa [Multiset.singleton_add] at this
    · have := TwistActionPoleCount.exactInductionAtSplit_add e1 e2
      rwa [Multiset.singleton_add] at this
theorem cN_eq_cU_symm_of_split {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) v w e)
    (χ : Chr (ptV k v)) : cN h w χ = cU e.symm χ := MonoidHom.ext fun b => by
  have hb : b = Units.map e.toRingHom.toMonoidHom (Units.map e.symm.toRingHom.toMonoidHom b) := Units.ext (by simp)
  conv_lhs => rw [hb]
  rw [characterCompNorm_apply, SplitPlaceTransport.localNorm_map_localIso hs]; rfl
theorem compNorm_ne_one_of_localIso {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) v w e)
    {χ : Chr (ptV k v)} (hχ : χ ≠ 1) : cN h w χ ≠ 1 := fun e1 => hχ (MonoidHom.ext fun a => by
  have := DFunLike.congr_fun e1 (Units.map e.toRingHom.toMonoidHom a)
  rw [characterCompNorm_apply, SplitPlaceTransport.localNorm_map_localIso hs] at this
  exact this)
theorem nu_pull_e {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) v w e)
    (z : ℂ) : pull e.toRingHom (ch (nu (ptV k' w) z)) = ch (nu (ptV k v) z) := by
  rw [← SplitPlaceTransport.pull_nu hs z, pull_symm']
end
theorem orbit_eq {H : Type} [CommGroup H] {d : ℕ} (hd : d.Prime) {a b : H} (oa : orderOf a = d) (ob : orderOf b = d)
    {i i' : ℕ} (h1 : a = b ^ i) (h2 : b = a ^ i') :
    (Finset.range d).val.map (fun j => a ^ j) = (Finset.range d).val.map (fun j => b ^ j) := by
  have nd : ∀ c : H, orderOf c = d → ((Finset.range d).val.map (fun j => c ^ j)).Nodup := fun c oc =>
    Multiset.Nodup.map_on (fun x hx y hy e => by
      have hx' : x < orderOf c := by rw [oc]; simpa using hx
      have hy' : y < orderOf c := by rw [oc]; simpa using hy
      exact pow_injOn_Iio_orderOf hx' hy' e) (Finset.range d).nodup
  have sub : ∀ (c c' : H) (m : ℕ), orderOf c = d → c' = c ^ m → ∀ j, ∃ j' < d, c' ^ j = c ^ j' := fun c c' m oc e j =>
    ⟨(m * j) % d, Nat.mod_lt _ hd.pos, by rw [e, ← pow_mul, ← oc, pow_mod_orderOf]⟩
  refine (Multiset.Nodup.ext (nd a oa) (nd b ob)).2 fun x => ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_range]
  constructor
  · rintro ⟨j, -, rfl⟩
    obtain ⟨j', hj, e⟩ := sub b a i ob h1 j
    exact ⟨j', hj, e.symm⟩
  · rintro ⟨j, -, rfl⟩
    obtain ⟨j', hj, e⟩ := sub a b i' oa h2 j
    exact ⟨j', hj, e.symm⟩
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem hyp_member (P : AutomorphicTensorProduct.Places) (SF : AutomorphicTensorProduct.SplitF) (hG : Glob) (hE : LocalExponentBounds) [IsCMField k₁] [IsCMField k'] [IsCMField k₁']
    (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂) (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (st : Strong C₂.le)
    {b : CF k'} (ub : b.f.Unitary) {b1 : Isob k₁'} (eb : IsExactAtSplitPlaces C₂.le {b} b1)
    (hB : ∀ (v₁ : AutomorphicTensorProduct.Pl k₁) (w₁ : AutomorphicTensorProduct.Pl k₁'), ¬ Split v₁ → und C₃.le w₁ = v₁ → (b.f.loc (und C₂.le w₁)).Sph) :
    ∀ π ∈ b1, ∀ (v₁ : AutomorphicTensorProduct.Pl k₁) (w₁ : AutomorphicTensorProduct.Pl k₁'), ov C₃.le v₁ = {w₁} → Split v₁ ∨ (π.f.loc w₁).Sph := by
  intro π hπ v₁ w₁ hv
  by_cases sp : Split v₁
  · exact Or.inl sp
  refine Or.inr ?_
  have m₁ : und C₃.le w₁ = v₁ := mem_placesOver₆.1 (by rw [hv]; exact Finset.mem_singleton_self _)
  have cvv : cv v₁ = v₁ := not_not.1 sp
  have e3 := (P k₁ k₁' d s₃ σ₃ η₃ C₃ hd v₁).2.2.2.2.2.2 w₁
  have cw : cv w₁ = w₁ := by
    have : cv w₁ ∈ ov C₃.le v₁ := mem_placesOver₆.2 (by rw [e3, m₁, cvv])
    rw [hv] at this; exact Finset.mem_singleton.1 this
  have nw₁ : ¬ Split w₁ := not_not.2 cw
  have nw : ¬ Split (und C₂.le w₁) := fun h =>
    nw₁ ((SF k' k₁' k₁' C₂.le (le_refl _)).2.2.2.2.2.2 w₁ h)
  have sw : SplitIn C₂.le (und C₂.le w₁) := by
    by_contra hc; exact nw (st _ hc)
  obtain ⟨e2, he2⟩ := exists_isSplitCompletionIso_of_splitIn P C₂ Nat.prime_two rfl sw
  obtain ⟨Z, -, hZ, hre⟩ := UnitarityOfLifts.exists_satake_exponents_lt_half hG hE b.f b.2 ub _ (hB v₁ w₁ sp m₁)
  have s1 : isobaricSupport b1 w₁ = Z.map fun z => ch (nu (ptV k₁' w₁) z) := by
    rw [eb _ w₁ e2 he2, show isobaricSupport {b} (und C₂.le w₁) = supp (localComponentClass b.f (und C₂.le w₁)) by simp [isobaricSupport], hZ, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => SplitPlaceTransport.pull_nu he2 z
  exact SplitPlaceTransport.mem_sph hG hre s1 π hπ
end BaseChangeAndInduction.CompositumBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem incl_comm' (h₁ : k ≤ k₁) (h₃ : k₁ ≤ k₁') (h : k ≤ k') (h₂ : k' ≤ k₁') :
    (incl h₃).comp (incl h₁) = (incl h₂).comp (incl h) := RingHom.ext fun _ => Subtype.ext rfl
theorem split_data (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂)
    (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') {v : AutomorphicTensorProduct.Pl k} {v₁ : AutomorphicTensorProduct.Pl k₁} (hv : und C₁.le v₁ = v)
    (sv : SplitIn C.le v) : SplitIn C₃.le v₁ ∧ ov C.le v = (ov C₃.le v₁).image (und C₂.le) ∧
      Set.InjOn (und C₂.le) (ov C₃.le v₁ : Set _) := by
  obtain ⟨i, i', hc⟩ := comp_eta C C₁ C₂ C₃ hd hne
  obtain ⟨h1, -⟩ := hc v v₁ hv
  have e1 : lch η v = 1 := (splitIn_iff P C hd v).1 sv
  have s3 : SplitIn C₃.le v₁ := (splitIn_iff P C₃ hd v₁).2 (by rw [h1, e1, characterCompNorm_one]; exact one_pow (M := Chr (ptV k₁ v₁)) i)
  have im : ov C.le v = (ov C₃.le v₁).image (und C₂.le) := by
    ext w; rw [Finset.mem_image, mem_placesOver₆]; constructor
    · intro hw
      obtain ⟨w₁, a, b⟩ := going_up C C₁ C₂ C₃ hd hne (v₁ := v₁) (w := w) (by rw [hw, hv])
      exact ⟨w₁, mem_placesOver₆.2 a, b⟩
    · rintro ⟨w₁, h, rfl⟩
      rw [← placeUnder_placeUnder_square C₁.le C₃.le C.le C₂.le, mem_placesOver₆.1 h, hv]
  exact ⟨s3, im, by apply Finset.card_image_iff.1; rw [← im, card_placesOver_of_split P C hd sv, card_placesOver_of_split P C₃ hd s3]⟩
theorem exact_split (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂)
    (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') (b : CF k') {b1 : Isob k₁'} {A₁ : Isob k₁}
    (eb : IsExactAtSplitPlaces C₂.le {b} b1) (eA : ExactInductionAtSplit C₃.le b1 A₁) {v : AutomorphicTensorProduct.Pl k} (sv : SplitIn C.le v)
    (s2 : ∀ w, und C.le w = v → SplitIn C₂.le w) {v₁ : AutomorphicTensorProduct.Pl k₁} {e} (he : IsSplitCompletionIso (incl C₁.le) v v₁ e) :
    isobaricSupport A₁ v₁ = (∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (pOf C.le v w)).map (pull e.symm.toRingHom) := by
  have hv := placeUnder_eq_of_splE he
  obtain ⟨s3, im, inj⟩ := split_data P C C₁ C₂ C₃ hd hne hv sv
  rw [localSupport_eq_sum_of_exactInductionAtSplit eA v₁ (fun w₁ h => exists_isSplitCompletionIso_of_splitIn P C₃ hd (mem_placesOver₆.1 h) s3), Ai.multiset_map_finset_sum₆, im, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun w₁ h => ?_
  have u1 : und C.le (und C₂.le w₁) = v := by
    rw [← placeUnder_placeUnder_square C₁.le C₃.le C.le C₂.le, mem_placesOver₆.1 h, hv]
  obtain ⟨ew, hew⟩ := exists_isSplitCompletionIso_of_splitIn P C hd u1 sv
  obtain ⟨e2, he2⟩ := exists_isSplitCompletionIso_of_splitIn P C₂ Nat.prime_two rfl (s2 _ u1)
  obtain ⟨e3, he3⟩ := exists_isSplitCompletionIso_of_splitIn P C₃ hd (mem_placesOver₆.1 h) s3
  have c1 := isSplitCompletionIso_comp he he3
  have c2 := isSplitCompletionIso_comp hew he2
  rw [incl_comm' C₁.le C₃.le C.le C₂.le] at c1
  have E := isSplitCompletionIso_unique c1 c2
  rw [pOf_eq he3, pOf_eq hew, eb _ w₁ e2 he2, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  rw [pull_pull, pull_pull]
  congr 1
  refine RingHom.ext fun x => ?_
  have := DFunLike.congr_fun E (e.symm x)
  simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply] at this
  simp [this]
theorem isobaricSupport_eq_map_pull_inductionDatum (P : AutomorphicTensorProduct.Places) (hL : WeakLiftNonSplitProperties) (hG : Glob) (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂) (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') (b : CF k')
    {b1 : Isob k₁'} {A₁ : Isob k₁} (ub : AutomorphicTensorProduct.Unit b1) (uA : AutomorphicTensorProduct.Unit A₁) (wA : IsWeakAutomorphicInduction C₃.le b1 A₁) (eb : IsExactAtSplitPlaces C₂.le {b} b1)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) (hs : (b.f.loc w).Sph) (s2 : SplitIn C₂.le w)
    {v₁ : AutomorphicTensorProduct.Pl k₁} {e} (he : IsSplitCompletionIso (incl C₁.le) v v₁ e) :
    isobaricSupport A₁ v₁ = (Ai.Dat C.le η d b v).map (pull e.symm.toRingHom) := by
  have hv := placeUnder_eq_of_splE he
  obtain ⟨i, i', hc⟩ := comp_eta C C₁ C₂ C₃ hd hne
  obtain ⟨h1, h2⟩ := hc v v₁ hv
  have sv : ¬ SplitIn C.le v := TwistActionPoleCount.not_splitIn_of C hd hw
  have n1 : lch η v ≠ 1 := fun e => sv ((splitIn_iff P C hd v).2 e)
  have n2 := compNorm_ne_one_of_localIso he n1
  have n3 : lch η₃ v₁ ≠ 1 := fun e => n2 (by rw [h2, e]; exact one_pow (M := Chr (ptV k₁ v₁)) i')
  have s3 : ¬ SplitIn C₃.le v₁ := fun s => n3 ((splitIn_iff P C₃ hd v₁).1 s)
  obtain ⟨w₁, hw₁⟩ := (not_splitIn_iff_placesOver_eq_singleton P C₃ hd v₁).1 s3
  have m₁ : und C₃.le w₁ = v₁ := mem_placesOver₆.1 (by rw [hw₁]; exact Finset.mem_singleton_self _)
  have u2 : und C₂.le w₁ = w := by
    have : und C₂.le w₁ ∈ ov C.le v := mem_placesOver₆.2 (by rw [← placeUnder_placeUnder_square C₁.le C₃.le C.le C₂.le, m₁, hv])
    rw [hw] at this; exact Finset.mem_singleton.1 this
  obtain ⟨e2, he2⟩ := exists_isSplitCompletionIso_of_splitIn P C₂ Nat.prime_two u2 s2
  have hZ := Ai.support_eq_map_classUnramifiedExponents hG b w hs
  have s1 : isobaricSupport b1 w₁ = (Ai.Zs (localComponentClass b.f w)).map fun z => ch (nu (ptV k₁' w₁) z) := by
    rw [eb _ w₁ e2 he2, show isobaricSupport {b} w = supp (localComponentClass b.f w) by simp [isobaricSupport], hZ, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => SplitPlaceTransport.pull_nu he2 z
  have L := ((hL k₁ k₁' d s₃ σ₃ η₃ C₃ hd v₁ w₁ hw₁).2 b1 A₁ ub uA wA).1 ((Ai.Zs (localComponentClass b.f w)).map (nu (ptV k₁ v₁)))
    (fun χ hχ => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hχ
      exact WeilDeligneTheory.E.continuous_normQuasicharacter z)
    (by
      rw [s1, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp_apply]; rw [characterCompNorm_nu m₁])
  rw [L, Multiset.bind_map, Ai.Dat, hw, Finset.sum_singleton, Ai.InductionLocalDatum, if_neg sv, if_pos hs, Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  have := Fact.mk hd
  have oz3 : orderOf (lch η₃ v₁) = d := orderOf_localCharacter_of_not_split P C₃ hd s3
  have oz1 : orderOf (cN C₁.le v₁ (lch η v)) = d :=
    orderOf_eq_prime (by rw [← characterCompNorm_pow, localCharacter_pow_degree_eq_one P C hd v, characterCompNorm_one]) n2
  have oe := orbit_eq hd oz3 oz1 h1 h2
  have R := congrArg (Multiset.map fun x => ch (nu (ptV k₁ v₁) z * x)) oe
  simp only [Multiset.map_map, Function.comp_def] at R ⊢
  rw [R]
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [pull_character_class, ← cN_eq_cU_symm_of_split he, compNorm_mul₂, characterCompNorm_pow, characterCompNorm_nu hv]
end BaseChangeAndInduction.CompositumBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction.CompositumBaseChange
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section defs
variable {k k' : Fld} [NumberField k] [NumberField k']
def tt (h : k ≤ k') (b : CF k') (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := ∑ w ∈ ov h v, (satI {b} w).bind (nthRoots (fd h w))
def KnownInductionSupportPlaces (h : k ≤ k') (b : CF k') : Set (AutomorphicTensorProduct.Pl k) := {v | SplitIn h v ∨ ∃ w, ov h v = {w} ∧ (b.f.loc w).Sph}
def InductionSupport (h : k ≤ k') (η : Hecke k) (d : ℕ) (b : CF k') (v : AutomorphicTensorProduct.Pl k) : Multiset (Cl (ptV k v)) :=
  if SplitIn h v then ∑ w ∈ ov h v, (isobaricSupport {b} w).map (pOf h v w) else Ai.Dat h η d b v
end defs
variable {k k₁ k' k₁' : Fld} [NumberField k] [NumberField k₁] [NumberField k'] [NumberField k₁']
  {d : ℕ} {s s₁ s₂ s₃ : G} {σ : k' ≃+* k'} {σ₁ : k₁ ≃+* k₁} {σ₂ σ₃ : k₁' ≃+* k₁'} {η : Hecke k} {η₁ : Hecke k} {η₂ : Hecke k'} {η₃ : Hecke k₁}
theorem sat_ae (P : AutomorphicTensorProduct.Places) (hG : Glob) (C : CycExt k k' d s σ η) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
    (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂) (C₃ : CycExt k₁ k₁' d s₃ σ₃ η₃) (hd : d.Prime) (hne : k₁ ≠ k') (b : CF k')
    {b1 : Isob k₁'} {A₁ : Isob k₁} (wb : WBC C₂.le {b} b1) (wA : IsWeakAutomorphicInduction C₃.le b1 A₁) :
    ∀ᶠ v₁ in cofinite, satI A₁ v₁ = (tt C.le b (und C₁.le v₁)).map (· ^ fd C₁.le v₁) := by
  have e2 := (eventually_iff_forall_placesOver (h := C₃.le)).1 (wb.and (ae_card hG b1))
  have e3 := ae_card hG A₁
  have e4 : ∀ᶠ v₁ in cofinite, ∀ w ∈ ov C.le (und C₁.le v₁), ∀ a ∈ satI {b} w, a ≠ 0 :=
    eventually_placeUnder (h := C₁.le) (P := fun v => ∀ w ∈ ov C.le v, ∀ a ∈ satI {b} w, a ≠ 0)
      ((eventually_iff_forall_placesOver (h := C.le)).1 ((ae_card hG {b}).mono fun _ h => h.2))
  have e5 : ∀ᶠ v₁ in cofinite, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := und C₁.le v₁) (lch η (und C₁.le v₁)) :=
    eventually_placeUnder (h := C₁.le) (P := fun v => LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := v) (lch η v)) (LocalCoefficients.BaseChangeRankOne.unr_ae η)
  have e6 : ∀ᶠ v₁ in cofinite, ∑ w ∈ ov C.le (und C₁.le v₁), fd C.le w = k.relfinrank k' :=
    eventually_placeUnder (h := C₁.le) (P := fun v => ∑ w ∈ ov C.le v, fd C.le w = k.relfinrank k') (fdSum k k' C.le)
  have e7 := fdSum k₁ k₁' C₃.le
  filter_upwards [wA, e2, e3, e4, e5, e6, e7] with v₁ a1 a2 a3 a4 a5 a6 a7
  rw [relfinrank_cyc C hd] at a6
  rw [relfinrank_cyc C₃ hd] at a7
  rw [(eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots a3.2 fun w₁ h => (a2 w₁ h).2.2).1 a1, tt, ← mackey P C C₁ C₂ C₃ hd hne v₁ (fun w => satI {b} w) a4 a5 a6 a7]
  exact Finset.sum_congr rfl fun w₁ h => by rw [(a2 w₁ h).1]
theorem prim_eta (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} (sv : ¬ SplitIn C.le v) {z : ℂ}
    (hz : lch η v = nu _ z) : IsPrimitiveRoot ((SymplecticTransfer.qv v : ℂ) ^ (-z)) d := by
  have n1 : lch η v ≠ 1 := fun e => sv ((splitIn_iff P C hd v).2 e)
  have e1 : ((lch η v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
    rw [hz]; exact QuadraticCharacterInduction.nu_unif z
  have n2 : (SymplecticTransfer.qv v : ℂ) ^ (-z) ≠ 1 := fun e => n1 (hz.trans (QuadraticCharacterInduction.nu_eq_one.2 e))
  have p : ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ d = 1 := by
    have e2 := DFunLike.congr_fun (localCharacter_pow_degree_eq_one P C hd v) (SymplecticTransfer.unif v)
    rw [← e1]
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val ((MonoidHom.pow_apply _ _ _).symm.trans e2))
  have := Fact.mk hd
  exact (orderOf_eq_prime p n2) ▸ IsPrimitiveRoot.orderOf _
theorem hasAutomorphicInduction_of (P : AutomorphicTensorProduct.Places) (hG : Glob) (C : CycExt k k' d s σ η) (hd : d.Prime) {b : CF k'} {A : Isob k}
    (uA : AutomorphicTensorProduct.Unit A) (hA : ∀ v ∈ KnownInductionSupportPlaces C.le b, isobaricSupport A v = InductionSupport C.le η d b v) : HasAutomorphicInduction C.le {b} := by
  refine ⟨A, uA, ?_, ?_⟩
  · have es : ∀ᶠ v in cofinite, ∀ w ∈ ov C.le v, (b.f.loc w).Sph := (eventually_iff_forall_placesOver (h := C.le)).1 (CuspFormLocalComponents₂.sph_ae b.f)
    filter_upwards [ae_sph hG A, es, LocalCoefficients.BaseChangeRankOne.unr_ae η, fdSum k k' C.le] with v a1 a2 a3 a4
    rw [relfinrank_cyc C hd] at a4
    by_cases sv : SplitIn C.le v
    · have hD := hA v (Or.inl sv)
      rw [InductionSupport, if_pos sv] at hD
      have hfd : ∀ w ∈ ov C.le v, fd C.le w = 1 := fun w hw => fd_split P C hd (mem_placesOver₆.1 hw) sv
      have hZ : isobaricSupport A v = (Ai.InductionDatumUnramifiedExponents C.le η d b v).map fun z => ch (nu _ z) := by
        rw [hD, Ai.InductionDatumUnramifiedExponents, Ai.multiset_map_finset_sum₆]
        refine Finset.sum_congr rfl fun w hw => ?_
        obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn P C hd (mem_placesOver₆.1 hw) sv
        rw [if_pos sv, pOf_eq he, show isobaricSupport {b} w = supp (localComponentClass b.f w) by simp [isobaricSupport], Ai.support_eq_map_classUnramifiedExponents hG b w (a2 w hw),
          Multiset.map_map]
        exact Multiset.map_congr rfl fun z _ => nu_pull_e he z
      exact Ai.eulerFactor_eq_finprod_expand_split C.le hG η d b A v sv a2 hfd (Ai.satakeParams_eq_of_support_eq_unramified hG A v a1 _ hZ)
    · obtain ⟨w0, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd v).1 sv
      have mw : w0 ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self _
      have hD := hA v (Or.inr ⟨w0, hw, a2 w0 mw⟩)
      rw [InductionSupport, if_neg sv] at hD
      obtain ⟨z, hz⟩ := Ai.unr_nu a3
      have hz' : lch η v = nu _ (Ai.zη η v) := Classical.epsilon_spec (p := fun z => lch η v = nu _ z) ⟨z, hz⟩
      have hZ := hD.trans (Ai.Dat_eq C.le η d b v (fun w h => ⟨_, Ai.support_eq_map_classUnramifiedExponents hG b w (a2 w h)⟩) a2 (fun _ => ⟨z, hz⟩))
      have hfd : fd C.le w0 = d := by rw [hw] at a4; simpa using a4
      exact Ai.eulerFactor_eq_finprod_expand_nonsplit C.le hG η b A v w0 hw sv (a2 w0 mw) hfd hd.pos (prim_eta P C hd sv hz') (Ai.satakeParams_eq_of_support_eq_unramified hG A v a1 _ hZ)
  · intro v p hp
    by_cases sv : SplitIn C.le v
    · have hD := hA v (Or.inl sv)
      rw [InductionSupport, if_pos sv] at hD
      rw [hD]
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨e, he, h1⟩ := hp w hw
      rw [h1, pOf_eq he]
    · exfalso
      obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd v).1 sv
      have mw : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self _
      obtain ⟨e, he, -⟩ := hp w mw
      have n1 : lch η v ≠ 1 := fun e => sv ((splitIn_iff P C hd v).2 e)
      exact compNorm_ne_one_of_localIso he n1 ((characterCompNorm_eq_one_iff P C hd (mem_placesOver₆.1 mw) (continuous_heckeChar_localChar η v)).2 ⟨1, (pow_one (M := Chr (ptV k v)) _).symm⟩)
end BaseChangeAndInduction.CompositumBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct CompositumBaseChange
theorem aic (hAI0 : InductionExistsSplitOrSpherical) (hBC0 : BC0) (hF : CyclicLiftsFromCuspidalCase) (hPa : PatchI) (hQ : QEx) (hL : WeakLiftNonSplitProperties) (hW : WeakLiftFormalProperties) (hG : Glob) (hE : LocalExponentBounds)
    (P : AutomorphicTensorProduct.Places) (SF : AutomorphicTensorProduct.SplitF) : AIc := by
  intro k k' _ _ d s σ η C hd _ _ uk uk' b ub
  by_cases st : Strong C.le
  · exact (TwistActionPoleCount.strong_all hAI0 hBC0 hF C hd uk uk' st).1 b ub
  have fin : {v : AutomorphicTensorProduct.Pl k | ¬ ∀ w, und C.le w = v → (b.f.loc w).Sph}.Finite :=
    Filter.eventually_cofinite.1 ((ev_ov' (h := C.le)).1 (CuspFormLocalComponents₂.sph_ae b.f))
  obtain ⟨A, uA, hA⟩ := hPa k (KnownInductionSupportPlaces C.le b) (InductionSupport C.le η d b) (tt C.le b) (fun B => by
    obtain ⟨k₁, k₁', _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, s₃, σ₃, η₃, C₃, uk₁, uk₁', st₁, st₂, h1, h2, h3⟩ :=
      hQ k k' d s σ η C hd uk uk' (B ∪ fin.toFinset)
    have hne : k₁ ≠ k' := by
      rintro rfl
      exact st st₁
    obtain ⟨-, bc1, F1⟩ := TwistActionPoleCount.strong_all hAI0 hBC0 hF C₁ Nat.prime_two uk uk₁ st₁
    obtain ⟨-, bc2, -⟩ := TwistActionPoleCount.strong_all hAI0 hBC0 hF C₂ Nat.prime_two uk' uk₁' st₂
    obtain ⟨b1, ub1, wb1, eb1⟩ := bc2 b ub
    have hm := hyp_member P SF hG hE C₂ C₃ hd st₂ ub eb1 (fun v₁ w₁ sp m₁ => by
      have n1 : und C₁.le v₁ ∉ B ∪ fin.toFinset := fun h => sp (h2 v₁ h)
      have n2 : und C₁.le v₁ ∉ fin.toFinset := fun h => n1 (Finset.mem_union_right _ h)
      rw [Set.Finite.mem_toFinset] at n2
      exact (not_not.1 n2) _ (by rw [← placeUnder_placeUnder_square C₁.le C₃.le C.le C₂.le, m₁]))
    obtain ⟨A₁, uA₁, wA₁, eA₁⟩ := hasAutomorphicInduction_mem hW C₃.le b1
      (fun π hπ => hAI0 k₁ k₁' d s₃ σ₃ η₃ C₃ hd uk₁ uk₁' π (ub1 π hπ) (hm π hπ)) ub1
    refine ⟨k₁, inferInstance, s₁, σ₁, η₁, C₁, A₁, F1, TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp hW C₁.le bc1, uA₁,
      sat_ae P hG C C₁ C₂ C₃ hd hne b wb1 wA₁, fun v hvB hvG => ⟨h1 v (Finset.mem_union_left _ hvB), fun v₁ e he => ?_⟩⟩
    by_cases sv : SplitIn C.le v
    · rw [InductionSupport, if_pos sv]
      exact exact_split P C C₁ C₂ C₃ hd hne b eb1 eA₁ sv
        (fun w hw => h3 w (by rw [hw]; exact Finset.mem_union_left _ hvB)) he
    · rw [InductionSupport, if_neg sv]
      obtain ⟨w, hw, hs⟩ := hvG.resolve_left sv
      have mw : und C.le w = v := mem_placesOver₆.1 (by rw [hw]; exact Finset.mem_singleton_self _)
      exact isobaricSupport_eq_map_pull_inductionDatum P hL hG C C₁ C₂ C₃ hd hne b ub1 uA₁ wA₁ eb1 hw hs
        (h3 w (by rw [mw]; exact Finset.mem_union_left _ hvB)) he)
  exact hasAutomorphicInduction_of P hG C hd uA hA
end BaseChangeAndInduction
end
end
section
end

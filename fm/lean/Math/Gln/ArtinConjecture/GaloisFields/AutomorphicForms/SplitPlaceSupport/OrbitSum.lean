import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaceSupport.CharacterMultiplicities
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.CharacterClauses
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonInvariantTypes
open NumberField Filter
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AutomorphicInductionSupport
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction (Chr ov ch IsSplitCompletionIso pull cjI cN cU)
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem isobaricSupport_conj_eq_map_pull {K : Fld} [NumberField K] (B : Isob K) (τ : K ≃+* K) {u w : AutomorphicTensorProduct.Pl K}
    {e : (ptV K u).K ≃+* (ptV K w).K} (he : IsSplitCompletionIso τ.toRingHom u w e) :
    isobaricSupport (cjI τ B) u = (isobaricSupport B w).map (pull e.toRingHom) := by
  simp only [isobaricSupport, BaseChangeAndInduction.cjI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := BaseChangeAndInduction.Main.glob K π.rk π.f w π.2
  show supp (localComponentClass (π.f.cj τ) u) = _
  rw [(hcj τ).2 u e he, BaseChangeAndInduction.supp_pull (BaseChangeAndInduction.splE_aut he) (BaseChangeAndInduction.LocalBaseChange₃.gl_pos BaseChangeAndInduction.Main.glob π w).1]

theorem below_ex {K : Fld} [NumberField K] (τ : K ≃+* K) (w : AutomorphicTensorProduct.Pl K) : ∃ e, IsSplitCompletionIso τ.toRingHom (below τ.toRingHom w) w e :=
  ((BaseChangeAndInduction.Main.glob K _ (BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm K).f w (BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm K).2).2.2.2.2.2.2.2.2.1 τ).1

variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem fix_k (C : CycExt k k' d s σ η) (a : k) : σ (incl C.le a) = incl C.le a := by
  apply Subtype.ext
  rw [C.res]
  have hm : s ∈ (k : IntermediateField ℚ Qb).fixingSubgroup := C.mem
  rw [IntermediateField.mem_fixingSubgroup_iff] at hm
  exact hm _ a.2

theorem fix_pow (C : CycExt k k' d s σ η) (m : ℕ) (a : k) : (σ ^ m) (incl C.le a) = incl C.le a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ]; show (σ ^ m) (σ _) = _; rw [fix_k C, ih]

theorem splitPlaceEquiv_trans {h : k ≤ k'} {τ : k' ≃+* k'} (hτ : ∀ a, τ (incl h a) = incl h a) {v : AutomorphicTensorProduct.Pl k} {u x : AutomorphicTensorProduct.Pl k'}
    {eu : (ptV k v).K ≃+* (ptV k' u).K} {e : (ptV k' u).K ≃+* (ptV k' x).K}
    (hu : IsSplitCompletionIso (incl h) v u eu) (he : IsSplitCompletionIso τ.toRingHom u x e) : IsSplitCompletionIso (incl h) v x (eu.trans e) := by
  have := WeilDeligneTheory.F.Ex.comp he hu
  rw [show τ.toRingHom.comp (incl h) = incl h from RingHom.ext hτ] at this
  exact this

theorem inv_step (C : CycExt k k' d s σ η) {A' : Isob k'} (hA : cjI σ A' = A') {v : AutomorphicTensorProduct.Pl k} {x : AutomorphicTensorProduct.Pl k'}
    (hx : ∃ e, IsSplitCompletionIso (incl C.le) v x e) (hu : ∃ e, IsSplitCompletionIso (incl C.le) v (below σ.toRingHom x) e) (μ : Chr (ptV k v)) :
    (isobaricSupport A' (below σ.toRingHom x)).count (ch (cN C.le (below σ.toRingHom x) μ)) =
      (isobaricSupport A' x).count (ch (cN C.le x μ)) := by
  obtain ⟨ex, hex⟩ := hx
  obtain ⟨eu, heu⟩ := hu
  obtain ⟨e, he⟩ := below_ex σ x
  have h1 : eu.trans e = ex := BaseChangeAndInduction.isSplitCompletionIso_unique (splitPlaceEquiv_trans (fix_k C) heu he) hex
  have h2 : ch (cN C.le (below σ.toRingHom x) μ) = pull e.toRingHom (ch (cN C.le x μ)) := by
    rw [BaseChangeAndInduction.CompositumBaseChange.cN_eq_cU_symm_of_split heu, BaseChangeAndInduction.CompositumBaseChange.cN_eq_cU_symm_of_split hex, BaseChangeAndInduction.pull_character_class]
    congr 1
    subst h1
    refine MonoidHom.ext fun b => ?_
    simp only [BaseChangeAndInduction.cU, MonoidHom.comp_apply]
    congr 1
    apply Units.ext
    show eu.symm (b : (ptV k' (below σ.toRingHom x)).K) = (eu.trans e).symm (e b)
    rw [RingEquiv.symm_trans_apply, RingEquiv.symm_apply_apply]
  have h3 : isobaricSupport A' (below σ.toRingHom x) = (isobaricSupport A' x).map (pull e.toRingHom) := by
    have := isobaricSupport_conj_eq_map_pull A' σ he
    rwa [hA] at this
  rw [h3, h2, Multiset.count_map_eq_count' _ _
    (Function.LeftInverse.injective (g := pull e.symm.toRingHom) fun a => BaseChangeAndInduction.pull_symm e a)]

theorem sigma_pow_ne (C : CycExt k k' d s σ η) (hd : d.Prime) {m : ℕ} (m0 : 0 < m) (md : m < d) :
    σ ^ m ≠ RingEquiv.refl k' := by
  intro e
  obtain ⟨ξ, h1, h2⟩ := C.hom
  have res : ∀ (j : ℕ) (a : k'), (((σ ^ j) a : k') : Qb) = (s ^ j) (a : Qb) := by
    intro j
    induction j with
    | zero => intro a; rfl
    | succ j ih => intro a; rw [pow_succ]; show (((σ ^ j) (σ a) : k') : Qb) = _; rw [ih, C.res, pow_succ]; rfl
  have hs : s ^ m ∈ Gal k' := by
    show s ^ m ∈ (k' : IntermediateField ℚ Qb).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    have := res m ⟨a, ha⟩
    rw [e] at this
    exact this.symm
  have h4 := (h1 (⟨s, C.mem⟩ ^ m)).2 (by simpa using hs)
  rw [map_pow, h2] at h4
  have h3 : ((m : ℕ) : ZMod d) = 0 := by
    have := congrArg Multiplicative.toAdd h4
    simpa using this
  have h5 := congrArg ZMod.val h3
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt md] at h5
  omega

theorem below_pow_ne (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {y : AutomorphicTensorProduct.Pl k'}
    (hy : ∃ e, IsSplitCompletionIso (incl C.le) v y e) {m : ℕ} (m0 : 0 < m) (md : m < d) : below (σ ^ m).toRingHom y ≠ y := by
  intro hb
  obtain ⟨ey, hey⟩ := hy
  obtain ⟨e, he⟩ := below_ex (σ ^ m) y
  have key : ∀ (u : AutomorphicTensorProduct.Pl k') (e : (ptV k' u).K ≃+* (ptV k' y).K), u = y → IsSplitCompletionIso (σ ^ m).toRingHom u y e → False := by
    rintro u e rfl he
    have h1 : ey.trans e = ey := BaseChangeAndInduction.isSplitCompletionIso_unique (splitPlaceEquiv_trans (fix_pow C m) hey he) hey
    have h2 : e = RingEquiv.refl _ := RingEquiv.ext fun z => by
      have := congrArg (fun f => f (ey.symm z)) h1
      simpa using this
    exact BaseChangeAndInduction.CyclicBaseChange₃.completionEquiv_ne_refl (sigma_pow_ne C hd m0 md) he h2
  exact key _ e hb he

theorem below_iter (τ : k' ≃+* k') (m : ℕ) (y : AutomorphicTensorProduct.Pl k') :
    (below τ.toRingHom)^[m + 1] y = below (τ ^ (m + 1)).toRingHom y := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← BaseChangeAndInduction.below_comp, pow_succ τ (m + 1)]; rfl

theorem orbit_sum (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} (sv : SplitIn C.le v)
    (F : AutomorphicTensorProduct.Pl k' → ℕ) (hF : ∀ y ∈ ov C.le v, F (below σ.toRingHom y) = F y) {x : AutomorphicTensorProduct.Pl k'} (hx : x ∈ ov C.le v) :
    ∑ w ∈ ov C.le v, F w = d * F x := by
  set g : ℕ → AutomorphicTensorProduct.Pl k' := fun j => (below σ.toRingHom)^[j] x with hg
  have gm : ∀ j, g j ∈ ov C.le v := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      show (below σ.toRingHom)^[j + 1] x ∈ _
      rw [Function.iterate_succ_apply']; exact BaseChangeAndInduction.below_mem_placesOver C ih
  have gF : ∀ j, F (g j) = F x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show F ((below σ.toRingHom)^[j + 1] x) = _
      rw [Function.iterate_succ_apply', hF _ (gm j)]; exact ih
  have sp : ∀ j, ∃ e, IsSplitCompletionIso (incl C.le) v (g j) e := fun j =>
    BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd (BaseChangeAndInduction.mem_placesOver₆.1 (gm j)) sv
  have ginj : Set.InjOn g (Finset.range d : Set ℕ) := by
    have one : ∀ i j, i < j → j < d → g i ≠ g j := by
      intro i j hij hj e
      have h5 : (below σ.toRingHom)^[j - i] (g i) = g i := by
        show (below σ.toRingHom)^[j - i] ((below σ.toRingHom)^[i] x) = (below σ.toRingHom)^[i] x
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]; exact e.symm
      obtain ⟨t, ht⟩ : ∃ t, j - i = t + 1 := ⟨j - i - 1, by omega⟩
      rw [ht, below_iter] at h5
      exact below_pow_ne C hd (sp i) (Nat.succ_pos t) (by omega) h5
    intro i hi j hj e
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (one i j h hj)
    · exact h
    · exact absurd e.symm (one j i h hi)
  have cov : (ov C.le v).card = d := by
    have := sv
    unfold SplitIn at this
    rwa [AutomorphicTensorProduct.ncard_places_above_eq_card_ov, AutomorphicTensorProduct.relfinrank_cyc C hd] at this
  have him : (Finset.range d).image g = ov C.le v := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact gm j
    · rw [cov, Finset.card_image_of_injOn ginj, Finset.card_range]
  rw [← him, Finset.sum_image ginj, Finset.sum_congr rfl fun j _ => gF j, Finset.sum_const, Finset.card_range,
    smul_eq_mul]

end ArtinGaloisProofs.AutomorphicInductionSupport
end

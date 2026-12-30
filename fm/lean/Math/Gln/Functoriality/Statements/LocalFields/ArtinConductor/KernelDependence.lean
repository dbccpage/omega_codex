import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.ConductorKernelDependence.ArtinConductorKernel

theorem finite_inertiaQuotient_of_level {x : Pt} {N : Fld} (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) : Finite (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N) := by
  have hi : (Gal N).index ≠ 0 := (gal_fi h.1).1
  have h2 : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).index ≠ 0 := fun e =>
    hi (Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  have : ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)).FiniteIndex := ⟨h2⟩
  exact Subgroup.finite_quotient_of_finiteIndex

theorem weilCharacter_of_mem (x : Pt) (χ : x.Kˣ →* ℂˣ) {g : G} (h : g ∈ x.W) : chQ x χ g = χ (weilReciprocityMap x ⟨g, h⟩) :=
  subgroupExtendByZero_of_mem₂ _ h

theorem weilCharacter_mul (x : Pt) (χ : x.Kˣ →* ℂˣ) {a b : G} (ha : a ∈ x.W) (hb : b ∈ x.W) :
    chQ x χ (a * b) = chQ x χ a * chQ x χ b := by
  rw [weilCharacter_of_mem x χ (x.W.mul_mem ha hb), weilCharacter_of_mem x χ ha, weilCharacter_of_mem x χ hb]
  have : (⟨a * b, x.W.mul_mem ha hb⟩ : x.W) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, map_mul, map_mul, Units.val_mul]

theorem weilCharacter_one (x : Pt) (χ : x.Kˣ →* ℂˣ) : chQ x χ 1 = 1 := by
  rw [weilCharacter_of_mem x χ x.W.one_mem]
  have : (⟨1, x.W.one_mem⟩ : x.W) = 1 := rfl
  rw [this, map_one, map_one, Units.val_one]

theorem fac_iff {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} :
    WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ) ↔ ∀ h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, chQ x χ h = 1 := by
  constructor
  · intro H h hh
    have := H 1 (LocalInertiaGroup x.k x.P).one_mem h hh
    rwa [one_mul, weilCharacter_one] at this
  · intro H g hg h hh
    have W := LocalCoefficients.wlf.weil
    rw [weilCharacter_mul x χ ((W.le x).1 hg) ((W.le x).1 hh.1), H h hh, mul_one]

theorem unit_rec {x : Pt} {u : x.Kˣ} (hu : Valued.v (u : x.K) = 1) :
    ∃ w : x.W, weilReciprocityMap x w = u ∧ (w : G) ∈ LocalInertiaGroup x.k x.P := by
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj x u
  refine ⟨w, rfl, ?_⟩
  rw [LocalCoefficients.wlf.rc.val, WithZero.exp_eq_one] at hu
  exact ((LocalCoefficients.wlf.weil.ker x w w.2).1).1 hu

theorem rec_unit {x : Pt} (w : x.W) (hw : (w : G) ∈ LocalInertiaGroup x.k x.P) : Valued.v (weilReciprocityMap x w : x.K) = 1 := by
  rw [LocalCoefficients.wlf.rc.val, ((LocalCoefficients.wlf.weil.ker x w w.2).1).2 hw, WithZero.exp_zero]

theorem weilCharacter_ker_inertia_iff {x : Pt} {χ χ' : x.Kˣ →* ℂˣ}
    (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ u = 1 ↔ χ' u = 1)) :
    ∀ g ∈ LocalInertiaGroup x.k x.P, (chQ x χ g = 1 ↔ chQ x χ' g = 1) := fun g hg => by
  have gW := (LocalCoefficients.wlf.weil.le x).1 hg
  rw [weilCharacter_of_mem x χ gW, weilCharacter_of_mem x χ' gW, ← Units.val_one, Units.val_inj, Units.val_inj]
  exact h _ (rec_unit ⟨g, gW⟩ hg)

theorem cond_congr {x : Pt} {χ χ' : x.Kˣ →* ℂˣ}
    (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → (χ u = 1 ↔ χ' u = 1)) : WeilDeligneTheory.cond x χ = WeilDeligneTheory.cond x χ' := by
  unfold WeilDeligneTheory.cond
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun u => imp_congr_right fun hu => imp_congr_right fun _ => h u hu

theorem artin_sum {x : Pt} {N : Fld} (h : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (s : Finset ℕ) (θ : ℕ → G → ℂ) :
    WeilDeligneDictionary.EpsilonArtinConductor.artin x N (∑ j ∈ s, θ j) = ∑ j ∈ s, WeilDeligneDictionary.EpsilonArtinConductor.artin x N (θ j) := by
  have := finite_inertiaQuotient_of_level h
  have := Fintype.ofFinite (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N)
  simp only [WeilDeligneDictionary.EpsilonArtinConductor.artin, finsum_eq_sum_of_fintype, Finset.sum_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem artin_triv {x : Pt} {N : Fld} {θ : G → ℂ} (h : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = θ 1) :
    WeilDeligneDictionary.EpsilonArtinConductor.artin x N θ = 0 := by
  have e : ∀ g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N, (WeilDeligneDictionary.EpsilonArtinConductor.iOf N x.P g.out : ℂ) * (θ 1 - θ g.out) = 0 := fun g => by
    rw [h _ g.out.2, sub_self, mul_zero]
  simp only [WeilDeligneDictionary.EpsilonArtinConductor.artin, e, finsum_zero, zero_div]

theorem finsum_one_sub_weilCharacter_eq_zero {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} {H : Subgroup G} (hc : ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ h = 1) :
    ∑ᶠ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | (g.out : G) ∈ H}, (chQ x χ 1 - chQ x χ g.out) = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun g hg => ?_
  rw [hc _ ⟨hg, g.out.2⟩, weilCharacter_one, sub_self]

theorem finsum_one_sub_weilCharacter_eq_card {x : Pt} {N : Fld} {χ : x.Kˣ →* ℂˣ} (hL : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) (hF : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ))
    {H : Subgroup G} (hH : LocalInertiaGroup x.k x.P ⊓ Gal N ≤ H) (hc : ¬ ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ h = 1) :
    ∑ᶠ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | (g.out : G) ∈ H}, (chQ x χ 1 - chQ x χ g.out) =
      Nat.card {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | (g.out : G) ∈ H} := by
  have := finite_inertiaQuotient_of_level hL
  have := Fintype.ofFinite (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N)
  simp only [not_forall] at hc
  obtain ⟨h0, ⟨h0H, h0I⟩, h0c⟩ := hc
  have W := LocalCoefficients.wlf.weil
  let F : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N → ℂ := fun g => if (g.out : G) ∈ H then chQ x χ g.out else 0
  let a : LocalInertiaGroup x.k x.P := ⟨h0, h0I⟩
  have key : ∀ g, F (a • g) = chQ x χ h0 * F g := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)) (a * g.out)
    have e : a • g = ((a * g.out : LocalInertiaGroup x.k x.P) : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N) := by
      conv_lhs => rw [← QuotientGroup.out_eq' g]
      rfl
    have kI : ((k : LocalInertiaGroup x.k x.P) : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal N := ⟨(k : LocalInertiaGroup x.k x.P).2, k.2⟩
    have e2 : ((a • g).out : G) = h0 * g.out * ((k : LocalInertiaGroup x.k x.P) : G) := by
      rw [e, hk]; rfl
    have m1 : ((a • g).out : G) ∈ H ↔ (g.out : G) ∈ H := by
      rw [e2, H.mul_mem_cancel_right (hH kI), H.mul_mem_cancel_left h0H]
    simp only [F, m1]
    split_ifs
    · rw [e2, hF _ ((LocalInertiaGroup x.k x.P).mul_mem h0I g.out.2) _ kI,
        weilCharacter_mul x χ ((W.le x).1 h0I) ((W.le x).1 g.out.2)]
    · rw [mul_zero]
  have hT : ∑ g, F g = 0 := by
    have e := Equiv.sum_comp (MulAction.toPerm a : Equiv.Perm (WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N)) F
    simp only [MulAction.toPerm_apply, key, ← Finset.mul_sum] at e
    have : (chQ x χ h0 - 1) * ∑ g, F g = 0 := by rw [sub_mul, e, one_mul, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h0c)
  rw [finsum_mem_eq_toFinset_sum]
  have e3 : ∀ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | (g.out : G) ∈ H}.toFinset, chQ x χ 1 - chQ x χ g.out = 1 - F g := fun g hg => by
    rw [Set.mem_toFinset] at hg
    simp only [F, if_pos (show (g.out : G) ∈ H from hg), weilCharacter_one]
  rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib]
  have e4 : ∑ g ∈ {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | (g.out : G) ∈ H}.toFinset, F g = ∑ g, F g := by
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
    rw [Set.mem_toFinset] at hg
    simp only [F, if_neg (show ¬ (g.out : G) ∈ H from hg)]
  rw [e4, hT, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card,
    Nat.card_eq_fintype_card]

theorem artin_congr (hR : WeilDeligneDictionary.EpsilonArtinConductor.RamificationGroupProperties₂) {x : Pt} {N : Fld} (hL : WeilDeligneDictionary.EpsilonArtinConductor.Lev x N) {χ χ' : x.Kˣ →* ℂˣ}
    (hF : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ)) (hF' : WeilDeligneDictionary.EpsilonArtinConductor.Fac x N (chQ x χ'))
    (hk : ∀ g ∈ LocalInertiaGroup x.k x.P, (chQ x χ g = 1 ↔ chQ x χ' g = 1)) :
    WeilDeligneDictionary.EpsilonArtinConductor.artin x N (chQ x χ) = WeilDeligneDictionary.EpsilonArtinConductor.artin x N (chQ x χ') := by
  rw [hR.sum x N _ hL hF, hR.sum x N _ hL hF']
  refine finsum_congr fun i => ?_
  obtain ⟨H, h1, h2, -⟩ := hR.grp x N i hL
  have e : {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | WeilDeligneDictionary.EpsilonArtinConductor.InRam N x.P i g.out} = {g : WeilDeligneDictionary.EpsilonArtinConductor.InertiaQuotient x N | (g.out : G) ∈ H} := by
    ext g
    simp only [Set.mem_ofPred_eq, h1, g.out.2, true_and]
  rw [e]
  by_cases c : ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ h = 1
  · have c' : ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ' h = 1 := fun h hh => (hk h hh.2).1 (c h hh)
    rw [finsum_one_sub_weilCharacter_eq_zero c, finsum_one_sub_weilCharacter_eq_zero c']
  · have c' : ¬ ∀ h ∈ H ⊓ LocalInertiaGroup x.k x.P, chQ x χ' h = 1 := fun c' => c fun h hh => (hk h hh.2).2 (c' h hh)
    rw [finsum_one_sub_weilCharacter_eq_card hL hF h2 c, finsum_one_sub_weilCharacter_eq_card hL hF' h2 c']

theorem epsilonExponent_zero₂ (hE : WeilDeligneDictionary.EpsilonArtinConductor.EpsilonExponentProperties₂) (x : Pt) : WeilDeligneDictionary.EpsilonArtinConductor.HasEpsilonExponent₅ x 0 0 := by
  have h0 : IsCh x.k x.P 0 0 := (IsSmoothCharacterBounded.zero (b := False)).isWeilCharacter₂
  obtain ⟨m, hm⟩ := hE.exi x 0 0 h0
  have h2 := hE.add x 0 0 0 0 m m h0 h0 hm hm
  rw [add_zero] at h2
  have := hE.uniq x 0 m (m + m) hm h2
  have e : m = 0 := by linarith
  rwa [e] at hm

theorem epsilonExponent_sum (hE : WeilDeligneDictionary.EpsilonArtinConductor.EpsilonExponentProperties₂) (x : Pt) (θ : ℕ → G → ℂ) (e : ℕ → ℝ)
    (h : ∀ j, IsCh x.k x.P 1 (θ j) ∧ WeilDeligneDictionary.EpsilonArtinConductor.HasEpsilonExponent₅ x (θ j) (e j)) (m : ℕ) :
    IsCh x.k x.P m (∑ j ∈ Finset.range m, θ j) ∧
      WeilDeligneDictionary.EpsilonArtinConductor.HasEpsilonExponent₅ x (∑ j ∈ Finset.range m, θ j) (∑ j ∈ Finset.range m, e j) := by
  induction m with
  | zero => exact ⟨by simpa using (IsSmoothCharacterBounded.zero (b := False)).isWeilCharacter₂, by simpa using epsilonExponent_zero₂ hE x⟩
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨((isWeilCharacter_iff.1 ih.1).add (isWeilCharacter_iff.1 (h m).1)).isWeilCharacter₂,
      hE.add x m 1 _ _ _ _ ih.1 (h m).1 ih.2 (h m).2⟩

theorem exists_point_decomposition_eq_field_le (x : Pt) {N : Fld} (hN : FiniteDimensional ℚ N) (hn : (Gal N).Normal) (hk : Gal N ≤ Gal x.k)
    (H : Subgroup G) (h1 : H ≤ x.D) (h2 : x.D ⊓ Gal N ≤ H) : ∃ y : Pt, x.IsLocalExtension y ∧ y.D = H ∧ y.k ≤ N := by
  have ho : IsOpen ((H ⊔ Gal N : Subgroup G) : Set G) := Subgroup.isOpen_mono le_sup_right (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField (H ⊔ Gal N)
  have e : Gal k' = H ⊔ Gal N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H ⊔ Gal N, Subgroup.isClosed_of_isOpen _ ho⟩
  have l1 : k' ≤ N := fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (e.ge (Subgroup.mem_sup_right hg)) z hz
  have fd : FiniteDimensional ℚ k' := FiniteDimensional.of_injective (IntermediateField.inclusion l1).toLinearMap
    (IntermediateField.inclusion_injective l1)
  refine ⟨ptP k' fd x.P x.max, ⟨fun z hz => mem_of_fixed fun g hg => ?_, rfl⟩, le_antisymm ?_ ?_, l1⟩
  · exact mem_Gal.1 ((sup_le (h1.trans inf_le_right) hk) (e.le hg)) z hz
  · rintro g ⟨a, b⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (e.le b)
    exact H.mul_mem hu (h2 ⟨⟨(Subgroup.mul_mem_cancel_left _ (h1 hu).1).1 a, hk hv⟩, hv⟩)
  · exact fun g hg => ⟨(h1 hg).1, e.ge (Subgroup.mem_sup_left hg)⟩

end WeilDeligneDictionary.EpsilonArtinConductor.ConductorKernelDependence.ArtinConductorKernel

import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Rename
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields.EF ArtinSoluble.CA IsLocalRing

section Germ
variable {R : Type} [CommRing R] {I 𝔭 : Ideal R}

theorem mem_sat_iff (h : 𝔭.IsPrime) {r : R} : r ∈ sat I 𝔭 ↔ ∃ u ∉ 𝔭, u * r ∈ I := by
  refine ⟨fun hr => ?_, fun ⟨u, hu, hr⟩ => Ideal.subset_span ⟨u, hu, hr⟩⟩
  unfold sat at hr
  refine Submodule.span_induction (p := fun r _ => ∃ u ∉ 𝔭, u * r ∈ I) (fun x hx => hx)
    ⟨1, (Ideal.ne_top_iff_one 𝔭).mp h.ne_top, by simp⟩ ?_ ?_ hr
  · rintro x y - - ⟨u, hu, hx⟩ ⟨v, hv, hy⟩
    refine ⟨u * v, fun m => (h.mem_or_mem m).elim hu hv, ?_⟩
    have := I.add_mem (I.mul_mem_left v hx) (I.mul_mem_left u hy)
    convert this using 1; ring
  · rintro a x - ⟨u, hu, hx⟩
    refine ⟨u, hu, ?_⟩
    have := I.mul_mem_left a hx
    rw [smul_eq_mul]; convert this using 1; ring

theorem le_sat_self (h : 𝔭.IsPrime) : I ≤ sat I 𝔭 := fun r hr =>
  (mem_sat_iff h).2 ⟨1, (Ideal.ne_top_iff_one 𝔭).mp h.ne_top, by simpa using hr⟩

theorem le_of_regAt (h : RegAt I 𝔭) : I ≤ 𝔭 := by
  obtain ⟨h𝔭, hR⟩ := h
  intro x hx
  by_contra hx'
  have hu : IsUnit (algebraMap R (Localization.AtPrime 𝔭) x) :=
    IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨x, hx'⟩ : 𝔭.primeCompl)
  have htop : I.map (algebraMap R (Localization.AtPrime 𝔭)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx) hu
  have : Subsingleton (Localization.AtPrime 𝔭 ⧸ I.map (algebraMap R (Localization.AtPrime 𝔭))) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact not_subsingleton _ this

theorem exists_of_mem_map [h𝔭 : 𝔭.IsPrime] {r : R}
    (h : algebraMap R (Localization.AtPrime 𝔭) r ∈ I.map (algebraMap R (Localization.AtPrime 𝔭))) :
    ∃ u ∉ 𝔭, u * r ∈ I := by
  obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff 𝔭.primeCompl _).mp h
  rw [← map_mul] at hx
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl _).mp hx
  refine ⟨c * s, fun m => (h𝔭.mem_or_mem m).elim c.2 s.2, ?_⟩
  have : (c : R) * x ∈ I := I.mul_mem_left _ x.2
  rw [← hc] at this; convert this using 1; ring

end Germ

section Cover
variable {O τ A B₁ B₂ : Type} [CommRing O] [IsCNL O] [CommRing A] [CommRing B₁] [Algebra O B₁]
  [CommRing B₂] [Algebra O B₂]

theorem comap_sat_eq_of_smoothAt {f₁ : B₁ →ₐ[O] Ser O τ} {f₂ : B₂ →ₐ[O] Ser O τ} {𝔠₁ : Ideal B₁} {𝔠₂ : Ideal B₂}
    {I 𝔭 : Ideal (Ser O τ)} (h₁ : SmoothAt f₁ 𝔠₁ I 𝔭) (h₂ : SmoothAt f₂ 𝔠₂ I 𝔭) (d₁ : A →+* B₁) (d₂ : A →+* B₂)
    (hd : ∀ r, f₁ (d₁ r) - f₂ (d₂ r) ∈ sat I 𝔭) :
    (sat 𝔠₁ (𝔭.comap f₁)).comap d₁ = (sat 𝔠₂ (𝔭.comap f₂)).comap d₂ := by
  rw [← h₁.comap_sat, ← h₂.comap_sat]
  ext r
  simp only [Ideal.mem_comap]
  constructor
  · intro h; simpa using Ideal.sub_mem _ h (hd r)
  · intro h; simpa using Ideal.add_mem _ h (hd r)

end Cover

section Core
open PowerSeries
variable {R : Type} [CommRing R] [IsDomain R] {a m u : R}

theorem eq_zero_of_C_mem_span (ha : (Ideal.span {a}).IsPrime) (hm : m ∉ Ideal.span {a})
    (hK : ∀ x : R, (∀ j : ℕ, a ^ j ∣ x) → x = 0) (h : C u ∈ Ideal.span {C a - C m * X}) : u = 0 := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp h
  have e : ∀ n, coeff n (C u) = a * coeff n g - m * coeff n (X * g) := by
    intro n
    rw [← hg, show g * (C a - C m * X) = C a * g - C m * (X * g) by ring, map_sub, coeff_C_mul, coeff_C_mul]
  have h0 : u = a * coeff 0 g := by simpa using e 0
  by_cases ha0 : a = 0
  · simp [h0, ha0]
  have hs : ∀ i, a * coeff (i + 1) g = m * coeff i g := by
    intro i
    have := e (i + 1)
    rw [coeff_C, if_neg (Nat.succ_ne_zero i), coeff_succ_X_mul] at this
    linear_combination -this
  have key : ∀ j i, a ^ j ∣ coeff i g := by
    intro j
    induction j with
    | zero => intro i; simp
    | succ j ih =>
      intro i
      obtain ⟨h₁, e₁⟩ := ih i
      obtain ⟨h₂, e₂⟩ := ih (i + 1)
      have hh : a * h₂ = m * h₁ := by
        have := hs i
        rw [e₁, e₂] at this
        apply mul_left_cancel₀ (pow_ne_zero j ha0)
        linear_combination this
      have hmem : m * h₁ ∈ Ideal.span {a} := by
        rw [← hh]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((ha.mem_or_mem hmem).resolve_left hm)
      exact ⟨c, by rw [e₁, hc]; ring⟩
  have : coeff 0 g = 0 := hK _ (fun j => key j 0)
  simp [h0, this]

end Core

section Ext
variable (O σ : Type) [CommRing O]

theorem mem_serAlg_of_support {f : MvPowerSeries σ O} (s : Finset σ) (h : ∀ d, MvPowerSeries.coeff d f ≠ 0 → d.support ⊆ s) :
    f ∈ serAlg O σ :=
  Algebra.subset_adjoin ⟨s, h⟩

theorem coeff_optionEquivLeft_mem {f : MvPowerSeries (Option σ) O} (hf : f ∈ serAlg O (Option σ)) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.optionEquivLeft σ O f) ∈ serAlg O σ := by
  induction hf using Algebra.adjoin_induction generalizing k with
  | mem x hx =>
    obtain ⟨s, hs⟩ := hx
    classical
    refine mem_serAlg_of_support O σ (s.preimage some (Option.some_injective _).injOn) fun d hd => ?_
    rw [MvPowerSeries.coeff_coeff_optionEquivLeft] at hd
    have := hs _ hd
    intro i hi
    rw [Finset.mem_preimage]
    apply this
    simpa using hi
  | algebraMap r =>
    have : (MvPowerSeries.optionEquivLeft σ O) (algebraMap O _ r) = PowerSeries.C (algebraMap O (MvPowerSeries σ O) r) := by
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.optionEquivLeft_C, MvPowerSeries.algebraMap_apply]
    rw [this, PowerSeries.coeff_C]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ r
    · exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ (hx k) (hy k)
  | mul x y _ _ hx hy =>
    rw [map_mul, PowerSeries.coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hx _) (hy _)

theorem rename_some_mem {f : MvPowerSeries σ O} (hf : f ∈ serAlg O σ) :
    MvPowerSeries.rename (Function.Embedding.some : σ ↪ Option σ) f ∈ serAlg O (Option σ) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs⟩ := hx
    classical
    refine mem_serAlg_of_support O (Option σ) (s.map Function.Embedding.some) fun d hd => ?_
    by_cases hr : d ∈ Set.range (Finsupp.mapDomain (Function.Embedding.some : σ ↪ Option σ))
    · obtain ⟨d', rfl⟩ := hr
      rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename] at hd
      rw [← Finsupp.embDomain_eq_mapDomain, Finsupp.support_embDomain]
      exact Finset.map_subset_map.mpr (hs _ hd)
    · exact absurd (MvPowerSeries.coeff_rename_eq_zero _ _ hr) hd
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

theorem optionEquivLeft_rename_some (f : MvPowerSeries σ O) :
    MvPowerSeries.optionEquivLeft σ O (MvPowerSeries.rename (Function.Embedding.some : σ ↪ Option σ) f) = PowerSeries.C f := by
  classical
  ext k x
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  split_ifs with hk
  · subst hk
    have : x.optionElim 0 = Finsupp.embDomain Function.Embedding.some x := by
      ext o; cases o <;> simp [Finsupp.embDomain_apply]
    rw [this, MvPowerSeries.coeff_embDomain_rename]
  · rw [MvPowerSeries.coeff_rename_eq_zero, MvPowerSeries.coeff_zero]
    rintro ⟨d, hd⟩
    have := congrArg (fun e : Option σ →₀ ℕ => e none) hd
    simp [Finsupp.mapDomain_of_notMem_range] at this
    exact hk this.symm

unseal Ser in
def toSub : Ser O σ ≃ₐ[O] serAlg O σ where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def val : Ser O σ →ₐ[O] MvPowerSeries σ O := (serAlg O σ).val.comp (toSub O σ).toAlgHom

theorem val_apply (f : Ser O σ) : val O σ f = ((toSub O σ f : serAlg O σ) : MvPowerSeries σ O) := rfl

theorem val_injective : Function.Injective (val O σ) :=
  Subtype.val_injective.comp (toSub O σ).injective

unseal Ser Ser.X in
theorem val_X (i : σ) : val O σ (Ser.X O i) = MvPowerSeries.X i := rfl

def incl : Ser O σ →ₐ[O] Ser O (Option σ) :=
  (toSub O (Option σ)).symm.toAlgHom.comp
    (((MvPowerSeries.rename (Function.Embedding.some : σ ↪ Option σ)).comp (val O σ)).codRestrict _
      fun r => rename_some_mem O σ (toSub O σ r).2)

theorem val_incl (r : Ser O σ) :
    val O (Option σ) (incl O σ r) = MvPowerSeries.rename (Function.Embedding.some : σ ↪ Option σ) (val O σ r) := by
  simp [incl, val_apply]

def expandFun (f : Ser O (Option σ)) : PowerSeries (Ser O σ) :=
  PowerSeries.mk fun k => (toSub O σ).symm
    ⟨PowerSeries.coeff k (MvPowerSeries.optionEquivLeft σ O (val O (Option σ) f)),
      coeff_optionEquivLeft_mem O σ (toSub O (Option σ) f).2 k⟩

def forget : PowerSeries (Ser O σ) →+* PowerSeries (MvPowerSeries σ O) :=
  PowerSeries.map (val O σ).toRingHom

theorem forget_injective : Function.Injective (forget O σ) := by
  intro f g h
  ext k
  apply val_injective O σ
  have := congrArg (PowerSeries.coeff k) h
  simpa [forget, PowerSeries.coeff_map] using this

theorem forget_expandFun (f : Ser O (Option σ)) :
    forget O σ (expandFun O σ f) = MvPowerSeries.optionEquivLeft σ O (val O (Option σ) f) := by
  ext k : 1
  simp [forget, expandFun, PowerSeries.coeff_map, val_apply]

def expand : Ser O (Option σ) →+* PowerSeries (Ser O σ) where
  toFun := expandFun O σ
  map_one' := forget_injective O σ (by rw [forget_expandFun, map_one, map_one, map_one])
  map_mul' f g := forget_injective O σ (by rw [map_mul, forget_expandFun, forget_expandFun, forget_expandFun, map_mul, map_mul])
  map_zero' := forget_injective O σ (by rw [forget_expandFun, map_zero, map_zero, map_zero])
  map_add' f g := forget_injective O σ (by rw [map_add, forget_expandFun, forget_expandFun, forget_expandFun, map_add, map_add])

theorem forget_expand (f : Ser O (Option σ)) :
    forget O σ (expand O σ f) = MvPowerSeries.optionEquivLeft σ O (val O (Option σ) f) :=
  forget_expandFun O σ f

def restr : Ser O (Option σ) →+* Ser O σ := PowerSeries.constantCoeff.comp (expand O σ)

theorem expand_incl (r : Ser O σ) : expand O σ (incl O σ r) = PowerSeries.C r := by
  apply forget_injective O σ
  rw [forget_expand, val_incl, optionEquivLeft_rename_some]
  simp [forget, PowerSeries.map_C]

theorem expand_X_none : expand O σ (Ser.X O none) = PowerSeries.X := by
  apply forget_injective O σ
  rw [forget_expand, val_X]
  simp [forget]

theorem restr_incl (r : Ser O σ) : restr O σ (incl O σ r) = r := by
  simp [restr, expand_incl]

theorem restr_comp_incl : (restr O σ).comp (incl O σ).toRingHom = RingHom.id _ := RingHom.ext (restr_incl O σ)

theorem restr_X_none : restr O σ (Ser.X O none) = 0 := by
  simp [restr, expand_X_none]

variable {O σ}
variable {J 𝔡 : Ideal (Ser O σ)}

theorem comap_sat_incl (h𝔡 : 𝔡.IsPrime) :
    (sat (J.map (incl O σ)) (𝔡.comap (restr O σ))).comap (incl O σ) = sat J 𝔡 := by
  ext r
  rw [Ideal.mem_comap, mem_sat_iff (Ideal.comap_isPrime _ _), mem_sat_iff h𝔡]
  constructor
  · rintro ⟨s, hs, hsr⟩
    refine ⟨restr O σ s, hs, ?_⟩
    have hJ : (J.map (incl O σ)).map (restr O σ) ≤ J := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro x hx
      simpa [Ideal.mem_comap, restr_incl] using hx
    have := hJ (Ideal.mem_map_of_mem (restr O σ) hsr)
    rwa [map_mul, restr_incl] at this
  · rintro ⟨u, hu, hur⟩
    refine ⟨incl O σ u, by simpa [Ideal.mem_comap, restr_incl] using hu, ?_⟩
    rw [← map_mul]; exact Ideal.mem_map_of_mem _ hur

theorem comap_sat_blowUp {a m : Ser O σ} (hJ : RegAt J 𝔡) (ha : RegAt (J ⊔ Ideal.span {a}) 𝔡)
    (hm : m ∉ sat (J ⊔ Ideal.span {a}) 𝔡) :
    (sat (J.map (incl O σ) ⊔ Ideal.span {incl O σ a - incl O σ m * Ser.X O none}) (𝔡.comap (restr O σ))).comap (incl O σ) =
      sat J 𝔡 := by
  obtain ⟨h𝔡, hR⟩ := id hJ
  obtain ⟨h𝔡', hR'⟩ := id ha
  have := h𝔡
  have := hR
  let L := Localization.AtPrime 𝔡
  let K := J.map (algebraMap (Ser O σ) L)
  let π : Ser O σ →+* L ⧸ K := (Ideal.Quotient.mk K).comp (algebraMap _ L)
  have : IsDomain (L ⧸ K) := ArtinAllFields.RegularLocalRings.isDomain _
  have hπ : ∀ x, π x = Ideal.Quotient.mk K (algebraMap _ L x) := fun x => rfl
  have hspan : Ideal.span {π a} = (Ideal.span {algebraMap _ L a}).map (Ideal.Quotient.mk K) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have hsup : (J ⊔ Ideal.span {a}).map (algebraMap (Ser O σ) L) = K ⊔ Ideal.span {algebraMap _ L a} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hprime : (Ideal.span {π a}).IsPrime := by
    have := hR'
    have : IsDomain (L ⧸ (J ⊔ Ideal.span {a}).map (algebraMap (Ser O σ) L)) := ArtinAllFields.RegularLocalRings.isDomain _
    rw [hsup] at this
    let e := DoubleQuot.quotQuotEquivQuotSup K (Ideal.span {algebraMap _ L a})
    have : IsDomain ((L ⧸ K) ⧸ (Ideal.span {algebraMap _ L a}).map (Ideal.Quotient.mk K)) :=
      Function.Injective.isDomain e.toRingHom e.injective
    rw [hspan]
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hm' : π m ∉ Ideal.span {π a} := by
    intro h
    rw [hspan, hπ, Ideal.mem_quotient_iff_mem_sup, sup_comm, ← hsup] at h
    exact hm ((mem_sat_iff h𝔡).2 (exists_of_mem_map h))
  have hK : ∀ x : L ⧸ K, (∀ j : ℕ, π a ^ j ∣ x) → x = 0 := by
    intro x hx
    have htop := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {π a}) hprime.ne_top
    have : x ∈ ⨅ i : ℕ, Ideal.span {π a} ^ i := by
      rw [Ideal.mem_iInf]
      intro i
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hx i
    rw [htop] at this
    exact (Ideal.mem_bot).mp this
  ext r
  rw [Ideal.mem_comap, mem_sat_iff (Ideal.comap_isPrime _ _)]
  constructor
  · rintro ⟨s, hs, hsr⟩
    rw [mem_sat_iff h𝔡]
    let Ψ : Ser O (Option σ) →+* PowerSeries (L ⧸ K) := (PowerSeries.map π).comp (expand O σ)
    have hΨi : ∀ x, Ψ (incl O σ x) = PowerSeries.C (π x) := fun x => by
      simp [Ψ, expand_incl, PowerSeries.map_C]
    have hΨX : Ψ (Ser.X O none) = PowerSeries.X := by simp [Ψ, expand_X_none]
    have hle : J.map (incl O σ) ⊔ Ideal.span {incl O σ a - incl O σ m * Ser.X O none} ≤
        (Ideal.span {PowerSeries.C (π a) - PowerSeries.C (π m) * PowerSeries.X}).comap Ψ := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_comap, hΨi]
        have : π x = 0 := by
          rw [hπ, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem _ hx
        rw [this, map_zero]; exact Ideal.zero_mem _
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul, hΨi, hΨi, hΨX]
        exact Ideal.mem_span_singleton_self _
    have h1 : Ψ s * PowerSeries.C (π r) ∈ Ideal.span {PowerSeries.C (π a) - PowerSeries.C (π m) * PowerSeries.X} := by
      have := hle hsr
      rwa [Ideal.mem_comap, map_mul, hΨi] at this
    have hunit : IsUnit (Ψ s) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have : PowerSeries.constantCoeff (Ψ s) = π (restr O σ s) := by
        simp only [Ψ, restr, RingHom.comp_apply]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
      rw [this, hπ]
      exact (IsLocalization.map_units L (⟨restr O σ s, hs⟩ : 𝔡.primeCompl)).map (Ideal.Quotient.mk K)
    have h2 : PowerSeries.C (π r) ∈ Ideal.span {PowerSeries.C (π a) - PowerSeries.C (π m) * PowerSeries.X} := by
      obtain ⟨v, hv⟩ := hunit
      have := Ideal.mul_mem_left _ (↑v⁻¹ : PowerSeries (L ⧸ K)) h1
      rwa [← mul_assoc, ← hv, Units.inv_mul, one_mul] at this
    have h0 := eq_zero_of_C_mem_span hprime hm' hK h2
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact exists_of_mem_map h0
  · intro hr
    obtain ⟨u, hu, hur⟩ := (mem_sat_iff h𝔡).1 hr
    refine ⟨incl O σ u, by simpa [Ideal.mem_comap, restr_incl] using hu, ?_⟩
    rw [← map_mul]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hur)

end Ext
end ArtinAllFieldsProofs.TwoFlagLocus

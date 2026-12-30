import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.FamilyExistence
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par

abbrev lev (K L : Fld) : Subgroup (Gal K) := (Gal L).subgroupOf (Gal K)

theorem lev_normal {K L : Fld} (h : CharactersWithLocalConditions.GalOver K L) : (lev K L).Normal :=
  ⟨fun x hx y => h.2 y y.2 x hx⟩

theorem gal_open (L : Fld) [FiniteDimensional ℚ L] : IsOpen (Gal L : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen L

theorem lev_fin (K L : Fld) [FiniteDimensional ℚ L] : Finite (Gal K ⧸ lev K L) := by
  haveI : Finite (AbsGaloisRat ⧸ Gal L) := Subgroup.quotient_finite_of_isOpen _ (gal_open L)
  refine Finite.of_injective (fun x : Gal K ⧸ lev K L => ((x.out : AbsGaloisRat) : AbsGaloisRat ⧸ Gal L)) fun x y h => ?_
  rw [← x.out_eq, ← y.out_eq]
  exact QuotientGroup.eq.2 (show ((x.out : AbsGaloisRat))⁻¹ * (y.out : AbsGaloisRat) ∈ Gal L from QuotientGroup.eq.1 h)

def avg (K L : Fld) (f : AbsGaloisRat → ℂ) : ℂ := (∑ᶠ x : Gal K ⧸ lev K L, f (x.out : AbsGaloisRat)) / Nat.card (Gal K ⧸ lev K L)

theorem galOver_mono {F E L : Fld} (hE : F ≤ E) (hEL : E ≤ L) (h : CharactersWithLocalConditions.GalOver F L) : CharactersWithLocalConditions.GalOver E L :=
  ⟨hEL, fun g hg x hx => h.2 g (IntermediateField.fixingSubgroup_antitone hE hg) x hx⟩

theorem artin_of_inv {E L : Fld} [FiniteDimensional ℚ L] (hEL : E ≤ L) {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ)
    (hm : ∀ a ∈ Gal E, ∀ b ∈ Gal E, ρ (a * b) = ρ a * ρ b) (h1 : ∀ g ∈ Gal L, ρ g = 1) : ArtinRep E ρ := by
  refine ⟨hm, fun a ha => ?_⟩
  have hn : (fun g : AbsGaloisRat => a⁻¹ * g) ⁻¹' (Gal L : Set AbsGaloisRat) ∈ nhds a :=
    ((gal_open L).preimage (continuous_const_mul _)).mem_nhds (by simp [one_mem])
  refine (continuousWithinAt_const (b := (ρ a).val)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with g hg hgE
  have := hm a ha (a⁻¹ * g) (mul_mem (inv_mem ha) hgE)
  rw [mul_inv_cancel_left, h1 _ hg, mul_one] at this
  rw [this]

def inducedTrace₂ {d : ℕ} (E : Fld) (η : AbsGaloisRat → GL (Fin d) ℂ) (s : Finset AbsGaloisRat) (g : AbsGaloisRat) : ℂ :=
  ∑ t ∈ s, if t⁻¹ * g * t ∈ Gal E then (η (t⁻¹ * g * t)).val.trace else 0

def Cls (F L : Fld) (f : AbsGaloisRat → ℂ) : Prop :=
  (∀ a ∈ Gal F, ∀ l ∈ Gal L, f (a * l) = f a) ∧ ∀ a ∈ Gal F, ∀ b ∈ Gal F, f (b * a * b⁻¹) = f a

theorem field_of {F L : Fld} [FiniteDimensional ℚ L] (hG : CharactersWithLocalConditions.GalOver F L) :
    haveI := lev_normal hG
    ∀ (H : Subgroup (Gal F ⧸ lev F L)) (ξ : H →* ℂˣ), ∃ (E : Fld) (η : AbsGaloisRat → GL (Fin 1) ℂ) (s : Finset AbsGaloisRat),
      F ≤ E ∧ E ≤ L ∧ ArtinRep E η ∧ (∀ g ∈ Gal L, η g = 1) ∧
      (∀ t ∈ s, t ∈ Gal F) ∧ (∀ g ∈ Gal F, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ Gal E) ∧
      (∀ g : Gal F, (∑ᶠ y : Gal F ⧸ lev F L,
          if h : y⁻¹ * (g : Gal F ⧸ lev F L) * y ∈ H then (ξ ⟨_, h⟩ : ℂ) else 0) / (Nat.card H : ℂ) = inducedTrace₂ E η s g) ∧
      ∀ f : AbsGaloisRat → ℂ, Cls F L f → avg F L (fun g => inducedTrace₂ E η s g * f g) = avg E L (fun g => (η g).val.trace * f g) := by
  intro H ξ
  haveI := lev_normal hG
  haveI := lev_fin F L
  haveI := Fintype.ofFinite (Gal F ⧸ lev F L)
  haveI := Fintype.ofFinite H
  haveI := Fintype.ofFinite ((Gal F ⧸ lev F L) ⧸ H)
  let K : Subgroup AbsGaloisRat := (H.comap (QuotientGroup.mk' (lev F L))).map (Gal F).subtype
  have hK : ∀ g, g ∈ K ↔ ∃ h : g ∈ Gal F, ((⟨g, h⟩ : Gal F) : Gal F ⧸ lev F L) ∈ H := fun g =>
    ⟨fun ⟨x, hx, e⟩ => by subst e; exact ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨g, h⟩, hx, rfl⟩⟩
  have hLF : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_antitone hG.1
  have hLK : Gal L ≤ K := fun g hg => (hK g).2 ⟨hLF hg, by
    rw [(QuotientGroup.eq_one_iff _).2 (show (⟨g, hLF hg⟩ : Gal F) ∈ lev F L from hg)]
    exact one_mem H⟩
  let E : Fld := IntermediateField.fixedField K
  have hGE : Gal E = K := InfiniteGalois.fixingSubgroup_fixedField
    ⟨K, Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hLK (gal_open L))⟩
  have hFE : F ≤ E := (IntermediateField.le_iff_le K F).2 fun g hg => ((hK g).1 hg).1
  have hEL : E ≤ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact fun x hx => (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
      (IntermediateField.mem_fixedField_iff _ x).1 hx g (hLK hg)
  let sc : ℂˣ →* GL (Fin 1) ℂ := Units.map (Matrix.scalar (Fin 1)).toMonoidHom
  let η : AbsGaloisRat → GL (Fin 1) ℂ := fun g => if h : g ∈ K then sc (ξ ⟨_, ((hK g).1 h).2⟩) else 1
  have hη : ∀ g (h : g ∈ K), η g = sc (ξ ⟨_, ((hK g).1 h).2⟩) := fun g h => dif_pos h
  have ηm : ∀ a ∈ Gal E, ∀ b ∈ Gal E, η (a * b) = η a * η b := by
    rw [hGE]
    intro a ha b hb
    rw [hη a ha, hη b hb, hη _ (mul_mem ha hb), ← map_mul, ← map_mul]
    congr 2
  have η1 : ∀ g ∈ Gal L, η g = 1 := fun g hg => by
    rw [hη g (hLK hg), show (⟨_, ((hK g).1 (hLK hg)).2⟩ : H) = 1 from
      Subtype.ext ((QuotientGroup.eq_one_iff _).2 hg), map_one, map_one]
  have ηt : ∀ g (h : g ∈ K), (η g).val.trace = (ξ ⟨_, ((hK g).1 h).2⟩ : ℂ) := fun g h => by
    rw [hη g h]
    simp [sc, Matrix.trace]
  let rep : (Gal F ⧸ lev F L) ⧸ H → AbsGaloisRat := fun z => (z.out.out : Gal F)
  let s : Finset AbsGaloisRat := Finset.univ.image rep
  have inK : ∀ (x g : Gal F), (x : AbsGaloisRat)⁻¹ * g ∈ K ↔
      ((x : Gal F ⧸ lev F L) : (Gal F ⧸ lev F L) ⧸ H) = ((g : Gal F ⧸ lev F L) : (Gal F ⧸ lev F L) ⧸ H) := fun x g => by
    rw [hK, QuotientGroup.eq]
    exact ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨(x⁻¹ * g).2, hh⟩⟩
  have productAndInducedReps : ∀ z, (((z.out.out : Gal F) : Gal F ⧸ lev F L) : (Gal F ⧸ lev F L) ⧸ H) = z := fun z => by
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
  have hs1 : ∀ t ∈ s, t ∈ Gal F := fun t ht => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ht
    exact SetLike.coe_mem _
  have hs2 : ∀ g ∈ Gal F, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ Gal E := by
    rw [hGE]
    intro g hg
    let z : (Gal F ⧸ lev F L) ⧸ H := ((⟨g, hg⟩ : Gal F) : Gal F ⧸ lev F L)
    refine ⟨rep z, ⟨Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩, (inK _ ⟨g, hg⟩).2 (productAndInducedReps z)⟩, ?_⟩
    rintro t ⟨ht, hk⟩
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 ht
    rw [show z' = z from (productAndInducedReps z').symm.trans ((inK _ ⟨g, hg⟩).1 hk)]
  let T : Gal F ⧸ lev F L → Gal F ⧸ lev F L → ℂ := fun γ y => if h : y⁻¹ * γ * y ∈ H then (ξ ⟨_, h⟩ : ℂ) else 0
  have Th : ∀ γ y, ∀ h ∈ H, T γ (y * h) = T γ y := fun γ y h hh => by
    by_cases hy : y⁻¹ * γ * y ∈ H
    · have hy' : (y * h)⁻¹ * γ * (y * h) ∈ H := by
        convert mul_mem (mul_mem (inv_mem hh) hy) hh using 1
        group
      simp only [T, dif_pos hy, dif_pos hy']
      have e : (⟨_, hy'⟩ : H) = ⟨h, hh⟩⁻¹ * ⟨_, hy⟩ * ⟨h, hh⟩ := Subtype.ext (by
        show _ = h⁻¹ * _ * h
        group)
      rw [e, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    · have hy' : (y * h)⁻¹ * γ * (y * h) ∉ H := fun h' => hy (by
        convert mul_mem (mul_mem hh h') (inv_mem hh) using 1
        group)
      simp only [T, dif_neg hy, dif_neg hy']
  have formula : ∀ g : Gal F, (∑ᶠ y, T g y) / (Nat.card H : ℂ) = inducedTrace₂ E η s g := fun g => by
    have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have bij : Function.Bijective fun p : ((Gal F ⧸ lev F L) ⧸ H) × H => p.1.out * (p.2 : Gal F ⧸ lev F L) := by
      constructor
      · rintro ⟨a, x⟩ ⟨b, y⟩ e
        have hab : a = b := by
          have h1 := congrArg (fun t => ((t : Gal F ⧸ lev F L) : (Gal F ⧸ lev F L) ⧸ H)) e
          simpa [QuotientGroup.mk_mul_of_mem _ x.2, QuotientGroup.mk_mul_of_mem _ y.2] using h1
        subst hab
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
      · intro y
        obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H y
        refine ⟨((y : (Gal F ⧸ lev F L) ⧸ H), h⁻¹), ?_⟩
        show (y : (Gal F ⧸ lev F L) ⧸ H).out * _ = y
        rw [hh, Subgroup.coe_inv, mul_inv_cancel_right]
    rw [div_eq_iff hH, finsum_eq_sum_of_fintype, inducedTrace₂, Finset.sum_image fun z _ z' _ e => by
      rw [← productAndInducedReps z, ← productAndInducedReps z', Subtype.ext e], Finset.sum_mul,
      ← bij.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : ∀ h : H, T g (z.out * (h : Gal F ⧸ lev F L)) = T g z.out := fun h => Th _ _ _ h.2
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    congr 1
    have hc : ((z.out.out⁻¹ * g * z.out.out : Gal F) : Gal F ⧸ lev F L) = z.out⁻¹ * g * z.out := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']
    rw [hGE]
    by_cases hy : (rep z)⁻¹ * g * rep z ∈ K
    · have hy2 : z.out⁻¹ * (g : Gal F ⧸ lev F L) * z.out ∈ H := hc ▸ ((hK _).1 hy).2
      rw [if_pos hy, ηt _ hy]
      simp only [T, dif_pos hy2]
      exact congrArg (fun x : H => (ξ x : ℂ)) (Subtype.ext hc.symm)
    · rw [if_neg hy]
      exact dif_neg fun h' => hy ((hK _).2 ⟨(z.out.out⁻¹ * g * z.out.out).2, hc.symm ▸ h'⟩)
  refine ⟨E, η, s, hFE, hEL, artin_of_inv hEL η ηm η1, η1, hs1, hs2, formula, fun f hf => ?_⟩
  let fq : Gal F ⧸ lev F L → ℂ := fun x => f (x.out : AbsGaloisRat)
  have hfq : ∀ g : Gal F, fq g = f g := fun g => by
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (lev F L) g
    simp only [fq, hl, Subgroup.coe_mul]
    exact hf.1 _ g.2 _ l.2
  have hcl : ∀ x y : Gal F ⧸ lev F L, fq (y * x * y⁻¹) = fq x := fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hfq, hfq]
    exact hf.2 _ a.2 _ b.2
  have h1 : ∀ x : Gal F ⧸ lev F L, inducedTrace₂ E η s (x.out : AbsGaloisRat) * f (x.out : AbsGaloisRat) = (∑ y, T x y) / (Nat.card H : ℂ) * fq x := fun x => by
    rw [← formula x.out, QuotientGroup.out_eq', finsum_eq_sum_of_fintype]
  have h2 : ∀ y : Gal F ⧸ lev F L, ∑ x, T x y * fq x = ∑ h : H, (ξ h : ℂ) * fq h := fun y => by
    rw [← (MulAut.conj y).toEquiv.sum_comp]
    show ∑ x, T (MulAut.conj y x) y * fq (MulAut.conj y x) = _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ H)))
      fun x _ hx => ?_, Finset.sum_subtype (p := (· ∈ H)) (Finset.univ.filter (· ∈ H)) (by simp) fun x => T (MulAut.conj y x) y * fq (MulAut.conj y x)]
    · refine Finset.sum_congr rfl fun h _ => ?_
      have e : y⁻¹ * MulAut.conj y (h : Gal F ⧸ lev F L) * y = h := by
        rw [MulAut.conj_apply]
        group
      rw [MulAut.conj_apply, hcl]
      simp only [T, MulAut.conj_apply] at e ⊢
      rw [dif_pos (e.symm ▸ h.2)]
      exact congrArg (fun x : H => (ξ x : ℂ) * fq h) (Subtype.ext e)
    · have e : y⁻¹ * MulAut.conj y x * y = x := by
        rw [MulAut.conj_apply]
        group
      have hx' : x ∉ H := by simpa using hx
      show T (MulAut.conj y x) y * fq (MulAut.conj y x) = 0
      simp only [T]
      rw [dif_neg (by rw [e]; exact hx'), zero_mul]
  haveI := lev_fin E L
  haveI := Fintype.ofFinite (Gal E ⧸ lev E L)
  have φm : ∀ x : Gal E, (x : AbsGaloisRat) ∈ K := fun x => hGE ▸ x.2
  let q : Gal E ⧸ lev E L → H := fun x => ⟨_, ((hK _).1 (φm x.out)).2⟩
  have qb : Function.Bijective q := by
    constructor
    · intro a b hab
      rw [← a.out_eq, ← b.out_eq]
      have h4 := QuotientGroup.eq.1 (congrArg Subtype.val hab)
      exact QuotientGroup.eq.2 (show ((a.out : AbsGaloisRat))⁻¹ * (b.out : AbsGaloisRat) ∈ Gal L from h4)
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      have ha : (a : AbsGaloisRat) ∈ Gal E := hGE ▸ (hK _).2 ⟨a.2, hx⟩
      refine ⟨((⟨a, ha⟩ : Gal E) : Gal E ⧸ lev E L), Subtype.ext (QuotientGroup.eq.2 ?_)⟩
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨a, ha⟩ : Gal E) : Gal E ⧸ lev E L))
      exact this
  simp only [avg, finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Nat.card_congr (Equiv.ofBijective q qb)]
  have h3 : ∑ x : Gal E ⧸ lev E L, (η (x.out : AbsGaloisRat)).val.trace * f (x.out : AbsGaloisRat) = ∑ h : H, (ξ h : ℂ) * fq h := by
    refine Fintype.sum_bijective q qb _ _ fun x => ?_
    rw [ηt _ (φm x.out)]
    exact congrArg _ (hfq ⟨_, ((hK _).1 (φm x.out)).1⟩).symm
  rw [h3]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hΓ : (Nat.card (Gal F ⧸ lev F L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  field_simp

end ArtinGaloisProofs.ArtinFiniteLevels
end

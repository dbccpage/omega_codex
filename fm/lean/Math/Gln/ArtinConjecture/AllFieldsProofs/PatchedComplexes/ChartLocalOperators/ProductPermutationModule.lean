import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartLocalHeckeOperators.Aux

section abstract
open ArtinAllFields.Loc
variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] {J : Subgroup G}

theorem eqv_ext {T T' : (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J →₀ Λ} (h : ApartmentLocalization.Eqv T) (h' : ApartmentLocalization.Eqv T')
    (e : T (Finsupp.single ((1 : G) : G ⧸ J) 1) = T' (Finsupp.single ((1 : G) : G ⧸ J) 1)) : T = T' := by
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H z =>
  have k : Finsupp.single (z : G ⧸ J) (1 : Λ) = (Finsupp.single ((1 : G) : G ⧸ J) (1 : Λ)).mapDomain (z • ·) := by
    rw [Finsupp.mapDomain_single, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [k, h, h', e]

theorem hecke_mul_of_two_factors (π π' : G →* G) (hJ : ∀ a ∈ J, π a ∈ J) (hJ' : ∀ a ∈ J, π' a ∈ J)
    (ip : ∀ a, π (π a) = π a) (ip' : ∀ a, π' (π' a) = π' a) (z : ∀ a, π (π' a) = 1) (z' : ∀ a, π' (π a) = 1)
    (c : ∀ u b, π u = 1 → Commute u (π b)) (c' : ∀ u b, π' u = 1 → Commute u (π' b))
    {x y : G} (hx : π x = x) (hy : π' y = y)
    (fx : (MulAction.orbit J (x : G ⧸ J)).Finite) (fy : (MulAction.orbit J (y : G ⧸ J)).Finite) :
    hk Λ J J (x * y) = hk Λ J J y ∘ₗ hk Λ J J x := by
  refine eqv_ext (ApartmentLocalization.hecke_equivariant _ _ _) ((ApartmentLocalization.hecke_equivariant _ _ _).comp (ApartmentLocalization.hecke_equivariant _ _ _)) ?_
  have rep : ∀ (ρ : G →* G), (∀ a ∈ J, ρ a ∈ J) → (∀ a, ρ (ρ a) = ρ a) → (∀ u b, ρ u = 1 → Commute u (ρ b)) → ∀ w, ρ w = w →
      ∀ u ∈ MulAction.orbit J (w : G ⧸ J), ∃ a ∈ J, ((ρ a * w : G) : G ⧸ J) = u := by
    rintro ρ h i k w hw _ ⟨⟨a, ha⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    change _ = ((a * w : G) : G ⧸ J)
    have k' := k ((ρ a)⁻¹ * a) w (by rw [map_mul, map_inv, i, inv_mul_cancel])
    rw [hw] at k'
    refine QuotientGroup.eq.2 ?_
    have : (ρ a * w)⁻¹ * (a * w) = (ρ a)⁻¹ * a := by
      calc (ρ a * w)⁻¹ * (a * w) = w⁻¹ * (((ρ a)⁻¹ * a) * w) := by group
        _ = (ρ a)⁻¹ * a := by rw [k'.eq, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem (h a ha)) ha
  choose! a ha ea using rep π hJ ip c x hx
  choose! b hb eb using rep π' hJ' ip' c' y hy
  have pr (u : G ⧸ J) : π (π (a u) * x) = π (a u) * x := by rw [map_mul, ip, hx]
  have pr' (v : G ⧸ J) : π' (π' (b v) * y) = π' (b v) * y := by rw [map_mul, ip', hy]
  have pz (v : G ⧸ J) : π (π' (b v) * y) = 1 := by rw [← pr', z]
  have pz' (u : G ⧸ J) : π' (π (a u) * x) = 1 := by rw [← pr, z']
  let F : (G ⧸ J) × (G ⧸ J) → G ⧸ J := fun q => (π (a q.1) * x) • q.2
  have FE : ∀ u, ∀ v ∈ MulAction.orbit J (y : G ⧸ J), F (u, v) = ((π (a u) * x * (π' (b v) * y) : G) : G ⧸ J) := by
    intro u v hv
    simp only [F]
    conv_lhs => rw [← eb v hv]
    rfl
  have inj : Set.InjOn F (MulAction.orbit J (x : G ⧸ J) ×ˢ MulAction.orbit J (y : G ⧸ J)) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩ e
    rw [FE u v hv, FE u' v' hv', QuotientGroup.eq] at e
    have key : u = u' := by
      have := hJ _ e
      rw [map_mul, map_inv, map_mul π (π (a u) * x), map_mul π (π (a u') * x), pz, pz, pr, pr, mul_one, mul_one] at this
      rw [← ea u hu, ← ea u' hu']
      exact QuotientGroup.eq.2 this
    have key' : v = v' := by
      have := hJ' _ e
      rw [map_mul, map_inv, map_mul π' (π (a u) * x), map_mul π' (π (a u') * x), pz', pz', pr', pr', one_mul, one_mul] at this
      rw [← eb v hv, ← eb v' hv']
      exact QuotientGroup.eq.2 this
    rw [key, key']
  have img : MulAction.orbit J ((x * y : G) : G ⧸ J) =
      F '' (MulAction.orbit J (x : G ⧸ J) ×ˢ MulAction.orbit J (y : G ⧸ J)) := by
    ext q
    constructor
    · rintro ⟨⟨d, hd⟩, rfl⟩
      have du : ((d * x : G) : G ⧸ J) ∈ MulAction.orbit J (x : G ⧸ J) := ⟨⟨d, hd⟩, rfl⟩
      have dv : ((d * y : G) : G ⧸ J) ∈ MulAction.orbit J (y : G ⧸ J) := ⟨⟨d, hd⟩, rfl⟩
      refine ⟨(((d * x : G) : G ⧸ J), ((d * y : G) : G ⧸ J)), ⟨du, dv⟩, ?_⟩
      change F (((d * x : G) : G ⧸ J), ((d * y : G) : G ⧸ J)) = ((d * (x * y) : G) : G ⧸ J)
      rw [FE _ _ dv]
      let r := (π' d)⁻¹ * (π d)⁻¹ * d
      have hr : r ∈ J := mul_mem (mul_mem (inv_mem (hJ' d hd)) (inv_mem (hJ d hd))) hd
      have r1 : π r = 1 := by simp [r, z, ip]
      have r2 : π' r = 1 := by simp [r, z', ip']
      have rx : Commute r x := hx ▸ c r x r1
      have ry : Commute r y := hy ▸ c' r y r2
      have ed : π d * π' d * r = d := by simp [r, mul_assoc]
      have xy' : Commute (π' d) x := hx ▸ c (π' d) x (z d)
      have eu := QuotientGroup.eq.1 (ea _ du)
      have ev := QuotientGroup.eq.1 (eb _ dv)
      have hu := hJ _ eu
      have hv := hJ' _ ev
      rw [map_mul, map_inv, pr, map_mul π d, hx] at hu
      rw [map_mul, map_inv, pr', map_mul π' d, hy] at hv
      refine QuotientGroup.eq.2 ?_
      have cm : Commute (π' (b ((d * y : G) : G ⧸ J)) * y) ((π (a ((d * x : G) : G ⧸ J)) * x)⁻¹ * (π d * x)) := by
        have h1 := c (π' (b ((d * y : G) : G ⧸ J)) * y) ((π (a ((d * x : G) : G ⧸ J)) * x)⁻¹ * (π d * x)) (pz _)
        rwa [map_mul, map_inv, pr, map_mul π (π d), ip, hx] at h1
      generalize π (a ((d * x : G) : G ⧸ J)) * x = A at hu cm ⊢
      generalize π' (b ((d * y : G) : G ⧸ J)) * y = B at hv cm ⊢
      have : (A * B)⁻¹ * (d * (x * y)) = A⁻¹ * (π d * x) * (B⁻¹ * (π' d * y)) * r := by
        have step : d * (x * y) = π d * x * (π' d * y) * r := by
          conv_lhs => rw [← ed]
          calc π d * π' d * r * (x * y) = π d * π' d * ((r * x) * y) := by group
            _ = π d * π' d * (x * (r * y)) := by rw [rx.eq]; simp only [mul_assoc]
            _ = π d * (π' d * x) * (y * r) := by rw [ry.eq]; group
            _ = π d * x * (π' d * y) * r := by rw [xy'.eq]; group
        calc (A * B)⁻¹ * (d * (x * y)) = B⁻¹ * (A⁻¹ * (π d * x)) * (π' d * y) * r := by rw [step]; group
          _ = A⁻¹ * (π d * x) * (B⁻¹ * (π' d * y)) * r := by rw [cm.inv_left.eq]; group
      rw [this]
      exact mul_mem (mul_mem hu hv) hr
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [FE u v hv]
      refine ⟨⟨π (a u) * π' (b v), mul_mem (hJ _ (ha u hu)) (hJ' _ (hb v hv))⟩, ?_⟩
      change ((π (a u) * π' (b v) * (x * y) : G) : G ⧸ J) = _
      have xy' : Commute (π' (b v)) x := hx ▸ c (π' (b v)) x (z _)
      refine congrArg _ ?_
      calc π (a u) * π' (b v) * (x * y) = π (a u) * (π' (b v) * x) * y := by group
        _ = _ := by rw [xy'.eq]; group
  rw [LinearMap.comp_apply, hecke_single₂, hecke_single₂, img, finsum_mem_image inj]
  simp only [one_smul]
  rw [finsum_mem_eq_finite_toFinset_sum _ fx, map_sum, finsum_mem_eq_finite_toFinset_sum _ (fx.prod fy),
    Set.Finite.toFinset_prod fx fy |>.symm, Finset.sum_product]
  refine Finset.sum_congr rfl fun u hu => ?_
  conv_rhs => rw [← ea u (fx.mem_toFinset.1 hu)]
  rw [hecke_single₂, finsum_mem_eq_finite_toFinset_sum _ fy]

variable {H : Type} [Group H] {I : Subgroup H} (L : H →* G)

def onQuot (hI : ∀ h ∈ I, L h ∈ J) : H ⧸ I → G ⧸ J :=
  Quotient.lift (fun h => (L h : G ⧸ J)) fun a b e => QuotientGroup.eq.2 (by
    rw [← map_inv, ← map_mul]; exact hI _ (QuotientGroup.leftRel_apply.1 e))

theorem onQuot_mk (hI : ∀ h ∈ I, L h ∈ J) (h : H) : onQuot L hI (h : H ⧸ I) = (L h : G ⧸ J) := rfl

theorem onQuot_injective (hI : ∀ h ∈ I, L h ∈ J) (hI' : ∀ h, L h ∈ J → h ∈ I) : Function.Injective (onQuot L hI) := by
  intro u v e
  induction u using QuotientGroup.induction_on with | H u =>
  induction v using QuotientGroup.induction_on with | H v =>
  rw [onQuot_mk, onQuot_mk, QuotientGroup.eq, ← map_inv, ← map_mul] at e
  exact QuotientGroup.eq.2 (hI' _ e)

theorem orbit_eq (hI : ∀ h ∈ I, L h ∈ J) (dec : ∀ a ∈ J, ∀ h, ∃ b ∈ I, ((a * L h : G) : G ⧸ J) = (L (b * h) : G ⧸ J)) (h : H) :
    MulAction.orbit J (L h : G ⧸ J) = onQuot L hI '' MulAction.orbit I (h : H ⧸ I) := by
  ext q
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨b, hb, e⟩ := dec a ha h
    exact ⟨((b * h : H) : H ⧸ I), ⟨⟨b, hb⟩, rfl⟩, e.symm⟩
  · rintro ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    exact ⟨⟨L b, hI b hb⟩, congrArg _ (map_mul L b h).symm⟩

theorem hecke_mapDomain_onQuot (hI : ∀ h ∈ I, L h ∈ J) (hI' : ∀ h, L h ∈ J → h ∈ I)
    (dec : ∀ a ∈ J, ∀ h, ∃ b ∈ I, ((a * L h : G) : G ⧸ J) = (L (b * h) : G ⧸ J))
    {h : H} (fin : (MulAction.orbit I (h : H ⧸ I)).Finite) (f : H ⧸ I →₀ Λ) :
    hk Λ J J (L h) (f.mapDomain (onQuot L hI)) = (hk Λ I I h f).mapDomain (onQuot L hI) := by
  suffices k : hk Λ J J (L h) ∘ₗ Finsupp.lmapDomain Λ Λ (onQuot L hI) = Finsupp.lmapDomain Λ Λ (onQuot L hI) ∘ₗ hk Λ I I h from
    LinearMap.congr_fun k f
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H z =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, onQuot_mk, hecke_single₂]
  rw [orbit_eq L hI dec, finsum_mem_image (onQuot_injective L hI hI').injOn, finsum_mem_eq_finite_toFinset_sum _ fin,
    finsum_mem_eq_finite_toFinset_sum _ fin, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.mapDomain_single]
  induction u using QuotientGroup.induction_on with | H u =>
  exact congrArg (Finsupp.single · 1) (congrArg _ (map_mul L z u).symm)

theorem hecke_map_mul (hI : ∀ h ∈ I, L h ∈ J) (hI' : ∀ h, L h ∈ J → h ∈ I)
    (dec : ∀ a ∈ J, ∀ h, ∃ b ∈ I, ((a * L h : G) : G ⧸ J) = (L (b * h) : G ⧸ J))
    (fin : ∀ h : H, (MulAction.orbit I (h : H ⧸ I)).Finite) {x y : H}
    (mul : hk Λ I I (x * y) = hk Λ I I y ∘ₗ hk Λ I I x) :
    hk Λ J J (L (x * y)) = hk Λ J J (L y) ∘ₗ hk Λ J J (L x) := by
  refine eqv_ext (ApartmentLocalization.hecke_equivariant _ _ _) ((ApartmentLocalization.hecke_equivariant _ _ _).comp (ApartmentLocalization.hecke_equivariant _ _ _)) ?_
  have e : Finsupp.single ((1 : G) : G ⧸ J) (1 : Λ) = (Finsupp.single ((1 : H) : H ⧸ I) (1 : Λ)).mapDomain (onQuot L hI) := by
    rw [Finsupp.mapDomain_single, onQuot_mk, map_one]
  rw [LinearMap.comp_apply, e, hecke_mapDomain_onQuot L hI hI' dec (fin _), hecke_mapDomain_onQuot L hI hI' dec (fin _), hecke_mapDomain_onQuot L hI hI' dec (fin _), mul]
  rfl

end abstract

section adelic
open CategoryTheory ArtinAllFields.EF.Sh ArtinAllFields.Cx
open ArtinAllFields.Top.PrincipalSeries₂ (cmp_ext cmp_part cmp_loc_self cmp_loc_ne)
variable {p N : ℕ} {K R ι : Type} [Field K] [NumberField K] [CommRing R] {g : ι → Gen K}

theorem ext_localComponent {x y : GA K N} (h : ∀ v : Pl K, atPlace₂ v x = atPlace₂ v y) : x = y := cmp_ext h

theorem atPlace_part_apply (v : Pl K) (T : Set (Pl K)) (a : GA K N) : atPlace₂ v (part T a) = if v ∈ T then atPlace₂ v a else 1 := cmp_part a

theorem localComponent_part_self (v : Pl K) (a : GA K N) : atPlace₂ v (part {v} a) = atPlace₂ v a := by rw [atPlace_part_apply, if_pos (Set.mem_singleton v)]

theorem localComponent_part_of_ne {v w : Pl K} (ne : v ≠ w) (a : GA K N) : atPlace₂ v (part {w} a) = 1 := by
  rw [atPlace_part_apply, if_neg (fun h => ne (Set.mem_singleton_iff.1 h))]

def locHom (w : Pl K) : GL (Fin N) (w.adicCompletion K) →* GA K N where
  toFun h := ArithmeticGroupCohomology.localToAdelicGL w h
  map_one' := ext_localComponent fun v => by
    rcases eq_or_ne v w with rfl | ne
    · exact (cmp_loc_self (1 : GL (Fin N) (v.adicCompletion K))).trans (map_one (atPlace₂ v)).symm
    · exact (cmp_loc_ne ne (1 : GL (Fin N) (w.adicCompletion K))).trans (map_one (atPlace₂ v)).symm
  map_mul' a b := ext_localComponent fun v => by
    rw [map_mul]

theorem localComponent_locHom_self (w : Pl K) (h : GL (Fin N) (w.adicCompletion K)) : atPlace₂ w (locHom w h) = h := cmp_loc_self h

theorem localComponent_locHom_of_ne {v w : Pl K} (ne : v ≠ w) (h : GL (Fin N) (w.adicCompletion K)) : atPlace₂ v (locHom w h) = 1 :=
  cmp_loc_ne ne h

theorem locHom_localComponent (w : Pl K) (a : GA K N) : locHom w (atPlace₂ w a) = part {w} a := ext_localComponent fun v => by
  rcases eq_or_ne v w with rfl | ne
  · rw [localComponent_locHom_self, localComponent_part_self]
  · rw [localComponent_locHom_of_ne ne, localComponent_part_of_ne ne]

theorem commute_part {w : Pl K} {u : GA K N} (b : GA K N) (h : part {w} u = 1) : Commute u (part {w} b) := ext_localComponent fun v => by
  rw [map_mul, map_mul]
  rcases eq_or_ne v w with rfl | ne
  · rw [← localComponent_part_self v u, h, map_one, one_mul, mul_one]
  · rw [localComponent_part_of_ne ne, mul_one, one_mul]

theorem mem_iwahoriLevel_iff_atPlace_powUnits {x : GA K N} : x ∈ iwQ p N g ↔
    ∀ j, atPlace₂ (g j).w x ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) ((ArtinAllFields.Loc.units _).map (powMonoidHom (p ^ depth p (g j).w))) := by
  simp only [iwQ, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem part_singleton_mem_iwahoriLevel (w : Pl K) {x : GA K N} (hx : x ∈ iwQ p N g) : part {w} x ∈ iwQ p N g := mem_iwahoriLevel_iff_atPlace_powUnits.2 fun i => by
  rw [atPlace_part_apply]
  split_ifs
  · exact mem_iwahoriLevel_iff_atPlace_powUnits.1 hx i
  · exact one_mem _

section one
variable (inj : Function.Injective fun j => (g j).w) (j : ι)
include inj

theorem locHom_mem_iff (h : GL (Fin N) ((g j).w.adicCompletion K)) : locHom (g j).w h ∈ iwQ p N g ↔
    h ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) ((ArtinAllFields.Loc.units _).map (powMonoidHom (p ^ depth p (g j).w))) := by
  rw [mem_iwahoriLevel_iff_atPlace_powUnits]
  refine ⟨fun k => by simpa only [localComponent_locHom_self] using k j, fun k i => ?_⟩
  rcases eq_or_ne i j with rfl | ne
  · rwa [localComponent_locHom_self]
  · rw [localComponent_locHom_of_ne (inj.ne ne)]; exact one_mem _

omit inj in
theorem exists_local_iwahori_coset_eq (a : GA K N) (ha : a ∈ iwQ p N g) (h : GL (Fin N) ((g j).w.adicCompletion K)) :
    ∃ b ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) ((ArtinAllFields.Loc.units _).map (powMonoidHom (p ^ depth p (g j).w))),
      ((a * locHom (g j).w h : GA K N) : GA K N ⧸ iwQ p N g) = (locHom (g j).w (b * h) : GA K N ⧸ iwQ p N g) := by
  refine ⟨_, mem_iwahoriLevel_iff_atPlace_powUnits.1 ha j, QuotientGroup.eq.2 ?_⟩
  rw [map_mul, locHom_localComponent]
  have k : Commute ((part {(g j).w} a)⁻¹ * a) (part {(g j).w} (locHom (g j).w h)) :=
    commute_part _ (ext_localComponent fun v => by
      rcases eq_or_ne v (g j).w with rfl | ne
      · rw [localComponent_part_self, map_mul, map_inv, localComponent_part_self, inv_mul_cancel, map_one]
      · rw [localComponent_part_of_ne ne, map_one])
  rw [← locHom_localComponent _ (locHom _ h), localComponent_locHom_self] at k
  have := inv_mem (mul_mem (inv_mem (part_singleton_mem_iwahoriLevel (p := p) (g j).w ha)) ha)
  convert this using 1
  calc (a * locHom (g j).w h)⁻¹ * (part {(g j).w} a * locHom (g j).w h)
      = (locHom (g j).w h)⁻¹ * (((part {(g j).w} a)⁻¹ * a)⁻¹ * locHom (g j).w h) := by group
    _ = ((part {(g j).w} a)⁻¹ * a)⁻¹ := by rw [k.inv_left.eq, inv_mul_cancel_left]

theorem finite_orbit (tame : ArtinAllFields.Loc.IsTame ((ArtinAllFields.Loc.units ((g j).w.adicCompletion K)).map (powMonoidHom (p ^ depth p (g j).w))))
    {x : GA K N} (hx : part {(g j).w} x = x) : (MulAction.orbit (iwQ p N g) (x : GA K N ⧸ iwQ p N g)).Finite := by
  rw [← hx, ← locHom_localComponent, orbit_eq _ (fun h => (locHom_mem_iff inj j h).2) (exists_local_iwahori_coset_eq j)]
  exact (ArtinAllFields.Loc.finite_orbit tame (ArtinAllFields.Loc.iwahori_le_maxCompact tame) le_rfl _).image _

end one

theorem coe_hecke_hom (J : Subgroup (GA K N)) (x : GA K N) : ⇑(hk N R J x).hom = ⇑(ArtinAllFields.Loc.hk R J J x) := by
  unfold hk lin
  have ex : ∃ φ : perm R J ⟶ perm R J, ⇑φ.hom = ⇑(ArtinAllFields.Loc.hk R J J x) :=
    ⟨Rep.ofHom ⟨ArtinAllFields.Loc.hk R J J x, fun a => LinearMap.ext fun f => ArtinAllFields.Loc.hecke_mapDomain_smul J J x a f⟩, rfl⟩
  rw [dif_pos ex]
  exact ex.choose_spec

theorem hecke_eq_comp_of_linearMap_comp {J : Subgroup (GA K N)} {x y z : GA K N}
    (h : ArtinAllFields.Loc.hk R J J z = ArtinAllFields.Loc.hk R J J y ∘ₗ ArtinAllFields.Loc.hk R J J x) : hk N R J z = hk N R J x ≫ hk N R J y := by
  apply Rep.hom_ext
  apply DFunLike.coe_injective
  funext f
  rw [coe_hecke_hom, h, LinearMap.comp_apply, Rep.hom_comp]
  show _ = (hk N R J y).hom ((hk N R J x).hom f)
  rw [coe_hecke_hom, coe_hecke_hom]

end adelic
end ArtinAllFieldsProofs.ChartLocalHeckeOperators.Aux

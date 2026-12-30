import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TateTwists
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.PairingComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology PadicPeriodWeights
open PadicHodge (Γ Qp epsL)
open Tate (Loc localInvariantCoeff IsTateTwistTwoCocycle IsTate)
variable {p : ℕ} [hp : Fact p.Prime] {H N : Subgroup (Γ p)} {χ ν : Γ p → (Qp p)ˣ} {c h : Γ p → Qp p} {κ : Γ p → Γ p → Qp p}

scoped instance cnl : CA.IsCNL ℤ_[p] := {}

abbrev zq : ℤ_[p] →+* Qp p := algebraMap _ _
theorem norm_padicInt_embedding₂ (a : ℤ_[p]) : ‖zq a‖ = ‖a‖ := norm_algebraMap' (Qp p) (a : ℚ_[p])
theorem isometry_padicInt_embedding : Isometry (zq (p := p)) := AddMonoidHomClass.isometry_of_norm _ norm_padicInt_embedding₂
theorem ep_padicInt_eq_eps (g : 𝔾 p) : Tate.ep ℤ_[p] g = ArtinSoluble.eps p g := Tate.ep_eq_map_eps PadicInt.p_nonunit (.id _) g

theorem ContinuousOnInFiniteExtension.field (f : ContinuousOnInFiniteExtension H h) : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, h g ∈ E := by
  obtain ⟨E, d, l⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 f.2
  exact ⟨E, d, fun g hg => InfiniteGalois.fixedField_fixingSubgroup E ▸ fun u => l u.2 g hg⟩

theorem ContinuousOnInFiniteExtension.isCont (ho : IsOpen (H : Set (Γ p))) (f : ContinuousOnInFiniteExtension H h) : IsCont ℤ_[p] fun g : H => h g := by
  obtain ⟨E, d, m⟩ := f.field
  have := compactSpace ho
  have : FiniteDimensional ℚ_[p] E.toSubmodule := d
  exact isCont_of_mem E.toSubmodule f.1.restrict fun g => m g g.2

variable (H) in
def Two : Submodule (Qp p) (Γ p → Γ p → Qp p) where
  carrier := {κ | (IsCont ℤ_[p] fun x : H × H => κ x.1 x.2) ∧ ∀ a b d : H, κ (a * b) d + κ a b = epsL a.1 * κ b d + κ a (b * d)}
  zero_mem' := ⟨.const 0, by simp⟩
  add_mem' h k := ⟨h.1.add k.1, fun a b d => by simp only [Pi.add_apply]; linear_combination h.2 a b d + k.2 a b d⟩
  smul_mem' r _ h := ⟨h.1.const_smul r, fun a b d => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * h.2 a b d⟩

theorem two_mono (h : κ ∈ Two H) (l : N ≤ H) : κ ∈ Two N :=
  ⟨h.1.comp ((continuous_inclusion l).prodMap (continuous_inclusion l)), fun a b d => h.2 ⟨a, l a.2⟩ ⟨b, l b.2⟩ ⟨d, l d.2⟩⟩

def cupRight (h : Γ p → Qp p) : (Γ p → Qp p) →ₗ[Qp p] Γ p → Γ p → Qp p where
  toFun c a b := (h (a * b) - h a) * c a
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]
theorem cupRight_apply (a b) : cupRight h c a b = (h (a * b) - h a) * c a := rfl

theorem cup_mem (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (hc : c ∈ Z1 H (ofChar (epsL / χ))) (hh : h ∈ Z1 H (ofChar χ)) : cupRight h c ∈ Two H := by
  have a := (continuousOnInFiniteExtension_cocycle ho hχ hh).isCont ho
  refine ⟨((a.comp continuous_mul).sub (a.comp continuous_fst)).mul (((continuousOnInFiniteExtension_cocycle ho (char_div isChar_eps hχ) hc).isCont ho).comp continuous_fst),
    fun a b d => ?_⟩
  simp only [cupRight_apply, (mem_cocycles_ofChar_iff.1 hh).1, (mem_cocycles_ofChar_iff.1 hc).1, hχ.1, a.2, b.2, d.2, H.mul_mem, Pi.div_apply, Units.val_div_eq_div_val, Units.val_mul]
  have := (χ a).ne_zero
  field_simp; ring

theorem cocycle_unit {A R G : Type} [CommRing A] [CommRing R] [Algebra A R] [Group G] [TopologicalSpace G] (r : MatRep G Unit R) (h : G → R) :
    (IsContCocycle A r.lin ∅ fun g _ => h g) ↔ (∀ a b, h (a * b) = h a + r a () () * h b) ∧ IsCont A h :=
  ⟨fun c => ⟨fun a b => by simpa [Matrix.mulVec, dotProduct] using congrFun (c.mul a b) (), c.cont.map (LinearMap.proj ())⟩,
    fun c => ⟨fun a b => by ext; simp [Matrix.mulVec, dotProduct, c.1], c.2.map (LinearMap.pi fun _ => .id), by simp⟩⟩

variable (H) in
structure Chart where
  isOpen : IsOpen (H : Set (Γ p))
  K : LimitField p
  w : Place p
  e : Loc K.toSubgroup w ≃ₜ* H
  eps : ∀ g, (epsL (e g : Γ p) : Qp p) = zq (ArtinSoluble.eps p g : ℤ_[p])

namespace Chart
variable (E E' : Chart H)

theorem isC2_of_mem_two (h : κ ∈ Two H) : IsTateTwistTwoCocycle ℤ_[p] fun a b => κ (E.e a) (E.e b) :=
  ⟨PadicInt.p_nonunit, h.1.comp (E.e.continuous.prodMap E.e.continuous), fun a b d => by
    simpa only [map_mul, Subgroup.coe_mul, E.eps, ep_padicInt_eq_eps, Algebra.smul_def] using h.2 (E.e a) (E.e b) (E.e d)⟩

theorem exists_inv : ∃ L : Module.Dual (Qp p) _, ∀ κ ∈ Two H, L κ = localInvariantCoeff ℤ_[p] fun a b => κ (E.e a) (E.e b) :=
  (LinearMap.exists_extend (⟨⟨fun κ => localInvariantCoeff ℤ_[p] fun a b => κ.1 (E.e a) (E.e b), fun h k => (E.isC2_of_mem_two h.2).localInvariant_add (E.isC2_of_mem_two k.2)⟩,
    fun r h => (E.isC2_of_mem_two h.2).localInvariant_map (LinearMap.mulLeft _ r)⟩ : Two H →ₗ[Qp p] Qp p)).imp fun _ e κ h => LinearMap.congr_fun e ⟨κ, h⟩

def inv : Module.Dual (Qp p) (Γ p → Γ p → Qp p) := E.exists_inv.choose
theorem inv_eq (h : κ ∈ Two H) : E.inv κ = localInvariantCoeff ℤ_[p] fun a b => κ (E.e a) (E.e b) := E.exists_inv.choose_spec κ h

theorem inv_cobd (hκ : κ ∈ Two H) (f : ContinuousOnInFiniteExtension H h) (e : ∀ a ∈ H, ∀ b ∈ H, κ a b = epsL a * h b - h (a * b) + h a) : E.inv κ = 0 := by
  rw [E.inv_eq hκ, ← Tate.localInvariant_coboundary PadicInt.p_nonunit ((f.isCont E.isOpen).comp (map_continuous E.e))]
  congr 1; ext a b
  simp only [e _ (E.e a).2 _ (E.e b).2, Tate.d1, map_mul, Subgroup.coe_mul, E.eps, ep_padicInt_eq_eps, Algebra.smul_def]

theorem inv_mem (hκ : κ ∈ Two H) {M : Submodule ℤ_[p] (Qp p)} (m : E.inv κ ∈ M) : E'.inv κ ∈ M := by
  rw [inv_eq _ hκ, ← M.ker_mkQ, LinearMap.mem_ker, ← (isC2_of_mem_two _ hκ).localInvariant_map] at m ⊢
  obtain ⟨u, c, e⟩ := ((E.isC2_of_mem_two hκ).map _).exists_d1 m
  rw [← Tate.localInvariant_coboundary PadicInt.p_nonunit (c.comp ((map_continuous E.e.symm).comp (map_continuous E'.e))).neg]
  congr 1; ext a b
  have k : (ArtinSoluble.eps p (E.e.symm (E'.e a)) : ℤ_[p]) = ArtinSoluble.eps p a := isometry_padicInt_embedding.injective (by rw [← E.eps, ← E'.eps, E.e.apply_symm_apply])
  have := eq_neg_of_add_eq_zero_left (e (E.e.symm (E'.e a)) (E.e.symm (E'.e b)))
  simp only [E.e.apply_symm_apply] at this
  simp only [this, Tate.d1, ep_padicInt_eq_eps, k, Function.comp_apply, map_mul, smul_neg]; abel

theorem exists_unit : ∃ u : ℤ_[p]ˣ, ∀ κ ∈ Two H, E'.inv κ = zq u.1 * E.inv κ := by
  have Z : ∀ κ ∈ Two H, E.inv κ = 0 → E'.inv κ = 0 := fun κ h => E.inv_mem E' h (M := ⊥)
  by_cases! h : ∀ κ ∈ Two H, E.inv κ = 0
  · exact ⟨1, fun κ k => by rw [Z κ k (h κ k), h κ k, mul_zero]⟩
  obtain ⟨κ, h, n⟩ := h
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (E.inv_mem E' h (Submodule.mem_span_singleton_self _))
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 (E'.inv_mem E h (Submodule.mem_span_singleton_self _))
  rw [Algebra.smul_def] at hu hv
  refine ⟨.mkOfMulEqOne u v (isometry_padicInt_embedding.injective (mul_right_cancel₀ n ?_)), fun μ k => mul_right_cancel₀ n ?_⟩
  · rw [map_mul, map_one]; linear_combination zq v * hu + hv
  · have := Z (E.inv κ • μ - E.inv μ • κ) (sub_mem (Submodule.smul_mem _ _ k) (Submodule.smul_mem _ _ h)) (by simp [mul_comm])
    simp only [map_sub, map_smul, smul_eq_mul, Units.val_mkOfMulEqOne] at this ⊢
    linear_combination this - E.inv μ * hu

theorem inv_conj [n : H.Normal] (s : Γ p) : ∃ v, ∀ κ ∈ Two H, ∀ μ ∈ Two H, (∀ a b, μ a b = κ (cj s a) (cj s b)) → E.inv μ = v * E.inv κ := by
  let f : H ≃ₜ* H := ⟨MulAut.conjNormal s, ((continuous_galois_conj s).comp continuous_subtype_val).subtype_mk _,
    ((continuous_galois_conj s⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨u, h⟩ := E.exists_unit ⟨E.isOpen, E.K, E.w, E.e.trans f, fun g => (congrArg Units.val (cyclotomic_conj₂ s (E.e g))).trans (E.eps g)⟩
  exact ⟨zq u.1, fun κ k μ m e => by rw [← h κ k, inv_eq _ k, inv_eq _ m]; simp only [e]; rfl⟩

def rep (hχ : IsChar H χ) : MatRep (Loc E.K.toSubgroup E.w) Unit (Qp p) := .ofChar ((hom hχ).toMonoidHom.comp E.e.toMonoidHom)
theorem rep_apply (hχ : IsChar H χ) (g) : E.rep hχ g () () = χ (E.e g) := by simp [rep, MatRep.ofChar, Units.smul_def]; rfl

theorem dual (hχ : IsChar H χ) (hc : c ∈ Z1 H (ofChar (epsL / χ))) (h0 : ∀ h ∈ Z1 H (ofChar χ), E.inv (cupRight h c) = 0) :
    c ∈ B1 H (ofChar (epsL / χ)) := by
  have t : IsTate ℤ_[p] (E.rep hχ) _ := ⟨PadicInt.p_nonunit, fun _ _ =>
    (((continuousOnInFiniteExtension_char E.isOpen hχ).isCont E.isOpen).comp (map_continuous E.e)).congr fun g => (E.rep_apply hχ g).symm, rfl⟩
  have T : ∀ g, (E.rep hχ).tate ℤ_[p] g () () = (epsL / χ : Γ p → (Qp p)ˣ) (E.e g) := fun g => by
    rw [t.apply, Matrix.smul_apply, Matrix.transpose_apply, rep_apply, map_inv, show χ (E.e g)⁻¹.1 = (χ (E.e g))⁻¹ from map_inv (hom hχ) _,
      ep_padicInt_eq_eps, Algebra.smul_def, ← E.eps, Pi.div_apply, div_eq_mul_inv, Units.val_mul]
  obtain ⟨x, e⟩ := t.symm.mem_range_cobd ((cocycle_unit _ fun g => c (E.e g)).2 ⟨fun a b => by
    rw [T, map_mul]; exact hc.1 _ (E.e a).2 _ (E.e b).2,
    ((continuousOnInFiniteExtension_cocycle E.isOpen (char_div isChar_eps hχ) hc).isCont E.isOpen).comp (map_continuous E.e)⟩) fun k hk => by
      obtain ⟨h, rfl⟩ : ∃ h : Γ p → Qp p, k = fun g _ => h (E.e g) :=
        ((Subtype.val_injective.comp E.e.injective).surjective_comp_right (k · ())).imp fun h e => funext₂ fun g _ => (congrFun e g).symm
      obtain ⟨m, k⟩ := (cocycle_unit _ _).1 hk
      have hh : h ∈ Z1 H (ofChar χ) := mem_cocycles_ofChar_iff.2 ⟨fun a ha b hb => by
        simpa only [rep_apply, map_mul, E.e.apply_symm_apply, Subgroup.coe_mul] using m (E.e.symm ⟨a, ha⟩) (E.e.symm ⟨b, hb⟩),
        continuousOn_iff_continuous_restrict.2 (E.e.toHomeomorph.comp_continuous_iff'.1 (continuous_of_isCont k))⟩
      rw [← h0 h hh, E.inv_eq (cup_mem E.isOpen hχ hc hh), Tate.pair]
      congr 1; ext a b; simp [Tate.cup, cupRight_apply]
  refine ⟨x (), fun g hg => ?_⟩
  generalize (E.rep hχ).tate ℤ_[p] = r at T e
  simpa [Matrix.mulVec, dotProduct, T, ofChar_apply] using (congrFun₂ e (E.e.symm ⟨g, hg⟩) ()).symm

end Chart

variable (p) in
structure Dec where
  v : QPlace
  char : v.char = p
  d : Γ p →ₜ* 𝔾 p
  inj : Function.Injective d
  range : d.toMonoidHom.range = (Place.ofQ p v).D
  ine : ∀ s, d s ∈ (Place.ofQ p v).I ↔ PadicHodge.Deg s 0 0
  eps : ∀ s, (epsL s : Qp p) = zq (ArtinSoluble.eps p (d s) : ℤ_[p])

instance nonempty_dec : Nonempty (Dec p) := by
  obtain ⟨j⟩ : Nonempty (Qb →+* Qp p) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] Qp p)⟩
  obtain ⟨P, m, hP, ind⟩ := (PadicHodge.trans p).ind j
  let v : QPlace := ⟨P, m⟩
  let r : Γ p →* GQ := PadicHodge.res j
  have D : ∀ x, x ∈ v.D ↔ ∃ s, r s = x := fun x => by rw [QPlace.D_eq]; exact (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ ind) x).symm
  have M := fun s => (Place.ofAbsGaloisRat_mem_D_ofQ (p := p)).2 ((D _).2 ⟨s, rfl⟩)
  have : CompactSpace (Place.ofQ p v).D := isCompact_iff_compactSpace.1 (Place.isClosed_D _).isCompact
  have e : IsClosedEmbedding fun x : (Place.ofQ p v).D => toAbsoluteGalois p x :=
    ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).isClosedEmbedding (Place.bijOn_ofQ v).1.injOn.injective
  have T : ∀ s, toAbsoluteGalois p (ofAbsGaloisRat p (r s)) = r s := by simp
  refine ⟨v, QPlace.char_eq_of_mem Fact.out hP, ⟨(ofAbsGaloisRat p).comp r, continuous_subtype_val.comp ((e.continuous_iff (f := fun s => (⟨_, M s⟩ : (Place.ofQ p v).D))).2
    (((PadicHodge.trans p).inj j).2.1.congr fun s => (T s).symm))⟩, fun a b e => ((PadicHodge.trans p).inj j).1 ((T a).symm.trans ((congrArg _ e).trans (T b))),
    le_antisymm (fun _ ⟨s, e⟩ => e ▸ M s) fun x hx => ((D _).1 ((Place.bijOn_ofQ _).1.mapsTo hx)).imp fun s e =>
      (congrArg (ofAbsGaloisRat p) e).trans (Place.ofAbsGaloisRat_toGQ_of_mem_decomposition hx),
    fun s => Place.ofAbsGaloisRat_mem_I_ofQ.trans ((PadicHodge.trans p).ine _ _ s ind), fun s => ?_⟩
  change _ = zq (cyclotomicCharacter Qb p (toAbsoluteGalois p (ofAbsGaloisRat p (r s))).toRingEquiv).1
  rw [T]; exact ((PadicHodge.trans p).eps j s).symm

theorem Dec.exists_field (D : Dec p) (ho : IsOpen (H : Set (Γ p))) : ∃ L : LimitField p, ∀ s, D.d s ∈ L ↔ s ∈ H := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.isClosed_compl.isCompact.image (map_continuous D.d)).isClosed.isOpen_compl
    fun ⟨s, h, e⟩ => h (D.inj (e.trans (map_one _).symm) ▸ H.one_mem)
  refine ⟨⟨H.map D.d.toMonoidHom ⊔ W.toSubgroup, Subgroup.isOpen_mono le_sup_right W.isOpen⟩, fun s => ⟨fun h => ?_, fun h => Subgroup.mem_sup_left ⟨s, h, rfl⟩⟩⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := Subgroup.mem_sup_of_normal_right.1 h
  exact (H.mul_mem_cancel_left (inv_mem ha)).1 (not_not.1 fun n => hW hb ⟨_, n, by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel_left ..⟩)

theorem Dec.exists_equiv (D : Dec p) (ho : IsOpen (H : Set (Γ p))) {L : LimitField p} (h : ∀ s, D.d s ∈ L ↔ s ∈ H) :
    ∃ e : Loc L.toSubgroup (Place.ofQ p D.v) ≃ₜ* H, ∀ g, D.d (e g) = g := by
  have := compactSpace ho
  let f : H ≃ₜ* Loc L.toSubgroup (Place.ofQ p D.v) := .mk' (Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (fun s : H => ⟨D.d s, D.range.le ⟨s, rfl⟩, (h s).2 s.2⟩)
      ⟨fun _ _ e => Subtype.ext (D.inj congr($e.1)), by rintro ⟨x, a, b⟩; obtain ⟨s, rfl⟩ := D.range.ge a; exact ⟨⟨s, (h s).1 b⟩, rfl⟩⟩)
    ((D.d.continuous.comp continuous_subtype_val).subtype_mk _)) fun a b => Subtype.ext (map_mul D.d a.1 b.1)
  exact ⟨f.symm, fun g => congr($(f.apply_symm_apply g).1)⟩

theorem nonempty_chart (ho : IsOpen (H : Set (Γ p))) : Nonempty (Chart H) := by
  obtain ⟨D⟩ := nonempty_dec (p := p)
  obtain ⟨L, h⟩ := D.exists_field ho
  obtain ⟨e, he⟩ := D.exists_equiv ho h
  exact ⟨ho, _, _, e, fun g => by rw [D.eps, he]⟩

theorem Chart.inv_res (E : Chart H) (F : Chart N) (l : N ≤ H) : ∃ u : ℤ_[p]ˣ, ∀ κ ∈ Two H, F.inv κ = zq u.1 * N.relIndex H * E.inv κ := by
  obtain ⟨D⟩ := nonempty_dec (p := p)
  obtain ⟨K, h⟩ := D.exists_field E.isOpen
  obtain ⟨L, le, k⟩ : ∃ L : LimitField p, L.toSubgroup ≤ K ∧ ∀ s, D.d s ∈ L ↔ s ∈ N := by
    obtain ⟨L, k⟩ := D.exists_field F.isOpen
    exact ⟨L ⊓ K, inf_le_right, fun s => by rw [OpenSubgroup.mem_inf, h, k]; exact and_iff_left_of_imp (@l s)⟩
  obtain ⟨e, he⟩ := D.exists_equiv E.isOpen h
  obtain ⟨f, hf⟩ := D.exists_equiv F.isOpen k
  obtain ⟨u, hu⟩ := E.exists_unit ⟨E.isOpen, _, _, e, fun g => by rw [D.eps, he]⟩
  obtain ⟨v, hv⟩ := Chart.exists_unit ⟨F.isOpen, _, _, f, fun g => by rw [D.eps, hf]⟩ F
  refine ⟨v * u, fun κ m => ?_⟩
  have R := (Chart.isC2_of_mem_two ⟨E.isOpen, _, _, e, fun g => by rw [D.eps, he]⟩ m).localInvariant_res le
  have I : L.toSubgroup.relIndex ((Place.ofQ p D.v).D ⊓ K) = N.relIndex H := by
    rw [← D.range, ← Subgroup.map_comap_eq, ← Subgroup.relIndex_comap]
    exact congrArg₂ _ (Subgroup.ext k) (Subgroup.ext h)
  have J : ∀ l g, (e (Subgroup.inclusion l g) : Γ p) = f g := fun l g => D.inj (by rw [he, hf]; rfl)
  rw [← Chart.inv_eq _ m, hu κ m] at R
  simp only [I, J] at R
  rw [hv κ (two_mono m l), Chart.inv_eq _ (two_mono m l)]
  refine (congrArg _ R).trans ?_
  simp only [Units.val_mul, map_mul, nsmul_eq_mul]; ring

end ArtinSoluble.P.DeRhamPeriods₂

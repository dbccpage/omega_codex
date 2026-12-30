import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Module
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace DualCharts
open CategoryTheory _root_.ArtinAllFields.Cx Sh Topology
open _root_.ArtinAllFields.EF.Op.DualOperator (dl groupDual_groupDual dl_part_comm groupDual_surjective continuous_groupDual)
variable {p N : ℕ} {K R H H' : Type} [Field K] [NumberField K] [CommRing R] [Group H] [Group H'] (θ : H' →* H) (κ : H' →* Rˣ)

def twρ (V : Rep.{0} R H) : Representation R H' V := ⟨⟨fun g => (κ g).1 • V.ρ (θ g), by simp⟩, fun _ _ => by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]⟩
@[simp] theorem twρ_apply (V g v) : twρ θ κ V g v = (κ g).1 • V.ρ (θ g) v := rfl

@[reducible] def tw : Rep.{0} R H ⥤ Rep.{0} R H' where
  obj V := .of (twρ θ κ V)
  map φ := Rep.ofHom ⟨φ.hom.toLinearMap, fun g => LinearMap.ext fun v => (φ.hom.toLinearMap.map_smul _ _).trans (congrArg ((κ g).1 • ·) (Rep.hom_comm_apply φ (θ g) v))⟩
instance : (tw θ κ).Additive := ⟨rfl⟩
instance : (tw θ κ).Linear R := ⟨fun _ _ => rfl⟩

variable (χ : GA K N →* Rˣ)

def Rel (b : GA K N × H × R) (b' : GA K N × H' × R) : Prop := b = (dl rfl b'.1, θ b'.2.1, b'.2.2 * κ b'.2.1 * χ b'.1)

variable {θ κ χ} in
theorem mem_ind {𝔅 𝔅' : Set _} (sm : ∀ᶠ x in 𝓝 1, χ x = 1) (l : ∀ b ∈ 𝔅, ∃ b' ∈ 𝔅', Rel θ κ χ b b') (r : ∀ b' ∈ 𝔅', ∃ b ∈ 𝔅, Rel θ κ χ b b') (V : Rep.{0} R H) (f : GA K N → V) :
    f ∈ indSub 𝔅' ((tw θ κ).obj V) ↔ (fun a => (χ (dl rfl a))⁻¹ • f (dl rfl a)) ∈ indSub 𝔅 V := by
  obtain ⟨f, rfl⟩ : ∃ g : GA K N → V, (fun a => χ a • g (dl rfl a)) = f := ⟨fun a => (χ (dl rfl a))⁻¹ • f (dl rfl a), by simp⟩
  simp only [groupDual_groupDual, inv_smul_smul]
  have all {P : _ → Prop} : (∀ b ∈ 𝔅, P b) ↔ ∀ b ∈ 𝔅', P (dl rfl b.1, θ b.2.1, b.2.2 * κ b.2.1 * χ b.1) :=
    ⟨fun h b m => by obtain ⟨_, m, rfl⟩ := r b m; exact h _ m, fun h b m => by obtain ⟨_, k, rfl⟩ := l b m; exact h _ k⟩
  refine and_congr ?_ (and_congr (Iff.symm (MC.OperatorDuality.eventually_nhds_one_iff_dual.trans ?_)) ?_)
  · rw [all]
    refine forall₂_congr fun b _ => Iff.symm ((groupDual_surjective rfl).forall.trans (forall_congr' fun a => (smul_left_cancel_iff (χ a)).symm.trans (Eq.congr_left (Eq.symm ?_))))
    show b.2.2 • (κ _).1 • V.ρ _ (χ _ • f _) = _
    simp only [Units.smul_def, map_smul, map_mul, Units.val_mul]; module
  · exact Filter.eventually_congr (sm.mono fun x h => (groupDual_surjective rfl).forall.trans (by simp [h]))
  have im (C : Set (GA K N)) (a) : a ∈ dl rfl '' C ↔ dl rfl a ∈ C := Set.mem_image_iff_of_inverse (groupDual_groupDual rfl rfl) (groupDual_groupDual rfl rfl)
  simp only [all]
  constructor <;> exact fun ⟨C, k, e⟩ => ⟨_, k.image (continuous_groupDual rfl), fun a => by simpa only [im, map_mul, groupDual_groupDual, smul_eq_zero_iff_eq] using e (dl rfl a)⟩

variable {T : Set (Pl K)} {J : Subgroup (GA K N)}

theorem isCompactOpenSubgroupAt_comap_dl (h : IsCompactOpenSubgroupAt T J) : IsCompactOpenSubgroupAt T (J.comap (dl rfl)) := by
  refine ⟨?_, ?_, fun j m => by simpa [dl_part_comm] using congrArg (dl rfl) (h.3 _ m)⟩
  · rw [Subgroup.coe_comap, ← Set.image_eq_preimage_of_inverse (groupDual_groupDual rfl rfl) (groupDual_groupDual rfl rfl)]; exact h.1.image (continuous_groupDual rfl)
  · exact (congrArg IsOpen (Set.ext (by simp [dl_part_comm]))).mp (h.2.preimage (continuous_groupDual rfl))

variable (J) in
abbrev twJ : Rep.{0} R J ⥤ Rep.{0} R (J.comap (dl (rfl : N = N))) := tw ((dl rfl).subgroupComap J) (χ.comp (Subgroup.subtype _))

variable (J) in
theorem exists_iso_cind_twist_natural (sm : ∀ᶠ x in 𝓝 1, χ x = 1) (at_ : ∀ g, χ (part T g) = χ g) : ∃ e : ∀ W, (tw (dl rfl) χ).obj ((compactInductionFunctor R T J).obj W) ≅ (compactInductionFunctor R T _).obj ((twJ χ J).obj W),
    ∀ {W W'} (f : W ⟶ W'), (e W).hom ≫ (compactInductionFunctor R T _).map ((twJ χ J).map f) = (tw (dl rfl) χ).map ((compactInductionFunctor R T J).map f) ≫ (e W').hom := by
  have co (g) : ((dl (rfl : N = N)).subgroupComap J g).1 = dl rfl g.1 := rfl
  have m := mem_ind (χ := χ⁻¹) (θ := (dl rfl).subgroupComap J) (κ := χ.comp (Subgroup.subtype _)) (𝔅 := {b | part T b.1 = b.2.1 ∧ b.2.2 = 1}) (𝔅' := {b | part T b.1 = b.2.1 ∧ b.2.2 = 1})
    (by simpa using sm) (fun b h => ⟨(dl rfl b.1, ⟨dl rfl b.2.1, by simp⟩, 1), by simp [← h.1, dl_part_comm], by simp [co, Rel, Prod.ext_iff, Subtype.ext_iff, h.2, ← h.1, dl_part_comm, at_]⟩)
    fun b h => ⟨_, by simp [co, h.2, ← h.1, dl_part_comm, at_], rfl⟩
  let e (W) : (compactInductionFunctor R T J).obj W ≃ₗ[R] (compactInductionFunctor R T _).obj ((twJ χ J).obj W) :=
    { toFun f := ⟨fun a => χ⁻¹ a • f.1 (dl rfl a), (m W _).2 (by simp only [groupDual_groupDual, inv_smul_smul]; exact f.2)⟩
      invFun f := ⟨_, (m W f.1).1 f.2⟩
      map_add' _ _ := Subtype.ext (funext fun _ => smul_add ..)
      map_smul' c f := Subtype.ext (funext fun a => smul_comm (χ⁻¹ a) c (f.1 _))
      left_inv _ := Subtype.ext (by simp)
      right_inv _ := Subtype.ext (by simp) }
  refine ⟨fun W => Rep.mkIso (.mk (e W) fun g => LinearMap.ext fun f => Subtype.ext (funext fun a => ?_)), fun f => ?_⟩
  · show χ⁻¹ a • χ g • f.1 ((dl rfl g)⁻¹ * dl rfl a) = χ⁻¹ (g⁻¹ * a) • f.1 (dl rfl (g⁻¹ * a))
    simp [smul_smul, mul_comm]
  · exact Rep.hom_ext (DFunLike.ext _ _ fun _ => Subtype.ext (funext fun a => f.hom.toLinearMap.map_smul (χ⁻¹ a).1 _))

variable (J) in
theorem near {P : GA K N → Prop} {Q : J → Prop} (a : ∀ᶠ x in 𝓝 1, P x) (b : ∀ᶠ x in 𝓝 1, Q x) : ∀ᶠ g : J.comap (dl (rfl : N = N)) in 𝓝 1, P g ∧ Q ((dl rfl).subgroupComap J g) :=
  have c : Continuous ((dl (rfl : N = N)).subgroupComap J) := ((continuous_groupDual rfl).comp continuous_subtype_val).subtype_mk _
  ((continuous_subtype_val.tendsto (1 : J.comap (dl (rfl : N = N)))).eventually a).and ((c.tendsto' 1 1 (map_one _)).eventually b)

variable {R : ℕ → Type} [∀ j, CommRing (R j)] {π : Tower N K R} {χ : ∀ i : StageIndex₂, GA K N →* (R i.1)ˣ} (sm : ∀ i, ∀ᶠ x in 𝓝 1, χ i x = 1) (at_ : ∀ i g, χ i (part T g) = χ i g)
include sm at_

theorem isTest (h : IsTest p T π) (d : ∀ (i : StageIndex₂) g, (p : R i.1) ∣ (χ i g).1 - 1) : IsTest p T fun i => (onComplexes (tw (dl rfl) (χ i))).obj (π i) := by
  obtain ⟨⟨b, w⟩, J, J₀, a, a₀, h⟩ := h
  refine ⟨⟨b, fun i k l => (tw (dl rfl) (χ i)).map_isZero (w i k l)⟩, _, _, isCompactOpenSubgroupAt_comap_dl a, isCompactOpenSubgroupAt_comap_dl a₀, fun i k => ?_⟩
  obtain ⟨W, s, f, h, ⟨e⟩⟩ := h i k
  obtain ⟨c, -⟩ := exists_iso_cind_twist_natural (χ i) J (sm i) (at_ i)
  refine ⟨(twJ (χ i) J).obj W, fun v => (near J (sm i) (s v)).mono fun g h => ?_, f, fun g m v => ?_, ⟨(tw _ _).mapIso e ≪≫ c W⟩⟩
  · exact congr($(h.1) • $(h.2)).trans (one_smul ..)
  obtain ⟨y, e⟩ := h ((dl rfl).subgroupComap J g) m v
  obtain ⟨c, d⟩ := d i g
  exact ⟨y + c • (v + p • y), congr($(eq_add_of_sub_eq d) • $e).trans (by module)⟩

theorem isSlope {u} (h : IsSlope p T u π) : IsSlope p T u fun i => (onComplexes (tw (dl rfl) (χ i))).obj (π i) := fun k => by
  obtain ⟨J, a, h⟩ := h k
  refine ⟨_, isCompactOpenSubgroupAt_comap_dl a, fun b => (h b).imp fun r h i => ?_⟩
  obtain ⟨W, W', κ, s, r, f, g, a, a', h⟩ := h i
  obtain ⟨c, nat⟩ := exists_iso_cind_twist_natural (χ i) J (sm i) (at_ i)
  let Φ := tw (dl (B := Af K) (rfl : N = N)) (χ i)
  have : u • 𝟙 _ = (Φ.map f ≫ (c W).hom) ≫ (compactInductionFunctor _ T _).map ((twJ (χ i) J).map κ) ≫ ((c W').inv ≫ Φ.map g) + Φ.map a ≫ Φ.map ((π i).d _ k) + Φ.map ((π i).d k _) ≫ Φ.map a' := by
    rw [Category.assoc, reassoc_of% nat, Iso.hom_inv_id_assoc]; exact congrArg Φ.map h
  exact ⟨_, _, (twJ (χ i) J).map κ, (near J (sm i) s).mono fun g h => ⟨congr($(h.1) • $(h.2.1)).trans (one_smul ..), congr($(h.1) • $(h.2.2)).trans (one_smul ..)⟩, r, _, _, _, _, this⟩

end DualCharts

end ArtinAllFields.EF.BlockStep₂

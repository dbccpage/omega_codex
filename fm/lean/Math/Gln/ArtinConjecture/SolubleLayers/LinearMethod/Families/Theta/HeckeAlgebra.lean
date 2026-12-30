import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.InducedLimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalMapFactorisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.MainConjecture
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Interpolation
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {U U' : Type} [CommRing U] [CommRing U'] [IsLocalRing U]

theorem not_unit {C : Coef p} {o : C.O} (h : ‖o.1‖ < 1) : ¬ IsUnit (oW C o) := fun u =>
  h.not_ge (norm_one.ge.trans ((C.ultralimitRing_dvd_iff.1 (u.dvd (a := 1))).trans ((Ultra.norm_const _).trans (norm_algebraMap' ℂ_[p] o.1)).le))

structure Moved (Y : Z.Family B.toZ L U) (X : Z.Family B.toZ L U') (e : U ≃+* U') : Prop where
  level : Y.S₀ = X.S₀
  pts : ∀ x, x ∈ Y.pts ↔ x.comp e.symm.toRingHom ∈ X.pts
  π : ∀ x, Y.π x = X.π (x.comp e.symm.toRingHom)

variable {Y : Z.Family B.toZ L U} {X : Z.Family B.toZ L U'} {e : U ≃+* U'} (h : Moved Y X e)
include h

theorem Moved.interpolates {w} (k : Interpolates w X) : Interpolates w Y := fun S H S' f a b c d s =>
  (k S H S' f a (h.level ▸ b) c d s).elim fun a l => ⟨e.symm a, fun x m => h.π x ▸ l _ ((h.pts x).1 m)⟩

theorem Moved.lims {W d} (_ : IsLocalRing U') (hd : d ∈ nonZeroDivisors U')
    (k : ∀ x ∈ X.pts, x d ≠ 0 → ∃ y : Pt p U', y.x = x ∧ IsLim B W L (X.π x) X.S₀ y.C) : HasLims B W Y := fun a z =>
  e.map_eq_zero_iff.1 <| hd.2 _ <| X.dense _ fun x m => by
    rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨y, rfl, l⟩ := k x m n
    have : IsLocalHom e.toRingHom := ⟨fun a => IsUnit.of_map e a⟩
    have c : (y.x.comp e.toRingHom).comp e.symm.toRingHom = y.x := RingHom.ext (by simp)
    exact z (y.x.comp e.toRingHom) ⟨by rwa [h.pts, c], ⟨y.C, y.f.comp e.toRingHom⟩, rfl, by rwa [h.π, c, h.level]⟩

theorem Moved.cst {C : Coef p} {W : Type} [CommRing W] (i : C.WW ≃+* W) (s : W →+* U') (k : ∀ x ∈ X.pts, ∀ w, x (s (i w)) = w.1) :
    (∃ o : C.WW →+* U, IsLocalHom o ∧ ∀ x ∈ Y.pts, x.comp o = Subring.subtype _) ∧
      ∀ o : C.WW →+* U, (∀ x ∈ Y.pts, x.comp o = Subring.subtype _) → ∀ w, e (o w) = s (i w) := by
  have k : ∀ x ∈ Y.pts, ∀ w, x (e.symm (s (i w))) = w.1 := fun x m => k _ ((h.pts x).1 m)
  refine ⟨⟨e.symm.toRingHom.comp (s.comp i.toRingHom), ⟨fun w (u : IsUnit (e.symm (s (i w)))) => ?_⟩, fun x m => RingHom.ext (k x m)⟩,
    fun o c w => e.eq_symm_apply.1 (sub_eq_zero.1 (Y.dense _ fun x m => ?_))⟩
  · obtain ⟨x, m⟩ := Y.nonempty
    obtain ⟨b, eb⟩ := u.exists_right_inv
    rw [isUnit_iff_dvd_one, C.ultralimitRing_dvd_iff, Subring.coe_one, ← x.map_one, ← eb, x.map_mul, k x m, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Y.norm_le m b)
  · rw [map_sub, k x m]; exact sub_eq_zero.2 (RingHom.congr_fun (c x m) w)

end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Fam.Tr
theorem Moved.isAxis {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B] {O T U U' G : Type} [CommRing O] [CommRing T] [CommRing U] [CommRing U']
    [IsLocalRing U] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p O] {Y : Z.Family D.B.toZ D.K U} {X} {e : U ≃+* U'}
    (h : Moved Y X e) (l : HasLims D.B D.basic Y) {C : Coef p} {i : O →+* C.O} {t : T →+* U} {κ α β} (r : Rings (G := G) t κ α ((oW C).comp i) β)
    (ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* (Iwasawa O G)ˣ) (one : ∀ g, ‖(i (Iwasawa.aug O G (ψ g - 1))).1‖ < 1)
    (k : ∀ (y : Pt p (Iwasawa C.WW G)) f (x : U' →+* _), FinPt i y f → (∀ a, x (e (t a)) = algebraMap ℂ_[p] _ (f (α a))) → (∀ w, x (e (κ w)) = w.1) →
      x ∈ X.pts ∧ IsLim D.B D.basic D.K (X.π x) X.S₀ y.C ∧ Induced D C (X.π x) fun g => algebraMap ℂ_[p] _ (f (ψ g))) :
    IsAxis l.forms β (algebraMap C.WW _) ((Units.map (Iwasawa.mapCoeff G ((oW C).comp i)).toMonoidHom).comp ψ) := by
  have := r.isLocalHom
  refine ⟨fun g u => not_unit (one g) (by simpa using u.map (Iwasawa.aug C.WW G)), (dense_finPt G i).mono ?_⟩
  rintro _ ⟨y, f, rfl, F⟩
  obtain ⟨m, lim, ind⟩ := k y f ((y.x.comp β).comp e.symm.toRingHom) F (by simp [r.onT, F.ext]) (by simp [r.onW, F.cst])
  rw [← h.π] at lim ind
  simp only [← F.ext] at ind
  exact ⟨⟨y, rfl⟩, ⟨(h.pts _).2 m, ⟨y.C, y.f.comp β⟩, rfl, h.level ▸ lim⟩, RingHom.ext F.cst, ind⟩
end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Model
open IsLocalRing Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

instance : FiniteDimensional ℚ_[J.p] c.Ep := c.2
instance : M.setting.B.Over M.setting.K.toSubgroup := M.setting.isOver fun _ h => M.S.K_le_kF h
instance : M.setting.B.Over (RotationKernelField M.setting).toSubgroup := M.setting.isOver fun _ h => M.S.K_le_kF h.1
instance isIso : IsIso M.setting.B :=
  ⟨fun z => J.iC.surjective.exists.trans (exists_congr fun a => (M.base.ι a).congr_left.trans eq_comm)⟩
instance : PComplete J.p M.Y.𝕋W := inferInstance

theorem exists_family : ∃ X : Z.Family M.setting.B.toZ M.setting.K M.Y.𝕋W, X.N = J.p ∧ X.S₀ = M.S.pR ∧
    (∀ x, x ∈ X.pts ↔ x.comp M.eW.symm.toRingHom ∈ M.X.pts) ∧ (∀ x, X.π x = M.X.π (x.comp M.eW.symm.toRingHom)) ∧
    ∀ w, X.H w = (M.Y.H w).map (algebraMap _ _) := 
  Tr.move_family M.X M.eW _ (fun w g h => by rw [M.H_smul w g h]) (fun v n i => by
    have l := M.fake.level v (fun m => Main.LayerFamilies.pl _ (v m)) fun _ => rfl
    rw [l.2 (l.1.1 n), ← M.H v (fun m => Main.LayerFamilies.pl _ (v m)) (M.level ▸ n) fun _ => ⟨inferInstance, rfl⟩]
    simp only [Polynomial.coeff_map]; exact M.extendedEquiv_algebraMap _) M.fake.rank M.level

def family : Z.Family M.setting.B.toZ M.setting.K M.Y.𝕋W := M.exists_family.choose

theorem moved : Tr.Moved M.family M.X M.eW :=
  have h := M.exists_family.choose_spec
  ⟨h.2.1.trans M.level.symm, h.2.2.1, h.2.2.2.1⟩

theorem exists_cst : ∃ o : (Coef.mk c.Ep).WW →+* M.Y.𝕋W, IsLocalHom o ∧ ∀ x ∈ M.family.pts, x.comp o = Subring.subtype _ := 
  (Tr.exists_ultralimitRing_equiv c).elim fun e he => (M.moved.cst e (Main.LayerFamilies.CompletedScalarExtension.cst G) fun _ m w => (Main.LayerFamilies.CompletedScalarExtension.pt_cst M.fake m _).trans (he w)).1

def cst : (Coef.mk c.Ep).WW →+* M.Y.𝕋W := M.exists_cst.choose
instance : IsLocalHom M.cst := M.exists_cst.choose_spec.1

variable (hF : Main.FamilyTheorems)

variable {V : Values M.setting.B M.setting.basic} {V₁ : Values M.setting.B .one} {S : Set (Place J.p)} [Fact (IsLevel M.setting.K.toSubgroup S)]

theorem act_zero (g : (RotationKernelField M.setting).toSubgroup) : M.S.act g 0 = 0 := by rw [R.Setting.act, mul_zero, add_zero]; exact g.2.2

theorem ind_zero (g : (RotationKernelField M.setting).toSubgroup) : M.Y.ind ⟨g.1, g.2.1⟩ 0 0 = algebraMap M.Y.O _ (M.Y.ψ 0 g) * Iwasawa.of M.Y.O (M.S.ξ 0 g) :=
  if_pos (M.act_zero g).symm

theorem ind_small (g : (RotationKernelField M.setting).toSubgroup) : ‖(M.eO (Iwasawa.aug _ _ (M.Y.ind ⟨g.1, g.2.1⟩ 0 0 - 1))).1‖ < 1 := by
  rw [ind_zero]
  simpa [M.seed_eq] using M.seed.pro_p 0 g (M.S.K_le_kF g.2.1) (M.act_zero g)

theorem exists_psi : ∃ ψ : Cl (RotationKernelField M.setting).toSubgroup (pPlaces J.p) →* (Iwasawa M.Y.O M.S.W)ˣ, (∀ g, ¬ IsUnit ((ψ g).1 - 1)) ∧
    ∀ g, ψ (toCl _ _ g) = M.Y.ind ⟨g.1, g.2.1⟩ 0 0 := by
  let f : (RotationKernelField M.setting).toSubgroup →* (Iwasawa M.Y.O M.S.W)ˣ :=
    .mk' (fun g => Units.map (algebraMap M.Y.O _).toMonoidHom (M.Y.ψ 0 g) * Iwasawa.univChar _ _ (M.S.ξ 0 g)) fun g h => by
      rw [Subgroup.coe_mul, M.Y.ψ_mul 0 g (M.S.K_le_kF g.2.1) h (M.S.K_le_kF h.2.1), M.S.ξ_mul g.2.1 h.2.1, act_zero, map_mul, map_mul, mul_mul_mul_comm]
  have e : ∀ g, _ = (Units.coeHom _).comp f g := M.ind_zero
  refine (Tr.cl_lift (S := pPlaces J.p) ((Units.coeHom _).comp f) (fun g u => ?_) (fun n => ?_) fun w h g i => ?_).imp fun _ k =>
    ⟨k.1, fun g => (k.2 g).trans (e g).symm⟩
  · rw [← e] at u
    exact Tr.not_unit (C := Tr.coef c) (M.ind_small g) (((u.map (Iwasawa.aug _ _)).map (Tr.toO M.toMain)).map (Tr.oW _))
  · obtain ⟨N, -, -, h⟩ := M.hecke.cont_ind 0 0
    filter_upwards [((continuous_inclusion (s := (RotationKernelField M.setting).toSubgroup) (t := (M.S.K : Set (𝔾 J.p))) (rotationKernelField_le M.setting)).tendsto 1).eventually (h n _)] with g h
    rw [← e, ← e, ← ringJacobson_eq_maximalIdeal]; exact (Ideal.mul_le_inf h).1
  · have : M.Y.ψ 0 g = 1 := Units.ext (M.eO.injective (Subtype.ext (by
      rw [← M.seed_eq, M.seed.unr 0 w h g i (M.S.K_le_kF g.2.1)]; simp)))
    rw [← e, ind_zero, this, M.S.ξ_unram 0 w h g i g.2.1]; simp

def psi := M.exists_psi.choose

end ArtinSoluble.L.Model

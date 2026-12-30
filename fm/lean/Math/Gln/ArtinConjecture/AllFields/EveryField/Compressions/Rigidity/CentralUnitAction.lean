import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.CriticalCentralCharacter
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.Chart
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CentralCharacter
noncomputable section
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Rat.CompressionRigidity.CentralUnitAction
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Filter CochainComplex
open Sh (TruncatedStageRing Kos kos)
open Sh.CentralScalarChains (sca ctr)
open Pat (StageIndex₂ StageUltrafilter₃)
variable {p N M : ℕ} [Fact p.Prime] {K R G ι : Type} [Field K] [NumberField K] [CommRing R] [Group G] {g : G} {c : R} {z : (Af K)ˣ}

def ActsByScalar₃ (g : G) (c : R) (V : Rep.{0} R G) : Prop := ∀ v, V.ρ g v = c • v

theorem ActsByScalar₃.map {A B : Rep.{0} R G} (h : ActsByScalar₃ g c A) (f : A ⟶ B) (v) : B.ρ g (f.hom v) = c • f.hom v := by rw [← Rep.hom_comm_apply, h, map_smul]

theorem ActsByScalar₃.sum {A B Y : Rep.{0} R G} (h : ActsByScalar₃ g c A) (k : ActsByScalar₃ g c B) {a a' b b'} (e : (a : Y ⟶ A) ≫ a' + (b : Y ⟶ B) ≫ b' = 𝟙 Y) : ActsByScalar₃ g c Y := fun v => by
  rw [← show a'.hom (a.hom v) + b'.hom (b.hom v) = v from congrArg (fun f : Y ⟶ Y => f.hom v) e, map_add, h.map, k.map, smul_add]

theorem ActsByScalar₃.one {A : Rep.{0} R G} (h : ActsByScalar₃ g c A) (k) : ActsByScalar₃ g c ((Sh.one.obj A).X k) := by
  obtain rfl | ne := eq_or_ne k 0
  exacts [h, h.sum h (a := 0) (a' := 0) (b := 0) (b' := 0) ((HomologicalComplex.isZero_single_obj_X _ _ _ _ ne).eq_of_src ..)]

theorem sc_cone {A B : Sh.RepCochainComplex R G} (f : A ⟶ B) (h : ∀ k, ActsByScalar₃ g c (A.X k)) (h' : ∀ k, ActsByScalar₃ g c (B.X k)) (k) : ActsByScalar₃ g c ((mappingCone f).X k) :=
  (h _).sum (h' k) (mappingCone.id_X f k _ rfl)

theorem sc_kos [Fintype ι] (A : Kos ι (Rep.{0} R G)) (h : ∀ k, ActsByScalar₃ g c (A.C.X k)) : ∀ k, ActsByScalar₃ g c ((kos.obj A).X k) :=
  List.rec (motive := fun l => ∀ k, ActsByScalar₃ g c (((Kos.cones l).obj A).C.X k)) h (fun a l h => sc_cone (((Kos.cones l).obj A).U a) h h) _

theorem ActsByScalar₃.tensor {A B : Rep.{0} R G} (h : ActsByScalar₃ g c A) (e : ∀ y, B.ρ g y = y) : ActsByScalar₃ g c (MonoidalCategory.tensorObj A B) :=
  LinearMap.congr_fun (show TensorProduct.map (A.ρ g) (B.ρ g) = c • .id from TensorProduct.ext' fun a b => by rw [TensorProduct.map_tmul, h, e]; rfl)

theorem sc_ind [NeZero N] {V : An.Places p K} {A : ∀ u, An.LocalMonoidModule N R (V.𝒦 u)} (h : V.Good A) (θ : V.ι → Rˣ) (un : ∀ u, ‖V.π u z.val‖ = 1)
    (e : ∀ u (x : (V.𝒦 u)ˣ), x.1 = V.π u z.val → (A u).A (An.dg N 0 x) = (θ u).1 • 1) : ActsByScalar₃ (sca N z) (∏ u, θ u)⁻¹.1 (V.ind A) := fun f => by
  have l (u) (z : (Af K)ˣ) : (V.loc u (sca N z)).val = .diagonal fun _ => V.π u z.val := Matrix.diagonal_map (map_zero (V.π u))
  have l' (u) : V.loc u (sca N z) = An.dg N 0 (z.map (V.π u).toMonoidHom) := Units.ext (l u z)
  have m (u) : V.loc u (sca N z) ∈ An.iwahoriSubgroup₈ _ N := by
    obtain ⟨b, m, e⟩ := An.Bern.exists_of_le (x := .diagonal fun _ => V.π u z.val) (hk := (An.iwahoriSubgroup₈ (V.𝒦 u) N).one_mem) (V.unif u)
      (fun i j => by by_cases e : i = j <;> simp [e]; exact (un u).le) fun _ => by simpa using un u
    rwa [Units.ext ((l u z).trans e.symm)]
  refine Subtype.ext (funext fun a => ?_)
  have := congrFun ((h.exists_iff.1 ⟨f, rfl⟩).1 (sca N z) m) a
  replace e (u) := e u (z.map (V.π u).toMonoidHom) rfl
  simp only [V.rightTranslate_apply₇, l', e] at this
  have k : (PiTensorProduct.map fun u => (θ u).1 • (1 : Module.End R (A u).M)) = (∏ u, (θ u).1) • PiTensorProduct.map fun u => (1 : Module.End R (A u).M) :=
    (PiTensorProduct.mapMultilinear R (fun u => (A u).M) fun u => (A u).M).map_smul_univ _ _
  rw [k, PiTensorProduct.map_one, ← map_inv, ← Sh.CentralScalarChains.scalar_comm₂, map_inv, ← Units.coe_prod] at this
  exact (eq_inv_smul_iff (g := ∏ u, θ u)).2 this

variable [Algebra ℤ_[p] R] (X : Side p K)

set_option maxHeartbeats 400000 in
theorem sc_crit [NeZero N] [ArtinSoluble.PComplete p R] (nil : IsNilpotent (p : R)) (V : An.Places p K) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : V.ι → ℤ) (j : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) (un : IsSUnit ∅ z) (θ : V.ι → Rˣ)
    (eθ : ∀ u, θ u = eps p .univ R (part {V.pl u} z) ^ (N * k u + (∑ i, 𝒱.hw i : ℕ) : ℤ) * V.wp X u (j u) w z) :
    ActsByScalar₃ (sca N z) (∏ u, θ u)⁻¹.1 (V.ind (V.crit 𝒱 k j w)) := by
  have one (u) : ‖V.π u z.val‖ = 1 := 
    have e : ArtinSoluble.Z.K.Ad.val (V.pl u) z.val = ArtinSoluble.Z.K.Ad.val (V.pl u) (1 : Af K) := (un _ id).trans (map_one _).symm
    ((((An.BlockExistence.isCpl V u).le_iff p _ _).2 e.le).antisymm (((An.BlockExistence.isCpl V u).le_iff p _ _).2 e.ge)).trans (by rw [(V.π u).map_one, norm_one])
  refine sc_ind (V.good_crit 𝒱 k j (An.Places.two_lt X) nil w) θ one fun u x e => ?_
  have := V.norm_eps X (j u) (z := part {V.pl u} z) (by rw [part_part, Set.inter_self]) (by rw [(An.BlockExistence.isCpl V u).part, one]) (n := 0)
    (by simp [Sh.FixedFieldPlaces.lg_part_eq_ite, (Sh.FixedFieldPlaces.sunit_iff z).1 un (V.pl u) id])
  rw [(An.BlockExistence.isCpl V u).part, pow_zero, one_mul] at this
  rw [V.crit_centre 𝒱 k j (An.Places.two_lt X) nil w u (z := x) (by rw [e, one]), e, map_mul, map_pow, this.1, this.2, ← V.val_wp X, eθ, zpow_add, zpow_natCast,
    Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]

theorem smooth_wp [ArtinSoluble.PComplete p R] (nil : IsNilpotent (p : R)) (V : An.Places p K) (u j) (w : R) : IsLocallyConstant (V.wp X u j w) := by
  obtain ⟨e, nil⟩ := nil
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  have := (Fact.out : p.Prime).pos
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have c : Continuous fun y : (Af K)ˣ => ‖V.π u (y / x).val - 1‖ := (((V.cont u).comp (Units.continuous_val.comp (continuous_div_right' x))).sub continuous_const).norm
  filter_upwards [(c.tendsto' x 0 (by simp)).eventually (eventually_le_nhds (show 0 < (p : ℝ)⁻¹ ^ (e + 1) by positivity))] with y h
  have := An.pow_dvd_wpow_sub_one_of_norm_le (An.Places.two_lt X) (s := V.s u) (R := R) h
  rw [pow_succ, nil, zero_mul, zero_dvd_iff, sub_eq_zero] at this
  rw [← div_eq_one, ← map_div]; exact Units.ext this

theorem exists_test [NeZero N] (nil : IsNilpotent (p : R)) (V : An.Places p K) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k j) (w : R) :
    ∃ ξ : (Af K)ˣ →* Rˣ, IsLocallyConstant ξ ∧ ∀ z, IsSUnit ∅ z → ∀ e x a, ActsByScalar₃ (part V.set (ctr N X z)) (ξ z).1 ((V.test (V.crit 𝒱 k j w) e x).X a) := by
  have := ArtinSoluble.PComplete.of_isNilpotent nil
  obtain ⟨θ, lc, h⟩ : ∃ θ : (Af K)ˣ →* Rˣ, IsLocallyConstant θ ∧ ∀ z, IsSUnit ∅ z → ActsByScalar₃ (sca N z) (θ z)⁻¹.1 (V.ind (V.crit 𝒱 k j w)) :=
    ⟨∏ u, (eps p .univ R).comp (part {V.pl u}) ^ (N * k u + (∑ i, 𝒱.hw i : ℕ) : ℤ) * V.wp X u (j u) w,
      Finset.prod_induction _ (fun f : (Af K)ˣ →* Rˣ => IsLocallyConstant f) (fun _ _ a b => a.mul b) (.const 1) fun u _ =>
        (((eps_smooth .univ nil).comp_continuous (continuous_part {V.pl u})).comp (· ^ (N * k u + (∑ i, 𝒱.hw i : ℕ) : ℤ))).mul (smooth_wp X nil V u _ w),
      fun z un => by rw [MonoidHom.finsetProd_apply]; exact sc_crit X nil V 𝒱 k j w un _ fun _ => by rw [MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.comp_apply]⟩
  let m : (Af K)ˣ →* (Af K)ˣ := (part X.Pᶜ / part X.P : (Af K)ˣ →* (Af K)ˣ).comp (part V.set)
  refine ⟨θ⁻¹.comp m, lc.inv.comp_continuous (f := m) (((continuous_part _).div' (continuous_part _)).comp (continuous_part _)), fun z un e x => sc_kos _ (ActsByScalar₃.one ?_)⟩
  rw [Sh.CentralScalarChains.part_ctr_eq_ctr_part, Sh.CentralScalarChains.ctr_eq_sca_mix, show mix X.P ((part V.set z)⁻¹, part V.set z) = m z from idele_ext fun v => by by_cases v ∈ X.P <;> simp [m, *]]
  exact h _ ((Sh.FixedFieldPlaces.sunit_iff _).2 fun v _ => by simp [m, Sh.FixedFieldPlaces.logValuation_div, Sh.FixedFieldPlaces.lg_part_eq_ite, (Sh.FixedFieldPlaces.sunit_iff z).1 un v id])

section
variable {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (h : IsChar p S δ) (B : Sh.Blk N M K) {ξ : (Af K)ˣ →* Rˣ}
include h

theorem smooth_par (lc : IsLocallyConstant ξ) : IsLocallyConstant (Op.Bd.parChar X S δ B ξ) :=
  .div (.div ((BorelIwasawa.wt_smooth X h).comp_continuous (continuous_pi fun i : Fin N => continuous_part {v | ¬ B.Has v i}))
    (finprod_mem_induction (fun f : (Af K)ˣ →* Rˣ => IsLocallyConstant f) (.const 1) (fun _ _ a b => a.mul b) fun v _ => (eps_smooth {v} h.nil).comp fun a =>
      (a ^ M) ^ if v ∈ X.P then B.o v else N - M - B.o v)) lc

theorem sc_par (fin : B.V.Finite) (w : part (wild p K)ᶜ z = 1) {V} (s : ActsByScalar₃ (part B.V (ctr M X z)) (ξ z).1 V) :
    ActsByScalar₃ (ctr N X z) (Op.Bd.parChar X S δ B ξ z)⁻¹.1 ((Sh.par X S δ B).obj V) := fun f => Subtype.ext <| funext fun a => by
  have : f.1 (((ctr N X z)⁻¹ * a)⁻¹⁻¹ * ctr N X z) = Op.Bd.parChar X S δ B ξ z • f.1 (((ctr N X z)⁻¹ * a)⁻¹⁻¹ * 1) :=
    (Op.Bd.acts_par X (ι := fun _ : Unit => z) h continuous_const (fun _ => w) fin (ξ := ξ) (.of_discrete _) fun _ => s).eq () _
      (((Sh.par X S δ B).obj V).ρ ((ctr N X z)⁻¹ * a)⁻¹ f).2
  rw [inv_inv, mul_one, ← Sh.CentralScalarChains.ctr_mul_comm, mul_inv_cancel_left] at this
  exact eq_inv_smul_iff.2 this.symm
end

theorem sc_sharp {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Sh.Datum N (Sh.StageRingProduct R) S} (ok : y.Ok) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (τ : Sh.Tower N 𝔫.K R) (z : (Af 𝔫.K)ˣ) c, part (wild p 𝔫.K)ᶜ z = 1 → (∀ k, ActsByScalar₃ (ctr N 𝔫.X z) c ((τ i).X k)) →
      ∀ k, ActsByScalar₃ (part (𝔫.lev S i.2) (ctr N 𝔫.X z)) c (((𝔫.sharp y).obj τ i).X k) := (𝔫.isChart ok).mono fun i ch τ z c w h => by
  rw [show part _ (ctr N 𝔫.X z) = ctr N 𝔫.X z from Op.Bd.CentralCharacter₄.part_eq 𝔫.X (𝔫.isLev S _) w]
  refine sc_kos _ fun k => (h k).tensor (B := 𝔫.chartMod y i) ?_
  rw [Sh.CentralScalarChains.ctr_eq_sca_mix]
  have (v) (t : v ∉ wild p 𝔫.K) : evU v (mix 𝔫.X.P (z⁻¹, z)) = 1 := by
    have : evU v z = 1 := by simpa [t] using congrArg (evU v) w
    simp [this]
  exact Sh.CentralScalarChains.chart_triv fun j => by rw [this _ (ch.valid j).tame]; exact one_mem _

theorem crit {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev} (𝔱 : RankInduction₂.ComplexChoices W D) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ ω : (Af 𝔱.𝔫.K)ˣ →* (TruncatedStageRing (𝔱.fr n S).Λ i.1)ˣ, IsLocallyConstant ω ∧ ∀ z, part (wild p 𝔱.𝔫.K)ᶜ z = 1 → IsSUnit ∅ z →
      ∀ k, ActsByScalar₃ (part (𝔱.𝔫.lev S i.2) (ctr (n + 1) 𝔱.𝔫.X z)) (ω z).1 (((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (𝔱.crit n b S) i).X k) := by
  have ok := (𝔱.fr n S).small.ok dp fun u => IsScal.p_mem (O := W) (by simpa only [map_natCast] using u.map MvPowerSeries.constantCoeff)
  have le : b + D.N ≤ n + 1 := show b + (2 * D.b + 1) ≤ _ by omega
  filter_upwards [sc_sharp 𝔱.𝔫 ok] with i h
  have ch : IsChar p (wild p 𝔱.𝔫.K) (𝔱.𝔫.stageCharacter₂ (𝔱.fr n S).y.st i) :=
    have fin := (𝔱.𝔫.isLev S 0).1.subset (𝔱.𝔫.isLev S 0).2
    ⟨⟨fin, le_rfl⟩, (ok.ring _).nil, fun k => (Sh.FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one 𝔱.𝔫 ok i k).elim fun _ => Sh.FixedFieldPlaces.smooth_part fin⟩
  obtain ⟨ξ, lc, s⟩ := exists_test 𝔱.𝔫.X ch.nil 𝔱.V.toPlaces 𝔱.V.𝒱 𝔱.V.k (fun u => (algebraMap W _).comp (𝔱.j u)) (algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w))
  let B : Sh.Blk (n + 1) D.N 𝔱.𝔫.K := ⟨𝔱.V.set, fun _ => b, fun _ => le⟩
  refine ⟨(Op.Bd.parChar 𝔱.𝔫.X (wild p _) (𝔱.𝔫.stageCharacter₂ (𝔱.fr n S).y.st i) B ξ)⁻¹, (smooth_par 𝔱.𝔫.X ch B lc).inv, fun z w un => h _ z _ w fun k => ?_⟩
  rw [RankInduction₂.ComplexChoices.crit, RankInduction₂.ComplexChoices.onBlock, dif_pos le]
  exact sc_par 𝔱.𝔫.X ch B (Set.finite_range _) w (s z un 0 (fun u a => 𝔱.roots n b S i u (a - 1)) k)

end ArtinAllFields.EF.Rat.CompressionRigidity.CentralUnitAction

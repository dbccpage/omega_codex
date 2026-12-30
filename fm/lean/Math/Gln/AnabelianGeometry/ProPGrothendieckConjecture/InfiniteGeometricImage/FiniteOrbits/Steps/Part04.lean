import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.PadicIntegerLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.InfiniteIndexSubgroups

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Multiplicative PadicInt ProPGrothendieck.SO.V AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
section
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {a b : G} (pr : ProP p G) (f : IsFreeProPQuotient p (⊥ : Subgroup G)) {α β : G → ℤ_[p]} (ca : Continuous α) (cb : Continuous β)
  (ma : ∀ g h, α (g * h) = α g + α h) (mb : ∀ g h, β (g * h) = β g + β h) (a1 : α a = 1) (a0 : α b = 0) (b0 : β a = 0) (b1 : β b = 1)
include pr f ca cb ma mb a1 a0 b0 b1
theorem product_of_forms_coboundary_toZModPow (k : ℕ) : ∃ u : G → ZMod (p ^ k), IsLocallyConstant u ∧ (∀ g h, u (g * h) = u g + u h + toZModPow k (α g * β h)) ∧ u a = 0 ∧ u b = 0 := by
  obtain ⟨w, hw⟩ := fz_z2 pr f (sh_one (p := p) (M := ZMod (p ^ k)) fun m => ⟨k, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩) (c := fun g h => toZModPow k (α g * β h))
    ⟨(isLocallyConstant_toZModPow₇ k).comp_continuous ((ca.comp continuous_fst).mul (cb.comp continuous_snd)), fun g h l => by simp only [ma, mb, MonoidHom.one_apply, Module.End.one_apply, map_add, map_mul]; ring⟩
  obtain ⟨lw, cw⟩ := isCoboundaryOn_top_iff.1 hw
  refine ⟨fun g => -w g + w a * toZModPow k (α g) + w b * toZModPow k (β g), ((lw.prodMk ((isLocallyConstant_toZModPow₇ k).comp_continuous ca)).prodMk ((isLocallyConstant_toZModPow₇ k).comp_continuous cb)).comp fun x => -x.1.1 + w a * x.1.2 + w b * x.2, fun g h => ?_, by simp [a1, b0], by simp [a0, b1]⟩
  have := cw g h
  simp only [MonoidHom.one_apply, Module.End.one_apply] at this
  beta_reduce
  rw [ma, mb, map_add, map_add]
  linear_combination (-1 : ZMod (p ^ k)) * this
theorem exists_continuous_coboundary_product_of_dense (d : Dense (Subgroup.closure {a, b} : Set G)) : ∃ γ : G → ℤ_[p], Continuous γ ∧ (∀ g h, γ (g * h) = γ g + γ h + α g * β h) ∧ γ a = 0 ∧ γ b = 0 := by
  choose u lu mu ua ub using product_of_forms_coboundary_toZModPow pr f ca cb ma mb a1 a0 b0 b1
  have cp : ∀ j k (l : j ≤ k) g, ZMod.castHom (pow_dvd_pow p l) (ZMod (p ^ j)) (u k g) = u j g := fun j k l g => by
    have q : ∀ x, ZMod.castHom (pow_dvd_pow p l) (ZMod (p ^ j)) (toZModPow k x) = toZModPow j x := cast_toZModPow j k l
    exact sub_eq_zero.1 (additive_eq_zero_of_generators_eq_zero d (δ := fun g => ZMod.castHom (pow_dvd_pow p l) (ZMod (p ^ j)) (u k g) - u j g) (((lu k).comp _).sub (lu j)).continuous (fun g h => by simp only [mu, map_add, q]; ring) (by simp [ua]) (by simp [ub]) g)
  choose γ hγ using fun g => exists_padicInt_toZModPow_eq₂ (fun k => u k g) fun j k l => cp j k l g
  exact ⟨γ, continuous_of_toZModPow₂ fun j => by simpa only [hγ] using (lu j).continuous, fun g h => ext_of_toZModPow.1 fun j => by simp only [map_add, hγ, mu], ext_of_toZModPow.1 fun j => by rw [hγ, ua, map_zero], ext_of_toZModPow.1 fun j => by rw [hγ, ub, map_zero]⟩
end
theorem dense_closure_pair_subtype {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {a b : Q} {F : Subgroup Q} (hF : F = (Subgroup.closure {a, b}).topologicalClosure) (ma : a ∈ F) (mb : b ∈ F) :
    Dense (Subgroup.closure {(⟨a, ma⟩ : F), ⟨b, mb⟩} : Set F) := (IsInducing.subtypeVal : IsInducing (Subtype.val : F → Q)).dense_iff.2 fun g => by
  have := congrArg (fun K : Subgroup Q => (K : Set Q)) (MonoidHom.map_closure F.subtype {(⟨a, ma⟩ : F), ⟨b, mb⟩})
  rw [Set.image_pair] at this
  simp only [Subgroup.coe_map, Subgroup.coe_subtype] at this
  exact Set.mem_of_eq_of_mem rfl (this ▸ hF.le g.2 : g.1 ∈ closure (Subtype.val '' ((Subgroup.closure {(⟨a, ma⟩ : F), ⟨b, mb⟩} : Subgroup F) : Set F)))
theorem freePairHeisenbergQuotient_of_hypothesis (ci : D.InfiniteIndexClosedSubgroups) : FreePairHeisenbergQuotient := by
  intro p hp Y a b nc F hF
  classical
  have cl : IsClosed (F : Set Y.Q) := hF ▸ Subgroup.isClosed_topologicalClosure _
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_of_isClosed₃ cl
  have ma : a ∈ F := hF ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have mb : b ∈ F := hF ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have d := dense_closure_pair_subtype hF ma mb
  have pr := pro_sub (C.proP_surfaceGroup Y) F
  have no : ¬ IsOpen (F : Set Y.Q) := fun o => by
    obtain ⟨h, x, l, s, B⟩ := C.exists_surface_generators_dual_basis Y o
    have := card_le_two_of_dual_forms d (t := fun i (g : F) => l i g) (fun i => (B.1 i).1.1.comp continuous_subtype_val) (fun i g k => (B.1 i).1.2.2 _ g.2 _ k.2) (x := x) (fun i j => (B.1 i).2.2 j)
    have := s.1
    simp at *; omega
  have ds : Dense (Subgroup.closure (({⟨a, ma⟩, ⟨b, mb⟩} : Finset F) : Set F) : Set F) := by simpa using d
  have f : IsFreeProPQuotient p (⊥ : Subgroup F) := fr_core pr ds fun c z _ _ => ((ci p Y).2 F cl no c z).imp fun u q => ⟨cosetConstant_bot u, q⟩
  obtain ⟨n, x, dx, -, -, zp, -⟩ := fz_holds p F _ pr ds f
  choose t ct et using fun i => zp fun j => ofAdd (if i = j then 1 else 0)
  have e : ∀ i j, (t i (x j)).toAdd = if i = j then 1 else 0 := fun i j => congrArg toAdd (congrFun (et i) j)
  obtain rfl : n = 2 := le_antisymm (by simpa using card_le_two_of_dual_forms d (t := fun i g => (t i g).toAdd) ct (fun i g h => by simp) e) (by
    by_contra o; exact nc (congrArg Subtype.val (mul_comm_of_dense_closure_le_one (by omega) dx ⟨a, ma⟩ ⟨b, mb⟩)))
  obtain ⟨α, β, ca, cb, aa, ab, a1, a0, b0, b1⟩ := exists_dual_forms_of_generators d (t := fun i g => (t i g).toAdd) ct (fun i g h => by simp) e
  obtain ⟨γ, cg, ag, g0, g1⟩ := exists_continuous_coboundary_product_of_dense pr f ca cb aa ab a1 a0 b0 b1 d
  let ex : (F → ℤ_[p]) → Y.Q → ℤ_[p] := fun φ y => if h : y ∈ F then φ ⟨y, h⟩ else 0
  have ee : ∀ φ (y : F), ex φ y = φ y := fun φ y => dif_pos y.2
  have ec : ∀ φ, Continuous φ → ContinuousOn (ex φ) F := fun φ c => continuousOn_iff_continuous_domRestrict.2 (c.congr fun y => (ee φ y).symm)
  refine ⟨ex α, ex β, ex γ, ec _ ca, ec _ cb, ec _ cg, fun g mg h mh => ?_, (ee α ⟨a, ma⟩).trans a1, (ee α ⟨b, mb⟩).trans a0, (ee β ⟨a, ma⟩).trans b0, (ee β ⟨b, mb⟩).trans b1, (ee γ ⟨a, ma⟩).trans g0, (ee γ ⟨b, mb⟩).trans g1⟩
  lift g to F using mg
  lift h to F using mh
  simp only [← Subgroup.coe_mul, ee, aa, ab, ag, and_self]
theorem freePairHeisenbergQuotient_holds : FreePairHeisenbergQuotient := freePairHeisenbergQuotient_of_hypothesis D.ci_holds
end ProPGrothendieck.SO.FiniteOrbits₃

import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Product
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op (mu)
open scoped MC
open MC (𝕆)
variable {p N M : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] [NeZero M] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R R' C : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R']
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  {𝒯 𝒯' : Torus K} {F : Model 𝔈 K} {s : Bool} {b : ℤ} {φ : GL (Fin N) K → R} {ω : Rˣ} {Θ Θ' : MC.𝔸 R 𝒯.G} {x : BanachAlgebraPoint p R C} {f f' : Chars 𝒯.G C → x.A}

theorem Cen.map {B : Type} [CommRing B] [IsCNL B] (h : Cen F φ) (j : R →+* B) [IsLocalHom j] : Cen F (j ∘ φ) :=
  ⟨MeasureScalarRules.cont_map h.cont j (map_nonunit j), by simp [h.one], by simp [h.mul]⟩

variable (𝒯) in
theorem exists_site : ∃ S : Vec.Site K 𝒯.E.units, ∀ z : Kˣ, ‖z.1‖ = 1 → 𝒯.E.incl (S.π z) = 𝒯.S.π z := by
  obtain ⟨U⟩ := ArtinSoluble.C.Rec.LF.nonempty_unif p K
  choose o ho using fun u : Kˣ => ArtinSoluble.C.Rec.LF.exists_zpow U.ne U.lt U.max u.ne_zero
  have pos := norm_pos_iff.2 U.ne
  have inj {a b : ℤ} := (zpow_right_inj₀ (m := a) (n := b) pos U.lt.ne).1
  have mul u w : o (u * w) = o u + o w := inj (by rw [zpow_add₀ pos.ne', ← ho, ← ho, ← ho, Units.val_mul, norm_mul])
  have lc : IsLocallyConstant o := (IsLocallyConstant.iff_exists_open _).2 fun u =>
    ⟨_, (IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 u.ne_zero)).preimage Units.continuous_val, mem_sphere_zero_iff_norm.2 rfl,
      fun w h => inj (by rw [← ho, ← ho]; exact mem_sphere_zero_iff_norm.1 h)⟩
  obtain ⟨ρ, e⟩ : ∃ ρ : Kˣ →ₜ* 𝒯.G, ∀ u, ρ u = 𝒯.S.π (u / .mk0 _ U.ne ^ o u) :=
    ⟨𝒯.S.π.comp ⟨.mk' (fun u => u / .mk0 _ U.ne ^ o u) fun u w => by rw [mul, zpow_add, mul_div_mul_comm],
      continuous_id.div' (lc.comp (Units.mk0 _ U.ne ^ ·)).continuous⟩, fun _ => rfl⟩
  have m (u) : ρ u ∈ 𝒯.E.D := e u ▸ 𝒯.S.mem _ (by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, Units.val_mk0, ← ho, div_self (norm_ne_zero_iff.2 u.ne_zero)])
  have e (u : Kˣ) (h : ‖u.1‖ = 1) : ρ u = 𝒯.S.π u := by rw [e, show o u = 0 from inj (by rw [← ho, h, zpow_zero]), zpow_zero, div_one]
  exact ⟨⟨⟨ρ.toMonoidHom.codRestrict _ m, ρ.continuous.subtype_mk m⟩, fun _ _ => trivial, fun u h => by rw [← 𝒯.S.ker u h, ← e u h]; rfl⟩, e⟩

theorem range_here (m : Two.Maps 𝒯.E R 𝒯.d) (a) : ∃ b, m.mc (m.here (𝒯.E.ofD R a)) = push _ 𝒯.E.incl b := by
  obtain ⟨d, e⟩ : ∃ d : 𝒯.E.D →* Multiplicative ℤ_[p], ∀ g, d g = 𝒯.d (𝒯.E.incl g) := ⟨𝒯.d.comp 𝒯.E.D.subtype, fun _ => rfl⟩
  have hd (g) : ((d g).toAdd : ℚ_[p]) = (𝒯.E.units.ℓ g).toAdd := e g ▸ 𝒯.d_eq _
  obtain ⟨⟨⟨m₀⟩, -⟩⟩ := Two.nonempty R hd
  have x (a) : m.mc (m.here (algebraMap _ _ a)) = MC.inc R _ (Two.Aux.tw R 𝒯.d (mapCoeff _ PowerSeries.C a)) := (congrArg _ (m.here_of a)).trans (m.mc_of _)
  have y (a) : m₀.mc (m₀.here (algebraMap _ _ a)) = MC.inc R _ (Two.Aux.tw R d (mapCoeff _ PowerSeries.C a)) := (congrArg _ (m₀.here_of a)).trans (m₀.mc_of _)
  have t : (Two.Aux.tw R 𝒯.d).comp (push _ 𝒯.E.incl).toRingHom = (push _ 𝒯.E.incl).toRingHom.comp (Two.Aux.tw R d) := by
    refine ringHom_ext' _ (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_ <;> simp [-mem_maximalIdeal, Two.Aux.tw_of, Two.Aux.tw_alg, Two.Aux.small, e]
  simp only [RingHom.ext_iff, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at t
  refine ⟨m₀.mc (m₀.here a), RingHom.congr_fun (Bdry.hom_ext (F := (push _ 𝒯.E.incl).toRingHom.comp (m₀.mc.comp m₀.here))
    (F' := m.mc.comp (m.here.comp (𝒯.E.ofD R))) (maximalIdeal _) (fun a i => ?_) fun a => ?_).symm a⟩ <;>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y]
  · exact mt (IsUnit.of_map (push _ 𝒯.E.incl) _) (Two.Aux.map_mc R hd (Ideal.mem_map_of_mem _ ((Two.Aux.map_I _ R).le (Ideal.mem_map_of_mem _ i))))
  · rw [Edge.map_algebraMap, x, mapCoeff_id, ← push_mapCoeff, t]; exact push_mapCoeff ..

variable (𝒯 s) in
theorem exists_u (c : Cen F φ) (m : Two.Maps 𝒯.E R 𝒯.d) : ∃ u, IsUnit u ∧
    ∀ α, 𝒯.atInf m (EF.Op.meas F s 𝒯.S R α) φ (·.det) = u * m.mc (m.here (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) := by
  obtain ⟨Λ, _, _, _, j, _, η, ψ, h⟩ := exists_atInf m
  obtain ⟨_, hj⟩ : ∃ _ : Algebra (Z2 p) Λ, ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ Λ z := ⟨(j.comp (algebraMap _ R)).toAlgebra, fun _ => rfl⟩
  obtain ⟨v, un, E⟩ := (c.map j).exists_twist s 𝒯.S h.small
  obtain ⟨u, hu⟩ := (un.map ψ).exists_left_inv
  refine ⟨u, .of_mul_eq_one _ hu, fun α => ?_⟩
  have d := (EF.Op.isMeas F s N 𝒯.S R).dist α
  have e U := EF.Op.meas_map F s 𝒯.S R 𝒯.S 𝒯.E.isHom_id j (fun _ _ => rfl) hj (U := U) (fun _ _ => rfl) α
  have : 𝒯.E.spec j (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) = mu F s 𝒯.S Λ (algebraMap Λ _ ∘ j ∘ φ) α := spec_adic d e c.cont fun _ => rfl
  rw [← h.twist, this, E, map_mul, ← mul_assoc, hu, one_mul]
  exact (h.adic_eq d e c.cont Matrix.GeneralLinearGroup.continuous_det fun _ => rfl).symm

variable (𝒯 s) in
theorem ext_zero (c : Cen F φ) (su : φ.support ⊆ Vec.cpt K N) : Nonempty (𝒯.Ext F s φ 0) := by
  obtain ⟨⟨⟨m⟩, -⟩⟩ := Two.nonempty R 𝒯.d_eq
  obtain ⟨u, un, vec⟩ := exists_u 𝒯 s c m
  refine ⟨m, 0, u, un, MC.BoundaryRing₂.supp_mono ((MC.supp_range_iff (p := p) 𝒯.E.incl).2 ?_) (Set.range_subset_iff.2 (·.2)), vec, by rw [map_zero, mul_zero]⟩
  obtain ⟨S, e⟩ := exists_site 𝒯
  obtain ⟨α, ua⟩ := EF.Op.mu_unit F s 𝒯.S R c.cont su (g := 1) (c.one ▸ isUnit_one)
  obtain ⟨a, ha⟩ := range_here m (mu F s S R (algebraMap R _ ∘ φ) α)
  rw [An.map_mu 𝒯.E.isHom_incl e (.id R) (fun _ => rfl) (MeasureScalarRules.cont_algebraMap c.cont) ((Function.support_comp_subset (map_zero _) _).trans su),
    show Edge.map 𝒯.E.isHom_incl (.id R) ∘ algebraMap R _ ∘ φ = algebraMap R _ ∘ φ from funext fun g => by
      simp only [Function.comp, IsScalarTower.algebraMap_apply R (Iwasawa R 𝒯.E.D) (𝒯.E.units.𝔸 R), Edge.map_algebraMap]
      simp [← IsScalarTower.algebraMap_apply]] at ha
  have : IsCNL (MC.𝔸 R 𝒯.E.D) := {}
  have sm (g : 𝒯.E.D) : (univChar (𝕆 R) _ g).1 - 1 ∈ maximalIdeal _ := fun u => of_mem (R := 𝕆 R) (𝒯.E.incl g) (by
    have := u.map (push _ 𝒯.E.incl)
    rw [map_sub, map_one] at this; rwa [← push_of])
  obtain ⟨b, hb⟩ : ∃ b, push _ 𝒯.E.incl b = 𝒯.atInf m (EF.Op.meas F s 𝒯.S R α) φ (·.det) := by
    refine ⟨_, (EF.Op.map_adic (J := maximalIdeal _)
      (dist_map ((EF.Op.isMeas F s N 𝒯.S R).dist α) ((algebraMap (𝕆 R) (MC.𝔸 R 𝒯.E.D)).comp ((MC.evAt 1).comp (m.mc.comp m.here))))
      (((c.map (algebraMap R (𝕆 R))).map (algebraMap (𝕆 R) _)).twisted S sm).cont (push _ 𝒯.E.incl).toRingHom fun a => mt (IsUnit.of_map (push _ 𝒯.E.incl) a)).trans ?_⟩
    simp only [atInf_eq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, twistByDetCharacter, Function.comp_apply, map_mul, AlgHom.commutes]
    refine congrArg (EF.Op.adic _ _) (funext fun g => ?_)
    by_cases z : φ g = 0
    · simp only [z, map_zero, mul_zero]
    · rw [← e _ (su z).2, ← map_inv 𝒯.E.incl, ← push_of]; rfl
  obtain ⟨a', i⟩ := (IsUnit.of_map (push _ 𝒯.E.incl) a (ha ▸ (ua.map m.here).map m.mc)).exists_right_inv
  exact ⟨b * a', by rw [map_mul, hb, vec, ha, mul_assoc, ← map_mul, i, map_one, mul_one]⟩

end ArtinAllFields.EF.An.ContinuationRules

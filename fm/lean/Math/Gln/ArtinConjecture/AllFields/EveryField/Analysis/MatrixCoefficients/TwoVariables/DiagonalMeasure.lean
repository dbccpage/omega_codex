import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Vec (cen)
open _root_.ArtinAllFields.Cx (integ)
open _root_.ArtinAllFields.Cx.Lc Two.Aux
open _root_.ArtinAllFields.EF.Op (meas adic IsCont IsUnitDist)
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]

theorem smooth_char {G X A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [TopologicalSpace X] [CommRing A] {I : Ideal A} {χ : G →* Aˣ} (c : AdicCont I χ)
    {h : X → G} (k : Continuous h) (e : ℕ) : IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ fun x => (χ (h x)).val) := EF.Op.LocalMeasure.smooth_iff.2 fun x => by
  obtain ⟨U, H⟩ := c e
  filter_upwards [(k.mul_const (h x)⁻¹).tendsto' x 1 (mul_inv_cancel _) U.mem_nhds_one] with y m
  simpa [sub_mul] using Ideal.mul_mem_right (χ (h x)).val _ (H _ m)

theorem smooth_preimage {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {O V : Set X} (t : Kron.IsTest O V) : IsLocallyConstant fun g => (g * ·) ⁻¹' V := by
  obtain ⟨W, m, h⟩ := compact_open_separated_mul_left t.1 t.2 le_rfl
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [(continuous_div_right' a).tendsto' a 1 (div_self' a) m, (continuous_div_left' a).tendsto' a 1 (div_self' a) m] with b u v
  exact Set.ext fun x => ⟨fun i => h ⟨_, v, _, i, by simp [← mul_assoc]⟩, fun i => h ⟨_, u, _, i, by simp [← mul_assoc]⟩⟩

section
variable {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsCNL Λ] [PComplete p Λ]

variable (R) in
theorem of_mem (g : G) : of R g - 1 ∈ maximalIdeal _ := fun u => by simpa using u.map (aug R G)

variable (R G) in
theorem cont_univ : AdicCont (maximalIdeal _) (univChar R G) := .of_sub_one_mem (PComplete.mem_maximalIdeal p _) (of_mem R)

theorem exists_lift {E : Edge p G} {d : G →* Multiplicative ℤ_[p]} (hd : ∀ g ∈ E.D, d g = 1 ↔ E.ℓ g = 1) (j : Λ →+* Iwasawa R G) [IsLocalHom j] :
    ∃ (Φ : E.𝔸 Λ →+* MC.𝔸 R G) (f : Iwasawa Λ G →+* MC.𝕀 R G), E.𝕀 Λ ≤ (maximalIdeal _).comap Φ ∧ (∀ a, Φ (algebraMap _ _ a) = MC.inc R G (f a)) ∧
      (∀ a, f (algebraMap Λ _ a) = mapCoeff G PowerSeries.C (j a)) ∧ ∀ g, f (of Λ g) = algebraMap _ _ (MC.onePow R (d g)).1 * of _ g := by
  obtain ⟨f, a, b⟩ : ∃ f : Iwasawa Λ G →+* MC.𝕀 R G, (∀ a, f (algebraMap Λ _ a) = mapCoeff G PowerSeries.C (j a)) ∧ ∀ g, f (of Λ g) = algebraMap _ _ (MC.onePow R (d g)).1 * of _ g := by
    obtain ⟨χ, h⟩ : ∃ χ : G →* (MC.𝕀 R G)ˣ, ∀ g, (χ g).1 = tw R d (of _ g) := ⟨_, MonoidHom.coe_toHomUnits ((tw R d).toMonoidHom.comp (of _))⟩
    simp only [tw_of] at h
    refine ⟨eval ((mapCoeff G PowerSeries.C).comp j) (maximalIdeal (MC.𝕀 R G)) χ (.of_sub_one_mem (PComplete.mem_maximalIdeal p _) fun g => ?_), fun a => ?_, fun g => ?_⟩
    · rw [h]; exact Two.Aux.small R d g
    · rw [eval_algebraMap, RingHom.comp_apply]
    · rw [eval_of, h]
  have le : E.I Λ ≤ (maximalIdeal _).comap ((MC.inc R G).comp f) := E.I_le (fun x m => by
    rw [Ideal.mem_comap, RingHom.comp_apply, a, ← RingHom.comp_apply, inc_comp]; exact map_nonunit _ _ (map_nonunit j x m)) fun g m k => by
      simpa only [Ideal.mem_comap, RingHom.comp_apply, map_sub, map_one, b, (hd g m).2 k, Units.val_one, one_mul, MC.inc, mapCoeff_of] using of_mem (𝕆 R) g
  obtain ⟨Φ, e⟩ := Bdry.exists_lift (T := E.T Λ) _ _ (Ideal.map_le_iff_le_comap.2 le) <| (Iwasawa.isUnit_iff _).2 <| by
    rw [RingHom.comp_apply, MC.inc, aug_mapCoeff]
    simpa only [Edge.T, map_sub, b, map_mul, map_one, aug_of, AlgHom.commutes, mul_one, Algebra.algebraMap_self_apply] using onePow_ne R (mt (hd _ E.γ_mem).1 E.ℓ_γ)
  exact ⟨Φ, f, Ideal.map_le_iff_le_comap.2 fun x m => by rw [Ideal.mem_comap, Ideal.mem_comap, e]; exact le m, e, a, b⟩

theorem dia_algebraMap_eq_inc_tw (a) : diagonalRingHom₂ 𝒯 R (algebraMap _ _ a) = MC.inc R 𝒯.G (tw R 𝒯.d (mapCoeff 𝒯.G PowerSeries.C a)) :=
  (congrArg (maps 𝒯 R).mc ((maps 𝒯 R).here_of a)).trans ((maps 𝒯 R).mc_of _)

theorem inf_apply (x) : inf 𝒯 R x = aug (𝕆 R) 𝒯.G (diagonalRingHom₂ 𝒯 R x) := rfl

variable (R)

theorem le_comap_dia_maximalIdeal : 𝒯.E.𝕀 R ≤ (maximalIdeal _).comap (diagonalRingHom₂ 𝒯 R) := Ideal.map_le_iff_le_comap.2 fun a m => by
  rw [Ideal.mem_comap, Ideal.mem_comap, dia_algebraMap_eq_inc_tw, ← RingHom.comp_apply]; exact map_mc R 𝒯.d_eq (Ideal.mem_map_of_mem _ ((map_I 𝒯.E R).le (Ideal.mem_map_of_mem _ m)))

theorem inf_univ (g : 𝒯.G) : inf 𝒯 R (𝒯.E.univ R g) = MC.𝕆.of R (MC.onePow R (𝒯.d g)) := by simp [inf_apply, dia_algebraMap_eq_inc_tw, tw_of, MC.inc]

theorem dia_univ_eq_algebraMap_mul_of (g : 𝒯.G) : diagonalRingHom₂ 𝒯 R (𝒯.E.univ R g) = algebraMap _ _ (inf 𝒯 R (𝒯.E.univ R g)) * of _ g := by rw [inf_univ]; simp [dia_algebraMap_eq_inc_tw, tw_of, MC.inc]

variable {R}

theorem dia_algebraMap (a : R) : diagonalRingHom₂ 𝒯 R (algebraMap R _ a) = algebraMap R _ a := by
  rw [IsScalarTower.algebraMap_apply R (Iwasawa R 𝒯.G) (𝒯.E.𝔸 R), dia_algebraMap_eq_inc_tw, mapCoeff_algebraMap, tw_alg, MC.inc, mapCoeff_algebraMap, MC.𝕆.of_C]; rfl

theorem dia_spec_eq_amap_dia (f : Λ →+* R) [IsLocalHom f] (x) : diagonalRingHom₂ 𝒯 R (𝒯.E.spec f x) = MC.measureRingMap f (diagonalRingHom₂ 𝒯 Λ x) := by
  refine RingHom.congr_fun (Bdry.hom_ext (F := (MC.measureRingMap f).comp (diagonalRingHom₂ 𝒯 Λ)) (F' := (diagonalRingHom₂ 𝒯 R).comp (𝒯.E.spec f)) (maximalIdeal _)
    (fun a m => map_nonunit (mapCoeff 𝒯.G (MC.𝕆.map f)) _ (le_comap_dia_maximalIdeal 𝒯 Λ (Ideal.mem_map_of_mem _ m))) fun a => ?_).symm x
  rw [RingHom.comp_apply, RingHom.comp_apply, (𝒯.E.extends_spec f).eq, dia_algebraMap_eq_inc_tw, dia_algebraMap_eq_inc_tw, mapCoeff_mapCoeff,
    ← show (PowerSeries.map f).comp PowerSeries.C = PowerSeries.C.comp f from RingHom.ext (PowerSeries.map_C f), ← mapCoeff_mapCoeff, tw_map,
    MC.measureRingMap, MC.inc, MC.inc, mapCoeff_mapCoeff, mapCoeff_mapCoeff]
  exact congrArg (mapCoeff 𝒯.G · _) (RingHom.ext (MC.𝕆.map_of f))

theorem exists_phi {E : Edge p G} {κ : G →ₜ* 𝒯.G} (hκ : E.IsHom 𝒯.E κ) (i : R →+* Λ) [IsLocalHom i] (j : Λ →+* Iwasawa R G) [IsLocalHom j] (ji : ∀ a, j (i a) = algebraMap _ _ a)
    (η : G →* Λˣ) (hη) (jη : ∀ g, j (η g) = of R g⁻¹) : ∃ Φ : E.𝔸 Λ →+* MC.𝔸 R 𝒯.G, E.𝕀 Λ ≤ (maximalIdeal _).comap Φ ∧ (∀ x, MC.Supp (.range κ) (Φ x)) ∧
      (∀ g, Φ (algebraMap Λ _ (η g)) = of _ (κ g)⁻¹) ∧ (∀ x, Φ (E.spec i x) = diagonalRingHom₂ 𝒯 R (Edge.map hκ (.id R) x)) ∧
      ∀ x, Φ (E.twist η hη (E.spec i x)) = algebraMap _ _ (inf 𝒯 R (Edge.map hκ (.id R) x)) := by
  obtain ⟨Φ, f, le, e, a, b⟩ := exists_lift (E := E) (d := 𝒯.d.comp κ.toMonoidHom) (fun g m => (d_eq 𝒯.d_eq).trans (hκ.ker g m)) j
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E.𝔸 Λ →+* MC.𝔸 R 𝒯.G, ∀ x, Ψ x = push _ κ (Φ x) := ⟨(push (𝕆 R) κ).toRingHom.comp Φ, fun _ => rfl⟩
  replace le : E.𝕀 Λ ≤ (maximalIdeal _).comap Ψ := fun x m u => le m (IsUnit.of_map (push (𝕆 R) κ) _ (hΨ x ▸ u))
  replace e (a) : Ψ (algebraMap _ _ a) = MC.inc R 𝒯.G (push _ κ (f a)) := by rw [hΨ, e]; exact push_mapCoeff ..
  have key (τ : E.𝔸 Λ →+* E.𝔸 Λ) (τ₀) (h : Bdry.Extends τ τ₀) (σ : MC.𝔸 R 𝒯.G →+* MC.𝔸 R 𝒯.G) (σ₀ : MC.𝕀 R 𝒯.G →ₐ[PowerSeries R] MC.𝕀 R 𝒯.G)
      (k : ∀ a, σ (MC.inc R _ a) = MC.inc R _ (σ₀ a)) (loc : ∀ a, IsUnit (σ₀ a) → IsUnit a) (u : ∀ a, τ₀ (algebraMap Λ _ a) = algebraMap Λ _ a)
      (v : ∀ g, σ₀ (tw R 𝒯.d (of _ (κ g))) = push _ κ (f (τ₀ (of Λ g)))) (x) : Ψ (τ (E.spec i x)) = σ (diagonalRingHom₂ 𝒯 R (Edge.map hκ (.id R) x)) := by
    refine RingHom.congr_fun (Bdry.hom_ext (F := (Ψ.comp τ).comp (E.spec i)) (F' := (σ.comp (diagonalRingHom₂ 𝒯 R)).comp (Edge.map hκ (.id R))) (maximalIdeal _) (fun y m => ?_) fun y => ?_) x
    all_goals simp only [RingHom.comp_apply]; rw [(E.extends_spec i).eq, h.eq]
    · exact le (Ideal.mem_map_of_mem _ (h.2 ((E.extends_spec i).2 m)))
    rw [e, Edge.map_algebraMap, mapCoeff_id, dia_algebraMap_eq_inc_tw, k]
    refine congrArg _ (RingHom.congr_fun (ringHom_ext' (F := ((σ₀.toRingHom.comp (tw R 𝒯.d)).comp (mapCoeff 𝒯.G PowerSeries.C)).comp (push R κ).toRingHom)
      (F' := (((push _ κ).toRingHom.comp f).comp τ₀).comp (mapCoeff G i)) _ (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_).symm y)
    all_goals intro g; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of, mapCoeff_of, AlgHom.commutes, mapCoeff_algebraMap, tw_alg, u, a, ji]
    exacts [fun u => Two.Aux.small R 𝒯.d (κ g) (loc _ (by rwa [map_sub, map_one, ← tw_of])), v g]
  refine ⟨Ψ, le, fun x => (MC.supp_range_iff κ).2 ⟨_, (hΨ x).symm⟩, fun g => ?_,
    key (.id _) (.id _) ⟨fun _ => rfl, fun _ => id⟩ (.id _) (.id _ _) (fun _ => rfl) (fun _ => id) (fun _ => rfl) (by simp [tw_of, b]),
    key _ _ (E.extends_twist η hη) ((algebraMap (𝕆 R) _).comp (aug (𝕆 R) 𝒯.G).toRingHom) ((Algebra.ofId _ _).comp (aug _ _)) (by simp [MC.inc])
      (fun a u => (Iwasawa.isUnit_iff a).2 (.of_map (algebraMap _ (MC.𝕀 R 𝒯.G)) _ u)) (by simp) fun g => ?_⟩
  · rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), e, a, jη, mapCoeff_of, push_of, MC.inc, mapCoeff_of, map_inv]
  · rw [show Edge.twist₀ η hη (of Λ g) = algebraMap Λ _ (η g) * of Λ g by simp, map_mul, a, b, jη, mapCoeff_of, mul_left_comm, ← map_mul, inv_mul_cancel]
    simp [tw_of]
end

variable (R) [Algebra (Z2 p) R] (s : Bool)

def nu (α : Pole p (F.Idx N)) (V : Set (GL (Fin N) K)) : MC.𝔸 R 𝒯.G :=
  adic (maximalIdeal _) (fun V => algebraMap (𝕆 R) _ (inf 𝒯 R (meas F s 𝒯.S R α V))) fun x => of _ (𝒯.S.π x.det)⁻¹ * if x ∈ V then 1 else 0

theorem continuous_det : Continuous fun x : GL (Fin N) K => 𝒯.S.π x.det := 𝒯.S.π.continuous.comp Matrix.GeneralLinearGroup.continuous_det

variable {R} in
theorem cont_div {f : GL (Fin N) K → MC.𝔸 R 𝒯.G} (h : IsCont (maximalIdeal _) f) : IsCont (maximalIdeal _) fun x : GL (Fin N) K => of _ (𝒯.S.π x.det)⁻¹ * f x :=
  h.mul_left (smooth_char (cont_univ (𝕆 R) 𝒯.G) (continuous_det 𝒯).inv)

variable {R} (N) in
structure IsTw (v : Set (Z2 p)ˣ → MC.𝔸 R 𝒯.G) : Prop extends IsUnitDist v where
  supp : ∀ W, MC.Supp 𝒯.E.D (v W)
  eq : ∀ α V, Kron.IsTest (Vec.cpt K N) V → nu 𝒯 F R s α V = integ v fun z => diagonalRingHom₂ 𝒯 R (meas F s 𝒯.S R α ((cen N F z * ·) ⁻¹' V))

variable (N) in
theorem exists_isTw : ∃ v, IsTw (R := R) N 𝒯 F s v := by
  obtain ⟨G, _, _, _, E, S, un⟩ := Vec.exists_isUniv K
  obtain ⟨κ, hκ, κπ⟩ := un.exists_hom 𝒯.S
  obtain ⟨Λ, _, _, _, i, j, η, _, _, ji, hη, jη⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : PComplete p Λ) (i : R →+* Λ) (j : Λ →+* Iwasawa R G) (η : G →* Λˣ),
      IsLocalHom i ∧ IsLocalHom j ∧ (∀ a, j (i a) = algebraMap _ _ a) ∧ (∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) ∧ ∀ g, j (η g) = of R g⁻¹ := by
    obtain ⟨η, h⟩ : ∃ η : G →* (Iwasawa R G)ˣ, ∀ g, (η g).1 = of R g⁻¹ := ⟨((of R).comp (invMonoidHom (α := G))).toHomUnits, fun _ => rfl⟩
    refine ⟨Iwasawa R G, inferInstance, inferInstance, inferInstance, algebraMap _ _, .id _, η, inferInstance, inferInstance, fun _ => rfl, fun g => ?_, h⟩
    rw [h]; exact of_mem R _
  let _ := (i.comp (algebraMap (Z2 p) R)).toAlgebra
  obtain ⟨Φ, le, su, Φη, e₁, e₂⟩ := exists_phi 𝒯 hκ i j ji η hη jη
  obtain ⟨v, u, h⟩ := EF.Op.exists_twist F s N S Λ η hη
  refine ⟨_, u.map Φ, fun W U q n => (su _ U q n).imp fun _ ⟨⟨g, e⟩, k⟩ => ⟨e ▸ hκ.mem g (un.D_eq.ge trivial), k⟩, fun α V t => ?_⟩
  have m₁ (V) := EF.Op.meas_map F s S R S E.isHom_id i (fun _ _ => rfl) (fun _ => rfl) (U := V) (fun _ _ => rfl) α
  have m₂ (V) (l : V ⊆ Vec.cpt K N) := EF.Op.meas_map F s S R 𝒯.S hκ (.id R) κπ (fun _ => rfl) (fun _ m => κπ _ (l m).2) α
  have d := (EF.Op.isMeas F s N S Λ).dist α
  have c := ((IsCont.of_isSchwartz (IsSch.ite t (1 : Λ))).mul_left (smooth_char (.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη) (h := fun x : GL (Fin N) K => S.π x.det)
    (S.π.continuous.comp Matrix.GeneralLinearGroup.continuous_det))).map _ (EF.Op.Weak.max_le Λ E)
  have al (a : Λ) : E.twist η hη (algebraMap Λ _ a) = algebraMap Λ _ a := by
    rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), Edge.twist_algebraMap]; simp
  have sch : IsSch .univ fun z => meas F s S Λ α ((cen N F z * ·) ⁻¹' V) := EF.Op.LocalMeasure.isSch_of_isLocallyConstant (((smooth_preimage t).comp_continuous (Vec.CoefficientExtension₂.continuous_cen F)).comp _)
  replace h := (h _ c α).trans <| (congrArg _ <| funext fun z => by
    rw [← mul_one (meas ..), ← EF.Op.adic_ite (I := E.𝕀 Λ) (O := .univ) (U := (cen N F z * ·) ⁻¹' V) d
      ⟨(Homeomorph.mulLeft (cen N F z)).isCompact_preimage.2 t.1, t.2.preimage (continuous_const_mul _), Set.subset_univ ((cen N F z * ·) ⁻¹' V)⟩]
    refine congrArg (adic _ _) (funext fun x => ?_)
    rw [al, Algebra.smul_def, ← map_mul, Units.inv_mul_cancel_left, apply_ite (algebraMap Λ _), map_one, map_zero]; rfl).trans (EF.Op.adic_eq_integ u.dist sch)
  replace h := congrArg Φ h
  rw [← RingHom.comp_apply, EF.Op.mu, EF.Op.map_adic (J := maximalIdeal _) d c (Φ.comp (E.twist η hη)) fun x m => le ((Submodule.sub_mem_iff_left _ m).1 (E.twist_sub_mem η hη x))] at h
  refine Eq.trans ?_ (h.trans ((integ_mapₛₗ u.dist sch Φ.toSemilinearMap).symm.trans (congrArg _ (funext fun z => ?_))))
  · simp only [RingHom.comp_apply, al]
    simp only [map_mul, Φη, apply_ite (algebraMap Λ (E.𝔸 Λ)), apply_ite Φ, map_one, map_zero]
    refine (EF.Op.adic_congr (cont_div 𝒯 (.of_isSchwartz (.ite t 1))) fun U k => ?_).trans (congrArg _ (funext fun x => ?_))
    · rw [← m₁, e₂, m₂ U fun x m => t.3 (ite_ne_right_iff.1 (right_ne_zero_of_mul (k.3 m))).1]
    · split_ifs with m; exacts [by rw [κπ _ (t.3 m).2], by rw [mul_zero, mul_zero]]
  · rw [← m₁, ← m₂ ((cen N F z * ·) ⁻¹' V) fun x m => ((Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem_cancel_left (Vec.GroupRingFactorisation.cen_mem F z)).1 (t.3 m)]; exact e₁ _

end ArtinAllFields.EF.An.Diag

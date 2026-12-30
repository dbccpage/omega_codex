import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.LocalUnit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PluckerLinearForm
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues
open scoped Classical PowerSeries
open Filter Topology IsLocalRing Function
open ArtinSoluble (PComplete IsFiniteZpModule Iwasawa)
open ArtinSoluble.CA (IsCNL)
open ArtinSoluble.L ArtinSoluble.L.Loc
open ArtinSoluble.L.Vec hiding far
open MC (Ints 𝕆 onePow)
open scoped MC MC.Det
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {M : Model 𝔈 K} {s : Bool} {V : Vectors M .one} {G H Λ Λ' I I' A A' : Type}
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] [CommRing I] [IsCNL I] [PComplete p I] [CommRing I'] [IsCNL I'] [PComplete p I'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {la : Kˣ →* Multiplicative ℤ_[p]} (σ : Spot la) (ι : Kˣ →ₜ* H)

theorem exists_of {E : Edge p G} (S : Vec.Site K E) {q : I →+* A} {i : Z2 p →+* I} {ε η : Kˣ → I} {D : E.𝔸 Λ →+* A} (le : E.𝕀 Λ ≤ (maximalIdeal A).comap D) (f : Iwasawa Λ G →+* I) [IsLocalHom f]
    (a : ∀ a, D (algebraMap _ _ a) = q (f a)) (b : ∀ z, f (algebraMap Λ _ (algebraMap _ Λ z)) = i z) (c : ∀ z, f (ArtinSoluble.Iwasawa.of Λ (S.π z)) = ε z) (ψ : G →* Λˣ)
    (sm : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal Λ) (d : ∀ z, f (algebraMap Λ _ (ψ (S.π z))) = η z) : ∃ u, IsExplicitLocalUnit s V q i ε η u := by
  obtain ⟨l, ul, hl⟩ := exists_ratio s V Λ S
  obtain ⟨v, uv, hv⟩ := (cen_one M Λ).exists_twist s S sm
  have ct := ((cen_one M Λ).twisted S sm).cont
  rw [twf_onU_one_eq] at hv ct
  obtain ⟨x, y⟩ := at_twist le f a b c ψ sm d
  have e (z) : _ = (q ∘ η) z := (a _).trans (congrArg q (d z))
  refine ⟨_, ((ul.map (E.twist ψ sm)).mul uv).map D, ?_, G, Λ, _, _, ‹_›, _, ‹_›, ‹_›, _, E, S, _, _, x, y, fun α => ?_⟩
  · rw [← funext (map_onUnits (D.comp (algebraMap Λ _)) (η := fun z => (ψ (S.π z)).1) (η' := q ∘ η) fun z _ => by rw [← e, ← IsScalarTower.algebraMap_apply]; rfl)]
    exact (An.MeasureScalarRules.cont_algebraMap ct).map D le
  rw [← map_vec le ct e, ← D.map_mul, mul_assoc, ← hv, ← RingHom.map_mul, hl]; rfl

variable (p H) in
def ed : GroupOverPadicInt p (Multiplicative ℤ_[p] × H) := ⟨.fst _ _, (.ofAdd 1, 1), rfl⟩
def site : Vec.Site K (ed p H).E := ⟨.prod (σ.D.l.comp σ.S.π) ι, fun _ _ => trivial, σ.S.ker⟩

set_option maxHeartbeats 800000 in
include σ in
variable (s V Λ) in
theorem exists_localUnit : ∃ u, IsExplicitLocalUnit s V (MC.inc Λ H) ((algebraMap Λ⟦X⟧ _).comp (PowerSeries.C.comp (algebraMap (Z2 p) Λ))) (fun z => algebraMap Λ⟦X⟧ _ (onePow Λ (la z)))
    (fun z => ArtinSoluble.Iwasawa.of _ (ι z)) u := by
  obtain ⟨L, _, _, _, _, c, ψ, sm, loc, cz, cψ⟩ : ∃ (L : Type) (_ : CommRing L) (_ : IsCNL L) (_ : PComplete p L) (_ : Algebra (Z2 p) L) (c : L →+* MC.𝕀 Λ H) (ψ : Multiplicative ℤ_[p] × H →* Lˣ),
      (∀ g, (ψ g).1 - 1 ∈ maximalIdeal L) ∧ IsLocalHom ((MC.inc Λ H).comp c) ∧ (∀ z : Z2 p, c (algebraMap _ L z) = algebraMap Λ⟦X⟧ _ (.C (algebraMap _ Λ z))) ∧ ∀ g, c (ψ g) = ArtinSoluble.Iwasawa.of _ g.2 :=
    ⟨Iwasawa Λ H, _, {}, inferInstance, ((algebraMap Λ _).comp (algebraMap (Z2 p) Λ)).toAlgebra, ArtinSoluble.Iwasawa.mapCoeff H PowerSeries.C, (ArtinSoluble.Iwasawa.univChar Λ H).comp (.snd _ _),
      fun g => by simpa using MC.Det.of_sub (p := p) (R := Λ) g.2, MC.Det.isLocal (p := p) (fun g => by simpa [MC.inc] using MC.Det.of_sub (p := p) (R := 𝕆 Λ) g) 
        (fun r u => notMem_maximalIdeal.1 fun m => MC.𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ m) (by simpa [MC.inc] using u)),
      fun z => ArtinSoluble.Iwasawa.mapCoeff_algebraMap _ (algebraMap _ Λ z), fun _ => by simp⟩
  obtain ⟨f, _, fa, fo : ∀ g, _ = algebraMap _ (MC.𝕀 Λ H) (onePow Λ ((ed p H).l g)).1⟩ := MC.Det.exists_hom (p := p) c (fun _ u => loc.1 _ (u.map (MC.inc Λ H)))
    ((Units.map (algebraMap Λ⟦X⟧ (MC.𝕀 Λ H)).toMonoidHom).comp ((onePow Λ).comp (ed p H).l.toMonoidHom)) fun g => by
      have := map_nonunit (algebraMap _ (MC.𝕀 Λ H)) _ (onePow_mem (O := Λ) ((ed p H).l g))
      rwa [map_sub, map_one] at this
  have le : ((ed p H).E.I L).map ((MC.inc Λ H).comp f) ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 <| (ed p H).E.I_le
    (fun a i => by rw [Ideal.mem_comap, RingHom.comp_apply, fa]; exact map_nonunit ((MC.inc Λ H).comp c) a i)
    fun g _ e => by simp [fo, show (ed p H).l g = 1 from Subtype.ext e]
  obtain ⟨D, e⟩ := Bdry.exists_lift (T := (ed p H).E.T L) _ _ le (by
    simpa only [RingHom.comp_apply, Edge.T, map_sub, map_one, fo, MC.inc, ArtinSoluble.Iwasawa.mapCoeff_algebraMap] using
      (An.Two.Aux.onePow_ne Λ (show (ed p H).l (ed p H).E.γ ≠ 1 from one_ne_zero (α := ℤ_[p]))).map (algebraMap _ (MC.𝔸 Λ H)))
  have le : (ed p H).E.𝕀 L ≤ (maximalIdeal _).comap D := Ideal.map_le_iff_le_comap.2 fun a i => by
    rw [Ideal.mem_comap, Ideal.mem_comap, e]; exact le (Ideal.mem_map_of_mem _ i)
  exact exists_of (site σ ι) le f (fun a => (e a).trans (RingHom.comp_apply ..)) (fun _ => by rw [fa, cz]; rfl) (fun z => by rw [fo, ← σ.l_π]; rfl) ψ sm fun _ => by rw [fa, cψ]; rfl

theorem exists_coef {φ : GL (Fin 1) K → ℂ_[p]} (c : IsLocallyConstant φ) (su : support φ ⊆ cpt K 1) :
    ∃ Φ, IsCc Φ ∧ coef .one Φ = φ ∧ ∀ g h, φ g = φ h → Φ g = Φ h :=
  ⟨fun k => .of fun _ _ => φ k, ⟨c.comp fun x => Matrix.of fun _ _ => x, .intro' RationalInterpolation.isCompact_cpt RationalInterpolation.isClopen_cpt.1 fun g n => Matrix.ext fun _ _ => notMem_support.1 (mt (@su g) n)⟩,
    CharacterCase.PluckerOverconvergence.coef_one φ, fun _ _ e => by simp only [e]⟩

theorem exists_ind : ∃ Φ, IsCc Φ ∧ coef .one Φ = onU (1 : Kˣ → ℂ_[p]) ∧ ∀ g h, onU (1 : Kˣ → ℂ_[p]) g = onU 1 h → Φ g = Φ h :=
  exists_coef (LocallyConstant.charFn ℂ_[p] (RationalInterpolation.isClopen_cpt (K := K) (N := 1))).2 (support_onUnits_subset _)

theorem ideal_le_comap_specialization (D : GroupOverPadicInt p G) : D.E.𝕀 Λ ≤ (maximalIdeal (𝕆 Λ)).comap ((toO Λ).comp (D.sp Λ)) := fun x m => by
  have := Ideal.Quotient.eq_zero_iff_mem.1 ((red_zero (e := 1)).2 ((pow_one (Bdry.ideal (PowerSeriesMaxIdealExtension Λ) .X)).ge ((D.extends_specialization (O := Λ)).mem m)))
  rwa [pow_one, ← MC.𝕆.maximalIdeal_eq] at this

instance (D : GroupOverPadicInt p G) : IsLocalHom (D.sp₀ Λ) := MC.Det.isLocal (p := p) (fun g => by rw [GroupOverPadicInt.sp₀_of]; exact onePow_mem _) fun _ u => by
  simpa [GroupOverPadicInt.sp₀_alg] using u.map PowerSeries.constantCoeff

theorem sp_eq (D : GroupOverPadicInt p G) (a) : (toO Λ).comp (D.sp Λ) (algebraMap _ _ a) = MC.𝕆.of Λ (D.sp₀ Λ a) := congrArg (toO Λ) (D.extends_specialization.eq a)

set_option maxHeartbeats 800000 in
theorem IsExplicitLocalUnit.values [Ints p Λ] (hz : ∀ z : Z2 p, ee p Λ (algebraMap _ Λ z) = ((z : PadicAlgCl p) : ℂ_[p])) {w t} (ht : IsTestFunctionVector (F := M) s .one w t) {ψ : H →* Λˣ}
    (sm : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal Λ) (wt : ∀ᶠ z in 𝓝 1, ee p Λ (ψ (ι z)).1 = (algHom w z).1) {u}
    (h : IsExplicitLocalUnit s V (MC.𝕆.of Λ) (PowerSeries.C.comp (algebraMap (Z2 p) Λ)) (fun z => onePow Λ (la z)) (fun z => .C (ψ (ι z)).1) u) :
    ee p Λ ∘ onU (fun z => (ψ (ι z)).1) ∈ LA .one w ∧ ∃ (x : _ → BB Λ) (C : RootOfUnityPoint p → ℂ_[p]), (∀ α, toO Λ (x α) = u * toO Λ (σ.D.sp Λ (KernelInterpolation.vec M s σ.S (onU fun z => (ψ (ι z)).1) α))) ∧ IsBoundedNullFamily x ∧
    (pts p Λ).Has x (fun ξ α => C ξ * t (tw ((σ.D.θ ξ).comp σ.S.π) ξ.1 (ee p Λ ∘ onU fun z => (ψ (ι z)).1)) α) ∧
    ∀ᶠ ξ in far p, ∀ χ : Kˣ →ₜ* ℂ_[p]ˣ, (∀ z, (χ z).1 = evH Λ ξ (onePow Λ (la z)) * ee p Λ (ψ (ι z))) → V.u s 1 (2 * ξ.1) χ * C ξ = 1 := by
  obtain ⟨G, _, _, _, D, S, η, one, hl, log, hη⟩ : ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (D : GroupOverPadicInt p G) (S : Vec.Site K D.E) (η : G →* Λˣ),
      (∀ g, (η g).1 - 1 ∈ maximalIdeal Λ) ∧ (∀ z, D.l (S.π z) = la z) ∧ (∀ u : Kˣ, ‖(u : K)‖ = 1 → (D.E.ℓ (S.π u)).toAdd = logNorm (u : K)) ∧ ∀ z, ψ (ι z) = η (S.π z) :=
    ⟨_, _, _, inferInstance, ed p H, site σ ι, ψ.comp (.snd _ _), fun _ => sm _, σ.l_π, σ.log, fun _ => rfl⟩
  have θ (ξ) : (σ.D.θ ξ).comp σ.S.π = (D.θ ξ).comp S.π := ContinuousMonoidHom.ext fun z => Units.ext <|
    (σ.D.evalAtRoot_onePow (O := Λ) ξ (σ.S.π z)).symm.trans (by rw [σ.l_π, ← hl]; exact D.evalAtRoot_onePow ξ _)
  simp only [hη, θ] at wt h ⊢
  obtain ⟨δ, r, eδ, w₀, w₁, lim⟩ := exists_far 𝔈 log one wt
  obtain ⟨Φ, cc, co, fn⟩ := exists_ind (K := K)
  have ef (g) : ee p Λ (onU (fun z => (η (S.π z)).1) g) = coef .one Φ g / δ (S.π g.det) := by
    rw [map_onUnits _ fun z _ => eδ _, co]; simp [onU, ite_div]
  refine ⟨⟨_, cc_mul cc (det_smooth w₀.1.smooth).inv, fun g => ?_⟩, ?_⟩
  · rw [coef_mul, Pi.inv_apply, w₀.smoothPart_val_eq_div, Function.comp_apply, ef, show δ.comp S.π g.det = δ (S.π g.det) from rfl]; field_simp
  have W := V.isVectors S Λ
  have ne := lim.eventually (S.of_far (V.isScalars.ne_zero s 1 .one))
  refine ⟨fun α => D.sp Λ (D.E.twist η one (V.a S Λ s (ind M Λ) α)), fun ξ => (V.u s 1 (2 * ξ.1) ((D.θ ξ * δ).comp S.π))⁻¹, fun α => ?_,
    (IsBoundedNullFamily.map (W.null s _) (D.E.extends_twist η one) (by apply Edge.twist₀_sub_mem)).map D.extends_specialization (by simp [GroupOverPadicInt.sp₀_T]),
    (Pts.Has.map (P := ptsOf Λ (D.near δ)) ⟨(W.null s _).imp fun _ h => h.1, ?_⟩ (ptsOf Λ D.near_one) (D.E.extends_twist η one) fun ξ x => ?_).map _ D.extends_specialization fun ξ a => D.evalAtRoot_specialization ξ a,
    ne.mono fun ξ ne χ e => ?_⟩
  · have ct := ((cen_one M Λ).twisted S one).cont
    rw [twf_onU_one_eq] at ct
    exact (h.eq (S := σ.S) ⟨ideal_le_comap_specialization σ.D, σ.D.sp₀ Λ, inferInstance, sp_eq _, fun _ => GroupOverPadicInt.sp₀_alg .., fun z _ => by rw [GroupOverPadicInt.sp₀_of, σ.l_π]⟩
      (at_twist (S := S) (ideal_le_comap_specialization D) (D.sp₀ Λ) (sp_eq _) (fun _ => GroupOverPadicInt.sp₀_alg ..) (fun z => by rw [GroupOverPadicInt.sp₀_of, hl]) η one fun _ => GroupOverPadicInt.sp₀_alg ..).2 α).symm.trans
      (congrArg _ (map_vec (ideal_le_comap_specialization σ.D) ct (fun z => by rw [sp_eq, GroupOverPadicInt.sp₀_alg]; rfl) α).symm)
  · have val := W.value s (ind M Λ) ℂ_[p] (ee p Λ) (isPoint_ee p Λ) hz 1 Unit (fun _ => 1) (fun _ => Φ) (fun _ => cc)
      (fun _ z g => (one_smul ℂ_[p] _).trans (fn _ _ (by simp [onU, cen_mul_mem]))) (by simp [co, ind, onU])
    filter_upwards [lim.eventually val, ne] with ξ val ne α
    rw [eq_inv_mul_iff_mul_eq₀ (ne (ht.posOn (w₁ ξ)))]
    refine (val (ht.posOn (w₁ ξ)) α).symm.trans ?_
    rw [Fintype.sum_unique, smul_eq_mul, mul_one, Nat.mul_div_cancel_left _ two_pos, ht.dilate (w₁ ξ) cc]
    refine congrArg (t · α) (funext fun g => ?_)
    rw [comp_def]; simp only [ef]
    exact div_mul_eq_div_div_swap ..
  · simp only [ptsOf]
    rw [mul_comm (D.θ ξ)]
    exact (isPoint_ee p Λ).ev_twist _ _ η _ δ eδ x _
  rw [show χ = (D.θ ξ * δ).comp S.π from ContinuousMonoidHom.ext fun z => Units.ext (by rw [e, ← hl, D.evalAtRoot_onePow, eδ]; rfl)]
  exact mul_inv_cancel₀ (ne (ht.posOn (w₁ ξ)))

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues

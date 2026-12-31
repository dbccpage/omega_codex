import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.MultilinearLimit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.WeierstrassDivision
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.TestVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.GenericPrincipalSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.JetDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Polynomial hiding map_div
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {B : Base p} {W : Basic} {L : LimitField p} {V : Values B W} {ν : Ch L}
  {S : Set (Place p)} {Λ R A : Type} [CommRing Λ] [IsLocalRing Λ] {X : Forms B W L Λ} [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A] {J : Jet X R A} {F : ∀ v : B.PrimesAboveP L, Model 𝔈 v.K} {𝒱 : Weight W.N}

variable (J ν) in
abbrev Jet.IsJetEquivariant (σ : Scalar F 𝒱 (Cl L.toSubgroup S) A) : Prop :=
  Equivariant J.line J.ω (fun v => B.comp v.emb ν) (fun v => B.comp v.emb (toCl _ S)) σ

theorem unrOut_tw (hν : Z.UnrOut S ν) (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) : Z.UnrOut S (tw ν χ) := fun w hw i hi =>
  show ν i * χ (toCl _ S i) = 1 by rw [hν w hw i hi, ← cl_coe, cl_eq_one_of_mem_I hw hi, map_one, one_mul]

theorem Jet.IsScalars.isHecke_of_jet_limit [IsScalarTower ℂ_[p] R A] {G S' T ρ E μ} (h : J.IsScalars V F 𝒱 G S S' T ρ E μ) {χ : LimitFieldTwist L} {f : ℕ → GQ → ℂ_[p]}
    (hf : ∀ᶠ m in NatHyperfilter, Almost B (G m) (T m) (J.e · m) (fun v => χ.comp (B.loc L v.emb)) (ρ m) (f m))
    (mem : ∀ᶠ m in NatHyperfilter, f m ∈ CharacterLocallyConstantSpan p (G m) (T m)) {ℓ : _ → A}
    (hℓ : ∀ t, J.Has (fun x m => μ x m t (f m)) (ℓ t)) : IsHecke J.line J.ω (fun v => B.comp v.emb χ) ℓ := by
  intro t ht v c α hα s
  refine (J.isSph v).follows (J.generic v) (hα.inv s fun β => ℓ (Function.update t v ((J.line v).proj _ β))) fun x hx => ?_
  have co (g) := J.aeval (a := algebraMap R A ∘ J.ω v) (J.sph v) (x g)
  simp only [MvPolynomial.aeval_algebraMap_apply] at co
  rw [comb, Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.sum, Algebra.smul_def]
  refine J.eq_of_near (J.sum (fun g => J.mul (co g) (hℓ _)) _) J.zero fun ε ε0 y => ?_
  choose C hC using fun g => J.bdd (co g) y
  have big (r : ℝ) : ∀ᶠ n : ℕ in atTop, r ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop r
  obtain ⟨n, n1, n2, n3, n4, n5⟩ := ((eventually_ge_atTop c).and <| (big ‖α‖).and <| (eventually_all.2 fun v => big ‖t v‖).and <|
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const ε0).and <| x.support.eventually_all.2 fun g _ => (big (C g)).and <|
      eventually_all.2 fun i => eventually_all.2 fun j => (big ‖g i j‖).and (big ‖g⁻¹ i j‖)).exists
  filter_upwards [mem, hf, h.nearly y n, J.par y, x.support.eventually_all.2 fun g _ => hC g] with m mem a b par bd
  have := b _ _ mem a t (fun v => ⟨ht v, n3 v⟩) v α (hα.mono n1) n2 s _ (hx _ _ (par v).2) fun g hg =>
    (n5 g (Finsupp.support_mapRange hg)).imp_left (bd g (Finsupp.support_mapRange hg)).trans
  rw [comb, Finsupp.sum_mapRange_index (by simp)] at this
  rw [sub_zero]; exact this.trans n4

theorem Jet.IsJetEquivariant.map {σ : Scalar F 𝒱 (Cl L.toSubgroup S) A} (h : J.IsJetEquivariant ν σ)
    (D : Meas p (Cl L.toSubgroup S) A →L[ℂ_[p]] Meas p (Cl L.toSubgroup S) A) (lin : ∀ (a : A) μ, D (a • μ) = a • D μ)
    (k : ∀ (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) (μ : Meas p (Cl L.toSubgroup S) A), (∀ ψ : Chars (Cl L.toSubgroup S) ℂ_[p],
      (∀ v : B.PrimesAboveP L, ψ.comp (B.comp v.emb (toCl _ S)) = χ.comp (B.comp v.emb (toCl _ S))) → μ (fn ψ) = 0) → D μ (fn χ) = 0) :
    J.IsJetEquivariant ν (D.compContinuousMultilinearMap σ) := by
  intro χ t ht v c α hα s x hx
  have e (m : _ → Meas p (Cl L.toSubgroup S) A) (f) : comb x (m · f) = (∑ g ∈ x.support, algebraMap R A (x g) • m g) f := by
    simp [comb, Finsupp.sum, Algebra.smul_def]
  refine (e (fun g => D _) _).trans ?_
  simp only [← lin, ← map_sum]
  refine k χ _ fun ψ eq => ?_
  have := h ψ
  simp only [eq] at this
  exact (e _ _).symm.trans (this t ht v c α hα s x hx)

variable [B.Over L.toSubgroup] [hS : Fact (IsLevel L.toSubgroup S)]

variable (B) in
omit [B.Over L.toSubgroup] in
theorem exists_inertia_eps (g : L.toSubgroup) (a : 𝔾 p) : ∃ n ≠ 0, ∃ τ : L.toSubgroup, τ.1 ∈ (B.place a).I ∧ eps p τ = eps p (g.1 ^ n) := by
  obtain ⟨x, hx, e⟩ := exists_mem_I_eps_eq (B.place_mem a) (eps p g)
  obtain ⟨n, n0, -, hn⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero (LimitField.finiteIndex L).1 x
  exact ⟨n, n0.ne', ⟨_, hn⟩, pow_mem hx n, by simp [e]⟩

theorem mem_edge_D {a : 𝔾 p} {τ : L.toSubgroup} (h : τ.1 ∈ (B.place a).I) : toCl _ S τ ∈ (edge B L S).D :=
  Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem (B.place_mem a) ⟨τ, h, rfl⟩)

variable (B L S) in
theorem exists_deep_unit : ∃ φ : L.toSubgroup, eps p φ = 1 ∧ toCl _ S φ ∈ (edge B L S).D ∧ (edge B L S).ℓ (toCl _ S φ) ≠ 1 := by
  obtain ⟨x, hx, hL, ne⟩ := B.exists_ell_ne L (B.place_mem 1)
  lift x to L.toSubgroup using hL
  obtain ⟨a, (ha : a ∉ B.LimitFieldOfE), -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.1 B.index_EL_eq_two
  obtain ⟨n, n0, τ, hτ, e⟩ := exists_inertia_eps B x a
  have ell := Base.HasEll.ellOn_apply (B := B) (π := toCl L.toSubgroup S)
  refine ⟨x ^ n / τ, by simp [e], by rw [map_div, map_pow]; exact div_mem (pow_mem (mem_edge_D hx) n) (mem_edge_D hτ), fun h => ?_⟩
  have k : B.ellOn (toCl _ S) (toCl _ S τ) = (B.ellOn (toCl _ S) (toCl _ S (x ^ n)))⁻¹ := by
    rw [ell, ell, B.ell_inertia hτ, Subgroup.coe_pow, B.ell_inertia (pow_mem hx n), e]
    simp [Base.sign, ha]
  rw [Base.edge_ℓ, map_div, map_div, k] at h
  simpa [ell, n0, ne] using congr_arg Multiplicative.toAdd h

theorem eventually_isUnit_eval [IsLocalRing A] {G : Type} [CommGroup G] [TopologicalSpace G] (E : Edge p G) {d : G} (hd : d ∈ E.D)
    (ne : E.ℓ d ≠ 1) {P : A[X]} (hP : ∃ i, IsUnit (P.coeff i)) : ∀ᶠ χ in E.near ℂ_[p], IsUnit (P.eval (algebraMap ℂ_[p] A (χ d))) := by
  obtain ⟨i, hi⟩ := hP
  have fin := (finite_setOf_isRoot (p := P.map (IsLocalRing.residue A)) fun h => (hi.map (IsLocalRing.residue A)).ne_zero
    (by rw [← coeff_map, h, coeff_zero])).preimage ((IsLocalRing.residue A).comp (algebraMap ℂ_[p] A)).injective.injOn
  have avoid (a : ℂ_[p]) : ∀ᶠ χ in E.near ℂ_[p], (χ d : ℂ_[p]) ≠ a := by
    by_cases h : ‖a - 1‖ < 1
    · obtain ⟨r, r0, r1⟩ := exists_between h
      obtain ⟨m, hm⟩ := E.exists_pow_le (C := ℂ_[p]) hd ne
      filter_upwards [hm, E.eventually_le_pow ℂ_[p] r1 m] with χ h k e using (k.trans h).not_gt (e ▸ r0)
    · exact .of_forall fun χ e => h (e ▸ E.norm_lt_of_mem χ hd)
  filter_upwards [fin.eventually_all.2 fun a _ => avoid a] with χ h
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun e => h _ ((eval_map_apply _ _).trans e) rfl

theorem edge_D_le {l : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p]} (h : ∀ (v : B.PrimesAboveP L) u, l (B.comp v.emb (toCl _ S) u) = 1) :
    (edge B L S).D ≤ l.toMonoidHom.ker := by
  refine iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨v, g, hg, rfl⟩ := (B.isReps L).surj w hw
  obtain ⟨s, hs⟩ := B.mem_D.1 (Place.I_le_D _ (Place.mem_I_smul.1 hx))
  lift g to L.toSubgroup using hg
  obtain ⟨s, e⟩ : ∃ s, B.loc L v.emb s = g⁻¹ * x * g :=
    ⟨⟨s, by rw [B.fixingSubgroup_fld]; exact show B.dec _ s ∈ L.toSubgroup from hs ▸ (g⁻¹ * x * g).2⟩, Subtype.ext hs⟩
  have : l.comp ((toCl _ S).comp (B.loc L v.emb)) = 1 := onUnits_injective (ContinuousMonoidHom.ext (h v))
  simpa [e] using DFunLike.congr_fun this s

variable [IsScalarTower ℂ_[p] R A] [IsIso B]

theorem isCrit_tw_mul {t} {χ ξ : Chars (Cl L.toSubgroup S) ℂ_[p]} (h : IsCrit B W t (tw ν χ)) (f : IsOfFinOrder ξ) : IsCrit B W t (tw ν (χ * ξ)) := by
  let m : Chars (Cl L.toSubgroup S) ℂ_[p] →* Ch L := .mk' (·.comp (toCl _ S)) fun _ _ => rfl
  rw [show tw ν (χ * ξ) = tw ν χ * m ξ from ContinuousMonoidHom.ext fun g => (mul_assoc (ν g) _ _).symm]
  exact h.mul (m.isOfFinOrder f)

theorem Jet.HasScalars.exists_scalar_with_euler_factors (h : J.HasScalars V F 𝒱) (hT : J.Takes V ν) (hμ : Deep.HasMu L.toSubgroup) :
    ∃ (c : Bool → Aˣ) (y : Bool → L.toSubgroup), ∀ S [Fact (IsLevel L.toSubgroup S)], X.S₀ ⊆ S → Z.UnrOut S ν → ∀ φ : L.toSubgroup, eps p φ = 1 →
      ∃ (P : A[X]) (σ : Scalar F 𝒱 (Cl L.toSubgroup S) A), (∃ i, IsUnit (P.coeff i)) ∧ J.IsJetEquivariant ν σ ∧ ∀ t,
        (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = (edge B L S).θ ζ n * δ → IsCrit B W t (tw ν χ) →
          σ (fun v => (J.line v).t (F v) 𝒱 t (B.comp v.emb (tw ν χ))) (fn χ) = P.eval (algebraMap ℂ_[p] A (χ (toCl _ S φ))) *
            (c t * (χ (toCl _ S (y t)) * V.scal t J.ϰ n (tw ν χ) : ℂ_[p]) • (edge B L S).val J.ι (V.Θ X ν S t) χ) := by
  obtain ⟨c, y, h⟩ := h
  refine ⟨fun t => ν (y t) • c t, y, fun S hS sub hν φ hφ => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, Z.IsFieldSeq L.toSubgroup G :=
    (FixedSeq.nonempty (K := L) (isPrimeSet_empty _)).elim fun Y => ⟨fun m => (Y.K' m).toSubgroup.comap (ofAbsGaloisRat p), Y.field⟩
  obtain ⟨S', hS'⟩ := hG.exists_setSeq hS.1.toIsPrimeSet
  obtain ⟨U, hU⟩ := exists_shrinks hS.1.toIsPrimeSet φ hφ
  obtain ⟨ρ, b, ρ0, h⟩ := h G S S' hG hS.1 sub hS' φ U hU
  obtain ⟨d, q, hq, deep⟩ := exists_deep hμ hG hS.1 hS' J.emb hU ρ0 b
  obtain ⟨P, r, μ, hP, h⟩ := h d q hq
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨σ, hσ⟩ := J.exists_scalar hG hS' (fun _ => Set.subset_union_left) hC h.analytic hν
  have equi : J.IsJetEquivariant ν σ := fun χ => (deep _ (unrOut_tw hν χ)).elim fun f hf =>
    (hf.1.exists_lifts (hf.2.mono fun _ h => h.isFn) fun m => lt_min one_pos (ρ0 m)).elim fun f' ⟨l, d⟩ =>
      h.isHecke_of_jet_limit ((hf.2.and l.2).mono fun m h => h.1.of_dist h.2 (d m) fun _ _ => norm_twist (tw ν χ) _) l.2 fun t => hσ t (fn χ) f' l
  obtain ⟨D, lin, hD⟩ : ∃ D : Meas p (Cl L.toSubgroup S) A →L[ℂ_[p]] Meas p (Cl L.toSubgroup S) A, (∀ (a : A) μ, D (a • μ) = a • D μ) ∧
      ∀ μ χ, D μ (fn χ) = (tw ν χ (φ ^ r) : ℂ_[p]) • μ (fn χ) := by
    generalize φ ^ r = g
    refine ⟨.precomp A ((ν g : ℂ_[p]) • ContinuousMap.compCLM ℂ_[p] ℂ_[p] (.mulLeft (toCl _ S g))), fun _ _ => rfl, fun μ χ => ?_⟩
    rw [← map_smul]; exact congr_arg μ (by ext; simp [tw, mul_assoc])
  refine ⟨P.comp (Polynomial.C (algebraMap ℂ_[p] A (ν φ)) * Polynomial.X), _,
    hP.imp fun i h => by rw [comp_C_mul_X_coeff]; exact h.mul (((ν φ).isUnit.map _).pow i), equi.map D lin fun χ μ k => by rw [hD, k χ fun _ => rfl, smul_zero], fun t => ((hT S sub hν).2 t).2.mono ?_⟩
  rintro n δ - val ζ χ e ⟨χ', k, lift, crit⟩
  obtain ⟨E, hE, eq⟩ := h.val t _ χ' k (unrOut_tw hν χ) lift crit
  refine (hD _ _).trans ?_
  obtain ⟨s, u, hu, val⟩ := val ζ χ e χ' k S' lift crit hS'
  replace val := J.mul hE val
  rw [mul_left_comm _ u.val] at val
  erw [u.mul_right_inj.1 <| J.unique (J.mul hu <| hσ _ (fn χ) χ' (.mono ⟨by rintro s ⟨_, hg⟩ rfl; exact lift.lim s hg,
    (lift.isChar hG hS' hS.1.2 (unrOut_tw hν χ)).mono fun _ h => Submodule.subset_span (.inl h)⟩ fun _ => Set.subset_union_left))
    val fun x => (eq x).mono fun m k => (congrArg (s x m * ·) k).trans (mul_left_comm ..)]
  rw [smul_mul_assoc, smul_smul, ← Units.val_mul, map_div, mul_div_cancel, show tw ν χ (y t) = ν (y t) * χ (toCl _ S (y t)) from rfl]
  rw [show tw ν χ φ = ν φ * χ (toCl _ S φ) from rfl]
  simp only [eval_comp, eval_mul, eval_C, eval_X, Units.val_smul, Units.smul_def, Units.val_mul, Algebra.smul_def, map_mul]; ring

theorem Jet.HasScalars.exists_scalar (C : Type) [NontriviallyNormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [IsAlgClosed C]
    [IsUltrametricDist A] [NormedAlgebra C A] [IsScalarTower ℂ_[p] C A] [FiniteDimensional C A] [IsLocalRing A]
    (h : J.HasScalars V F 𝒱) (hT : J.Takes V ν) (hμ : Deep.HasMu L.toSubgroup) :
    ∃ (c : Bool → Aˣ) (y : Bool → L.toSubgroup), ∀ S [Fact (IsLevel L.toSubgroup S)], X.S₀ ⊆ S → Z.UnrOut S ν →
      (∃ l : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], l ≠ 1 ∧ ∀ (v : B.PrimesAboveP L) u, l (B.comp v.emb (toCl _ S) u) = 1) →
      ∃ σ : Scalar F 𝒱 (Cl L.toSubgroup S) A, J.IsJetEquivariant ν σ ∧ ∀ t, J.Interp V ν σ t (c t) (y t) fun χ => IsCrit B W t (tw ν χ) := by
  obtain ⟨c, y, h⟩ := h.exists_scalar_with_euler_factors hT hμ
  refine ⟨c, y, fun S _ sub hν ⟨l, l1, hl⟩ => ?_⟩
  have lD : ∀ d ∈ (edge B L S).D, l d = 1 := edge_D_le hl
  obtain ⟨φ, hφ, ne⟩ : ∃ φ : L.toSubgroup, eps p φ = 1 ∧ l (toCl _ S φ) ≠ 1 := by
    obtain ⟨g, hg⟩ := (toCl_surjective _ _).exists.1 (DFunLike.ne_iff.1 l1)
    obtain ⟨n, n0, τ, hτ, e⟩ := exists_inertia_eps B g 1
    exact ⟨g ^ n / τ, by simp [e], by simpa [lD _ (mem_edge_D hτ), n0] using hg⟩
  obtain ⟨φ', hφ', mem, ell⟩ := exists_deep_unit B L S
  obtain ⟨P, σ, hP, equi, val⟩ := h S sub hν φ hφ
  obtain ⟨P', σ', hP', -, val'⟩ := h S sub hν φ' hφ'
  obtain ⟨D, lin, hD⟩ := exists_div C l (φ := toCl _ S φ) (fun s hs => by
    obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup (p := p) hs
    obtain ⟨n, hn⟩ := Cl.exists_pow_mem U
    exact mem_atTop_sets.2 ⟨n, fun m le => hU (show _ ^ _ ∈ U by rw [← Nat.sub_add_cancel le, pow_add, pow_mul]; exact hn _)⟩) ne hP
  have loc (χ : Chars (Cl L.toSubgroup S) ℂ_[p]) (ξ : Chars (Multiplicative ℤ_[p]) ℂ_[p]) {g} (h : l g = 1) : (χ * ξ.comp l) g = χ g := by simp [h]
  refine ⟨_, equi.map D lin fun χ μ k => hD χ μ 0 fun ξ _ a _ =>
    (k _ fun v => ContinuousMonoidHom.ext fun u => loc χ ξ (hl v u)).trans (mul_zero _).symm, fun t r hr => ?_⟩
  filter_upwards [val t r hr, val' t r hr, far_of_near (eventually_isUnit_eval _ mem ell hP') r hr] with n v v' unit ev δ hδ ζ χ e crit
  obtain ⟨u, hu⟩ := unit ev δ hδ ζ
  rw [← e] at hu
  refine (hD χ _ (u⁻¹.1 • σ' fun v => (J.line v).t (F v) 𝒱 t (B.comp v.emb (tw ν χ))) fun ξ fin a ha => ?_).trans ?_
  · have ball : δ * ξ.comp l ∈ Chars.ball ℂ_[p] (edge B L S).D r := fun d hd => by rw [loc δ ξ (lD d hd)]; exact hδ d hd
    have crit' := isCrit_tw_mul (ξ := ξ.comp l) crit ((Chars.pull l).isOfFinOrder fin)
    have same (v : B.PrimesAboveP L) : B.comp v.emb (tw ν χ) = B.comp v.emb (tw ν (χ * ξ.comp l)) :=
      ContinuousMonoidHom.ext fun u => congr_arg (B.comp v.emb ν u * ·) (loc χ ξ (hl v u)).symm
    simp only [same, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [v' ev _ ball ζ _ (by rw [e, mul_assoc]) crit', loc χ ξ (lD _ mem), ← hu, Units.inv_mul_cancel_left, ← ha]
    exact v ev _ ball ζ _ (by rw [e, mul_assoc]) crit'
  · rw [ContinuousLinearMap.smul_apply, v' ev δ hδ ζ χ e crit, ← hu, smul_eq_mul, Units.inv_mul_cancel_left]

end ArtinSoluble.L.Multivectors

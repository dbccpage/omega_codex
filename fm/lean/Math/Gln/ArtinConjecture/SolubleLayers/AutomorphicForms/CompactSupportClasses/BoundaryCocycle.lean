import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CompactSupportClasses.Tits
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.PrincipalLevel
noncomputable section
namespace ArtinSoluble.X.Z4
open NumberField Filter Matrix ArtinSoluble.L.Op ArtinSoluble.X.CuspidalCohomology
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
open Z.K (cob cob_congr cob_zero cob_apply)
namespace Bd
open Tits (eqv KillsEquivariantCohomology)

open LCoh in
theorem acyclic_primeCompl_of_groupCohomology_dies {T G M : Type} [CommRing T] [Group G] [AddCommGroup M] [Module T M] {ρ : Representation T G M} {p : Ideal T} [p.IsPrime]
    (h : ∀ n, ArithmeticGroupCohomology.LocalisationVanishes p (groupCohomology (Rep.of ρ) n)) : KillsEquivariantCohomology ρ p.primeCompl ⊤ ⊤ := by
  rintro (_ | n) η e cl
  · exact ⟨1, one_mem _, 0, zero_mem _, fun s _ l => by rw [List.length_eq_zero_iff.1 l, e.1, smul_zero]; rfl⟩
  obtain ⟨t, m, h⟩ := h n
  obtain ⟨c, hc⟩ := exists_hom ρ ⟨e.1, (e.2 · trivial)⟩ n
  have kill (C : CochainComplex (ModuleCat.{0} T) ℕ) (h : ∀ x : C.homology n, t • x = 0) (z) (d : (C.d n (n + 1)).hom z = 0) :
      ∃ y, (C.d (n - 1) n).hom y = t • z := by
    let S := C.sc' (n - 1) n (n + 1)
    have e : (_ ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[T] C.homology n :=
      ((C.homologyIsoSc' (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).trans S.moduleCatHomologyIso).symm.toLinearEquiv
    obtain ⟨y, k⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range S.moduleCatToCycles)).1
      (e.map_eq_zero_iff.1 ((e.map_smul t (Submodule.Quotient.mk ⟨z, d⟩)).trans (h _)))
    exact ⟨y, congrArg Subtype.val k⟩
  obtain ⟨β, b, k⟩ := (LCoh.exact_iff ρ (t • c)).1 <| kill (groupCohomology.inhomogeneousCochains (Rep.of ρ)) h c <|
    (map_eq_zero_iff _ (hom_inj ρ)).1 <| (hom_d ρ c).trans <| funext fun s => by
      by_cases l : s.length = n + 2
      · exact (cob_congr fun t _ _ => hc t (by omega)).trans (cl s trivial l)
      · rw [← hom_d]; exact hom_deg ρ _ l
  exact ⟨t, m, β, ⟨b.1, fun g _ => b.2 g⟩, fun s _ l => by rw [k, map_smul, ← hc s l]; rfl⟩

section
variable {K : Type} [Field K] {N : ℕ}

theorem mem_par {σ} {g : GL (Fin N) K} : g ∈ AutomorphicCohomology.standardParabolic K N σ ↔ ∀ j ∈ σ, Tits.Keeps j g := by
  simp only [AutomorphicCohomology.standardParabolic, Subgroup.mem_iInf, Tits.keeps_iff]
  refine forall₂_congr fun j _ => (and_iff_left_of_imp fun h => ?_).trans ?_
  · have := g.invertible
    rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h
  · simp only [BlockTriangular, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, not_le]; tauto

variable [NeZero N]

theorem rank_lt {s : List (GL (Fin N) K)} (h : ¬ Spans s) : Module.finrank K (Tits.sp s) < N := by
  refine (Submodule.finrank_lt fun e => h fun x k => ?_).trans_eq (Module.finrank_fin_fun K)
  have l := e.ge.trans ((Tits.listSpan_le_iff (W := LinearMap.ker (dotProductBilin K K x))).2 fun g m =>
    (dotProduct_mulVec ..).trans ((dotProduct_single_one ..).trans (k g m 0 (Nat.zero_mod _))))
  exact dotProduct_eq_zero x fun w => l (x := w) trivial

theorem of_parabolic_localization_vanishes {I M : Type} [AddCommGroup M] [Module (MvPolynomial I ℂ) M] {ρ : Representation (MvPolynomial I ℂ) (GL (Fin N) K) M} (c : I → ℂ)
    (h : ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ∀ n, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (MvPolynomial.aeval (R := ℂ) c))
      (groupCohomology (Rep.of (ρ.comp (AutomorphicCohomology.standardParabolic K N σ).subtype)) n)) {η} (e : LCoh.Eqv ρ η) (cl : cob η = 0)
    (eig : ∀ i, ∃ (n : ℕ) (β : _), LCoh.Eqv ρ β ∧ cob β = (.X i - .C (c i) : MvPolynomial I ℂ) ^ n • η) (n) :
    ∃ β, LCoh.Eqv ρ β ∧ ∀ s, ¬ Spans s → s.length = n → cob β s = η s := by
  have top {β} : LCoh.Eqv ρ β ↔ β ∈ eqv ρ (AutomorphicCohomology.standardParabolic K N ∅) := and_congr_right' (by simp [mem_par])
  let J : Ideal (MvPolynomial I ℂ) := {
    carrier := {t | ∃ β ∈ eqv ρ (AutomorphicCohomology.standardParabolic K N ∅), ∀ s, ¬ Spans s → s.length = n → cob β s = t • η s}
    zero_mem' := ⟨0, zero_mem _, fun _ _ _ => cob_zero.trans (zero_smul ..).symm⟩
    add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, add_mem a b, fun s x y => Z.K.cob_add.trans (by rw [h s x y, k s x y, add_smul])⟩
    smul_mem' := fun t _ ⟨_, a, h⟩ => ⟨_, Submodule.smul_mem _ t a, fun s x y => (Z.K.cob_smul t).trans (by rw [h s x y, smul_assoc])⟩ }
  have := RingHom.ker_isPrime (MvPolynomial.aeval (R := ℂ) c)
  obtain ⟨t, t0, β, b, k⟩ := Tits.acy (ρ := ρ) (P := AutomorphicCohomology.standardParabolic K N) mem_par (fun σ k => acyclic_primeCompl_of_groupCohomology_dies (h σ k)) (N - 1) (Nat.sub_one_lt (NeZero.ne N)) ∅ N
    (N.sub_le 1) (by simp) n η (top.1 e) fun s _ _ => congrFun cl s
  have m : t ∈ J := ⟨β, b, fun s h => k s ⟨fun _ _ i l => (i.2.not_ge l).elim, Nat.le_sub_one_of_lt (rank_lt h)⟩⟩
  suffices 1 ∈ J from this.imp fun _ h => ⟨top.2 h.1, by simpa using h.2⟩
  replace eig (i) : .X i - .C (c i) ∈ J.radical := (eig i).imp fun _ ⟨β, b, k⟩ => ⟨β, top.1 b, fun s _ _ => congrFun k s⟩
  have q : Ideal.Quotient.mkₐ ℂ J.radical = (Algebra.ofId ℂ _).comp (MvPolynomial.aeval c) := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; exact Ideal.Quotient.eq.2 (eig i)
  rw [← Ideal.eq_top_iff_one, ← Ideal.radical_eq_top]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 ((AlgHom.congr_fun q t).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (J.le_radical m))))
    ((IsUnit.mk0 (MvPolynomial.aeval c t) t0).map MvPolynomial.C)
end

variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {V : GL (Fin N) K →* Matrix δ δ ℂ}
  {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {η : AdelicCochain K N ℂ δ}

theorem localization_vanishes_of_equiv {T A B : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] {p : Ideal T} (f : A ≃ₗ[T] B) (h : ArithmeticGroupCohomology.LocalisationVanishes p B) :
    ArithmeticGroupCohomology.LocalisationVanishes p A := h.imp fun t h => ⟨h.1, fun x => f.map_eq_zero_iff.1 ((f.map_smul t x).trans (h.2 _))⟩

open Cl AdelicRules in
theorem open_prod (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) (std : ∀ u ∈ U, ∀ w, ArtinGalois.Z.cpt w u ∈ RamanujanSelberg.KO w N) {J : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K))}
    (l : ArithmeticGroupCohomology.IsLev J) : IsOpen (X := FiniteAdelicGeneralLinear₂ K N) (ArithmeticGroupCohomology.prodGL J : Subgroup (FiniteAdelicGeneralLinear₂ K N)) := by
  refine Subgroup.isOpen_of_mem_nhds (G := FiniteAdelicGeneralLinear₂ K N) _ (g := 1) ?_
  filter_upwards [o.mem_nhds U.one_mem, (eventually_cofinite.1 l.2).eventually_all.2 fun w _ =>
    ((continuous_cpt (N := N) w).tendsto' 1 1 (map_one _)).eventually_mem ((l.1 w).1.mem_nhds (J w).one_mem)] with u a b
  exact Subgroup.mem_iInf.2 fun w => (ne_or_eq _ _).elim (b w) fun e => e.ge (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le (std u a w))

theorem ideal_kills {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M) {U : Subgroup G} {x} (h : ∀ u ∈ U, π u x = x) {r s}
    (m : r - s ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).ideal) : π.asAlgebraHom r x = π.asAlgebraHom s x := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  generalize r - s = r at m
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨u, rfl⟩ := m; change π.asAlgebraHom (MonoidAlgebra.of ℂ G u - 1) x = 0; simp [h u u.2]
  | _ => simp [*]

theorem at_level [NeZero N] {I : Type} (a : (ArithmeticGroupCohomology.Level.triv ℂ U).Act (MvPolynomial I ℂ)) (c : I → ℂ) (r : I → MonoidAlgebra ℂ (FiniteAdelicGeneralLinear₂ K N))
    (hr : ∀ i, a.op (.X i) - r i ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).ideal)
    (h : ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ∀ n, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (MvPolynomial.aeval (R := ℂ) c))
      (AutomorphicCohomology.coefficientCohomology a ((rows V).comp (AutomorphicCohomology.standardParabolic K N σ).subtype) ((iK K N).comp (AutomorphicCohomology.standardParabolic K N σ).subtype) n)) (cx : IsComplexCochain V U η) (cl : cob η = 0)
    (eig : ∀ i, ∃ n, Exact (IsComplexCochain V U) ((fun θ => right.asAlgebraHom (r i) θ - c i • θ)^[n] η)) (n) :
    ∃ β, IsComplexCochain V U β ∧ ∀ s, ¬ Spans s → s.length = n → cob β s = η s := by
  have e (γ) (x y : δ → ℂ) : x ᵥ* V γ = y ↔ x = y ᵥ* V γ⁻¹ := by constructor <;> rintro rfl <;> simp [← map_mul]
  let j : ArithmeticGroupCohomology.Fn a (δ → ℂ) →+ FiniteAdelicGeneralLinear₂ K N → δ → ℂ := .mk' ArithmeticGroupCohomology.Fn.val fun _ _ => rfl
  have rt (x) (u) (hu : u ∈ U) (g) : j x (g * u) = j x g := (x.2 ⟨u, hu⟩ g).trans (one_smul ℂ _)
  have up {η} (h : IsComplexCochain V U η) : ∃ θ, LCoh.Eqv (AutomorphicCohomology.coefficientRepresentation a (rows V) (iK K N)) θ ∧ (fun s => j (θ s)) = η := by
    refine ⟨fun s => ⟨η s, fun u g => (h.right u u.2 s g).trans (one_smul ℂ _).symm⟩, ⟨Subtype.ext h.nil, fun γ s => ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩, rfl⟩
    have := h.left γ s ((iK K N γ)⁻¹ * g)
    rwa [mul_inv_cancel_left, e] at this
  have inj {β θ : List (GL (Fin N) K) → _} (h : (cob fun s => j (β s)) = fun s => j (θ s)) : cob β = θ :=
    funext fun s => Subtype.ext ((Z.K.map_cob j β s).trans (congrFun h s))
  obtain ⟨θ, hθ, rfl⟩ := up cx
  have key := of_parabolic_localization_vanishes (ρ := AutomorphicCohomology.coefficientRepresentation a (rows V) (iK K N)) c h hθ (inj (θ := 0) cl) (fun i => (eig i).imp fun n ⟨β, b, k⟩ => by
    obtain ⟨β, b', rfl⟩ := up b
    refine ⟨β, b', inj (k.trans ?_)⟩
    rw [← smul_iterate_apply]
    refine (Function.Semiconj.iterate_right (f := fun (θ : List (GL (Fin N) K) → _) s => j (θ s)) (fun θ => ?_) n θ).symm
    beta_reduce
    rw [← ideal_kills right (x := fun s => j (θ s)) (fun u m => funext₂ fun s => rt _ u m) (hr i)]
    funext s
    rw [Pi.sub_apply, LCoh.right_eq, Pi.smul_apply, sub_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]; rfl) n
  obtain ⟨β, b, k⟩ := key
  refine ⟨fun s => j (β s), ⟨congrArg j b.1, fun γ s g => (e ..).2 ?_, fun u m s => rt _ u m⟩, fun s x y => (Z.K.map_cob j β s).symm.trans (congrArg j (k s x y))⟩
  exact (congrArg (ArithmeticGroupCohomology.Fn.val · (iK K N γ * g)) (b.2 γ s)).trans (congrArg (fun g => (β s).val g ᵥ* V γ⁻¹) (inv_mul_cancel_left _ g))

variable [IsTotallyComplex K] (pos : 0 < N) {wt : (K →+* ℂ) → Fin N → ℤ} (hV : ArtinGalois.RCt.IsWt (E := K) wt (rows V)) {P : AutomorphicRepresentationsGL.Cusp K (Fin N)}
  {E : RamanujanSelberg.Pl K → Polynomial ℂ} (hE : ∀ᶠ w in cofinite, ∀ j ≤ N, L.Op.eigen w (E w) j = UnitaryTraceFormula.ev w N j (RamanujanSelberg.satR P w)) (h : IsClass (IsComplexCochain V U) E η)
include pos hV hE h

set_option maxHeartbeats 800000 in
theorem at_small (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) (q) :
    ∃ W : Subgroup (FiniteAdelicGeneralLinear₂ K N), IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K N)) ∧ ∃ β, IsComplexCochain V W β ∧ ∀ s, ¬ Spans s → s.length = q → cob β s = η s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨U', le, neat, J, hU, hJ, -⟩ := Cl.exists_neat_product_subgroup o (ClassesAllLevels.nonempty_place₅ K).some
  obtain ⟨S₀, _, _, _, _, lev, -⟩ := ProductLevel.exists_act neat.isOpen hU hJ (one_mem _)
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 ((h.eig.and hE).and S₀.eventually_cofinite_notMem)).exists_finset
  replace lev := level_mono_places lev (S' := S) fun w m => (hS w).2 (·.2 m)
  replace hS (w) (h : w ∉ S) := (not_not.1 (mt (hS w).2 h)).1
  obtain ⟨m, m0, lev, le', -⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_lev (E := K) (ArithmeticGroupCohomology.Level.triv ℂ U') S ⟨lev.prod, lev.ker⟩
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act _ S lev
  refine ⟨_, ?_, at_level a (fun p => L.Op.eigen p.1.1 (E p.1.1) (p.2.1 + 1)) (fun p => ProductLevel.hk _ p.1.1 (p.2.1 + 1)) ha (fun σ hσ k => ?_) (ClassesAllLevels.isCx_mono (LE.le.trans le' le) _ h.mem) h.closed (fun p => ?_) q⟩
  · obtain ⟨J, l, e, -⟩ := lev.prod
    exact (congrArg (fun W : Subgroup (FiniteAdelicGeneralLinear₂ K (n + 1)) => IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K (n + 1)))) e).mpr (open_prod neat.isOpen (fun u m w => hJ w ((hU u).1 m w)) l)
  · obtain ⟨l, W, -, -, alg, -, e, he⟩ := ArtinGaloisProofs.t5_a2i.wt_red ArtinGalois.RCt.hWD_holds hV
    obtain ⟨_, _, _, W, e, alg, he⟩ : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (W : GL (Fin (n + 1)) K →* Matrix ι ι ℂ) (e : (δ → ℂ) ≃ₗ[ℂ] ι → ℂ),
      ArtinGalois.RCt.IsAlgebraicRepresentationGL (E := K) W ∧ ∀ γ v, e (rows V γ v) = AutomorphicCohomology.matRep W γ (e v) := ⟨_, _, _, W, e, alg, he⟩
    obtain ⟨f⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr AutomorphicCohomology.cohIso_holds a ((rows V).comp (AutomorphicCohomology.standardParabolic K _ σ).subtype) (AutomorphicCohomology.matRep (W.comp (AutomorphicCohomology.standardParabolic K _ σ).subtype))
      ((iK K _).comp (AutomorphicCohomology.standardParabolic K _ σ).subtype) e (fun γ => he γ.1) k
    refine localization_vanishes_of_equiv f ((parD K _ pos).2 σ hσ S m a _ W _ k m0 ha alg (not_isobaricSum_of_satake (P := P) pos fun v hv j hj => ?_))
    rw [Finset.mem_Icc] at hj
    rw [AutomorphicCohomology.heckeEigensystemOfHom, dif_pos ⟨hv, hj⟩, MvPolynomial.aeval_X]
    exact (congrArg _ (Nat.sub_add_cancel hj.1)).trans ((hS v hv).2 j hj.2)
  · obtain ⟨n, β, b, k⟩ := (hS _ p.1.2).1 _ (ProductLevel.val_unif p.1.1) (p.2.1 + 1) p.2.2
    exact ⟨n, β, ClassesAllLevels.isCx_mono (LE.le.trans le' le) _ b, by simpa only [ProductLevel.right_heckeElement_eq_spherical (ProductLevel.val_unif p.1.1)] using k⟩

theorem exists_rel (n : IsNeat U) : ∃ θ, IsCoc V U (low K N) θ ∧ (∀ s, ¬ Spans s → θ s = 0) ∧ Exact (IsComplexCochain V U) (η - θ) := by
  obtain ⟨β, b, k⟩ : ∃ β, IsComplexCochain V U β ∧ ∀ s, ¬ Spans s → s.length = low K N + 1 → cob β s = η s := by
    obtain ⟨W, o, β, b, k⟩ := at_small pos hV hE h n.isOpen (low K N + 1)
    obtain ⟨I, _, _, g, e⟩ := Cl.exists_mean n.compact o
    refine ⟨fun s a => (Fintype.card I : ℂ)⁻¹ • ∑ i, β s (a * (g i).1), ⟨funext fun a => by simp [b.nil], fun γ s a => ?_, fun u m s a => congrArg _ ?_⟩,
      fun s x y => funext fun a => ?_⟩
    · simp only [smul_vecMul, sum_vecMul, mul_assoc, b.left]
    · simpa [mul_assoc] using e (fun x => β s (a * x.1)) (fun x y m => by rw [Subgroup.coe_mul, ← mul_assoc, b.right _ m]) ⟨u, m⟩
    · rw [cob_apply, Z.K.cob_smul, Z.K.cob_sum]
      simp only [← cob_apply β, k s x y, fun i => h.mem.right _ (g i).2]
      funext j; simp
  let γ : AdelicCochain K N ℂ δ := fun s => if s.length = low K N then β s else 0
  have c : IsComplexCochain V U γ := ⟨by simp [γ, b.nil], fun g s a => by simp only [γ, List.length_map]; split_ifs; exacts [b.left .., zero_vecMul _],
    fun u m s a => by simp only [γ]; split_ifs; exacts [b.right u m s a, rfl]⟩
  have d : IsComplexCochain V U (cob γ) := ⟨rfl, fun g s a => by
    rw [Z.K.cob_map, cob_apply, cob_apply]; exact (Z.K.map_cob (V g).vecMulLinear _ s).trans (cob_congr fun _ _ _ => c.left ..),
    fun u m s a => by simp only [cob_apply γ, c.right u m]⟩
  have deg (s) (l : s.length ≠ low K N + 1) : η s - cob γ s = 0 := by
    rw [h.deg s l, cob_congr (c := γ) (c' := fun _ => 0) fun t _ _ => if_neg (by omega), cob_zero, sub_self]
  refine ⟨fun s => η s - cob γ s, ⟨(Cl.cx V U).sub_mem h.mem d, deg, funext fun s => by rw [Z.K.cob_sub, Z.K.cob_cob, h.closed, sub_zero]⟩,
    fun s x => (ne_or_eq _ _).elim (deg s) fun l => sub_eq_zero.2 ?_, γ, c, (sub_sub_cancel η _).symm⟩
  exact (k s x l).symm.trans (cob_congr fun t _ _ => (if_pos (by omega)).symm)

end ArtinSoluble.X.Z4.Bd

import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.HarmonicProjection
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open scoped Classical ComplexConjugate
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange AutomorphicCohomology AutomorphicCohomology.PrimitiveOfKilling
open LocallySymmetricDeRham (Cusps latticeImage OpenLev IsIsotypicVector IsStarShapedChart)
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : UnitaryBaseChange.Sym G A ι κ} {w : S.CoefficientSystem δ} {g : Glob G Gf}
  {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c c' : Frm G Gf ι δ} {k : ℕ}
  {T : Type} [CommRing T] [Algebra ℂ T] {Kf : Subgroup Gf} {m : ℕ} {C : Cusps S (latticeImage g) Kf m}

theorem exists_kill (θ : T →ₐ[ℂ] ℂ) {H : Type} [AddCommGroup H] [Module T H] (N : Submodule T H) {n : ℕ} (v : Fin n → H)
    (sp : ∀ x ∈ N, ∃ z : Fin n → ℂ, x = ∑ j, algebraMap ℂ T (z j) • v j) (z : ∀ x ∈ N, (∀ t, t • x = algebraMap ℂ T (θ t) • x) → x = 0) :
    ∃ t, θ t ≠ 0 ∧ ∀ x ∈ N, t • x = 0 := by
  let _ := Module.compHom H (algebraMap ℂ T)
  have : IsScalarTower ℂ T H := .of_algebraMap_smul fun _ _ => rfl
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le (S₁ := N.restrictScalars ℂ) (S₂ := .span ℂ (.range v)) fun x m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((sp x m).imp fun _ => Eq.symm)
  by_contra no
  obtain ⟨x, ne, e⟩ := FiniteModuleEigenvector.eig θ (M := N) fun ⟨t, a, b⟩ => no ⟨t, a, fun x m => congrArg Subtype.val (b ⟨x, m⟩)⟩
  exact ne (Subtype.ext (z x x.2 fun t => congrArg Subtype.val (e t)))

variable (w g L k) in
structure Closed (c : Frm G Gf ι δ) : Prop where
  lg : HasCompactOpenSubgroupBasis Gf
  f : Form w (latticeImage g) L c
  deg : HasFormDegree k c
  d : dExt w c = 0

namespace Closed
variable (x : Closed w g L k c) (y : Closed w g L k c') {a : L.Act T} {cl} (D : ClMap w (latticeImage g) a k cl)
include x

theorem closed_hecke (a : L.Act T) (t : T) : Closed w g L k (AutomorphicCohomology.heckeActionForm (a.op t) c) :=
  have f := form_heck_and_dExt_comm_and_cptS w calcs x.lg (a.mem t) x.f
  ⟨x.lg, f.1, heck_phiModuleDegree _ x.deg, by rw [f.2.1, x.d, heckeActionForm_zero₂]⟩

include D in
theorem class_hecke_eq_smul (t : T) : cl (AutomorphicCohomology.heckeActionForm (a.op t) c) = t • cl c := D.hk c t x.f x.deg x.d

include D in
theorem ker : cl c = 0 ↔ IsExactForm w (latticeImage g) L c := D.ker c x.f x.deg x.d

include y

theorem lin (r : ℂ) : Closed w g L k (r • c + c') :=
  have f := (calcs G A ι κ Gf δ S w x.lg (latticeImage g) L).1 c c' r x.f y.f
  ⟨x.lg, f.1, fun z p n => by simp [x.deg z p n, y.deg z p n], by simp [f.2.1, x.d, y.d]⟩

theorem sub : Closed w g L k (c - c') := by simpa [neg_add_eq_sub] using y.lin x (-1)

include D

theorem cl_lin (r : ℂ) : cl (r • c + c') = algebraMap ℂ T r • cl c + cl c' := D.lin c c' r x.f x.deg x.d y.f y.deg y.d

theorem cl_sub : cl (c - c') = cl c - cl c' := by simpa [neg_add_eq_sub] using y.cl_lin x D (-1)

theorem cl_eq : cl c = cl c' ↔ IsExactForm w (latticeImage g) L (c - c') := by rw [← (x.sub y).ker D, x.cl_sub y D, sub_eq_zero]

end Closed

theorem Setup.closed (s : Setup w g i h L) {y} (I : IsIsotypicVector L M y) (d : HasFormDegree k (h y)) : Closed w g L k (h y) := ⟨s.lg, (s.iso L y).1 I, d, (s.rep.cl y).1⟩

variable (w g i h L) in
structure Full : Prop extends Setup w g i h L where
  auxiliaryCondition₇ : g.SmoothedCuspFormsBounded₃ S
  star : IsStarShapedChart S
  hk : ∀ t y, h (M.π.asAlgebraHom t y) = heckeActionForm t (h y)
  inj : ∀ y, IsIsotypicVector L M y → IsExactForm w (latticeImage g) L (h y) → y = 0
  compact : ∀ {y k}, IsIsotypicVector L M y → HasFormDegree k (h y) → ∃ c, Closed w g L k c ∧ HasCompactSupportModLattice (latticeImage g) c ∧ IsExactForm w (latticeImage g) L (h y - c) ∧ h y - c ∈ perp g h

theorem exists_full (lg : HasCompactOpenSubgroupBasis Gf) (smt : g.SmoothedCuspFormsBounded₃ S) (star : IsStarShapedChart S) (H : Harm w g M i) (dec : SmoothedCuspFormRapidDecay g C) (o : OpenLev L)
    (cpt : IsCompact (L.K : Set Gf)) (le : L.K ≤ Kf) : ∃ h, Full w g i h L := by
  obtain ⟨EA, -, CA, FL, SM, CU, DE, -, HR, -⟩ := deRhamInputs_holds
  obtain ⟨h, r, bd, dR, ⟨V, oV, kV, fx⟩, dg, iso, hk, -⟩ := HR EA CA SM G A ι κ Gf δ S w lg g M i smt H
  have s : Setup w g i h L := ⟨lg, H, r, fun y => (bd y).1, iso, dg, o, cpt⟩
  refine ⟨h, s, smt, star, hk, fun y I => (harmonicCuspFormsInject_holds deRhamInputs_holds G A ι κ Gf δ S w lg g M i smt H h r L Kf m C dec o le y I).1, fun {y k} I d => ?_⟩
  have := g.hG
  have x := s.closed I d
  obtain ⟨Φ, hΦ, sΦ⟩ := (EA.1 G A ι κ S g.μG inferInstance inferInstance).1 V oV kV
  obtain ⟨T', hT⟩ := DE CA FL SM CU G A ι κ Gf δ S w lg g.μG Φ hΦ (latticeImage g) L Kf m C le o 0
  obtain ⟨β, γ, f, db, vb, fγ, bγ, eq⟩ := hT _ k x.f d ((bd y).2 Kf m C dec) fun j _ _ => by rw [x.d]; rfl
  rw [Function.iterate_fixed (fx Φ hΦ sΦ y)] at eq
  obtain ⟨s1, s2, -⟩ := SM G A ι κ Gf δ S w lg g.μG
  have fs := ((s1 Φ hΦ _ L).1 γ fγ).1
  have fd := f_d w CA lg fs
  have cp := (((CU G A ι κ Gf δ S w lg _ Kf).2.2 m C).2.2 β f.1.inv).2 ⟨T', vb⟩
  have e : dExt w (formSmoothing w g.μG Φ γ) = h y - β := by rw [eq, sub_sub_cancel]
  exact ⟨β, ⟨lg, f, db, by rw [eq, (f_sub w CA lg x.f fd.1).2, x.d, fd.2, sub_self]⟩, cp, ⟨_, fs, e⟩, s.of_level (e ▸ fd.1)
    (sub_mem (s.mem y) (mem_bdd lg o f (.inr cp))) fun z I => e ▸ s2 Φ hΦ g L rfl o γ _ fγ bγ ((iso L z).1 I) (s.bd z) (dR z) (r.cl z).2⟩

variable (w) in
structure Cuspidal (F : Flags C) (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) : Prop where
  le : L.K ≤ Kf
  par : ∀ σ : Finset (Fin m), σ.Nonempty → ∀ j, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a j)
  res : ∀ ψ, Form w (latticeImage g) L ψ → dExt w ψ = 0 → dCod w ψ = 0 → SqI g ψ → IsOrthogonalToCuspForms g ψ → (∃ Φ, EulerPoincareKernel S g.μG Φ ∧ formSmoothing w g.μG Φ ψ = ψ) →
    (∀ t, heckeActionForm (a.op t) ψ = θ t • ψ) → ψ = 0

theorem Full.exists_cl (s : Full w g i h L) (a : L.Act T) (k : ℕ) : ∃ cl, ClMap w (latticeImage g) a k cl :=
  deRhamIsomorphism_holds deRhamInputs_holds.2.1 calcs G A ι κ Gf δ S w s.lg s.star _ T L a (DiscreteLatticeParabolic.lattice_discrete₂ g) s.op s.cpt k

set_option maxHeartbeats 800000 in
theorem Full.surj (s : Full w g i h L) {F : Flags C} {a : L.Act T} {θ} (cu : Cuspidal w F a θ) (k : ℕ) :
    ∃ t, θ t ≠ 0 ∧ ∀ c, Closed w g L k c → ∃ y, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ IsExactForm w (latticeImage g) L (heckeActionForm (a.op t) c - h y) := by
  obtain ⟨EA, FT, CA, FL, SM, CU, DE, DU, -⟩ := deRhamInputs_holds
  obtain ⟨t, t0, kill⟩ := HeckeKillingCore.exists_hecke_annihilating_parabolics w FT CA deRhamIsomorphism_holds s.lg s.star g L F a θ s.op s.cpt cu.par
  obtain ⟨N, mv⟩ := mayerVietorisGermVanishing_holds CA CU G A ι κ Gf δ S w s.lg _ L Kf m C T a t cu.le s.op fun σ n =>
    flowHomotopyLimit_holds CA FL CU G A ι κ Gf δ S w s.lg _ L Kf m C F σ _ (a.mem t) cu.le s.op n (kill σ n)
  have τ0 : θ (t ^ N) ≠ 0 := by simp [t0]
  generalize t ^ N = τ at mv τ0
  obtain ⟨cl, D⟩ := s.exists_cl a k
  have prim {c} (x : Closed w g L k c) (cp : HasCompactSupportModLattice (latticeImage g) c) (e : cl c = 0) :
      ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ dExt w b = heckeActionForm (a.op τ) c := by
    obtain ⟨β, f, rfl⟩ := (x.ker D).1 e
    exact prim_of w CA s.lg (a.mem τ) (fun β k a b c => (mv β k a b c).imp fun _ h => ⟨h.1, h.2.2.2⟩) f cp
  have cpH {c} (x : Closed w g L k c) (t) := (form_heck_and_dExt_comm_and_cptS w CA s.lg (a.mem t) x.f).2.2
  have zero : Closed w g L k 0 := by simpa using s.closed (k := k) (isotypicSubmodule M L).zero_mem (by simp [HasFormDegree])
  obtain ⟨n, v, hv, span⟩ := interiorCohomologyFinite_holds EA CA SM CU DE FL DU FT G A ι κ Gf δ S w s.lg s.star g L Kf m C cu.le s.op s.cpt k
  obtain ⟨t, t0, kill⟩ := exists_kill θ (H := latticeCoefficientCohomology w (latticeImage g) a k)
    { carrier := {x | ∃ c, Closed w g L k c ∧ HasCompactSupportModLattice (latticeImage g) c ∧ c ∈ perp g h ∧ cl c = x}
      zero_mem' := ⟨0, zero, cpt_zero, zero_mem _, by simpa using zero.cl_sub zero D⟩
      add_mem' := fun ⟨_, x, a, b, e⟩ ⟨_, y, c, d, f⟩ =>
        ⟨_, x.lin y 1, cpt_add (cpt_smul _ a) c, add_mem (Submodule.smul_mem _ _ b) d, by rw [x.cl_lin y D, e, f, map_one, one_smul]⟩
      smul_mem' := fun t _ ⟨_, x, c, b, e⟩ => ⟨_, x.closed_hecke a t, cpH x t c, s.hecke_mem_perp _ b, by rw [x.class_hecke_eq_smul D, e]⟩ } (fun j => cl (v j))
    (by
      rintro _ ⟨c, x, cp, -, rfl⟩
      refine (span c x.f x.deg x.d cp).imp fun z e => ?_
      obtain ⟨s1, s2, s3, s4⟩ := DiscreteLatticeParabolic.cl_sum w CA s.lg D zero.f v z (fun j => ⟨(hv j).1, (hv j).2.1, (hv j).2.2.1⟩) .univ
      exact ((x.cl_eq ⟨s.lg, s1, s2, s3⟩ D).2 e).trans s4)
    (by
      rintro _ ⟨c, x, cp, pe, rfl⟩ eig
      have x' := x.closed_hecke a τ
      obtain ⟨y, ψ, I, d, f, -, p1, p2, p3, p4, ev, p5, pair⟩ := harmonicProjection_holds deRhamInputs_holds G A ι κ Gf δ S w s.lg g M i s.auxiliaryCondition₇ s.harm h s.rep L s.op s.cpt
        T a.op θ k _ a.mem x'.f x'.deg x'.d (cpH x τ cp) fun t =>
          (prim (x.lin (x.closed_hecke a t) (-θ t)) (cpt_add (cpt_smul _ cp) (cpH x t cp)) (by
            rw [x.cl_lin (x.closed_hecke a t) D, x.class_hecke_eq_smul D, eig t, map_neg, neg_smul, neg_add_cancel])).imp fun b e => ⟨e.1, e.2.1, by
            rw [e.2.2, heckeActionForm_add, heckeActionForm_smul, heckeActionForm_op_comm₂ w CA s.lg a τ t x.f, neg_smul, neg_add_eq_sub]⟩
      rw [cu.res ψ f p1 p2 p3 p4 p5 fun t => (ev t).1, add_zero] at pair
      have z := s.closed I d
      have df := x'.sub z
      have e := (x'.cl_eq z D).2 (DU FT CA G A ι κ Gf δ S w s.lg s.star g L s.op s.cpt _ k df.f df.deg df.d fun b f _ cb co => by
        have m := mem_bdd s.lg s.op f (.inr cb)
        simpa [neg_add_eq_sub, pair b f cb co] using FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing (-1) (pi2 (s.mem y) m) (pi2 (s.hecke_mem_perp (a.op τ) pe).1 m))
      obtain ⟨β, u, cβ, ex, pβ⟩ := s.compact I d
      obtain ⟨b, f, cb, eb⟩ := prim (x'.sub u) (cpt_sub (cpH x τ cp) cβ) (by rw [x'.cl_sub u D, e, (z.cl_eq u D).2 ex, sub_self])
      have := sub_mem (s.hecke_mem_perp (a.op τ) (add_mem pβ (s.hecke_mem_perp (a.op τ) pe))) (s.d_mem f cb)
      rw [eb, ← heckeActionForm_sub, show h y - β + heckeActionForm (a.op τ) c - (heckeActionForm (a.op τ) c - β) = h y by abel, ← s.hk, (ev τ).2, map_smul, Submodule.smul_mem_iff _ τ0] at this
      rwa [s.eq_zero I (this.2 y (s.mem y)), map_zero, ← sub_self c, x.cl_sub x D, sub_self, x.class_hecke_eq_smul D, eig τ, (τ0.isUnit.map _).smul_eq_zero] at e)
  refine ⟨t * τ, by simp [t0, τ0], fun c x => ?_⟩
  obtain ⟨η, f, dη, k0, cp⟩ := mv c k x.f x.deg (x.d ▸ cpt_zero)
  have e : Closed w g L k (dExt w η) := ⟨s.lg, (f_d w CA s.lg f).1, by
    obtain _ | k := k
    exacts [by rw [k0 rfl, zero.d]; exact zero.deg, degr_succ_dExt w CA s.lg f dη], (f_d w CA s.lg f).2⟩
  have x' := (x.closed_hecke a τ).sub e
  obtain ⟨y, I, d, pe⟩ := s.exists_proj x'.f (mem_bdd s.lg s.op x'.f (.inr cp)) x'.deg
  obtain ⟨β, u, cβ, ex, pβ⟩ := s.compact I d
  have z := s.closed I d
  have := kill _ ⟨_, x'.sub u, cpt_sub cp cβ, by simpa only [sub_add_sub_cancel] using add_mem pe pβ, rfl⟩
  rw [x'.cl_sub u D, (x.closed_hecke a τ).cl_sub e D, (e.ker D).2 ⟨η, f, rfl⟩, sub_zero, ← (z.cl_eq u D).2 ex, smul_sub, sub_eq_zero, x.class_hecke_eq_smul D] at this
  use M.π.asAlgebraHom (a.op t) y
  rw [s.iso, s.hk, ← (x.closed_hecke a _).cl_eq (z.closed_hecke a t) D, x.class_hecke_eq_smul D, z.class_hecke_eq_smul D, mul_smul]
  exact ⟨(z.closed_hecke a t).f, (z.closed_hecke a t).deg, this⟩

def comp {T' : Type} [CommRing T'] [Algebra ℂ T'] {𝒢 : Type} [Group 𝒢] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T) (φ : T' →ₐ[ℂ] T) : L.Act T' :=
  ⟨fun t => a.op (φ t), fun _ => a.mem _, by simp only [map_add, a.add, implies_true], by simp only [map_mul, a.mul, implies_true],
    by simp only [φ.commutes, a.alg, implies_true]⟩

open MvPolynomial in
theorem exists_smul_eq {H σ : Type} [AddCommGroup H] [Module T H] {s : σ → T} {e : σ → ℂ} {x : H}
    (h : ∀ j, ∃ m : ℕ, (s j - algebraMap ℂ T (e j)) ^ m • x = 0) {t : MvPolynomial σ ℂ} (t0 : aeval e t ≠ 0) : ∃ y, aeval s t • y = x := by
  let J := (Ideal.span {aeval s t} ⊔ Ideal.torsionOf T H x).radical
  have : (Ideal.Quotient.mkₐ ℂ J).comp (aeval s) = (Algebra.ofId ℂ _).comp (aeval e) := algHom_ext fun j => by
    simp only [AlgHom.comp_apply, aeval_X]; exact Ideal.Quotient.eq.2 (Ideal.radical_mono (I := Ideal.torsionOf T H x) le_sup_right (h j))
  have u := t0.isUnit.map (Algebra.ofId ℂ (T ⧸ J))
  rw [← AlgHom.comp_apply, ← this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))), isUnit_zero_iff,
    Ideal.Quotient.zero_eq_one_iff, Ideal.radical_eq_top, Ideal.eq_top_iff_one, Ideal.mem_span_singleton_sup] at u
  obtain ⟨r, b, hb : b • x = 0, u⟩ := u
  exact ⟨r • x, by simpa [add_smul, hb, smul_smul, mul_comm] using congrArg (· • x) u⟩

variable (i L k) in
def vecs : Submodule ℂ M.Y := isotypicSubmodule M L ⊓ harm i ⊤ k

open MvPolynomial (aeval) in
theorem Full.exists_class (s : Full w g i h L) (F : Flags C) (a : L.Act T) (k : ℕ) : ∃ f : M.Y → latticeCoefficientCohomology w (latticeImage g) a k,
    (∀ y ∈ vecs i L k, (f y = 0 ↔ y = 0) ∧ (∀ z ∈ vecs i L k, ∀ r : ℂ, f (r • y + z) = algebraMap ℂ T r • f y + f z) ∧
      ∀ t, M.π.asAlgebraHom (a.op t) y ∈ vecs i L k ∧ f (M.π.asAlgebraHom (a.op t) y) = t • f y) ∧
    ∀ {σ : Type} (t : σ → T) (e : σ → ℂ), Cuspidal w F (comp a (aeval t)) (aeval e) →
      ∀ x, (∀ j, ∃ m : ℕ, (t j - algebraMap ℂ T (e j)) ^ m • x = 0) → ∃ y ∈ vecs i L k, f y = x := by
  obtain ⟨cl, D⟩ := s.exists_cl a k
  have mem {y} : y ∈ vecs i L k ↔ Closed w g L k (h y) :=
    ⟨fun m => s.closed m.1 fun x p n => HeckeLevelKilling.repr_ev (m.2.2 p n ▸ s.rep.rep y p) x,
      fun x => ⟨(s.iso L y).2 x.f, fun _ => trivial, fun p n => HeckeLevelKilling.repr_zero (s.rep.rep y p) fun z => x.deg z p n⟩⟩
  use fun y => cl (h y)
  simp only [mem, s.hk, map_add, map_smul]
  refine ⟨fun y x => ⟨⟨fun e => s.inj y (mem.2 x).1 ((x.ker D).1 e), fun e => by simpa [e] using x.cl_sub x D⟩, fun _ z => x.cl_lin z D,
    fun t => ⟨x.closed_hecke a t, x.class_hecke_eq_smul D t⟩⟩, fun t e cu x hx => ?_⟩
  obtain ⟨τ, τ0, H⟩ := s.surj cu k
  obtain ⟨x, rfl⟩ := exists_smul_eq hx τ0
  obtain ⟨c, f, d, z, rfl⟩ := D.surj x
  have x : Closed w g L k c := ⟨s.lg, f, d, z⟩
  obtain ⟨y, I, d, ex⟩ := H c x
  exact ⟨y, s.closed I d, (((x.closed_hecke a _).cl_eq (s.closed I d) D).2 ex).symm.trans (x.class_hecke_eq_smul D _)⟩

end ArtinSoluble.X.CuspidalCohomology

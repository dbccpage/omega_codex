import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.SpreadingOut
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.Trivialisation

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

def A5ℓ {n : ℕ} (x : Fin (n + 1) → ℂ) (σ : Fin n → ℂ) (z : ℂ) : Fin (n + 1) → ℂ :=
  fun i => x i + z * (Fin.cons 1 σ : Fin (n + 1) → ℂ) i

theorem continuous_linePoint {n : ℕ} (x : Fin (n + 1) → ℂ) :
    Continuous (fun q : (Fin n → ℂ) × ℂ => A5ℓ x q.1 q.2) := by
  refine continuous_pi (fun i => continuous_const.add (continuous_snd.mul ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_const
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_fst

theorem linePoint_zero {n : ℕ} (x : Fin (n + 1) → ℂ) (σ : Fin n → ℂ) : A5ℓ x σ 0 = x := by
  funext i; simp [A5ℓ]

structure A5Data (n d D : ℕ) (h : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) (c0 : Fin d → ℂ) where
  δ : MvPolynomial (Fin n) ℂ
  e : ℕ
  a : ℕ
  Qc : Fin e → MvPolynomial (Fin n) ℂ
  HA : Fin a → MvPolynomial (Fin n) ℂ
  HB : MvPolynomial (Fin n) ℂ
  G : Fin d → ℕ → MvPolynomial (Fin (n + 1)) ℂ
  K : Fin d → ℕ → ℕ
  he : 0 < e
  hB : ∀ σ, MvPolynomial.eval σ δ ≠ 0 → MvPolynomial.eval σ HB ≠ 0
  hQ : ∀ σ, MvPolynomial.eval σ δ ≠ 0 → (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (Qc i))).discr ≠ 0
  hη : ∀ σ, MvPolynomial.eval σ δ ≠ 0 →
    (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (HA i) / MvPolynomial.eval σ HB)).discr ≠ 0 ∧
    (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (HA i) / MvPolynomial.eval σ HB)).eval 0 ≠ 0
  hP0 : ∀ σ, MvPolynomial.eval σ δ ≠ 0 → ∀ τ, (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (Qc i))).eval τ = 0 →
    ∀ j, MvPolynomial.eval (Fin.cons τ σ) (G j 0) / MvPolynomial.eval σ δ ^ K j 0 = c0 j
  hPz : ∀ σ, MvPolynomial.eval σ δ ≠ 0 → ∀ τ, (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (Qc i))).eval τ = 0 →
    ∀ z, (MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (HA i) / MvPolynomial.eval σ HB)).eval z ≠ 0 →
      MvPolynomial.eval (A5ℓ x σ z) h ≠ 0 ∧
      (MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1),
        MvPolynomial.eval (Fin.cons τ σ) (G j l) / MvPolynomial.eval σ δ ^ K j l * z ^ l)).discr ≠ 0

namespace A5Data

variable {n d D : ℕ} {h : MvPolynomial (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ} {c0 : Fin d → ℂ}
variable (U : A5Data n d D h x c0)

def SpecialisedPolynomial (σ : Fin n → ℂ) : ℂ[X] := MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (U.Qc i))
def ηf (σ : Fin n → ℂ) : ℂ[X] := MonicOfCoeffs₂ (fun i => MvPolynomial.eval σ (U.HA i) / MvPolynomial.eval σ U.HB)
def SpreadPolynomialCoeff (σ : Fin n → ℂ) (τ z : ℂ) (j : Fin d) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), MvPolynomial.eval (Fin.cons τ σ) (U.G j l) / MvPolynomial.eval σ U.δ ^ U.K j l * z ^ l
def SpreadPolynomial (σ : Fin n → ℂ) (τ z : ℂ) : ℂ[X] := MonicOfCoeffs₂ (U.SpreadPolynomialCoeff σ τ z)

def ParameterSet : Set ((Fin n → ℂ) × ℂ) := {q | MvPolynomial.eval q.1 U.δ ≠ 0 ∧ (U.ηf q.1).eval q.2 ≠ 0}

theorem exists_root (σ : Fin n → ℂ) : ∃ τ, (U.SpecialisedPolynomial σ).eval τ = 0 := by
  obtain ⟨τ, hτ⟩ := Complex.exists_root (f := U.SpecialisedPolynomial σ)
    (by rw [SpecialisedPolynomial, degree_eq_natDegree (monicOfCoeffs_monic _).ne_zero, monicOfCoeffs_natDegree]; exact_mod_cast U.he)
  exact ⟨τ, hτ⟩

theorem linePoint_mem_nonvanishingLocus (q : U.ParameterSet) : A5ℓ x q.1.1 q.1.2 ∈ NonvanishingLocus₃ h := by
  obtain ⟨τ, hτ⟩ := U.exists_root q.1.1
  exact (U.hPz q.1.1 q.2.1 τ hτ q.1.2 q.2.2).1

def gE (q : U.ParameterSet) : NonvanishingLocus₃ h := ⟨A5ℓ x q.1.1 q.1.2, U.linePoint_mem_nonvanishingLocus q⟩

theorem gE_continuous : Continuous U.gE :=
  Continuous.subtype_mk ((continuous_linePoint x).comp continuous_subtype_val) _

theorem eval_cont (m : MvPolynomial (Fin n) ℂ) : Continuous (fun σ : Fin n → ℂ => MvPolynomial.eval σ m) :=
  MvPolynomial.continuous_eval m

theorem continuousOn_Pc_of_eval_ne_zero (j : Fin d) :
    ContinuousOn (fun q : (Fin n → ℂ) × ℂ × ℂ => U.SpreadPolynomialCoeff q.1 q.2.1 q.2.2 j) {q | MvPolynomial.eval q.1 U.δ ≠ 0} := by
  refine continuousOn_finset_sum _ (fun l _ => ?_)
  refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ ?_) ?_
  · exact ((MvPolynomial.continuous_eval _).comp (continuous_pi (fun i => Fin.cases (by
      simp only [Fin.cons_zero]; exact continuous_fst.comp continuous_snd) (fun j => by
      simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_fst) i))).continuousOn
  · exact (((MvPolynomial.continuous_eval _).comp continuous_fst).pow _).continuousOn
  · intro q hq; exact pow_ne_zero _ hq
  · exact ((continuous_snd.comp continuous_snd).pow _).continuousOn

theorem ηc_continuousOn (i : Fin U.a) :
    ContinuousOn (fun σ : Fin n → ℂ => MvPolynomial.eval σ (U.HA i) / MvPolynomial.eval σ U.HB)
      {σ | MvPolynomial.eval σ U.δ ≠ 0} :=
  ContinuousOn.div (MvPolynomial.continuous_eval _).continuousOn (MvPolynomial.continuous_eval _).continuousOn
    (fun σ hσ => U.hB σ hσ)

theorem isOpen_S : IsOpen {σ : Fin n → ℂ | MvPolynomial.eval σ U.δ ≠ 0} :=
  isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

end A5Data

namespace A5Data

variable {n d D : ℕ} {h : MvPolynomial (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ} {c0 : Fin d → ℂ}
variable (U : A5Data n d D h x c0) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)

abbrev PulledBackCovering := {q : U.ParameterSet × Y // U.gE q.1 = p q.2}

def πt : U.PulledBackCovering p → U.ParameterSet := fun q => q.1.1

theorem πt_cov (hp : IsCoveringMap p) : IsCoveringMap (U.πt p) := isCoveringMap_pullback hp U.gE_continuous

def E' : Set ((Fin n → ℂ) × ℂ × ℂ) :=
  {q | MvPolynomial.eval q.1 U.δ ≠ 0 ∧ (U.SpecialisedPolynomial q.1).eval q.2.1 = 0 ∧ (U.ηf q.1).eval q.2.2 ≠ 0}

abbrev W' := {w : U.E' × ℂ // (U.SpreadPolynomial w.1.1.1 w.1.1.2.1 w.1.1.2.2).eval w.2 = 0}

theorem W'_cov : IsCoveringMap (fun w : U.W' => w.1.1) :=
  (roots_covering d (fun j (t : U.E') => U.SpreadPolynomialCoeff t.1.1 t.1.2.1 t.1.2.2 j)
    (fun j => (U.continuousOn_Pc_of_eval_ne_zero j).comp_continuous continuous_subtype_val (fun t => t.2.1))
    (fun t => U.SpreadPolynomial t.1.1 t.1.2.1 t.1.2.2) (fun t => rfl)
    (fun t => (U.hPz t.1.1 t.2.1 t.1.2.1 t.2.2.1 t.1.2.2 t.2.2.2).2)).1

def Lift (cf : Y → ℂ) (σ : Fin n → ℂ) (τ : ℂ) (φ : U.PulledBackCovering p → ℂ) : Prop :=
  ContinuousOn φ {t | t.1.1.1.1 = σ} ∧
    (∀ t : U.PulledBackCovering p, t.1.1.1.1 = σ → (U.SpreadPolynomial σ τ t.1.1.1.2).eval (φ t) = 0) ∧
    ∀ t : U.PulledBackCovering p, t.1.1.1.1 = σ → t.1.1.1.2 = 0 → φ t = cf t.1.2

theorem lift_unique (hp : IsCoveringMap p) (cf : Y → ℂ) {σ : Fin n → ℂ} {τ : ℂ}
    (hσ : MvPolynomial.eval σ U.δ ≠ 0) (hτ : (U.SpecialisedPolynomial σ).eval τ = 0) {φ1 φ2 : U.PulledBackCovering p → ℂ}
    (h1 : U.Lift p cf σ τ φ1) (h2 : U.Lift p cf σ τ φ2) (t : U.PulledBackCovering p) (ht : t.1.1.1.1 = σ) :
    φ1 t = φ2 t := by
  have hηne : U.ηf σ ≠ 0 := (monicOfCoeffs_monic _).ne_zero
  have hfin : {z : ℂ | (U.ηf σ).eval z = 0}.Finite := Polynomial.finite_setOf_isRoot hηne
  have hpc : IsPathConnected {z : ℂ | (U.ηf σ).eval z = 0}ᶜ :=
    hfin.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hz0 : t.1.1.1.2 ∈ {z : ℂ | (U.ηf σ).eval z = 0}ᶜ := by
    have := t.1.1.2.2; rw [ht] at this; exact this
  have h00 : (0 : ℂ) ∈ {z : ℂ | (U.ηf σ).eval z = 0}ᶜ := (U.hη σ hσ).2
  obtain ⟨γz, hγz⟩ := hpc.joinedIn _ hz0 _ h00
  let γ : C(unitInterval, U.ParameterSet) := ⟨fun r => ⟨(σ, γz r), hσ, hγz r⟩,
    Continuous.subtype_mk (continuous_const.prodMk γz.continuous) _⟩
  have hγ0 : γ 0 = U.πt p t := Subtype.ext (Prod.ext ht.symm (by show γz 0 = _; rw [γz.source]; rfl))
  have hΓ := ((U.πt_cov p hp).eq_liftPath_iff' hγ0).1 rfl
  set Γ := (U.πt_cov p hp).liftPath γ t hγ0
  have hΓe : ∀ r, (Γ r).1.1 = γ r := fun r => congrFun hΓ.1 r
  have hΓσ : ∀ r, (Γ r).1.1.1.1 = σ := fun r => by rw [hΓe r]; rfl
  have hΓz : ∀ r, (Γ r).1.1.1.2 = γz r := fun r => by rw [hΓe r]; rfl
  have hc : ∀ {φ : U.PulledBackCovering p → ℂ}, U.Lift p cf σ τ φ → Continuous (fun r => φ (Γ r)) := fun hφ =>
    hφ.1.comp_continuous Γ.continuous (fun r => hΓσ r)
  let Λ : ∀ {φ : U.PulledBackCovering p → ℂ}, U.Lift p cf σ τ φ → unitInterval → U.W' := fun {φ} hφ r =>
    ⟨(⟨(σ, τ, γz r), hσ, hτ, hγz r⟩, φ (Γ r)), by
      have := hφ.2.1 (Γ r) (hΓσ r); rw [hΓz r] at this; exact this⟩
  have hΛc : ∀ {φ : U.PulledBackCovering p → ℂ} (hφ : U.Lift p cf σ τ φ), Continuous (Λ hφ) := fun hφ =>
    Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
      (continuous_const.prodMk (continuous_const.prodMk γz.continuous)) _) (hc hφ)) _
  have h1' : Λ h1 1 = Λ h2 1 := by
    apply Subtype.ext; refine Prod.ext rfl ?_
    show φ1 (Γ 1) = φ2 (Γ 1)
    have hz1 : (Γ 1).1.1.1.2 = 0 := by rw [hΓz 1, γz.target]
    rw [h1.2.2 _ (hΓσ 1) hz1, h2.2.2 _ (hΓσ 1) hz1]
  have hall := U.W'_cov.eq_of_comp_eq (hΛc h1) (hΛc h2) (funext fun r => rfl) 1 h1'
  have h0 := congrArg (fun w : U.W' => w.1.2) (congrFun hall 0)
  simp only [Λ] at h0
  rw [hΓ.2] at h0
  exact h0

end A5Data

namespace A5Data

variable {n d D : ℕ} {h : MvPolynomial (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ} {c0 : Fin d → ℂ}
variable (U : A5Data n d D h x c0)

theorem local_triv (σ0 : Fin n → ℂ) (hσ0 : MvPolynomial.eval σ0 U.δ ≠ 0) :
    ∃ N ∈ nhds σ0, Convex ℝ N ∧ N ⊆ {σ | MvPolynomial.eval σ U.δ ≠ 0} ∧
      (∃ τr : Fin U.e → (Fin n → ℂ) → ℂ, (∀ j, Continuous (τr j)) ∧ ∀ σ ∈ N,
        (∀ j, (U.SpecialisedPolynomial σ).eval (τr j σ) = 0) ∧ Function.Injective (fun j => τr j σ) ∧
        ∀ w, (U.SpecialisedPolynomial σ).eval w = 0 → ∃ j, w = τr j σ) ∧
      ∃ (Fz : Set ℂ) (Ψ' : {q : U.ParameterSet // q.1.1 ∈ N} ≃ₜ N × Fz), ∀ q, ((Ψ' q).1 : Fin n → ℂ) = q.1.1.1 := by
  set S := {σ : Fin n → ℂ | MvPolynomial.eval σ U.δ ≠ 0}
  obtain ⟨ρ1, hρ1, hb1, τr, hτc, hτr⟩ := exists_continuous_local_roots (fun i σ => MvPolynomial.eval σ (U.Qc i)) S U.isOpen_S
    (fun i => (MvPolynomial.continuous_eval _).continuousOn) (fun σ hσ => U.hQ σ hσ) σ0 hσ0
  obtain ⟨ρ2, hρ2, hb2, r, hrc, hrr⟩ := exists_continuous_local_roots
    (fun i σ => MvPolynomial.eval σ (U.HA i) / MvPolynomial.eval σ U.HB) S U.isOpen_S
    (fun i => U.ηc_continuousOn i) (fun σ hσ => (U.hη σ hσ).1) σ0 hσ0
  have hr0 := hrr σ0 (Metric.mem_ball_self hρ2)
  have hrne : ∀ i, r i σ0 ≠ 0 := fun i h0 => (U.hη σ0 hσ0).2 (by have := hr0.1 i; rw [h0] at this; exact this)
  obtain ⟨N0, hN0, hN0c, Ψ, hΨ1, -⟩ := genericLine_trivialisation r hrc σ0 hr0.2.1 hrne
  set N := N0 ∩ Metric.ball σ0 (min ρ1 ρ2)
  have hNb1 : N ⊆ Metric.ball σ0 ρ1 := fun σ hσ => Metric.ball_subset_ball (min_le_left _ _) hσ.2
  have hNb2 : N ⊆ Metric.ball σ0 ρ2 := fun σ hσ => Metric.ball_subset_ball (min_le_right _ _) hσ.2
  have hNS : N ⊆ S := fun σ hσ => hb1 (hNb1 hσ)
  have hE : ∀ σ ∈ N, ∀ z, (U.ηf σ).eval z ≠ 0 ↔ ∀ i, z ≠ r i σ := by
    intro σ hσ z
    have hh := hrr σ (hNb2 hσ)
    constructor
    · intro hz i hzi; apply hz; rw [hzi]; exact hh.1 i
    · intro hz h0; obtain ⟨i, hi⟩ := hh.2.2 z h0; exact hz i hi
  refine ⟨N, Filter.inter_mem hN0 (Metric.ball_mem_nhds σ0 (lt_min hρ1 hρ2)), hN0c.inter (convex_ball _ _),
    hNS, ⟨τr, hτc, fun σ hσ => hτr σ (hNb1 hσ)⟩, {z : ℂ | ∀ i, z ≠ r i σ0}, ?_⟩
  have hmem : ∀ q : {q : U.ParameterSet // q.1.1 ∈ N}, q.1.1.1 ∈ N0 ∧ ∀ i, q.1.1.2 ≠ r i q.1.1.1 :=
    fun q => ⟨q.2.1, (hE _ q.2 _).1 q.1.2.2⟩
  let q0 : {q : U.ParameterSet // q.1.1 ∈ N} → {q : (Fin n → ℂ) × ℂ // q.1 ∈ N0 ∧ ∀ i, q.2 ≠ r i q.1} :=
    fun q => ⟨q.1.1, hmem q⟩
  have hq0c : Continuous q0 := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hNN : ∀ u : N, u.1 ∈ N0 := fun u => u.2.1
  have hfst : ∀ (u : N) (f : {z : ℂ | ∀ i, z ≠ r i σ0}), (Ψ.symm (⟨u.1, hNN u⟩, f)).1.1 = u.1 := by
    intro u f
    have := hΨ1 (Ψ.symm (⟨u.1, hNN u⟩, f))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let toF : {q : U.ParameterSet // q.1.1 ∈ N} → N × {z : ℂ | ∀ i, z ≠ r i σ0} := fun q =>
    (⟨(Ψ (q0 q)).1.1, by rw [hΨ1]; exact q.2⟩, (Ψ (q0 q)).2)
  let invF : N × {z : ℂ | ∀ i, z ≠ r i σ0} → {q : U.ParameterSet // q.1.1 ∈ N} := fun uf =>
    ⟨⟨(Ψ.symm (⟨uf.1.1, hNN uf.1⟩, uf.2)).1, by
        obtain ⟨q1, hq1⟩ : ∃ q1, q1 = Ψ.symm (⟨uf.1.1, hNN uf.1⟩, uf.2) := ⟨_, rfl⟩
        rw [← hq1]
        have h1 : q1.1.1 = uf.1.1 := by rw [hq1]; exact hfst uf.1 uf.2
        have h2 := q1.2.2
        refine ⟨by rw [h1]; exact hNS uf.1.2, ?_⟩
        show (U.ηf q1.1.1).eval q1.1.2 ≠ 0
        rw [h1]; refine (hE _ uf.1.2 _).2 (fun i => ?_); have := h2 i; rw [h1] at this; exact this⟩, by
      show (Ψ.symm (⟨uf.1.1, hNN uf.1⟩, uf.2)).1.1 ∈ N; rw [hfst]; exact uf.1.2⟩
  have left : ∀ q, invF (toF q) = q := by
    intro q
    apply Subtype.ext; apply Subtype.ext
    show (Ψ.symm (⟨(Ψ (q0 q)).1.1, _⟩, (Ψ (q0 q)).2)).1 = q.1.1
    have : ((⟨(Ψ (q0 q)).1.1, hNN ⟨(Ψ (q0 q)).1.1, by rw [hΨ1]; exact q.2⟩⟩ : N0), (Ψ (q0 q)).2) = Ψ (q0 q) :=
      Prod.ext (Subtype.ext rfl) rfl
    rw [this, Homeomorph.symm_apply_apply]
  have right : ∀ uf, toF (invF uf) = uf := by
    intro uf
    have hq : q0 (invF uf) = Ψ.symm (⟨uf.1.1, hNN uf.1⟩, uf.2) := Subtype.ext rfl
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (Ψ (q0 (invF uf))).1.1 = uf.1.1
      rw [hq, Homeomorph.apply_symm_apply]
    · show (Ψ (q0 (invF uf))).2 = uf.2
      rw [hq, Homeomorph.apply_symm_apply]
  have htoFc : Continuous toF :=
    Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp
      (Ψ.continuous.comp hq0c))) _) (continuous_snd.comp (Ψ.continuous.comp hq0c))
  have hinvFc : Continuous invF :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp (Ψ.symm.continuous.comp
      (Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)
        continuous_snd))) _) _
  exact ⟨⟨⟨toF, invF, left, right⟩, htoFc, hinvFc⟩, fun q => hΨ1 (q0 q)⟩

end A5Data

theorem isCoveringMap_roots_of_separable {T : Type} [TopologicalSpace T] {d : ℕ} (c : Fin d → T → ℂ) (hc : ∀ i, Continuous (c i))
    (hD : ∀ t, (MonicOfCoeffs₂ (fun i => c i t)).discr ≠ 0) :
    IsCoveringMap (fun q : {q : T × ℂ // (MonicOfCoeffs₂ (fun i => c i q.1)).eval q.2 = 0} => q.1.1) :=
  (roots_covering d c hc (fun t => MonicOfCoeffs₂ (fun i => c i t)) (fun t => rfl) hD).1

namespace A5Data

variable {n d D : ℕ} {h : MvPolynomial (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ} {c0 : Fin d → ℂ}
variable (U : A5Data n d D h x c0) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)

theorem continuous_Pc_comp {T : Type*} [TopologicalSpace T] (σf : T → Fin n → ℂ) (τf zf : T → ℂ)
    (h1 : Continuous σf) (h2 : Continuous τf) (h3 : Continuous zf)
    (hS : ∀ t, MvPolynomial.eval (σf t) U.δ ≠ 0) (i : Fin d) :
    Continuous (fun t => U.SpreadPolynomialCoeff (σf t) (τf t) (zf t) i) := by
  unfold SpreadPolynomialCoeff
  refine continuous_finset_sum _ (fun l _ => ?_)
  refine Continuous.mul (Continuous.div ?_ (((MvPolynomial.continuous_eval _).comp h1).pow _)
    (fun t => pow_ne_zero _ (hS t))) (h3.pow _)
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi (fun k => ?_))
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp only [Fin.cons_zero]; exact h2
  · simp only [Fin.cons_succ]; exact (continuous_apply k').comp h1

theorem discr_monicOfCoeffs_specialised_ne_zero {σ : Fin n → ℂ} (hσ : MvPolynomial.eval σ U.δ ≠ 0) {τ : ℂ} (hτ : (U.SpecialisedPolynomial σ).eval τ = 0)
    {z : ℂ} (hz : (U.ηf σ).eval z ≠ 0) : (MonicOfCoeffs₂ (U.SpreadPolynomialCoeff σ τ z)).discr ≠ 0 := (U.hPz σ hσ τ hτ z hz).2

theorem specialised_zero_eq_monicOfCoeffs {σ : Fin n → ℂ} {τ : ℂ} (hσ : MvPolynomial.eval σ U.δ ≠ 0) (hτ : (U.SpecialisedPolynomial σ).eval τ = 0) :
    U.SpreadPolynomial σ τ 0 = MonicOfCoeffs₂ c0 := by
  unfold SpreadPolynomial; congr 1; funext j; unfold SpreadPolynomialCoeff
  simp only [Finset.sum_range_succ', ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero, pow_zero, mul_one, zero_add]
  exact U.hP0 σ hσ τ hτ j

theorem claim (hp : IsCoveringMap p) (cf : Y → ℂ) (σ0 : Fin n → ℂ) (hσ0 : MvPolynomial.eval σ0 U.δ ≠ 0) :
    ∃ N ∈ nhds σ0, N ⊆ {σ | MvPolynomial.eval σ U.δ ≠ 0} ∧ ∃ τr : Fin U.e → (Fin n → ℂ) → ℂ,
      (∀ j, Continuous (τr j)) ∧
      (∀ σ ∈ N, (∀ j, (U.SpecialisedPolynomial σ).eval (τr j σ) = 0) ∧ Function.Injective (fun j => τr j σ) ∧
        ∀ w, (U.SpecialisedPolynomial σ).eval w = 0 → ∃ j, w = τr j σ) ∧
      ∀ j, (∀ σ ∈ N, ∀ φ, ¬ U.Lift p cf σ (τr j σ) φ) ∨
        ∃ Φj : U.PulledBackCovering p → ℂ, ContinuousOn Φj {t | t.1.1.1.1 ∈ N} ∧ ∀ σ ∈ N, U.Lift p cf σ (τr j σ) Φj := by
  obtain ⟨N, hN, hNc, hNS, ⟨τr, hτc, hτr⟩, Fz, Ψ', hΨ'⟩ := U.local_triv σ0 hσ0
  refine ⟨N, hN, hNS, τr, hτc, hτr, fun j => ?_⟩
  by_cases hex : ∃ σ1 ∈ N, ∃ φ, U.Lift p cf σ1 (τr j σ1) φ
  swap
  · left; intro σ hσ φ hφ; exact hex ⟨σ, hσ, φ, hφ⟩
  right
  obtain ⟨σ1, hσ1, φ, hφ⟩ := hex
  let S' : Set U.ParameterSet := {q | q.1.1 ∈ N}
  have hcovY : IsCoveringMap (S'.restrictPreimage (U.πt p)) := (U.πt_cov p hp).restrictPreimage S'
  let Ψs : ↑S' ≃ₜ N × Fz := Ψ'
  have hΨs : ∀ q : ↑S', ((Ψs q).1 : Fin n → ℂ) = q.1.1.1 := hΨ'
  have hqN : IsCoveringMap (Ψs ∘ S'.restrictPreimage (U.πt p)) := hcovY.homeomorph_comp Ψs
  have hWcov := isCoveringMap_roots_of_separable (fun i (t : ↑S') => U.SpreadPolynomialCoeff t.1.1.1 (τr j t.1.1.1) t.1.1.2 i)
      (fun i => U.continuous_Pc_comp (fun t : ↑S' => t.1.1.1) (fun t => τr j t.1.1.1) (fun t => t.1.1.2)
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        ((hτc j).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun t => hNS t.2) i)
      (fun t => U.discr_monicOfCoeffs_specialised_ne_zero (hNS t.2) ((hτr _ t.2).1 j) t.1.2.2)
  have hπN := hWcov.homeomorph_comp Ψs
  have hsl : ∀ y : {y : ↑(U.πt p ⁻¹' S') // ((Ψs ∘ S'.restrictPreimage (U.πt p)) y).1 = ⟨σ1, hσ1⟩},
      y.1.1.1.1.1.1 = σ1 := by
    intro y
    have h1 := congrArg Subtype.val y.2
    simp only [Function.comp_apply] at h1
    rw [hΨs] at h1
    exact h1
  let φ1 : {y : ↑(U.πt p ⁻¹' S') // ((Ψs ∘ S'.restrictPreimage (U.πt p)) y).1 = ⟨σ1, hσ1⟩} →
      {q : ↑S' × ℂ // (MonicOfCoeffs₂ (fun i => U.SpreadPolynomialCoeff q.1.1.1.1 (τr j q.1.1.1.1) q.1.1.1.2 i)).eval q.2 = 0} :=
    fun y => ⟨(S'.restrictPreimage (U.πt p) y.1, φ y.1.1), by
      have := hφ.2.1 y.1.1 (hsl y)
      show (MonicOfCoeffs₂ (U.SpreadPolynomialCoeff y.1.1.1.1.1.1 (τr j y.1.1.1.1.1.1) y.1.1.1.1.1.2)).eval (φ y.1.1) = 0
      rw [hsl y]; exact this⟩
  have hφ1c : Continuous φ1 :=
    Continuous.subtype_mk (Continuous.prodMk (hcovY.continuous.comp continuous_subtype_val)
      (hφ.1.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun y => hsl y))) _
  obtain ⟨Φ, hΦc, hΦπ, hΦ1⟩ := lift_extends_over_convex_base N (Ψs ∘ S'.restrictPreimage (U.πt p)) _
    hqN hπN hNc ⟨σ1, hσ1⟩ φ1 hφ1c (fun y => rfl)
  have hΦe : ∀ y, (Φ y).1.1 = S'.restrictPreimage (U.πt p) y := fun y => Ψs.injective (hΦπ y)
  let Φj : U.PulledBackCovering p → ℂ := fun t => if ht : t.1.1.1.1 ∈ N then (Φ ⟨t, ht⟩).1.2 else 0
  have hΦjv : ∀ t (ht : t.1.1.1.1 ∈ N), Φj t = (Φ ⟨t, ht⟩).1.2 := fun t ht => dif_pos ht
  have hΦjc : ContinuousOn Φj {t | t.1.1.1.1 ∈ N} := by
    rw [continuousOn_iff_continuous_restrict]
    show Continuous (fun t : {t : U.PulledBackCovering p | t.1.1.1.1 ∈ N} => Φj t.1)
    have : (fun t : {t : U.PulledBackCovering p | t.1.1.1.1 ∈ N} => Φj t.1) = fun t => (Φ ⟨t.1, t.2⟩).1.2 :=
      funext fun t => hΦjv t.1 t.2
    rw [this]
    exact continuous_snd.comp (continuous_subtype_val.comp (hΦc.comp
      (Continuous.subtype_mk continuous_subtype_val _)))
  have hroot : ∀ t (ht : t.1.1.1.1 ∈ N), (U.SpreadPolynomial t.1.1.1.1 (τr j t.1.1.1.1) t.1.1.1.2).eval (Φj t) = 0 := by
    intro t ht
    have h1 : (MonicOfCoeffs₂ (fun i => U.SpreadPolynomialCoeff (Φ ⟨t, ht⟩).1.1.1.1.1 (τr j (Φ ⟨t, ht⟩).1.1.1.1.1)
        (Φ ⟨t, ht⟩).1.1.1.1.2 i)).eval (Φ ⟨t, ht⟩).1.2 = 0 := (Φ ⟨t, ht⟩).2
    have h2 : (Φ ⟨t, ht⟩).1.1.1.1 = t.1.1.1 := by rw [hΦe]; rfl
    rw [h2] at h1
    rw [hΦjv t ht]; exact h1
  refine ⟨Φj, hΦjc, fun σ hσ => ?_⟩
  unfold A5Data.Lift
  refine ⟨hΦjc.mono (fun t ht => by show t.1.1.1.1 ∈ N; rw [show t.1.1.1.1 = σ from ht]; exact hσ),
    fun t ht => ?_, fun t ht hz => ?_⟩
  · have := hroot t (by rw [ht]; exact hσ); rw [ht] at this; exact this
  have hx0 : ∀ σ' ∈ N, (σ', (0 : ℂ)) ∈ U.ParameterSet := fun σ' hσ' => ⟨hNS hσ', (U.hη σ' (hNS hσ')).2⟩
  have hpy : p t.1.2 = U.gE ⟨(σ, 0), hx0 σ hσ⟩ := by
    rw [← t.2]; apply Subtype.ext; show A5ℓ x t.1.1.1.1 t.1.1.1.2 = A5ℓ x σ 0; rw [ht, hz]
  let tpt : N → U.PulledBackCovering p := fun u => ⟨(⟨(u.1, 0), hx0 u.1 u.2⟩, t.1.2), by
    rw [hpy]; apply Subtype.ext; show A5ℓ x u.1 0 = A5ℓ x σ 0; rw [linePoint_zero, linePoint_zero]⟩
  have htpt_c : Continuous tpt := Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
    (continuous_subtype_val.prodMk continuous_const) _) continuous_const) _
  have htptN : ∀ u, (tpt u).1.1.1.1 ∈ N := fun u => u.2
  haveI : PreconnectedSpace N := Subtype.preconnectedSpace hNc.isPreconnected
  have hT0 : IsDiscrete {w : ℂ | (MonicOfCoeffs₂ c0).eval w = 0} :=
    (Polynomial.finite_setOf_isRoot (monicOfCoeffs_monic c0).ne_zero).isDiscrete
  have hmaps : Set.MapsTo (fun u => Φj (tpt u)) Set.univ {w : ℂ | (MonicOfCoeffs₂ c0).eval w = 0} := by
    intro u _
    have h1 := hroot (tpt u) (htptN u)
    have e1 : U.SpreadPolynomial (tpt u).1.1.1.1 (τr j (tpt u).1.1.1.1) (tpt u).1.1.1.2 = MonicOfCoeffs₂ c0 :=
      U.specialised_zero_eq_monicOfCoeffs (hNS u.2) ((hτr _ u.2).1 j)
    rw [e1] at h1
    exact h1
  have hcont : ContinuousOn (fun u => Φj (tpt u)) Set.univ :=
    (hΦjc.comp_continuous htpt_c htptN).continuousOn
  have hconst := isPreconnected_univ.constant_of_mapsTo hT0 hcont hmaps (Set.mem_univ ⟨σ, hσ⟩)
    (Set.mem_univ ⟨σ1, hσ1⟩)
  have hv1 : Φj (tpt ⟨σ1, hσ1⟩) = cf t.1.2 := by
    rw [hΦjv _ (htptN _)]
    have hy : ((Ψs ∘ S'.restrictPreimage (U.πt p)) ⟨tpt ⟨σ1, hσ1⟩, htptN _⟩).1 = ⟨σ1, hσ1⟩ :=
      Subtype.ext (by simp only [Function.comp_apply]; rw [hΨs]; rfl)
    rw [hΦ1 ⟨⟨tpt ⟨σ1, hσ1⟩, htptN _⟩, hy⟩]
    exact hφ.2.2 _ rfl rfl
  have htσ : tpt ⟨σ, hσ⟩ = t := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ht.symm hz.symm)) rfl)
  calc Φj t = Φj (tpt ⟨σ, hσ⟩) := by rw [htσ]
    _ = Φj (tpt ⟨σ1, hσ1⟩) := hconst
    _ = cf t.1.2 := hv1

end A5Data

namespace A5Data

variable {n d D : ℕ} {h : MvPolynomial (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ} {c0 : Fin d → ℂ}
variable (U : A5Data n d D h x c0) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)

theorem Qf_ne_zero (σ : Fin n → ℂ) : U.SpecialisedPolynomial σ ≠ 0 := (monicOfCoeffs_monic _).ne_zero

def pinnedLift (cf : Y → ℂ) (σ : Fin n → ℂ) (τ : ℂ) : U.PulledBackCovering p → ℂ :=
  if hI : ∃ φ, U.Lift p cf σ τ φ then Classical.choose hI else fun _ => 0

theorem pinnedLift_lift (cf : Y → ℂ) {σ : Fin n → ℂ} {τ : ℂ} (hI : ∃ φ, U.Lift p cf σ τ φ) :
    U.Lift p cf σ τ (U.pinnedLift p cf σ τ) := by
  rw [pinnedLift, dif_pos hI]; exact Classical.choose_spec hI

def Phi (cf : Y → ℂ) (gs : ℂ[X]) (t : U.PulledBackCovering p) : ℂ :=
  ∑ τ ∈ (U.SpecialisedPolynomial t.1.1.1.1).roots.toFinset, gs.eval τ * U.pinnedLift p cf t.1.1.1.1 τ t

theorem Phi_continuous (hp : IsCoveringMap p) (cf : Y → ℂ) (gs : ℂ[X]) : Continuous (U.Phi p cf gs) := by
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨N, hN, hNS, τr, hτc, hτr, hdich⟩ := U.claim p hp cf t0.1.1.1.1 t0.1.1.2.1
  have hσc : Continuous (fun t : U.PulledBackCovering p => t.1.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hV : {t : U.PulledBackCovering p | t.1.1.1.1 ∈ N} ∈ nhds t0 := hσc.continuousAt.preimage_mem_nhds hN
  let Φ' : Fin U.e → U.PulledBackCovering p → ℂ := fun j =>
    if hj : ∃ Φj : U.PulledBackCovering p → ℂ, ContinuousOn Φj {t | t.1.1.1.1 ∈ N} ∧ ∀ σ ∈ N, U.Lift p cf σ (τr j σ) Φj
    then Classical.choose hj else fun _ => 0
  have hΦ'c : ∀ j, ContinuousOn (Φ' j) {t | t.1.1.1.1 ∈ N} := by
    intro j
    by_cases hj : ∃ Φj : U.PulledBackCovering p → ℂ, ContinuousOn Φj {t | t.1.1.1.1 ∈ N} ∧ ∀ σ ∈ N, U.Lift p cf σ (τr j σ) Φj
    · have : Φ' j = Classical.choose hj := dif_pos hj
      rw [this]; exact (Classical.choose_spec hj).1
    · have : Φ' j = fun _ => 0 := dif_neg hj
      rw [this]; exact continuousOn_const
  have hΦ'v : ∀ j t, t.1.1.1.1 ∈ N → U.pinnedLift p cf t.1.1.1.1 (τr j t.1.1.1.1) t = Φ' j t := by
    intro j t ht
    rcases hdich j with hl | hr
    · have hnI : ¬ ∃ φ, U.Lift p cf t.1.1.1.1 (τr j t.1.1.1.1) φ := fun ⟨φ, hφ⟩ => hl _ ht φ hφ
      have hnj : ¬ ∃ Φj : U.PulledBackCovering p → ℂ, ContinuousOn Φj {t | t.1.1.1.1 ∈ N} ∧
          ∀ σ ∈ N, U.Lift p cf σ (τr j σ) Φj := fun ⟨Φj, _, hΦj⟩ => hnI ⟨Φj, hΦj _ ht⟩
      have h1 : Φ' j = fun _ => 0 := dif_neg hnj
      rw [h1, pinnedLift, dif_neg hnI]
    · have h1 : Φ' j = Classical.choose hr := dif_pos hr
      have hL := (Classical.choose_spec hr).2 _ ht
      rw [h1]
      exact U.lift_unique p hp cf (hNS ht) ((hτr _ ht).1 j) (U.pinnedLift_lift p cf ⟨_, hL⟩) hL t rfl
  have heq : ∀ t, t.1.1.1.1 ∈ N → U.Phi p cf gs t = ∑ j, gs.eval (τr j t.1.1.1.1) * Φ' j t := by
    intro t ht
    obtain ⟨hr1, hr2, hr3⟩ := hτr _ ht
    have himg : (U.SpecialisedPolynomial t.1.1.1.1).roots.toFinset = Finset.univ.image (fun j => τr j t.1.1.1.1) := by
      ext w
      rw [Multiset.mem_toFinset, mem_roots (U.Qf_ne_zero _), Finset.mem_image]
      constructor
      · intro hw; obtain ⟨j, hj⟩ := hr3 w hw; exact ⟨j, Finset.mem_univ _, hj.symm⟩
      · rintro ⟨j, -, rfl⟩; exact hr1 j
    rw [Phi, himg, Finset.sum_image (fun i _ j _ hij => hr2 hij)]
    exact Finset.sum_congr rfl (fun j _ => by rw [hΦ'v j t ht])
  have hcon : ContinuousOn (fun t : U.PulledBackCovering p => ∑ j, gs.eval (τr j t.1.1.1.1) * Φ' j t) {t | t.1.1.1.1 ∈ N} :=
    continuousOn_finset_sum _ (fun j _ => ContinuousOn.mul
      ((Polynomial.continuous gs).comp ((hτc j).comp hσc)).continuousOn (hΦ'c j))
  exact (hcon.continuousAt hV).congr (Filter.eventually_of_mem hV (fun t ht => (heq t ht).symm))

theorem Phi_eq (hp : IsCoveringMap p) (cf : Y → ℂ) (gs : ℂ[X]) {σ : Fin n → ℂ}
    (hσ : MvPolynomial.eval σ U.δ ≠ 0) {τ0 : ℂ} (hτ0 : (U.SpecialisedPolynomial σ).eval τ0 = 0) {F : U.PulledBackCovering p → ℂ}
    (hF : U.Lift p cf σ τ0 F) (hg1 : gs.eval τ0 = 1) (hg0 : ∀ τ, (U.SpecialisedPolynomial σ).eval τ = 0 → τ ≠ τ0 → gs.eval τ = 0)
    (t : U.PulledBackCovering p) (ht : t.1.1.1.1 = σ) : U.Phi p cf gs t = F t := by
  rw [Phi, ht, Finset.sum_eq_single τ0]
  · rw [hg1, one_mul]
    exact U.lift_unique p hp cf hσ hτ0 (U.pinnedLift_lift p cf ⟨F, hF⟩) hF t ht
  · intro τ hτ hne
    rw [Multiset.mem_toFinset, mem_roots (U.Qf_ne_zero _)] at hτ
    rw [hg0 τ hτ hne, zero_mul]
  · intro h0
    exfalso; apply h0
    rw [Multiset.mem_toFinset, mem_roots (U.Qf_ne_zero _)]; exact hτ0

end A5Data

end NonPolarizableAndCovers

end

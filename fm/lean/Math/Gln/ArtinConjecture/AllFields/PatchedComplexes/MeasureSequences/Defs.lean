import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.RiemannSums
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O C : Type} [CommRing O] [IsCoef p O] [CommRing C]
  {Pa : Patched E O} {Th : Theory E O}

section
variable {A G : Type} [CommRing A] [IsCNL A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

def integralSequence {A : Type} [CommRing A] [IsLocalRing A] (M : ℕ → Iwasawa A G) (l : ℕ → LocallyConstant G A) (m : ℕ) : A := integ (M m) (l m)

theorem rs_indicator_eq_coeff {U : OpenSubgroup G} [DecidableEq (G ⧸ U.toSubgroup)] (x : Iwasawa.Level A U) (g) : LetterLinearForms.rs (fun h => if h = g then 1 else 0) x = x.coeff g := by
  simp +contextual [LetterLinearForms.rs]

include p

def stepFn (U : OpenSubgroup G) : (G ⧸ U.toSubgroup → A) →ₗ[A] LocallyConstant G A :=
  haveI := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen
  ⟨⟨fun c => ⟨fun g => c g, (IsLocallyConstant.of_discrete c).comp_continuous continuous_quot_mk⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem exists_stepFn (l : LocallyConstant G A) : ∃ U c, stepFn U c = l := by
  have lc := ((l.2.comp_continuous (continuous_snd.mul continuous_fst)).prodMk (l.2.comp_continuous (continuous_snd (X := G)))) {z | z.1 = z.2}
  obtain ⟨V, h, o, m⟩ := eventually_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun u g => l (g * u) = l g)
    fun g _ => lc.mem_nhds (congrArg l (mul_one g)))
  obtain ⟨U, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  refine ⟨U.toOpenSubgroup, (l ·.out), LocallyConstant.ext fun g => ?_⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  exact (congrArg l e).trans (h u (le u.2) g trivial)

theorem integ_stepFn (μ : Iwasawa A G) (U c) : integ μ (stepFn U c) = LetterLinearForms.rs c (Iwasawa.proj U μ) :=
  sub_eq_zero.1 <| LetterLinearForms.mem_of_near (𝔟 := ⊥) fun n => ⟨0, rfl, by rw [sub_zero]; exact LetterLinearForms.spec (LetterLinearForms.step c) μ n U c (by simp)⟩

theorem isLetter_lc (l : LocallyConstant G A) : IsLetter l := by obtain ⟨U, c, rfl⟩ := exists_stepFn l; exact LetterLinearForms.step c

theorem exists_meas (φ : LocallyConstant G A →ₗ[A] A) : ∃ M : Iwasawa A G, ∀ l : LocallyConstant G A, integ M l = φ l := by
  classical
  have (U : OpenSubgroup G) : ∃ y : Iwasawa.Level A U, ∀ c, LetterLinearForms.rs c y = φ (stepFn U c) := by
    have := Fintype.ofFinite (G ⧸ U.toSubgroup)
    refine ⟨∑ g, .single g (φ (stepFn U fun j => if g = j then 1 else 0)), fun c => .trans ?_ ((φ ∘ₗ stepFn U).pi_apply_eq_sum_univ c).symm⟩
    simp [mul_comm]
  choose y hy using this
  have ex {U : OpenSubgroup G} {x y : Iwasawa.Level A U} (h : ∀ c, LetterLinearForms.rs c x = LetterLinearForms.rs c y) : x = y := by ext g; rw [← rs_indicator_eq_coeff, h, rs_indicator_eq_coeff]
  refine ⟨Iwasawa.mk y fun U V le => ex fun c => ?_, fun l => ?_⟩
  · rw [hy]
    refine .trans ?_ (hy U (c ∘ QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) le))
    induction y U using Iwasawa.Level.induction with
    | single g a => rw [transition_single, LetterLinearForms.riemannSum_single₂, LetterLinearForms.riemannSum_single₂]; rfl
    | add x y a b => simp only [map_add, a, b]
  · obtain ⟨U, c, rfl⟩ := exists_stepFn l
    rw [integ_stepFn, proj_mk, hy]

theorem exists_integrals_eq (φ : (ℕ → LocallyConstant G A) → ℕ → A) (h : ∀ (c : ℕ → A) (l l' : ℕ → LocallyConstant G A), φ (fun m => c m • l m + l' m) = c * φ l + φ l') :
    ∃ M, ∀ l, integralSequence M l = φ l := by
  have z : φ (fun _ => 0) = 0 := by simpa using h 1 (fun _ => 0) fun _ => 0
  have s (c : ℕ → A) (l : ℕ → LocallyConstant G A) : φ (fun m => c m • l m) = c * φ l := by simpa [z] using h c l fun _ => 0
  choose M e using fun m => exists_meas ⟨⟨fun l => φ (fun _ => l) m, fun l k => by simpa using congrFun (h 1 (fun _ => l) fun _ => k) m⟩,
    fun c l => congrFun (s (fun _ => c) fun _ => l) m⟩
  refine ⟨M, fun l => funext fun m => (e m _).trans ?_⟩
  have : Pi.single m 1 * φ (fun _ => l m) = Pi.single m 1 * φ l := by
    rw [← s, ← s]; exact congrArg φ (funext fun k => by by_cases e : k = m <;> simp [e])
  simpa using congrFun this m
end

variable (Pa) in
abbrev zs (l : ℕ → LocallyConstant S.LevelClassGroup (S.𝔸 O N)) := OperatorCalculus.seq fun m => (Pa.ch (.id (S.Tor N))).Z (S.ends (fun _ => true) N) S (l m)

def Vanishes {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) (x : Pt O (S.Tor N) C) (M : Iwasawa (S.𝔸 O N) S.LevelClassGroup) : Prop :=
  ∀ (D : Type) [CommRing D] (g : C →+* D) (y : Pt O (S.Tor N × S.LevelClassGroup) D), y.fst = x.map g → tors O _ ≤ RingHom.ker y.snd → θ.val S y = 0 →
    y ((prodEquiv O (S.Tor N) S.LevelClassGroup).symm M) = 0

abbrev QuotientTimesPadicInt (U : OpenSubgroup S.LevelClassGroup) : Type := (S.LevelClassGroup ⧸ U.toSubgroup) × Multiplicative ℤ_[p]

def toAx (U : OpenSubgroup S.LevelClassGroup) (γ : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : S.LevelClassGroup →ₜ* QuotientTimesPadicInt U := .prod ⟨QuotientGroup.mk' _, continuous_quot_mk⟩ γ

def mono {U : OpenSubgroup S.LevelClassGroup} (q : S.LevelClassGroup ⧸ U.toSubgroup) (i : ℕ) : QuotientTimesPadicInt U := (q, .ofAdd (i : ℤ_[p]))

end ArtinAllFields.CyclicPatchedModules.MeasureSequences

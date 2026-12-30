import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Pro2Tree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProjectionFormula.PerfectForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.ReducedTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ Multiplicative
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F}
  {l : F → ℤ_[p]}

theorem hom_one (hl : IsHom p W l) : l 1 = 0 := by simpa using hl.2 1 W.one_mem 1 W.one_mem

theorem hom_pow (hl : IsHom p W l) {x : F} (hx : x ∈ W) (n : ℕ) : l (x ^ n) = n * l x := by
  induction n with
  | zero => simp [hom_one hl]
  | succ n ih => rw [pow_succ, hl.2 _ (pow_mem hx n) _ hx, ih]; push_cast; ring

theorem hom_conj (hl : IsHom p W l) {w x : F} (hw : w ∈ W) (hx : x ∈ W) : l (w * x * w⁻¹) = l x := by
  have := hl.2 _ (mul_mem (mul_mem hw hx) (inv_mem hw)) w hw
  rw [inv_mul_cancel_right, hl.2 w hw x hx] at this
  linear_combination -this

theorem hom_comp (hl : IsHom p W l) {W' : Subgroup F} (φ : MulAut F) (hφ : Continuous φ)
    (h : ∀ x ∈ W', φ x ∈ W) : IsHom p W' fun x => l (φ x) :=
  ⟨hl.1.comp hφ.continuousOn h, fun x hx y hy => by simpa using hl.2 _ (h x hx) _ (h y hy)⟩

theorem hom_power (hl : IsHom p W l) (hW : IsClosed (W : Set F)) {y : F} (hy : y ∈ W) {e : ℤ_[p] → F}
    (he : Continuous e) (h : ∀ n : ℕ, e n = y ^ n) (s : ℤ_[p]) : e s ∈ W ∧ l (e s) = s * l y := by
  have mem (s) : e s ∈ W := PadicInt.denseRange_natCast.induction_on s (hW.preimage he)
    fun n => h n ▸ pow_mem hy n
  exact ⟨mem s, PadicInt.denseRange_natCast.induction_on s
    (isClosed_eq (hl.1.comp_continuous he mem) (continuous_mul_const _))
    fun n => by rw [h, hom_pow hl hy]⟩

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}
  {a b : Fin g → (⊤ : Subgroup F)} {c : F}

section anyPrime
variable (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
include hP hS

theorem mem_iff_commute (hc : MaxCyc c) {d : F} (hd : d ∈ Cyc c) (hd1 : d ≠ 1) (x : F) :
    x ∈ Cyc c ↔ Commute x d := by
  obtain ⟨-, malnormal, powers, -⟩ := NodalSurfaceGroup.malnormal_main p F g a b hP hS
  refine ⟨fun hx => ?_, fun h => malnormal c x d hc hd1 hd (by simpa [h.eq] using hd)⟩
  obtain ⟨e, -, -, he, -⟩ := powers c
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (he.ge hx) (he.ge hd)
  exact (Commute.all s t).map e

theorem exists_exponent (φ : MulAut F) (hφ : Continuous φ) (hc : φ c ∈ Cyc c) :
    ∃ α : ℤ_[p], ∀ W : Subgroup F, IsClosed (W : Set F) → (∀ x, φ x * x⁻¹ ∈ W) →
      ∀ y ∈ W, ∀ t, t⁻¹ * y * t ∈ Cyc c → ∀ l, IsHom p W l → l (φ y) = α * l y := by
  obtain ⟨e, he, h1, hr, -⟩ := (NodalSurfaceGroup.malnormal_main p F g a b hP hS).2.2.1 c
  have pow (n : ℕ) (u : ℤ_[p]) : e (ofAdd (n * u)) = e (ofAdd u) ^ n := by
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  have cont : Continuous fun s => e (ofAdd s) := he
  obtain ⟨α, hα⟩ : ∃ α, e (ofAdd α) = φ c := hr.ge hc
  have image (u : ℤ_[p]) : φ (e (ofAdd u)) = e (ofAdd (u * α)) :=
    PadicInt.denseRange_natCast.induction_on u
      (isClosed_eq (hφ.comp cont) (cont.comp (continuous_mul_const α)))
      fun n => by rw [pow, hα, ← map_pow, ← h1, ← pow, mul_one]
  refine ⟨α, fun W hW hφW y hy t ht l hl => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, e (ofAdd u) = t⁻¹ * y * t := hr.ge ht
  obtain rfl : y = t * e (ofAdd u) * t⁻¹ := by rw [hu]; group
  obtain ⟨hm, h⟩ := hom_power hl hW hy (e := fun s => t * e (ofAdd (s * u)) * t⁻¹)
    ((continuous_const.mul (cont.comp (continuous_mul_const u))).mul continuous_const)
    (fun n => by simp [pow]) α
  rw [← h, ← hom_conj hl (hφW t) hm]
  simp [image, mul_assoc, mul_comm u]

theorem multiplier_eq_sq (hW : IsOpen (W : Set F)) {g' : ℕ} {a' b' : Fin g' → W}
    (hS' : SurfSys p W g' a' b') {y y' : F} (hy : IsLift W c y) (hy' : IsLift W c y')
    (h : ¬ Orth p a' b' y y') (φ : MulAut F) (hφ : Continuous φ) (hc : φ c ∈ Cyc c)
    (hφW : ∀ x, φ x * x⁻¹ ∈ W) :
    ∃ α : ℤ_[p], ActsOnSecondHomologyBy p a b φ (α ^ 2) ∧ ∀ d ∈ Cyc c, ∀ l, IsHom p ⊤ l → l (φ d) = α * l d := by
  obtain ⟨α, hα⟩ := exists_exponent hP hS φ hφ hc
  refine ⟨α, ?_, fun d hd => hα ⊤ isClosed_univ (fun _ => trivial) d trivial 1 (by simpa)⟩
  have keep (x) : φ x ∈ W ↔ x ∈ W := by simpa using W.mul_mem_cancel_left (y := x) (hφW x)
  have lift {y} (hy : IsLift W c y) : y ∈ W ∧ ∀ l, IsHom p W l → l (φ y) = α * l y := by
    obtain ⟨t, ht⟩ := hy
    obtain ⟨h, hyW⟩ := ht.le (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y))
    exact ⟨hyW, hα W (W.isClosed_of_isOpen hW) hφW y hyW t
      (by simpa [mul_assoc] using MalnormalProcyclic.conj_mem_cyc_conj₄ t⁻¹ h)⟩
  obtain ⟨z, hz⟩ := CharacterOnH2FromWeights.SecondHomologyWeight.exists_form_comp_aut_eq_mul p hS' φ fun x => (keep _).2 x.2
  obtain rfl : z = α ^ 2 := by
    simp only [Orth, not_forall] at h
    obtain ⟨l, hl, hdual, hne⟩ := h
    obtain ⟨l', hl', hdual'⟩ := existsOrthogonalFamily_holds p F hP W hW g' a' b' hS' y' (lift hy').1
    have swap (l l' : F → ℤ_[p]) : om p a' b' l l' = -om p a' b' l' l := by simp [om, mul_comm]
    have hm := hom_comp hl' φ.symm (hφ.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv))
      fun x (hx : x ∈ W) => (keep _).1 (by simpa)
    have h₁ := hz l _ hl hm
    have h₂ := (lift hy).2 _ hm
    have h₃ := swap l l'
    simp only [MulEquiv.symm_apply_apply] at h₁ h₂
    rw [hdual _ hm, swap, hdual' _ (hom_comp hl φ hφ fun x => (keep x).2), (lift hy').2 l hl] at h₁
    rw [hdual _ hl', hdual' _ hl] at h₃
    exact mul_right_cancel₀ hne (by linear_combination α * h₁ - z * h₂ + z * h₃)
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p F hP ⊤ W isOpen_univ hW le_top g g' a b a' b' hS hS'
  have := W.quotient_finite_of_isOpen hW
  have := W.finiteIndex_of_finite_quotient
  let _ := Fintype.ofFinite ((⊤ : Subgroup F) ⧸ W.subgroupOf ⊤)
  have res {l} (hl : IsHom p ⊤ l) : IsHom p W l := hom_comp hl 1 continuous_id fun _ _ => trivial
  have projection {l m} (hl : IsHom p ⊤ l) (hm : IsHom p ⊤ m) :
      om p a' b' l m = ε * Fintype.card ((⊤ : Subgroup F) ⧸ W.subgroupOf ⊤) * om p a b l m := by
    simp only [hε l m hl (res hm)]
    simp only [om, homCorestriction_res p le_top hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  intro l m hl hm
  have := hz l m (res hl) (res hm)
  rw [projection hl hm, projection (hom_comp hl φ hφ fun _ _ => trivial)
    (hom_comp hm φ hφ fun _ _ => trivial), mul_left_comm (α ^ 2)] at this
  exact mul_left_cancel₀ (by simp) this

end anyPrime

theorem exists_class (h : orthogonalProcyclicHypotheses 2 g a b fun _ : Fin 1 => c) :
    ∃ (W : OpenNormalSubgroup F) (l : F → ℤ_[2]), Continuous l ∧
      (∀ x ∈ W, ∀ y, l (x * y) = l x + l y) ∧ (∃ x ∈ W, l x ≠ 0) ∧
      ∀ φ : MulAut F, Continuous φ → (∀ x, φ x ∈ Cyc c ↔ x ∈ Cyc c) → (∀ x, φ x * x⁻¹ ∈ W) →
        ∃ s : ℤ_[2], (s = 1 ∨ s = -1) ∧ ∀ x ∈ W, l (φ x) = s * l x := by
  obtain ⟨V, _, _, _, _, _, _, o, t, ⟨ho, ht, so, st, onto, connected, acyclic⟩, reduced, moves⟩ :=
    CuspedSurfaceGroupWeights.SharpEdgeCount.character_tree_reduced_no_fixed_vertex 2 F g a b 1 _ h
  have : IsClosed (Cyc c : Set F) := Subgroup.isClosed_topologicalClosure _
  let T : Tree F (procyclicCosetSpace fun _ : Fin 1 => c) V :=
    { tip := fun b => if b = 0 then o else t
      continuous := fun b => by split_ifs <;> assumption
      smul := fun b => by split_ifs <;> assumption
      surjective := fun v => (onto v).elim (⟨0, ·⟩) (⟨1, ·⟩)
      connected, acyclic }
  have stabilizer (x : F) : x • baseEdge (fun _ : Fin 1 => c) 0 = baseEdge _ 0 ↔ x ∈ Cyc c := by
    simp [baseEdge, QuotientGroup.eq]
  suffices H : T.IsBaseEdge (baseEdge _ 0) by simpa only [stabilizer] using H.exists_class
  have orbit : Continuous fun x : F => x • ((1 : F) : F ⧸ Cyc c) := by fun_prop
  refine ⟨(continuous_sigmaMk (σ := fun _ : Fin 1 => F ⧸ Cyc c) (i := 0)).comp orbit, ?_, moves,
    fun b => ?_, fun m hm => ?_, ?_⟩
  · rintro ⟨i, x⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨x, by simp [baseEdge, Subsingleton.elim i 0]⟩
  · simp only [ne_eq, stabilizer, T]
    split_ifs
    exacts [(reduced 0).1, (reduced 0).2]
  · obtain ⟨κ, hκ⟩ := InvariantBilinearForms.invariantBilinearFormRankOne_holds 2 F g a b 1 _ h 0
      (m.smulRight (LocallyConstant.evalₗ _ (baseEdge _ 0)))
      fun x hx f f' => congrArg₂ (· * f' ·)
        (congrArg (· f) (sub_eq_zero.1 (hm x ((stabilizer x).2 hx)))).symm ((stabilizer x).2 hx)
    exact ⟨κ, fun f => by simpa using hκ f 1⟩
  · obtain ⟨d, -, -, hd⟩ := crossedMapsSpanModCoboundaries_holds 2 F g a b 1 _ h
    refine ⟨fun x => measureOrbitPart 2 _ 0 (d x), fun u hu => ?_⟩
    obtain ⟨l, m, hm⟩ := hd u hu
    exact ⟨l 0, m, by simpa using hm⟩

theorem sq_or_class (hP : ProP 2 F) (hS : SurfSys 2 ⊤ g a b) {y : F} (hy : y ≠ 1) :
    ∃ W : OpenNormalSubgroup F,
      (∀ φ : MulAut F, Continuous φ → Commute (φ y) y → (∀ x, φ x * x⁻¹ ∈ W) →
        ∃ α : ℤ_[2], ActsOnSecondHomologyBy 2 a b φ (α ^ 2) ∧ ∀ l, IsHom 2 ⊤ l → l (φ y) = α * l y) ∨
      ∃ l : F → ℤ_[2], Continuous l ∧ (∀ x ∈ W, ∀ y, l (x * y) = l x + l y) ∧ (∃ x ∈ W, l x ≠ 0) ∧
        ∀ φ : MulAut F, Continuous φ → Commute (φ y) y → (∀ x, φ x * x⁻¹ ∈ W) →
          ∃ s : ℤ_[2], (s = 1 ∨ s = -1) ∧ ∀ x ∈ W, l (φ x) = s * l x := by
  obtain ⟨c, hc, hyc⟩ := (NodalSurfaceGroup.malnormal_main 2 F g a b hP hS).1 y hy
  have keep {φ : MulAut F} (h : Commute (φ y) y) (x) : φ x ∈ Cyc c ↔ x ∈ Cyc c := by
    rw [mem_iff_commute hP hS hc ((mem_iff_commute hP hS hc hyc hy _).2 h) (by simpa),
      mem_iff_commute hP hS hc hyc hy, commute_map_iff φ.injective]
  by_cases! h : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
    SurfSys 2 W g' a' b' → ∀ (_ _ : Fin 1) y y', IsLift W c y → IsLift W c y' → Orth 2 a' b' y y'
  · obtain ⟨W, l, hl, hadd, hne, hfix⟩ := exists_class (c := c)
      ⟨hP, hS, fun _ => hc, fun i j hij => (hij (Subsingleton.elim i j)).elim, h⟩
    exact ⟨W, .inr ⟨l, hl, hadd, hne, fun φ hφ h => hfix φ hφ (keep h)⟩⟩
  · obtain ⟨W, hn, hW, g', a', b', hS', -, -, z, z', hz, hz', h⟩ := h
    refine ⟨⟨⟨W, hW⟩, hn⟩, .inl fun φ hφ hφy hφW => ?_⟩
    obtain ⟨α, hα, h⟩ := multiplier_eq_sq hP hS hW hS' hz hz' h φ hφ
      ((keep hφy c).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c))) hφW
    exact ⟨α, hα, h y hyc⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo

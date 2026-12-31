import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.HarmonicCochains
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TwistedEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ConjugateStar
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open scoped Classical ComplexConjugate
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange AutomorphicCohomology AutomorphicCohomology.PrimitiveOfKilling
open LocallySymmetricDeRham (Cusps latticeImage OpenLev IsIsotypicVector IsStarShapedChart)
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : UnitaryBaseChange.Sym G A ι κ} {w : S.CoefficientSystem δ} {g : Glob G Gf}
  {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {h : M.Y →ₗ[ℂ] Frm G Gf ι δ} {L : ArithmeticGroupCohomology.Level ℂ Gf} {c c' : Frm G Gf ι δ} {k : ℕ}

variable (ι δ g) in
def bdd : Submodule ℂ (Frm G Gf ι δ) where
  carrier := {c | Continuous c ∧ IsBoundedForm c ∧ ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x}
  zero_mem' := ⟨continuous_const, ⟨0, by simp⟩, by simp⟩
  add_mem' := fun ⟨a, ⟨_, b⟩, c⟩ ⟨d, ⟨_, e⟩, f⟩ => ⟨a.add d, ⟨_, fun x => norm_add_le_of_le (b x) (e x)⟩, fun γ m x => congrArg₂ (· + ·) (c γ m x) (f γ m x)⟩
  smul_mem' := fun s _ ⟨a, ⟨C, b⟩, c⟩ => ⟨a.const_smul s, ⟨‖s‖ * C, fun x => by grw [Pi.smul_apply, norm_smul, b x]⟩, fun γ m x => congrArg (s • ·) (c γ m x)⟩

theorem pi2 (a : c ∈ bdd ι δ g) (b : c' ∈ bdd ι δ g) : FormInnerProductVanishing.HasBoundedPointwisePairing g c c' := FormInnerProductVanishing.pi2_of_bdd a.1 b.1 a.2.1 b.2.1

variable (g h) in
def perp : Submodule ℂ (Frm G Gf ι δ) where
  carrier := {c | c ∈ bdd ι δ g ∧ ∀ y, h y ∈ bdd ι δ g → formInnerProduct g c (h y) = 0}
  zero_mem' := ⟨zero_mem _, by simp [formInnerProduct]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun y m => by simpa [a.2 y m, b.2 y m] using FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing 1 (pi2 a.1 m) (pi2 b.1 m)⟩
  smul_mem' s _ a := ⟨Submodule.smul_mem _ s a.1, fun y m => by
    simpa [a.2 y m, FormInnerProductVanishing.zero_left] using FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing s (pi2 a.1 m) (pi2 (zero_mem _) m)⟩

variable (w g i h L) in
structure Setup : Prop where
  lg : HasCompactOpenSubgroupBasis Gf
  harm : Harm w g M i
  rep : HarmonicRepresentatives w g i h
  bd : ∀ y, IsBoundedForm (h y)
  iso : ∀ L y, IsIsotypicVector L M y ↔ Form w (latticeImage g) L (h y)
  deg : ∀ y k, ∃ y', h y' = degreePart₂ k (h y)
  op : OpenLev L
  cpt : IsCompact (L.K : Set Gf)

theorem calcs : Calc := deRhamInputs_holds.2.2.1

theorem mem_bdd (lg : HasCompactOpenSubgroupBasis Gf) (o : OpenLev L) (f : Form w (latticeImage g) L c) (b : IsBoundedForm c ∨ HasCompactSupportModLattice (latticeImage g) c) : c ∈ bdd ι δ g :=
  have ct := (calcs G A ι κ Gf δ S w lg (latticeImage g) L).2.2.1 o c ⟨f.1, fun y => (f.2 y).cont⟩
  ⟨ct, b.elim id (FormInnerProductVanishing.bdd_cpt ct f.1.inv), f.1.inv⟩

variable (L M) in
def isotypicSubmodule : Submodule ℂ M.Y where
  carrier := {y | IsIsotypicVector L M y}
  zero_mem' u := by simp
  add_mem' a b u := by rw [map_add, a u, b u, smul_add]
  smul_mem' s _ a u := by rw [map_smul, a u, smul_comm]

namespace Setup
variable (s : Setup w g i h L)
include s

theorem mem (y) : h y ∈ bdd ι δ g :=
  let U : Subgroup Gf := { carrier := {x | M.π x y = y}, one_mem' := by simp, mul_mem' := by simp +contextual, inv_mem' := fun {x} e => (congrArg (M.π x⁻¹) e).symm.trans (by simp) }
  have o : IsOpen (U : Set Gf) := s.harm.hm.1 y
  have ⟨J, oJ, cJ, _⟩ := s.op.2
  mem_bdd (L := .triv ℂ U) s.lg ⟨fun _ => norm_one, J ⊓ U, oJ.inter o, cJ.inter_right (U.isClosed_of_isOpen o), inf_le_right, fun _ _ => rfl⟩
    ((s.iso _ y).1 fun u => u.2.trans (one_smul ℂ y).symm) (.inl (s.bd y))

theorem hecke_mem_perp (t) (m : c ∈ perp g h) : AutomorphicCohomology.heckeActionForm t c ∈ perp g h := by
  induction t using MonoidAlgebra.induction_on with
  | add a b x y => convert add_mem x y using 1; ext1; simp [AutomorphicCohomology.heckeActionForm]
  | smul r a x => rw [HeckeLevelKilling.heckeActionForm_smul_left₂]; exact Submodule.smul_mem _ r x
  | of u =>
    rw [show AutomorphicCohomology.heckeActionForm (.of ℂ Gf u) c = fun x => c (x * (1, u)) by ext1; simp [AutomorphicCohomology.heckeActionForm, ArithmeticGroupCohomology.transl_single, Prod.mul_def]]
    refine ⟨⟨m.1.1.comp (continuous_mul_const _), m.1.2.1.imp fun _ b _ => b _, fun γ hγ x => by simp only [mul_assoc, m.1.2.2 γ hγ]⟩, fun y _ => ?_⟩
    have e (x) : h (M.π u⁻¹ y) (x * (1, u)) = h y x := by simp [s.rep.eqv]
    have := SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right g.hD (f := fun x => ∑ P, c (g.e x) P * conj (h (M.π u⁻¹ y) (g.e x) P)) (fun γ hγ x => by
      simp only [map_mul, m.1.2.2 (g.e γ) ⟨γ, hγ, rfl⟩, (s.mem _).2.2 (g.e γ) ⟨γ, hγ, rfl⟩]) (g.e.symm (1, u))
    simp only [map_mul, g.e.apply_symm_apply, e] at this
    exact this.trans (m.2 _ (s.mem _))

theorem dpart_mem_perp (k) (m : c ∈ perp g h) : AutomorphicCohomology.degreePart₂ k c ∈ perp g h := by
  refine ⟨⟨continuous_pi fun p => ((continuous_apply p).comp m.1.1).if_const _ continuous_const, m.1.2.1.imp fun _ b x => le_trans ?_ (b x),
    fun γ hγ x => by unfold AutomorphicCohomology.degreePart₂; rw [m.1.2.2 γ hγ]⟩, fun y _ => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => by unfold AutomorphicCohomology.degreePart₂; split_ifs <;> simp [norm_le_pi_norm]
  obtain ⟨z, e⟩ := s.deg y k
  simpa [e, formInnerProduct, AutomorphicCohomology.degreePart₂, apply_ite conj] using m.2 z (s.mem z)

theorem eq_zero {y} (I : IsIsotypicVector L M y) (e : formInnerProduct g (h y) (h y) = 0) : y = 0 :=
  have f := (s.iso L y).1 I
  (map_eq_zero_iff h s.rep.inj).1 (((calcs G A ι κ Gf δ S w s.lg _ L).2.2.2.2 g rfl s.op).2 _ ⟨f.1, fun y => (f.2 y).cont⟩ (CompactSupportRepresentative.sq_of_bdd (s.mem y).1 (s.bd y)) e)

theorem of_level (f : Form w (latticeImage g) L c) (m : c ∈ bdd ι δ g) (z : ∀ y, IsIsotypicVector L M y → formInnerProduct g c (h y) = 0) : c ∈ perp g h :=
  ⟨m, fun y _ => FormInnerProductVanishing.avg calcs s.lg s.rep s.iso s.bd s.op s.cpt s.harm.hm f m.2.1 z y⟩

theorem d_mem (f : Form w (latticeImage g) L c) (cp : HasCompactSupportModLattice (latticeImage g) c) : dExt w c ∈ perp g h := by
  obtain ⟨-, d, -, -, ibp⟩ := calcs G A ι κ Gf δ S w s.lg (latticeImage g) L
  refine s.of_level (d c f).1 (mem_bdd s.lg s.op (d c f).1 (.inr ((d c f).2.2.2.2.1 cp).1)) fun y I => ?_
  rw [(ibp g rfl s.op).1 _ _ f ((s.iso L y).1 I) (.inl cp), (s.rep.cl y).2, FormInnerProductVanishing.formInnerProduct_zero_eq_zero]

theorem finite : FiniteDimensional ℂ (isotypicSubmodule M L) := by
  obtain ⟨J, o, -, le, e⟩ := s.op.2
  obtain ⟨W, _, m⟩ := s.harm.hm.2.1.2 J o
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun y I => m y fun j h => by simpa [e j h] using I ⟨j, le h⟩

theorem exists_proj (f : Form w (latticeImage g) L c) (m : c ∈ bdd ι δ g) (d : HasFormDegree k c) : ∃ y, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ c - h y ∈ perp g h := by
  have := s.finite
  let b := Module.finBasis ℂ (isotypicSubmodule M L)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : bdd ι δ g →ₗ[ℂ] _ → ℂ, ∀ c j, Φ c j = formInnerProduct g c.1 (h (b j)) :=
    ⟨⟨⟨fun c j => formInnerProduct g c.1 (h (b j)), fun x y => funext fun j => by simpa using FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing 1 (pi2 x.2 (s.mem (b j))) (pi2 y.2 (s.mem _))⟩,
      fun r x => funext fun j => by simpa [FormInnerProductVanishing.zero_left] using FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing r (pi2 x.2 (s.mem (b j))) (pi2 (zero_mem _) (s.mem _))⟩, fun _ _ => rfl⟩
  have ker {c} (e : Φ c = 0) (y : isotypicSubmodule M L) : formInnerProduct g c.1 (h y) = 0 := by
    rw [← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    simp [FormInnerProductVanishing.formInnerProduct_sum_smul_right _ _ _ _ fun j _ => pi2 c.2 (s.mem (b j)), ← hΦ, e]
  obtain ⟨y, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ ∘ₗ h.codRestrict _ s.mem ∘ₗ (isotypicSubmodule M L).subtype) (by simp)).1
    ((injective_iff_map_eq_zero _).2 fun y e => Subtype.ext (s.eq_zero y.2 (ker e y))) (Φ ⟨c, m⟩)
  have fy := (s.iso L y).1 y.2
  have p := s.of_level (f_sub w calcs s.lg f fy).1 (sub_mem m (s.mem y)) fun z I =>
    ker (c := ⟨c, m⟩ - ⟨h y, s.mem y⟩) ((map_sub Φ ..).trans (sub_eq_zero.2 e.symm)) ⟨z, I⟩
  obtain ⟨z, e⟩ := s.deg y k
  refine ⟨z, (s.iso L z).2 (e ▸ (f_degreePart₂ w calcs s.lg k fy).1), e ▸ phiModuleDegree_degreePart₂ _ _, ?_⟩
  convert s.dpart_mem_perp k p using 1
  ext x q; by_cases n : q.1.card = k <;> simp [e, AutomorphicCohomology.degreePart₂, n, d x q]

end Setup

end ArtinSoluble.X.CuspidalCohomology

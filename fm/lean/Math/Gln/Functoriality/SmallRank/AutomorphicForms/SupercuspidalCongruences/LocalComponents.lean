import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.IntegralAdelicDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ}

theorem Ctx.mp0 (X : Ctx m K T t θ) : 0 < m := X.mp.pos

theorem Ctx.supercuspidal_of_mem_family (hLo : PolarisedDeformation.K.Lo) (X : Ctx m K T t θ) {π : Cusp K (Fin m)} (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) {P : Ideal Zb}
    (hP : P ∈ T) : PolarisedDeformation.IsSupercuspidalAt₂ π P :=
  (hLo m K π P X.mp0 X.fd h.1.1.1).2.2.2.2.2.2.2.2.1 _ _ (h.2.2 P hP)

theorem Ctx.sph_out (hLo : PolarisedDeformation.K.Lo) (X : Ctx m K T t θ) {π : Cusp K (Fin m)} (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) {w : Pl K}
    (hw : w ∉ X.Tw) (hcw : conjPlace K w ∉ X.Tw) : (π.loc w).Sph := by
  have D := UnitaryDatumConstruction₂.dict K X.fd
  obtain ⟨P, o⟩ := D.2.2.1 w
  have hout : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P := fun P' hP' s => by
    obtain ⟨hm, -⟩ := X.supercuspidal_of_mem_family hLo h hP'
    have o' : Ov (PolarisedDeformation.pt K P' hm).v P' := (UnitaryDatumConstruction₂.liesOver_iff_exists _ P').2 ⟨hm, rfl⟩
    have := X.plT P' hP' hm
    rcases (D.2.2.2.1 _ _ _ _ o' o).1 s with e | e
    · exact hw (e ▸ this)
    · have aux : ∀ v : Pl K, v ∈ X.Tw → w = conjPlace K v → conjPlace K w ∈ X.Tw := fun v hv e => by rw [e, cPl_cPl]; exact hv
      exact hcw (aux _ this e)
  obtain ⟨hP, rfl⟩ := (UnitaryDatumConstruction₂.liesOver_iff_exists w P).1 o
  obtain ⟨_, s⟩ := h.2.1 P hP hout
  exact s

theorem Ctx.sph_inert (hLo : PolarisedDeformation.K.Lo) (X : Ctx m K T t θ) {π : Cusp K (Fin m)} (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) {w : Pl K}
    (hw : conjPlace K w = w) : (π.loc w).Sph := by
  have n : w ∉ X.Tw := fun e => (X.Z.D.spl w (X.D.hS w e)).1 hw
  exact X.sph_out hLo h n (hw.symm ▸ n)

theorem Ctx.sc_S (hLo : PolarisedDeformation.K.Lo) (X : Ctx m K T t θ) {π : Cusp K (Fin m)} (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) {w : Pl K}
    (hw : w ∈ X.S) : AutomorphicRepresentationsGL.SC (π.loc w) := by
  have D := UnitaryDatumConstruction₂.dict K X.fd
  have sc : ∀ (w : Pl K) (P : Ideal Zb), Ov w P → PolarisedDeformation.IsSupercuspidalAt₂ π P → AutomorphicRepresentationsGL.SC (π.loc w) := fun w P o s => by
    obtain ⟨hP, rfl⟩ := (UnitaryDatumConstruction₂.liesOver_iff_exists w P).1 o
    exact (D.2.2.2.2.2.2.2 m π P hP).1 s
  have base : ∀ w ∈ X.Tw, ∃ P, Ov w P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π P := fun w hw => by
    obtain ⟨P, hPT, hP, e⟩ := X.pl w hw
    exact ⟨P, (UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, e⟩, X.supercuspidal_of_mem_family hLo h hPT⟩
  rcases (X.hS w).1 hw with hw | hw
  · obtain ⟨P, o, s⟩ := base w hw
    exact sc _ _ o s
  · obtain ⟨P, o, s⟩ := base _ hw
    obtain ⟨P', o'⟩ := D.2.2.1 w
    obtain ⟨g, hg, e⟩ := (D.2.2.2.1 _ _ _ _ o o').2 (.inr (cPl_cPl w).symm)
    subst e
    exact sc _ _ o' (((hLo m K π P X.mp0 X.fd h.1.1.1).2.2.2.2.2.2.2.2.2.2 g hg h.1.1).2.2.1 s)

theorem Ctx.ut (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (X : Ctx m K T t θ) {π : Cusp K (Fin m)} (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) {P : Ideal Zb}
    (hP : P ∈ T) : PolarisedDeformation.IsUnramifiedTwistAt π X.π₀ P :=
  ((hB m K X.π₀ P (t P) (θ P) X.mp X.fd X.h₀.1.1.1 (X.h₀.2.2 P hP)).2 π h.1.1.1).1 (h.2.2 P hP)

end TameTaylorWilesSystems.SupercuspidalCongruence

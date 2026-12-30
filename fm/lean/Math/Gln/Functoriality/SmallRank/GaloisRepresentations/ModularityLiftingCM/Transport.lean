import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.FormFromModel
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.ModelFieldAutomorphy
open TotallyRealModularity.Se ModularityOverCMFields.L

theorem trOf_of_model_pieces (ob : TotallyRealModularity.OrdBox) (mx : TotallyRealModularity.NumberFieldModelExists) (lat : TotallyRealModularity.Lat) (gI : ImG) (gG : GenericPrimeOverModel) (gP : RamanujanBoundOverModel) (gF : FormOverModelExists)
    (gU : UpG) : TrOf := by
  intro ⟨C0, hM⟩
  obtain ⟨C1, h1⟩ := ob
  refine ⟨max (max C0 C1) 5, fun K _ _ _ p _ ρ r ι f' hC sp cont unr dt ord pu lg gn tr' f0 eigp eigc => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx K
  have : NumberField k := NumberField.of_ringEquiv K k σ.symm
  have : IsCMField k := GT.Tr.cm_of σ
  have fd : FiniteDimensional ℚ k := inferInstance
  have c0 : C0 < p := by omega
  have c1 : C1 < p := by omega
  have p5 : 5 ≤ p := by omega
  have spC := TotallyRealModularity.Se.splitsCompletely_of_splits M sp
  have hdet : ∀ g ∈ Gal k, (ρ (e g)).val.det = eps p g := fun g hg => by
    rw [dt, eps]
    exact congrArg (fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] (PadicAlgCl p) ((x : ℤ_[p]) : ℚ_[p])) (cyc_e M p hg)
  have q1 : IsHom (Gal k) (fun g => ρ (e g)) := hom_of M ρ
  have q2 : ContinuousOn (fun g => (ρ (e g)).val) (Gal k) :=
    (Units.continuous_val.comp cont).comp_continuousOn (e_cont M)
  have q3 := fz_of M r lg.1
  have q4 := full_of M lg.2
  have q5 : ∀ g ∈ Gal k, ‖(ρ (e g)).val.trace - ((r (e g)).val.trace.val : Ql p)‖ < 1 := fun g _ => tr' (e g)
  obtain ⟨res, R, Y, rep, dual, hY, -⟩ := lat p k (fun g => ρ (e g)) (fun g => r (e g)) p5 fd q1 q2 q3 q4 hdet q5
  have hY' : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val := hY
  have dd : ∀ g ∈ Gal k, eps p g * (gen R g).val.det = 1 := fun g hg =>
    det_dual (ρ := fun g => ρ (e g)) (hdet g hg) (hY' g hg)
  have t1 := fin_of M unr hY'
  have t2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R := fun P hP hp =>
    h1 p k P R c1 fd hP hp (spC P hP hp) (rep_loc rep) (fun g hg => dd g hg.2) (tri_dual M ord hP hp hY')
  obtain ⟨q, gq⟩ := gG K k σ τ e M p r R p5 sp res dual gn
  have hR : LiftingRepHypotheses k ι R q := ⟨rep, t1, dd, t2, gI p k _ R res dual, gq, gP K k σ τ e M p ρ R Y ι rep hY' t1 pu⟩
  obtain ⟨π', hF⟩ := gF K k σ τ e M p ρ r R Y ι f' p5 sp rep hY' res dual dt tr' f0 eigp eigc
  obtain ⟨π, hW, B, hB⟩ := hM p k ι R q π' c0 spC hR hF
  exact gU K k σ τ e M p ρ R Y ι π B hY' hW hB
end ModularityOverCMFields.ModelFieldAutomorphy
namespace ModularityOverCMFields.L
open ModularityOverCMFields.ModelFieldAutomorphy

theorem trOf (ob : TotallyRealModularity.OrdBox) (mx : TotallyRealModularity.NumberFieldModelExists) (lat : TotallyRealModularity.Lat) (tr : RamanujanSelberg.Tr) (up : RamanujanSelberg.Up) (gG : GenericPrimeOverModel) (gF : FormOverModelExists) :
    TrOf :=
  trOf_of_model_pieces ob mx lat imG gG pureG gF (upG tr up)
end ModularityOverCMFields.L

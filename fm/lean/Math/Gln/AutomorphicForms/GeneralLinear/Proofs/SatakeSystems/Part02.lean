import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.ProductsAndLifts
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.QuadraticBaseChange

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductsAndWeakLiftsProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.SatakeSystems

theorem prodOff {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (hP : ProductsExactOff S) : ProdOff satakeSystemTheory S := by
  intro a b ha hb
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  obtain ⟨T, hT⟩ := hP f g a b hf hg
  let w : Pl k → Fin T.r → Multiset ℂ := fun v =>
    if h : T.HasIsobaricSatakeParameters v (ten (a v) (b v)) then Classical.choose h else fun _ => 0
  refine ⟨(Finset.univ : Finset (Fin T.r)).val.map (fun i => (-T.x i, fun v => w v i)), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨T.f i, fun v hv => ?_⟩
    have h : T.HasIsobaricSatakeParameters v (ten (a v) (b v)) := hT v hv
    have hw : w v = Classical.choose h := dif_pos h
    show RamanujanSelberg.Sat v (T.f i).φ (w v i)
    rw [hw]
    exact (Classical.choose_spec h).1 i
  · intro v hv
    have h : T.HasIsobaricSatakeParameters v (ten (a v) (b v)) := hT v hv
    have hw : w v = Classical.choose h := dif_pos h
    have e := (Classical.choose_spec h).2
    rw [Multiset.bind_map]
    show ten (a v) (b v) = Finset.univ.val.bind fun i => (w v i).map (· * ((q v ^ (-T.x i) : ℝ) : ℂ))
    rw [hw]
    refine e.trans ?_
    rfl

theorem main : GeneralLinearForms.Rq.St_leg → GeneralLinearForms.Rq.St_dir → GeneralLinearForms.JacquetShalikaBound.QuadraticBaseChangeHeckeCharacter → SatakeSystemAnalyticProperties → WeakLiftsOfSatakeSystems → ProductsAndWeakLiftsTransfer := by
  intro hleg hdir hvN hok hwq F _ _
  have hchr : ∀ (k : Type) [Field k] [NumberField k], satakeSystemTheory.Chr k := fun k _ _ =>
    ⟨fun α S hS => hleg k α S (fun v hv h => hv (hS v h)), fun m χ S hm hS => hdir k m χ S hm (fun v hv h => hv (hS v h))⟩
  refine ⟨fun S hP => prodOff S hP, fun hW => ⟨⟨hok.1, hchr F, fun τ => ⟨?_, ?_⟩, hok.2.2.1, hchr, hvN⟩, fun τ => ?_⟩⟩
  · exact hwq F τ.K2 (hW τ.K2 τ.r2).1
  · exact hwq τ.K2 τ.K4 ((hW τ.K2 τ.r2).2 τ.K4 τ.r4).1
  · exact hwq τ.K4 τ.K8 (((hW τ.K2 τ.r2).2 τ.K4 τ.r4).2 τ.K8 τ.r8)

end GeneralLinearForms.Proofs₂.ProductsAndWeakLiftsProof

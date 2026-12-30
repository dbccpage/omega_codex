import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeSystemsProducts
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

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.CuspSystemInClosedFamily → GeneralLinearForms.EulerProductPoles.ClosedFamilyHeightsConstant → SatakeSystemAnalyticProperties → St_Hts := by
  intro _ hclos hhts hok F _ _ S hP f a hpar v hv w hw
  obtain ⟨C, X, hX⟩ := hclos satakeSystemTheory F S a (hok.1.api F) (prodOff S hP) ⟨f, hpar⟩
  obtain ⟨h, hh⟩ := hhts satakeSystemTheory F S C (hok.1.api F) X
  have h1 := hh v hv
  have h2 := hh w hw
  rw [hX v hv] at h1
  rw [hX w hw] at h2
  exact h1.trans h2.symm

end GeneralLinearForms.Proofs₂.SatakeSystemsProducts

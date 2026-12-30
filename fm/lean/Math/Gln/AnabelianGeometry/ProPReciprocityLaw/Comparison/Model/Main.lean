import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Family
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries MumfordTateTateForms.LG Family Model

theorem modelExists (p : ℕ) [Fact p.Prime] : ModelExists p := by
  intro K₀ n g Φ e r y Z G
  obtain ⟨l, -, hΦ⟩ := G.fam
  let ι : ℂ →+* ℂ_[p] := e
  let ev : ℂ_[p] →+* ℂ := e.symm
  let S : ThetaSystem ℂ_[p] Φ.ι g := ⟨fun i => map ι (MumfordTateTateForms.tc (Φ.θ i y)), fun j i => ι (r j i)⟩
  let ρ := ι.comp (regularValue Φ y)
  have hS (_ : Unit) : SpecialisesTo Φ r y S ev :=
    ⟨G.integral.mem, fun _ => ext fun _ => e.symm_apply_apply _, fun _ _ => e.symm_apply_apply _⟩
  have hinj (a b) (h : Unit → ev a = ev b) : a = b := ev.injective (h ())
  have hev (_ : Unit) (f) : ev (ρ f) = f.1 y := e.symm_apply_apply _
  have N := isNormalised hΦ G.parameters hinj hS
  have hasLaw (R : Subring ℂ_[p]) (hρ : ∀ f, ρ f ∈ R) : S.HasLaw R N.law N.coordinate :=
    (Model.isOver hΦ G.parameters ρ hρ hinj hev hS).hasLaw
  have L := hasLaw (unitBall _) fun f => G.norm_le_one f.2
  have expands := (hS ()).expands (ι := ι) hΦ L
  simp only [show ι.comp ev = .id _ from e.comp_symm, map_id, RingHom.id_apply] at expands
  have H : IsCoordinates Φ ι r y Z N.coordinate := ⟨G, expands.1⟩
  have reg {h} (hh : h ∈ regular (unitBall _) N.coordinate) : IsRegularSeries N.coordinate h :=
    isRegularSeries_map (.id _) (fun _ => id) L.hasCoeffsIn hh
  exact ⟨N.law, N.coordinate,
    { isOver := fun K hK =>
        have L := hasLaw (integers K) fun f => ⟨hK _ f.2, G.norm_le_one f.2⟩
        ⟨L.isOver, L.hasCoeffsIn⟩
      expands_ratio := expands.1
      expands_log := expands.2.1
      expands_zeta := expands.2.2
      isRegular_ratio := fun i a => reg (L.pderiv_coordinate i a)
      isRegular_quasiLog := fun i a => reg (L.pderiv_quasiLog i a)
      ratio_eq := fun u hu => ⟨norm_formalPoint_lt G hu, fun i => (H.hasValue_ratio hu i).3.symm⟩
      add := fun u v => H.add L.isOver fun i j =>
        let ⟨c, hc⟩ := hΦ.add i j
        ⟨c, hc y G.integral.mem u v, N.addition_coordinate (additionFormula hΦ ρ hinj hev hS hc)⟩ }⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison

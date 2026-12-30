import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.Evaluation
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.LinearForms
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}
namespace Order
variable (o : Order (p := p) N R) (c : Test σ P i b) (m : An.Two.Maps σ.𝒯.E o.B σ.𝒯.d)

theorem isUnit_of_ctr_ne_zero {s} (h : o.ctr c s ≠ 0) : IsUnit (algebraMap _ (o.Q σ) s) := (ThickeningCoordinates.isUnit_toQ σ o (algebraMap _ _ s)).2 fun z => h <| by
  rw [(σ.𝒯.E.extends_spec _).eq, map_eq_zero_iff _ (by apply L.Edge.algebraMap_injective)] at z
  rw [ctr, RingHom.comp_apply, MC.measureRingMap, z, map_zero]

theorem ctr_algebraMap_eq_res (s : o.B) : o.ctr c (algebraMap _ _ s) = (o.res s).1 := by
  change L.ev P.ι (Iwasawa.mapCoeff _ (MC.𝕆.map o.res) (algebraMap (𝕆 o.B) _ (algebraMap o.B _ s))) c.γ.χ = _
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  rw [Iwasawa.mapCoeff_algebraMap, L.ev_algebraMap, ThickeningCoordinates.map_alg, P.ι_eq]

theorem isUnit_iff (d) : IsUnit (o.toQ σ (m.edge d)) ↔ ∀ᶠ χ in σ.generic, IsUnit (o.ev χ (m.mc d)) := by
  obtain ⟨⟨⟨m₀⟩, -⟩⟩ := An.Two.nonempty N.Λ σ.𝒯.ℓ_eq
  obtain ⟨ψ, -, h⟩ := m.exists_map σ.𝒯.ℓ_eq m₀ o.res
  have t := (ThickeningCoordinates.thick o).laurent
  have := ThickeningCoordinates.generic_neBot σ
  have e : ∀ᶠ χ in σ.generic, IsUnit (o.ev χ (m.mc d)) ↔ MC.evAt ((Units.map (algebraMap O N.Λ).toMonoidHom).comp χ) (m₀.mc (ψ d)) ≠ 0 := by
    filter_upwards [ThickeningCoordinates.generic_ev σ o] with χ ⟨V, a, _, b⟩
    refine .trans ?_ (ThickeningCoordinates.isUnit_inW_iff_ne_zero (E := N.E) (R := R) _)
    rw [a, ← b, (h d).1]
    exact (t.map t.mapCoeff_mapCoeff_eq_self (Iwasawa.ker_mapCoeff (G := σ.𝒯.G) _ (IsNoetherian.noetherian _)).le).isUnit_iff V _
  rw [eventually_congr e, ThickeningCoordinates.isUnit_toQ, ← (h d).2, map_ne_zero_iff _ (m₀.edge_injective σ.𝒯.ℓ_eq), ← map_ne_zero_iff _ (m₀.mc_injective σ.𝒯.ℓ_eq)]
  exact ⟨ThickeningCoordinates.generic_evAt σ, fun g z => g.exists.elim fun _ n => n (by rw [z, map_zero])⟩

variable [Fact (7 ≤ p)]

theorem one_mem : 1 ∈ o.good 𝔈 c := Submodule.subset_span ⟨1, 1, ThickeningCoordinates.good_one 𝔈 c, one_mul _⟩

set_option maxHeartbeats 800000 in
theorem exists_good (ok : Ok C k) {F} (h : OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) F) {n d} (un : IsUnit (o.toQ σ (m.edge d)))
    (e : ∀ᶠ χ in σ.generic, F χ * o.ev χ (m.mc d) = o.ev χ (m.mc n)) : ∃ t ∈ o.good 𝔈 c, t * o.toQ σ (m.edge d) = o.toQ σ (m.edge n) := by
  have hd := σ.𝒯.ℓ_eq
  obtain ⟨⟨⟨m₀⟩, uniq⟩⟩ := An.Two.nonempty N.Λ hd
  obtain ⟨φ, oφ, hφ⟩ := m₀.exists_map hd m (algebraMap N.Λ o.B)
  obtain ⟨ψ, oψ, hψ⟩ := m.exists_map hd m₀ o.res
  obtain ⟨_, β, li⟩ := ThickeningCoordinates.exists_basis o
  obtain ⟨th, sp⟩ := (ThickeningCoordinates.thick o).two (ThickeningCoordinates.frames β) oφ oψ fun x => m₀.mc_injective hd (by rw [(hψ _).1, (hφ _).1]; exact (ThickeningCoordinates.thick o).laurent.mapCoeff_mapCoeff_eq_self _)
  have unit (x) : IsUnit (o.toQ σ (m.edge x)) ↔ ψ x ≠ 0 := by rw [ThickeningCoordinates.isUnit_toQ, ← (hψ x).2, map_ne_zero_iff _ (m₀.edge_injective hd)]
  have unit' (x) (n : x ≠ 0) := (unit (φ x)).2 ((th.inv x).trans_ne n)
  obtain ⟨s, s0, d', hs⟩ : ∃ s ≠ 0, d ∣ φ s := (th.sub d).elim fun j z => ⟨ψ d ^ j,
    by rw [← ψ.map_pow, ← unit, m.edge.map_pow, RingHom.map_pow]; exact un.pow j, by
    have := sub_dvd_pow_sub_pow (φ (ψ d)) (φ (ψ d) - d) j
    rwa [sub_sub_cancel, z, sub_zero, ← φ.map_pow] at this⟩
  obtain ⟨r, hr⟩ := sp (n * d')
  simp only [← m.away_of, MC.𝕆.of_C] at hr
  have := ThickeningCoordinates.generic_neBot σ
  choose t mem ht using ThickeningCoordinates.exists_coord' (E := N.E) (R := R) (l := σ.generic) m₀.away (fun χ => (MC.evAt ((Units.map (algebraMap O N.Λ).toMonoidHom).comp χ)).comp m₀.mc)
    (fun χ a => by rw [RingHom.comp_apply, m₀.mc_away hd]; exact ArtinAllFields.Pt.ofChr_algebraMap _ a)
    (fun a n => ThickeningCoordinates.generic_evAt σ ((map_ne_zero_iff _ (m₀.mc_injective hd)).2 n)) ((o.toQ σ).comp (m.edge.comp φ)) unit' (o.good 𝔈 c).toAddSubmonoid h
    (by
      rintro F ⟨m', a, a', g, e⟩
      rw [show m' = m₀ from uniq m'] at g e
      have a0 : a' ≠ 0 := fun z => g.1 (z ▸ map_zero _)
      refine ⟨a, a', a0, fun x y y0 => ?_, e⟩
      replace g := ThickeningCoordinates.good_smul 𝔈 c g x ((P.ι_eq y).trans_ne fun z => y0 (Subtype.ext z))
      rw [← m₀.edge_away hd, ← m₀.edge_away hd, ← m₀.edge.map_mul, ← m₀.edge.map_mul] at g
      obtain ⟨t, q⟩ := dvd_iff_exists_eq_mul_left.1 ((unit' _ (ne_zero_of_map g.1)).dvd (a := o.toQ σ (m.edge (φ (m₀.away x * a)))))
      exact ⟨t, Submodule.subset_span ⟨_, _, g, by rw [← (hφ _).2, ← (hφ _).2]; exact q.symm⟩, q.symm⟩) li (s := s) (r := r)
    (by
      filter_upwards [e, ThickeningCoordinates.generic_ev σ o] with χ e ⟨V, a, b, c⟩
      rw [a, a] at e
      refine ⟨V.comp m.mc, e, fun x => ?_, fun j => ?_⟩
      exacts [(congrArg V (hφ x).1).trans (c _), (congrArg V (m.mc_away hd _)).trans (b _)]) hs hr
  refine ⟨∑ j, o.toQ σ (m.edge (m.away (algebraMap o.B _ (β j)))) * t j, Submodule.sum_mem _ fun j _ => ?_, ThickeningCoordinates.sum_coord ((o.toQ σ).comp m.edge) hs hr (unit' s s0) ht⟩
  rw [m.edge_away hd, IsScalarTower.algebraMap_apply (𝕆 o.B) (MC.𝔸 o.B σ.𝒯.G)]
  exact (o.good 𝔈 c).smul_mem _ (mem j)

end Order

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma

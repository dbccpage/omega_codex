import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexIsomorphisms

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem noUnramifiedPQuotient_of_ker_eq_inertiaClosure {M F : Type} [Field M] [Algebra (Qb p) M] [Group F] {S : Finset (Place (Qb p) M)}
    {π : GaM M →* F} (h : ∀ γ : GaM M, π γ = 1 ↔ InAll S γ) : KernelHasNoUnramifiedPQuotient p S π :=
  fun _ _ _ _ _ _ ht γ => ht γ ((h γ).1 γ.2)

theorem noUnramifiedPQuotient_of_perfect {M F : Type} [Field M] [Algebra (Qb p) M] [Group F] {S : Finset (Place (Qb p) M)}
    {π : GaM M →* F} (h : Perf S π) : KernelHasNoUnramifiedPQuotient p S π := fun P _ _ t hP h1 h2 => by
  have := hP.isNilpotent
  exact h P t h1 h2

theorem extensionBijection_of_noUnramifiedPQuotient {K : Ker p} {c : Prop} (hQ : IsomOfNoFurtherPExtension p c) (hL : Lift p K)
    (hC : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F]
      (S : Finset (Place (Qb p) M)) (π : GaM M →* F), (∀ γ : GaM M, π γ = 1 ↔ K M S γ) → KernelHasNoUnramifiedPQuotient p S π) :
    CurveIsomEquivExtensionIsom p K c := by
  intro hp F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' g' σ hG hK hG' hK' hc hr
  refine ⟨fun Θ h1 h2 => ?_, fun ψ hψ => hL F E J C ι pr g F' E' J' C' ι' pr' g' σ ψ hG hK hG' hK' hr hψ⟩
  obtain ⟨-, -, ψ, T, a1, a2, a3, a4⟩ := hQ hp F E J C ι pr g F' E' J' C' ι' pr' g' σ Θ hG (hC _ _ _ _ hK) hG'
    (hC _ _ _ _ hK') hc h1 h2
  refine ⟨ψ, ⟨a1, T, a2, a3⟩, ?_⟩
  rintro ψ1 ⟨b1, T1, b2, b3⟩
  obtain rfl := a4 T1 (tower_semilinear_of_semilinear_of_over b1.1 b2) fun d => b3 _
  exact RingEquiv.ext fun z => (algebraMap C'.M (Fx C'.π)).injective ((b2 z).symm.trans (a2 z))

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}
  {g n : ℕ} {x : Fin n → π.ker} {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (ρ : GaM M →* π.ker) (a : Γ →* RingAut M)
  {ε : ℕ+ → Qb p} (Φ : E →* RingAut (Fx ρ))
abbrev curveOfMarkedExtension : Cv p π.ker E (Fin n) := { M := M, b := b, S := S, π := ρ, a := a.comp π, Φ := Φ }
variable {b S ρ a Φ}
theorem card_places_eq_of_curveQuotient (h : IsQuotW p π.ker.subtype π x g M b S ρ a ε Φ) : S.card = n := by
  classical
  have : S = Finset.univ.image b := Finset.ext fun V => by simpa using h.2.2.1 V
  rw [this, Finset.card_image_of_injective _ h.2.1, Finset.card_univ, Fintype.card_fin]

theorem isGalois_curveOfMarkedExtension (h : IsQuotW p π.ker.subtype π x g M b S ρ a ε Φ) (h1 : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (h2 : Continuous π) (h3 : Function.Surjective π) (h4 : 3 ≤ 2 * g + n) :
    Gal (curveOfMarkedExtension b S ρ a Φ) π.ker.subtype (Γ.subtype.comp π) g := by
  have hc := card_places_eq_of_curveQuotient h
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, -⟩ := h
  refine ⟨q1, q2, q3, by show 3 ≤ 2 * g + S.card; omega, ⟨continuous_subtype_val, Subtype.val_injective,
    continuous_subtype_val.comp h2, ?_, ?_⟩, ⟨q4, q5, q6⟩, fun e => (q7 (π e)).1, q8, q9, q10, q11⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h3, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact h1
  · rw [Subgroup.range_subtype, MonoidHom.ker_comp_of_injective _ _ Γ.subtype_injective]
end

theorem curveUniqueness_of_quotientIsomorphism {c : Prop} (hQ : IsomOfNoFurtherPExtension p c) : Uniq p c := by
  intro hp Γ E _ _ _ _ _ _ π g n x M _ _ _ _ _ b S ρ a ε Φ Γ' E' _ _ _ _ _ _ π' g' n' x' M' _ _ _ _ _ b' S' ρ' a' ε' Φ'
    σ Θ a1 a2 a3 b1 b2 b3 hc h3 h3' hW hP hW' hP' hΘ hσ
  have cp : ∀ {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [CompactSpace E] {π : E →* Γ},
      Continuous π → CompactSpace π.ker := fun {_ _ _ _ _ π} h =>
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h).isCompact
  have := cp a2
  have := cp b2
  have c1 := card_places_eq_of_curveQuotient hW
  have c2 := card_places_eq_of_curveQuotient hW'
  obtain ⟨e1, e2, ψ, T, k1, k2, k3, k4⟩ := hQ hp _ E _ (curveOfMarkedExtension b S ρ a Φ) _ _ g _ E' _ (curveOfMarkedExtension b' S' ρ' a' Φ') _ _ g' σ Θ
    (isGalois_curveOfMarkedExtension hW a1 a2 a3 h3) (noUnramifiedPQuotient_of_perfect hP) (isGalois_curveOfMarkedExtension hW' b1 b2 b3 h3') (noUnramifiedPQuotient_of_perfect hP')
    (hc.imp_right fun h => Finset.card_pos.1 (by show 0 < S'.card; omega)) hΘ hσ
  refine ⟨e1, c1.symm.trans (e2.trans c2), ψ, ⟨⟨k1.1, fun τ τ' h => ?_, k1.2.2⟩, T, k2, k3⟩, ?_⟩
  · obtain ⟨e, rfl⟩ := a3 τ
    obtain ⟨e', rfl⟩ := b3 τ'
    exact k1.2.1 e e' h
  · rintro ψ1 ⟨l1, T1, l2, l3⟩
    obtain rfl := k4 T1 (tower_semilinear_of_semilinear_of_over (C := curveOfMarkedExtension b S ρ a Φ) (C' := curveOfMarkedExtension b' S' ρ' a' Φ') l1.1 l2) fun d => l3 _
    exact RingEquiv.ext fun z => (algebraMap M' (Fx ρ')).injective ((l2 z).symm.trans (k2 z))

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms

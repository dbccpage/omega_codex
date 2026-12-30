import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.TameOuterActions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
variable {l : ℕ} [Fact l.Prime]

theorem map_padicPow_inv_eq_conj {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [Group F']
    [TopologicalSpace F'] (t : F' →* F) (ht : Continuous t) (e' : Multiplicative ℤ_[l] →* F') (he' : Continuous e')
    {x y f : F} {h : ℤ_[l]ˣ} (hp : IsPadicPower₂ l x (h : ℤ_[l]) y) (hz : t (e' (Multiplicative.ofAdd 1)) = f * y * f⁻¹) :
    t (e' (Multiplicative.ofAdd ((h⁻¹ : ℤ_[l]ˣ) : ℤ_[l]))) = f * x * f⁻¹ := by
  obtain ⟨e, he, he1, rfl⟩ := hp
  have := aut_padic_power_eq_conj (1 : MulAut F) continuous_id (t.comp e') e (ht.comp he') he f h hz ((h⁻¹ : ℤ_[l]ˣ) : ℤ_[l])
  rwa [Units.mul_inv, he1] at this

theorem markedExtension_ofAdd_padicInt {G E : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] {χ : G →* ℤ_[l]ˣ} {pr : E →* G} {n : ℕ} {e : Fin n → Multiplicative ℤ_[l] →* pr.ker}
    (he : ∀ c : Fin n, Continuous (e c)) (h : IsMarkedExtension₂ l χ pr fun c => e c (Multiplicative.ofAdd 1)) (u : ℤ_[l]) :
    IsMarkedExtension₂ l χ pr fun c => e c (Multiplicative.ofAdd u) := by
  refine ⟨h.1, h.2.1, fun a c => ?_⟩
  obtain ⟨g, hg⟩ := h.2.2 a c
  have h1 := eq_one_parameter_of_pw hg (e c) (he c) rfl
  have h2 := aut_padic_power_eq_conj (MulAut.conjNormal a) (continuous_conjNormal_uncurry.comp (f := fun y : pr.ker => (a, y))
    (continuous_const.prodMk continuous_id)) (e c) (e c) (he c) (he c) g⁻¹ (χ (pr a) : ℤ_[l])
    (by rw [← h1]; group) u
  refine ⟨g, (e c).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u)),
    (he c).comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)), ?_, ?_⟩
  · show e c (Multiplicative.ofAdd (u * 1)) = _
    rw [mul_one]
  · show _ = e c (Multiplicative.ofAdd (u * (χ (pr a) : ℤ_[l])))
    rw [h2, mul_comm u]; group

theorem Tm_chi_inertia_of_tame (hT : Tame_Cut l) {q : ℕ} {O : ValuationSubring (Kb ℚ)} (hq : q.Prime) (hl : q ≠ l)
    (hO : (q : Kb ℚ) ∈ O.nonunits) : IsTameSubgroup (chi l ℚ) (Inr O) := by
  obtain ⟨h1, φ, h2⟩ := hT q O hq hl hO
  exact ⟨h1, φ, q, hq.two_le, h2⟩

theorem continuous_cyclotomicChar_rat : Continuous (chi l ℚ) := cyclotomicCharacter.continuous l ℚ (Kb ℚ)

theorem markedExtensionUnramified_of_tame (hT : Tame_Cut l) : MarkedExtensionUnramifiedOutsidePrime l := by
  intro E _ _ _ _ _ _ pr z q O e hx hF hq hl hO he
  have := co_cpt hx.1
  choose s hs using hx.2.1
  obtain ⟨u, hu⟩ := outerAction_trivial_on_tameSubgroup (separation_holds₂ l) hF continuous_cyclotomicChar_rat (co_out hx (MulEquiv.refl pr.ker) continuous_id id (b := z)
    (fun i => IsConj.refl _) hs) (Tm_chi_inertia_of_tame hT hq hl hO) he
  obtain ⟨v, hv⟩ := co_fib (pr := pr) (e := e) (e' := s (pr e)) (by rw [hs])
  refine ⟨v * u, fun f => ?_⟩
  have h3 : MulAut.conjNormal (s (pr e)) f = u * f * u⁻¹ := hu f
  rw [hv, h3]; group

theorem isClosed_rootsOfUnity_fixingSubgroup : IsClosed (Hmu ℚ l : Set (AbsGaloisGroup₂ ℚ)) := by
  have e : (Hmu ℚ l : Set (AbsGaloisGroup₂ ℚ)) = ⋂ z : Kb ℚ, ⋂ _ : z ^ l = 1,
      (MulAction.stabilizer (AbsGaloisGroup₂ ℚ) z : Set (AbsGaloisGroup₂ ℚ)) := by
    ext σ
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral z)

theorem exists_mulEquiv_of_iso_decomposition (hT : Tame_Cut l) (hO : DecompositionGroupSurjects l) (hR : Reg l) {O : ValuationSubring (Kb ℚ)}
    (hl : (l : Kb ℚ) ∈ O.nonunits) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {pr : E →* AbsGaloisGroup₂ ℚ} {pr' : E' →* AbsGaloisGroup₂ ℚ}
    {x : Fin 2 → pr.ker} {x' : Fin 2 → pr'.ker} (hF : Fre l x) (hx : IsMarkedExtension₂ l (chi l ℚ) pr x)
    (hx' : IsMarkedExtension₂ l (chi l ℚ) pr' x') {θ : pr'.ker ≃* pr.ker} (h : Iso (Dec O) pr pr' x x' θ) :
    ∃ Φ : E' ≃* E, Continuous Φ ∧ (∀ e' : E', pr (Φ e') = pr' e') ∧ ∀ f : pr'.ker, Φ (f : E') = (θ f : E) := by
  have := co_cpt hx.1
  have := co_cpt hx'.1
  choose s hs using hx.2.1
  choose s' hs' using hx'.2.1
  have o1 := co_out hx (MulEquiv.refl pr.ker) continuous_id id (b := x) (fun i => IsConj.refl _) hs
  have o2 := co_out hx' θ h.1 id (b := x) (fun i => h.2.1 _) hs'
  have h1 := outerAction_eq_of_eq_on_decomposition (D := Dec O) (separation_holds₂ l) hF continuous_cyclotomicChar_rat o1 o2 (isClosed_rootsOfUnity_fixingSubgroup (l := l)) (fun t ht => by
      obtain ⟨a, ha⟩ := co_chi l (σ := t) (j := 1) (a := 1) fun ζ hζ => by
        rw [pow_one] at hζ ⊢; exact ht ζ hζ
      rw [nsmul_eq_mul, pow_one, Nat.cast_one] at ha
      exact ⟨-a, by linear_combination -ha⟩)
    (fun N n1 n2 n3 n4 => hO hR N O n1 n2 (fun q O' hq hql hO' => n3 _ (Tm_chi_inertia_of_tame hT hq hql hO')) n4 hl)
    fun σ hσ => by
      obtain ⟨e, he, he'⟩ := h.2.2 (s' σ) (by rw [hs']; exact hσ)
      obtain ⟨u, hu⟩ := co_fib (pr := pr) (e := s σ) (e' := e) (by rw [he, hs, hs'])
      refine ⟨u, fun y => ?_⟩
      show MulAut.conjNormal (s σ) y = u * θ (MulAut.conjNormal (s' σ) (θ.symm y)) * u⁻¹
      rw [he', hu, MulEquiv.apply_symm_apply]
  have hE : Eqv ⊤ pr pr' θ := by
    intro e' _
    obtain ⟨u, hu⟩ := h1 (pr' e')
    obtain ⟨v, hv⟩ := co_fib (pr := pr') (e := e') (e' := s' (pr' e')) (by rw [hs'])
    refine ⟨((θ v * u⁻¹ : pr.ker) : E) * s (pr' e'), by rw [map_mul, (θ v * u⁻¹).2, one_mul, hs], fun f => ?_⟩
    have h3 : MulAut.conjNormal (s (pr' e')) (θ f) =
        u * θ (MulAut.conjNormal (s' (pr' e')) (θ.symm (θ f))) * u⁻¹ := hu (θ f)
    simp only [MulEquiv.symm_apply_apply] at h3
    rw [conjNormal_ker_mul, h3, hv, map_mul, map_mul, map_inv]
    group
  exact (co_ext (AbsGaloisGroup₂ ℚ) E E' pr pr' θ hx.1 hx'.1 hx'.2.1 h.1 (free_centralisers_centre_dual_basis pr.ker 0 x hF).2.1 hE).exists

end AbsoluteGrothendieck.ThricePuncturedLine

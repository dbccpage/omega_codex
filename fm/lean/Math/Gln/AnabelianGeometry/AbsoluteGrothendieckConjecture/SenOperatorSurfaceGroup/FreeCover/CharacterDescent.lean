import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.Main

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F Ph : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph]

def comapRestrictHom (pr : Ph →* F) (V : Subgroup F) : V.comap pr →* V where
  toFun := fun v => ⟨pr (v : Ph), v.2⟩
  map_one' := Subtype.ext (map_one pr)
  map_mul' := fun a b => Subtype.ext (map_mul pr (a : Ph) (b : Ph))

theorem comapRestrictHom_cont (pr : Ph →* F) (hpr : Continuous pr) (V : Subgroup F) :
    Continuous (comapRestrictHom pr V) :=
  (hpr.comp continuous_subtype_val).subtype_mk _

theorem comapRestrictHom_surj (pr : Ph →* F) (hsurj : Function.Surjective pr) (V : Subgroup F) :
    Function.Surjective (comapRestrictHom pr V) := by
  intro v
  obtain ⟨u, hu⟩ := hsurj (v : F)
  refine ⟨⟨u, show pr u ∈ V by rw [hu]; exact v.2⟩, Subtype.ext ?_⟩
  exact hu

def pullbackCharacter (pr : Ph →* F) (hpr : Continuous pr) (V : Subgroup F) {n : ℕ} (χ : PPowerTorsionChars p V n) :
    PPowerTorsionChars p (V.comap pr) n :=
  ⟨χ.1.comp (comapRestrictHom pr V), χ.2.1.comp_continuous (comapRestrictHom_cont pr hpr V),
    fun _ => χ.2.2 _⟩

theorem pullbackCharacter_apply (pr : Ph →* F) (hpr : Continuous pr) (V : Subgroup F) {n : ℕ}
    (χ : PPowerTorsionChars p V n) (v : V.comap pr) :
    (pullbackCharacter p pr hpr V χ).1 v = χ.1 ⟨pr v, v.2⟩ := rfl

theorem pullbackCharacter_inj (pr : Ph →* F) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (V : Subgroup F) (n : ℕ) : Function.Injective (pullbackCharacter p pr hpr V (n := n)) := by
  intro χ₁ χ₂ h
  refine Subtype.ext (MonoidHom.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := comapRestrictHom_surj pr hsurj V v
  have := congrArg (fun ψ : PPowerTorsionChars p (V.comap pr) n => ψ.1 u) h
  exact this

theorem finite_pPowerTorsionChars (pr : Ph →* F) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (V : Subgroup F) {d : ℕ} {gt : Fin d → V.comap pr} (hF : IsFreeProPBasis p (V.comap pr) d gt)
    (n : ℕ) : Finite (PPowerTorsionChars p V n) := by
  have := finite_PPowerTorsionChars p hF n
  exact Finite.of_injective _ (pullbackCharacter_inj p pr hpr hsurj V n)

theorem exists_pullbackCharacter_eq (pr : Ph →* F) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) {n : ℕ} (ψ : PPowerTorsionChars p (V.comap pr) n)
    (hk : ∀ r : V.comap pr, pr r = 1 → ψ.1 r = 1) :
    ∃ χ : PPowerTorsionChars p V n, pullbackCharacter p pr hpr V χ = ψ := by
  set q := comapRestrictHom pr V with hq
  have hqs : Function.Surjective q := comapRestrictHom_surj pr hsurj V
  have hwd : ∀ u u' : V.comap pr, q u = q u' → ψ.1 u = ψ.1 u' := by
    intro u u' h
    have h' : pr ((u⁻¹ * u' : V.comap pr) : Ph) = 1 := by
      have h2 : pr (u : Ph) = pr (u' : Ph) := congrArg Subtype.val h
      show pr ((u : Ph)⁻¹ * (u' : Ph)) = 1
      rw [map_mul, map_inv, h2, inv_mul_cancel]
    have h3 := hk _ h'
    rw [map_mul, map_inv] at h3
    exact (inv_mul_eq_one.1 h3)
  choose l hl using hqs
  let χ : V →* ℂ_[p]ˣ :=
    { toFun := fun v => ψ.1 (l v)
      map_one' := by
        show ψ.1 (l 1) = 1
        rw [hwd (l 1) 1 (by rw [hl, map_one]), map_one]
      map_mul' := fun a b => by
        show ψ.1 (l (a * b)) = ψ.1 (l a) * ψ.1 (l b)
        rw [← map_mul]
        exact hwd _ _ (by rw [hl, map_mul, hl, hl]) }
  have hχq : ∀ u, χ (q u) = ψ.1 u := fun u => hwd _ _ (hl _)
  have hVc : IsClosed ((V.comap pr : Subgroup Ph) : Set Ph) :=
    Subgroup.isClosed_of_isOpen _ (hV.preimage hpr)
  have : CompactSpace (V.comap pr) := isCompact_iff_compactSpace.1 hVc.isCompact
  have hqc : Continuous q := comapRestrictHom_cont pr hpr V
  have hpre : ∀ s : Set ℂ_[p]ˣ, (χ : V → ℂ_[p]ˣ) ⁻¹' s = q '' ((ψ.1 : V.comap pr → ℂ_[p]ˣ) ⁻¹' s) := by
    intro s
    ext x
    constructor
    · intro hx
      refine ⟨l x, ?_, hl x⟩
      show ψ.1 (l x) ∈ s
      exact hx
    · rintro ⟨u, hu, rfl⟩
      show χ (q u) ∈ s
      rw [hχq]
      exact hu
  have hlc : IsLocallyConstant (χ : V → ℂ_[p]ˣ) := by
    show ∀ s, IsOpen _
    intro s
    have hcl : IsClosed ((χ : V → ℂ_[p]ˣ) ⁻¹' sᶜ) := by
      rw [hpre]
      have h1 : IsClosed ((ψ.1 : V.comap pr → ℂ_[p]ˣ) ⁻¹' sᶜ) := by
        rw [Set.preimage_compl]
        exact (ψ.2.1 s).isClosed_compl
      exact (h1.isCompact.image hqc).isClosed
    rw [Set.preimage_compl] at hcl
    exact isClosed_compl_iff.1 hcl
  refine ⟨⟨χ, hlc, fun v => ψ.2.2 _⟩, Subtype.ext (MonoidHom.ext fun u => ?_)⟩
  exact hχq u

theorem char_bij (pr : Ph →* F) (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (V : Subgroup F) (hV : IsOpen (V : Set F))
    {d : ℕ} {gt : Fin d → V.comap pr} (hF : IsFreeProPBasis p (V.comap pr) d gt) (n : ℕ)
    [Fintype (PPowerTorsionChars p V n)] (S : Finset (Fin d → ℂ_[p]))
    (hS : ∀ ζ, ζ ∈ S ↔ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) ∧
       ∀ r : V.comap pr, pr r = 1 → ∏ k, ζ k ^ (Multiplicative.toAdd (basisExponentHom p hF n r) k).val = 1)
    (G : (Fin d → ℂ_[p]) → ℂ_[p]) :
    ∑ χ : PPowerTorsionChars p V n, G (fun k => ((pullbackCharacter p pr hpr V χ).1 (gt k) : ℂ_[p])) =
      ∑ ζ ∈ S, G ζ := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine Finset.sum_bij (fun χ _ => fun k => ((pullbackCharacter p pr hpr V χ).1 (gt k) : ℂ_[p])) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro χ _
    refine (hS _).2 ⟨torsionChar_values_mem_piFinset_nthRoots p gt n (pullbackCharacter p pr hpr V χ), fun r hr => ?_⟩
    set ψ := pullbackCharacter p pr hpr V χ
    rw [← char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 r]
    have : ψ.1 r = 1 := by
      rw [pullbackCharacter_apply]
      have e : (⟨pr r, r.2⟩ : V) = 1 := Subtype.ext hr
      rw [e, map_one]
    rw [this, Units.val_one]
  · intro χ₁ _ χ₂ _ h
    apply pullbackCharacter_inj p pr hpr hsurj V n
    refine Subtype.ext (MonoidHom.ext fun v => Units.ext ?_)
    set ψ₁ := pullbackCharacter p pr hpr V χ₁
    set ψ₂ := pullbackCharacter p pr hpr V χ₂
    rw [char_eq_prod_pow_basisExponentHom p hF n ψ₁.1 ψ₁.2.1 ψ₁.2.2 v, char_eq_prod_pow_basisExponentHom p hF n ψ₂.1 ψ₂.2.1 ψ₂.2.2 v]
    exact Finset.prod_congr rfl fun j _ => by rw [congrFun h j]
  · intro ζ hζ
    obtain ⟨hζD, hζK⟩ := (hS ζ).1 hζ
    have hζ' : ∀ j, ζ j ^ (p ^ n) = 1 := fun j =>
      (mem_nthRootsFinset hN 1).1 (Fintype.mem_piFinset.1 hζD j)
    obtain ⟨ψ, hψ⟩ := char_exists p hF n ζ hζ'
    have hk : ∀ r : V.comap pr, pr r = 1 → ψ.1 r = 1 := by
      intro r hr
      apply Units.ext
      rw [char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 r, Units.val_one]
      simp only [hψ]
      exact hζK r hr
    obtain ⟨χ, hχ⟩ := exists_pullbackCharacter_eq p pr hpr hsurj V hV ψ hk
    refine ⟨χ, Finset.mem_univ _, funext fun k => ?_⟩
    show ((pullbackCharacter p pr hpr V χ).1 (gt k) : ℂ_[p]) = ζ k
    rw [hχ]
    exact hψ k

end
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingRational

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Function ProPGrothendieck.AbsoluteGenusZero.N Submodule

section
variable {p : ℕ} [Fact p.Prime] {G E X : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  [AddCommGroup X] [Module ℚ_[p] X] {C : Cy p G E} {ρ : G →* End ℚ_[p] X} {U W : Submodule ℚ_[p] X}
  {L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)} {S : Set G} {d : G} {N n : ℕ}

variable (L) in
def restrictLattice (le : W ≤ U) : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E) :=
  L.map ((LinearMap.lcomp ℚ_[p] E (inclusion le)).restrictScalars (RationalSubfieldOfPadics p))

theorem IsLattice.independent_restrict (h : IsLattice C ρ L) (hd : d ∈ C.I) (deck : C.t d = 1)
    (finite : IsOfFinOrder (ρ d)) (hN : N ≠ 0) (le : cyclotomicPart (ρ d) N ≤ U) :
    IndependenceExtendsToPadics (restrictLattice L le) := by
  obtain ⟨D, hD, keeps⟩ := h.inertia d hd
  rw [period_inv_eq_one hd deck] at keeps
  obtain ⟨P, into, fixes⟩ := exists_projector finite hN
  let e := (ratEval (ρ d) P ∘ₗ U.subtype).codRestrict _ fun v => into v
  have surjective : Surjective e := fun v => ⟨inclusion le v, Subtype.ext (fixes v v.2)⟩
  have comp : inclusion le ∘ₗ e = ratEval D P :=
    LinearMap.ext fun v => Subtype.ext (map_ratEval U.subtype hD P v).symm
  refine fun m x hx independent => .of_comp (LinearMap.lcomp ℚ_[p] E e) <|
    h.independent m _ (fun i => ?_) <|
      independent.map' ((LinearMap.lcomp ℚ_[p] E e).restrictScalars (RationalSubfieldOfPadics p)) <|
        LinearMap.ker_eq_bot.2 fun _ _ => (LinearMap.cancel_right surjective).1
  obtain ⟨j, hj, eq : j ∘ₗ inclusion le = x i⟩ := hx i
  change x i ∘ₗ e ∈ L
  rw [← eq, LinearMap.comp_assoc, comp]
  exact comp_ratEval_mem L keeps P hj

theorem IsLattice.isSource [FiniteDimensional ℚ_[p] X] (h : IsLattice C ρ L) (hS : S ⊆ C.I)
    (hd : d ∈ S) (deck : C.t d = 1) (commute : ∀ γ, Commute (ρ γ) (ρ d))
    (irreducible : Irreducible (Polynomial.cyclotomic N ℚ_[p]))
    (rank : finrank ℚ_[p] (cyclotomicPart (ρ d) N) ≤ n * N.totient) {j : U →ₗ[ℚ_[p]] E} (hj : j ∈ L)
    (apart : ToldApart S d N n fun δ => δ ∈ C.I → ∀ v v' : U, v'.1 = ρ δ v → j v' = C.t δ (j v))
    (le : W ≤ U) (part : W ≤ cyclotomicPart (ρ d) N) {v : U} (hv : v.1 ∈ W) (ne : j v ≠ 0)
    (g : G → End ℚ_[p] W) (hg : ∀ γ, γ ∈ C.H ∨ γ ∈ C.I → ∀ v, (g γ v).1 = ρ γ v) :
    IsSource C g (restrictLattice L le) S d N n where
  bijective σ hσ := by
    have : Injective (g σ) := fun v w e => Subtype.ext <|
      ((End.isUnit_iff _).1 ((Group.isUnit σ).map ρ)).1 <| by
        rw [← hg σ (.inl hσ), e, hg σ (.inl hσ)]
    exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩
  one := by ext; simp [hg 1 (.inr C.I.one_mem)]
  mul σ hσ σ' hσ' := by ext; simp [hg _ (.inr hσ), hg _ (.inr hσ'), hg _ (.inr (mul_mem hσ hσ'))]
  subset := hS
  mem := hd
  deck := deck
  irreducible := irreducible
  root := LinearMap.ext fun v =>
    Subtype.ext ((map_aeval W.subtype (hg d (.inr (hS hd))) _ v).trans (part v.2))
  commute σ hσ := by
    ext v
    simpa [hg _ (.inr hσ), hg _ (.inr (hS hd))] using LinearMap.congr_fun (commute σ).eq v
  finrank_le := (finrank_mono part).trans rank
  equivariant := by
    rintro _ ⟨x, hx, rfl⟩ σ hσ
    obtain ⟨f, hf, acts⟩ := h.equivariant σ hσ
    ext v
    exact (congrArg x (Subtype.ext ((hg σ (.inl hσ) v).trans (hf (inclusion le v)).symm))).trans
      (LinearMap.congr_fun (acts x hx) (inclusion le v))
  stable := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i => ⟨_, h.quaternion x hx i, rfl⟩, fun σ hσ => ?_⟩
    obtain ⟨f, hf, keeps⟩ := h.inertia σ (hS hσ)
    exact ⟨_, keeps x hx, LinearMap.ext fun v => congrArg (C.t σ⁻¹ ∘ x)
      (Subtype.ext ((hf (inclusion le v)).trans (hg σ (.inr (hS hσ)) v).symm))⟩
  tails := by
    obtain ⟨γ, apart⟩ := apart
    refine ⟨j ∘ₗ inclusion le, ⟨j, hj, rfl⟩, fun e => ne (LinearMap.congr_fun e ⟨v, hv⟩), γ,
      fun i k hik => ?_⟩
    obtain ⟨σ, hσ, a, ha, acts⟩ := apart i k hik
    exact ⟨σ, hσ, a, ha, fun s hδ => LinearMap.ext fun w => acts s hδ _ _ (hg _ (.inr hδ) w)⟩

theorem IsLattice.map_mem_domain (h : IsLattice C ρ L) {γ : G} (hγ : γ ∈ C.H ∨ γ ∈ C.I) {v : X}
    (hv : v ∈ U) : ρ γ v ∈ U := by
  obtain ⟨f, hf, -⟩ | ⟨f, hf, -⟩ := hγ.imp (h.equivariant γ) (h.inertia γ)
  all_goals exact hf ⟨v, hv⟩ ▸ (f ⟨v, hv⟩).2

end

theorem dimensionCount : DimensionCount := by
  rintro p _ G E X _ _ _ _ _ _ C ρ U _ L g S d N n h hS hd deck finite commute irreducible rfl hg rank
    j hj ⟨v, hv, ne⟩ apart
  have le : cyclotomicPart (ρ d) N ≤ U := by
    have (γ) (hγ : γ ∈ C.H ∨ γ ∈ C.I) :
        ∃ f : End ℚ_[p] ↥(U ⊓ cyclotomicPart (ρ d) N), ∀ v, (f v).1 = ρ γ v :=
      ⟨(ρ γ).restrict fun v hv => ⟨h.map_mem_domain hγ hv.1,
        map_mem_cyclotomicPart _ (LinearMap.congr_fun (commute γ).eq) hv.2⟩, fun _ => rfl⟩
    choose! f hf using this
    have source := h.isSource hS hd deck commute irreducible rank hj apart inf_le_left inf_le_right
      ⟨v.2, hv⟩ ne f hf
    exact inf_eq_right.1 (eq_of_le_of_finrank_le inf_le_right (rank.trans source.spans.1.ge))
  have source :=
    h.isSource hS hd deck commute irreducible rank hj apart le le_rfl hv ne g fun γ _ => hg γ
  obtain ⟨eq, spans, simple, x, hx, independent⟩ := source.spans
  have full : C.AttainsHomBound g := ⟨source.bijective, x, fun i => source.equivariant (hx i), independent⟩
  choose y hy restricts using hx
  obtain rfl := funext restricts
  exact ⟨le, eq, ⟨fun i => ⟨y i, hy i⟩, independent⟩, full, simple.isSimple full,
    simple.hasRationalMaps spans
      (h.independent_restrict (hS hd) deck finite (ne_zero_of_irreducible_cyclotomic irreducible) le)
      source.stable source.one⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting

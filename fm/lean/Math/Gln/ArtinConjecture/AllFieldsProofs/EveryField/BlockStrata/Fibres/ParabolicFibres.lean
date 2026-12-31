import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.FrameLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function Set ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Ind

section fibres
variable {p : ℕ} [Fact p.Prime] {R G P Q Γ I : Type} [CommRing R] [Algebra ℤ_[p] R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [SigmaCompactSpace P]
  {H : Subgroup G} [IsClosed (H : Set G)] [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
  {W : Type} [AddCommGroup W] [Module R W]
  [Group Γ] [MulAction Γ I] {ι : Γ →* G} {U : ℕ → Subgroup G} {Z₀ Z : Set (G ⧸ H)} {𝒮 : Submodule R (G → W)}

variable {χ : H →* Rˣ} {ν : P →* G} {lev : P →* P} {n : AddChar Q P} {pr : P → Q} {Λ : AddSubgroup Q} {a : G} {κ : Γ →* P}

theorem IsPar.fibres' (B : IsPar χ ν lev n pr Λ) (F : FrameW χ U Z₀ Z 𝒮) [T2Space Q] [LocallyCompactSpace Q]
    [SecondCountableTopology Q] (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (s₀ : Stable Z₀ ι) (s : Stable Z ι)
    (conj : ∀ γ, ι γ = a * ν (κ γ) * a⁻¹) (l : IsLocallyClosed (Set.range fun x => (↑(a * ν x) : G ⧸ H)))
    (le : Z \ Z₀ ⊆ Set.range fun x => (↑(a * ν x) : G ⧸ H)) (dense : ∀ x, x ∈ closure (Set.range κ) ↔ lev x = 1) :
    (∀ x : P, DenseRange (fun γ => pr (x⁻¹ * κ γ * x)) ∧ (∀ γ γ', pr (x⁻¹ * κ (γ * γ') * x) = pr (x⁻¹ * κ γ * x) + pr (x⁻¹ * κ γ' * x)) ∧
      (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).IsMap (fib R I Λ (fun γ => pr (x⁻¹ * κ γ * x)) W) id id fun f q => f (a * ν x * ν (n q))) ∧
    ∀ c, (∀ x : P, ∃ y, DifferentialGrading.d y = (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).map (fib R I Λ (fun γ => pr (x⁻¹ * κ γ * x)) W) id
      (fun f q => f (a * ν x * ν (n q))) c) → ∃ y, DifferentialGrading.d y = c := by
  have v := FibA.valid F free s₀ s
  have one (γ) : lev (κ γ) = 1 := (dense _).1 (subset_closure ⟨γ, rfl⟩)
  have cl (x q) : n q ∈ closure (range fun γ => x⁻¹ * κ γ * x) := by
    simpa [mul_assoc] using map_mem_closure (f := (x⁻¹ * · * x)) (t := range fun γ => x⁻¹ * κ γ * x) (by fun_prop)
      ((dense (x * n q * x⁻¹)).2 (by simp [B.lev_n])) (forall_mem_range.2 fun γ => ⟨γ, rfl⟩)
  have mul (x γ δ) : pr (x⁻¹ * κ (γ * δ) * x) = pr (x⁻¹ * κ γ * x) + pr (x⁻¹ * κ δ * x) := by
    rw [← B.projMul] <;> simp [one, mul_assoc]
  have de (x) : DenseRange fun γ => pr (x⁻¹ * κ γ * x) :=
    fun q => B.proj_section_eq q ▸ map_mem_closure B.cpr (cl x q) (forall_mem_range.2 fun γ => ⟨γ, rfl⟩)
  have st {Z : Set (G ⧸ H)} (c : IsClosed Z) (s : Stable Z ι) (x q) (m : ↑(a * ν x) ∈ Z) : ↑(a * ν x * ν (n q)) ∈ Z :=
    (c.preimage (QuotientGroup.continuous_mk.comp (B.cν.const_mul (a * ν x)))).closure_subset_iff.2
      (forall_mem_range.2 fun γ => (s γ _).1 (by simpa [conj, mul_assoc] using m)) (cl x q)
  replace st {Z : Set (G ⧸ H)} (c : IsClosed Z) (s : Stable Z ι) (x q) : ↑(a * ν x * ν (n q)) ∈ Z ↔ ↑(a * ν x) ∈ Z :=
    ⟨by simpa [mul_assoc, n.map_neg_eq_inv] using st c s (x * n q) (-q), st c s x q⟩
  replace st (x q) : ↑(a * ν x * ν (n q)) ∈ Z \ Z₀ ↔ ↑(a * ν x) ∈ Z \ Z₀ := (st F.cl s x q).and (st F.cl₀ s₀ x q).not
  obtain ⟨ρ, cρ, hρ, fb⟩ := B.exists_base l
  replace cρ := cρ.mono le
  have mem (q) : ν (n q) ∈ H ↔ q ∈ Λ := by rw [B.mem _ (B.lev_n q), B.proj_section_eq]
  have res {x} (m : ↑(a * ν x) ∈ Z \ Z₀) (φ) :
      (∃ f ∈ vanishingSectionsValued R Z₀ Z 𝒮, (fun q => f (a * ν x * ν (n q))) = φ) ↔ φ ∈ fibSub R Λ W := by
    obtain ⟨C, c, e⟩ := continuousOn_iff_isClosed.1 cρ {ρ ↑(a * ν x)} isClosed_singleton
    rw [mem_fibSub]
    simp only [← mem]
    refine (FibA.restrict F (ν.compAddChar n) (B.cν.comp B.cn) (by convert B.compact; exact Set.ext mem)
      (fun q => B.triv _ (B.lev_n q)) (a * ν x) c (.trans ?_ e) φ).trans
      (and_congr_right fun _ => ⟨fun h l hl q => h q l hl, fun h q l hl => h l hl q⟩)
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨?_, (st x q).2 m⟩) fun o k => ?_
    · simpa [B.lev_n, mul_assoc, hρ x] using hρ (x * n q)
    · obtain ⟨y, rfl⟩ := le k.2; exact fb x y k.1
  have m (x) : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).IsMap (fib R I Λ (fun γ => pr (x⁻¹ * κ γ * x)) W) id id fun f q => f (a * ν x * ν (n q)) := by
    refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun γ _ _ f m => funext fun z => ?_, fun _ _ f m => ?_,
      fun _ _ f _ (z : f = 0) => z ▸ rfl⟩
    · obtain ⟨k, t, r⟩ := B.red (x := (x⁻¹ * κ γ * x)⁻¹ * n z) (by simp [one, B.lev_n]) (a * ν x)
      apply_fun f at r
      rw [FibA.eqv F m, t, one_smul, B.projMul _ _ (by simp [one]) (B.lev_n _), B.pr_inv (by simp [one]), B.proj_section_eq, neg_add_eq_sub] at r
      exact .trans (by simp [csW, conj, mul_assoc]) r
    show _ ∈ fibSub R Λ W
    by_cases k : ↑(a * ν x) ∈ Z \ Z₀
    · exact (res k _).1 ⟨f, m, rfl⟩
    obtain ⟨C, le, -, h⟩ := FibA.supp F m
    have (q : Q) : f (a * ν x * ν (n q)) = 0 := by_contra fun z => k ((st x q).1 (le ((h _).2 z)))
    simp only [this]; exact zero_mem _
  refine ⟨fun x => ⟨de x, mul x, m x⟩, fun c h => FibA.bounds F v cρ (fun γ b k => ?_) c fun o k => ?_⟩
  · obtain ⟨x, e⟩ := le k
    show ρ (ι γ • (b : G ⧸ H)) = _
    simpa [← e, conj, mul_assoc, one, hρ x] using hρ (κ γ * x)
  obtain ⟨x, rfl⟩ := le k
  have w := FibA.valid_fib (R := R) (I := I) (M := W) (τ := fun γ => pr (x⁻¹ * κ γ * x)) Λ free (mul x)
  obtain ⟨y', e⟩ := h x
  obtain ⟨y, rfl⟩ := FibA.surj (m x) (fun _ _ φ t => (res k φ).2 t) y'
  refine ⟨y, Submodule.span_mono ?_ (((m x).ker v w).le (LinearMap.sub_mem_ker_iff.2 (e.symm.trans (((m x).isHom v w).comm y))))⟩
  refine fun _ ⟨s, f, m, z, e⟩ => ⟨s, f, m, fun b k r => ?_, e⟩
  obtain ⟨y, e⟩ := le k
  obtain ⟨q, h⟩ := fb x y ((congrArg ρ e).trans r)
  obtain ⟨C, -, -, c⟩ := FibA.supp F m
  exact by_contra fun ne => (c _).1 (mem_of_eq_of_mem (h.trans e) ((c b).2 ne)) (congrFun z q)

end fibres
end ArtinAllFieldsProofs.StrataBlockAnnihilation

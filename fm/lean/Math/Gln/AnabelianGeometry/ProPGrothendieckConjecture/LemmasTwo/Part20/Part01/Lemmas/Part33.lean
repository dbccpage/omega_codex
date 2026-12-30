import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part32

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero.N

section
variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  (C : Cy p G E) {X : Type} [AddCommGroup X] [Module ℚ_[p] X] (g : G → End ℚ_[p] X)

theorem t4_cnt (δ : End ℚ_[p] X) (m r : ℕ) (hΦ : aeval δ (cyclotomic (p ^ (m + 1)) ℤ) = 0)
    (L : Fin r → Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) (hI : iSupIndep L) (hd : IndependenceExtendsToPadics (⨆ i, L i))
    (hL : ∀ i, L i ≠ ⊥ ∧ ∀ j ∈ L i, j ∘ₗ δ ∈ L i ∧ ∀ k, C.q k ∘ₗ j ∈ L i) :
    ∃ f : Fin (r * (2 * (p ^ m * (p - 1)))) → X →ₗ[ℚ_[p]] E,
      LinearIndependent ℚ_[p] f ∧ ∀ x, ∃ i, f x ∈ L i := by
  have htot : (p ^ (m + 1)).totient = p ^ m * (p - 1) := Nat.totient_prime_pow_succ Fact.out m
  have key : ∀ i, ∃ f : Fin (2 * (p ^ m * (p - 1))) → X →ₗ[ℚ_[p]] E,
      LinearIndependent ℚ_[p] f ∧ ∀ x, f x ∈ L i := by
    intro i
    obtain ⟨j, hj, hj0⟩ := (Submodule.ne_bot_iff _).1 (hL i).1
    rw [← htot]
    exact t4_rank (p ^ (m + 1)) (s1_irr p m) (LinearMap.lcomp ℚ_[p] E δ) (by
        ext x : 1
        rw [aeval_lcomp_apply, ← map_cyclotomic _ (algebraMap ℤ ℚ_[p]), aeval_map_algebraMap, hΦ]
        simp)
      (fun k => LinearMap.llcomp ℚ_[p] X E E (C.q k))
      (fun k x y e => LinearMap.ext fun z =>
        ((End.isUnit_iff _).1 (C.anticommutingUnits.1 k).1).1 (LinearMap.congr_fun e z))
      (by ext x y; exact LinearMap.congr_fun C.anticommutingUnits.2 (x y))
      (fun k => by ext x y; rfl) j hj0 (L i) hj (fun x hx => ((hL i).2 x hx).1)
      (fun k x hx => ((hL i).2 x hx).2 k)
  choose f hf hfL using key
  have hQ : ∀ i, LinearIndependent (RationalSubfieldOfPadics p) (f i) := fun i => (hf i).restrict_scalars' (RationalSubfieldOfPadics p)
  have hsp : ∀ i, Submodule.span (RationalSubfieldOfPadics p) (Set.range (f i)) ≤ L i := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hfL i x)
  have hS := linearIndependent_iUnion_finite hQ (fun i t _ hit =>
    (hI i).mono (hsp i) (iSup₂_le fun i' hi' =>
      (hsp i').trans (le_iSup₂_of_le i' (show i' ≠ i from fun e => hit (e ▸ hi')) le_rfl)))
  let e : Fin (r * (2 * (p ^ m * (p - 1)))) ≃ Σ _ : Fin r, Fin (2 * (p ^ m * (p - 1))) :=
    finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  exact ⟨_, hd _ _ (fun x => Submodule.mem_iSup_of_mem (e x).1 (hfL _ _)) (hS.comp e e.injective),
    fun x => ⟨(e x).1, hfL _ _⟩⟩

theorem t4_sq [FiniteDimensional ℚ_[p] X] (hb : ∀ σ ∈ C.H, Bijective (g σ)) (δ : End ℚ_[p] X)
    (m r : ℕ) (hΦ : aeval δ (cyclotomic (p ^ (m + 1)) ℤ) = 0)
    (L : Fin r → Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) (hI : iSupIndep L) (hd : IndependenceExtendsToPadics (⨆ i, L i))
    (hL : ∀ i, L i ≠ ⊥ ∧ ∀ j ∈ L i, j ∈ C.EquivariantMaps₂ g ∧ j ∘ₗ δ ∈ L i ∧ ∀ k, C.q k ∘ₗ j ∈ L i) :
    r * (p ^ m * (p - 1)) ≤ finrank ℚ_[p] X ∧ (finrank ℚ_[p] X ≤ r * (p ^ m * (p - 1)) →
      finrank ℚ_[p] X = r * (p ^ m * (p - 1)) ∧
      (Submodule.span ℚ_[p] ((⨆ i, L i : Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) : Set (X →ₗ[ℚ_[p]] E)) :
        Set (X →ₗ[ℚ_[p]] E)) = C.EquivariantMaps₂ g ∧
      finrank ℚ_[p] (Submodule.span ℚ_[p]
        ((⨆ i, L i : Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) : Set (X →ₗ[ℚ_[p]] E))) =
          2 * finrank ℚ_[p] X) := by
  obtain ⟨f, hli, hf⟩ := t4_cnt C δ m r hΦ L hI hd fun i =>
    ⟨(hL i).1, fun j hj => ((hL i).2 j hj).2⟩
  have hfE : ∀ x, f x ∈ C.EquivariantMaps₂ g := fun x => by
    obtain ⟨i, hi⟩ := hf x
    exact ((hL i).2 _ hi).1
  have h1 := C.rb X g _ f (fun σ hσ => ⟨hb σ hσ, fun x => hfE x σ hσ⟩) hli
  have h2 : r * (2 * (p ^ m * (p - 1))) = 2 * (r * (p ^ m * (p - 1))) := by ring
  refine ⟨by omega, fun hr => ?_⟩
  obtain ⟨fW, hW⟩ := s1_bound C g hb
  have hle : Submodule.span ℚ_[p]
      ((⨆ i, L i : Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) : Set (X →ₗ[ℚ_[p]] E)) ≤ equivariantMapSubmodule C g := by
    refine Submodule.span_le.2 ?_
    have : (⨆ i, L i) ≤ (equivariantMapSubmodule C g).restrictScalars (RationalSubfieldOfPadics p) :=
      iSup_le fun i x hx => ((hL i).2 x hx).1
    exact this
  have fS := Submodule.finiteDimensional_of_le hle
  have h3 : Submodule.span ℚ_[p] (Set.range f) ≤ Submodule.span ℚ_[p]
      ((⨆ i, L i : Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) : Set (X →ₗ[ℚ_[p]] E)) :=
    Submodule.span_mono (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := hf x
      exact Submodule.mem_iSup_of_mem i hi)
  have h4 := Submodule.finrank_mono h3
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h4
  have h5 := Submodule.finrank_mono hle
  have h6 := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨by omega, by rw [h6]; rfl, by omega⟩

theorem span_iSup_eq_equivariant_and_finrank [FiniteDimensional ℚ_[p] X] (hb : ∀ σ ∈ C.H, Bijective (g σ)) (δ : End ℚ_[p] X)
    (m r : ℕ) (hΦ : aeval δ (cyclotomic (p ^ (m + 1)) ℤ) = 0)
    (L : Fin r → Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) (hr : finrank ℚ_[p] X ≤ r * (p ^ m * (p - 1)))
    (hI : iSupIndep L) (hd : IndependenceExtendsToPadics (⨆ i, L i))
    (hL : ∀ i, L i ≠ ⊥ ∧ ∀ j ∈ L i, j ∈ C.EquivariantMaps₂ g ∧ j ∘ₗ δ ∈ L i ∧ ∀ k, C.q k ∘ₗ j ∈ L i) :
    finrank ℚ_[p] X = r * (p ^ m * (p - 1)) ∧
      (Submodule.span ℚ_[p] ((⨆ i, L i : Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) : Set (X →ₗ[ℚ_[p]] E)) :
        Set (X →ₗ[ℚ_[p]] E)) = C.EquivariantMaps₂ g ∧
      finrank ℚ_[p] (Submodule.span ℚ_[p]
        ((⨆ i, L i : Submodule (RationalSubfieldOfPadics p) (X →ₗ[ℚ_[p]] E)) : Set (X →ₗ[ℚ_[p]] E))) =
          2 * finrank ℚ_[p] X :=
  (t4_sq C g hb δ m r hΦ L hI hd hL).2 hr
end

section
variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  (C : Cy p G E) {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → Type) [∀ a, AddCommGroup (V a)]
  [∀ a, Module ℚ_[p] (V a)] (ρ : ∀ a, G → End ℚ_[p] (V a))

def t4P (σ : G) : End ℚ_[p] (∀ a, V a) := LinearMap.pi fun a => ρ a σ ∘ₗ LinearMap.proj a

omit [Fintype ι] [DecidableEq ι] [Group G] in
theorem piRepresentation_apply (σ : G) (w : ∀ a, V a) (a : ι) : t4P V ρ σ w a = ρ a σ (w a) := rfl

theorem t4_prod [∀ a, FiniteDimensional ℚ_[p] (V a)] (hb : ∀ a, ∀ σ ∈ C.H, Bijective (ρ a σ))
    (hF : ∀ a, 2 * finrank ℚ_[p] (V a) ≤ finrank ℚ_[p] (equivariantMapSubmodule C (ρ a))) :
    (∀ σ ∈ C.H, Bijective (t4P V ρ σ)) ∧
      2 * finrank ℚ_[p] (∀ a, V a) ≤ finrank ℚ_[p] (equivariantMapSubmodule C (t4P V ρ)) ∧
      ∀ j ∈ equivariantMapSubmodule C (t4P V ρ), ∀ a, j ∘ₗ LinearMap.single ℚ_[p] V a ∈ equivariantMapSubmodule C (ρ a) := by
  have hbW : ∀ σ ∈ C.H, Bijective (t4P V ρ σ) := fun σ hσ =>
    ⟨fun x y e => funext fun a => (hb a σ hσ).1 (congrFun e a), fun y =>
      ⟨fun a => ((hb a σ hσ).2 (y a)).choose, funext fun a => ((hb a σ hσ).2 (y a)).choose_spec⟩⟩
  have fa : ∀ a, FiniteDimensional ℚ_[p] (equivariantMapSubmodule C (ρ a)) := fun a => (s1_bound C (ρ a) (hb a)).1
  obtain ⟨fW, -⟩ := s1_bound C (t4P V ρ) hbW
  refine ⟨hbW, ?_, fun j hj a σ hσ => ?_⟩
  · let Φ : (∀ a, equivariantMapSubmodule C (ρ a)) →ₗ[ℚ_[p]] ((∀ a, V a) →ₗ[ℚ_[p]] E) :=
      ∑ a, LinearMap.lcomp ℚ_[p] E (LinearMap.proj a) ∘ₗ (equivariantMapSubmodule C (ρ a)).subtype ∘ₗ LinearMap.proj a
    have hΦ : ∀ x w, Φ x w = ∑ a, (x a).1 (w a) := fun x w => by simp [Φ]
    have hinj : Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      ext a v
      have := LinearMap.congr_fun hx (Pi.single a v)
      rw [hΦ, Finset.sum_eq_single a (fun b _ hba => by rw [Pi.single_eq_of_ne hba, map_zero])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same] at this
      simpa using this
    have hle : LinearMap.range Φ ≤ equivariantMapSubmodule C (t4P V ρ) := by
      rintro _ ⟨x, rfl⟩ σ hσ
      refine LinearMap.ext fun w => ?_
      change Φ x (t4P V ρ σ w) = C.t σ (Φ x w)
      simp only [hΦ, piRepresentation_apply, map_sum]
      exact Finset.sum_congr rfl fun a _ => LinearMap.congr_fun ((x a).2 σ hσ) (w a)
    have h1 := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype] at h1
    rw [Module.finrank_pi_fintype, Finset.mul_sum]
    exact (Finset.sum_le_sum fun a _ => hF a).trans h1
  · ext v
    have h1 := LinearMap.congr_fun (hj σ hσ) (Pi.single a v)
    have h2 : t4P V ρ σ (Pi.single a v) = Pi.single a (ρ a σ v) := by
      funext b
      rw [piRepresentation_apply]
      by_cases hba : b = a
      · subst hba; simp
      · rw [Pi.single_eq_of_ne hba, Pi.single_eq_of_ne hba, map_zero]
    simp only [LinearMap.comp_apply, h2] at h1
    simpa using h1
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace

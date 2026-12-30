import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.EtaPart
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.AdjointAtLevels

set_option autoImplicit false

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter
noncomputable section
namespace ArtinGaloisProofs.LevelCocycleSignTwist


variable {δ s : Qb} {F : Fld}

theorem mem_ultraGal_iff {g : ℕ → G} : g ∈ EventuallyGaloisSequences F ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), g n ∈ Gal F := Iff.rfl

theorem eventually_chi_eq_ultralimitSign (δ : Qb) (g : ℕ → G) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), chi δ (g n) = ultralimitQuadraticCharacter δ g := by
  unfold ultralimitQuadraticCharacter
  split_ifs with h
  · filter_upwards [h] with n hn
    simp [chi, hn]
  · filter_upwards [Ultrafilter.eventually_not.2 h] with n hn
    simp [chi, hn]

theorem ultralimitSign_mul (ok : Ok δ s F) (g h : ℕ → G) : ultralimitQuadraticCharacter δ (g * h) = ultralimitQuadraticCharacter δ g * ultralimitQuadraticCharacter δ h := by
  obtain ⟨n, h1, h2, h3⟩ := ((eventually_chi_eq_ultralimitSign δ (g * h)).and ((eventually_chi_eq_ultralimitSign δ g).and (eventually_chi_eq_ultralimitSign δ h))).exists
  rw [← h1, ← h2, ← h3, Pi.mul_apply, ArtinGaloisProofs.ObstructionCocycle.chi_mul ok]

theorem lev_sup' {S : Ideal Zb → Prop} {N₁ N₂ : Fld} (h₁ : Lev F S N₁) (h₂ : Lev F S N₂) : Lev F S (N₁ ⊔ N₂) :=
  ArtinGaloisProofs.AdjointSelmerVanishing.lev_sup h₁ h₂

theorem twistedHom_mul_of_map_eq_one {n : ℕ} {A : Type} [CommRing A] {ρ : Rep n A} (hρ : IsTwistedGroupHom (chi δ) (Gal F) ρ) {g u : G} (hg : g ∈ Gal F)
    (hu : u ∈ Gal F) (h1 : ρ u = 1) : ρ (g * u) = ρ g := by
  rw [hρ g hg u hu, h1, ArtinGaloisProofs.ObstructionCocycle.th_one, mul_one]

section los
variable {T Xf : Type} [AddCommGroup Xf]

def lev (key : (ℕ → G) → T) (V : (ℕ → G) → Xf) (F : Fld) (keyN : ℕ → G → T) (n : ℕ) (c : G) : Xf :=
  if c ∈ Gal F then
    (if h : ∃ g, g ∈ EventuallyGaloisSequences F ∧ key g = keyN n c then V h.choose else 0)
  else 0

variable {key : (ℕ → G) → T} {V : (ℕ → G) → Xf} {keyN : ℕ → G → T}

theorem lev_ev (hkey : ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), keyN n (g n) = key g)
    (hV : ∀ g ∈ EventuallyGaloisSequences F, ∀ h ∈ EventuallyGaloisSequences F, key g = key h → V g = V h) {g : ℕ → G} (hg : g ∈ EventuallyGaloisSequences F) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), lev key V F keyN n (g n) = V g := by
  filter_upwards [hkey g hg, mem_ultraGal_iff.1 hg] with n hn hn'
  have h : ∃ g', g' ∈ EventuallyGaloisSequences F ∧ key g' = keyN n (g n) := ⟨g, hg, hn.symm⟩
  rw [lev, if_pos hn', dif_pos h]
  exact hV _ h.choose_spec.1 g hg (h.choose_spec.2.trans hn)

theorem lev_z1 (hkey : ∀ g ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), keyN n (g n) = key g)
    (hV : ∀ g ∈ EventuallyGaloisSequences F, ∀ h ∈ EventuallyGaloisSequences F, key g = key h → V g = V h) (a : G → Xf → Xf)
    (hc : ∀ g ∈ EventuallyGaloisSequences F, ∀ h ∈ EventuallyGaloisSequences F, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), V (g * h) = V g + a (g n) (V h)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), Z1 (Gal F) a (lev key V F keyN n) := by
  by_contra hcon
  have hbad := Ultrafilter.eventually_not.2 hcon
  have hch : ∀ n, ∃ g h, g ∈ Gal F ∧ h ∈ Gal F ∧ (¬ Z1 (Gal F) a (lev key V F keyN n) →
      lev key V F keyN n (g * h) ≠ lev key V F keyN n g + a g (lev key V F keyN n h)) := by
    intro n
    by_cases hz : Z1 (Gal F) a (lev key V F keyN n)
    · exact ⟨1, 1, one_mem _, one_mem _, fun e => absurd hz e⟩
    · obtain ⟨g, hg, h, hh, e⟩ : ∃ g ∈ Gal F, ∃ h ∈ Gal F,
          lev key V F keyN n (g * h) ≠ lev key V F keyN n g + a g (lev key V F keyN n h) := by
        unfold Z1 at hz
        push Not at hz
        exact hz
      exact ⟨g, h, hg, hh, fun _ => e⟩
  choose g h hg hh he using hch
  have gU : g ∈ EventuallyGaloisSequences F := mem_ultraGal_iff.2 (Eventually.of_forall hg)
  have hU : h ∈ EventuallyGaloisSequences F := mem_ultraGal_iff.2 (Eventually.of_forall hh)
  obtain ⟨n, hn, e1, e2, e3, e4⟩ := (hbad.and ((lev_ev hkey hV (mul_mem gU hU)).and
    ((lev_ev hkey hV gU).and ((lev_ev hkey hV hU).and (hc g gU h hU))))).exists
  refine he n hn ?_
  rw [Pi.mul_apply] at e1
  rw [e1, e2, e3, e4]

end los

section level
variable {p : ℕ} [Fact p.Prime]

theorem lift_level {R : Type} [CommRing R] [IsLocalRing R] (j : ℕ) {S : Ideal Zb → Prop}
    {σ : Rep p (R ⧸ Ring.jacobson R ^ (j + 1))} (ok : Ok δ s F) (hl : IsLift δ s F σ) (hu : UnrOff δ F S σ) :
    ∃ N : Fld, Lev F S N ∧ ∀ u : G, u ∈ Gal N → u ∈ Gal F ∧ u δ = δ ∧ σ u = 1 := by
  obtain ⟨U, hU, h⟩ := hl.cont (j + 1)
  have hj : Ring.jacobson (R ⧸ Ring.jacobson R ^ (j + 1)) ^ (j + 1) = ⊥ := by
    rw [← Ring.map_jacobson_of_ker_le (f := Ideal.Quotient.mk (Ring.jacobson R ^ (j + 1)))
      (by rw [Ideal.mk_ker]; exact Ideal.pow_le_self (by omega)), ← Ideal.map_eq_submodule_map, ← Ideal.map_pow, Ideal.map_quotient_self]
  obtain ⟨N, hN, hN'⟩ := ArtinGaloisProofs.ObstructionCocycle.level ok S hl.hom hu (RingHom.id _) ⟨U, hU, fun g g1 g2 => by
    apply Units.ext
    ext a b
    have := h g g1 g2 a b
    rw [hj, Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
    simpa using this⟩
  refine ⟨N, hN, fun u hu' => ⟨(hN' u hu').1, (hN' u hu').2.1, ?_⟩⟩
  have := (hN' u hu').2.2
  apply Units.ext
  ext a b
  simpa using congrArg (fun x : GL (Fin p) _ => x.val a b) this

end level

end ArtinGaloisProofs.LevelCocycleSignTwist

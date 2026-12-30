import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.Exponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem hom_one {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem hom_pow {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) {g : G} (hg : g ∈ H)
    (a : ℕ) : f (g ^ a) = f g ^ a := by
  induction a with
  | zero => simp [hom_one h]
  | succ a ih => rw [pow_succ, h _ (pow_mem hg a) _ hg, ih, pow_succ]

variable {F : Fld} {P : Ideal Zb} {φ : G}

theorem xi_uniq (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hφ : IsFrob F P φ) {d : ℕ}
    (ξ ξ' : G → Multiplicative (ZMod d)) (h1 : IsHom (loc F P) ξ) (h1' : IsHom (loc F P) ξ')
    (s : LocalLiftingRing.Sm (loc F P) ξ) (s' : LocalLiftingRing.Sm (loc F P) ξ') (f : ξ φ = ξ' φ)
    (i : ∀ σ ∈ Ine P ⊓ Gal F, ξ σ = 1) (i' : ∀ σ ∈ Ine P ⊓ Gal F, ξ' σ = 1) :
    ∀ g ∈ loc F P, ξ g = ξ' g := fun g hg => by
  obtain ⟨N, hN, hs⟩ := s
  obtain ⟨N', hN', hs'⟩ := s'
  have := AutomorphyLiftingStatement.fd_sup hN hN'
  obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hF hP hφ (N ⊔ N') this g hg
  have hφl := LocalLiftingRing.B.frob_loc hF hP hφ
  have hσl := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ
  have uN : u ∈ Gal N := CharactersWithLocalConditions.Gal_anti le_sup_left huN
  have uN' : u ∈ Gal N' := CharactersWithLocalConditions.Gal_anti le_sup_right huN
  rw [h1 _ (mul_mem hσl (pow_mem hφl a)) _ hu, h1 _ hσl _ (pow_mem hφl a), hom_pow h1 hφl,
    h1' _ (mul_mem hσl (pow_mem hφl a)) _ hu, h1' _ hσl _ (pow_mem hφl a), hom_pow h1' hφl,
    i σ hσ, i' σ hσ, hs u hu uN, hs' u hu uN', f]

structure Deg (F : Fld) (P : Ideal Zb) (φ : G) (o : ℕ → ℕ) (e : ℕ → G → ℕ) : Prop where
  hom : ∀ j, ∀ a ∈ loc F P, ∀ b ∈ loc F P, e j (a * b) = (e j a + e j b) % o j
  comp : ∀ i j, i ≤ j → ∀ g ∈ loc F P, e j g % o i = e i g
  frob : ∀ j, e j φ = 1 % o j
  ine : ∀ j, ∀ σ ∈ Ine P ⊓ Gal F, e j σ = 0
  sm : ∀ j, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P, g ∈ Gal N → e j g = 0
  lt : ∀ j g, e j g < o j

theorem exists_deg (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hφ : IsFrob F P φ) (o : ℕ → ℕ)
    (hpos : ∀ j, 0 < o j) (hdvd : ∀ i j, i ≤ j → o i ∣ o j) : ∃ e, Deg F P φ o e := by
  choose ξ hh hs hf hi using fun j => (LocalLiftingRing.unr F P φ hF hP hφ).2 (o j) (hpos j)
  have nz : ∀ j, NeZero (o j) := fun j => ⟨(hpos j).ne'⟩
  refine ⟨fun j g => (Multiplicative.toAdd (ξ j g)).val, ⟨fun j a ha b hb => ?_, fun i j hij g hg => ?_,
    fun j => ?_, fun j σ hσ => ?_, fun j => ?_, fun j g => ZMod.val_lt _⟩⟩
  · rw [hh j a ha b hb, toAdd_mul, ZMod.val_add]
  · let c : ZMod (o j) →+* ZMod (o i) := ZMod.castHom (hdvd i j hij) (ZMod (o i))
    have e := xi_uniq hF hP hφ (fun g => Multiplicative.ofAdd (c (Multiplicative.toAdd (ξ j g)))) (ξ i)
      (fun a ha b hb => by simp only [hh j a ha b hb, toAdd_mul, map_add, ofAdd_add])
      (hh i) (by
        obtain ⟨N, hN, h⟩ := hs j
        exact ⟨N, hN, fun g hg hgN => by simp [h g hg hgN]⟩) (hs i)
      (by simp [hf j, hf i]) (fun σ hσ => by simp [hi j σ hσ]) (hi i) g hg
    rw [← e]
    simp only [toAdd_ofAdd, c, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  · rw [hf j, toAdd_ofAdd, ZMod.val_one_eq_one_mod]
  · rw [hi j σ hσ, toAdd_one, ZMod.val_zero]
  · obtain ⟨N, hN, h⟩ := hs j
    exact ⟨N, hN, fun g hg hgN => by rw [h g hg hgN, toAdd_one, ZMod.val_zero]⟩

theorem deg_dec {o : ℕ → ℕ} {e : ℕ → G → ℕ} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hφ : IsFrob F P φ) (hd : Deg F P φ o e) (j : ℕ) {a : ℕ} {σ u : G} (hσ : σ ∈ Ine P ⊓ Gal F)
    (hu : u ∈ loc F P) (hu0 : e j u = 0) : e j (σ * φ ^ a * u) = a % o j := by
  have hφl := LocalLiftingRing.B.frob_loc hF hP hφ
  have hσl := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ
  have hp : ∀ b : ℕ, e j (φ ^ b) = b % o j := fun b => by
    induction b with
    | zero => simpa using hd.ine j 1 (one_mem _)
    | succ b ih =>
      rw [pow_succ, hd.hom j _ (pow_mem hφl b) _ hφl, ih, hd.frob j, ← Nat.add_mod]
  rw [hd.hom j _ (mul_mem hσl (pow_mem hφl a)) _ hu, hd.hom j _ hσl _ (pow_mem hφl a), hp, hd.ine j σ hσ,
    hu0]
  simp

end ArtinGaloisProofs.LocalAuxiliaryPrimes

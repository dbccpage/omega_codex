import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {P A K O₀ O τ Γ : Type} [CommRing P] [CommRing A] [Field K] [CommRing O₀] [CommRing O]

theorem indep_of_map [IsLocalRing P] [IsLocalRing A] (ρ : P →+* A) [IsLocalHom ρ] {m} {r : Fin m → P} (h : RegularLocalRings.Indep (ρ ∘ r)) : RegularLocalRings.Indep r :=
  ⟨fun i u => h.mem i (u.map ρ), fun c k i u => h.indep (ρ ∘ c) (by
    simpa using Ideal.le_comap_pow (K := maximalIdeal A) ρ 2 (Ideal.pow_right_mono (fun a => map_nonunit ρ a) 2 k)) i (u.map ρ)⟩

theorem exists_stalks [CharP K p] [IsAlgClosed K] [IsNoetherianRing P] [FFinite p P] [IsRegularRing A] [FFinite p A] (δ : P →+* A) (g : A →+* K) (I : Ideal P)
    (le : I ≤ RingHom.ker (g.comp δ)) (lift : ∀ (C : Type) [CommRing C] [IsCNL C] (r : C →+* K) (y : P →+* C), Surjective r → I ≤ RingHom.ker y → r.comp y = g.comp δ →
      ∃ ρ : A →+* C, ρ.comp δ = y ∧ r.comp ρ = g) :
    ∃ (B₀ B : Type) (_ : CommRing B₀) (_ : IsCNL B₀) (_ : CommRing B) (_ : IsCNL B) (y : P →+* B₀) (f : A →+* B) (h : B₀ →+* B) (κ : B →+* K), IsRegularLocalRing B ∧
      IsLocalHom h ∧ IsLocalHom κ ∧ ArtinAllFields.IsStalk p y (residue B₀) ∧ IsAlgClosed (ResidueField B₀) ∧ f.Flat ∧ h.comp y = f.comp δ ∧ κ.comp f = g ∧
      ∃ ρ : B →+* B₀ ⧸ I.map y, ρ.comp h = Ideal.Quotient.mk _ := by
  obtain ⟨B₀, _, y, r, s₀, e₀⟩ := exists_isStalk p (g.comp δ)
  have := s₀.cnl
  have := RingHom.ker_isPrime g
  obtain ⟨B, _, f, κ, s, e⟩ := exists_isStalk p g
  have := s.cnl
  have lκ := IsLocalHom.of_surjective κ s.surj
  have lr := IsLocalHom.of_surjective r s₀.surj
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := ArtinAllFields.Stalk.lift s₀.etale s.surj (f.comp δ) r (e ▸ e₀ :)
  refine ⟨B₀, B, _, ‹_›, _, ‹_›, y, f, h, κ, ?_, ⟨fun a u => lr.1 a (h₂ ▸ u.map κ)⟩, lκ, ⟨‹_›, residue_surjective, s₀.etale, s₀.flat⟩, ?_, s.flat, h₁, e, ?_⟩
  · have un (a) : IsUnit (f a) ↔ a ∉ RingHom.ker g := by rw [← isUnit_map_iff κ, isUnit_iff_ne_zero, ← e]; rfl
    let j : Localization.AtPrime (RingHom.ker g) →+* B := IsLocalization.lift (M := (RingHom.ker g).primeCompl) fun a => (un a.1).2 a.2
    have : IsLocalHom j := ⟨fun x u => by
      obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker g).primeCompl x
      rw [IsLocalization.lift_mk'] at u
      exact (IsLocalization.AtPrime.isUnit_mk'_iff _ _ _ _).2 ((un a).1 (isUnit_of_mul_isUnit_left u))⟩
    have et : PEtale p j := .of_comp (by rw [IsLocalization.lift_comp]; exact s.etale) (ArtinAllFields.Stalk.etale_loc _)
    have := ArtinAllFields.Stalk.isFFinite p s.surj
    exact (et.regular_iff fun u => by simpa using u.map κ).2 inferInstance
  · exact .of_ringEquiv K _ (RingEquiv.ofBijective (ResidueField.lift r) ⟨RingHom.injective _, .of_comp (g := residue _) s₀.surj⟩).symm
  · have t := ArtinAllFields.Stalk.quotient s₀ I (Ideal.map_le_iff_le_comap.2 (e₀ ▸ le :))
    have := t.cnl
    obtain ⟨ρ, a, b⟩ := lift _ _ ((Ideal.Quotient.mk (I.map y)).comp y) t.surj (fun _ m => eq_zero_iff_mem.2 (Ideal.mem_map_of_mem y m)) e₀
    obtain ⟨σ, ⟨c, d⟩, -⟩ := ArtinAllFields.Stalk.lift s.etale t.surj ρ κ (e.trans b.symm)
    exact ⟨σ, (ArtinAllFields.Stalk.lift s₀.etale t.surj ((Ideal.Quotient.mk (I.map y)).comp y) r rfl).unique
      ⟨by rw [RingHom.comp_assoc, h₁, ← RingHom.comp_assoc, c, a], by rw [← RingHom.comp_assoc, d, h₂]⟩ ⟨rfl, rfl⟩⟩

theorem exists_series [IsCNL O₀] [IsCNL O] [IsCNL P] [Algebra O₀ P] (ι : O₀ →+* O) (su : Surjective ((residue P).comp (algebraMap O₀ P))) (γ : Γ → P)
    (mem : ∀ a, γ a ∈ maximalIdeal P) {s : Finset Γ} (gen : maximalIdeal P ≤ (maximalIdeal O₀).map (algebraMap O₀ P) ⊔ .span (γ '' s)) (t : Γ → Ser O τ)
    (sm : ∀ a, t a ∈ maximalIdeal _) (μ : P) : ∃ φ, ∀ (Q : Type) [CommRing Q] [IsCNL Q] (u : Ser O τ →+* Q) (x : P →+* Q), IsLocalHom u →
      (∀ c, x (algebraMap O₀ P c) = u (algebraMap O _ (ι c))) → (∀ a, x (γ a) = u (t a)) → x μ = u φ := by
  obtain ⟨F, sF, c, X, -⟩ := ArtinAllFields.Stalk.exists_surjective _ _ su (fun a : s => γ a) (fun a => (residue_eq_zero_iff _).2 (mem a)) (by rwa [Set.image_eq_range] at gen)
  obtain ⟨m, rfl⟩ := sF μ
  obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries s O →ₐ[O] Ser O τ, ∀ a, G (.X a) = t a := by
    obtain ⟨e, he⟩ := Ser.exists_equiv (O := O) (σ := s)
    exact ⟨(Ser.ev O fun a : s => t a).comp e.symm.toAlgHom, fun a => by simpa [← he] using Ser.ev_X (O := O) (fun a : s => sm a) a⟩
  refine ⟨G (m.map ι), fun Q _ _ u x _ hc hx => ?_⟩
  let := (x.comp (algebraMap O₀ P)).toAlgebra
  refine AlgHom.congr_fun (SerAux.alg_ext (maximalIdeal Q) (F := ⟨x.comp F, fun a => congrArg x ((congrArg F (by simp [MvPowerSeries.algebraMap_apply])).trans (c a))⟩)
    (G := ⟨(u.comp G.toRingHom).comp (MvPowerSeries.map ι), fun a => (congrArg u ((congrArg G (by simp [MvPowerSeries.algebraMap_apply])).trans (G.commutes (ι a)))).trans (hc a).symm⟩)
    (fun a => (?_ : x (F _) ∈ _)) fun a => (?_ : x (F _) = u (G (MvPowerSeries.map ι _)))) m
  · rw [X, hx]; exact map_nonunit u _ (sm a)
  · rw [X, hx, MvPowerSeries.map_X, hG]

end ArtinAllFields.EF.Sh.AutomorphicLocus

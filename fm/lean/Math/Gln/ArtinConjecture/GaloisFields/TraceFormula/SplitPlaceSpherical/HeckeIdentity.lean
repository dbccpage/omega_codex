import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.HeckeSumTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.EllipticWhittakerLocal

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem hecke_apply {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F) (t : GL (Fin n) (v.adicCompletion F))
    (φ : RamanujanSelberg.G F n → ℂ) (g : RamanujanSelberg.G F n) : RamanujanSelberg.hecke v t φ g =
      ∑ᶠ (h : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n)
        (_ : h ∈ MulAction.orbit (RamanujanSelberg.KO v n) (t : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n)),
        φ (g * RamanujanSelberg.finitePlaceEmbedding v h.out) := rfl

def Inv2 (w : RamanujanSelberg.Pl k) (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ) : Prop :=
  ∀ y₁ y₂ κ, κ ∈ RamanujanSelberg.KO w N → F (y₁, y₂ * κ) = F (y₁, y₂)

theorem inv2_hkS (w : RamanujanSelberg.Pl k) (p : Bool × GL (Fin N) (w.adicCompletion k))
    (F : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ) (hF : Inv2 w F) :
    Inv2 w (hkS w p F) := by
  intro y₁ y₂ κ hκ
  obtain ⟨b, p₂⟩ := p
  cases b
  · show hkLoc w p₂ (fun y => F (y, y₂ * κ)) y₁ = hkLoc w p₂ (fun y => F (y, y₂)) y₁
    congr 1
    funext y
    exact hF y y₂ κ hκ
  · show hkLoc w p₂ (fun y => F (y₁, y)) (y₂ * κ) = hkLoc w p₂ (fun y => F (y₁, y)) y₂
    exact localHecke_mul_right_of_mem_KO w p₂ _ (fun y κ' hκ' => hF y₁ y κ' hκ') y₂ κ hκ

theorem hecke_cl (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (t : RamanujanSelberg.G k N)
    (Φ0 Φν : Matrix (Fin N) (Fin N) (w.adicCompletion k) → ℂ)
    (hT : ∀ s (x₁ x₂ : GL (Fin N) (w.adicCompletion k)), x₁ ∈ RamanujanSelberg.KO w N → x₂ ∈ RamanujanSelberg.KO w N →
      Φ0 ((cpt w t * x₁ * (cpt w t)⁻¹).val⁻¹ * s *
        (io g w (cpt (conjOf w) t) * x₂ * (io g w (cpt (conjOf w) t))⁻¹).val) = Φ0 s)
    (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin N) (w.adicCompletion k)))
    (hν : ∀ s, Φν s = ∑ j, c j * (l j).foldr (fun p F => hkS w p F)
      (fun x => Φ0 ((x.1 * (cpt w t)⁻¹).val⁻¹ * s * (x.2 * (io g w (cpt (conjOf w) t))⁻¹).val))
      (cpt w t, io g w (cpt (conjOf w) t)))
    (s : RamanujanSelberg.G k N) :
    Φν (cpt w s).val = ∑ j, c j * ((l j).map (splitPlaceHeckeOperators w (io g w))).foldr
      (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ0 (cpt w (g.act s (x * t⁻¹))).val) t := by
  have hw' : w ≠ conjOf w := fun e => hw e.symm
  set T := cpt w t with hTdef
  set T' := io g w (cpt (conjOf w) t) with hT'def
  set F₀ : GL (Fin N) (w.adicCompletion k) × GL (Fin N) (w.adicCompletion k) → ℂ :=
    fun x => Φ0 ((x.1 * T⁻¹).val⁻¹ * (cpt w s).val * (x.2 * T'⁻¹).val) with hF₀def
  have hF₀ : Inv2 w F₀ := by
    intro y₁ y₂ κ hκ
    show Φ0 ((y₁ * T⁻¹).val⁻¹ * (cpt w s).val * (y₂ * κ * T'⁻¹).val) =
      Φ0 ((y₁ * T⁻¹).val⁻¹ * (cpt w s).val * (y₂ * T'⁻¹).val)
    have e2 : (y₂ * κ * T'⁻¹).val = (y₂ * T'⁻¹).val * (T' * κ * T'⁻¹).val := by
      rw [← Units.val_mul]
      congr 1
      group
    rw [e2, ← mul_assoc]
    have := hT ((y₁ * T⁻¹).val⁻¹ * (cpt w s).val * (y₂ * T'⁻¹).val) 1 κ (one_mem _) hκ
    rwa [mul_one, mul_inv_cancel, Units.val_one, inv_one, one_mul] at this
  have key : ∀ L : List (Bool × GL (Fin N) (w.adicCompletion k)),
      Inv2 w (L.foldr (fun p F => hkS w p F) F₀) ∧ ∀ x : RamanujanSelberg.G k N,
        (L.map (splitPlaceHeckeOperators w (io g w))).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f)
          (fun x => Φ0 (cpt w (g.act s (x * t⁻¹))).val) x =
        L.foldr (fun p F => hkS w p F) F₀ (cpt w x, io g w (cpt (conjOf w) x)) := by
    intro L
    induction L with
    | nil =>
      refine ⟨hF₀, fun x => ?_⟩
      simp only [List.map_nil, List.foldr_nil]
      rw [act_w, map_mul, map_inv, map_mul, map_inv, map_mul, map_inv, Units.val_mul, Units.val_mul,
        Matrix.coe_units_inv]
    | cons p L ih =>
      obtain ⟨ihI, ihE⟩ := ih
      refine ⟨inv2_hkS w p _ ihI, fun x => ?_⟩
      rw [List.map_cons, List.foldr_cons, List.foldr_cons]
      obtain ⟨b, p₂⟩ := p
      cases b
      · show RamanujanSelberg.hecke w p₂ _ x = hkLoc w p₂ (fun y => L.foldr (fun p F => hkS w p F) F₀
          (y, io g w (cpt (conjOf w) x))) (cpt w x)
        rw [hecke_apply]
        unfold hkLoc
        refine finsum_congr fun h => finsum_congr fun _ => ?_
        rw [ihE, map_mul, map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw, mul_one]
      · show RamanujanSelberg.hecke (conjOf w) ((io g w).symm p₂) _ x = hkLoc w p₂ (fun y => L.foldr (fun p F => hkS w p F) F₀
          (cpt w x, y)) (io g w (cpt (conjOf w) x))
        rw [hecke_apply]
        have e : ∀ h : GL (Fin N) ((conjOf w).adicCompletion k) ⧸ RamanujanSelberg.KO (conjOf w) N,
            (L.map (splitPlaceHeckeOperators w (io g w))).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f)
              (fun x => Φ0 (cpt w (g.act s (x * t⁻¹))).val) (x * RamanujanSelberg.finitePlaceEmbedding (conjOf w) h.out) =
            (fun y => L.foldr (fun p F => hkS w p F) F₀ (cpt w x, io g w (cpt (conjOf w) x) * y))
              (io g w h.out) := by
          intro h
          rw [ihE, map_mul, map_mul, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw', ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self, mul_one,
            map_mul]
        have hO := orbit_sum g w p₂
          (fun y => L.foldr (fun p F => hkS w p F) F₀ (cpt w x, io g w (cpt (conjOf w) x) * y))
          fun y κ' hκ' => by
            show L.foldr (fun p F => hkS w p F) F₀ (cpt w x, io g w (cpt (conjOf w) x) * (y * κ')) =
              L.foldr (fun p F => hkS w p F) F₀ (cpt w x, io g w (cpt (conjOf w) x) * y)
            rw [← mul_assoc]
            exact ihI _ _ _ hκ'
        refine (finsum_congr fun h => finsum_congr fun _ => e h).trans (hO.trans rfl)
  rw [hν]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(key (l j)).2 t]

end ArtinGaloisProofs.SplitOutsideComparison

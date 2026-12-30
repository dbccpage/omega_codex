import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem eventually_L1 {D : Setting p} {A : D.Cls} (S₀ : A.Level) : ∀ᶠ S in far A, S.L1 := by
  classical
  let Z : D.K.Lev := ArtinAllFields.Gal.wildLev D.K
  have hfin : Finite (Z.homs (ZMod p)) := ArtinAllFieldsProofs.YLevel2.finite_homs Z
  have key : ∀ η : Z.homs (ZMod p), ∃ w : Option {w // w ∈ A.set},
      (∃ c : ZMod p, (η : D.K.G → ZMod p) = c • D.K.σ) ∨ ∃ v ∈ w, ∃ φ : D.K.G, (φ : 𝔾 p) ∈ v.1.D ∧ η.1 φ ≠ 0 := by
    rintro ⟨η, hη⟩
    obtain ⟨hm, hc, -⟩ := (Z.mem_homs_iff_continuous ArtinAllFields.Fld.zpFinite_zmod).1 hη
    have h1 : η 1 = 0 := by simpa using hm 1 1
    by_cases hΓ : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → η g = 0
    · refine ⟨none, .inl (ArtinAllFieldsProofs.YLevel2.eq_smul_σ hm fun g hg => ?_)⟩
      have : (D.L.toSubgroup.subgroupOf D.K.G).Normal :=
        ⟨fun x h g => D.galois_L.conj_mem g (D.K_le_F g.2) x h⟩
      have hL := (D.L.toSubgroup.subgroupOf D.K.G).pow_index_mem g
      have hpow : ∀ n : ℕ, η (g ^ n) = n • η g := fun n => by
        induction n with
        | zero => simpa using h1
        | succ n ih => rw [pow_succ, hm, ih, succ_nsmul]
      have h0 := hΓ (g ^ (D.L.toSubgroup.subgroupOf D.K.G).index) (D.mem_Γ.2 ⟨(D.mem_L.1 hL).1, by
        rw [Subgroup.coe_pow, map_pow, show eps p (g : 𝔾 p) = 1 from hg, one_pow]⟩)
      rw [hpow, nsmul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left fun h => D.coprime_K ((ZMod.natCast_eq_zero_iff _ _).1 h)
    · push Not at hΓ
      obtain ⟨g, hgΓ, hg⟩ := hΓ
      let N : Subgroup D.K.G :=
        { carrier := {x | η x = 0}
          one_mem' := h1
          mul_mem' := fun {a b} (ha : η a = 0) (hb : η b = 0) => show η (a * b) = 0 by rw [hm, ha, hb, add_zero]
          inv_mem' := fun {a} (ha : η a = 0) => show η a⁻¹ = 0 by
            have := hm a a⁻¹
            rwa [mul_inv_cancel, h1, ha, zero_add, eq_comm] at this }
      let M : LimitField p := ⟨N.map D.K.G.subtype,
        D.K.K.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete {(0 : ZMod p)}).preimage hc)⟩
      obtain ⟨w, hw, -, -, φ, hφ, x, hx, e⟩ := A.dense g hgΓ M ∅ Set.finite_empty
      refine ⟨some ⟨w, hw⟩, .inr ⟨_, rfl, g * x, ?_, ?_⟩⟩
      · rw [show ((g * x : D.K.G) : 𝔾 p) = φ from by
          rw [Subgroup.coe_mul, show (x : 𝔾 p) = _ from e, mul_inv_cancel_left]]
        exact Place.Aux.frob_mem hφ
      · show η (g * x) ≠ 0
        rw [hm, show η x = 0 from hx, add_zero]
        exact hg
  choose f hf using key
  let X : Set (Place p) := {x | ∃ η, ∃ w ∈ f η, ∃ g ∈ D.F, g • w.1 = x}
  have hXA : X ⊆ A.set := fun x ⟨_, w, _, g, hg, e⟩ => e ▸ A.stable g hg _ w.2
  have hst : IsStable D.F (pPlaces p ∪ X) := fun g hg w hw => hw.imp
    ((isLevel_pPlaces D.F.toSubgroup).stable g hg w)
    fun ⟨η, v, hv, k, hk, e⟩ => ⟨η, v, hv, g * k, mul_mem hg hk, by rw [mul_smul, e]⟩
  have hchar : (Place.char '' (pPlaces p ∪ X)).Finite := by
    rw [Set.image_union]
    refine (isLevel_pPlaces D.F.toSubgroup).finite.union
      ((Set.finite_iUnion fun η => Set.Finite.image (fun w : {w // w ∈ A.set} => w.1.char)
        (show {w | w ∈ f η}.Finite from Set.Subsingleton.finite fun a ha b hb => Option.mem_unique ha hb)).subset ?_)
    rintro _ ⟨x, ⟨η, w, hw, g, -, rfl⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨η, w, hw, (Place.Aux.char_smul g _).symm⟩
  let T₀ : A.Level := ⟨⟨pPlaces p ∪ X, ⟨⟨fun g hg => hst g (D.K_le_F hg), hchar⟩, Set.subset_union_left⟩⟩,
    ⟨hst, fun w hw => hw.imp_right (hXA ·)⟩⟩
  rw [far, Filter.eventually_map]
  have : Nonempty A.Level := ⟨S₀⟩
  filter_upwards [Filter.eventually_ge_atTop T₀] with T hT η hη hvan
  obtain ⟨hm, hc, hu⟩ := (T.1.mem_homs_iff_continuous ArtinAllFields.Fld.zpFinite_zmod).1 hη
  have deep : ∀ w ∈ A.set, w.IsDeep D.K.G := fun w hw => ⟨A.moving w hw, fun x hx => (A.split w hw hx.1).2⟩
  have hZ : η ∈ Z.homs (ZMod p) := (Z.mem_homs_iff_continuous ArtinAllFields.Fld.zpFinite_zmod).2 ⟨hm, hc, fun w hw g hg => by
    by_cases hwT : w ∈ T.1
    · exact hvan w hwT (deep w ((T.2.mem w hwT).resolve_left hw)) g (w.I_le_D hg)
    · exact hu w hwT g hg⟩
  rcases hf ⟨η, hZ⟩ with h | ⟨v, hv, φ, hφ, hne⟩
  · exact h
  · exact (hne (hvan v.1 (hT (.inr ⟨⟨η, hZ⟩, v, hv, 1, one_mem _, one_smul _ _⟩)) (deep _ v.2) φ hφ)).elim

end ArtinAllFieldsProofs.EventuallyVersal

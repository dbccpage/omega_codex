import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Global

namespace ArtinSoluble.C
open Z Zeta
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {G G₁ : Subgroup GQ} {S I : Set QPlace} {ψ : GQ → ℂ_[p]} {n : ℕ}

theorem Zeta.CyclicExtensions.per_res (h : t.Good) (le : G ≤ t.k) (le₁ : G₁ ≤ G) (op : IsOpen (G₁ : Set GQ)) {k : GQ → ℤ} (hk : ∀ g (a : G), k (g * a) = k g) :
    TateFactors.per t G₁ k = TateFactors.per t G k ^ G₁.relIndex G := by
  suffices ∀ f : GQ → ℂ_[p], (∀ g (a : G), f (g * a) = f g) → ∏ᶠ σ : GQ ⧸ G₁, f σ.out = (∏ᶠ σ : GQ ⧸ G, f σ.out) ^ G₁.relIndex G from
    this (fun g => ∏ᶠ (_ : g ∈ t.Φ), ((k g - 1).toNat.factorial : ℂ_[p]) * t.Ω g ^ (-k g) * (B.ι (2 * Real.pi * Complex.I) / t.Ω g) ^ (-k (Qb.conj * g)))
      fun g a => by simp only [← mul_assoc Qb.conj, hk, h.Ω_mul g a (le a.2), h.mul_mem g a (le a.2)]
  intro f hf
  have := G₁.quotient_finite_of_isOpen op
  have := G₁.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le le₁
  have := Fintype.ofFinite (GQ ⧸ G)
  have := Fintype.ofFinite (G ⧸ G₁.subgroupOf G)
  rw [finprod_eq_of_bijective (g := fun x => f x.1.out) _ (Subgroup.quotientEquivProdOfLE le₁).bijective]
  · simp [finprod_eq_prod_of_fintype, Fintype.prod_prod_type, Finset.prod_pow, Subgroup.relIndex, Subgroup.index]
  · intro σ
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul G σ.out
    conv_rhs => rw [← σ.out_eq]
    rw [← hf σ.out a, ← e]; rfl

theorem Zeta.CyclicExtensions.exists_ext (ι : ℂ →+* ℂ_[p]) {F L : IntermediateField ℚ Qb} [NumberField F] [NumberField L] (hψ : Z.IsChar (grp F) S ψ)
    (pos : 0 < n) (pw : ∀ g ∈ grp F, ψ g ^ n = 1) (gen : ∃ g ∈ grp F, IsPrimitiveRoot (ψ g) n) (ker : ∀ g, g ∈ grp L ↔ g ∈ grp F ∧ ψ g = 1) :
    ∃ (ξ : grp F →* ℂˣ) (δ : _), Ext L ξ δ ∧ IsPadicAvatar₂ ι δ ψ ∧ orderOf ξ = n := by
  have := NeZero.of_pos pos
  obtain ⟨ξ, e⟩ : ∃ ξ : grp F →* ℂˣ, ∀ g, ι (ξ g) = ψ g := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
    choose i _ e using fun g : grp F => (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one (pw g g.2)
    exact ⟨MonoidHom.toHomUnits ⟨⟨fun g => ζ ^ i g, ι.injective (by simp [e, hψ.2])⟩,
      fun a b => ι.injective (by simp [e, hψ.3 a a.2 b b.2])⟩, fun g => by simp [e]⟩
  have one (g) (m : ℕ) : ξ g ^ m = 1 ↔ ψ g ^ m = 1 := by rw [← e, ← map_pow ι, map_eq_one_iff ι ι.injective, Units.ext_iff]; rfl
  have kr (g : grp F) : g.1 ∈ grp L ↔ ξ g = 1 := ((ker g).trans (and_iff_right g.2)).trans (by simpa only [pow_one] using (one g 1).symm)
  obtain ⟨g, hg, pr⟩ := gen
  have o : orderOf ξ = n := (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun g => (one g n).2 (pw g g.2))).antisymm
    (pr.2 _ ((one ⟨g, hg⟩ _).1 (DFunLike.congr_fun (pow_orderOf_eq_one ξ) _)))
  obtain ⟨δ, -, c, a⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (E := F) (L := L) ξ fun g => (kr g).1
  have x : Ext L ξ δ := ⟨InfiniteGalois.fixedField_fixingSubgroup L ▸ (IntermediateField.le_iff_le _ _).2 fun g h => ((ker g).1 h).1,
    o ▸ pos, kr, fun V w => PolarisedDeformation.hv.artin_local_reciprocity_apply c a V.isMaximal w _⟩
  exact ⟨ξ, δ, x, ⟨⟨hψ.1, hψ.2, hψ.3, by simp⟩, fun V _ w => by rw [x.loc, e]⟩, o⟩

theorem Typ.Good.val_prod (h : t.Good) (hG : IsOpen (G : Set GQ)) (le : G ≤ t.k) (hS : IsLev p G S) (hI : I ⊆ S)
    (st : ∀ g ∈ G, ∀ v ∈ I, g • v ∈ I) (hψ : Z.IsChar G S ψ) (pos : 0 < n) (odd : I = ∅ ∨ Odd n) (pw : ∀ g ∈ G, ψ g ^ n = 1)
    (gen : ∃ g ∈ G, IsPrimitiveRoot (ψ g) n) (hG₁ : IsOpen (G₁ : Set GQ)) (ker : ∀ g, g ∈ G₁ ↔ g ∈ G ∧ ψ g = 1) :
    ∀ χ k, IsAlg B G χ k → t.Crit k → t.val G₁ S I χ = ∏ i ∈ Finset.range n, t.val G S I (χ * ψ ^ i) := by
  obtain ⟨F, _, rfl⟩ := Zeta.exists_field hG
  obtain ⟨L, _, rfl⟩ := Zeta.exists_field hG₁
  obtain ⟨ξ, δ, x, d, rfl⟩ := CyclicExtensions.exists_ext B.ι hψ pos pw gen ker
  intro χ k a c
  have le₁ : grp L ≤ grp F := fun g m => ((ker g).1 m).1
  obtain ⟨η, κ, v, -, hκ⟩ := TateFactors.exists_hecke a
  have ai (i : ℕ) : IsAlg B (grp F) (χ * ψ ^ i) k := by simpa using a.mul ((IsAlg.of_finite hG d.char pos pw).zpow i)
  have vi (i : ℕ) : IsPadicAvatar₂ B.ι (η.mul (δ.pow i)) (χ * ψ ^ i) := zpow_natCast ψ i ▸ v.mul (d.zpow i)
  have top := (TateFactors.exists_gen h (a.res le₁ hG₁) c (CyclicExtensions.isAv_comp_norm v x.le)).choose_spec.isEntireLGammaQuotient_bracket (finite_place_image L hS.finite) (Set.image_mono hI)
  have deg : (grp L).relIndex (grp F) = orderOf ξ := by
    rw [← CyclicExtensions.card_range pos, ← Subgroup.index_ker]; exact congrArg Subgroup.index (Subgroup.ext x.ker)
  rw [TateFactors.val_eq (a.res le₁ hG₁) (CyclicExtensions.isAv_comp_norm v x.le), CyclicExtensions.per_res h le le₁ hG₁ fun g a => by
    rw [← hκ, ← hκ]; exact congrArg κ (RingHom.ext fun z => congrArg (fun z => Qb.toC (g z)) (a.2 z))]
  rw [CyclicExtensions.image_place_eq_preimage_placeBelow x.le st, CyclicExtensions.image_place_eq_preimage_placeBelow x.le hS.stable] at top ⊢
  rw [x.bracket_compNorm_eq_prod (odd.imp_left Set.image_eq_empty.2) ((finite_place_image F hS.finite).subset (Set.image_mono hI)) (CyclicExtensions.image_place_eq_preimage_placeBelow x.le st ▸ (finite_place_image L hS.finite).subset (Set.image_mono hI)) top
    fun i => (TateFactors.exists_gen h (ai i) c (vi i)).choose_spec.isEntireLGammaQuotient_bracket (finite_place_image F hS.finite) (Set.image_mono hI)]
  simp only [TateFactors.val_eq (ai _) (vi _), deg, Finset.prod_apply, map_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, one_mul]

theorem Typ.Good.val_artin (h : t.Good) (hG : IsOpen (G : Set GQ)) (le : G ≤ t.k) (hS : IsLev p G S) (hI : I ⊆ S)
    (st : ∀ g ∈ G, ∀ v ∈ I, g • v ∈ I) (hψ : Z.IsChar G S ψ) (odd : Odd n) (pw : ∀ g ∈ G, ψ g ^ n = 1)
    (gen : ∃ g ∈ G, IsPrimitiveRoot (ψ g) n) (hG₁ : IsOpen (G₁ : Set GQ)) (ker : ∀ g, g ∈ G₁ ↔ g ∈ G ∧ ψ g = 1) :
    ∃ u, ‖u‖ = 1 ∧ ∀ χ k, IsAlg B G χ k → t.Crit k → t.val G₁ S I χ = u * ∏ i ∈ Finset.range n, t.val G S I (χ * ψ ^ i) :=
  ⟨1, norm_one, by simpa only [one_mul] using h.val_prod hG le hS hI st hψ odd.pos (.inr odd) pw gen hG₁ ker⟩

end ArtinSoluble.C

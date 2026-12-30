import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SolutionMaps.TwistMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

abbrev Kap (𝔶 : Ideal (𝒰 O D.K n)) : Type := FractionRing (𝒰 O D.K n ⧸ 𝔶)

def toKap (𝔶 : Ideal (𝒰 O D.K n)) [𝔶.IsPrime] : 𝒰 O D.K n →ₐ[O] Kap 𝔶 :=
  (IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)).comp (mkₐ O 𝔶)

def LinkField (𝔶 : Ideal (𝒰 O D.K n)) [𝔶.IsPrime] (C : Cut n) (X : Finset D.K.Prime) (S : D.K.Lev) : Prop :=
  ∀ d₁ ∈ Tan ((toKap 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
  ∀ d₂ ∈ Tan ((toKap 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
  (∃ N : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶), N.FG ∧ (∀ r, d₁ r ∈ N) ∧ ∀ r, d₂ r ∈ N) →
    ∃ d ∈ Tan (toKap 𝔶) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (Kap 𝔶), ∃ s : WildPrime D.K → Kap 𝔶,
      (∃ N : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶), N.FG ∧ (∀ r, d r ∈ N) ∧ (∀ g, ψ g ∈ N) ∧ ∀ v, s v ∈ N) ∧
      (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = d₁ r) ∧
      let P := (uS O D.K C.k').map ((toKap 𝔶).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d (C.other O _ r) - d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) }

theorem tan_base_of_field (h : IsBase A 𝔶) [𝔶.IsPrime] (C : Cut n) (X : Finset D.K.Prime) :
    ∀ᶠ S in far A, LinkField 𝔶 C X S →
    ∀ d₁ ∈ Tan ((mkₐ O 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
    ∀ d₂ ∈ Tan ((mkₐ O 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
    ∃ u ∉ 𝔶, ∃ d ∈ Tan (mkₐ O 𝔶) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (_ ⧸ 𝔶), ∃ s : WildPrime D.K → _ ⧸ 𝔶,
      (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = mkₐ O 𝔶 u * d₁ r) ∧
      let P := (uS O D.K C.k').map ((mkₐ O 𝔶).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d (C.other O _ r) - mkₐ O 𝔶 u * d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } := by
  refine Filter.Eventually.of_forall fun S hL d₁ hd₁ d₂ hd₂ => ?_
  have hinj : Function.Injective (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) := IsFractionRing.injective _ _
  have hιₐ : ∀ x, IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) x = algebraMap _ (Kap 𝔶) x := fun _ => rfl
  have htoKap : ∀ r, toKap 𝔶 r = algebraMap _ (Kap 𝔶) (Ideal.Quotient.mk 𝔶 r) := fun _ => rfl
  have lift_tan : ∀ {k : ℕ} (φ : 𝒰 O D.K k →ₐ[O] 𝒰 O D.K n) (s : Set (𝒰 O D.K k)) (d₀ : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K n ⧸ 𝔶),
      d₀ ∈ Tan ((mkₐ O 𝔶).comp φ) s →
      (IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)).toLinearMap ∘ₗ d₀ ∈ Tan ((toKap 𝔶).comp φ) s := by
    intro k φ s d₀ hd₀
    refine ⟨fun a b => ?_, fun a ha => ?_⟩
    · show IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (d₀ (a * b)) =
        toKap 𝔶 (φ a) * IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (d₀ b) +
          toKap 𝔶 (φ b) * IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (d₀ a)
      rw [hd₀.1 a b, map_add, map_mul, map_mul]
      rfl
    · show IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (d₀ a) = 0
      rw [hd₀.2 a ha, map_zero]
  have hb1 : ∀ {k : ℕ} (d₀ : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K n ⧸ 𝔶) (r : 𝒰 O D.K k),
      ((IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)).toLinearMap ∘ₗ d₀) r ∈
        (Submodule.span (𝒰 O D.K n ⧸ 𝔶) {(1 : Kap 𝔶)} : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) := by
    intro k d₀ r
    show IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (d₀ r) ∈ _
    rw [hιₐ, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨d, hd, ψ, hψ, s, ⟨N, hNfg, hdN, hψN, hsN⟩, hwild, hours, htw⟩ :=
    hL _ (lift_tan _ _ _ hd₁) _ (lift_tan _ _ _ hd₂) ⟨_, Submodule.fg_span_singleton 1, hb1 d₁, hb1 d₂⟩
  obtain ⟨T, hT⟩ := hNfg
  obtain ⟨⟨b, hb⟩, hbT⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝒰 O D.K n ⧸ 𝔶)) T
  have hbN : ∀ x ∈ N, IsLocalization.IsInteger (𝒰 O D.K n ⧸ 𝔶) (b • x) := by
    rw [← hT]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hbT x hx
    | zero => rw [smul_zero]; exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy => rw [smul_add]; exact IsLocalization.isInteger_add hx hy
    | smul a x _ hx => rw [smul_comm]; exact IsLocalization.isInteger_smul hx
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hu : u ∉ 𝔶 := fun h => hb0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have key : ∀ x ∈ N, ∃ y, algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) y =
      algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * x := fun x hx => by
    obtain ⟨y, hy⟩ := hbN x hx
    exact ⟨y, by rw [← Algebra.smul_def]; exact hy⟩
  have hbk : ∀ x ∈ N, algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Function.invFun (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
      (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * x)) =
        algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * x := fun x hx => Function.invFun_eq (key x hx)
  have hbd : ∀ r, algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Function.invFun (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
      (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * d r)) =
        algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * d r := fun r => hbk _ (hdN r)
  let d' : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ 𝔶 :=
    { toFun := fun r => Function.invFun (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
        (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * d r)
      map_add' := fun r r' => hinj (by
        rw [hbd, map_add (algebraMap _ _), hbd, hbd, map_add d, mul_add])
      map_smul' := fun a r => hinj (by
        have e := map_smul (IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) a
          (Function.invFun (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
            (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * d r))
        rw [hιₐ, hιₐ, hbd] at e
        rw [RingHom.id_apply, e, hbd, map_smul d, mul_smul_comm]) }
  have hd' : ∀ r, algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (d' r) =
      algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * d r := hbd
  let ψ' : D.K.G → 𝒰 O D.K n ⧸ 𝔶 := fun g => Function.invFun (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
    (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * ψ g)
  have hψ' : ∀ g, algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (ψ' g) =
      algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * ψ g := fun g => hbk _ (hψN g)
  let s' : WildPrime D.K → 𝒰 O D.K n ⧸ 𝔶 := fun v => Function.invFun (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶))
    (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * s v)
  have hs' : ∀ v, algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (s' v) =
      algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * s v := fun v => hbk _ (hsN v)
  refine ⟨u, hu, d', ⟨fun a a' => hinj ?_, fun a ha => hinj ?_⟩, ψ', ⟨fun g g' => hinj ?_, fun g hg => hinj ?_⟩, s',
    fun v hv g hg => hinj ?_, fun r => hinj ?_, ?_⟩
  · rw [hd', hd.1 a a', map_add, map_mul, map_mul, hd', hd', htoKap, htoKap, Ideal.Quotient.mkₐ_eq_mk]
    ring
  · rw [hd', hd.2 a ha, mul_zero, map_zero]
  · rw [hψ', map_add, hψ', hψ', hψ.1 g g', mul_add]
  · rw [hψ', hψ.2 g hg, mul_zero, map_zero]
  · rw [hψ', hwild v hv g hg, mul_zero, map_zero]
  · rw [hd', hours r, map_mul]
    rfl
  · intro P
    apply ArtinAllFieldsProofs.SolutionTwistMaps.sol_map_inj hinj
    rw [ArtinAllFieldsProofs.SolutionTwistMaps.sol_map_map]
    have hfun : (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) ∘ fun r => d' (C.other O _ r) - mkₐ O 𝔶 u * d₂ r) =
        (fun y => algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶) (Ideal.Quotient.mk 𝔶 u) * y) ∘
          fun r => d (C.other O _ r) - ((IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)).toLinearMap ∘ₗ d₂) r := by
      funext r
      simp only [Function.comp_apply, map_sub, map_mul, hd', mul_sub]
      rfl
    rw [hfun, ← ArtinAllFieldsProofs.SolutionTwistMaps.sol_map_map, htw]
    have hP : P.map (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) =
        (uS O D.K C.k').map ((toKap 𝔶).comp (C.other O _)) := by
      rw [ArtinAllFieldsProofs.SolutionTwistMaps.sol_map_map]
      rfl
    rw [ArtinAllFieldsProofs.SolutionTwistMaps.map_twist_with_frame (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) _ P ψ' s' ψ s hψ' hs', hP]

end ArtinAllFieldsProofs.TwoBlockLinking

import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.Devissage
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory Function Set ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.FlagStrata ArtinAllFields.EF.Sh

namespace RLeaf
open ArtinSoluble.Z.K (cob cob_congr cob_zero cob_map)

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

variable {X : Side p K} {B : Blk N M K} {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {S : Set (Pl K)}
  {δ : Fin N → (Af K)ˣ →* Rˣ}

def vv {F : CoordSubspace K N} {𝔣 : Set (CoordSubspace K N)} (i : VxI F 𝔣) : SubspaceFlagVertex K N := i.1

section vanishing
variable {J : Subgroup (GA K M)} {W₀ : Type} [AddCommGroup W₀] [Module R W₀]

theorem ev_zero (leS : B.V ⊆ S) (fin : B.V.Finite) {f : GA K N → (compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀)}
    (hf : f ∈ blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj (Rep.trivial R J W₀))) {Z : Set (GA K N)}
    (st : ∀ a ∈ Z, ∀ h ∈ StratumShapiroLemma.stab p S B, a * h ∈ Z) (h0 : ∀ a ∈ Z, (f a).1 1 = 0) : ∀ a ∈ Z, f a = 0 := by
  obtain ⟨ι₀, -, hι₀⟩ := Par.exists_levi (B := B) X fin
  intro a ha
  refine Subtype.ext (funext fun g => ?_)
  let b : GA K N := part S (ι₀ g)
  have eb : part S b = b := by simp [b, part_part]
  have k : B.IsTri X (part S b) (part B.V g) 1 := by
    rw [eb]; simpa [b, Pi.one_def] using Par.tri_on (hι₀ g).2 leS
  have mb : b ∈ StratumShapiroLemma.stab p S B := by
    refine ⟨Par.tri_mem k, ?_⟩
    show part Sᶜ b ∈ cong p K N
    simp [b, part_part, one_mem]
  have law := congrFun (congrArg Subtype.val
    ((hf.1 a).1 (b, part B.V g, _) ((Par.mem_rel fin).2 ⟨1, k, rfl⟩) 1)) (part B.V g)
  simp only [one_mul, map_one, mul_one] at law
  have e : part B.V (g⁻¹ * part B.V g) ∈ J := by simp [part_part, one_mem]
  have inv : (f a).1 (part B.V g) = (f a).1 g := by
    simpa using (f a).2.1 (g⁻¹ * part B.V g, ⟨part B.V (g⁻¹ * part B.V g), e⟩, (1 : R)) ⟨rfl, rfl⟩ g
  show (f a).1 g = 0
  rw [← inv, ← law]
  simp [eb, h0 _ (st a ha b mb)]

theorem mk_pre {H : Subgroup (GA K N)} {Z : Set (GA K N)} (st : ∀ a ∈ Z, ∀ h ∈ H, a * h ∈ Z) {a : GA K N} :
    (QuotientGroup.mk a : GA K N ⧸ H) ∈ QuotientGroup.mk '' Z ↔ a ∈ Z := by
  refine ⟨?_, fun h => ⟨a, h, rfl⟩⟩
  rintro ⟨b, hb, e⟩
  simpa using st b hb _ (QuotientGroup.eq.1 e)

end vanishing

end RLeaf

section leaf
open RLeaf
open ArtinSoluble.Z.K (cob cob_congr cob_zero cob_map)
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  [IsSt p R] {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem leaf (X : Side p K) (B : Blk N M K) (fin : B.V.Finite) (hδ : IsChar p S δ) (le : B.V ⊆ wild p K)
    {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A) (j₁ : B.Inv X A₁) (jA : B.Inv X A) (sub : A₁ ⊆ A)
    (key : OneKey S B A₁ A) {k : ℕ} (k0 : 0 < k) (kN : k < N) (m : ℕ) (hm : m ≠ 0)
    (W₀ : Type) [AddCommGroup W₀] [Module R W₀] {𝔣 : Set (CoordSubspace K N)} {Z₀ : Set (GA K N)}
    (ad : Adm X S B A₁ k 𝔣 Z₀) :
    ∃ E : (Phi X (blockCoefficients X S δ B ((compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R _ W₀))) A₁ A k 𝔣 Z₀ 0).Ch ≃ₗ[R]
        (csW (VxI (EndAndLeviPositions.stp N K k) 𝔣)
          (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
            (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k))
            ((blockCoefficients X S δ B ((compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R _ W₀))).map (evOneL B.V (lvl B.V m) W₀)))
          (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype))).Ch,
      IsHom 0 E ∧ ∀ (z : par (EndAndLeviPositions.stp N K k)) (hz : z.1 ∈ fixAll (EndAndLeviPositions.stp N K k)),
        E ∘ₗ phiMap X (blockCoefficients X S δ B ((compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R _ W₀))) A₁ A k 𝔣 Z₀ 0 z =
          (csW (VxI (EndAndLeviPositions.stp N K k) 𝔣)
            (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
              (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k))
              ((blockCoefficients X S δ B ((compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R _ W₀))).map (evOneL B.V (lvl B.V m) W₀)))
            (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype))).map
          (csW (VxI (EndAndLeviPositions.stp N K k) 𝔣)
            (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ stabAt X B fin S (lvl B.V m)))
              (QuotientGroup.mk '' allowSet X A (EndAndLeviPositions.stp N K k))
              ((blockCoefficients X S δ B ((compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R _ W₀))).map (evOneL B.V (lvl B.V m) W₀)))
            (X.emb.comp ((ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)).subtype.comp (rad (EndAndLeviPositions.stp N K k)).subtype)))
          ((⟨z.1, hz⟩ : fixAll (EndAndLeviPositions.stp N K k)) • ·) (fun f b => f ((X.emb z.1)⁻¹ * b)) ∘ₗ E.toLinearMap := by
  set F := EndAndLeviPositions.stp N K k
  set V₀ := (compactInductionFunctor R B.V (lvl B.V m)).obj (Rep.trivial R (lvl B.V m) W₀)
  set 𝒮 := blockCoefficients X S δ B V₀
  set H := stabAt X B fin S (lvl B.V m)
  set Φ := Phi X 𝒮 A₁ A k 𝔣 Z₀ 0
  set C := csW (VxI F 𝔣) (vanishingSectionsValued R (QuotientGroup.mk '' Z₀ : Set (GA K N ⧸ H)) (QuotientGroup.mk '' allowSet X A F)
    (𝒮.map (evOneL B.V (lvl B.V m) W₀))) (X.emb.comp ((ArtinAllFields.Ch.par F).subtype.comp (rad F).subtype))
  have leS : B.V ⊆ S := le.trans hδ.lev.wild
  have stA : ∀ a ∈ allowSet X A F, ∀ h ∈ StratumShapiroLemma.stab p S B, a * h ∈ allowSet X A F :=
    fun a ha h hh => StratumShapiroLemma.allows_stab fin sA jA hh ha
  have mkA : ∀ a, (QuotientGroup.mk a : GA K N ⧸ H) ∈ QuotientGroup.mk '' allowSet X A F ↔ a ∈ allowSet X A F :=
    fun a => mk_pre (H := H) (Z := allowSet X A F) (fun a ha h hh => stA a ha h ((inf_le_left : H ≤ StratumShapiroLemma.stab p S B) hh))
  have mkZ : ∀ a, (QuotientGroup.mk a : GA K N ⧸ H) ∈ QuotientGroup.mk '' Z₀ ↔ a ∈ Z₀ :=
    fun a => mk_pre (H := H) (Z := Z₀) (fun a ha h hh => ad.right a ha h ((inf_le_left : H ≤ StratumShapiroLemma.stab p S B) hh))
  let ψ : (GA K N → V₀) →ₗ[R] (GA K N → W₀) :=
    (cosetTruncation (QuotientGroup.mk '' allowSet X A F : Set (GA K N ⧸ H))).comp (evOneL B.V (lvl B.V m) W₀)
  have ψ_def : ∀ (f : GA K N → V₀) (a : GA K N), ψ f a = if a ∈ allowSet X A F then (f a).1 1 else 0 := fun f a => by
    simp [ψ, evOneL, mkA]
  have sec : ∀ φ, φ ∈ C.sub [] ↔ ∃ f ∈ 𝒮 ⊓ vanish R V₀ Z₀, ψ f = φ := by
    intro φ
    show φ ∈ vanishingSectionsValued R _ _ _ ↔ _
    constructor
    · rintro ⟨_, ⟨⟨f, hf, rfl⟩, hv⟩, rfl⟩
      exact ⟨f, ⟨hf, ev_zero leS fin hf ad.right fun a ha => hv a ((mkZ a).2 ha)⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hv⟩, rfl⟩
      refine ⟨_, ⟨⟨f, hf, rfl⟩, fun a ha => ?_⟩, rfl⟩
      show (f a).1 1 = 0
      rw [hv a ((mkZ a).1 ha)]; rfl
  have pres : ∀ φ, ∀ t, φ ∈ C.sub t → ∃ f ∈ 𝒮 ⊓ vanish R V₀ Z₀, ψ f = φ := fun φ t h => (sec φ).1 h
  have sh : ∀ t : List (VxI F 𝔣), ∀ E ∈ 𝔣, Shares (t.map vv) E := by
    intro t E hE v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact i.2 E hE (ad.cmp E hE)
  have vinj : Injective (List.map (vv : VxI F 𝔣 → SubspaceFlagVertex K N)) := List.map_injective_iff.2 fun _ _ h => Subtype.ext h
  have lift : ∀ s : List (SubspaceFlagVertex K N), (∀ E ∈ 𝔣, Shares s E) → ∃ t : List (VxI F 𝔣), t.map vv = s := by
    intro s
    induction s with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons v s ih =>
      intro h
      obtain ⟨t, rfl⟩ := ih fun E hE w hw => h E hE w (List.mem_cons_of_mem _ hw)
      exact ⟨⟨v, fun E hE _ => h E hE v (by simp)⟩ :: t, rfl⟩
  have subT : ∀ t : List (VxI F 𝔣), Φ.sub (t.map vv) = 𝒮 ⊓ vanish R V₀ Z₀ := fun t => StrataDevissage.blockCoefficientSystem_sub (sh t)
  have nullT : ∀ t : List (VxI F 𝔣), Φ.null (t.map vv) =
      vanish R V₀ (FlagStrata.al X (insert k (Set.Iio 0)) A {E | Shares (t.map vv) E}) := fun t => StrataDevissage.phi_null (sh t)
  have alF : ∀ s : List (SubspaceFlagVertex K N), s ≠ [] → Shares s F → FlagStrata.al X (insert k (Set.Iio 0)) A {E | Shares s E} = allowSet X A F := by
    intro s ne hs
    ext a
    refine ⟨fun h => h F hs (Set.mem_insert_iff.2 (Or.inl (StratumShapiroLemma.finrank_standard_step kN.le))), fun h E hE e => ?_⟩
    rcases Set.mem_insert_iff.1 e with e | e
    · rw [StratumShapiroLemma.shares_unique ne hE hs (e.trans (StratumShapiroLemma.finrank_standard_step kN.le).symm)]; exact h
    · simp at e
  have ψ0 : ∀ t : List (VxI F 𝔣), t ≠ [] → ∀ f : GA K N → V₀, f ∈ 𝒮 → (f ∈ Φ.null (t.map vv) ↔ ψ f = 0) := by
    intro t ne f hf
    rw [nullT, alF _ (by simp [ne]) (sh t F ad.mem)]
    refine ⟨fun h => funext fun a => ?_, fun h => ev_zero leS fin hf stA fun a ha => ?_⟩
    · rw [ψ_def]
      split_ifs with ha
      · rw [h a ha]; rfl
      · rfl
    · have := congrFun h a
      rwa [ψ_def, if_pos ha] at this
  have vΦ : Φ.Valid := StrataDevissage.valid_phi ad 0
  have mapC : ∀ (γ : rad F) (t : List (VxI F 𝔣)), (t.map (γ • ·)).map vv = (t.map vv).map (Φ.act γ) := by
    intro γ t
    induction t with
    | nil => rfl
    | cons i t ih => exact congrArg₂ List.cons rfl ih
  let θ : List (SubspaceFlagVertex K N) → (GA K N → V₀) → C.Ch := fun s f =>
    if h : ∃ t : List (VxI F 𝔣), t.map vv = s then C.of h.choose (ψ f) else 0
  have θv : ∀ (t : List (VxI F 𝔣)) (f : GA K N → V₀), θ (t.map vv) f = C.of t (ψ f) := by
    intro t f
    have h : ∃ t' : List (VxI F 𝔣), t'.map vv = t.map vv := ⟨t, rfl⟩
    simp only [θ, dif_pos h]
    rw [vinj h.choose_spec]
  have subC : ∀ t : List (VxI F 𝔣), ∀ f ∈ 𝒮 ⊓ vanish R V₀ Z₀, ψ f ∈ C.sub t := fun t f h => (sec _).2 ⟨f, h, rfl⟩
  have off : ∀ s f, f ∈ Φ.sub s → (¬ ∃ t : List (VxI F 𝔣), t.map vv = s) → f = 0 := fun s f hf no => by
    rw [StrataDevissage.phi_sub_neg (fun h => no (lift s h))] at hf
    exact hf
  have ρψ : ∀ γ : GeneralLinearOver K N, γ ∈ fixAll F → ∀ f : GA K N → V₀,
      ψ (fun a => f ((X.emb γ)⁻¹ * a)) = fun a => ψ f ((X.emb γ)⁻¹ * a) := by
    intro γ hγ f
    funext a
    have e : a ∈ allowSet X A F ↔ (X.emb γ)⁻¹ * a ∈ allowSet X A F := by
      have fx : CoordSubspace.move γ F = F := hγ F (Or.inl le_rfl)
      have := StratumShapiroLemma.allows_move (X := X) A γ F ((X.emb γ)⁻¹ * a)
      rw [mul_inv_cancel_left, fx] at this
      exact this
    rw [ψ_def, ψ_def]
    simp only [e]
  have coθ : Φ.IsCo θ := by
    refine ⟨fun f => ?_, fun s => ?_, fun s f hf hn => ?_, fun γ s f hf hf' => ?_⟩
    · exact (θv [] f).trans Sys.of_nil
    · constructor
      · intro f hf g hg
        by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
        · obtain ⟨t, rfl⟩ := h
          rw [subT] at hf hg
          rw [θv, θv, θv, map_add]
          exact (C.isCo_of.lin t).add _ (subC t f hf) _ (subC t g hg)
        · simp [θ, dif_neg h]
      · intro r f hf
        by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
        · obtain ⟨t, rfl⟩ := h
          rw [subT] at hf
          rw [θv, θv, map_smul]
          exact (C.isCo_of.lin t).smul r _ (subC t f hf)
        · simp [θ, dif_neg h]
    · by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
      · obtain ⟨t, rfl⟩ := h
        rw [subT] at hf
        rcases eq_or_ne t [] with rfl | ne
        · exact (θv [] f).trans Sys.of_nil
        rw [θv, (ψ0 t ne f hf.1).1 hn]
        exact Sys.of_zero
      · simp [θ, dif_neg h]
    · by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
      · obtain ⟨t, rfl⟩ := h
        rw [subT] at hf
        have e : (t.map (γ • ·)).map vv = (t.map vv).map (Φ.act γ) := mapC γ t
        rw [← e, θv, θv]
        have e' : ψ (Φ.ρ γ f) = C.ρ γ (ψ f) := ρψ _ (StrataDevissage.rad_fixAll γ) f
        rw [e']
        refine C.isCo_of.inv γ t _ (subC t f hf) ?_
        rw [← e']
        refine subC _ _ ?_
        rw [← e, subT] at hf'
        exact hf'
      · have z := off s f hf h
        subst z
        have r0 : Φ.ρ γ 0 = 0 := rfl
        by_cases h' : ∃ t : List (VxI F 𝔣), t.map vv = s.map (Φ.act γ)
        · obtain ⟨t, ht⟩ := h'
          rw [r0, ← ht, θv]
          simp [θ, dif_neg h]
        · simp [θ, dif_neg h, dif_neg h']
  let η : List (VxI F 𝔣) → (GA K N → W₀) → Φ.Ch := fun t φ =>
    if h : ∃ f ∈ 𝒮 ⊓ vanish R V₀ Z₀, ψ f = φ then Φ.of (t.map vv) h.choose else 0
  have ηv : ∀ t : List (VxI F 𝔣), ∀ f ∈ 𝒮 ⊓ vanish R V₀ Z₀, η t (ψ f) = Φ.of (t.map vv) f := by
    intro t f hf
    have h : ∃ g ∈ 𝒮 ⊓ vanish R V₀ Z₀, ψ g = ψ f := ⟨f, hf, rfl⟩
    simp only [η, dif_pos h]
    obtain ⟨hm, he⟩ := h.choose_spec
    generalize h.choose = g at hm he ⊢
    rcases eq_or_ne t [] with rfl | ne
    · simp
    have ms : g - f ∈ 𝒮 ⊓ vanish R V₀ Z₀ := sub_mem hm hf
    have z : Φ.of (t.map vv) (g - f) = 0 :=
      Sys.of_null ((ψ0 t ne _ ms.1).2 (by rw [map_sub, he, sub_self]))
    have ad := (Φ.isCo_of.lin (t.map vv)).add (g - f) (by rw [subT]; exact ms) f (by rw [subT]; exact hf)
    rw [sub_add_cancel, z, zero_add] at ad
    exact ad
  have coη : C.IsCo η := by
    refine ⟨fun φ => ?_, fun t => ?_, fun t φ _ hn => ?_, fun γ t φ hφ hφ' => ?_⟩
    · simp [η]
    · constructor
      · intro φ hφ φ' hφ'
        obtain ⟨f, hf, rfl⟩ := pres φ t hφ
        obtain ⟨g, hg, rfl⟩ := pres φ' t hφ'
        rw [← map_add, ηv t f hf, ηv t g hg, ηv t _ (add_mem hf hg)]
        exact (Φ.isCo_of.lin _).add f (by rw [subT]; exact hf) g (by rw [subT]; exact hg)
      · intro r φ hφ
        obtain ⟨f, hf, rfl⟩ := pres φ t hφ
        rw [← map_smul, ηv t f hf, ηv t _ (Submodule.smul_mem _ r hf)]
        exact (Φ.isCo_of.lin _).smul r f (by rw [subT]; exact hf)
    · have hz : φ = 0 := hn
      subst hz
      have := ηv t 0 (zero_mem _)
      rw [map_zero] at this
      rw [this]; exact Sys.of_zero
    · obtain ⟨f, hf, rfl⟩ := pres φ t hφ
      have e : (t.map (γ • ·)).map vv = (t.map vv).map (Φ.act γ) := mapC γ t
      have e' : ψ (Φ.ρ γ f) = C.ρ γ (ψ f) := ρψ _ (StrataDevissage.rad_fixAll γ) f
      have hf' := vΦ.sub_act γ (t.map vv) f (by rw [subT]; exact hf)
      rw [← e, subT] at hf'
      show η (t.map (γ • ·)) (C.ρ γ (ψ f)) = _
      rw [← e', ηv _ _ hf', e, ηv t f hf]
      exact vΦ.of_act γ (by rw [subT]; exact hf)
  have gf : (C.desc η) ∘ₗ (Φ.desc θ) = LinearMap.id := Sys.hom_ext fun s _ f hf => by
    rw [LinearMap.comp_apply, coθ.desc_of hf, LinearMap.id_apply]
    by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
    · obtain ⟨t, rfl⟩ := h
      rw [subT] at hf
      rw [θv, coη.desc_of (subC t f hf), ηv t f hf]
    · rw [off s f hf h]; simp [θ, dif_neg h]
  have fg : (Φ.desc θ) ∘ₗ (C.desc η) = LinearMap.id := Sys.hom_ext fun t _ φ hφ => by
    obtain ⟨f, hf, rfl⟩ := pres φ t hφ
    rw [LinearMap.comp_apply, coη.desc_of hφ, LinearMap.id_apply, ηv t f hf, coθ.desc_of (by rw [subT]; exact hf), θv]
  refine ⟨LinearEquiv.ofLinearMap (Φ.desc θ) (C.desc η) fg gf, ?_, fun z hz => ?_⟩
  · have vC : C.Valid := by
      refine { act_one := one_smul _, act_mul := mul_smul, free := fun γ i h => ?_, lin := fun γ => ?_,
               ρ_one := fun φ => ?_, ρ_mul := fun a b φ => ?_, sub_anti := fun t s _ _ => le_refl _,
               null_anti := fun t s _ _ => le_refl _, sub_act := fun γ t φ hφ => ?_, null_act := fun γ t φ hφ => ?_ }
      · exact vΦ.free γ i.1 (congrArg vv h)
      · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      · funext a
        show φ ((X.emb ((1 : rad F) : ArtinAllFields.Ch.par F).1)⁻¹ * a) = φ a
        simp
      · funext c
        show φ ((X.emb ((a * b : rad F) : ArtinAllFields.Ch.par F).1)⁻¹ * c) = φ ((X.emb b.1.1)⁻¹ * ((X.emb a.1.1)⁻¹ * c))
        simp [mul_assoc]
      · obtain ⟨f, hf, rfl⟩ := pres φ t hφ
        have h := vΦ.sub_act γ (t.map vv) f (by rw [subT]; exact hf)
        have e : (t.map (γ • ·)).map vv = (t.map vv).map (Φ.act γ) := mapC γ t
        rw [← e, subT] at h
        exact (sec _).2 ⟨_, h, ρψ _ (StrataDevissage.rad_fixAll γ) f⟩
      · have hz : φ = 0 := hφ
        subst hz; exact rfl
    refine coθ.isHom vΦ (fun s f hf => ?_) fun s e f hf => ?_
    · by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
      · obtain ⟨t, rfl⟩ := h
        rw [θv]; exact Sys.of_mem (by simp)
      · simp [θ, dif_neg h]
    · by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
      · obtain ⟨t, rfl⟩ := h
        rw [subT] at hf
        rw [θv, vC.d_of (subC t f hf), cob_map]
        simp only [θv]
      · rw [off s f hf h]
        have z0 : ∀ t, θ t 0 = 0 := fun t => by
          by_cases h : ∃ t' : List (VxI F 𝔣), t'.map vv = t
          · obtain ⟨t', rfl⟩ := h; simp [θv]
          · simp [θ, dif_neg h]
        simp [z0, cob_zero]
  · obtain ⟨q, hq⟩ := StrataDevissage.isMap_z (A₁ := A₁) (A := A) (k := k) (𝔣 := 𝔣) (Y := fun _ => Z₀)
      (W := fun s => FlagStrata.al X (insert k (Set.Iio 0)) A {E | Shares s E}) (𝒮 := 𝒮) (fun γ f hf => StrataDevissage.left_coef γ f hf)
      StrataDevissage.valid_psi ad.cmp (StrataDevissage.good_Z ad) (StrataDevissage.good_sharedSubspaces X A k _) StratumShapiroLemma.valid_flat z hz
    have hC : C.IsMap C (fun γ => ⟨z * γ.1 * z⁻¹, StrataDevissage.rad_conj z γ.2⟩) ((⟨z.1, hz⟩ : fixAll F) • ·)
        (fun φ b => φ ((X.emb z.1)⁻¹ * b)) := by
      refine ⟨fun γ i => Subtype.ext ?_, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ t _ φ _ => funext fun c => ?_,
        fun t _ φ hφ => ?_, fun t _ φ _ hn => ?_⟩
      · show z.1 • γ.1.1 • i.1 = (z * γ.1 * z⁻¹).1 • z.1 • i.1
        simp [smul_smul, mul_assoc]
      · show φ ((X.emb γ.1.1)⁻¹ * ((X.emb z.1)⁻¹ * c)) = φ ((X.emb z.1)⁻¹ * ((X.emb (z * γ.1 * z⁻¹).1)⁻¹ * c))
        simp [mul_assoc]
      · obtain ⟨f, hf, rfl⟩ := pres φ t hφ
        exact (sec _).2 ⟨_, ⟨StrataDevissage.left_coef _ f hf.1, fun a ha => hf.2 _ (ad.left _ hz a ha)⟩, ρψ _ hz f⟩
      · have h0 : φ = 0 := hn
        subst h0; exact rfl
    refine Sys.hom_ext fun s ne f hf => ?_
    show Φ.desc θ (Φ.map Φ _ _ (Φ.of s f)) = C.map C _ _ (Φ.desc θ (Φ.of s f))
    rw [coθ.desc_of hf]
    refine (congrArg (Φ.desc θ) (hq.map_of hf)).trans ?_
    by_cases h : ∃ t : List (VxI F 𝔣), t.map vv = s
    · obtain ⟨t, rfl⟩ := h
      have hf' := hq.sub _ ne f hf
      refine (coθ.desc_of hf').trans ?_
      rw [θv]
      rw [subT] at hf
      rw [hC.map_of (subC t f hf)]
      have e : (t.map ((⟨z.1, hz⟩ : fixAll F) • ·)).map vv =
          (t.map vv).map ((flatB X 𝒮 A₁ A k).act z) := by
        clear hf hf' ne
        induction t with
        | nil => rfl
        | cons i t ih => exact congrArg₂ List.cons rfl ih
      rw [← e, θv]
      exact congrArg _ (ρψ _ hz f)
    · have f0 := off s f hf h
      subst f0
      have θ0 : ∀ u, θ u 0 = 0 := fun u => (coθ.lin u).zero
      have r0 : ((flatB X 𝒮 A₁ A k).ρ z) 0 = 0 := rfl
      refine (congrArg (Φ.desc θ) (show Φ.of (s.map _) ((flatB X 𝒮 A₁ A k).ρ z 0) = 0 by rw [r0]; exact Sys.of_zero)).trans ?_
      rw [map_zero, θ0, map_zero]


end leaf
end ArtinAllFieldsProofs.StrataBlockAnnihilation

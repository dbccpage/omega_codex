import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.GoodPrimes
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Hensel
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.SelmerLine
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.FrobeniusLinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T₀ : F.Lev} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}

theorem exists_level (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (pair : IsPair S ρ χ) (reg : IsReg S ρ χ g)
    (zero : der χ (xi S ρ) 1 = 0) (sm : Smooth χ (xi S ρ)) (good : IsGood S T₀ ρ χ) :
    ∃ T : F.Lev, T₀ ≤ T ∧ IsGood S T ρ χ ∧
      (∀ q : Marked p, q.IsDeep F.G → q.w ∉ T →
        ∃ η : ClassGroupModTorsion (T.add q.w) →* Multiplicative (ZMod p), η (toG _ (Lines.inK F.G q.τ)) ≠ 1) ∧
      ∃ τ : F.G, ρ τ = 1 ∧ toG S τ = 1 ∧ (∃ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), η (toG T τ) ≠ 1) ∧
        ∃ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), η (toG T τ) = 1 ∧ der χ (xi T ρ) (fun h => (η (toG T h)).toAdd) ≠ 0 := by
  classical
  have hSf : S.Full := large.toFull
  have full : ∀ {U : F.Lev}, IsGood S U ρ χ → U.Full := fun hU => BaseChange₃.full_mono hSf hU.toDeepLE
  obtain ⟨q₁, hq₁, hw₁, good₁⟩ := LevelAux.exists_good_prime pair reg good
  obtain ⟨q₂, hq₂, hw₂, good₂⟩ := LevelAux.exists_good_prime pair reg good₁
  refine ⟨(T₀.add q₁.w).add q₂.w, fun v hv => Or.inl (Or.inl hv), good₂, fun q hq hqT => ?_, ?_⟩
  · obtain ⟨ψ, hψ, hu⟩ := LevelAux.exists_unit (full good₂) hq hqT
    obtain ⟨η, hη⟩ := LevelAux.exists_mod hψ
    refine ⟨η, ?_⟩
    rw [hη, Ne, ofAdd_eq_one, ← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hu
  · set T := (T₀.add q₁.w).add q₂.w
    obtain ⟨ψ₁, hψ₁, hu₁⟩ := LevelAux.exists_unit (full good) hq₁ hw₁
    obtain ⟨ψ₂, hψ₂, hu₂⟩ := LevelAux.exists_unit (full good₁) hq₂ hw₂
    have hψ₁T : ψ₁ ∈ T.homs ℤ_[p] := LevelAux.homs_mono (fun v hv => Or.inl hv) hψ₁
    obtain ⟨η₁, hη₁⟩ := LevelAux.exists_mod hψ₁T
    obtain ⟨η₂, hη₂⟩ := LevelAux.exists_mod hψ₂
    have hτ₁I : ((Lines.inK F.G q₁.τ : F.G) : 𝔾 p) ∈ q₁.w.I := by
      rw [Lines.inK_of_mem hq₁.isTau.1.2]; exact hq₁.isTau.1.1
    have hτ₂I : ((Lines.inK F.G q₂.τ : F.G) : 𝔾 p) ∈ q₂.w.I := by
      rw [Lines.inK_of_mem hq₂.isTau.1.2]; exact hq₂.isTau.1.1
    have hS₁ : q₁.w ∉ S := fun h => hw₁ (good.le h)
    have hS₂ : q₂.w ∉ S := fun h => hw₂ (good₁.le h)
    have ρ₁ : ρ (Lines.inK F.G q₁.τ) = 1 := pair.rep.unr _ ⟨_, hS₁, hτ₁I⟩
    have ρ₂ : ρ (Lines.inK F.G q₂.τ) = 1 := pair.rep.unr _ ⟨_, hS₂, hτ₂I⟩
    have G₁ : toG S (Lines.inK F.G q₁.τ) = 1 := LevelAux.toLevelGroup_eq_one_of_mem_inertia hS₁ hτ₁I
    have G₂ : toG S (Lines.inK F.G q₂.τ) = 1 := LevelAux.toLevelGroup_eq_one_of_mem_inertia hS₂ hτ₂I
    have z₁₂ : ψ₁ (Lines.inK F.G q₂.τ) = 0 :=
      (((T₀.add q₁.w).mem_homs_iff_continuous inferInstance).1 hψ₁).2.2 q₂.w hw₂ _ hτ₂I
    obtain ⟨-, ηb, hηb⟩ := good₂.simple pair zero sm
    by_cases h2 : (ηb (toG T (Lines.inK F.G q₂.τ))).toAdd = 0
    · refine ⟨Lines.inK F.G q₂.τ, ρ₂, G₂, ⟨η₂, ?_⟩, ηb, toAdd_eq_zero.1 h2, hηb⟩
      rw [hη₂, Ne, ofAdd_eq_one, ← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hu₂
    · let c : ZMod p := -(ηb (toG T (Lines.inK F.G q₁.τ))).toAdd / (ηb (toG T (Lines.inK F.G q₂.τ))).toAdd
      refine ⟨Lines.inK F.G q₁.τ * Lines.inK F.G q₂.τ ^ c.val, by rw [map_mul, map_pow, ρ₁, ρ₂, one_pow, one_mul],
        by rw [map_mul, map_pow, G₁, G₂, one_pow, one_mul], ⟨η₁, ?_⟩, ηb, ?_, hηb⟩
      · simp only [map_mul, map_pow]
        rw [hη₁, hη₁, z₁₂, map_zero, ofAdd_zero, one_pow, mul_one, Ne, ofAdd_eq_one, ← RingHom.mem_ker,
          PadicInt.ker_toZMod]
        exact hu₁
      · apply toAdd_eq_zero.1
        simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [div_mul_cancel₀ _ h2, add_neg_cancel]

theorem exists_prime (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (pair : IsPair S ρ χ) (reg : IsReg S ρ χ g)
    (sp : (ρ g).charpoly.Splits) (zero : der χ (xi S ρ) 1 = 0) (sm : Smooth χ (xi S ρ)) :
    ∃ (ι₀ ι₁ : Type) (_ : Fintype ι₀) (_ : DecidableEq ι₀) (_ : Fintype ι₁) (_ : DecidableEq ι₁)
      (ρ₀ : MatRep F.G ι₀ O) (ρ₁ : MatRep F.G ι₁ O) (α : O),
      ρ₀.IsRep O S.set ∧ ρ₁.IsRep O S.set ∧ (∀ h, (ρ h).charpoly = (ρ₀ h).charpoly * (ρ₁ h).charpoly) ∧
      (ρ g).charpoly.IsRoot α ∧ ¬ IsUnit (α - 1) ∧ α ≠ χ g ∧
      ∀ T : F.Lev, IsGood S T ρ χ → ∀ τ : F.G, ρ τ = 1 → toG S τ = 1 → ∃ N : ℕ, ∀ (k : ℕ) (χ' : F.G →* Oˣ), 1 ≤ k →
        IsPair T ρ χ' → (∀ h, (χ' h : O) - χ h ∈ maximalIdeal O ^ N) → der χ' (xi T ρ) 1 = 0 →
        χ' (τ * g ^ p ^ k) = α ^ p ^ k → χ' τ ≠ 1 →
        ∃ q : Marked p, q.IsDeep F.G ∧ q.w ∉ T ∧ IsGood S (T.add q.w) ρ χ ∧
          toG T (Lines.inK F.G q.φ) = toG T (τ * g ^ p ^ k) ∧
          (ρ (Lines.inK F.G q.φ)).charpoly.eval (χ' (Lines.inK F.G q.φ) : O) = 0 ∧
          ¬ (ρ₁ (Lines.inK F.G q.φ)).charpoly.IsRoot (χ' (Lines.inK F.G q.φ) : O) ∧ der χ' (xi T ρ₁) 1 ≠ 0 ∧
          ∃ ℓ : ι₀ → FractionRing O, MatRep.Lined O (twFrac ρ₀ χ') E T.set (T.set \ E.P) (fun _ : Fin 1 => q) (fun _ => ℓ) ∧
            MatRep.galVec O (twFrac ρ₀ χ') T.set (T.set \ E.P) (fun _ : Fin 1 => q) (fun _ => ℓ) (Charts.sel Finset.univ) ≠ 0 := by
  classical
  obtain ⟨ι₀, ι₁, _, _, _, _, ρ₀, ρ₁, α, h₀, h₁, prod, k₀, k₁, spans, root₀, lev⟩ :=
    exists_constituent f1 large deep pair reg sp zero sm
  have : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pair.char
  have root : (ρ g).charpoly.IsRoot α := by
    rw [Polynomial.IsRoot, prod, Polynomial.eval_mul, root₀.eq_zero, zero_mul]
  have hα1 := not_isUnit_sub_one pair root
  have hαχ : α ≠ χ g := fun e => reg.ne (e ▸ root.eq_zero)
  refine ⟨ι₀, ι₁, _, _, _, _, ρ₀, ρ₁, α, h₀, h₁, prod, root, hα1, hαχ, ?_⟩
  intro T good τ hτρ hτS
  obtain ⟨assoc, d₁, η, hη⟩ := lev T good
  obtain ⟨N₁, hN₁⟩ := exists_not_mem_pow d₁
  obtain ⟨N₂, hN₂⟩ := exists_not_mem_pow hη
  refine ⟨max N₁ N₂, fun k χ' hk pair' close zero' hγ hτ' => ?_⟩
  obtain ⟨π, hπ⟩ := exists_lower good.le
  have lowS : ∀ h, toG T h = 1 → toG S h = 1 := fun h e => by rw [← hπ, e, map_one]
  have levχ : ∀ h, toG T h = 1 → χ h = 1 := fun h e => pair.level h (lowS h e)
  have d₁' : der χ' (xi T ρ₁) 1 ≠ 0 := fun e => hN₁ (by
    have := der_one_sub_mem pair.char levχ pair'.level pair.small
      (fun h => Ideal.pow_le_pow_right (le_max_left N₁ N₂) (close h)) (xi T ρ₁)
    rwa [e, zero_sub, neg_mem_iff] at this)
  have sm₀' : Smooth χ' (xi T ρ₀) := ⟨η, fun e => hN₂ (by
    have := der_sub_mem pair.char levχ pair'.level pair.small
      (fun h => Ideal.pow_le_pow_right (le_max_right N₁ N₂) (close h)) (xi T ρ₀) η
    rwa [e, zero_sub, neg_mem_iff] at this)⟩
  have z₀' : der χ' (xi T ρ₀) 1 = 0 := by
    obtain ⟨ev, -, hev, -⟩ := pair'.exists_eval le_rfl
    obtain ⟨u, hu⟩ := assoc
    have := congrArg ev hu
    rw [map_mul, map_mul, ← hev, ← hev, ← hev, ← hev, zero', zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right d₁'
  have one := finrank_selmer_eq_one f1 large deep pair good pair' h₀ (fun h => ⟨_, prod h⟩) spans z₀' sm₀'
  have hsub : S.set ⊆ T.set := good.le
  have charF : CharP (FractionRing O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap O (FractionRing O)), pair.char, map_zero])
  have : Infinite O := infinite_of_complete_discreteValuationRing
  have : Infinite (FractionRing O) := Infinite.of_injective _ (IsFractionRing.injective O (FractionRing O))
  have inj := IsFractionRing.injective O (FractionRing O)
  have hrep : (twFrac ρ₀ χ').IsRep O T.set := twFrac_isRep pair.char (h₀.mono hsub) pair'.level pair'.small
  let H : Subgroup F.G := ρ.ker ⊓ ρ₀.ker ⊓ ρ₁.ker ⊓ T.toCl.toMonoidHom.ker ⊓ F.ε.ker
  have memH : ∀ {h : F.G}, h ∈ H ↔ (((ρ h = 1 ∧ ρ₀ h = 1) ∧ ρ₁ h = 1) ∧ T.toCl h = 1) ∧ F.ε h = 1 := Iff.rfl
  have toGH : ∀ h ∈ H, toG T h = 1 := fun h hh => by
    show ClassGroupModTorsion.mk T (T.toCl h) = 1
    rw [(memH.1 hh).1.2, map_one]
  have χ'H : ∀ h ∈ H, χ' h = 1 := fun h hh => pair'.level h (toGH h hh)
  have epsτ : eps p (τ : 𝔾 p) = 1 := cyclotomicCharacter_eq_one_of_toLevelGroup_eq_one hτS
  have comm : ∀ x, τ * x * τ⁻¹ * x⁻¹ ∈ H := fun x => memH.2 ⟨⟨⟨⟨comm_mem_ker ρ hτρ x, comm_mem_ker ρ₀ (k₀ τ hτρ) x⟩,
    comm_mem_ker ρ₁ (k₁ τ hτρ) x⟩, comm_one T.toCl.toMonoidHom τ x⟩, comm_one F.ε τ x⟩
  have hDeepLevelStatement : Lines.IsDeepCoset T.set H (τ * g ^ p ^ k) := by
    refine ⟨fun x hx => memH.2 ⟨⟨⟨⟨pair'.rep.ramKer T.isLevel.stable hx, (h₀.mono hsub).ramKer T.isLevel.stable hx⟩,
      (h₁.mono hsub).ramKer T.isLevel.stable hx⟩, by rw [← cl_coe]; exact cl_eq_one_of_mem_ramKer hx⟩, ?_⟩,
      fun γ' hγ' => (memH.1 hγ').2, ?_⟩
    · exact ((ramKer_le_iff (L := epsKer p) T.isLevel.stable (isClosed_eq (eps p).continuous continuous_const)).2
        (fun w hw g hg => Place.eps_eq_one_of_mem_I (fun h => hw (T.isLevel.pPlaces_subset h)) hg.1) hx)
    · simp [epsτ, show eps p (g : 𝔾 p) = 1 from reg.eps]
  have hMH : ∀ h ∈ H, twFrac ρ₀ χ' h = 1 := fun h hh => by
    rw [twFrac_apply, (memH.1 hh).1.1.1.2, χ'H h hh]; simp
  have hspan : Submodule.span (FractionRing O) (Set.range (twFrac ρ₀ χ')) = ⊤ :=
    R.Nine.span_of_smul (LinearEquiv.refl _ _) spans fun h => ⟨h, _, fun h0 => (χ' h)⁻¹.ne_zero
      (inj (h0.trans (map_zero _).symm)), twFrac_apply ρ₀ χ' h⟩
  have hMτ : twFrac ρ₀ χ' τ = algebraMap O (FractionRing O) (((χ' τ)⁻¹ : Oˣ) : O) • 1 := by
    rw [twFrac_apply, k₀ τ hτρ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hζ : algebraMap O (FractionRing O) (((χ' τ)⁻¹ : Oˣ) : O) ≠ 1 := fun e =>
    hτ' (inv_eq_one.1 (Units.ext (inj (e.trans (map_one _).symm))))
  have hsah := sah_of_central_scalar hspan hMH comm hζ hMτ
  have hTH : ∀ h ∈ H, (twFrac ρ₀ χ').tate O h = 1 := fun h hh => by
    rw [MatRep.tate_apply, hMH _ (inv_mem hh), epsChar_charP pair.char]; simp
  have hspan' : Submodule.span (FractionRing O) (Set.range ((twFrac ρ₀ χ').tate O)) = ⊤ :=
    R.Nine.span_of_smul (Matrix.transposeLinearEquiv ι₀ ι₀ (FractionRing O) (FractionRing O)) hspan
      fun h => ⟨h⁻¹, _, (epsChar _ O (FractionRing O) h⁻¹).ne_zero, by rw [MatRep.tate_apply, inv_inv]; rfl⟩
  have hTτ : (twFrac ρ₀ χ').tate O τ = algebraMap O (FractionRing O) (χ' τ : O) • 1 := by
    rw [MatRep.tate_apply, epsChar_charP pair.char, one_smul, twFrac_apply, map_inv, inv_inv,
      show ρ₀ τ⁻¹ = 1 from (MonoidHom.ker ρ₀).inv_mem (k₀ τ hτρ), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.transpose_smul, Matrix.transpose_one]
  have hζ' : algebraMap O (FractionRing O) (χ' τ : O) ≠ 1 := fun e =>
    hτ' (Units.ext (inj (e.trans (map_one _).symm)))
  have hsah' := sah_of_central_scalar hspan' hTH comm hζ' hTτ
  have sepB : ((ρ₀ g).map (algebraMap O (FractionRing O))).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    have := reg.sep
    rw [prod, Polynomial.map_mul] at this
    exact this.of_mul_left
  have rootB : ((ρ₀ g).map (algebraMap O (FractionRing O))).charpoly.IsRoot (algebraMap O (FractionRing O) α) := by
    rw [Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, root₀.eq_zero, map_zero]
  have h0B : algebraMap O (FractionRing O) α ≠ 0 := fun h0 => hα1 (by
    rw [show α = 0 from inj (h0.trans (map_zero _).symm), zero_sub]; exact isUnit_one.neg)
  obtain ⟨ℓ, hℓ⟩ := exists_isLineMat (p := p) _ sepB rootB h0B k
  have hMγ : twFrac ρ₀ χ' (τ * g ^ p ^ k) =
      (algebraMap O (FractionRing O) α ^ p ^ k)⁻¹ • ((ρ₀ g).map (algebraMap O (FractionRing O))) ^ p ^ k := by
    rw [twFrac_apply, show ρ₀ (τ * g ^ p ^ k) = ρ₀ g ^ p ^ k by rw [map_mul, map_pow, k₀ τ hτρ, one_mul], Matrix.map_pow,
      map_units_inv, hγ, map_pow]
  have h𝒞 := MatRep.seesPairs_coset (A := O) F.odd hrep hDeepLevelStatement hsah hsah' (hMγ ▸ hℓ)
  have free₀ : ∀ v ∈ T.set, ∃ h : F.G, (h : 𝔾 p) ∈ v.D ∧ (1 - twFrac ρ₀ χ' h).det ≠ 0 := fun v hv => by
    obtain ⟨h, hD, hne⟩ := pair'.free v hv
    refine ⟨h, hD, det_one_sub_twFrac_ne_zero fun h0 => hne ?_⟩
    rw [prod, Polynomial.eval_mul, h0, zero_mul]
  have reg₀ : ∀ v ∈ T.set \ E.P, localInv (twFrac ρ₀ χ').lin v = ⊥ := fun v hv => by
    obtain ⟨h, hD, hne⟩ := free₀ v hv.1
    exact localInv_eq_bot' (Place.mem_D.1 hD) hne
  have reg₀' : ∀ v ∈ T.set \ (T.set \ E.P), localInv ((twFrac ρ₀ χ').tate O).lin v = ⊥ := fun v hv => by
    obtain ⟨h, hD, hne⟩ := free₀ v hv.1
    refine localInv_eq_bot' (h := h⁻¹) (inv_smul_eq_iff.2 (Place.mem_D.1 hD).symm) ?_
    rwa [MatRep.tate_apply, epsChar_charP pair.char, one_smul, inv_inv, ← Matrix.transpose_one, ← Matrix.transpose_sub,
      Matrix.det_transpose]
  obtain ⟨q, ⟨h, hH, hq⟩, lined, gv⟩ :=
    exists_line_of_finrank h𝒞 F.odd (IsBalanced.xi F.le T.isLevel) hrep reg₀ reg₀' one
  have hφ : Lines.inK F.G q.φ = h * (τ * g ^ p ^ k) := by rw [hq, Lines.inK_coe]
  have hH' := memH.1 hH
  have ρφ : ρ (Lines.inK F.G q.φ) = ρ g ^ p ^ k := by
    rw [hφ, map_mul, map_mul, hH'.1.1.1.1, hτρ, one_mul, one_mul, map_pow]
  have ρ₁φ : ρ₁ (Lines.inK F.G q.φ) = ρ₁ g ^ p ^ k := by
    rw [hφ, map_mul, map_mul, hH'.1.1.2, k₁ τ hτρ, one_mul, one_mul, map_pow]
  have χ'φ : (χ' (Lines.inK F.G q.φ) : O) = α ^ p ^ k := by
    rw [hφ, map_mul, χ'H h hH, one_mul, hγ]
  have χφ : (χ (Lines.inK F.G q.φ) : O) = (χ g : O) ^ p ^ k := by
    rw [hφ, map_mul, map_mul, levχ h (toGH h hH), pair.level τ hτS, one_mul, one_mul, map_pow, Units.val_pow_eq_pow_val]
  refine ⟨q, lined.new.deep 0, lined.new.not_mem 0, isGood_add pair good (lined.new.deep 0) (lined.new.not_mem 0) ?_ ?_,
    ?_, ?_, ?_, d₁', ℓ, lined, gv⟩
  · rw [hφ, map_mul, map_mul, lowS h (toGH h hH), hτS, one_mul, one_mul]
    intro e
    have h1 := toG_eq_one_iff.1 e
    rw [map_pow] at h1
    exact reg.inf (toG_eq_one_iff.2 (h1.of_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)))
  · rw [ρφ, χφ, eval_charpoly_pow]
    exact pow_ne_zero _ reg.ne
  · rw [hφ, map_mul, toGH h hH, one_mul]
  · rw [ρφ, χ'φ, eval_charpoly_pow, root.eq_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  · rw [ρ₁φ, χ'φ, Polynomial.IsRoot, eval_charpoly_pow]
    refine pow_ne_zero _ (eval_ne_zero_of_sep ?_ root₀.eq_zero)
    rw [← prod]; exact reg.sep

end ArtinAllFieldsProofs.CharacterZeros

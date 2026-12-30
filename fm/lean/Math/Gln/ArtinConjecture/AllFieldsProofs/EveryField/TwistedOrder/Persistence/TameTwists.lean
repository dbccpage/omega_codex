import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.Order
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.WildBalancedCondition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T Z : F.Lev}
open scoped An
variable {ι : 𝕆 R →+* C}

theorem exists_moved (γ : Path 𝒯 t C m) (pt : IsPoint ι) (np : ∃ σ τ, m σ ≠ m τ) :
    ∃ g, 𝒯.d g = 1 ∧ ∀ n > 0, (γ.χ g : C) ^ n ≠ 1 := by
  letI i₁ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  haveI i₂ : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have pt' := (isPoint_restrictToBase₂ pt).1
  obtain ⟨g, hd, hg⟩ := γ.moves pt' np
  refine ⟨g, hd, fun n hn e => ?_⟩
  have h0 := (PowerSeries.isUnit_iff_constantCoeff.1 (hg n hn))
  refine h0.ne_zero ?_
  have : PowerSeries.constantCoeff (γ.tay pt' (Iwasawa.of _ g)) = (γ.χ g : C) := by
    show PowerSeries.constantCoeff (γ.jet fun χ => ev (restrictToBase ι) (Iwasawa.of R g) χ) = _
    rw [Path.jet_zero γ (Torus.holOn_ev pt' _)]
    exact ev_of (p := p) _ g γ.χ
  rw [map_sub, map_pow, this, map_one, e, sub_self]

theorem exists_padicInt_hom_ofAdd_one_eq {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (g : G) :
    ∃ f : Multiplicative ℤ_[p] →ₜ* G, f (.ofAdd 1) = g := IsFiniteZpModule.exists_zpow g

theorem padicInt_hom_eq_one_of_ofAdd_one {f : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]} (h : f (.ofAdd 1) = 1) (a) : f a = 1 := by
  let g : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.toMultiplicative.symm f
  have g1 : g 1 = 0 := congrArg Multiplicative.toAdd h
  suffices ∀ b, g b = 0 from congrArg Multiplicative.ofAdd (this (Multiplicative.toAdd a))
  intro b
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k b)
  have : g b = (p ^ k : ℕ) • g c := by
    rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_comm, hc, map_sub, ← nsmul_one (b.appr k), map_nsmul, g1, nsmul_zero, sub_zero]
  rw [this, nsmul_eq_mul, norm_mul, Nat.cast_pow, PadicInt.norm_p_pow, zero_add]
  exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans hk.le

theorem padicInt_char_pow_ne_one (f : Multiplicative ℤ_[p] →ₜ* (C : Type)ˣ) (h : ∀ n > 0, (f (.ofAdd 1) : C) ^ n ≠ 1) {a : ℤ_[p]} (ne : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    (f (.ofAdd a) : C) ^ n ≠ 1 := by
  intro e
  have cl : IsClosed {x : ℤ_[p] | (f (.ofAdd x) : C) = 1} :=
    isClosed_eq ((Units.continuous_val).comp (f.continuous.comp continuous_ofAdd)) continuous_const
  have hna : (n : ℤ_[p]) * a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') ne
  have mem : (f (.ofAdd ((n : ℤ_[p]) * a)) : C) = 1 := by
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, e]
  have all : ∀ x : ℤ_[p], (f (.ofAdd (x * ((n : ℤ_[p]) * a))) : C) = 1 :=
    fun y => PadicInt.denseRange_natCast.induction_on (p := fun x => (f (.ofAdd (x * ((n : ℤ_[p]) * a))) : C) = 1) y
      (cl.preimage (continuous_id.mul continuous_const)) fun k => by rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, mem, one_pow]
  have := all (((PadicInt.unitCoeff hna)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have key : ((PadicInt.unitCoeff hna)⁻¹ : ℤ_[p]ˣ).1 * ((n : ℤ_[p]) * a) = (p : ℤ_[p]) ^ ((n : ℤ_[p]) * a).valuation := by
    conv_lhs => arg 2; rw [PadicInt.unitCoeff_spec hna]
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [key,  ← Nat.cast_pow, ← nsmul_one, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val] at this
  exact h _ (pow_pos (Fact.out : p.Prime).pos _) this

theorem toCl_onto (T : F.Lev) : Function.Surjective T.toCl := toCl_surjective _ _

theorem exists_tame_moves {W Q : Set (Place p)} (s : Finset T.LevelClassGroup) (h : ∀ z ∈ s, z ∉ MC.tameKer W Q T) :
    ∃ l : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], MC.Tame W Q l ∧ ∀ z ∈ s, l z ≠ 1 := by
  have e1 : ∀ z ∈ s, ∃ l : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], MC.Tame W Q l ∧ l z ≠ 1 := fun z hz => by
    by_contra hh
    push_neg at hh
    exact h z hz (by simp only [MC.tameKer, Subgroup.mem_iInf]; exact fun l hl => hh l hl)
  clear h
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ hz => absurd hz (Finset.notMem_empty _)⟩
  | insert z s hz ih =>
    obtain ⟨l, hl, ls⟩ := ih fun y hy => e1 y (Finset.mem_insert_of_mem hy)
    obtain ⟨l', hl', lz⟩ := e1 z (Finset.mem_insert_self _ _)
    have fin : Set.Finite {n : ℕ | ∃ y ∈ insert z s, (l y * l' y ^ n = 1 ∧ ¬ (l y = 1 ∧ l' y = 1))} := by
      refine ((insert z s).finite_toSet.biUnion (t := fun y => {n : ℕ | l y * l' y ^ n = 1 ∧ ¬ (l y = 1 ∧ l' y = 1)}) fun y _ =>
        Set.Subsingleton.finite fun a ha b hb => ?_).subset fun n ⟨y, hy, hn⟩ => Set.mem_biUnion (Finset.mem_coe.2 hy) hn
      by_cases h1 : l' y = 1
      · exact absurd ⟨by simpa [h1] using ha.1, h1⟩ ha.2
      · have q := congrArg Multiplicative.toAdd (ha.1.trans hb.1.symm)
        rw [toAdd_mul, toAdd_mul, toAdd_pow, toAdd_pow, add_right_inj, nsmul_eq_mul, nsmul_eq_mul] at q
        exact Nat.cast_injective (R := ℤ_[p]) (mul_right_cancel₀ (fun k => h1 (congrArg Multiplicative.ofAdd k)) q)
    obtain ⟨n, hn⟩ := fin.infinite_compl.nonempty
    refine ⟨(⟨l.toMonoidHom * l'.toMonoidHom ^ n, l.continuous.mul (l'.continuous.pow n)⟩ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]), ⟨fun w hw g hg => ?_, fun w hw g hg => ?_⟩, fun y hy e => hn ⟨y, hy, e, ?_⟩⟩
    · show l _ * l' _ ^ n = 1
      rw [hl.triv w hw g hg, hl'.triv w hw g hg, one_pow, one_mul]
    · show l _ * l' _ ^ n = 1
      rw [hl.unr w hw g hg, hl'.unr w hw g hg, one_pow, one_mul]
    · rintro ⟨a, b⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact lz b
      · exact ls y hy a

theorem exists_twists (γ : Path 𝒯 t C m) (pt : IsPoint ι) (np : ∃ σ τ, m σ ≠ m τ) (r : CyclotomicRetraction 𝒯 (Gal.wildLev F) Z T)
    (s : Finset T.LevelClassGroup) (h : ∀ z ∈ s, z ∉ MC.tameKer (Gal.wildLev F).set (Gal.wildLev F).set T) :
    ∃ r' : ℕ → CyclotomicRetraction 𝒯 (Gal.wildLev F) Z T, Tendsto r' atTop (𝓝 r) ∧
      ∀ z ∈ s, ∃ c : C, c ≠ 0 ∧ (∀ n > 0, c ^ n ≠ 1) ∧ ∀ i, (γ.χ ((r' i).1.φ z) : C) = γ.χ (r.1.φ z) * c ^ p ^ i := by
  obtain ⟨g, hd, hg⟩ := exists_moved γ pt np
  obtain ⟨f, hf⟩ := exists_padicInt_hom_ofAdd_one_eq (p := p) g
  obtain ⟨l, hl, ls⟩ := exists_tame_moves s h
  have fd : ∀ a, 𝒯.d (f a) = 1 := padicInt_hom_eq_one_of_ofAdd_one (f := 𝒯.d.comp f.toMonoidHom) (show 𝒯.d (f (.ofAdd 1)) = 1 by rw [hf, hd])
  let τ : T.LevelClassGroup →ₜ* 𝒯.G := f.comp l
  have hτ : ∀ (v : Place p), v ∈ (Gal.wildLev F).set → ∀ (g : F.G), (g : 𝔾 p) ∈ v.D → τ (T.toCl g) = 1 := fun v hv g hg => by
    show f (l (T.toCl g)) = 1
    rw [hl.triv v hv g hg, map_one]
  let rr : ℕ → CyclotomicRetraction 𝒯 (Gal.wildLev F) Z T := fun i =>
    ⟨⟨(⟨r.1.φ.toMonoidHom * τ.toMonoidHom ^ p ^ i, r.1.φ.continuous.mul (τ.continuous.pow _)⟩ : T.LevelClassGroup →ₜ* 𝒯.G), fun g => by
        show r.1.φ _ * τ _ ^ p ^ i = _
        rw [r.1.here, hτ (B.place u.emb) (B.place_mem _) _ (B.mem_D.2 ⟨_, rfl⟩), one_pow, mul_one],
      ⟨fun v hv g hg => by
        show r.1.φ _ * τ _ ^ p ^ i = 1
        rw [r.1.away.triv v hv g hg, hτ v hv.1 g hg, one_pow, mul_one],
       fun v hv => absurd hv (Set.notMem_empty v)⟩⟩, fun g => by
      show 𝒯.d (r.1.φ _ * f (l _) ^ p ^ i) = _
      rw [map_mul, map_pow, fd, one_pow, mul_one, r.2]⟩
  refine ⟨rr, ?_, fun z hz => ⟨γ.χ (τ z), Units.ne_zero _, fun n hn => ?_, fun i => ?_⟩⟩
  · refine tendsto_subtype_rng.2 ((Topology.IsInducing.induced _).tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun z => ?_))
    show Tendsto (fun i => r.1.φ z * f (l z) ^ p ^ i) atTop (𝓝 (r.1.φ z))
    have ht : Tendsto (fun i : ℕ => (p ^ i : ℕ) • Multiplicative.toAdd (l z)) atTop (𝓝 0) := by
      simp only [nsmul_eq_mul, Nat.cast_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.norm_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)))).mul_const (Multiplicative.toAdd (l z))
    simpa using ((f.continuous.tendsto _).comp ((continuous_ofAdd.tendsto _).comp ht)).const_mul (r.1.φ z) |>.congr fun i => by
      simp [← map_pow, ← toAdd_pow, ← Nat.cast_pow, ← nsmul_eq_mul]
  · exact padicInt_char_pow_ne_one (γ.χ.comp f) (fun k hk => by show (γ.χ (f _) : C) ^ k ≠ 1; rw [hf]; exact hg k hk) (a := Multiplicative.toAdd (l z))
      (fun e => ls z hz (congrArg Multiplicative.ofAdd e)) hn
  · show ((γ.χ (r.1.φ z * τ z ^ p ^ i) : (C : Type)ˣ) : C) = _
    rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]

end ArtinAllFieldsProofs.RetractionTameTwist

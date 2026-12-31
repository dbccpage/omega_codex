import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Matrix
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GammaCaseSystemMember
open SystemCharacterData
variable {S : Sys} {F k M : Fld} {t v : S.E} {b b' : ℤ} {c : G} {δ δ' : M} {χ : G → M} {n : ℕ} {l : ℕ} [Fact l.Prime]
def U (F : Fld) (v : S.E) (g : G) : S.E := if g ∈ Gal F then 1 else v
def ka (F : Fld) (c : G) (δ' : M) (χ : G → M) (g : G) : M := if g ∈ Gal F then χ g else χ (c * g) * δ'⁻¹
def A0 (F : Fld) (v : S.E) (l : ℕ) [Fact l.Prime] (g : G) : SquareMatrix₄ 4 ℤ_[l] := S.τ l (U F v g) * (S.ρ l g).val
structure IsSystemMemberAt (F : Fld) (t v : S.E) (b : ℤ) (c : G) (δ δ' : M) (χ : G → M) (lam : M →+* ℚ_[l]) (β : ℤ_[l]) (κ : G → ℤ_[l])
    (j : Matrix (Fin 4) (Fin 2) ℤ_[l]) (p : Matrix (Fin 2) (Fin 4) ℤ_[l]) (s : G →* SquareMatrix₄ 2 ℤ_[l]) : Prop where
  hβ : (β : ℚ_[l]) = lam δ
  hκ : ∀ g, (κ g : ℚ_[l]) = lam (ka F c δ' χ g)
  bb : β ^ 2 = b
  pj : p * j = 1
  jp : (2 * β) • (j * p) = β • (1 : SquareMatrix₄ 4 ℤ_[l]) + S.τ l t
  tj : S.τ l t * j = β • j
  eq : ∀ g, (κ g • A0 F v l g) * j = j * s g

theorem mem_bot (g : G) : g ∈ Gal (⊥ : Fld) := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx; exact g.commutes q

theorem two (q : IsQuadraticExtensionFld ⊥ F) (g h : G) : g ∉ Gal F → h ∉ Gal F → g * h ∈ Gal F := q.two _ (mem_bot _) _ (mem_bot _)

theorem rmul (o : S.SystemConsequences) (g h : G) : (S.ρ l (g * h)).val = (S.ρ l g).val * (S.ρ l h).val := by
  rw [o.hom l g trivial h trivial]; rfl

theorem system_rho_one (o : S.SystemConsequences) : (S.ρ l 1).val = 1 := by
  have := o.hom l 1 trivial 1 trivial
  rw [mul_one, left_eq_mul] at this; rw [this]; rfl

theorem lift {z : ℚ_[l]} {m : ℕ} (hm : 0 < m) {w : ℤ} (h : z ^ m = w) : ∃ y : ℤ_[l], (y : ℚ_[l]) = z :=
  ⟨⟨z, (pow_le_one_iff_of_nonneg (norm_nonneg z) hm.ne').1 (by rw [← norm_pow, h]; exact Padic.norm_int_le_one w)⟩, rfl⟩

theorem tA (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n) (g : G) : S.τ l t * A0 F v l g = A0 F v l g * S.τ l t := by
  have := o.eqv l g t
  unfold A0 U
  split_ifs with h
  · rw [D.pos g h] at this; simpa using this
  · rw [D.neg g h] at this
    rw [mul_assoc, ← this, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_neg, D.vt, neg_neg]

theorem con (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n) (lam : M →+* ℚ_[l]) (hu : IsUnit ((2 * b * b' : ℤ) : ℤ_[l])) :
    ∃ β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s := by
  have inj : Function.Injective ((↑) : ℤ_[l] → ℚ_[l]) := Subtype.val_injective
  have cc := TotallyRealModularity.SmoothingRotationAverages.cc_sq D.cc
  obtain ⟨β, hβ⟩ := lift (z := lam δ) two_pos (w := b) (by rw [← map_pow, D.dd, map_intCast])
  obtain ⟨γ, hγ⟩ := lift (z := lam δ') two_pos (w := b') (by rw [← map_pow, D.dd', map_intCast])
  choose x hx using fun g => lift (z := lam (χ g)) D.n0 (w := 1) (by rw [← map_pow, D.pw]; simp)
  have bb : β ^ 2 = b := inj (by push_cast; rw [hβ, ← map_pow, D.dd, map_intCast])
  have gg : γ ^ 2 = b' := inj (by push_cast; rw [hγ, ← map_pow, D.dd', map_intCast])
  push_cast at hu
  rw [← bb, ← gg] at hu
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have hγ' : (u * (2 * β ^ 2 * γ)) * γ = 1 := by rw [← hu]; ring
  have hβ' : (u * (β * γ ^ 2)) * (2 * β) = 1 := by rw [← hu]; ring
  generalize u * (2 * β ^ 2 * γ) = γ' at hγ'
  generalize u * (β * γ ^ 2) = β' at hβ'
  have tt : S.τ l t * S.τ l t = (β ^ 2) • 1 := by rw [← map_mul, D.st.2.1, bb, map_intCast, ← zsmul_one, Int.cast_smul_eq_zsmul]
  have vv : S.τ l v * S.τ l v = (γ ^ 2) • 1 := by rw [← map_mul, D.sv.2.1, gg, map_intCast, ← zsmul_one, Int.cast_smul_eq_zsmul]
  obtain ⟨j, p, pj, jp⟩ := split (β' • (β • (1 : SquareMatrix₄ 4 ℤ_[l]) + S.τ l t))
    (by simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, tt, one_mul, mul_one]
        match_scalars <;> [linear_combination (β' * β) * hβ'; linear_combination β' * hβ'])
    (by simp only [trace_smul, trace_add, D.st.2.2, trace_one, smul_eq_mul, Fintype.card_fin]
        push_cast; linear_combination 2 * hβ')
  have pr : ∀ B : Matrix (Fin 4) (Fin 2) ℤ_[l], S.τ l t * B = β • B → j * (p * B) = B := fun B h => by
    rw [← Matrix.mul_assoc, jp, Matrix.smul_mul, Matrix.add_mul, h, Matrix.smul_mul, Matrix.one_mul]
    match_scalars; linear_combination hβ'
  have tj : S.τ l t * j = β • j := by
    have : S.τ l t * (j * p) = β • (j * p) := by
      simp only [jp, mul_smul_comm, mul_add, tt, mul_one]
      match_scalars <;> ring
    rw [← Matrix.mul_one j, ← pj, ← Matrix.mul_assoc j, ← Matrix.mul_assoc, this, Matrix.smul_mul]
  let κ : G → ℤ_[l] := fun g => if g ∈ Gal F then x g else x (c * g) * γ'
  have hκ : ∀ g, (κ g : ℚ_[l]) = lam (ka F c δ' χ g) := fun g => by
    simp only [κ, ka]
    split_ifs
    · exact hx g
    · rw [map_mul, map_inv₀, ← hγ, ← hx, PadicInt.coe_mul, eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg _ hγ' :
        (γ' : ℚ_[l]) * γ = 1)]
  have xm : ∀ g ∈ Gal F, ∀ h ∈ Gal F, x (g * h) = x g * x h := fun g hg h hh =>
    inj (by push_cast; rw [hx, hx, hx, D.hom g hg h hh, map_mul])
  have x1 : x 1 = 1 := inj (by rw [hx, (D.triv 1 (one_mem _)).1]; simp)
  have tb : ∀ g, S.τ l t * (A0 F v l g * j) = β • (A0 F v l g * j) := fun g => by
    rw [← Matrix.mul_assoc, tA o D, Matrix.mul_assoc, tj, Matrix.mul_smul]
  let s : G → SquareMatrix₄ 2 ℤ_[l] := fun g => κ g • (p * (A0 F v l g * j))
  have sm : ∀ g h, s g * s h = (κ g * κ h) • (p * (A0 F v l g * A0 F v l h * j)) := fun g h => by
    simp only [s, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, pr _ (tb h), smul_smul, mul_comm]
  have vc : S.τ l v * (S.ρ l c).val = (S.ρ l c).val * S.τ l v := by simpa [D.cv] using o.eqv l c v
  have s1 : s 1 = 1 := by simp [s, κ, A0, U, x1, system_rho_one o, pj]
  have hom := ext_hom (Gal F) c s cc D.cF (two D.qd) (fun g h hh => by
      rw [sm]
      by_cases hg : g ∈ Gal F
      · simp [s, κ, A0, U, hg, hh, mul_mem hg hh, xm g hg h hh, rmul o]
      · have : g * h ∉ Gal F := fun e => hg ((mul_mem_cancel_right hh).1 e)
        simp only [s, κ, A0, U, if_neg hg, if_pos hh, if_neg this, ← mul_assoc, xm _ (two D.qd _ _ D.cF hg) h hh, rmul o,
          map_one, mul_one, mul_right_comm _ γ'])
    (by
      have : A0 F v l c * A0 F v l c = (γ ^ 2) • 1 := by
        simp only [A0, U, if_neg D.cF]
        rw [mul_assoc, ← mul_assoc (S.ρ l c).val, ← vc, mul_assoc, ← rmul o, cc, system_rho_one o, mul_one, vv]
      rw [sm, this, s1]
      simp only [κ, if_neg D.cF, cc, x1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, pj]
      match_scalars; linear_combination (γ' * γ + 1) * hγ')
    (fun g hg => by
      obtain ⟨m, a, y, m0, e1, e2⟩ := D.rel g hg
      have h1 : g * c ∉ Gal F := fun e => D.cF ((mul_mem_cancel_left hg).1 e)
      have h2 : c * g * c ∈ Gal F := by rw [mul_assoc]; exact two D.qd _ _ D.cF h1
      have e3 : m * x (c * g * c) = x g * (a + y * β) := inj (by
        push_cast; rw [hx, hx, hβ]; simpa using congrArg lam e2)
      have e4 : A0 F v l c * A0 F v l (c * g * c) = A0 F v l (g * c) := by
        simp only [A0, U, if_neg D.cF, if_neg h1, if_pos h2, map_one, one_mul]
        rw [mul_assoc, ← rmul o, mul_assoc c g, ← mul_assoc c c, cc, one_mul]
      have e5 : (m : ℤ_[l]) • (A0 F v l g * A0 F v l c) =
          (a : ℤ_[l]) • A0 F v l (g * c) + (y : ℤ_[l]) • (S.τ l t * A0 F v l (g * c)) := by
        simp only [A0, U, if_neg D.cF, if_neg h1, if_pos hg, map_one, one_mul, Int.cast_smul_eq_zsmul]
        rw [← mul_assoc, ← o.eqv, mul_assoc, ← rmul o, ← smul_mul_assoc, ← map_zsmul, e1]
        simp [add_mul, mul_assoc]
      refine smul_right_injective _ (Int.cast_ne_zero.2 m0 : (m : ℤ_[l]) ≠ 0) ?_
      simp only [sm, e4]
      rw [smul_comm, ← Matrix.mul_smul, ← Matrix.smul_mul (m : ℤ_[l]), e5, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, tb]
      simp only [κ, if_pos hg, if_pos h2, Matrix.mul_add, Matrix.mul_smul]
      match_scalars; linear_combination -(if c ∈ Gal F then x c else x (c * c) * γ') * e3)
  refine ⟨β, κ, j, p, ⟨⟨s, s1⟩, hom⟩, hβ, hκ, bb, pj, ?_, tj, fun g => ?_⟩
  · rw [jp, smul_smul, mul_comm, hβ', one_smul]
  · show _ = j * s g
    simp only [s]
    rw [Matrix.mul_smul, pr _ (tb g), Matrix.smul_mul]

end GammaCaseSystemMember
end AbelianSurfaceModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule (SplC ez)
open EllipticTateModule.SolubleExtensionBadPlaces
open TotallyRealModularity.SmoothingRotationAverages
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary

theorem solubleTowerTwoPrimes_holds : SolubleTowerTwoPrimes := by
  intro l p F F' N₀ U B lp pp l2 tF' gF uF' fN hU iU
  have hF : TR F := tr_le gF.1 tF'
  have fF := hF.1
  let Bp : Finset ℕ := (insert p (insert l B)).filter Nat.Prime
  have mL : l ∈ Bp := Finset.mem_filter.2 ⟨by simp, lp⟩
  have mP : p ∈ Bp := Finset.mem_filter.2 ⟨by simp, pp⟩
  obtain ⟨d, δ, dp, ld, d7, dδ, spE, inE⟩ := exD Bp l
  obtain ⟨d₁, δ₁, d1p, dd, -, dδ₁, spE₁, inE₁⟩ := exD Bp d
  set E₀ := IntermediateField.adjoin ℚ {δ} with hE₀
  set x := δ * δ₁ with hx
  have x2 : x ^ 2 = ((d * d₁ : ℕ) : Qb) := by rw [hx, mul_pow, dδ, dδ₁]; push_cast; ring
  have dpos : 0 < d * d₁ := Nat.mul_pos dp.pos d1p.pos
  have δ₁0 : δ₁ ≠ 0 := fun z => by
    rw [z] at dδ₁
    have : (d₁ : Qb) = 0 := by simpa using dδ₁.symm
    exact d1p.ne_zero (by exact_mod_cast this)
  obtain ⟨X, fX, gX, NX⟩ := exX F N₀ fF fN
  obtain ⟨K₁, s₁, t₁, h₁⟩ := exK (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) hF fX gX U Bp
    (fun p hp => (Finset.mem_filter.1 hp).2) iU
  set K₀ := F' ⊔ IntermediateField.adjoin ℚ {x} with hK₀
  have t₀ : TR K₀ := (EllipticTateModule.InertPlaceTraceZero.quadratic_adjoin_sqrt_imaginary_or_real F' (d * d₁) x tF' dpos).2 x2
  have tK : TR (K₀ ⊔ K₁) := tr_sup t₀ t₁
  have gK₀ : GalOver F K₀ := ⟨gF.1.trans le_sup_left, fun g hg k hk => by
    obtain ⟨k1, k2⟩ := mem_Gal_sup.1 hk
    exact mem_Gal_sup.2 ⟨gF.2 g hg k k1, mem_Gal_adjoin.2 (conj_x x2 g k (mem_Gal_adjoin.1 k2))⟩⟩
  have mK : ∀ {g : G}, g ∈ Gal F' → g δ = δ → g δ₁ = δ₁ → g ∈ Gal K₁ → g ∈ Gal (K₀ ⊔ K₁) := fun a b c e =>
    mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨a, mem_Gal_adjoin.2 (by rw [hx, map_mul, b, c])⟩, e⟩
  have sp : ∀ {P : Ideal Zb}, P.IsMaximal → ¬ Off Bp P → Dec P ≤ Gal E₀ ∧ Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ₁}) :=
    fun {P} hP o => by
    simp only [Off, not_forall, not_not] at o
    obtain ⟨q, hq, hq', hqP⟩ := o
    exact ⟨spE q hq hq' P hP hqP, spE₁ q hq hq' P hP hqP⟩
  have oB : ∀ {P : Ideal Zb}, ¬ Off B P → ¬ Off Bp P := fun o o' =>
    o fun q hq h => o' q (Finset.mem_filter.2 ⟨by simp [hq], h⟩) h
  refine ⟨K₀ ⊔ K₁, E₀, galOver_sup gK₀ (WeilDeligneTheory.SolStep.galOver s₁), le_sup_left.trans le_sup_left,
    bs tK ⟨d, δ, d7, dδ, rfl⟩ (fun P hP g hg => ?_) ⟨d * d₁, x, not_sq dp d1p dd.ne, ?_, x2⟩, fun P hP hl g hg => ?_,
    fun P hP hl => spE l mL lp P hP hl, fun P hP hl => spE p mP pp P hP hl, fun P hP hl g hg => ?_, fun P hU' g hg => ?_⟩
  · by_cases hd : (d : Zb) ∈ P
    · have h1 : (d₁ : Zb) ∉ P := fun c => two_primes hP dp d1p dd.ne hd c
      have e1 : g δ₁ = δ₁ := mem_Gal_adjoin.1 (inE₁ P hP h1 hg.1)
      have e2 : g x = x := mem_Gal_adjoin.1 (mem_Gal_sup.1 (mem_Gal_sup.1 hg.2).1).2
      rw [hx, map_mul, e1] at e2
      exact mem_Gal_adjoin.2 (mul_right_cancel₀ δ₁0 e2)
    · exact inE P hP hd hg.1
  · exact (le_sup_left : K₀ ≤ K₀ ⊔ K₁) ((le_sup_right : _ ≤ K₀) (IntermediateField.mem_adjoin_simple_self ℚ x))
  · have h0 : (d : Zb) ∉ P := fun c => two_primes hP lp dp ld.ne hl c
    have h1 : (d₁ : Zb) ∉ P := fun c => two_primes hP lp d1p (ld.trans dd).ne hl c
    have hu : P ∉ U := fun c => (hU P c).2.1 hl
    have e := (h₁ P hP fun o => o l mL lp hl).2 hu
    have gF' : g ∈ Gal F' := uF' P hP hl hg
    have : g ∈ loc K₁ P := e ▸ ⟨Ine_le_Dec P hg, Gal_anti gF.1 gF'⟩
    exact mK gF' (mem_Gal_adjoin.1 (inE P hP h0 hg)) (mem_Gal_adjoin.1 (inE₁ P hP h1 hg)) this.2
  · have o : ¬ Off Bp P := fun o => o p mP pp hl
    have hu : P ∉ U := fun c => (hU P c).2.2.1 hl
    have e := (h₁ P hP o).2 hu
    have : g ∈ loc K₁ P := e ▸ ⟨hg.1, Gal_anti gF.1 hg.2⟩
    obtain ⟨a, b⟩ := sp hP o
    exact mK hg.2 (mem_Gal_adjoin.1 (a hg.1)) (mem_Gal_adjoin.1 (b hg.1)) this.2
  · obtain ⟨hP, -, -, o⟩ := hU P hU'
    have e := (h₁ P hP (oB o)).1 hU'
    have k1 : g ∈ loc K₁ P := ⟨hg.1, (mem_Gal_sup.1 hg.2).2⟩
    rw [e] at k1
    exact ⟨Gal_anti NX k1.2, (sp hP (oB o)).1 hg.1⟩

namespace DetOverCyclotomicCharacter
variable {l : ℕ} [Fact l.Prime]
def th (s : Rep 2 ℤ_[l]) (g : G) : ℤ_[l]ˣ := Matrix.GeneralLinearGroup.det (s g) * (ez l g)⁻¹
lemma th_one (s : Rep 2 ℤ_[l]) (g : G) : th s g = 1 ↔ (s g).val.det = ez l g := by
  rw [th, mul_inv_eq_one, Units.ext_iff]; rfl
lemma th_hom {H : Subgroup G} {s : Rep 2 ℤ_[l]} (h : IsHom H s) : IsHom H (th s) := fun a ha b hb => by
  simp only [th, h a ha b hb, map_mul, EllipticTateModule.ComplexConjugationCMFields.padicCyclotomic_mul₂, mul_inv]
  exact mul_mul_mul_comm _ _ _ _
end DetOverCyclotomicCharacter

open DetOverCyclotomicCharacter in
theorem ker : Ker := by
  intro l _ k k' s tk' kk' hs hd
  let f : Gal k →* ℤ_[l]ˣ := MonoidHom.mk' (fun g => th s g) fun a b => th_hom hs a a.2 b b.2
  let H : Subgroup G := f.ker.map (Gal k).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal k ∧ th s g = 1 := fun g => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨g, a⟩, b, rfl⟩
  have := tk'.1
  have le : Gal k' ≤ H := fun g hg => (mH g).2 ⟨Gal_anti kk' hg, (th_one s g).2 (hd g hg)⟩
  obtain ⟨E, fE, eE⟩ := TotallyRealModularity.SLTwoPerfect.fix H le
  have kE : k ≤ E := TotallyRealModularity.SLTwoPerfect.gal_le (by rw [eE]; exact fun g hg => ((mH g).1 hg).1)
  have e2 : (Gal E).subgroupOf (Gal k) = f.ker := by
    rw [eE]; exact Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  refine ⟨E, TotallyRealModularity.SLTwoPerfect.gal_le (eE ▸ le), ⟨kE, fE, ?_⟩, fun g => ?_⟩
  · rw [e2]
    exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective f)⟩
  · rw [eE, mH, th_one]

end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end

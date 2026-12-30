import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.IrreducibilityCorollary
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.ReductionFieldOfDefinition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ProgressionWeights
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.IrreducibleReductionStatement
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open scoped Matrix

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers
variable {l : ℕ} [Fact l.Prime]

theorem eq_zero_of_forall_mem_span_prime_pow (x : Ol l) (h : ∀ j : ℕ, x ∈ Ideal.span {(l : Ol l) ^ j}) : x = 0 := by
  by_contra hx
  have hx' : (x : Ql l) ≠ 0 := fun e => hx (Subtype.ext e)
  have hpos : 0 < ‖(x : Ql l)‖ := norm_pos_iff.2 hx'
  have hl := LocalLiftingRing.norm_l (l := l)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos hl
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (h j)
  have : (x : Ql l) = (y : Ql l) * (l : Ql l) ^ j := by
    rw [← hy]; simp
  have hy1 : ‖(y : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2
  have : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ j := by
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hy1
  linarith


theorem aeval_prod_one {A : Type} [CommRing A] {a s : ℕ} (M : Matrix (Fin a) (Fin a) A) (I : Finset (Fin s)) :
    aeval M (∏ j ∈ I, (X - C ((fun _ => (1 : A)) j))) = (M - 1) ^ I.card := by
  simp [Finset.prod_const]

theorem sum_blk {a : ℕ} (β : SymplecticTransfer.Blocks a) {m : ℕ} (f : Fin a → Fin m) (hf : ∀ i, (f i : ℕ) = β.blk i) :
    ∑ j : Fin m, (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card = a := by
  have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ext i; simp [Fin.ext_iff, hf]

theorem jordanTypeEquations_of {a : ℕ} (β : SymplecticTransfer.Blocks a) (σ : Matrix (Fin a) (Fin a) (Ol l))
    (h : ∀ j : ℕ, tyI (fun j : Fin a => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card)
      (fun _ => (1 : Ol l)) σ ≤ Ideal.span {(l : Ol l) ^ j})
    (b : Fin β.r → ℕ) (hb : ∀ j : Fin β.r, AutomorphicTensorProduct.sz β j = b j) :
    JordanTypeEquations b (fun _ => (1 : Ql l)) (σ.map (algebraMap (Ol l) (Ql l))) := by
  set n' : Fin a → ℕ := fun j : Fin a => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card with hn'
  have g0 : ∀ r ∈ ({r | ∃ i, r = (σ.charpoly - ∏ j, (X - C ((fun _ => (1 : Ol l)) j)) ^ n' j).coeff i} ∪
      {r | ∃ (I : Finset (Fin a)) (f g : Fin (a - ∑ j ∈ I, n' j + 1) → Fin a),
        r = ((aeval σ (∏ j ∈ I, (X - C ((fun _ => (1 : Ol l)) j)))).submatrix f g).det}), r = 0 :=
    fun r hr => eq_zero_of_forall_mem_span_prime_pow r fun j => h j (Ideal.subset_span hr)
  have hr : β.r ≤ a := by simpa using Fintype.card_le_of_surjective _ β.surj
  have hsa : ∑ j, n' j = a := sum_blk β (fun i => Fin.castLE hr (β.blk i)) (fun i => rfl)
  have hsb : ∑ j, b j = a := by
    refine Eq.trans ?_ (sum_blk β (fun i => β.blk i) (fun i => rfl))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hb j]; rfl
  have hcp : σ.charpoly = (X - C 1) ^ a := by
    have : σ.charpoly = ∏ j, (X - C ((fun _ => (1 : Ol l)) j)) ^ n' j := by
      rw [← sub_eq_zero]; refine Polynomial.ext fun i => ?_
      simpa using g0 _ (Or.inl ⟨i, rfl⟩)
    rw [this, Finset.prod_pow_eq_pow_sum, hsa]
  refine ⟨?_, fun I => ?_⟩
  · rw [Matrix.charpoly_map, hcp, Finset.prod_pow_eq_pow_sum, hsb]
    simp
  · set I' : Finset (Fin a) := I.map (Fin.castLEEmb hr)
    have hc : I'.card = I.card := Finset.card_map _
    have hs : ∑ j ∈ I', n' j = ∑ j ∈ I, b j := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hb j]; simp [hn', AutomorphicTensorProduct.sz]
    rw [← hs, aeval_prod_one]
    intro f g
    have e0 := g0 _ (Or.inr ⟨I', f, g, rfl⟩)
    rw [aeval_prod_one, hc] at e0
    have : (σ.map (algebraMap (Ol l) (Ql l)) - 1) ^ I.card = ((σ - 1) ^ I.card).map (algebraMap (Ol l) (Ql l)) := by
      rw [show σ.map (algebraMap (Ol l) (Ql l)) = (algebraMap (Ol l) (Ql l)).mapMatrix σ from rfl,
        ← map_one (algebraMap (Ol l) (Ql l)).mapMatrix, ← map_sub, ← map_pow]; rfl
    rw [this, Matrix.submatrix_map]
    have := RingHom.map_det (algebraMap (Ol l) (Ql l)) (((σ - 1) ^ I.card).submatrix f g)
    rw [e0, map_zero] at this
    exact this.symm

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem isDominantConjSelfDualWeight_zero {K : Fld} {a : ℕ} : IsDominantConjSelfDualWeight (0 : (K →+* ℂ) → Fin a → ℤ) := fun _ => ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩

theorem isTameChar_one {K : Fld} [NumberField K] {w : Pl K} {l : ℕ} [Fact l.Prime] :
    IsTameChar w (fun _ : Fv w => (1 : Ql l)) := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩

theorem blk_lt {n : ℕ} (β : SymplecticTransfer.Blocks n) (i : Fin n) : (β.blk i : ℕ) < n :=
  lt_of_lt_of_le (β.blk i).isLt (by simpa using Fintype.card_le_of_surjective _ β.surj)

theorem irr_red {l n : ℕ} [Fact l.Prime] {K : Fld} {R : Rep n (Ol l)} {D : Set (Ideal Zb)}
    (hT : PolarisedDeformation.Two D ∅) (hDiv : ∀ P' ∈ D, PolarisedDeformation.DivAt False K P' R R) : Irr (Gal K) (red R) := by
  obtain ⟨P₁, hP₁, -⟩ := hT
  obtain ⟨k', hsh, -⟩ := hDiv P₁ hP₁
  exact (irr_of_shape hsh).mono inf_le_right

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem step1 (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hI : T.InterpolationModPower) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) (hGl : BaseChangeAndInduction.Glob)
    {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb} (hP : P.IsMaximal) (β : SymplecticTransfer.Blocks n) (k : ℕ)
    (hRg : PolarisedDeformation.Rg π) (hW : π.Wt 0) (hAtt : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) R) (hln : n < l)
    (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) (hTwo : PolarisedDeformation.Two D ∅) (hSc : ∀ P' ∈ D, PolarisedDeformation.IsSupercuspidalAt₂ π P') (hIrr : Irr (Gal K) (red R))
    (hPD : P ∉ D) (hlP : (l : Zb) ∉ P) (hsP : PolarisedDeformation.Spl K P)
    (hfix : AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt K P hP).v) (AutomorphicTensorProduct.Par _ β))
    (hq : Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal ≡ 1 [MOD l ^ k]) :
    ∀ g ∈ Ine P ⊓ Gal K, tyI (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card)
      (fun _ => (1 : Ol l)) (R g).val ≤ Ideal.span {(l : Ol l) ^ (k - 1)} := by
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨B, hB⟩ := (hLo n K π P hn0 hRg.fd hunit).2.2.1
  obtain ⟨S⟩ := setup_ex hD hTwo hP hPD hlP hsP B
  obtain ⟨wP, hwP⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
  have hapP : ∀ w ∈ S.Q, Apart (PolarisedDeformation.kp K) w wP := fun w hw => hwP ▸ S.apP w hw
  have hgdP : Gd (PolarisedDeformation.kp K) S.T wP := hwP ▸ S.gdP
  have hgdP0 : Gd (PolarisedDeformation.kp K) S.T₀ wP := hwP ▸ S.good_basePlace
  have hsph : ∀ w'' : Pl K, Gd (PolarisedDeformation.kp K) S.T₀ w'' → Apart (PolarisedDeformation.kp K) w'' wP →
      (∀ q ∈ S.Q, Apart (PolarisedDeformation.kp K) w'' q) → ∀ P'', Ov w'' P'' → Off B P'' := hwP ▸ S.sph
  have hfix' : AutomorphicRepresentationsGL.Fixes (π.loc wP) (AutomorphicTensorProduct.Par wP β) := hwP ▸ hfix
  have hovP : Ov wP P := hwP ▸ liesOver_place₂ hP
  have hq' : Ideal.absNorm wP.asIdeal ≡ 1 [MOD l ^ k] := hwP ▸ hq
  have hT₀ : ∀ P' ∈ S.T₀, P'.IsMaximal ∧ PolarisedDeformation.Spl K P' ∧ (l : Zb) ∉ P' ∧ PolarisedDeformation.IsSupercuspidalAt₂ π P' := fun P' h =>
    ⟨hD.max P' (S.sub P' h), hD.spl P' (S.sub P' h), hD.ne P' (S.sub P' h), hSc P' (S.sub P' h)⟩
  have hne : S.T₀.Nonempty := by obtain ⟨P₁, h, -⟩ := S.far; exact ⟨P₁, h⟩
  obtain ⟨𝒢, h𝒢⟩ := hUD l n K ι S.T₀ π hRg.odd hRg.one hRg.fd S.reps hne hRg.conjSelfDual₂
    (fun P' h => (hT₀ P' h).2)
  obtain ⟨𝒟⟩ := h𝒢 0 isDominantConjSelfDualWeight_zero (Or.inl rfl)
  have hm : ∀ w : Pl K, ∃ m, ∀ m', m ≤ m' → ∀ ψ : Gv w n → ℂ, (∀ g, ψ g = 1) →
      Iso (π.loc w).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m') ψ ≠ ⊥ := fun w => iso_deep (hGl K n π w hn0).1
  choose mf hmf using hm
  set M := 1 + S.Q.sup mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hMw : ∀ w ∈ S.Q, mf w ≤ M := fun w hw => (Finset.le_sup hw).trans (Nat.le_add_left _ _)
  set J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) M
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E, hE₁E, hE, hOver⟩ := exists_over K hfd hAtt.1 E₁ hE₁
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE₁E this.1, this.2⟩
  have hsm := small 𝒢 E S.Q S.gd hM1 S.w₀Q S.l₀
  obtain ⟨D', hDi, hDp, hη⟩ := hAO l n K ι S.T₀ S.T π 𝒢 𝒟 S.Q J E hRg.odd hRg.one hRg.fd hunit
    (fun P' h => ⟨(hT₀ P' h).1, (hT₀ P' h).2⟩) S.far S.out S.maxT hE hρE hsm S.gd
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) S.T₀ S.Q J (fun w g => (((fun _ _ => (1 : OE E)) : ∀ w : Pl K, Gv w n → OE E) w g : Ql l)) := by
    refine ⟨fun w hw => ⟨S.gd w hw, principalCongruenceSubgroupGL_le_Kx M, by simp, fun _ _ _ _ => by simp, M, principalCongruence_le_principalCongruenceGL M, fun _ _ => by simp⟩,
      S.pw⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (fun _ _ => 1) hAdm
  obtain ⟨x₀, hx₀⟩ := 𝒟.desc π ⟨hRg.conjSelfDual₂, hW, fun P' hP' hs => (hRg.gd P' hP').resolve_left hs,
    fun P' hP' _ => unramifiedTwist_refl π hP'⟩
  set x := e.symm x₀
  have hex : e x = x₀ := e.apply_symm_apply x₀
  have hwQ : wP ∉ S.Q := fun h => not_apart_self wP (hapP wP h)
  set blk : Fin n → ℕ := fun i => (β.blk i : ℕ)
  set J' := Function.update J wP (Par wP blk)
  have hAdm' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) S.T₀ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with e1 | hw
      · subst e1
        refine ⟨hgdP0, ?_, rfl, fun _ _ _ _ => by simp, 1, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_self]; exact parahoric_le_integral _
        · simp only [J', Function.update_self]; exact principalCongruence_le_parahoric le_rfl _
      · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
        refine ⟨S.gd w hw, ?_, rfl, fun _ _ _ _ => by simp, M, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_of_ne hne]; exact principalCongruenceSubgroupGL_le_Kx M
        · simp only [J', Function.update_of_ne hne]; exact principalCongruence_le_principalCongruenceGL M
    · rcases Finset.mem_insert.1 hw with e1 | hw <;> rcases Finset.mem_insert.1 hw' with e2 | hw'
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]; exact apart_symm (hapP w' hw')
      · rw [e2]; exact hapP w hw
      · exact S.pw w hw w' hw' hne
  have hglob := 𝒟.glob x₀ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) hAdm' (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hx₀]
    rcases Finset.mem_insert.1 hw with e1 | hw
    · subst e1
      simp only [J', Function.update_self]
      exact iso_par β hfix' _ fun _ => by simp
    · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
      simp only [J', Function.update_of_ne hne]
      exact hmf w M (hMw w hw) _ fun _ => by simp
  · rw [hx₀]
    obtain ⟨P'', hP'', e''⟩ := WeilDeligneTheory.exists_over K w
    have hov : Ov w P'' := ⟨hP'', e''⟩
    have hoff := hsph w hgd (hap wP (Finset.mem_insert_self _ _))
      (fun q hq => hap q (Finset.mem_insert_of_mem hq)) P'' hov
    obtain ⟨hP''', hsph⟩ := hB P'' hP'' hoff
    rwa [(liesOver_iff_place_eq w hP''').1 hov] at hsph
  have hτ' : ∀ g i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j := fun g i j => by rw [hτ]; simp
  have hocc := occurs_of_inf_ne_bot 𝒢 𝒟 S.Q J hwQ blk D' hDp 𝒜 e hτ' (fun y => (hx y).1) x (by rwa [hex])
  have hAx := hx x
  rw [hex, hx₀] at hAx
  have hIso : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen (𝒜.r x)) :=
    (((hAt l n K ι π (PolarisedDeformation.hf n) R hn0 hunit hAtt).2.2.2.1 _ hAx.2.1).2.1 (TensorProductLifting.irr_gen hIrr))
  have hAdmI : Adm (PolarisedDeformation.kp K) S.T {wP} (fun _ => blk) (1 : ∀ w : Pl K, Fin n → Fv w → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rw [Finset.mem_singleton] at hw; subst hw
      exact ⟨hgdP, fun i j h => β.mono h, blk_lt β, fun _ => isTameChar_one⟩
    · rw [Finset.mem_singleton] at hw hw'; exact absurd (hw.trans hw'.symm) hne
  intro g hg
  have := hI l n E (PolarisedDeformation.kp K) K S.T (red R) 𝒢.Γ (𝒢.D.levelAtPlaces S.Q J) 𝒢.Δ D' _ τ 𝒜 wP P (fun _ => blk) k 1 x R
    hRg.fd.1 hE (fun P' hP' hout => (S.out P' hP' hout).2.1) hOver hIrr hAdmI hovP hq'
    (by simpa using hln.le) hocc ⟨hAtt.1, fun _ _ => rfl⟩ hIso g hg
  exact this

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem sz_eq {n : ℕ} (β β' : SymplecticTransfer.Blocks n) (hr : β'.r = β.r) (h : ∀ j : Fin β.r, AutomorphicTensorProduct.sz β' j = AutomorphicTensorProduct.sz β j)
    (m : ℕ) : AutomorphicTensorProduct.sz β' m = AutomorphicTensorProduct.sz β m := by
  by_cases hm : m < β.r
  · exact h ⟨m, hm⟩
  · have h0 : ∀ (γ : SymplecticTransfer.Blocks n), γ.r ≤ m → AutomorphicTensorProduct.sz γ m = 0 := fun γ hγ => by
      simp only [AutomorphicTensorProduct.sz, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ e; have := (γ.blk i).isLt; omega
    rw [h0 β' (by omega), h0 β (by omega)]

end UnitaryFormTowers

theorem g4' (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hI : T.InterpolationModPower) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) (hGl : BaseChangeAndInduction.Glob)
    (hFl : PolarisedDeformation.K.Fl) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hUp : PolarisedDeformation.K.Up) : HeckeEigensystems.G4' := by
  intro n
  refine ⟨n, fun l _ K _ ι π R D P s b τ hRg hW hAtt hLrg hD hTwo hSc hIrr _ hPD hlP hsP hcyc _ hLG hPar => ?_⟩
  have hln : n < l := hLrg.1
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨hP, β, hr, hsz, hfix⟩ := hPar
  subst hr
  have hIwa : PolarisedDeformation.HasIwahoriFixedVector π P := (hLo n K π P hn0 hRg.fd hunit).2.2.2.2.2.1 β.r b ⟨hP, β, rfl, hsz, hfix⟩
  have hq1 : GaloisComparison.qq K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod hfd hP hlP hcyc
  show JordanTypeEquations b (fun _ => (1 : Ql l)) ((R τ).val.map (algebraMap (Ol l) (Ql l)))
  refine UnitaryFormTowers.jordanTypeEquations_of β (R τ).val (fun j => ?_) b hsz
  obtain ⟨K', htw, hFd', hfd', hle, himg, hDspl, hIne, hsplP, hqq⟩ :=
    UnitaryFormTowers.tower hFl hRg.fd hAtt.1 hD hP hPD (l ^ j) (pow_pos (Fact.out : l.Prime).pos j)
  haveI : NumberField K' := CharactersWithLocalConditions.nf K'
  have hIrr' : Irr (Gal K') (red R) := hIrr.of_im fun g hg => himg g hg
  obtain ⟨π', hπ'u, hBC⟩ := hBc l n K K' ι π (PolarisedDeformation.hf n) R hn0 htw hunit hAtt (TensorProductLifting.irr_gen hIrr')
  have hU := hUp n K K' π π' hRg.fd htw hunit hπ'u hBC
  have hRg' : PolarisedDeformation.Rg π' := hU.2.2.2.2.1 hRg
  have hW' : π'.Wt 0 := by
    have hW0 : PolarisedDeformation.W0 π := ⟨hRg.conjSelfDual₂, hW⟩
    have hAP := ((hLo n K π P hn0 hRg.fd hunit).1.1 hW0).2
    have hAP' := (hU.2.2.2.2.2.1 1).1 hAP
    exact ((hLo n K' π' P hn0 hU.1 hπ'u).1.2 ⟨hRg'.conjSelfDual₂, hAP'⟩).2
  have hAtt' : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) R := ((hAt l n K ι π (PolarisedDeformation.hf n) R hn0 hunit hAtt).1 K' π' hle).1 hBC
  have hD' : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K' D := ⟨hD.max, fun P' h => (hDspl P' h).2, hD.ne, hD.fin,
    fun P' h g hg => hD.inv P' h g (CharactersWithLocalConditions.Gal_anti (UnitaryFormTowers.realSubfield_mono hle) hg)⟩
  have hSc' : ∀ P' ∈ D, PolarisedDeformation.IsSupercuspidalAt₂ π' P' := fun P' h =>
    ((hU.2.2.2.2.2.2 P').2.2.2.2.2.2.2.2 (hDspl P' h).1).2.1 (hSc P' h)
  obtain ⟨hP', β', hr', hsz', hfix'⟩ :=
    (((hU.2.2.2.2.2.2 P).2.2.2.2.1 hIwa).1 β.r b).1 ⟨hP, β, rfl, hsz, hfix⟩
  have hq' : Ideal.absNorm (PolarisedDeformation.pt K' P hP').v.asIdeal ≡ 1 [MOD l ^ (j + 1)] := by
    rw [UnitaryFormTowers.absNorm_pt, hqq]; exact UnitaryFormTowers.pow_mod hq1 j
  have key := UnitaryFormTowers.step1 hUD hAO hI hAt hLo hGl hP' β' (j + 1) hRg' hW' hAtt' hln hD' hTwo hSc' hIrr' hPD hlP
    hsplP hfix' hq' τ ⟨hLG.1.1, hIne hLG.1⟩
  rw [Nat.add_sub_cancel] at key
  have e : (fun j : Fin n => (Finset.univ.filter fun i => (β'.blk i : ℕ) = j).card) =
      (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card) := by
    funext m
    exact UnitaryFormTowers.sz_eq β β' hr' (fun m => (hsz' m).trans (hsz m).symm) m
  rw [e] at key
  exact key

theorem g4 (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hI : T.InterpolationModPower) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) (hGl : BaseChangeAndInduction.Glob)
    (hFl : PolarisedDeformation.K.Fl) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hUp : PolarisedDeformation.K.Up) : PolarisedDeformation.G4 := by
  intro n
  obtain ⟨C, h⟩ := g4' hUD hAO hI hAt hLo hGl hFl hBc hUp n
  exact ⟨C, fun l _ K _ ι π R D P s b τ hRg hW hAtt hLrg hD hTwo hDiv hlS hPD hlP hsP hcyc hred hLG hPar =>
    h l K ι π R D P s b τ hRg hW hAtt hLrg hD hTwo (fun P' h' => (hDiv P' h').1)
      (UnitaryFormTowers.irr_red hTwo fun P' h' => (hDiv P' h').2) hlS hPD hlP hsP hcyc hred hLG hPar⟩

end TameTaylorWilesSystems
end

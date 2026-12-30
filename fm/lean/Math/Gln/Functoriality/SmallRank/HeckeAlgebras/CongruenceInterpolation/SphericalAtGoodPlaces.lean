import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace SphericalAtGoodPlaces
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U)

theorem i_mem_lev {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {A : Type} [CommRing A]
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) {w : Pl L} (hw : Gd F T w)
    (hap : ∀ w' ∈ Q, Apart F w w') {h : Gv w a} (hh : h ∈ Kx w a) : D.i w h ∈ D.lev Q b := by
  refine Subgroup.mem_inf.2 ⟨D.iU w hw h hh, ?_⟩
  rw [Subgroup.mem_iInf]; intro w'
  rw [Subgroup.mem_iInf]; intro hw'
  rw [Subgroup.mem_comap]
  rw [D.po w w' hw (hQ.1 w' hw').1 (hap w' hw') h]
  exact Subgroup.one_mem _

theorem blockChar_apply_one {w : Pl L} {b : Fin a → ℕ} {A : Type} [CommRing A] {χ : Fin a → Fv w → A}
    (hχ : ∀ j, IsTameChar w (χ j)) : chB w b χ 1 = 1 :=
  Finset.prod_eq_one fun j _ => by rw [ParahoricHeckeTheory.blockDet_one]; exact (hχ j).1

theorem S_le_Iso {Δ : Subgroup Γ} {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
    {τ : Γ → Matrix ι ι A} (h1 : τ 1 = 1) (hinv : ∀ w, Gd F T w → ∀ g h, τ (g * D.i w h) = τ g)
    {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → A}
    (hQ : Adm F T Q b χ) {w : Pl L} (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') :
    D.S Δ τ Q b χ ≤ Iso (D.tr w A ι) (Kx w a) 1 := by
  intro f hf
  rw [IwahoriCharacters.mem_Iso]
  intro h hh
  have hu := i_mem_lev D hQ hw hap hh
  have key := hf.2 _ hu
  have hτ : τ (D.i w h) = 1 := by have := hinv w hw 1 h; rwa [one_mul, h1] at this
  have hc : (∏ w' ∈ Q, chB w' (b w') (χ w') (D.p w' (D.i w h)⁻¹)) = 1 := by
    refine Finset.prod_eq_one fun w' hw' => ?_
    rw [map_inv, D.po w w' hw (hQ.1 w' hw').1 (hap w' hw') h, inv_one]
    exact blockChar_apply_one (hQ.1 w' hw').2.2.2
  ext x i
  have k2 := key x
  simp only at k2
  rw [hc, hτ, one_smul, Matrix.one_mulVec] at k2
  simp [Fac.tr, k2]

variable {l : ℕ} [Fact l.Prime] {Δ : Subgroup Γ} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ : Γ → Matrix ι ι (OE E)}

theorem S_le_Iso' (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L} (hw : Gd F T w)
    (hap : ∀ w' ∈ Q, Apart F w w') :
    D.S Δ (fun g => (τ g).map (↑)) Q b χ ≤ Iso (D.tr w (Ql l) ι) (Kx w a) 1 :=
  S_le_Iso D (by simp [𝒜.rep.1]) (fun w hw g h => by simp only [𝒜.inv w hw g h]) hQ hw hap

theorem eig (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) (x : 𝒜.X) {w : Pl L}
    (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') {P : Ideal Zb} (hP : Ov w P) {ϖ : (Fv w)ˣ}
    (hϖ : Unif ϖ) {φ : G} (hφ : IsFrob L P φ) {f : Γ → ι → Ql l}
    (hf : f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ) :
    hkR (D.tr w (Ql l) ι) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f =
      (gen (𝒜.r x) φ⁻¹).val.trace • f := by
  have hI : f ∈ 𝒜.V x ⊓ Iso (D.tr w (Ql l) ι) (Kx w a) 1 := ⟨hf.1, S_le_Iso' D 𝒜 hQ hw hap hf.2⟩
  by_cases h0 : f = 0
  · subst h0; simp
  · exact (𝒜.sph x w P hw hP ((Submodule.ne_bot_iff _).2 ⟨f, hI, h0⟩)).2 ϖ φ hϖ hφ f hI
end SphericalAtGoodPlaces
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgF

section tame
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem tame_pow_eq {A : Type} [CommRing A] {χ : Fv v → A} (hχ : IsTameChar v χ) {y : Fv v}
    (hy : Valued.v y = 1) (n : ℕ) : χ (y ^ n) = χ y ^ n := by
  induction n with
  | zero => simp [hχ.1]
  | succ n ih => rw [pow_succ, hχ.2.1 _ _ (by rw [map_pow, hy, one_pow]) hy, ih, pow_succ]

theorem tame_root {A : Type} [CommRing A] {χ : Fv v → A} (hχ : IsTameChar v χ) {y : Fv v}
    (hy : Valued.v y = 1) : ∃ N, 0 < N ∧ χ y ^ N = 1 := by
  let r : v.adicCompletionIntegers K := ⟨y, by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hy]⟩
  have hfin : Finite (ResidueField (v.adicCompletionIntegers K)) := by
    apply Nat.finite_of_card_ne_zero
    rw [AutomorphyLiftingStatement.card_res]
    exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  haveI := Fintype.ofFinite (ResidueField (v.adicCompletionIntegers K))
  have hr : residue _ r ≠ 0 := by
    rw [Ne, AutomorphyLiftingStatement.nonunit_iff]; exact not_lt.2 hy.ge
  have h1 := FiniteField.pow_card_sub_one_eq_one _ hr
  have hc : 1 < Fintype.card (ResidueField (v.adicCompletionIntegers K)) := Fintype.one_lt_card
  refine ⟨_, Nat.sub_pos_of_lt hc, ?_⟩
  have h2 : residue _ (r ^ (Fintype.card (ResidueField (v.adicCompletionIntegers K)) - 1) - 1) = 0 := by
    rw [map_sub, map_pow, h1, map_one, sub_self]
  rw [AutomorphyLiftingStatement.nonunit_iff] at h2
  rw [← tame_pow_eq hχ hy]
  exact hχ.2.2 _ (by simpa [r] using h2)

theorem norm_tame {l : ℕ} [Fact l.Prime] {χ : Fv v → Ql l} (hχ : IsTameChar v χ) {y : Fv v}
    (hy : Valued.v y = 1) : ‖χ y‖ = 1 := by
  obtain ⟨N, hN, h⟩ := tame_root hχ hy
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this

theorem norm_blockChar_eq_one {l : ℕ} [Fact l.Prime] {a : ℕ} {b : Fin a → ℕ} {χ : Fin a → Fv v → Ql l}
    (hχ : ∀ j, IsTameChar v (χ j)) {g : Gv v a} (hg : g ∈ Par v b) : ‖chB v b χ g‖ = 1 := by
  rw [ParahoricHeckeTheory.par_eq] at hg
  rw [chB, norm_prod]
  exact Finset.prod_eq_one fun j _ => norm_tame (hχ j) (ParahoricHeckeTheory.valued_blockDet_eq_one hg _)
end tame

section prod
variable {l : ℕ} [Fact l.Prime]

theorem prod_congr_norm {ι : Type} (s : Finset ι) (x y : ι → Ql l)
    (h : ∀ i ∈ s, ‖x i‖ ≤ 1 ∧ ‖y i‖ ≤ 1 ∧ ‖x i - y i‖ < 1) :
    ‖∏ i ∈ s, x i‖ ≤ 1 ∧ ‖∏ i ∈ s, y i‖ ≤ 1 ∧ ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨k1, k2, k3⟩ := h i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, norm_mul, norm_mul]
    refine ⟨mul_le_one₀ k1 (norm_nonneg _) h1, mul_le_one₀ k2 (norm_nonneg _) h2, ?_⟩
    have e : x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j =
        x i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) + (x i - y i) * ∏ j ∈ s, y j := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) k1).trans_lt h3
    · exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt k3
end prod

section tw
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} [Fact l.Prime]

def tw (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (χ : ∀ w : Pl L, Fin a → Fv w → Ql l)
    (τ : Γ → Matrix ι ι (Ql l)) (g : Γ) : Matrix ι ι (Ql l) :=
  (∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹)) • τ g

omit [DecidableEq ι] in
theorem S_eq (Δ : Subgroup Γ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → Ql l) (τ : Γ → Matrix ι ι (Ql l)) :
    D.S Δ τ Q b χ = AlgebraicForms₃ Δ (D.lev Q b) (tw D Q b χ τ) := rfl

theorem mem_lev {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {g : Γ} :
    g ∈ D.lev Q b ↔ g ∈ U ∧ ∀ w ∈ Q, D.p w g ∈ Par w (b w) := by
  simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem coef_norm {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {g : Γ} (hg : g ∈ D.lev Q b) :
    ‖∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹)‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun w hw => norm_blockChar_eq_one (hQ.1 w hw).2.2.2 ?_
  rw [map_inv]; exact Subgroup.inv_mem _ (((mem_lev D).1 hg).2 w hw)
end tw
end CgF
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace IntegralTwistedLevel
open CgF

variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} [Fact l.Prime]

def τO (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (χ : ∀ w : Pl L, Fin a → Fv w → Ql l)
    (τ : Γ → Matrix ι ι (Ql l)) (g : Γ) : Matrix ι ι (Ol l) :=
  if h : ∀ i j, tw D Q b χ τ g i j ∈ Ol l then Matrix.of fun i j => ⟨tw D Q b χ τ g i j, h i j⟩ else 0

variable {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
  {τ : Γ → Matrix ι ι (Ql l)}

theorem int_tw (hQ : Adm F T Q b χ) (hτ : ∀ g ∈ U, ∀ i j, ‖τ g i j‖ ≤ 1) {g : Γ} (hg : g ∈ D.lev Q b) :
    ∀ i j, tw D Q b χ τ g i j ∈ Ol l := fun i j => by
  rw [mem_padicClosureIntegers_iff_norm_le_one₂, tw, Matrix.smul_apply, smul_eq_mul, norm_mul, coef_norm D hQ hg, one_mul]
  exact hτ g ((mem_lev D).1 hg).1 i j

theorem map_τO (hQ : Adm F T Q b χ) (hτ : ∀ g ∈ U, ∀ i j, ‖τ g i j‖ ≤ 1) {g : Γ}
    (hg : g ∈ D.lev Q b) : (τO D Q b χ τ g).map (Ol l).subtype = tw D Q b χ τ g := by
  ext i j; simp [τO, dif_pos (int_tw D hQ hτ hg)]

theorem tw_one (hQ : Adm F T Q b χ) (h1 : τ 1 = 1) : tw D Q b χ τ 1 = 1 := by
  rw [tw, Finset.prod_eq_one fun w hw => by rw [inv_one, map_one]; exact SphericalAtGoodPlaces.blockChar_apply_one (hQ.1 w hw).2.2.2,
    one_smul, h1]

theorem tw_mul (hQ : Adm F T Q b χ) (hmul : ∀ x ∈ U, ∀ y ∈ U, τ (x * y) = τ x * τ y) {x y : Γ}
    (hx : x ∈ D.lev Q b) (hy : y ∈ D.lev Q b) : tw D Q b χ τ (x * y) = tw D Q b χ τ x * tw D Q b χ τ y := by
  have hc : (∏ w ∈ Q, chB w (b w) (χ w) (D.p w (x * y)⁻¹)) =
      (∏ w ∈ Q, chB w (b w) (χ w) (D.p w x⁻¹)) * ∏ w ∈ Q, chB w (b w) (χ w) (D.p w y⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hpx : D.p w x⁻¹ ∈ Par w (b w) := by
      rw [map_inv]; exact Subgroup.inv_mem _ (((mem_lev D).1 hx).2 w hw)
    have hpy : D.p w y⁻¹ ∈ Par w (b w) := by
      rw [map_inv]; exact Subgroup.inv_mem _ (((mem_lev D).1 hy).2 w hw)
    rw [mul_inv_rev, map_mul, ((ParahoricHeckeTheory.finIdx _ w a (b w) (b w) 1).2.2 (Ql l) a (χ w)
      (hQ.1 w hw).2.2.2).2.1 _ hpy _ hpx, mul_comm]
  rw [tw, tw, tw, hc, hmul x ((mem_lev D).1 hx).1 y ((mem_lev D).1 hy).1, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

theorem repOn_τO (hQ : Adm F T Q b χ) (hτ : ∀ g ∈ U, ∀ i j, ‖τ g i j‖ ≤ 1) (h1 : τ 1 = 1)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, τ (x * y) = τ x * τ y) : RepOn (D.lev Q b) (τO D Q b χ τ) := by
  have inj : Function.Injective (Matrix.map · (Ol l).subtype : Matrix ι ι (Ol l) → Matrix ι ι (Ql l)) :=
    Matrix.map_injective Subtype.val_injective
  refine ⟨inj ?_, fun x hx y hy => inj ?_⟩
  · simp only
    rw [map_τO D hQ hτ (Subgroup.one_mem _), tw_one D hQ h1, Matrix.map_one _ (map_zero _) (map_one _)]
  · simp only
    rw [Matrix.map_mul, map_τO D hQ hτ (Subgroup.mul_mem _ hx hy), map_τO D hQ hτ hx, map_τO D hQ hτ hy,
      tw_mul D hQ hmul hx hy]

theorem tw_congr {χ' : ∀ w : Pl L, Fin a → Fv w → Ql l} {τ' : Γ → Matrix ι ι (Ql l)}
    (hQ : Adm F T Q b χ) (hQ' : Adm F T Q b χ') (hτ' : ∀ g ∈ U, ∀ i j, ‖τ' g i j‖ ≤ 1)
    (hττ' : ∀ u ∈ U, ∀ i j, ‖τ u i j - τ' u i j‖ < 1)
    (hχχ' : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - χ' w j y‖ < 1) {g : Γ}
    (hg : g ∈ D.lev Q b) (i j : ι) : ‖tw D Q b χ τ g i j - tw D Q b χ' τ' g i j‖ < 1 := by
  have hcc := prod_congr_norm Q (fun w => chB w (b w) (χ w) (D.p w g⁻¹))
    (fun w => chB w (b w) (χ' w) (D.p w g⁻¹)) fun w hw => by
      have hp : D.p w g⁻¹ ∈ Par w (b w) := by
        rw [map_inv]; exact Subgroup.inv_mem _ (((mem_lev D).1 hg).2 w hw)
      rw [ParahoricHeckeTheory.par_eq] at hp
      exact prod_congr_norm Finset.univ _ _ fun k _ => by
        have hd := ParahoricHeckeTheory.valued_blockDet_eq_one hp k
        exact ⟨(norm_tame ((hQ.1 w hw).2.2.2 k) hd).le, (norm_tame ((hQ'.1 w hw).2.2.2 k) hd).le,
          hχχ' w hw k _ hd⟩
  obtain ⟨h1, -, h3⟩ := hcc
  have hu := ((mem_lev D).1 hg).1
  simp only [tw, Matrix.smul_apply, smul_eq_mul]
  set c := ∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹)
  set c' := ∏ w ∈ Q, chB w (b w) (χ' w) (D.p w g⁻¹)
  have e : c * τ g i j - c' * τ' g i j = c * (τ g i j - τ' g i j) + (c - c') * τ' g i j := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt (hττ' g hu i j)
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hτ' g hu i j)).trans_lt h3

theorem lev_fin (hQ : Adm F T Q b χ) : Finite (U ⧸ (D.lev Q b).subgroupOf U) := by
  haveI : ∀ w : Q, Finite (Kx w.1 a ⧸ cap (Kx w.1 a) (Par w.1 (b w.1)) 1) :=
    fun w => (ParahoricHeckeTheory.finIdx _ w.1 a (fun _ => 0) (b w.1) 1).1
  refine ParahoricHeckeTheory.finite_quot _ (fun u (w : Q) => (QuotientGroup.mk ⟨D.p w.1 u,
    D.pU w.1 (hQ.1 w.1 w.2).1 u u.2⟩ : Kx w.1 a ⧸ cap (Kx w.1 a) (Par w.1 (b w.1)) 1)) fun u u' e => ?_
  rw [Subgroup.mem_subgroupOf, mem_lev]
  refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ u.2) u'.2, fun w hw => ?_⟩
  have := congrFun e ⟨w, hw⟩
  have h2 := IwahoriCharacters.mem_cap.1 (QuotientGroup.eq.1 this)
  simpa [map_mul, map_inv] using h2
end IntegralTwistedLevel

theorem IntegralTwistedLevel.small_sub {Γ : Type} [Group Γ] {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {Δ U V : Subgroup Γ} (hVU : V ≤ U) (hfin : Finite (U ⧸ V.subgroupOf U)) (h : Small A Δ U) :
    Small B Δ V := by
  obtain ⟨⟨X, hX⟩, h2⟩ := h
  haveI := Fintype.ofFinite (U ⧸ V.subgroupOf U)
  let R : Finset Γ := Finset.univ.image fun c : U ⧸ V.subgroupOf U => ((c.out : U) : Γ)
  refine ⟨⟨(X ×ˢ R).image fun p => p.1 * p.2, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hX x
    obtain ⟨c, hc0⟩ : ∃ c : U ⧸ V.subgroupOf U, c = QuotientGroup.mk ⟨u, hu⟩ := ⟨_, rfl⟩
    have hc : ((c.out : U) : Γ)⁻¹ * u ∈ V := by
      have := QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans hc0)
      simpa [Subgroup.mem_subgroupOf] using this
    refine ⟨δ, hδ, y * c.out, Finset.mem_image.2 ⟨(y, c.out), Finset.mem_product.2 ⟨hy,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩, _, hc, by group⟩
  · obtain ⟨hu, -⟩ := h2 x
    have hle : V ⊓ Δ.map (MulAut.conj x).toMonoidHom ≤ U ⊓ Δ.map (MulAut.conj x).toMonoidHom :=
      inf_le_inf_right _ hVU
    have hf2 := (h2 x).2
    have hfin' : Finite ↥(V ⊓ Δ.map (MulAut.conj x).toMonoidHom) :=
      Finite.of_injective _ (Subgroup.inclusion_injective hle)
    refine ⟨?_, hfin'⟩
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
    have := hu.map f
    rw [map_natCast, hk, Nat.cast_mul] at this
    exact isUnit_of_mul_isUnit_left this
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace ReducedTraces

variable {L : Fld} [NumberField L]

theorem exists_prime_mem (w : Pl L) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal := by
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  refine ⟨ringChar (𝓞 L ⧸ w.asIdeal), CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

theorem natCast_mem_iff_of_over {w : Pl L} {P : Ideal Zb} (h : Ov w P) (p : ℕ) :
    (p : Zb) ∈ P ↔ (p : 𝓞 L) ∈ w.asIdeal := by
  rw [← h.2, Ideal.mem_comap, map_natCast]

theorem apart_of {F : Fld} {w w' : Pl L} {p : ℕ} (hw' : (p : 𝓞 L) ∈ w'.asIdeal)
    (hw : (p : 𝓞 L) ∉ w.asIdeal) : Apart F w w' := by
  rintro P P' hP hP' ⟨g, -, rfl⟩
  have h1 := (natCast_mem_iff_of_over hP' p).2 hw'
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
  have e : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [e, natCast_mem_iff_of_over hP] at h1
  exact hw h1

theorem trace_red {a l : ℕ} [Fact l.Prime] (r : Rep a (Ol l)) (g : G) :
    (red r g).val.trace = residue (Ol l) (r g).val.trace := by
  simp [red, Matrix.trace, map_sum]

theorem trace_gen {a l : ℕ} [Fact l.Prime] (r : Rep a (Ol l)) (g : G) :
    (gen r g).val.trace = ((r g).val.trace : Ql l) := by
  simp [gen, Matrix.trace]

theorem res_eq_iff {l : ℕ} [Fact l.Prime] (x y : Ol l) :
    residue (Ol l) x = residue (Ol l) y ↔ ‖(x : Ql l) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    ← PadicAlgCl.valuation_coe]
  push_cast
  exact_mod_cast Iff.rfl

theorem frob_sep (hSD : TaylorWilesLevels.SplitDense) {F : Fld} {T : Finset (Ideal Zb)} (hCM : PolarisedDeformation.CM F L)
    {a l : ℕ} [Fact l.Prime] {r r' : Rep a (Ol l)} (hr : IsRep (Gal L) r) (hr' : IsRep (Gal L) r')
    (Q : Finset (Pl L)) (hnc : ¬ HasSameResidualTraces L (red r) r') :
    ∃ (w : Pl L) (P : Ideal Zb) (φ : G), Gd F T w ∧ Ov w P ∧ (∀ w' ∈ Q, Apart F w w') ∧
      IsFrob L P φ ∧ (red r' φ⁻¹).val.trace ≠ (red r φ⁻¹).val.trace := by
  choose pw hpw hpm using fun w' : Pl L => exists_prime_mem w'
  let B : Finset ℕ := Q.image pw
  let d : G → Ql l := fun g => (gen r' g).val.trace - (gen r g).val.trace
  let Z : Set G := {g | g ∈ Gal L → (red r' g).val.trace = (red r g).val.trace}
  have hZ : Z = (↑(Gal L) ∩ d ⁻¹' (Metric.ball (0 : Ql l) 1)ᶜ)ᶜ := by
    ext g
    simp only [Z, d, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage,
      Metric.mem_ball, dist_zero_right, not_and, not_not, SetLike.mem_coe, trace_red, trace_gen,
      res_eq_iff]
  have hd : ContinuousOn d (Gal L) := by
    have htr : Continuous fun M : Matrix (Fin a) (Fin a) (Ql l) => M.trace := continuous_id.matrix_trace
    exact (htr.comp_continuousOn hr'.2).sub (htr.comp_continuousOn hr.2)
  have hopen : IsOpen (Gal L : Set G) := by
    haveI := hCM.fd
    exact IntermediateField.fixingSubgroup_isOpen L
  have hZc : IsClosed Z := by
    rw [hZ, isClosed_compl_iff]
    exact hd.isOpen_inter_preimage hopen (IsUltrametricDist.isClosed_ball _ _).isOpen_compl
  by_contra hno
  push Not at hno
  apply hnc
  intro g hg
  refine hSD F L T B Z hCM hZc (fun w P φ hw hP hB hφ => ?_) hg (SetLike.mem_coe.2 hg)
  intro hφL
  exact hno w P φ hw hP (fun w' hw' => apart_of (hpm w') fun hmem =>
    hB (pw w') (Finset.mem_image_of_mem _ hw') (hpw w') ((natCast_mem_iff_of_over hP _).2 hmem)) hφ
end ReducedTraces
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace IntegralEigenvalues₂

def toAlgClosureIntegers {l : ℕ} [Fact l.Prime] (E : Cf l) : OE E →+* Ol l where
  toFun x := ⟨x, x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section fm
variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem_algebraicForms {Δ U : Subgroup Γ} {τ : Γ → Matrix ι ι A} {f : Γ → ι → A} :
    f ∈ AlgebraicForms₃ Δ U τ ↔ (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ U, ∀ x, τ u *ᵥ f (x * u) = f x := Iff.rfl

theorem Fm_congr_of_eq_on_level {Δ U : Subgroup Γ} {τ τ' : Γ → Matrix ι ι A} (h : ∀ u ∈ U, τ u = τ' u) :
    AlgebraicForms₃ Δ U τ = AlgebraicForms₃ Δ U τ' := by
  ext f; rw [mem_algebraicForms, mem_algebraicForms]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun u hu x => h u hu ▸ h2 u hu x⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun u hu x => (h u hu).symm ▸ h2 u hu x⟩⟩
end fm

section pf
variable {Γ : Type} {ι : Type} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)

def pfL : (Γ → ι → A) →+ (Γ → ι → B) where
  toFun := pf φ
  map_zero' := by ext; simp [pf]
  map_add' f g := by ext; simp [pf]

theorem mapCoeff_add (f g : Γ → ι → A) : pf φ (f + g) = pf φ f + pf φ g := (pfL φ).map_add f g
theorem mapCoeff_sub (f g : Γ → ι → A) : pf φ (f - g) = pf φ f - pf φ g := by ext; simp [pf]
theorem mapCoeff_zero : pf φ (0 : Γ → ι → A) = 0 := (pfL φ).map_zero
theorem pf_smul (c : A) (f : Γ → ι → A) : pf φ (c • f) = φ c • pf φ f := by ext; simp [pf]
theorem mapCoeff_sum {κ : Type} (s : Finset κ) (f : κ → Γ → ι → A) :
    pf φ (∑ k ∈ s, f k) = ∑ k ∈ s, pf φ (f k) := map_sum (pfL φ) f s

theorem mapCoeff_injective₂ (hφ : Function.Injective φ) : Function.Injective (pf (Γ := Γ) (ι := ι) φ) :=
  fun f g h => funext fun x => funext fun i => hφ (congrFun (congrFun h x) i)
end pf

section hk
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type}

theorem mapCoeff_heckeOperator_spherical {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : Pl L) (g : Gv w a)
    (f : Γ → ι → A) : pf φ (hkR (D.tr w A ι) (Kx w a) (Kx w a) 1 g f) =
      hkR (D.tr w B ι) (Kx w a) (Kx w a) 1 g (pf φ f) := by
  have := (ParahoricHeckeTheory.finIdx _ w a (fun _ => 0) (fun _ => 0) g).1
  haveI := Fintype.ofFinite (Kx w a ⧸ cap (Kx w a) (Kx w a) g)
  rw [hkR, hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply, mapCoeff_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.one_apply, one_smul]
  rfl
end hk

theorem prod_eig {X R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (l : List X)
    (O : X → Module.End R M) (c : X → R) (v : M) (h : ∀ x ∈ l, O x v = c x • v) :
    (l.map O).prod v = (l.map c).prod • v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      map_smul, h x List.mem_cons_self, smul_smul, List.map_cons, List.prod_cons, mul_comm]

theorem exists_unif {L : Fld} [NumberField L] (w : Pl L) : ∃ ϖ : (Fv w)ˣ, Unif ϖ := by
  obtain ⟨p, hp⟩ := AutomorphyLiftingStatement.exists_unif w
  have h0 : p ≠ 0 := fun h => by rw [h, map_zero] at hp; exact WithZero.exp_ne_zero hp.symm
  exact ⟨Units.mk0 p h0, hp⟩
end IntegralEigenvalues₂
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace FormsBaseChangeConditions
open SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂

theorem semiconj_list_prod_end {X M N : Type} [AddCommGroup M] [AddCommGroup N] {R S : Type} [CommRing R] [CommRing S]
    [Module R M] [Module S N] (p : M → N) (l : List X) (O1 : X → Module.End R M)
    (O2 : X → Module.End S N) (h : ∀ y v, p (O1 y v) = O2 y (p v)) (v : M) :
    p ((l.map O1).prod v) = (l.map O2).prod (p v) := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, h, ih]

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem map_coe_matrix_mul (M N : Matrix ι ι (OE E)) :
    (M * N).map ((↑) : OE E → Ql l) = M.map (↑) * N.map (↑) := Matrix.map_mul (f := (OE E).subtype)

theorem hint (σ : Γ → Matrix ι ι (OE E)) (g : Γ) (i j : ι) :
    ‖(σ g).map ((↑) : OE E → Ql l) i j‖ ≤ 1 := (LocalLiftingRing.mem_coefficientRing_iff.1 (σ g i j).2).2

theorem span_residue_basis_eq_algebraicForms (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) {σ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E σ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) :
    ∃ (d : ℕ) (bs : Fin d → Γ → ι → Ol l),
      (LinearIndependent (Ql l) (fun i => pf (Ol l).subtype (bs i)) ∧
        Submodule.span (Ql l) (Set.range fun i => pf (Ol l).subtype (bs i)) =
          D.S Δ (fun g => (σ g).map (↑)) Q b χ) ∧
      (LinearIndependent (kl l) (fun i => pf (residue (Ol l)) (bs i)) ∧
        Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs i)) =
          AlgebraicForms₃ Δ (D.lev Q b) fun g => (τO D Q b χ (fun g => (σ g).map (↑)) g).map (residue (Ol l))) := by
  have hRep : RepOn (D.lev Q b) (τO D Q b χ (fun g => (σ g).map (↑))) :=
    repOn_τO D hQ (fun g _ => hint σ g) (by simp [𝒜.rep.1])
      (fun x hx y hy => by simp only [𝒜.rep.2 x hx y hy, map_coe_matrix_mul])
  have hSmall : Small (Ol l) Δ (D.lev Q b) :=
    IntegralTwistedLevel.small_sub (LocalLiftingRing.coefficientRingInclusion₂ E) inf_le_left (lev_fin D hQ) 𝒜.small
  obtain ⟨d, bs, hbs⟩ := hFm Γ (Ol l) ι Δ (D.lev Q b) _ hRep hSmall
  refine ⟨d, bs, ⟨(hbs (Ql l) (Ol l).subtype).1, ?_⟩, hbs (kl l) (residue (Ol l))⟩
  rw [(hbs (Ql l) (Ol l).subtype).2, S_eq]
  exact Fm_congr_of_eq_on_level fun u hu => map_τO D hQ (fun g _ => hint σ g) hu

theorem residual_algebraicForms_eq {σ σ' : Γ → Matrix ι ι (OE E)} {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ χ' : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) (hQ' : Adm F T Q b χ')
    (hσ : ∀ u ∈ U, ∀ i j, σ u i j - σ' u i j ∈ maximalIdeal (OE E))
    (hχχ' : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - χ' w j y‖ < 1) :
    AlgebraicForms₃ Δ (D.lev Q b) (fun g => (τO D Q b χ (fun g => (σ g).map (↑)) g).map (residue (Ol l))) =
      AlgebraicForms₃ Δ (D.lev Q b) (fun g => (τO D Q b χ' (fun g => (σ' g).map (↑)) g).map (residue (Ol l))) := by
  refine Fm_congr_of_eq_on_level fun u hu => ?_
  ext i j
  simp only [Matrix.map_apply]
  rw [res_eq_iff]
  have h1 : ((τO D Q b χ (fun g => (σ g).map (↑)) u i j : Ol l) : Ql l) =
      tw D Q b χ (fun g => (σ g).map (↑)) u i j :=
    congrFun (congrFun (map_τO D hQ (fun g _ => hint σ g) hu) i) j
  have h2 : ((τO D Q b χ' (fun g => (σ' g).map (↑)) u i j : Ol l) : Ql l) =
      tw D Q b χ' (fun g => (σ' g).map (↑)) u i j :=
    congrFun (congrFun (map_τO D hQ' (fun g _ => hint σ' g) hu) i) j
  rw [h1, h2]
  refine tw_congr D hQ hQ' (fun g _ => hint σ' g) (fun v hv i j => ?_) hχχ' hu i j
  have := LocalLiftingRing.mem_lam.1 (hσ v hv i j)
  simpa using this
end FormsBaseChangeConditions
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
open SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions

theorem cong (hFm : T.FormsFiniteFreeBaseChange) (hSD : TaylorWilesLevels.SplitDense) : T.Cong := by
  intro l a _ E F L _ T Γ _ U Δ D ι _ _ τ τ' 𝒜 𝒜' Q b χ χ' hCM hE hl hττ' hQ hQ' hχχ' x hOcc
  obtain ⟨d, bs, ⟨-, hsp⟩, hlik, hspk⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
  obtain ⟨d', bs', ⟨-, hsp'⟩, -, hspk'⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜' hQ'
  have hkeq := residual_algebraicForms_eq D (Δ := Δ) hQ hQ' hττ' hχχ'
  by_contra hno
  push Not at hno
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hOcc
  have hfS : f ∈ Submodule.span (Ql l) (Set.range fun i => pf (Ol l).subtype (bs i)) := hsp ▸ hf.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfS
  obtain ⟨i1, hi1⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h; apply hf0; rw [← hc]; simp [h]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i1, Finset.mem_univ _⟩
  have hc0 : c i0 ≠ 0 := by
    intro h; apply hi1; have := hi0 i1 (Finset.mem_univ _); rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  let e : Fin d → Ol l := fun i => ⟨c i / c i0, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) (norm_nonneg _))⟩
  let ft : Γ → ι → Ol l := ∑ i, e i • bs i
  have hft : pf (Ol l).subtype ft = (c i0)⁻¹ • f := by
    rw [← hc, Finset.smul_sum, mapCoeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pf_smul, smul_smul]; congr 1; simp [e, div_eq_mul_inv, mul_comm]
  set fb := pf (residue (Ol l)) ft with hfbdef
  have hfb_sum : fb = ∑ i, residue (Ol l) (e i) • pf (residue (Ol l)) (bs i) := by
    rw [hfbdef, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => pf_smul _ _ _
  have hfb0 : fb ≠ 0 := by
    intro h0
    have h1 := Fintype.linearIndependent_iff.1 hlik (fun i => residue (Ol l) (e i))
      (by rw [← hfb_sum]; exact h0) i0
    have he : e i0 = 1 := Subtype.ext (by simp [e, div_self hc0])
    rw [he, map_one] at h1; exact one_ne_zero h1
  have hfbk : fb ∈ Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs' i)) := by
    rw [hspk', ← hkeq, ← hspk, hfb_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfbk
  choose kt hkt using fun i => residue_surjective (k i)
  let ft' : Γ → ι → Ol l := ∑ i, kt i • bs' i
  have hft'k : pf (residue (Ol l)) ft' = fb := by
    rw [← hk, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pf_smul, hkt]
  have hF' : pf (Ol l).subtype ft' ∈ D.S Δ (fun g => (τ' g).map (↑)) Q b χ' := by
    rw [← hsp', mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (𝒜'.span Q b χ' hQ' hF')
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
  set s' := s.filter fun y => (μ y : Γ → ι → Ql l) ≠ 0
  have hμ' : ∑ y ∈ s', (μ y : Γ → ι → Ql l) = pf (Ol l).subtype ft' := by
    rw [Finset.sum_filter_ne_zero]; exact hμ
  have hdat : ∀ y : s', ∃ (w : Pl L) (P : Ideal Zb) (φ : G), Gd F T w ∧ Ov w P ∧
      (∀ w' ∈ Q, Apart F w w') ∧ IsFrob L P φ ∧
      (red (𝒜'.r y) φ⁻¹).val.trace ≠ (red (𝒜.r x) φ⁻¹).val.trace := fun y => by
    have hy := Finset.mem_filter.1 y.2
    exact frob_sep hSD hCM (𝒜.cont x) (𝒜'.cont y) Q
      (hno y ((Submodule.ne_bot_iff _).2 ⟨μ y, (μ y).2, hy.2⟩))
  choose W P Φ hW hP hAp hΦ htr using hdat
  choose ϖ hϖ using fun w : Pl L => IntegralEigenvalues₂.exists_unif w
  let lam : s' → Ol l := fun y => (𝒜'.r y (Φ y)⁻¹).val.trace
  let mu : s' → Ol l := fun y => (𝒜.r x (Φ y)⁻¹).val.trace
  let OpQ : s' → Module.End (Ql l) (Γ → ι → Ql l) := fun y =>
    hkR (D.tr (W y) (Ql l) ι) (Kx (W y) a) (Kx (W y) a) 1 (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) -
      ((lam y : Ol l) : Ql l) • 1
  let OpO : s' → Module.End (Ol l) (Γ → ι → Ol l) := fun y =>
    hkR (D.tr (W y) (Ol l) ι) (Kx (W y) a) (Kx (W y) a) 1 (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) - lam y • 1
  let OpK : s' → Module.End (kl l) (Γ → ι → kl l) := fun y =>
    hkR (D.tr (W y) (kl l) ι) (Kx (W y) a) (Kx (W y) a) 1 (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) -
      residue (Ol l) (lam y) • 1
  let lst := s'.attach.toList
  have cQ : ∀ y v, pf (Ol l).subtype (OpO y v) = OpQ y (pf (Ol l).subtype v) := fun y v => by
    simp only [OpO, OpQ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, mapCoeff_heckeOperator_spherical, pf_smul]; rfl
  have cK : ∀ y v, pf (residue (Ol l)) (OpO y v) = OpK y (pf (residue (Ol l)) v) := fun y v => by
    simp only [OpO, OpK, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, mapCoeff_heckeOperator_spherical, pf_smul]
  have hE0 : (lst.map OpQ).prod (pf (Ol l).subtype ft') = 0 := by
    rw [← hμ', map_sum]
    refine Finset.sum_eq_zero fun y0 hy0 => ?_
    have hmem : (μ y0 : Γ → ι → Ql l) ∈ 𝒜'.V y0 ⊓ D.S Δ (fun g => (τ' g).map (↑)) Q b χ' := (μ y0).2
    rw [prod_eig lst OpQ (fun y => (gen (𝒜'.r y0) (Φ y)⁻¹).val.trace - ((lam y : Ol l) : Ql l)) _
      fun y _ => ?_]
    · rw [List.prod_eq_zero, zero_smul]
      refine List.mem_map.2 ⟨⟨y0, hy0⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), ?_⟩
      simp only [lam, trace_gen, sub_self]
    · simp only [OpQ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      rw [eig D 𝒜' hQ' y0 (hW y) (hAp y) (hP y) (hϖ _) (hΦ y) hmem, sub_smul]
  have hE1 : (lst.map OpO).prod ft' = 0 := by
    apply mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective
    rw [semiconj_list_prod_end _ lst OpO OpQ cQ, hE0, mapCoeff_zero]
  have hEK : (lst.map OpK).prod fb = 0 := by
    rw [← hft'k, ← semiconj_list_prod_end _ lst OpO OpK cK, hE1, mapCoeff_zero]
  have hTO : ∀ y : s', hkR (D.tr (W y) (Ol l) ι) (Kx (W y) a) (Kx (W y) a) 1
      (diagonalPowerOnSet (ϖ (W y)) (firstS a 1)) ft = mu y • ft := fun y => by
    apply mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective
    rw [mapCoeff_heckeOperator_spherical, pf_smul, hft, map_smul, eig D 𝒜 hQ x (hW y) (hAp y) (hP y) (hϖ _) (hΦ y) hf,
      trace_gen, smul_comm]
    rfl
  have hK : (lst.map OpK).prod fb =
      (lst.map fun y => residue (Ol l) (mu y) - residue (Ol l) (lam y)).prod • fb := by
    refine prod_eig lst OpK _ fb fun y _ => ?_
    simp only [OpK, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [hfbdef, ← mapCoeff_heckeOperator_spherical, hTO y, pf_smul, sub_smul]
  rw [hK] at hEK
  refine smul_ne_zero ?_ hfb0 hEK
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨y, -, hy⟩ := List.mem_map.1 h0
  apply htr y
  rw [trace_red, trace_red]
  exact (sub_eq_zero.1 hy).symm

end TameTaylorWilesSystems
end

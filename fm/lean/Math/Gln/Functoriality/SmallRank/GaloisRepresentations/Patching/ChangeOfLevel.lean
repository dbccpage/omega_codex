import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryLevelChange
variable {l a : ℕ} [Fact l.Prime] {F L : Fld} [NumberField L] {T₀ T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} {Q Q' : Finset (TameTaylorWilesSystems.Pl L)} {b b' : TameTaylorWilesSystems.Pl L → Fin a → ℕ}

theorem mem_lev (D : Fac F L T a Γ U) {Q : Finset (TameTaylorWilesSystems.Pl L)} {b : TameTaylorWilesSystems.Pl L → Fin a → ℕ} {g : Γ} :
    g ∈ D.lev Q b ↔ g ∈ U ∧ ∀ w ∈ Q, D.p w g ∈ Par w (b w) := by
  simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem chB_congr_on_parahoric {w : TameTaylorWilesSystems.Pl L} {A : Type} [CommRing A] {b : Fin a → ℕ} {χ χ' : Fin a → Fv w → A}
    (h : ∀ j y, Valued.v y = 1 → χ j y = χ' j y) {g : Gv w a} (hg : g ∈ Par w b) :
    chB w b χ g = chB w b χ' g :=
  Finset.prod_congr rfl fun j _ => h j _ (ParahoricHeckeTheory.valued_blockDet_eq_one (by rw [← ParahoricHeckeTheory.par_eq]; exact hg) j)

theorem forms_congr₂ {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (Δ V : Subgroup Γ)
    {σ σ' : Γ → Matrix ι ι A} (h : ∀ u ∈ V, σ u = σ' u) : AlgebraicForms₃ Δ V σ = AlgebraicForms₃ Δ V σ' :=
  Submodule.ext fun _ => and_congr Iff.rfl (forall₂_congr fun u hu => by rw [h u hu])

theorem cb_apply_of_mem {ι : Type} {β : ι → Type} {Q : Finset ι} {f f' : ∀ i, β i} {i : ι} (h : i ∈ Q) :
    cb Q f f' i = f i := if_pos h
theorem cb_apply_of_notMem {ι : Type} {β : ι → Type} {Q : Finset ι} {f f' : ∀ i, β i} {i : ι} (h : i ∉ Q) :
    cb Q f f' i = f' i := if_neg h

abbrev Hy (F : Fld) (T₀ T : Finset (Ideal Zb)) (Q : Finset (TameTaylorWilesSystems.Pl L)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → PolarisedDeformation.GreenbergWilesCohomology.Out F T₀ P ∧ ∀ w ∈ Q, ¬ Ov w P

theorem ht (h : Hy F T₀ T Q) : S1.ExcludedPrimesHypothesis 1 F T₀ T Q := fun P hP o =>
  ⟨(h P hP o).1, by simpa using (Ideal.ne_top_iff_one P).1 hP.ne_top, (h P hP o).2⟩

def dU (D : Fac F L T₀ a Γ U) (h : Hy F T₀ T Q) (hQ : ∀ w ∈ Q, Gd F T₀ w) (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ) :
    Fac F L T a Γ (D.lev Q b) :=
  S1.restrictedFactorDatum D inf_le_left (fun _ hw => S1.goodPlace_base_of_goodPlace (ht h) hw)
    fun w hw k hk => S1.localInclusion_mem_levelAtPlaces D (fun w => Par w (b w)) (ht h) hQ w hw k hk

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem S_eq {U' : Subgroup Γ} (D : Fac F L T₀ a Γ U) (D' : Fac F L T a Γ U') (hp : D'.p = D.p)
    (hU' : U' = D.lev Q b) (hn : ∀ w ∈ Q', w ∉ Q) (hd : Disjoint Q Q')
    (c χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l) (Δ : Subgroup Γ) (σ τ' : Γ → Matrix ι ι (Ql l))
    (hτ : ∀ g, τ' g = (∏ w ∈ Q, chB w (b w) (c w) (D.p w g⁻¹)) • σ g) :
    D'.S Δ τ' Q' b' χ' = D.S Δ σ (Q ∪ Q') (cb Q b b') (cb Q c χ') := by
  subst hU'
  have hl : D'.lev Q' b' = D.lev (Q ∪ Q') (cb Q b b') := by
    ext g
    rw [mem_lev, mem_lev, mem_lev, hp]
    constructor
    · rintro ⟨⟨hu, hq⟩, hq'⟩
      refine ⟨hu, fun w hw => ?_⟩
      rcases Finset.mem_union.1 hw with h | h
      · rw [cb_apply_of_mem h]; exact hq w h
      · rw [cb_apply_of_notMem (hn w h)]; exact hq' w h
    · rintro ⟨hu, h⟩
      refine ⟨⟨hu, fun w hw => ?_⟩, fun w hw => ?_⟩
      · have := h w (Finset.mem_union_left _ hw); rwa [cb_apply_of_mem hw] at this
      · have := h w (Finset.mem_union_right _ hw); rwa [cb_apply_of_notMem (hn w hw)] at this
  have hf : (fun g => (∏ w ∈ Q', chB w (b' w) (χ' w) (D'.p w g⁻¹)) • τ' g) =
      fun g => (∏ w ∈ Q ∪ Q', chB w (cb Q b b' w) (cb Q c χ' w) (D.p w g⁻¹)) • σ g := by
    funext g
    rw [hτ, smul_smul, Finset.prod_union hd, hp, mul_comm]
    congr 2
    · exact Finset.prod_congr rfl fun w hw => by rw [cb_apply_of_mem hw, cb_apply_of_mem hw]
    · exact Finset.prod_congr rfl fun w hw => by rw [cb_apply_of_notMem (hn w hw), cb_apply_of_notMem (hn w hw)]
  simp only [Fac.S, hl, hf]

theorem admissible_union (h : Hy F T₀ T Q) {c χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l} (hA : Adm F T₀ Q b c)
    (hB : Adm F T Q' b' χ') : Adm F T₀ (Q ∪ Q') (cb Q b b') (cb Q c χ') := by
  have nq : ∀ w ∈ Q', w ∉ Q := fun w hw => S1.not_mem_Q (ht h) (hB.1 w hw).1
  refine ⟨fun w hw => ?_, fun w hw w' hw' ne => ?_⟩
  · rcases Finset.mem_union.1 hw with e | e
    · rw [cb_apply_of_mem e, cb_apply_of_mem e]; exact hA.1 w e
    · rw [cb_apply_of_notMem (nq w e), cb_apply_of_notMem (nq w e)]
      obtain ⟨g, m, t, x⟩ := hB.1 w e
      exact ⟨S1.goodPlace_base_of_goodPlace (ht h) g, m, t, x⟩
  · rcases Finset.mem_union.1 hw with e | e <;> rcases Finset.mem_union.1 hw' with e' | e'
    · exact hA.2 w e w' e' ne
    · exact S1.apart_Q' (ht h) (hB.1 w' e').1 e
    · exact S1.apart_Q (ht h) (hB.1 w e).1 e'
    · exact hB.2 w e w' e' ne

theorem mem_cap_one_iff {G : Type} [Group G] {A B : Subgroup G} {x : A} : x ∈ cap A B 1 ↔ (x : G) ∈ B := by
  simp [cap, Subgroup.mem_subgroupOf]

theorem cls_lev {Δ : Subgroup Γ} (D : Fac F L T₀ a Γ U) (hQ : ∀ w ∈ Q, Gd F T₀ w) (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ)
    {X₀ : Finset Γ} (hX₀ : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X₀, ∃ u ∈ U, x = δ * y * u) :
    ∃ X : Finset Γ, ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ D.lev Q b, x = δ * y * u := by
  let C := ∀ w : Q, (Kx w.1 a) ⧸ cap (Kx w.1 a) (Par w.1 (b w.1)) 1
  have : ∀ w : Q, Finite ((Kx w.1 a) ⧸ cap (Kx w.1 a) (Par w.1 (b w.1)) 1) :=
    fun w => (ParahoricHeckeTheory.finIdx _ w.1 a _ _ 1).1
  have : Finite C := Pi.finite
  have := Fintype.ofFinite C
  let f : U → C := fun u w => QuotientGroup.mk ⟨D.p w.1 u, D.pU w.1 (hQ _ w.2) u u.2⟩
  let rep : C → U := Function.invFun f
  have hrep : ∀ u : U, ((rep (f u) : Γ))⁻¹ * (u : Γ) ∈ D.lev Q b := by
    intro u
    have e : f (rep (f u)) = f u := Function.invFun_eq ⟨u, rfl⟩
    refine (mem_lev D).2 ⟨mul_mem (inv_mem (rep (f u)).2) u.2, fun w hw => ?_⟩
    have e' := mem_cap_one_iff.1 (QuotientGroup.eq.1 (congrFun e ⟨w, hw⟩))
    simpa [map_mul, map_inv] using e'
  refine ⟨X₀ * Finset.univ.image fun c => (rep c : Γ), fun x => ?_⟩
  obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hX₀ x
  refine ⟨δ, hδ, y * rep (f ⟨u, hu⟩), Finset.mul_mem_mul hy (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    ((rep (f ⟨u, hu⟩) : Γ))⁻¹ * u, hrep ⟨u, hu⟩, ?_⟩
  simp [mul_assoc]

theorem integers_coefficient_field_mono {E₀ E : Cf l} (hE : E₀ ≤ E) : OE E₀ ≤ OE E := fun _ hx => ⟨hE hx.1, hx.2⟩

theorem small_lev {Δ : Subgroup Γ} {E₀ E : Cf l} (hE : E₀ ≤ E) (D : Fac F L T₀ a Γ U)
    (hs : Small (OE E₀) Δ U) (hQ : ∀ w ∈ Q, Gd F T₀ w) (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ) :
    Small (OE E) Δ (D.lev Q b) := by
  obtain ⟨X₀, hX₀⟩ := hs.1
  refine ⟨cls_lev D hQ b hX₀, fun x => ?_⟩
  obtain ⟨hu, hf⟩ := hs.2 x
  have hle : D.lev Q b ⊓ Δ.map (MulAut.conj x).toMonoidHom ≤ U ⊓ Δ.map (MulAut.conj x).toMonoidHom :=
    inf_le_inf_right _ inf_le_left
  have hu' := hu.map (Subring.inclusion (integers_coefficient_field_mono hE))
  rw [map_natCast] at hu'
  exact ⟨isUnit_of_dvd_unit (Nat.cast_dvd_cast (Subgroup.card_dvd_of_le hle)) hu',
    Finite.of_injective _ (Subgroup.inclusion_injective hle)⟩

end UnitaryLevelChange

theorem occurs_congr {l a : ℕ} [Fact l.Prime] {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type}
    [Group Γ] {U Δ : Subgroup Γ} {D : Fac F L T a Γ U} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (TameTaylorWilesSystems.Pl L)} {b b' : TameTaylorWilesSystems.Pl L → Fin a → ℕ}
    {χ χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l} (x : 𝒜.X) (hb : ∀ w ∈ Q, b w = b' w)
    (hχ : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → χ w j y = χ' w j y) : 𝒜.OccursAtLevel₂ Q b χ x ↔ 𝒜.OccursAtLevel₂ Q b' χ' x := by
  have hl : D.lev Q b = D.lev Q b' := by
    ext g
    rw [UnitaryLevelChange.mem_lev, UnitaryLevelChange.mem_lev]
    exact and_congr Iff.rfl (forall₂_congr fun w hw => by rw [hb w hw])
  have hS : ∀ σ : Γ → Matrix ι ι (Ql l), D.S Δ σ Q b χ = D.S Δ σ Q b' χ' := fun σ => by
    simp only [Fac.S]
    rw [← hl]
    refine UnitaryLevelChange.forms_congr₂ _ _ fun u hu => ?_
    rw [Finset.prod_congr rfl fun w hw => ?_]
    have hp : D.p w u⁻¹ ∈ Par w (b w) := by
      rw [map_inv]; exact inv_mem (((UnitaryLevelChange.mem_lev D).1 hu).2 w hw)
    rw [UnitaryLevelChange.chB_congr_on_parahoric (hχ w hw) hp, hb w hw]
  simp only [Aut.OccursAtLevel₂, hS]
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace UnitaryLevelChange
variable {l a : ℕ} [Fact l.Prime] {F L : Fld} [NumberField L] {T₀ T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U Δ : Subgroup Γ} {Q Q' : Finset (TameTaylorWilesSystems.Pl L)} {b b' : TameTaylorWilesSystems.Pl L → Fin a → ℕ} {E₀ E : Cf l}
  {n : Type} [Fintype n] [DecidableEq n]

def cU (D : Fac F L T₀ a Γ U) (Q : Finset (TameTaylorWilesSystems.Pl L)) (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ)
    (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → OE E) (g : Γ) : OE E := ∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹)
def tU (hE : E₀ ≤ E) (D : Fac F L T₀ a Γ U) (Q : Finset (TameTaylorWilesSystems.Pl L)) (b : TameTaylorWilesSystems.Pl L → Fin a → ℕ)
    (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → OE E) (τ₀ : Γ → Matrix n n (OE E₀)) (g : Γ) : Matrix n n (OE E) :=
  cU D Q b χ g • (τ₀ g).map (Subring.inclusion (integers_coefficient_field_mono hE))
abbrev cc (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → OE E) : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l :=
  fun w j y => (χ w j y : Ql l)

variable (hE : E₀ ≤ E) (D : Fac F L T₀ a Γ U) {χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → OE E}
  (τ₀ : Γ → Matrix n n (OE E₀))

theorem coe_cU_eq_prod_chB (g : Γ) : ((cU D Q b χ g : OE E) : Ql l) = ∏ w ∈ Q, chB w (b w) (cc χ w) (D.p w g⁻¹) := by
  simp [cU, chB]

theorem map_tU_eq_prod_chB_smul (g : Γ) : (tU hE D Q b χ τ₀ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, chB w (b w) (cc χ w) (D.p w g⁻¹)) • (τ₀ g).map ((↑) : OE E₀ → Ql l) := by
  ext i j
  rw [← coe_cU_eq_prod_chB]; rfl

theorem adm_cc (hA : Adm F T₀ Q b χ) : Adm F T₀ Q b (cc χ) :=
  ⟨fun w hw => by
    obtain ⟨g, m, t, x⟩ := hA.1 w hw
    exact ⟨g, m, t, fun j => ⟨congrArg Subtype.val (x j).1, fun y z hy hz => congrArg Subtype.val ((x j).2.1 y z hy hz),
      fun y hy => congrArg Subtype.val ((x j).2.2 y hy)⟩⟩, hA.2⟩

theorem c_one (hA : Adm F T₀ Q b χ) : cU D Q b χ 1 = 1 := Finset.prod_eq_one fun w hw => by
  simpa using ((ParahoricHeckeTheory.finIdx _ w a (b w) (b w) 1).2.2 (OE E) a (χ w) (hA.1 w hw).2.2.2).1

theorem c_mul (hA : Adm F T₀ Q b χ) {g k : Γ} (hg : g ∈ D.lev Q b) (hk : k ∈ D.lev Q b) :
    cU D Q b χ (g * k) = cU D Q b χ g * cU D Q b χ k := by
  simp only [cU, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hp : ∀ x ∈ D.lev Q b, D.p w x⁻¹ ∈ Par w (b w) := fun x hx => by
    rw [map_inv]; exact inv_mem (((mem_lev D).1 hx).2 w hw)
  rw [mul_inv_rev, map_mul, ((ParahoricHeckeTheory.finIdx _ w a (b w) (b w) 1).2.2 (OE E) a (χ w)
    (hA.1 w hw).2.2.2).2.1 _ (hp k hk) _ (hp g hg), mul_comm]

theorem c_inv (h : Hy F T₀ T Q) (hQ : ∀ w ∈ Q, Gd F T₀ w) {w : TameTaylorWilesSystems.Pl L} (hw : Gd F T w) (g : Γ) (k : Gv w a) :
    cU D Q b χ (g * D.i w k) = cU D Q b χ g := by
  simp only [cU]
  refine Finset.prod_congr rfl fun w' hw' => ?_
  rw [mul_inv_rev, map_mul, map_inv, D.po w w' (S1.goodPlace_base_of_goodPlace (ht h) hw) (hQ w' hw') (S1.apart_Q (ht h) hw hw') k,
    inv_one, one_mul]

theorem S_t (h : Hy F T₀ T Q) (hQ : ∀ w ∈ Q, Gd F T₀ w) {χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l}
    (hB : Adm F T Q' b' χ') :
    (dU D h hQ b).S Δ (fun g => (tU hE D Q b χ τ₀ g).map (↑)) Q' b' χ' =
      D.S Δ (fun g => (τ₀ g).map (↑)) (Q ∪ Q') (cb Q b b') (cb Q (cc χ) χ') :=
  S_eq D (dU D h hQ b) rfl rfl (fun w hw => S1.not_mem_Q (ht h) (hB.1 w hw).1)
    (Finset.disjoint_left.2 fun w hw hw' => S1.not_mem_Q (ht h) (hB.1 w hw').1 hw) _ _ Δ _ _
    fun g => map_tU_eq_prod_chB_smul hE D τ₀ g

variable {τ₀}
def aU (h : Hy F T₀ T Q) (hQ : ∀ w ∈ Q, Gd F T₀ w) (𝒜₀ : Aut D Δ E₀ τ₀) (hA : Adm F T₀ Q b χ) :
    Aut (dU D h hQ b) Δ E (tU hE D Q b χ τ₀) where
  X := 𝒜₀.X
  V := 𝒜₀.V
  r := 𝒜₀.r
  rep := ⟨by
      simp only [tU]
      rw [c_one D hA, 𝒜₀.rep.1, one_smul]
      exact Matrix.map_one _ (map_zero _) (map_one _),
    fun g hg k hk => by
      simp only [tU]
      rw [c_mul D hA hg hk, 𝒜₀.rep.2 g ((mem_lev D).1 hg).1 k ((mem_lev D).1 hk).1, smul_mul_smul_comm,
        Matrix.map_mul]⟩
  inv := fun w hw g k => by
    show tU hE D Q b χ τ₀ (g * D.i w k) = _
    simp only [tU]
    rw [c_inv D h hQ hw, 𝒜₀.inv w (S1.goodPlace_base_of_goodPlace (ht h) hw)]
  small := small_lev hE D 𝒜₀.small hQ b
  stab := fun x w hw k f hf => 𝒜₀.stab x w (S1.goodPlace_base_of_goodPlace (ht h) hw) k f hf
  span := fun Q' b' χ' hB => by
    rw [S_t hE D τ₀ h hQ hB]
    exact 𝒜₀.span _ _ _ (admissible_union h (adm_cc hA) hB)
  cont := 𝒜₀.cont
  pol := 𝒜₀.pol
  inert := fun x P hP ho hn => 𝒜₀.inert x P hP (h P hP ho).1 hn
  sph := fun x w P hw hO => 𝒜₀.sph x w P (S1.goodPlace_base_of_goodPlace (ht h) hw) hO
  ps := fun x w P ϖ b hb χ u hw => 𝒜₀.ps x w P ϖ b hb χ u (S1.goodPlace_base_of_goodPlace (ht h) hw)

theorem occurs_change_level_iff (h : Hy F T₀ T Q) (hQ : ∀ w ∈ Q, Gd F T₀ w) (𝒜₀ : Aut D Δ E₀ τ₀) (hA : Adm F T₀ Q b χ)
    {χ' : ∀ w : TameTaylorWilesSystems.Pl L, Fin a → Fv w → Ql l} (hB : Adm F T Q' b' χ') (x : 𝒜₀.X) :
    (aU hE D h hQ 𝒜₀ hA).OccursAtLevel₂ Q' b' χ' x ↔ 𝒜₀.OccursAtLevel₂ (Q ∪ Q') (cb Q b b') (cb Q (cc χ) χ') x := by
  unfold Aut.OccursAtLevel₂
  rw [S_t hE D τ₀ h hQ hB]
  rfl
end UnitaryLevelChange

theorem up : T.Up := by
  intro l a _ E₀ F L _ T₀ T Γ _ U Δ D n _ _ τ₀ 𝒜₀ Q b _ hQ h
  refine ⟨UnitaryLevelChange.dU D h hQ b, fun E χ hE hA => ⟨UnitaryLevelChange.tU hE D Q b χ τ₀, UnitaryLevelChange.aU hE D h hQ 𝒜₀ hA, Equiv.refl _,
    fun g i j => rfl, fun x => rfl, fun Q' b' χ' hB =>
    ⟨Finset.disjoint_left.2 fun w hw hw' => S1.not_mem_Q (UnitaryLevelChange.ht h) (hB.1 w hw').1 hw,
      UnitaryLevelChange.admissible_union h (UnitaryLevelChange.adm_cc hA) hB, fun x => UnitaryLevelChange.occurs_change_level_iff hE D h hQ 𝒜₀ hA hB x⟩⟩⟩
end RankTwoModularityLifting
end
end

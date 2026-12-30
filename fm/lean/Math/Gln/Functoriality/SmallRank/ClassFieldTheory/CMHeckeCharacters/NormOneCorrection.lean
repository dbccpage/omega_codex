import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.InfinityType
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.NonvanishingTestFunction
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC Hecke)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.PolarisableRepresentation
open UnitaryTraceFormula.UnramifiedReciprocity UnitaryTraceFormula.CMHeckeCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def pT (T : Finset (Pl E)) : IdeleGroup₃ E →* IdeleGroup₃ E := ∏ w ∈ T, (AutomorphicRepresentationsGL.jIH w).comp ((eU w).comp (MonoidHom.snd _ _))
theorem pT_apply (T : Finset (Pl E)) (x : IdeleGroup₃ E) : pT T x = ∏ w ∈ T, localIdeleEmbedding₂ w (eU w x.2) := by
  rw [pT, MonoidHom.finsetProd_apply]; rfl
theorem continuous_localUnitComponent (w : Pl E) : Continuous (eU w) := Continuous.units_map _ (AutomorphicRepresentationsGL.ev_cont w)
theorem pT_cont (T : Finset (Pl E)) : Continuous (pT T) := by
  have : (pT T : IdeleGroup₃ E → IdeleGroup₃ E) = fun x => ∏ w ∈ T, localIdeleEmbedding₂ w (eU w x.2) := funext (pT_apply T)
  rw [this]
  exact continuous_finsetProd _ fun w _ => (AutomorphicRepresentationsGL.continuous_localIdeleInclusion w).comp ((continuous_localUnitComponent w).comp continuous_snd)
def rT (T : Finset (Pl E)) : IdeleGroup₃ E →* IdeleGroup₃ E := MonoidHom.id _ / pT T
theorem awayPart_apply (T : Finset (Pl E)) (x : IdeleGroup₃ E) : rT T x = x / pT T x := rfl
theorem continuous_rT (T : Finset (Pl E)) : Continuous (rT T) := continuous_id.div' (pT_cont T)
theorem eU_jI_eq_one_of_ne {u w : Pl E} (h : u ≠ w) (y : (Fv E w)ˣ) : eU u (localIdeleEmbedding₂ w y).2 = 1 := Units.ext (by
  rw [val_localUnitComponent, eval_localIdele_of_ne₅ h]; rfl)
theorem eU_jI_self_eq (w : Pl E) (y : (Fv E w)ˣ) : eU w (localIdeleEmbedding₂ w y).2 = y := Units.ext (by
  rw [val_localUnitComponent, eval_localIdele_self₄])
theorem eU_pT_eq_one_of_notMem {u : Pl E} {T : Finset (Pl E)} (h : u ∉ T) (x : IdeleGroup₃ E) : eU u (pT T x).2 = 1 := by
  rw [pT_apply, Prod.snd_prod, map_prod]
  exact Finset.prod_eq_one fun w hw => eU_jI_eq_one_of_ne (fun e => h (by rw [e]; exact hw)) _
theorem finsetPart_localIdele_of_mem {T : Finset (Pl E)} {w : Pl E} (h : w ∈ T) (y : (Fv E w)ˣ) : pT T (localIdeleEmbedding₂ w y) = localIdeleEmbedding₂ w y := by
  rw [pT_apply, Finset.prod_eq_single w (fun u _ e => by rw [eU_jI_eq_one_of_ne e]; exact (AutomorphicRepresentationsGL.jIH u).map_one) (fun c => absurd h c), eU_jI_self_eq]
def fn : IdeleGroup₃ E →* IdeleGroup₃ E := (MonoidHom.inr _ _).comp (MonoidHom.snd _ _)
theorem fn_apply (x : IdeleGroup₃ E) : fn x = (1, x.2) := rfl
def BB (E : Type) [Field E] [NumberField E] : Subgroup (IdeleGroup₃ E) := (IntegralFiniteAdeleUnits E).comap (MonoidHom.snd _ _)
theorem isOpen_BB : IsOpen (BB E : Set (IdeleGroup₃ E)) := AutomorphicRepresentationsGL.isOpen_integralFiniteAdeleUnits.preimage continuous_snd
theorem mem_unitIdeles_iff {x : IdeleGroup₃ E} : x ∈ BB E ↔ ∀ u, ‖AutomorphicRepresentationsGL.ev u x.2.val‖ = 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff
theorem jI_mem_BB_of_norm_eq_one {w : Pl E} (y : (Fv E w)ˣ) (hy : ‖y.val‖ = 1) : localIdeleEmbedding₂ w y ∈ BB E := mem_unitIdeles_iff.2 fun u => by
  by_cases e : u = w
  · subst e; rw [eval_localIdele_self₄, hy]
  · rw [eval_localIdele_of_ne₅ e, norm_one]
theorem finsetPart_mem_unitIdeles {x : IdeleGroup₃ E} (h : x ∈ BB E) (T : Finset (Pl E)) : pT T x ∈ BB E ∧ (pT T x).1 = 1 := by
  rw [pT_apply]
  refine ⟨Subgroup.prod_mem _ fun w _ => jI_mem_BB_of_norm_eq_one _ (mem_unitIdeles_iff.1 h w), ?_⟩
  rw [Prod.fst_prod]
  exact Finset.prod_eq_one fun w _ => rfl
theorem ideleConj_mem_unitIdeles {x : IdeleGroup₃ E} (h : x ∈ BB E) : cI E x ∈ BB E := mem_unitIdeles_iff.2 fun u => by
  have e : AutomorphyLiftingStatement.conjPlace E (AutomorphyLiftingStatement.conjPlace E u) = u := AutomorphyLiftingStatement.cPl_cPl u
  show ‖AutomorphicRepresentationsGL.ev u (cM E x.2.val)‖ = 1
  rw [ev_cM e]
  have n := mem_unitIdeles_iff.1 h (AutomorphyLiftingStatement.conjPlace E u)
  have z : AutomorphicRepresentationsGL.ev (AutomorphyLiftingStatement.conjPlace E u) x.2.val ≠ 0 := fun c => by
    rw [c, norm_zero] at n
    exact zero_ne_one n
  refine (norm_one_iff ((map_ne_zero _).2 z)).2 ?_
  rw [show Valued.v (UnitaryLift.cL e (AutomorphicRepresentationsGL.ev (AutomorphyLiftingStatement.conjPlace E u) x.2.val)) = Valued.v (AutomorphicRepresentationsGL.ev (AutomorphyLiftingStatement.conjPlace E u) x.2.val) from DefiniteUnitaryGroup.valuation_localConj _ e _]
  exact (norm_one_iff z).1 n
theorem open_ker {A : Type} [CommGroup A] [TopologicalSpace A] (L : A →* ℂˣ) (hL : Continuous L) (B : Subgroup A) (hB : IsOpen (B : Set A))
    {M : ℕ} (hM : 0 < M) (h : ∀ y ∈ B, L y ^ M = 1) : IsOpen ((L.ker ⊓ B : Subgroup A) : Set A) := by
  have fin : {z : ℂˣ | z ^ M = 1 ∧ z ≠ 1}.Finite := by
    have : NeZero M := ⟨hM.ne'⟩
    refine (Set.finite_coe_iff.1 (show Finite (((rootsOfUnity M ℂ : Subgroup ℂˣ) : Set ℂˣ)) from (inferInstance : Finite (rootsOfUnity M ℂ)))).subset fun z hz => ?_
    exact (mem_rootsOfUnity M z).2 hz.1
  have e : ((L.ker ⊓ B : Subgroup A) : Set A) = L ⁻¹' ({z : ℂˣ | z ^ M = 1 ∧ z ≠ 1}ᶜ) ∩ B := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun c => c.2 h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra c
      exact h1 ⟨h y h2, c⟩
  rw [e]
  exact (fin.isClosed.isOpen_compl.preimage hL).inter hB

theorem ideleConj_localIdele_of_fixed (y : IdeleGroup₃ E) (h : cI E y = y) (u : Pl E) :
    cI E (localIdeleEmbedding₂ u (eU u y.2)) = localIdeleEmbedding₂ (AutomorphyLiftingStatement.conjPlace E u) (eU (AutomorphyLiftingStatement.conjPlace E u) y.2) := by
  rw [ideleConj_localIdele]
  congr 1
  refine Units.ext ?_
  show UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev u y.2.val) = AutomorphicRepresentationsGL.ev (AutomorphyLiftingStatement.conjPlace E u) y.2.val
  rw [← ev_cM rfl]
  have e : cM E y.2.val = y.2.val := congrArg (fun z : IdeleGroup₃ E => z.2.val) h
  rw [e]
theorem pT_fix {T : Finset (Pl E)} (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace E w ∉ T) {d : IdeleGroup₃ E} (h : cI E d = d) :
    pT T d = cI E (pT (T.image (AutomorphyLiftingStatement.conjPlace E)) (rT T d)) := by
  have inj : Set.InjOn (AutomorphyLiftingStatement.conjPlace E) (T : Set (Pl E)) := fun a _ b _ e => by
    rw [← AutomorphyLiftingStatement.cPl_cPl a, e, AutomorphyLiftingStatement.cPl_cPl]
  rw [pT_apply, pT_apply, Finset.prod_image inj, map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  have e1 : eU (AutomorphyLiftingStatement.conjPlace E w) (rT T d).2 = eU (AutomorphyLiftingStatement.conjPlace E w) d.2 := by
    rw [awayPart_apply, Prod.snd_div, map_div, eU_pT_eq_one_of_notMem (hT w hw), div_one]
  rw [e1, ideleConj_localIdele_of_fixed d h, AutomorphyLiftingStatement.cPl_cPl]
theorem core (Θ : Hecke E) (τ : IdeleGroup₃ E →* ℂˣ) (hc : Continuous τ) (hn : ∀ x, ‖(τ x : ℂ)‖ = 1) (h1 : ∀ u : (FiniteAdeles₄ E)ˣ, τ (1, u) = 1)
    (hu : ∀ x, ‖(Θ.χ x : ℂ)‖ = 1) (hf : ∀ x : IdeleGroup₃ E, x.2 = 1 → cI E x = x → Θ.χ x = τ x) (T : Finset (Pl E))
    (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace E w ∉ T) :
    ∃ ξ : Hecke E, (∀ x, ‖(ξ.χ x : ℂ)‖ = 1) ∧ (∀ x : IdeleGroup₃ E, x.2 = 1 → ξ.χ x * Θ.χ x = τ x) ∧
      (∀ x, ξ.χ x * ξ.χ (cI E x) = 1) ∧ ∀ w ∈ T, ∀ y : (Fv E w)ˣ, ‖y.val‖ = 1 → ξ.χ (localIdeleEmbedding₂ w y) * Θ.χ (localIdeleEmbedding₂ w y) = 1 := by
  obtain ⟨v₀, hv, hv₀⟩ := ex_split' (T ∪ T.image (AutomorphyLiftingStatement.conjPlace E))
  obtain ⟨ε, h0, -, key, -⟩ := sep hv
  obtain ⟨M, hM, hMu⟩ := NonSolubleDescent.EmbeddingConjugation₂.exists_heckeChar_pow_eq_one_on_integral_units Θ
  let Tc := T.image (AutomorphyLiftingStatement.conjPlace E)
  let Λ : IdeleGroup₃ E →* ℂˣ := Θ.χ.comp fn * Θ.χ.comp ((cI E).comp (pT Tc))
  have Λc : Continuous Λ := (Θ.cont.comp (continuous_const.prodMk continuous_snd)).mul
    (Θ.cont.comp (continuous_ideleConj₃.comp (pT_cont Tc)))
  have fin1 : ∀ y ∈ BB E, y.1 = 1 → Θ.χ y ^ M = 1 := fun y hy e => by
    have : y = (1, y.2) := Prod.ext e rfl
    rw [this]
    exact hMu _ hy
  have ΛM : ∀ y ∈ BB E, Λ y ^ M = 1 := fun y hy => by
    show (Θ.χ (fn y) * Θ.χ (cI E (pT Tc y))) ^ M = 1
    have b := finsetPart_mem_unitIdeles hy Tc
    have e1 : (cI E (pT Tc y)).1 = 1 := by
      refine Prod.ext (funext fun w => isEmptyElim w) (funext fun i => ?_)
      show uC ((pT Tc y).1.2 i) = 1
      rw [b.2]
      exact map_one uC
    rw [mul_pow, fin1 (fn y) hy rfl, fin1 _ (ideleConj_mem_unitIdeles b.1) e1, one_mul]
  let U₂ : Subgroup (IdeleGroup₃ E) := (DeepLevelSubgroup v₀ h0).comap (fI E) ⊓ (Λ.ker ⊓ BB E)
  have U₂o : IsOpen (U₂ : Set (IdeleGroup₃ E)) := ((isOpen_deepLevelSubgroup v₀ h0).preimage continuous_divIdeleConj).inter (open_ker Λ Λc _ isOpen_BB hM ΛM)
  let D : Subgroup (IdeleGroup₃ E) := U₂.comap (rT T) ⊓ BB E
  have Do : IsOpen (D : Set (IdeleGroup₃ E)) := (U₂o.preimage (continuous_rT T)).inter isOpen_BB
  have hfI : ∀ d ∈ D, fI E d ∈ DeepLevelSubgroup v₀ h0 := fun d hd => by
    have e : d = rT T d * pT T d := by rw [awayPart_apply]; simp
    rw [e, map_mul]
    refine mul_mem hd.1.1 ?_
    rw [pT_apply, map_prod]
    refine Subgroup.prod_mem _ fun w hw => ?_
    refine fI_jI_mem_UU_of_norm_eq_one h0 (fun c => hv₀ ?_) (fun c => hv₀ ?_) _ (mem_unitIdeles_iff.1 hd.2 w)
    · rw [c]; exact Finset.mem_union_left _ hw
    · rw [c]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
  let tt : IdeleGroup₃ E →* ℂˣ := Θ.χ / τ
  have ttn : ∀ x, ‖(tt x : ℂ)‖ = 1 := fun x => by
    show ‖((Θ.χ x / τ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_div_eq_div_val, norm_div, hu, hn, div_one]
  obtain ⟨χ₁, hχ₁⟩ := AutomorphicRepresentationsGL.ext_hom (((fI E).comp (principalIdele₂ E)).coprod ((fI E).comp D.subtype))
    (tt.comp (D.subtype.comp (MonoidHom.snd _ _))) (by
    rintro ⟨q, d, hd⟩ hk
    have hk' : fI E (principalIdele₂ E q) * fI E d = 1 := hk
    have m1 : fI E (principalIdele₂ E q) ∈ DeepLevelSubgroup v₀ h0 := by
      rw [eq_inv_of_mul_eq_one_left hk']
      exact inv_mem (hfI d hd)
    have sq := key q m1
    have e1 : fI E (principalIdele₂ E q) = 1 := by rw [divIdeleConj_apply, ideleConj_principal₂, sq, div_self']
    rw [e1, one_mul] at hk'
    have fix : cI E d = d := (div_eq_one.1 hk').symm
    show tt d = 1
    have ed : d = (d.1, 1) * fn d := Prod.ext (by simp [fn_apply]) (by simp [fn_apply])
    have f1 : (cI E d).1 = d.1 := congrArg Prod.fst fix
    have fx : cI E ((d.1, 1) : IdeleGroup₃ E) = (d.1, 1) := Prod.ext f1 (by
      show Units.map (cM E) 1 = 1
      exact map_one _)
    have t1 : τ d = τ (d.1, 1) := by
      rw [ed, map_mul, fn_apply, h1, mul_one]
      simp
    have b := finsetPart_mem_unitIdeles hd.2 T
    have efn : fn d = fn (rT T d) * pT T d := by
      refine Prod.ext ?_ ?_
      · simp [fn_apply, b.2]
      · simp [fn_apply, awayPart_apply]
    have t2 : Θ.χ (fn d) = 1 := by
      have l : Λ (rT T d) = 1 := hd.1.2.1
      rw [efn, map_mul, pT_fix hT fix]
      exact l
    have t3 : Θ.χ d = Θ.χ (d.1, 1) := by
      conv_lhs => rw [ed]
      rw [map_mul, t2, mul_one]
    show Θ.χ d / τ d = 1
    rw [t1, t3, hf _ rfl fx, div_self'])
  let κ : IdeleGroup₃ E →* ℂˣ := sI.comp χ₁
  have κq : ∀ q, κ (fI E (principalIdele₂ E q)) = 1 := fun q => by
    have := hχ₁ (q, 1)
    have e : χ₁ (fI E (principalIdele₂ E q)) = 1 := by simpa using this
    show sI _ = 1
    rw [e, map_one]
  have κd : ∀ d ∈ D, κ (fI E d) * tt d = 1 := fun d hd => by
    have := hχ₁ (1, ⟨d, hd⟩)
    have e : χ₁ (fI E d) = tt d := by simpa using this
    show sI _ * _ = 1
    rw [e]
    refine Units.ext ?_
    rw [Units.val_mul, val_normDivSelf, ttn]
    simp [(tt d).ne_zero]
  let ξ₀ : IdeleGroup₃ E →* ℂˣ := κ.comp (fI E)
  have cξ : Continuous ξ₀ := by
    have c := cont_of_open (ξ₀ * tt) D Do fun u hu => κd u hu
    have c2 : Continuous tt := Θ.cont.div' hc
    exact (c.div' c2).congr fun x => by simp
  have ξcI : ∀ x, ξ₀ x * ξ₀ (cI E x) = 1 := fun x => by
    show κ (fI E x) * κ (fI E (cI E x)) = 1
    rw [fI_cI_eq_inv, map_inv, mul_inv_cancel]
  have inD : ∀ x : IdeleGroup₃ E, x.2 = 1 → x ∈ D := fun x hx => by
    have ep : ∀ (S : Finset (Pl E)), pT S x = 1 := fun S => by
      rw [pT_apply]
      refine Finset.prod_eq_one fun w _ => ?_
      rw [hx, map_one]
      exact (AutomorphicRepresentationsGL.jIH w).map_one
    have er : rT T x = x := by rw [awayPart_apply, ep, div_one]
    have b : x ∈ BB E := by
      show x.2 ∈ IntegralFiniteAdeleUnits E
      rw [hx]; exact one_mem _
    refine ⟨?_, b⟩
    show rT T x ∈ U₂
    rw [er]
    refine ⟨fI_mem_UU_of_snd_eq_one hx h0, ?_, b⟩
    show Θ.χ (fn x) * Θ.χ (cI E (pT Tc x)) = 1
    rw [ep, map_one, map_one, mul_one, fn_apply, hx]
    exact map_one _
  refine ⟨⟨ξ₀, cξ, κq⟩, fun x => norm_normDivSelf _, fun x hx => ?_, ξcI, fun w hw y hy => ?_⟩
  · have := κd x (inD x hx)
    show ξ₀ x * Θ.χ x = τ x
    have e : ξ₀ x * (Θ.χ x / τ x) = 1 := this
    rw [mul_div_assoc', div_eq_one] at e
    exact e
  · have m : localIdeleEmbedding₂ w y ∈ D := by
      refine ⟨?_, jI_mem_BB_of_norm_eq_one y hy⟩
      show rT T (localIdeleEmbedding₂ w y) ∈ U₂
      rw [awayPart_apply, finsetPart_localIdele_of_mem hw, div_self']
      exact one_mem _
    have := κd _ m
    have e : ξ₀ (localIdeleEmbedding₂ w y) * (Θ.χ (localIdeleEmbedding₂ w y) / τ (localIdeleEmbedding₂ w y)) = 1 := this
    have t : τ (localIdeleEmbedding₂ w y) = 1 := h1 _
    rw [t, div_one] at e
    exact e

theorem ex_sub (T : Finset (Pl E)) (h : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace E w ≠ w) :
    ∃ S ⊆ T, (∀ w ∈ S, AutomorphyLiftingStatement.conjPlace E w ∉ S) ∧ ∀ w ∈ T, w ∈ S ∨ AutomorphyLiftingStatement.conjPlace E w ∈ S := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    by_cases c : AutomorphyLiftingStatement.conjPlace E a ∈ S
    · refine ⟨S, h1.trans (Finset.subset_insert _ _), h2, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact .inr c
      · exact h3 w hw
    · refine ⟨insert a S, Finset.insert_subset_insert _ h1, fun w hw => ?_, fun w hw => ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · intro m
          rcases Finset.mem_insert.1 m with e | m
          · exact h _ (Finset.mem_insert_self _ _) e
          · exact c m
        · intro m
          rcases Finset.mem_insert.1 m with e | m
          · exact c (by rw [← e, AutomorphyLiftingStatement.cPl_cPl]; exact hw)
          · exact h2 w hw m
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact .inl (Finset.mem_insert_self _ _)
        · rcases h3 w hw with m | m
          · exact .inl (Finset.mem_insert_of_mem m)
          · exact .inr (Finset.mem_insert_of_mem m)
theorem exists_correction_mul_eq_one_on_units (Θ : Hecke E) (τ : IdeleGroup₃ E →* ℂˣ) (hc : Continuous τ) (hn : ∀ x, ‖(τ x : ℂ)‖ = 1) (h1 : ∀ u : (FiniteAdeles₄ E)ˣ, τ (1, u) = 1)
    (hu : ∀ x, ‖(Θ.χ x : ℂ)‖ = 1) (hf : ∀ x : IdeleGroup₃ E, x.2 = 1 → cI E x = x → Θ.χ x = τ x) (T : Finset (Pl E))
    (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ (AutomorphyLiftingStatement.conjPlace E w ∈ T → ∀ y : (Fv E w)ˣ, ‖y.val‖ = 1 → Θ.χ (localIdeleEmbedding₂ w y) * Θ.χ (cI E (localIdeleEmbedding₂ w y)) = 1)) :
    ∃ ξ : Hecke E, (∀ x, ‖(ξ.χ x : ℂ)‖ = 1) ∧ (∀ x : IdeleGroup₃ E, x.2 = 1 → ξ.χ x * Θ.χ x = τ x) ∧
      (∀ x, ξ.χ x * ξ.χ (cI E x) = 1) ∧ ∀ w ∈ T, ∀ y : (Fv E w)ˣ, ‖y.val‖ = 1 → ξ.χ (localIdeleEmbedding₂ w y) * Θ.χ (localIdeleEmbedding₂ w y) = 1 := by
  obtain ⟨S, s1, s2, s3⟩ := ex_sub T fun w hw => (hT w hw).1
  obtain ⟨ξ, a, b, c, d⟩ := core Θ τ hc hn h1 hu hf S s2
  refine ⟨ξ, a, b, c, fun w hw y hy => ?_⟩
  rcases s3 w hw with m | m
  · exact d w m y hy
  · have hb : cI E (localIdeleEmbedding₂ w y) ∈ BB E := ideleConj_mem_unitIdeles (jI_mem_BB_of_norm_eq_one y hy)
    rw [ideleConj_localIdele] at hb
    have nz := mem_unitIdeles_iff.1 hb (AutomorphyLiftingStatement.conjPlace E w)
    rw [eval_localIdele_self₄] at nz
    have e1 := d _ m _ nz
    rw [← ideleConj_localIdele] at e1
    have e2 := c (localIdeleEmbedding₂ w y)
    have e3 := (hT w hw).2 (s1 m) y hy
    have : (ξ.χ (localIdeleEmbedding₂ w y) * Θ.χ (localIdeleEmbedding₂ w y)) * (ξ.χ (cI E (localIdeleEmbedding₂ w y)) * Θ.χ (cI E (localIdeleEmbedding₂ w y))) = 1 := by
      rw [mul_mul_mul_comm, e2, e3, one_mul]
    rwa [e1, mul_one] at this
end UnitaryTraceFormula.PolarisableRepresentation
namespace UnitaryTraceFormula
open UnramifiedReciprocity PolarisableRepresentation
theorem thetaFix {E : Type} [Field E] [NumberField E] [IsCMField E] (Θ : Hecke E) (hu : ∀ x, ‖(Θ.χ x : ℂ)‖ = 1) (T : Finset (Pl E))
    (hT : ∀ w ∈ T, AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ (AutomorphyLiftingStatement.conjPlace E w ∈ T → ∀ y : (Fv E w)ˣ, ‖y.val‖ = 1 → Θ.χ (localIdeleEmbedding₂ w y) * Θ.χ (cI E (localIdeleEmbedding₂ w y)) = 1)) :
    ∃ ξ : Hecke E, (∀ x, ‖(ξ.χ x : ℂ)‖ = 1) ∧ (∀ (i : CP E) (z : ℂˣ), ξ.χ (AutomorphicRepresentationsGL.iC i z) = 1) ∧ (∀ x, ξ.χ x * ξ.χ (cI E x) = 1) ∧
      ∀ w ∈ T, (Θ.hmul ξ).Unr w := by
  let dd : IdeleGroup₃ E →* IdeleGroup₃ E := MonoidHom.id _ / fn
  let τ : IdeleGroup₃ E →* ℂˣ := Θ.χ.comp dd
  have e : ∀ x : IdeleGroup₃ E, x.2 = 1 → dd x = x := fun x hx => by
    show x / fn x = x
    rw [fn_apply, hx]
    exact div_one x
  obtain ⟨ξ, a, b, c, d⟩ := exists_correction_mul_eq_one_on_units Θ τ (Θ.cont.comp (continuous_id.div' (continuous_const.prodMk continuous_snd))) (fun x => hu _)
    (fun u => by
      show Θ.χ ((1, u) / fn (1, u)) = 1
      rw [fn_apply, div_self', map_one]) hu (fun x hx _ => by
      show _ = Θ.χ _
      rw [e x hx]) T hT
  refine ⟨ξ, a, fun i z => ?_, c, fun w hw y hy => ?_⟩
  · have := b (AutomorphicRepresentationsGL.iC i z) rfl
    have t : τ (AutomorphicRepresentationsGL.iC i z) = Θ.χ (AutomorphicRepresentationsGL.iC i z) := congrArg Θ.χ (e (AutomorphicRepresentationsGL.iC i z) rfl)
    rw [t, mul_eq_right] at this
    exact this
  · rw [AutomorphicRepresentationsGL.Hecke.loc_apply]
    have := d w hw y hy
    rw [mul_comm] at this
    exact this
end UnitaryTraceFormula

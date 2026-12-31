import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ProductGroups
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.JacquetIntegrals
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SeparationLemma
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Pointwise TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : JD v ι G) {π : Representation ℂ G V} {μ : ι → ℤ}
theorem JD.U_le_G0 (h : μ ∈ D.Λ) : D.U μ ≤ D.G0 := fun u hu => by
  obtain ⟨k, hk⟩ := D.shrink (isCompact_singleton (x := u)) (by simpa using hu) one_pos
  have := D.hc_K (D.J_le _ (hk _ (nsmul_mem h k) (D.gap_nsmul μ k) u rfl))
  rw [D.hc_mul, D.hc_mul, D.hc_inv] at this
  simpa [D.mem_G0] using this
theorem JD.cusp_tw {χ : G →* ℂˣ} (h : ∀ g ∈ D.G0, χ g = 1) (hc : D.Cusp π) : D.Cusp (tw π χ) := fun μ a b => by
  rw [cv_tw_eq_of_trivial fun u hu => h u (D.U_le_G0 a hu), hc μ a b]
open Classical in
theorem JD.mem_G0_of {g} (h : ∀ a, D.bn (D.r a) g = 1) : g ∈ D.G0 :=
  funext fun a => (D.hc_eq (k := 0) (by convert h a; simp)).trans (by simp)
theorem GeneratesIrreducible.irr {x : V} (h : GeneratesIrreducible π x) (h0 : x ≠ 0) : Irred (sub π _ (gen_inv {x})) :=
  ⟨⟨⟨⟨x, mem_gen' rfl⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩, fun B hB =>
    (h _ (Submodule.map_subtype_le _ B) ((eqOn_val _).map hB le_top)).imp
    (fun e => Submodule.map_injective_of_injective (gen π {x}).subtype_injective (by simpa using e))
    fun e => Submodule.map_injective_of_injective (gen π {x}).subtype_injective (by simpa using e)⟩
theorem fg_gen (x : V) : IsFinitelyGeneratedRep (sub π _ (gen_inv {x})) := ⟨{⟨x, mem_gen' rfl⟩}, Submodule.map_injective_of_injective
    (gen π {x}).subtype_injective (by rw [(eqOn_val _).gen]; simp)⟩
include D in
theorem JD.exists_generatesIrreducible_of_admissible {x : V} (h0 : x ≠ 0) (ha : Admis (sub π _ (gen_inv {x}))) :
    ∃ y ∈ gen π {x}, y ≠ 0 ∧ GeneratesIrreducible π y := by
  have : Nontrivial (gen π {x}) := ⟨⟨⟨x, mem_gen' rfl⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨A, hA, a0, hm⟩ := D.exists_irr_sub ha (fg_gen x)
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff A).1 a0
  have key : ∀ B ≤ A.map (gen π {x}).subtype, Inv π B → B = ⊥ ∨ B = A.map (gen π {x}).subtype := fun B hB hB' => by
    have e := Submodule.map_comap_eq_of_le (f := (gen π {x}).subtype)
      (hB.trans (Submodule.map_subtype_le _ _) |>.trans (Submodule.range_subtype _).ge)
    refine (hm (B.comap _) (fun z hz => ?_) ((eqOn_val _).comap hB')).imp (fun h => by rw [← e, h]; simp)
      fun h => by rw [← e, h]
    obtain ⟨w, hw, e⟩ := hB hz; exact Subtype.ext e ▸ hw
  have y0' : y.1 ≠ 0 := fun e => y0 (Subtype.ext e)
  have := (key (gen π {y.1}) (gen_le ((eqOn_val _).map hA le_top) (by simpa using hy)) (gen_inv _)).resolve_left
    fun e => y0' (e.le (mem_gen' rfl))
  exact ⟨y, y.2, y0', fun B hB hB' => this ▸ key B (this ▸ hB) hB'⟩
end
theorem irrAdmFn_of {ι : Type} [Fintype ι] [DecidableEq ι] {𝒱 : Submodule ℂ (GL ι (Fv F v) → ℂ)} (h : IsRightInvariantSpace 𝒱)
    (h0 : 𝒱 ≠ ⊥) (hs : ∀ f ∈ 𝒱, FSmooth f) (hi : ∀ 𝒱' ≤ 𝒱, IsRightInvariantSpace 𝒱' → 𝒱' = ⊥ ∨ 𝒱' = 𝒱) : IrrAdmFn 𝒱 :=
  ⟨h, h0, hs, hi, inIrrAdm v ι 𝒱 h hs hi⟩
theorem gl_G0 {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι (Fv F v)} (h : ‖g.val.det‖ = 1) : g ∈ (glD v ι).G0 :=
  JD.mem_G0_of _ fun a => by
    classical
    rw [← h, ← det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (p := (glD v ι).r a) fun _ => trivial)]
    unfold JD.bn; congr!
theorem cv_radGL_comp_perm_eq_top {π : Representation ℂ (GL (Fin n) (Fv F v)) V} (s : Equiv.Perm (Fin n)) {μ : Fin n → ℤ}
    (h : cv π (unipotentRadicalGL μ _) = ⊤) : cv π (unipotentRadicalGL (μ ∘ s) _) = ⊤ := eq_top_iff.2 fun x _ => by
  rw [← pi_inv (π := π) (permGL _ s) x]
  refine action_mem_coinvariantsKer_of_conj (A := unipotentRadicalGL μ _) (fun u hu => mem_unipotentRadicalGL.2 fun a b e => ?_) (by simp [h])
  rw [inv_inv, mul_permGL, permGL_inv_mul, mem_unipotentRadicalGL.1 hu _ _ e]; simp [one_apply]
theorem exists_std (π : Representation ℂ (GL (Fin n) (Fv F v)) V) [Nontrivial V] : ∃ μ : Fin n → ℤ, Antitone μ ∧
    cv π (unipotentRadicalGL μ _) ≠ ⊤ ∧ ((glD v _).levi μ trivial).Cusp ((glD v _).jac π μ) := by
  obtain ⟨μ, h, h0, hc⟩ := (glD v (Fin n)).exists_cusp_jac (π := π)
  let s := Tuple.sort (-μ)
  have e : ∀ f : Fin n → ℤ, (f ∘ s) ∘ s.symm = f := fun f => funext fun a => by simp
  have e' : ∀ f : Fin n → ℤ, (f ∘ s.symm) ∘ s = f := fun f => funext fun a => by simp
  refine ⟨μ ∘ s, fun a b h => by simpa using Tuple.monotone_sort (-μ) h, fun h => h0 (e μ ▸ cv_radGL_comp_perm_eq_top s.symm h),
    fun ν _ c => eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨N, hN⟩ := exists_big (ν ∘ s.symm)
  have h1 : cv π (unipotentRadicalGL (N • μ + ν ∘ s.symm) _) = ⊤ := eq_top_iff.2 fun y _ =>
    ((glD v _).trans (ν := ν ∘ s.symm) h (hN μ) (fun a b e => by simp [e]) y).2 (by
      rw [hc _ trivial fun c' => c fun a b r => by simpa using c' (s a) (s b) ⟨trivial, r.2⟩]; trivial)
  exact ((glD v _).trans (lam := (N • μ + ν ∘ s.symm) ∘ s) trivial (fun a b => hN μ _ _)
    (fun a b e => by simp [show μ (s a) = μ (s b) from e]) x).1 ((cv_radGL_comp_perm_eq_top s h1).ge trivial)
theorem exists_blocks {μ : Fin n → ℤ} (h : Antitone μ) : ∃ β : Blocks n, ∀ a b, β.blk a ≤ β.blk b ↔ μ b ≤ μ a := by
  let T := Finset.univ.image (-μ)
  let e := T.orderIsoOfFin rfl
  let b : Fin n → Fin T.card := fun a => e.symm ⟨-μ a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hb : ∀ a c, b a ≤ b c ↔ μ c ≤ μ a := fun a c => by simp [b, ← Subtype.coe_le_coe]
  refine ⟨⟨_, b, fun a c e => (hb a c).2 (h e), fun i => ?_⟩, hb⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (e i).2
  exact ⟨a, by simp [b, show -μ a = _ from ha]⟩
section blk
variable {β : Blocks n} {μ : Fin n → ℤ} (hb : ∀ a b, β.blk a ≤ β.blk b ↔ μ b ≤ μ a)
include hb
theorem blk_eq (a b) : μ a = μ b ↔ β.blk a = β.blk b := by simp only [le_antisymm_iff, hb, and_comm]
theorem rad_blk : unipotentRadicalGL (fun a => -(β.blk a : ℤ)) (Fv F v) = unipotentRadicalGL μ _ := Subgroup.ext fun g => by
  simp [mem_unipotentRadicalGL, Rad, hb]
def eL : (∀ i, GL (β.B i) (Fv F v)) →* (glD v (Fin n)).L μ := β.levi.codRestrict _ fun l =>
  mem_weightLeviGL.2 fun a b e => dif_neg fun e' => e ((blk_eq hb a b).2 e'.symm)
theorem leviEquiv_val (l i) (a b : β.B i) : (eL (v := v) hb l).1.val a.1 b.1 = (l i).val a b := 
  β.leviMatrix_apply_block (fun i => (l i).val) i a b
theorem surjective_eL : Function.Surjective (eL (v := v) hb) := fun g => by
  obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := g.1) fun a b e => mem_weightLeviGL.1 g.2 a b fun e' => e.ne' ((blk_eq hb a b).1 e')
  refine ⟨l, Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))⟩
  by_cases e : μ a = μ b
  · exact (leviEquiv_val hb l _ ⟨a, rfl⟩ ⟨b, ((blk_eq hb a b).1 e).symm⟩).trans (hl.2 _ ⟨a, rfl⟩ ⟨b, _⟩).symm
  · rw [mem_weightLeviGL.1 g.2 a b e, mem_weightLeviGL.1 (eL hb l).2 a b e]
theorem continuous_eL : Continuous (eL (v := v) hb) := by
  refine Continuous.subtype_mk (cont_gl (fun a b => ?_) fun a b => ?_) _
  · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
    exacts [(gl_entry_cont _ _).comp (continuous_apply _), continuous_const]
  · simp only [← map_inv, Blocks.levi_val, Blocks.leviMatrix]; split_ifs
    exacts [(gl_inv_entry_cont _ _).comp (continuous_apply _), continuous_const]
theorem eL_of_norm_det_eq_one {l} (h : ∀ i, ‖(l i).val.det‖ = 1) : eL (v := v) hb l ∈ ((glD v _).levi μ trivial).G0 :=
  JD.mem_G0_of _ fun a => by
    classical
    rw [← h (β.blk a), ← det_submatrix_equiv_self (Equiv.subtypeEquivRight
      (p := ((glD v _).levi μ trivial).r a) (q := fun b => β.blk b = β.blk a) fun b =>
        ⟨fun r => ((blk_eq hb _ _).1 r.2).symm, fun e => ⟨trivial, (blk_eq hb _ _).2 e.symm⟩⟩)]
    unfold JD.bn; congr!
    exact Matrix.ext fun b c => leviEquiv_val hb l _ ⟨_, ((blk_eq hb _ _).1 b.2.2).symm⟩ ⟨_, ((blk_eq hb _ _).1 c.2.2).symm⟩
theorem res_cusp {σ : Representation ℂ ((glD v (Fin n)).L μ) W} (hc : ((glD v _).levi μ trivial).Cusp σ) (i) :
    (glD v _).Cusp (res (σ.comp (eL hb)) i) := fun ν _ c => by
  classical
  let ν' : Fin n → ℤ := fun a => if h : β.blk a = i then ν ⟨a, h⟩ else 0
  have h1 : ∀ a : β.B i, ν' a = ν a := fun a => dif_pos a.2
  refine top_le_iff.1 ((hc ν' trivial fun c' => c fun a b _ => by
    rw [← h1, ← h1]; exact c' _ _ ⟨trivial, (blk_eq hb _ _).2 (a.2.trans b.2.symm)⟩).ge.trans (coinvariantsKer_le₂ fun u hu x => ?_))
  obtain ⟨l, rfl⟩ := surjective_eL hb u
  have hu' : ∀ j (a b : β.B j), ν' a ≤ ν' b → (l j).val a b = (1 : Matrix _ _ _) a b := fun j a b e => by
    rw [← leviEquiv_val hb, show (eL hb l).1.val a b = _ from mem_unipotentRadicalGL.1 hu a.1 b.1 e]; simp [one_apply, Subtype.ext_iff]
  have : l = Pi.mulSingle i (l i) := funext fun j => by
    by_cases e : j = i
    · subst e; simp
    · rw [Pi.mulSingle_eq_of_ne e]
      exact Units.ext (Matrix.ext fun a b => hu' j a b (by simp [ν', a.2, b.2, e]))
  rw [this]
  exact action_sub_mem_coinvariantsKer (π := res (σ.comp (eL hb)) i) (mem_unipotentRadicalGL.2 fun a b e => hu' i a b (by rwa [h1, h1])) x
end blk
theorem unr_char {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (χ : GL ι (Fv F v) →* ℂˣ)
    (h : ∀ g, ‖g.val.det‖ = 1 → χ g = 1) : ∃ s : ℂ, ∀ g, (χ g : ℂ) = (‖g.val.det‖ : ℂ) ^ s := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  let d := tG v (Pi.single a (-1) : ι → ℤ)
  have hd : ‖d.val.det‖ = qv v := by
    rw [uniformizerTorus_val, det_diagonal, Finset.prod_eq_single a (fun b _ e => by simp [e]) (by simp), norm_unif_zpow]; simp
  have l0 : (Real.log (qv v) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (one_lt_residueCard₇ v)).ne'
  refine ⟨Complex.log (χ d) / Real.log (qv v), fun g => ?_⟩
  obtain ⟨k, hk⟩ := exists_norm_zpow g.det_ne_zero
  have h1 : ‖(d ^ k).val.det‖ = qv v ^ k := by
    rw [← GeneralLinearGroup.val_det_apply, map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow,
      GeneralLinearGroup.val_det_apply, hd]
  have h2 := h (g * (d ^ k)⁻¹) (by
    rw [← GeneralLinearGroup.val_det_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
      GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, h1, hk, mul_inv_cancel₀ (zpow_pos (residueCard_pos₃ v) _).ne'])
  rw [map_mul, map_inv, mul_inv_eq_one, map_zpow] at h2
  rw [h2, hk, Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos (residueCard_pos₃ v) _).ne'),
    ← Complex.ofReal_log (zpow_pos (residueCard_pos₃ v) _).le, Real.log_zpow, Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ l0,
    Complex.ofReal_intCast, Complex.exp_int_mul, Complex.exp_log (χ d).ne_zero, Units.val_zpow_eq_zpow_val]
def mkSq {ι : Type} [Fintype ι] [DecidableEq ι] (π : Representation ℂ (GL ι (Fv F v)) V) (hs : Smooth π) (hi : Irred π)
    {ip} (hp : IsInvariantInnerProduct π ip) (sc : ∀ y z, ∃ K, IsCompact K ∧ ∀ g : GL ι (Fv F v), ‖g.val.det‖ = 1 →
      ip y (π g z) ≠ 0 → g ∈ K) : SqInt v ι :=
  { V := V, π := π, smooth := hs, irr := hi, ip := ip, ip_pos := hp.1, ip_symm := hp.2.1, ip_inv := hp.2.2
    sq := fun y z => by
      obtain ⟨K, a, b⟩ := sc y z
      obtain ⟨B, hB⟩ := ((orb_fin hs a z).image fun w => ‖ip y w‖₊).bddAbove
      calc _ ≤ ∫⁻ g, K.indicator (fun _ => (B : ENNReal) ^ 2) g ∂normalizedHaar _ (IntegralGLSubgroup v ι) := by
            rw [← lintegral_indicator ((isClosed_eq (gl_det_cont.norm) continuous_const).measurableSet)]
            refine lintegral_mono fun g => Set.indicator_le' (fun g hg => ?_) (fun _ _ => zero_le) g
            by_cases e : ip y (π g z) = 0
            · simp [e]
            · rw [Set.indicator_of_mem (b g hg e)]
              exact pow_le_pow_left' (ENNReal.coe_le_coe.2 (hB ⟨_, ⟨g, b g hg e, rfl⟩, rfl⟩)) 2
        _ < ⊤ := by
            rw [lintegral_indicator a.measurableSet, setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp) a.measure_lt_top }
theorem unr_prod {β : Blocks n} (χ : (∀ i, GL (β.B i) (Fv F v)) →* ℂˣ)
    (h : ∀ l, (∀ i, ‖(l i).val.det‖ = 1) → χ l = 1) :
    ∃ s : Fin β.r → ℂ, ∀ l, (χ l : ℂ) = ∏ i, (‖(l i).val.det‖ : ℂ) ^ s i := by
  choose s hs2 using fun i => haveI : Nonempty (β.B i) := let ⟨a, h⟩ := β.surj i; ⟨⟨a, h⟩⟩
    unr_char (v := v) (χ.comp (MonoidHom.mulSingle (fun i => GL (β.B i) (Fv F v)) i)) fun g hg =>
      h (Pi.mulSingle i g) fun j => by
      by_cases e : j = i
      · subst e; simpa using hg
      · simp [e]
  refine ⟨s, fun l => ?_⟩
  simp only [← hs2]
  rw [← Units.coe_prod]; congr 1
  exact (congrArg χ (Finset.noncommProd_mulSingle l).symm).trans
    ((Finset.map_noncommProd _ _ _ χ).trans (Finset.noncommProd_eq_prod _ _))
theorem cusp_fam {β : Blocks n} {μ : Fin n → ℤ} (hb : ∀ a b, β.blk a ≤ β.blk b ↔ μ b ≤ μ a)
    {σ : Representation ℂ ((glD v (Fin n)).L μ) W} (hs : Smooth σ) (hi : Irred σ)
    (hc : ((glD v _).levi μ trivial).Cusp σ) : ∃ (δ : ∀ i, SqInt v (β.B i)) (s : Fin β.r → ℂ)
    (M : (⟨β, δ⟩ : Fam n v).Y ≃ₗ[ℂ] W), (⟨β, δ⟩ : Fam n v).IsSupercuspidalFamily₂ ∧ ∀ l y,
      σ (eL hb l) (M y) = (∏ i, (‖(l i).val.det‖ : ℂ) ^ s i) • M (G4.dl ⟨β, δ⟩ l y) := by
  classical
  set D := (glD v (Fin n)).levi μ trivial
  have := hi.1
  obtain ⟨χ, h1, h2⟩ := D.exists_tw (D.cen_scalar hs hi)
  have hs' := D.smooth_tw h1 hs
  have hc' := D.cusp_tw h1 hc
  obtain ⟨ip, hp⟩ := D.exists_invariantInner_of_cuspidal hs' (irr_tw hi) (D.cusp_cpt hs' hc') h2
  let ρ : Representation ℂ _ W := (tw σ χ).comp (eL hb)
  have sm : ∀ i, Smooth (res ρ i) := fun i => smooth_comp (smooth_comp hs' _ (continuous_eL hb)) _ (continuous_mulSingle (A := fun i => GL (β.B i) (Fv F v)) i)
  have cu : ∀ i x, (glD v _).Cpt (sub (res ρ i) _ (gen_inv {x})) := fun i x =>
    (glD v _).cusp_cpt (smooth_sub (sm i) _) ((res_cusp hb hc' i).cuspidal_of_subquotient (sm i) (subquotient_subrepresentation _))
  obtain ⟨x, x0, hx⟩ := exists_generatesIrreducible_forall_factors (ρ := ρ) fun i x x0 => (glD v _).exists_generatesIrreducible_of_admissible x0
    ((glD v _).cpt_adm (smooth_sub (sm i) _) (fg_gen x) (cu i x) fun ν hν c => by
      obtain ⟨c, e⟩ := D.schur hs' (irr_tw hi) (res ρ i ((glD v _).t ν)) fun g => by
        obtain ⟨l, rfl⟩ := surjective_eL hb g
        refine (Commute.map (funext fun j => ?_) ρ).eq
        by_cases e : j = i
        · subst e; simp [(glD v _).t_cen hν c]
        · simp [e]
      exact ⟨c, LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun e y.1)⟩)
  let ip' := fun i => (ip.domRestrict₁₂ (gen (res ρ i) {x}) (gen (res ρ i) {x}))
  have hp' : ∀ i, IsInvariantInnerProduct (sub (res ρ i) _ (gen_inv {x})) (ip' i) := fun i =>
    ⟨fun y hy => hp.1 _ fun e => hy (Subtype.ext e), fun y z => hp.2.1 _ _, fun g y z => hp.2.2 _ _ _⟩
  have sc : ∀ i y z, ∃ K, IsCompact K ∧ ∀ g : GL (β.B i) (Fv F v), ‖g.val.det‖ = 1 →
      ip' i y (sub (res ρ i) _ (gen_inv {x}) g z) ≠ 0 → g ∈ K := fun i y z =>
    let ⟨C, a, b⟩ := (glD v _).coef_cpt (smooth_sub (sm i) _) (cu i x) (χ := 1) (fun _ _ => rfl)
      (ip := ip' i) (by convert hp' i; ext; simp) y z
    ⟨C, a, fun g hg => b g (gl_G0 hg)⟩
  let δ : ∀ i, SqInt v (β.B i) := fun i =>
    mkSq _ (smooth_sub (sm i) _) ((hx i).irr x0) (hp' i) (sc i)
  obtain ⟨m, m0, hm⟩ := exists_tensor (ρ := ρ) x
  have eq : EqOn (G4.dl ⟨β, δ⟩) ρ ⊤ m := fun l y _ => hm l y
  have mn : m ≠ 0 := fun e => x0 (by rw [← m0, e]; rfl)
  have inj : Function.Injective m := LinearMap.ker_eq_bot.1 ((invariant_dl_eq_bot_or_top ⟨β, δ⟩ _ (eq.comap (B := ⊥)
    fun g x hx => by simp_all)).resolve_right fun h' => mn (LinearMap.ker_eq_top.1 h'))
  have sur := eq.surj ⟨this, fun B hB => (irr_tw (χ := χ) hi).2 B fun g => by
    obtain ⟨l, rfl⟩ := surjective_eL hb g; exact hB l⟩ mn
  obtain ⟨s, hs2⟩ := unr_prod (χ.comp (eL hb))⁻¹ fun l hl => by simp [h1 _ (eL_of_norm_det_eq_one hb hl)]
  refine ⟨δ, s, LinearEquiv.ofBijective m ⟨inj, fun w => (sur.ge (Submodule.mem_top (x := w))).imp fun _ => And.right⟩, sc,
    fun l y => ?_⟩
  rw [← hs2]
  refine Eq.trans (?_ : σ _ (m y) = _) (congrArg _ (eq l y trivial).symm)
  simp [ρ, smul_smul]
  rfl
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
theorem Jac.subquotient_generated_image {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G V}
    {ρ : Representation ℂ G W} {T : V →ₗ[ℂ] W} (e : EqOn π ρ ⊤ T) (ξ : V) : SubQ π (sub ρ _ (gen_inv {T ξ})) := by
  obtain ⟨r, hr⟩ := (gen ρ {T ξ}).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have h : ∀ y (hy : y ∈ gen ρ {T ξ}), r y = ⟨y, hy⟩ := fun y hy => LinearMap.congr_fun hr ⟨y, hy⟩
  refine ⟨(gen ρ {T ξ}).comap T, r ∘ₗ T, e.comap (gen_inv _), eq_top_iff.2 fun y _ => ?_, fun g y hy => ?_⟩
  · obtain ⟨w, -, hw⟩ := gen_le (e.map inv_top le_rfl) (S := {T ξ}) (by rintro _ rfl; exact ⟨_, trivial, rfl⟩) y.2
    exact ⟨w, by simp [hw], by simp [hw, h]⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, e g y trivial, h _ hy, h _ (gen_inv _ g _ hy)]; rfl
theorem exists_emb (π : Representation ℂ (GL (Fin n) (Fv F v)) V) (hs : Smooth π) (hi : Irred π) :
    ∃ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ ∧ ∃ z, ∃ T : V →ₗ[ℂ] 𝔤.Fn, Function.Injective T ∧ (∀ x, T x ∈ 𝔤.InducedFamilySpace z) ∧
      (∀ g x, T (π g x) = rt g (T x)) ∧ cv π (unipotentRadicalGL (fun a => -(𝔤.β.blk a : ℤ)) _) ≠ ⊤ := by
  have := hi.1
  obtain ⟨μ, h, h0, hc⟩ := exists_std π
  obtain ⟨β, hb⟩ := exists_blocks h
  set D := glD v (Fin n)
  have : Nontrivial (V ⧸ cv π (D.U μ)) := Submodule.Quotient.nontrivial_iff.2 h0
  obtain ⟨B, hB, hi'⟩ := exists_max (D.jac_fg (μ := μ) trivial hs (irr_fg hi))
  obtain ⟨δ, s, M, sc, hM⟩ := cusp_fam hb (smooth_quo (D.jac_smooth hs) hB) hi' (hc.cuspidal_of_subquotient (D.jac_smooth hs) (subquotient_quotient hB))
  have pm : IsParabolicModuleMap π (D.U μ) (quo _ B hB) (B.mkQ ∘ₗ (cv π (D.U μ)).mkQ) :=
    ⟨fun _ _ => rfl, fun u hu x => congrArg B.mkQ (D.jac_pmap.2 u hu x)⟩
  have q0 : B.mkQ ∘ₗ (cv π (D.U μ)).mkQ ≠ 0 := fun e => by
    have := hi'.1
    obtain ⟨y, hy⟩ := exists_ne (0 : _ ⧸ B)
    obtain ⟨x, rfl⟩ := (B.mkQ_surjective.comp (Submodule.mkQ_surjective _)) y
    exact hy (LinearMap.congr_fun e x)
  refine ⟨⟨β, δ⟩, sc, fun i => s i - β.rho i,
    M.symm.toLinearMap.compLeft _ ∘ₗ (ind _ _).subtype ∘ₗ frob hs pm, fun x y e => ?_, fun x => ?_, fun g x => ?_,
    by rwa [rad_blk hb]⟩
  · exact (frob_eq hs pm).inj hi (frob_ne hs pm q0) (Subtype.ext (funext fun g => M.symm.injective (congrFun e g)))
  · refine Fam.mem_Pi.2 ⟨(frob hs pm x).2.1.comp M.symm, fun l p g hp => M.injective ?_⟩
    have hu : p * (β.levi l)⁻¹ ∈ D.U μ := (rad_blk (v := v) hb).le (Blocks.hasLeviComponent_iff_mul_inv_mem.1 hp)
    have := (frob hs pm x).2.2 (eL hb l) _ (D.conj_mem_unipotentRadical₂ μ _ (inv_mem (D.L_le μ (eL hb l).2)) _ hu) g
    simp only [sub_add_cancel, map_smul]
    refine Eq.trans ?_ (hM l _)
    simp only [LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Submodule.subtype_apply]
    rw [← this]; congr 1; simp [show (eL hb l).1 = β.levi l from rfl, mul_assoc]
  · exact funext fun a => congrArg M.symm (congrFun (congrArg Subtype.val (frob_eq hs pm g x trivial)) a)
variable (v n) in
theorem inSupp1 : ∀ 𝒱 : Submodule ℂ (FnL n v), IrrAdmFn 𝒱 → ∃ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ ∧ ∃ z, 𝔤.SubQ z 𝒱 := fun 𝒱 h => by
  obtain ⟨𝔤, sc, z, T, inj, hT, e, -⟩ := exists_emb h.1.rep (rep_smooth h.1 h.2.2.1) (rep_irr h.1 h.2.1 h.2.2.2.1)
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have hr : ∀ x, r (T x) = x := LinearMap.congr_fun hr
  refine ⟨𝔤, sc, z, LinearMap.range T, by rintro _ ⟨x, rfl⟩; exact hT x, ?_, 𝒱.subtype ∘ₗ r, ?_, ?_⟩
  · rintro g _ ⟨x, rfl⟩; exact ⟨_, e g x⟩
  · refine le_antisymm (by rintro _ ⟨x, -, rfl⟩; exact (r x).2) fun x hx => ⟨_, ⟨⟨x, hx⟩, rfl⟩, by simp [hr]⟩
  · rintro g _ ⟨x, rfl⟩; rw [← e]; simp only [LinearMap.comp_apply, hr]; rfl
theorem Pi_admis (𝔣 : Fam n v) (z) : Admis (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep :=
  (glD v _).adm_iff.2 ⟨rep_smooth _ fun _ => Fam.smooth_of_mem_inducedFamilySpace, fun m hm =>
    Pi_adm (fun i => admissible_of_smooth_irreducible_GL v _ (𝔣.δ i).smooth (𝔣.δ i).irr) z hm⟩
theorem inSupp3 (hW : WhittakerFunctionals.GenericAtAllFinitePlaces F n) (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) (h1 : χ ≠ 1) :
    ∀ (𝔣 : Fam n v) z, ∃ 𝒱, IrrAdmFn 𝒱 ∧ 𝒱 ≤ 𝔣.FamilyWhittakerModel χ z := fun 𝔣 z => by
  obtain ⟨W, hW, h0⟩ := WhittakerFunctionals.exists_mem_whittakerModel_one_ne_zero (WhittakerFunctionals.inJac hc h1 (hW v χ 𝔣 hc h1)) z
  have : ∃ Λ, 𝔣.IsWhittakerFunctional₂ χ z Λ ∧ ∃ ξ ∈ 𝔣.InducedFamilySpace z, (fun a => Λ (rt a ξ)) ≠ 0 := by
    by_contra h; push Not at h
    have : 𝔣.FamilyWhittakerModel χ z ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨Λ, a, ξ, b, rfl⟩; exact h Λ a ξ b)
    exact h0 (by rw [show W = 0 from this hW]; rfl)
  obtain ⟨Λ, a, ξ, b, c⟩ := this
  let ρ := (𝔣.rInv_whittakerModel (ψ := χ) z).rep
  let T : 𝔣.InducedFamilySpace z →ₗ[ℂ] 𝔣.FamilyWhittakerModel χ z := LinearMap.codRestrict _ (LinearMap.pi fun g => Λ ∘ₗ rtL g ∘ₗ (𝔣.InducedFamilySpace z).subtype)
    fun x => Submodule.subset_span ⟨Λ, a, x.1, x.2, rfl⟩
  have e : EqOn (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep ρ ⊤ T := fun g x _ => Subtype.ext (funext fun h => congrArg Λ (rightTranslate_rightTranslate h g x.1))
  let x := T ⟨ξ, b⟩
  have x0 : x ≠ 0 := fun e => c (congrArg Subtype.val e)
  obtain ⟨y, -, y0, hy⟩ := (glD v _).exists_generatesIrreducible_of_admissible x0 ((glD v _).admissible_of_subquotient (Pi_admis 𝔣 z) (subquotient_generated_image e _))
  refine ⟨(gen ρ {y}).map (𝔣.FamilyWhittakerModel χ z).subtype, irrAdmFn_of ?_ (fun h => y0 (Subtype.ext (h.le ⟨y, mem_gen' rfl, rfl⟩)))
    (by rintro _ ⟨f, -, rfl⟩; exact Fam.fSmooth_of_mem_whittakerModel f.2) fun B hB hB' => ?_, Submodule.map_subtype_le _ _⟩
  · rintro g _ ⟨f, hf, rfl⟩; exact ⟨_, gen_inv _ g f hf, rfl⟩
  · have e := Submodule.map_comap_eq_of_le (f := (𝔣.FamilyWhittakerModel χ z).subtype)
      (hB.trans (Submodule.map_subtype_le _ _) |>.trans (Submodule.range_subtype _).ge)
    refine (hy (B.comap (𝔣.FamilyWhittakerModel χ z).subtype) (fun z hz => ?_) fun g f hf => hB' g f.1 hf).imp (fun h => by rw [← e, h]; simp)
      fun h => by rw [← e, h]
    obtain ⟨w, hw, e⟩ := hB hz; exact Subtype.ext e ▸ hw
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.JacquetGenericSupport
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB Jac
theorem exists_irr (κ : Type) [Field κ] [Finite κ] {n : ℕ} (hn : 0 < n) : ∃ β : Matrix (Fin n) (Fin n) κ,
    ∀ S : Submodule κ (Fin n → κ), (∀ x ∈ S, β *ᵥ x ∈ S) → S = ⊥ ∨ S = ⊤ := by
  obtain ⟨p, hp⟩ := CharP.exists κ
  have : Fact p.Prime := ⟨CharP.char_is_prime κ p⟩
  have : NeZero n := ⟨hn.ne'⟩
  let E := FiniteField.Extension κ p n
  have : Finite E := Module.finite_of_finite κ
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top κ E
  let b := Module.finBasisOfFinrankEq κ E (FiniteField.finrank_extension κ p n)
  refine ⟨Algebra.leftMulMatrix b α, fun S hS => ?_⟩
  let T := S.comap b.equivFun.toLinearMap
  have h1 : ∀ x ∈ T, α * x ∈ T := fun x hx => by
    have := hS _ hx
    rwa [show b.equivFun.toLinearMap x = b.repr x from rfl, Algebra.leftMulMatrix_mulVec_repr] at this
  have h2 : ∀ y : E, ∀ x ∈ T, y * x ∈ T := fun y => by
    have hy : y ∈ Algebra.adjoin κ {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), hα]; trivial
    induction hy using Algebra.adjoin_induction with
    | mem y h => exact h ▸ h1
    | algebraMap r => intro x hx; rw [← Algebra.smul_def]; exact T.smul_mem r hx
    | add y z _ _ a c => intro x hx; rw [add_mul]; exact add_mem (a x hx) (c x hx)
    | mul y z _ _ a c => intro x hx; rw [mul_assoc]; exact a _ (c x hx)
  refine or_iff_not_imp_left.2 fun h0 => eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff S).1 h0
  have := h2 (b.equivFun.symm y / b.equivFun.symm x) (b.equivFun.symm x) (show b.equivFun _ ∈ S by rwa [LinearEquiv.apply_symm_apply])
  rw [div_mul_cancel₀ _ (by rwa [ne_eq, LinearEquiv.map_eq_zero_iff])] at this
  exact b.equivFun.apply_symm_apply y ▸ this
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {n : ℕ}
abbrev O := v.adicCompletionIntegers F
theorem res_zero (x : O v) : IsLocalRing.residue (O v) x = 0 ↔ ‖x.1‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne ((mem_int_iff _).1 x.2) fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by simp [h0] at e
    exact IsUnit.of_mul_eq_one ⟨x.1⁻¹, (mem_int_iff _).2 (by simp [e])⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, rfl⟩
    have := congrArg (fun y : O v => ‖y.1‖) u.mul_inv
    simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at this
    nlinarith [(mem_int_iff _).1 (u⁻¹).val.2, norm_nonneg u.val.1]
theorem res_fin : Finite (IsLocalRing.ResidueField (O v)) := by
  obtain ⟨R, -, h1, -, h2⟩ := exists_reps v
  refine Finite.of_surjective (fun r : R => IsLocalRing.residue (O v) ⟨r.1, (mem_int_iff _).2 (h1 r.1 r.2)⟩) fun y => ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨r, hr, e⟩ := h2 x.1 ((mem_int_iff _).1 x.2)
  exact ⟨⟨r, hr⟩, by rw [eq_comm, ← sub_eq_zero, ← map_sub, res_zero]; exact e⟩
theorem exists_ell (hn : 0 < n) : ∃ β : Matrix (Fin n) (Fin n) (Fv F v), IsIntegralMatrix₃ v β ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n),
    ∀ ν : Fin n → ℤ, (∃ a b, ν a ≠ ν b) → ∃ a b, ν b < ν a ∧ ‖((k⁻¹).val * β * k.val) b a‖ = 1 := by
  have := res_fin v
  obtain ⟨β, hβ⟩ := exists_irr (IsLocalRing.ResidueField (O v)) hn
  choose B hB using fun a b => IsLocalRing.residue_surjective (β a b)
  refine ⟨of fun a b => (B a b).1, fun a b => (mem_int_iff _).1 (B a b).2, fun k hk ν ⟨a₁, b₁, hν⟩ => ?_⟩
  by_contra! hc
  let r := IsLocalRing.residue (O v)
  let x : Matrix _ _ (O v) := of fun a b => ⟨k.val a b, (mem_int_iff _).2 ((mem_integralGLSubgroup.1 hk).1 a b)⟩
  let y : Matrix _ _ (O v) := of fun a b => ⟨(k⁻¹).val a b, (mem_int_iff _).2 ((mem_integralGLSubgroup.1 hk).2 a b)⟩
  let i := (O v).subtype
  have inj : Function.Injective (i.mapMatrix (m := Fin n)) := fun a b e =>
    Matrix.ext fun c d => Subtype.ext (congrFun (congrFun e c) d)
  have xy : x * y = 1 := inj (by rw [map_mul, map_one]; exact k.mul_inv)
  have xy' : x.map r * y.map r = 1 := by rw [← Matrix.map_mul, xy]; simp
  have e : y.map r * β * x.map r = (y * of B * x).map r := by
    rw [Matrix.map_mul, Matrix.map_mul]; congr 2; exact Matrix.ext fun a b => (hB a b).symm
  have z : ∀ a b, ν b < ν a → (y.map r * β * x.map r) b a = 0 := fun a b h => by
    rw [e, map_apply, res_zero]
    refine lt_of_le_of_ne ((mem_int_iff _).1 (Subtype.property _)) fun e' => hc a b h (Eq.trans ?_ e')
    exact congrArg norm (congrFun (congrFun ((map_mul i.mapMatrix _ x).trans
      (congrArg (· * _) (map_mul i.mapMatrix y (of B)))).symm b) a)
  obtain ⟨a₀, -, hm⟩ := Finset.univ.exists_max_image ν ⟨a₁, Finset.mem_univ _⟩
  let S : Submodule _ (Fin n → IsLocalRing.ResidueField (O v)) :=
    ⨅ b : {b // ν b < ν a₀}, LinearMap.ker (LinearMap.proj b.1 ∘ₗ (y.map r).mulVecLin)
  have hS : ∀ w, w ∈ S ↔ ∀ b, ν b < ν a₀ → (y.map r *ᵥ w) b = 0 := fun w => by simp [S, Submodule.mem_iInf]
  have yx : y.map r * x.map r = 1 := mul_eq_one_comm.1 xy'
  rcases hβ S (fun w hw => (hS _).2 fun b hb => by
    rw [← one_mulVec w, ← xy', ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : ν a < ν a₀
    · rw [(hS w).1 hw a h, mul_zero]
    · rw [z a b (by omega), zero_mul]) with h | h
  · have : x.map r *ᵥ Pi.single a₀ 1 = 0 := h.le ((hS _).2 fun b hb => by
      rw [mulVec_mulVec, yx, one_mulVec, Pi.single_eq_of_ne (by rintro rfl; omega)])
    have := congrFun (congrArg (y.map r *ᵥ ·) this) a₀
    simp only [mulVec_mulVec, yx] at this; simp at this
  · obtain ⟨b, hb⟩ : ∃ b, ν b < ν a₀ := by
      have := hm a₁ (Finset.mem_univ _); have := hm b₁ (Finset.mem_univ _)
      by_cases h : ν a₁ < ν a₀
      exacts [⟨_, h⟩, ⟨b₁, by omega⟩]
    have := (hS (x.map r *ᵥ Pi.single b 1)).1 (h.ge trivial) b hb
    simp only [mulVec_mulVec, yx] at this; simp at this
theorem tr_bd {β x : Matrix (Fin n) (Fin n) (Fv F v)} (h : IsIntegralMatrix₃ v β) {r : ℝ} (hr : 0 ≤ r) (hx : ∀ a b, ‖x a b‖ ≤ r) :
    ‖(β * x).trace‖ ≤ r := norm_sum_le_of_le_local _ _ hr fun a _ => (norm_mul_entry_le_nonarchimedean zero_le_one hr h hx a a).trans_eq (one_mul _)
theorem exists_cusp (hn : 0 < n) (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) (h1 : χ ≠ 1) :
    ∃ (𝒱 : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) (h : IsRightInvariantSpace 𝒱), Nontrivial 𝒱 ∧ Smooth h.rep ∧ IsFinitelyGeneratedRep h.rep ∧
      (glD v (Fin n)).Cusp h.rep := by
  classical
  obtain ⟨β, hβ, H⟩ := exists_ell v hn
  obtain ⟨c, c1, y, c2, c3⟩ := exists_conductor χ hc h1
  let s : Fv F v := (unif v ^ (-(c + 2))).val
  have hs : ‖s‖ = qv v ^ (c + 2) := by rw [norm_unif_zpow, neg_neg]
  let θ : GL (Fin n) (Fv F v) → ℂ := fun g => χ (s * (β * (g.val - 1)).trace)
  have q2 : ∀ x : Matrix (Fin n) (Fin n) (Fv F v), (∀ a b, ‖x a b‖ ≤ (qv v)⁻¹ ^ 2) → χ (s * (β * x).trace) = 1 :=
    fun x hx => c1 _ (by
      rw [norm_mul, hs]
      refine (mul_le_mul_of_nonneg_left (tr_bd v hβ (pow_nonneg (inv_residueCard_pos₂ v).le _) hx) (zpow_pos (residueCard_pos₃ v) _).le).trans_eq ?_
      rw [residueCard_inv_pow, ← zpow_add₀ (residueCard_ne_zero₄ v)]; simp)
  have mul : ∀ g ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1, ∀ h ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1, θ (g * h) = θ g * θ h := fun g hg h hh => by
    have : (g * h).val - 1 = (g.val - 1) + (h.val - 1) + (g.val - 1) * (h.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    simp only [θ, this, Matrix.mul_add, trace_add, mul_add, AddChar.map_add_eq_mul]
    rw [q2 _ fun a b => (norm_mul_entry_le_nonarchimedean (pow_nonneg (inv_residueCard_pos₂ v).le _) (pow_nonneg (inv_residueCard_pos₂ v).le _) hg.1 hh.1 a b).trans_eq
      (by ring)]; simp
  let f : GL (Fin n) (Fv F v) → ℂ := fun g => if g ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1 then θ g else 0
  have eig : ∀ k ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1, rt k f = θ k • f := fun k hk => funext fun g => by
    simp only [rt, f, Subgroup.mul_mem_cancel_right _ hk, Pi.smul_apply, smul_eq_mul]
    split_ifs with hg
    · rw [mul g hg k hk, mul_comm]
    · simp
  have sm : FSmooth f := smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open 2, fun j hj => by
    rw [eig j (principalCongruenceSubgroupGL_anti one_le_two hj), show θ j = 1 by simp only [θ, q2 _ hj.1]; rfl, one_smul]⟩
  let ρ : Representation ℂ (GL (Fin n) (Fv F v)) _ := (show IsRightInvariantSpace (⊤ : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) from
    fun _ _ _ => trivial).rep
  have hr : IsRightInvariantSpace (Submodule.span ℂ (Set.range fun g => rt g f)) :=
    isRightInvariantSpace_span (by rintro h _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨h * g, rightTranslate_mul₂ _ _ _⟩)
  let x : Submodule.span ℂ (Set.range fun g => rt g f) := ⟨f, Submodule.subset_span ⟨1, by ext; simp⟩⟩
  have hg : gen hr.rep {x} = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨y, hy⟩ := y
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact mem_gen (S := {x}) rfl g
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
    | smul r a _ ha => exact Submodule.smul_mem _ r (ha trivial)
  refine ⟨_, hr, ⟨⟨x, 0, fun e => ?_⟩⟩, rep_smooth hr fun _ => smooth_of_mem_span (by rintro _ ⟨g, rfl⟩; exact sm.rt g),
    ⟨{x}, by simpa using hg⟩, fun ν _ nc => top_le_iff.1 (hg.ge.trans (gen_le' ?_))⟩
  · simpa [x, f, θ] using congrFun (congrArg Subtype.val e) 1
  rintro g _ rfl
  obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL ν g
  rw [pi_mul]
  refine action_mem_coinvariantsKer_of_conj ((glD v _).conj_mem_unipotentRadical₂ ν p hp) ?_
  obtain ⟨a, b, hab, e⟩ := H k⁻¹ (inv_mem hk) ν (by by_contra! h; exact nc fun a b _ => h a b)
  rw [inv_inv] at e
  set d := (k.val * β * (k⁻¹).val) b a
  have d0 : d ≠ 0 := fun h => by simp [h] at e
  have s0 : s ≠ 0 := Units.ne_zero _
  obtain ⟨u, hu, eu⟩ := Cong.exists_gl (v := v) one_pos (g := 1 + single a b (y / s / d)) fun i j => by
    rw [add_sub_cancel_left, single, of_apply]; split_ifs
    · rw [norm_div, norm_div, e, div_one, hs, div_le_iff₀ (zpow_pos (residueCard_pos₃ v) _), residueCard_inv_pow, ← zpow_add₀ (residueCard_ne_zero₄ v)]
      exact c2.trans_eq (by congr 1; push_cast; ring)
    · simpa using (residueCard_pos₃ v).le
  have hU : u ∈ (glD v _).U ν := mem_unipotentRadicalGL.2 fun i j h => by
    show u.val i j = _
    rw [eu, Matrix.add_apply, single, of_apply, if_neg (by rintro ⟨rfl, rfl⟩; omega), add_zero]
  have hj := principalCongruenceSubgroupGL_conj (inv_mem hk) hu
  rw [inv_inv] at hj
  have ht : θ (k⁻¹ * u * k) = χ y := by
    have : (k⁻¹ * u * k).val - 1 = (k⁻¹).val * single a b (y / s / d) * k.val := by
      simp [eu, Matrix.mul_add, Matrix.add_mul]
    simp only [θ, this]
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_single]
    congr 2; simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; field_simp; exact mul_comm _ _
  obtain ⟨t, ht', t1⟩ : ∃ t : ℂ, θ (k⁻¹ * u * k) = t ∧ t - 1 ≠ 0 := ⟨_, ht, sub_ne_zero.2 fun h => c3 (Circle.ext h)⟩
  have h2 : hr.rep u (hr.rep k x) - hr.rep k x = (t - 1) • hr.rep k x := by
    rw [← pi_mul, show u * k = k * (k⁻¹ * u * k) by group, pi_mul, show hr.rep (k⁻¹ * u * k) x = t • x from
      Subtype.ext (ht' ▸ eig _ hj), map_smul]
    exact Subtype.ext (by simp [sub_smul])
  have := Submodule.smul_mem _ (t - 1)⁻¹ (action_sub_mem_coinvariantsKer (π := hr.rep) hU (hr.rep k x))
  rwa [h2, inv_smul_smul₀ t1] at this
end LocalHarmonicAnalysis.JacquetGenericSupport
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem inSupp4 (hn : 1 ≤ n) (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) (h1 : χ ≠ 1) :
    ∃ 𝔤 : Fam n v, 𝔤.IsSupercuspidalFamily₂ ∧ 𝔤.β.r = 1 := by
  obtain ⟨𝒱, h, _, hs, hf, cu⟩ := JacquetGenericSupport.exists_cusp v hn χ hc h1
  obtain ⟨A, hA, hi⟩ := exists_max hf
  obtain ⟨𝔤, sc, -, -, -, -, -, h0⟩ := exists_emb _ (smooth_quo hs hA) hi
  have c : (glD v (Fin n)).Cen fun a => -(𝔤.β.blk a : ℤ) :=
    by_contra fun c => h0 (cu.cuspidal_of_subquotient hs (subquotient_quotient hA) _ trivial c)
  refine ⟨𝔤, sc, le_antisymm ?_ (𝔤.β.blk ⟨0, hn⟩).pos⟩
  have : Subsingleton (Fin 𝔤.β.r) := ⟨fun i j => by
    obtain ⟨a, rfl⟩ := 𝔤.β.surj i; obtain ⟨b, rfl⟩ := 𝔤.β.surj j
    exact Fin.ext (by simpa using c a b trivial)⟩
  exact Fin.subsingleton_iff_le_one.1 this
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {π : Representation ℂ G V}
theorem orbit_zero (hs : Smooth π) {J : Subgroup G} (hJ : IsCompact (J : Set G)) {x : V} (hx : x ∈ cv π J)
    (l : V →ₗ[ℂ] ℂ) (h : ∀ j ∈ J, π j x = x ∨ l (π j x) = 0) : l x = 0 := by
  classical
  have hf := orb_fin hs hJ x
  have st : ∀ j ∈ J, ∀ y ∈ hf.toFinset, π j y ∈ hf.toFinset := fun j hj y hy => by
    simp only [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨j * k, mul_mem hj hk, pi_mul _ _ _⟩
  have : ∑ y ∈ hf.toFinset, y = 0 := eq_zero_of_fixed_of_mem_coinvariantsKer hs hJ (fun j hj => by
    rw [map_sum]
    exact Finset.sum_nbij' (π j) (π j⁻¹) (st j hj) (st _ (inv_mem hj))
      (fun y _ => pi_inv _ _) (fun y _ => pi_inv' _ _) fun _ _ => rfl) (Submodule.sum_mem _ fun y hy => by
    obtain ⟨k, hk, rfl⟩ := hf.mem_toFinset.1 hy
    exact action_mem_coinvariantsKer_of_conj (fun a ha => mul_mem (mul_mem hk ha) (inv_mem hk)) hx)
  have := congrArg l this
  rwa [map_sum, map_zero, Finset.sum_eq_single x (fun y hy e => by
    obtain ⟨k, hk, rfl⟩ := hf.mem_toFinset.1 hy; exact (h k hk).resolve_left e)
    fun e => absurd (hf.mem_toFinset.2 ⟨1, one_mem _, by simp⟩) e] at this
theorem JD.hc_pow (a : G) (k : ℕ) : D.hc (a ^ k) = k • D.hc a := by
  induction k with
  | zero => simpa using D.hc_K (one_mem _)
  | succ k ih => rw [pow_succ, D.hc_mul, ih, succ_nsmul]
theorem JD.cusp_of (hs : Smooth π) (hc : ∀ μ ∈ D.Λ, D.Cen μ → ∃ c : ℂ, π (D.t μ) = c • 1)
    (h : ∀ m x, ∃ C, IsCompact C ∧ ∀ g ∈ D.G0, π g x ∉ cv π (D.J m) → g ∈ C) : D.Cusp π := fun ν hν nc =>
  eq_top_iff.2 fun x _ => by
    obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence hs x
    obtain ⟨C, hC, h⟩ := h m x
    have ha := D.avg_mem hν
    have hl : JD.NN ι • ν - D.avg ν ∈ D.Λ := sub_mem (nsmul_mem hν _) ha
    obtain ⟨a, ha'⟩ : ∃ a, (JD.NN ι • ν - D.avg ν) a < 0 := by
      by_contra! h0
      refine nc fun a b r => ?_
      have s0 : ∀ a, (JD.NN ι • ν - D.avg ν) a = 0 := fun a => by
        classical
        have e : D.avg (JD.NN ι • ν - D.avg ν) + D.avg (D.avg ν) = D.avg (JD.NN ι • ν) := by rw [← D.avg_add]; simp
        rw [← D.hc_t (nsmul_mem hν _), D.t_nsmul hν, D.hc_pow, D.hc_t hν, D.avg_of_cen (D.avg_cen ν), add_eq_right] at e
        have := congrFun e a
        simp only [JD.avg, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, D.co_ne a, false_or] at this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h0 _).1 this ⟨a, D.r.refl a⟩ (Finset.mem_univ _)
      have h1 := s0 a; have h2 := s0 b
      rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, sub_eq_zero] at h1 h2
      rw [D.avg_cen ν a b r] at h1
      exact mul_left_cancel₀ (by exact_mod_cast (JD.NN_pos (ι := ι)).ne') (h1.trans h2.symm)
    obtain ⟨B, hB⟩ := (hC.image ((gl_entry_cont a a).comp D.emb.continuous)).isBounded.exists_norm_le
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ v)
    have g0 : D.t (k • (JD.NN ι • ν - D.avg ν)) ∈ D.G0 := by
      rw [D.mem_G0, D.t_nsmul hl, D.hc_pow, sub_eq_add_neg, D.t_add (nsmul_mem hν _) (neg_mem ha), D.hc_mul, D.t_neg ha,
        D.hc_inv, D.t_nsmul hν, D.hc_pow, D.hc_t hν, D.hc_t ha, D.avg_of_cen (D.avg_cen ν)]; simp
    have h1 : π (D.t (k • (JD.NN ι • ν - D.avg ν))) x ∈ cv π (D.J m) := by_contra fun e => by
      have := hB _ ⟨_, h _ g0 e, rfl⟩
      simp only [Function.comp, D.φ_t (nsmul_mem hl k), uniformizerTorus_val, diagonal_apply_eq, norm_unif_zpow] at this
      refine absurd (hk.trans_le ?_) (not_lt.2 this)
      rw [← zpow_natCast]; refine zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_
      rw [Pi.smul_apply, nsmul_eq_mul]; nlinarith
    obtain ⟨c, e⟩ := hc _ (nsmul_mem ha k) fun a b r => by simp [D.avg_cen ν a b r]
    have h2 : π (D.t ((k * JD.NN ι) • ν)) x ∈ cv π (D.J m) := by
      rw [show (k * JD.NN ι) • ν = k • D.avg ν + k • (JD.NN ι • ν - D.avg ν) by rw [← smul_add, mul_smul]; simp,
        D.t_add (nsmul_mem ha k) (nsmul_mem hl k), pi_mul, e]
      exact Submodule.smul_mem _ c h1
    have h3 := cv_mono inf_le_left (D.Uop_sub hs hm (nsmul_mem hν (k * JD.NN ι)) hν (D.P_nsmul _) ⟨x, hx⟩)
    rw [JD.Uop_val, ej_eq_zero_of_mem_cv _ _ h2, zero_sub, neg_mem_iff] at h3
    have := D.torus_apply_mem_jacquetKernel (neg_mem (nsmul_mem hν (k * JD.NN ι))) h3
    rwa [D.t_neg (nsmul_mem hν _), pi_inv] at this
end
theorem sq_cusp (δ : SqInt v ι) (h : ∀ x y, ∃ K, IsCompact K ∧ ∀ g : GL ι (Fv F v), ‖g.val.det‖ = 1 →
    δ.ip x (δ.π g y) ≠ 0 → g ∈ K) : (glD v ι).Cusp δ.π :=
  (glD v ι).cusp_of δ.smooth ((glD v ι).cen_scalar δ.smooth δ.irr) fun m y => by
    have := fd_adm (admissible_of_smooth_irreducible_GL v _ δ.smooth δ.irr) ((glD v ι).J_open m)
    let b := Module.finBasis ℂ (fx δ.π ((glD v ι).J m))
    choose K h1 h2 using fun i => h (b i).1 y
    refine ⟨⋃ i, K i, isCompact_iUnion h1, fun g hg e => by_contra fun e' => e ?_⟩
    have hd := (glD v ι).blockNorm_eq_one_of_mem (p := fun _ => True) (fun _ _ _ => Iff.rfl) hg
    rw [JD.bn, show (glD v ι).bm (fun _ => True) g = g.val.submatrix (Equiv.subtypeUnivEquiv fun _ => trivial)
      (Equiv.subtypeUnivEquiv fun _ => trivial) from rfl, det_submatrix_equiv_self] at hd
    have z : ∀ x : fx δ.π ((glD v ι).J m), δ.ip x.1 (δ.π g y) = 0 := fun x => by
      rw [← b.sum_repr x, Submodule.coe_sum, map_sum, LinearMap.sum_apply]
      simp [show ∀ i, δ.ip (b i).1 (δ.π g y) = 0 from fun i => by_contra fun e => e' (Set.mem_iUnion.2 ⟨i, h2 i g hd e⟩)]
    refine (ej_eq_zero_iff_mem_cv δ.smooth ((glD v ι).J_cpt m)).1 (by_contra fun e => (δ.ip_pos _ e).ne' ?_)
    have := IsInvariantInnerProduct.orth ⟨δ.ip_pos, δ.ip_symm, δ.ip_inv⟩ (ej_mem_fx δ.smooth ((glD v ι).J_cpt m) (δ.π g y))
      (ej_sub_mem_cv δ.smooth ((glD v ι).J_cpt m) (δ.π g y))
    rw [map_sub, z ⟨_, ej_mem_fx _ _ _⟩, sub_zero] at this
    rw [this]; rfl
theorem sph_cusp {π : Representation ℂ (GL ι (Fv F v)) V} (hs : Smooth π) (hc : (glD v ι).Cusp π) {x : V}
    (hx : x ∈ fx π (IntegralGLSubgroup v ι)) (h0 : x ≠ 0) : Subsingleton ι := by
  set D := glD v ι
  obtain ⟨l0, hl0⟩ := Module.Projective.exists_dual_eq_one ℂ h0
  let l := l0 ∘ₗ ej hs D.K_cpt
  obtain ⟨C, a, b⟩ := D.cusp_cpt hs hc 0 x
  obtain ⟨C', a', b'⟩ := D.fibre a 0
  let S := {g | g ∈ D.G0 ∧ l (π g x) ≠ 0}
  have hS : IsCompact S := a'.of_isClosed_subset ((Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono D.K_le_G0 D.K_open)).inter
    (((orb_lc hs x).comp l).isClopen_fiber 0).compl.isClosed) fun g hg => b' g hg.1 (b g fun e => hg.2 (by
      rw [show D.J 0 = D.K from congrArg _ principalCongruenceSubgroupGL_zero] at e; simp [l, ej_eq_zero_of_mem_cv _ _ e]))
  let nm : GL ι (Fv F v) → ℝ := fun g => ‖fun p : ι × ι => g.val p.1 p.2‖
  have le : ∀ g a b, ‖g.val a b‖ ≤ nm g := fun g a b => norm_le_pi_norm (fun p : ι × ι => g.val p.1 p.2) (a, b)
  obtain ⟨g, hg, hm⟩ := hS.exists_isMaxOn (f := nm) ⟨1, one_mem _, by simp [l, ej_eq_self_of_mem_fx hs D.K_cpt hx, hl0]⟩
    (continuous_pi fun p => gl_entry_cont _ _).norm.continuousOn
  obtain ⟨k, hk, μ, hμ, k', hk', rfl⟩ := D.cartan g
  have ht : l (π (D.t μ) x) ≠ 0 := by simpa [l, pi_mul, hx k' hk', ej_apply_translate hs D.K_cpt hk] using hg.2
  have t0 : D.t μ ∈ D.G0 := by
    simpa [D.G0.mul_mem_cancel_left (D.K_le_G0 hk), D.G0.mul_mem_cancel_right (D.K_le_G0 hk')] using hg.1
  refine ⟨fun a₁ b₁ => by_contra fun ne => ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.univ.exists_min_image μ ⟨a₁, Finset.mem_univ _⟩
  have et : D.t μ = tG v μ := D.φ_t hμ
  have q0 := zpow_pos (residueCard_pos₃ v) (-μ a)
  have hn : nm (k * D.t μ * k') ≤ qv v ^ (-μ a) := (pi_norm_le_iff_of_nonneg q0.le).2 fun p => by
    have h1 : ∀ i j, ‖(D.t μ).val i j‖ ≤ qv v ^ (-μ a) := fun i j => by
      rw [et, uniformizerTorus_val, diagonal_apply]; split_ifs
      · rw [norm_unif_zpow]; exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by have := ha i (Finset.mem_univ _); omega)
      · simpa using q0.le
    simpa using norm_mul_entry_le_nonarchimedean (mul_nonneg zero_le_one q0.le) zero_le_one (norm_mul_entry_le_nonarchimedean zero_le_one q0.le (mem_integralGLSubgroup.1 hk).1 h1)
      (mem_integralGLSubgroup.1 hk').1 p.1 p.2
  obtain ⟨J, h1, h2, h3⟩ := (D.exh (μ := Pi.single a 1) trivial).cv (π := π) (x := x) (by
    rw [hc _ trivial fun c => ne (by
      have h1 := c a a₁ trivial; have h2 := c a b₁ trivial
      simp only [Pi.single_apply, if_true] at h1 h2
      split_ifs at h1 h2 <;> simp_all)]; trivial)
  refine ht (orbit_zero hs h2 h3 (l ∘ₗ π (D.t μ)) fun u hu => or_iff_not_imp_right.2 fun e => hx u ?_)
  have h4 := hm (show D.t μ * u ∈ S from ⟨mul_mem t0 (D.U_le_G0 trivial (h1 hu)), by simpa [pi_mul] using e⟩)
  have hu' := mem_unipotentRadicalGL.1 (h1 hu)
  refine mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, by rw [show u.val.det = 1 from hu'.det, norm_one]⟩
  by_cases e : i = a
  · have := (le _ i j).trans (h4.trans hn)
    rw [et, Units.val_mul, uniformizerTorus_val, diagonal_mul, norm_mul, norm_unif_zpow, e] at this
    rw [e]; exact (mul_le_iff_le_one_right q0).1 this
  · rw [show u.val i j = _ from hu' i j (by simp only [Pi.single_apply, if_neg e]; split_ifs <;> simp)]; exact IsIntegralMatrix₃.one i j
theorem fx_factor_ne_bot_of_fx_res_dl (𝔣 : Fam n v) {y : 𝔣.Y} (i) (J : Subgroup (GL (𝔣.β.B i) (Fv F v))) (hJ : IsCompact (J : Set (GL (𝔣.β.B i) (Fv F v))))
    (hy : y ∈ fx (res (G4.dl 𝔣) i) J) (h0 : y ≠ 0) : fx (𝔣.δ i).π J ≠ ⊥ := fun e => h0 (by
  classical
  have eq : ∀ x : ∀ i, (𝔣.δ i).V, EqOn (𝔣.δ i).π (res (G4.dl 𝔣) i) ⊤ ((PiTensorProduct.tprod ℂ).toLinearMap x i) :=
    fun x g z _ => by
      simp only [MultilinearMap.toLinearMap_apply, MonoidHom.comp_apply, G4.dl, MonoidHom.coe_mk, OneHom.coe_mk,
        PiTensorProduct.map_tprod]
      congr 1; funext j
      by_cases e : j = i
      · subst e; simp
      · simp [e]
  have sm : Smooth (res (G4.dl 𝔣) i) := smooth_iff.2 fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      filter_upwards [smooth_iff.1 (𝔣.δ i).smooth (x i)] with g hg
      have := eq x g (x i) trivial
      rw [hg] at this; simp only [MultilinearMap.toLinearMap_apply, Function.update_eq_self] at this
      rw [map_smul, ← this]
    | add a b ha hb => filter_upwards [ha, hb] with g a b; rw [map_add, a, b]
  refine eq_zero_of_fixed_of_mem_coinvariantsKer sm hJ hy ?_
  clear hy h0
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    simpa using Submodule.smul_mem _ a ((eq x).cv J ((ej_eq_zero_iff_mem_cv (𝔣.δ i).smooth hJ).1 (e.le (ej_mem_fx _ _ (x i)))))
  | add a b ha hb => exact add_mem ha hb)
end LocalHarmonicAnalysis.Jac
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem family_subquotient_of_embedding {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱) {𝔤 : Fam n v} {z} (T : 𝒱 →ₗ[ℂ] 𝔤.Fn)
    (inj : Function.Injective T) (hT : ∀ x, T x ∈ 𝔤.InducedFamilySpace z) (e : ∀ g x, T (h.rep g x) = rt g (T x)) : 𝔤.SubQ z 𝒱 := by
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have hr : ∀ x, r (T x) = x := LinearMap.congr_fun hr
  refine ⟨LinearMap.range T, by rintro _ ⟨x, rfl⟩; exact hT x, ?_, 𝒱.subtype ∘ₗ r, ?_, ?_⟩
  · rintro g _ ⟨x, rfl⟩; exact ⟨_, e g x⟩
  · refine le_antisymm (by rintro _ ⟨x, -, rfl⟩; exact (r x).2) fun x hx => ⟨_, ⟨⟨x, hx⟩, rfl⟩, by simp [hr]⟩
  · rintro g _ ⟨x, rfl⟩; rw [← e]; simp only [LinearMap.comp_apply, hr]; rfl
variable (v n) in
theorem inSupp2 : ∀ 𝒱 : Submodule ℂ (FnL n v), IrrAdmFn 𝒱 → (∃ W ∈ 𝒱, W ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) →
    ∃ 𝔤 : Fam n v, 𝔤.Unr ∧ ∃ z, 𝔤.SubQ z 𝒱 := fun 𝒱 h ⟨W, hW, h0, hK⟩ => by
  classical
  obtain ⟨𝔤, sc, z, T, inj, hT, e, -⟩ := exists_emb h.1.rep (rep_smooth h.1 h.2.2.1) (rep_irr h.1 h.2.1 h.2.2.2.1)
  have fK : ∀ k ∈ IntegralGLSubgroup v (Fin n), T ⟨W, hW⟩ k = T ⟨W, hW⟩ 1 := fun k hk => by
    have := congrFun (e k ⟨W, hW⟩) 1
    rw [show h.1.rep k ⟨W, hW⟩ = ⟨W, hW⟩ from Subtype.ext (hK k hk)] at this
    simpa using this.symm
  have y0 : T ⟨W, hW⟩ 1 ≠ 0 := fun e0 => h0 (congrArg Subtype.val (inj (a₁ := ⟨W, hW⟩) (a₂ := 0) (funext fun g => by
    obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL (fun a => -(𝔤.β.blk a : ℤ)) g
    obtain ⟨l, hl⟩ := 𝔤.β.exists_hasLeviComponent (p := p) fun a b e => hp a b (by simpa using e)
    rw [(Fam.mem_Pi.1 (hT ⟨W, hW⟩)).2 l p k hl, fK k hk, e0]; simp)))
  have sp : ∀ i, fx (𝔤.δ i).π (IntegralGLSubgroup v _) ≠ ⊥ := fun i => fx_factor_ne_bot_of_fx_res_dl 𝔤 i _ integralGLSubgroup_compact (fun k hk => by
    have hl : ∀ j, Pi.mulSingle (M := fun j => GL (𝔤.β.B j) (Fv F v)) i k j ∈ IntegralGLSubgroup v _ := fun j => by
      by_cases e : j = i
      · subst e; simpa using hk
      · simp [e]
    have := (Fam.mem_Pi.1 (hT ⟨W, hW⟩)).2 _ _ 1 (𝔤.β.hasLeviComponent_levi (Pi.mulSingle i k))
    have hk' : 𝔤.β.levi (Pi.mulSingle i k) ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
    rw [mul_one, fK _ hk', Finset.prod_eq_one fun j _ => by
      simp [norm_det_integralGLSubgroup (hl j)], one_smul] at this
    exact this.symm
    · simp only [Blocks.levi_val, Blocks.leviMatrix]; split_ifs
      exacts [(mem_integralGLSubgroup.1 (hl _)).1 _ _, by simp]
    · rw [(𝔤.β.hasLeviComponent_levi _).det, norm_prod]; exact Finset.prod_eq_one fun j _ => norm_det_integralGLSubgroup (hl j)) y0
  have ss : ∀ i, Subsingleton (𝔤.β.B i) := fun i =>
    let ⟨x, a, b⟩ := (Submodule.ne_bot_iff _).1 (sp i); sph_cusp (𝔤.δ i).smooth (sq_cusp _ (sc i)) a b
  refine ⟨𝔤, ⟨fun a b e => congrArg Subtype.val ((ss _).elim ⟨a, e⟩ ⟨b, rfl⟩), fun i k hk => ?_⟩, z, family_subquotient_of_embedding h.1 T inj hT e⟩
  obtain ⟨x, a, b⟩ := (Submodule.ne_bot_iff _).1 (sp i)
  obtain ⟨c, hc⟩ := (glD v _).schur (𝔤.δ i).smooth (𝔤.δ i).irr ((𝔤.δ i).π k) fun g => by
    rw [← map_mul, ← map_mul]; congr 1
    refine Units.ext (Matrix.ext fun a b => ?_)
    have := ss i; have : Unique (𝔤.β.B i) := uniqueOfSubsingleton a
    simp [mul_apply, Subsingleton.elim _ a, mul_comm]
  have := a k hk
  rw [hc] at this ⊢
  rw [smul_left_injective ℂ b (show c • x = (1 : ℂ) • x by simpa using this), one_smul]
theorem inSupp (hn : 1 ≤ n) (hW : WhittakerFunctionals.GenericAtAllFinitePlaces F n) (χ : AddChar (Fv F v) Circle) (hc : Continuous χ) (h1 : χ ≠ 1) :
    InSupp n χ := ⟨inSupp1 v n, inSupp2 v n, inSupp3 hW χ hc h1, inSupp4 hn χ hc h1⟩
end LocalHarmonicAnalysis
end
end

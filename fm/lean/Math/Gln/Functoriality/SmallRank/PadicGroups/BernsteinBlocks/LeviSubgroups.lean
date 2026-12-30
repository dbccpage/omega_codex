import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.CommutingNilpotents
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ μ' ν lam κ : Fin n → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ M W}
structure IsLeviIdentification (D : JD v (Fin n) G) (DM : JD v (Fin n) M) (j : M →* G) (ν lam μ : Fin n → ℤ) : Prop where
  gt : IsLeviSubgroupDatum D ν
  gm : IsLeviSubgroupDatum DM lam
  φ : ∀ m, D.φ (j m) = DM.φ m
  e : ∀ a b, lam a = lam b ↔ ν a = ν b ∧ μ a = μ b
theorem IsLeviSubgroupDatum.lv (h : IsLeviSubgroupDatum D ν) (μ) : ∃ lam, IsLeviIdentification D (D.levi μ (h.all μ)) (D.L μ).subtype ν lam μ :=
  let ⟨lam, e⟩ := exists_meet ν μ; ⟨lam, h, h.levi μ e, fun _ => rfl, e⟩
namespace IsLeviIdentification
variable (L : IsLeviIdentification D DM j ν lam μ)
include L
theorem mem (m) : j m ∈ D.L μ := mem_weightLeviGL.2 fun a b c => L.φ m ▸ DM.blk m a b fun r => c ((L.e a b).1 ((L.gm.r a b).1 r)).2
theorem sur {g} (hg : g ∈ D.L μ) : ∃ m, j m = g := by
  obtain ⟨m, e⟩ := (L.gm.rng (D.φ g)).2 (mem_weightLeviGL.2 fun a b c => by
    by_cases h : μ a = μ b
    · exact D.blk g a b fun r => c ((L.e a b).2 ⟨(L.gt.r a b).1 r, h⟩)
    · exact mem_weightLeviGL.1 hg a b h)
  exact ⟨m, D.emb.injective ((L.φ m).trans e)⟩
theorem inj : Function.Injective j := fun a b e => DM.emb.injective (by rw [← L.φ, ← L.φ, e])
theorem cont : Continuous j := D.emb.isInducing.continuous_iff.2 (by
  convert DM.emb.continuous using 1; exact funext L.φ)
theorem t (x) : j (DM.t x) = D.t x := D.emb.injective (by rw [L.φ, D.φ_t (L.gt.all _), DM.φ_t (L.gm.all _)])
theorem J {x} : j x ∈ D.J m ↔ x ∈ DM.J m := by simp [JD.J, L.φ]
theorem K {x} : j x ∈ D.K ↔ x ∈ DM.K := by simp [JD.K, L.φ]
theorem U {x} : j x ∈ D.U κ ↔ x ∈ DM.U κ := by simp [JD.U, L.φ]
theorem P {x} : j x ∈ D.P κ ↔ x ∈ DM.P κ := by simp [JD.P, L.φ]
theorem cen {x} : DM.Cen x ↔ ∀ a b, lam a = lam b → x a = x b := by simp only [JD.Cen, L.gm.r]
def eM : M →* D.L μ := j.codRestrict _ L.mem
theorem eM_surj : Function.Surjective L.eM := fun g => let ⟨m, e⟩ := L.sur g.2; ⟨m, Subtype.ext e⟩
theorem exists_leviComponent (p : D.P μ) : ∃ m, (DM.φ m).val = leviPartMatrix μ (D.φ p).val ∧ p.1 * (j m)⁻¹ ∈ D.U μ := by
  obtain ⟨u, hu, l, hl, e, e1, -⟩ := D.dec (L.gt.all μ) p.2
  obtain ⟨m, rfl⟩ := L.sur hl
  exact ⟨m, L.φ m ▸ e1, by simpa [e] using hu⟩
def pm : D.P μ →* M where
  toFun p := (L.exists_leviComponent p).choose
  map_one' := DM.emb.injective (Units.ext (by rw [(L.exists_leviComponent 1).choose_spec.1]; simp [leviPartMatrix_one]))
  map_mul' p q := DM.emb.injective (Units.ext (by
    rw [map_mul, Units.val_mul, (L.exists_leviComponent _).choose_spec.1, (L.exists_leviComponent p).choose_spec.1,
      (L.exists_leviComponent q).choose_spec.1, ← leviPartMatrix_mul p.2 q.2, ← map_mul]; rfl))
theorem leviComponent_val (p : D.P μ) : (DM.φ (L.pm p)).val = leviPartMatrix μ (D.φ p).val := (L.exists_leviComponent p).choose_spec.1
theorem mul_inv_pm_mem_U (p : D.P μ) : p.1 * (j (L.pm p))⁻¹ ∈ D.U μ := (L.exists_leviComponent p).choose_spec.2
theorem pm_apply_j (m) (h) : L.pm ⟨j m, h⟩ = m := DM.emb.injective (Units.ext (by rw [leviComponent_val, leviPartMatrix_of_mem_levi (L.mem m), L.φ]))
theorem leviComponent_unipotent {u} (hu : u ∈ D.U μ) (h) : L.pm ⟨u, h⟩ = 1 :=
  DM.emb.injective (Units.ext (by rw [leviComponent_val, (rad_iff.1 hu).2]; simp))
theorem pm_mem_J (hm : 0 < m) (p : D.P μ) (h : p.1 ∈ D.J m) : L.pm p ∈ DM.J m :=
  (DM.mem_J hm).2 (L.leviComponent_val p ▸ leviPartMatrix_congruence h.1)
theorem dec {p} (hp : p ∈ D.P μ) : ∃ m, ∃ u ∈ D.U μ, p = j m * u :=
  ⟨L.pm ⟨p, hp⟩, _, D.conj_mem_unipotentRadical₂ μ _ (inv_mem (D.L_le μ (L.mem (L.pm ⟨p, hp⟩)))) _ (L.mul_inv_pm_mem_U ⟨p, hp⟩), by group⟩
def jac (π : Representation ℂ G V) : Representation ℂ M (V ⧸ cv π (D.U μ)) := (D.jac π μ).comp L.eM
end IsLeviIdentification
def IsLeviUnipotentMap (π : Representation ℂ G V) (j : M →* G) (U : Subgroup G) (σ : Representation ℂ M W) (q : V →ₗ[ℂ] W) : Prop :=
  (∀ m x, q (π (j m) x) = σ m (q x)) ∧ ∀ u ∈ U, ∀ x, q (π u x) = q x
def leviInductionSpace (j : M →* G) (U : Subgroup G) (σ : Representation ℂ M W) : Submodule ℂ (G → W) where
  carrier := {f | FSmooth f ∧ ∀ m, ∀ u ∈ U, ∀ g, f (j m * u * g) = σ m (f g)}
  zero_mem' := ⟨FSmooth.zero, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun l u hu g => by simp [a.2 l u hu, b.2 l u hu]⟩
  smul_mem' := fun c _ a => ⟨a.1.smul c, fun l u hu g => by simp [a.2 l u hu]⟩
theorem rInv_indJ (j : M →* G) (U : Subgroup G) (σ : Representation ℂ M W) : IsRightInvariantSpace (leviInductionSpace j U σ) :=
  fun h f hf => ⟨hf.1.rt h, fun l u hu g => by simp [mul_assoc, ← hf.2 l u hu]⟩
abbrev leviInducedRepresentation (j : M →* G) (U : Subgroup G) (σ : Representation ℂ M W) : Representation ℂ G (leviInductionSpace j U σ) :=
  (rInv_indJ j U σ).rep
theorem smooth_leviInducedRepresentation (U : Subgroup G) : Smooth (leviInducedRepresentation j U σ) := rep_smooth _ fun _ h => h.1
def leviFrobeniusMap (hs : Smooth π) {U : Subgroup G} {q : V →ₗ[ℂ] W} (h : IsLeviUnipotentMap π j U σ q) : V →ₗ[ℂ] leviInductionSpace j U σ where
  toFun x := ⟨fun g => q (π g x), smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 hs x).mono fun j e => by
    ext g; simp [pi_mul, e]), fun l u hu g => by simp only [pi_mul, h.1, h.2 u hu]⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
theorem equivariant_leviFrobeniusMap (hs : Smooth π) {U : Subgroup G} {q : V →ₗ[ℂ] W} (h : IsLeviUnipotentMap π j U σ q) :
    EqOn π (leviInducedRepresentation j U σ) ⊤ (leviFrobeniusMap hs h) := fun g x _ => Subtype.ext (funext fun a => (congrArg q (pi_mul a g x)).symm)
theorem leviFrobeniusMap_eq_zero_iff (hs : Smooth π) {U : Subgroup G} {q : V →ₗ[ℂ] W} (h : IsLeviUnipotentMap π j U σ q) {x} :
    leviFrobeniusMap hs h x = 0 ↔ ∀ g, q (π g x) = 0 := ⟨fun e g => congrFun (congrArg Subtype.val e) g, fun e => Subtype.ext (funext e)⟩
def cmp {W' : Type} [AddCommGroup W'] [Module ℂ W'] {σ' : Representation ℂ M W'} (U : Subgroup G) {a : W →ₗ[ℂ] W'}
    (ha : EqOn σ σ' ⊤ a) : leviInductionSpace j U σ →ₗ[ℂ] leviInductionSpace j U σ' where
  toFun f := ⟨fun g => a (f.1 g), f.2.1.comp a, fun m u hu g => by simp only [f.2.2 m u hu, ha _ _ trivial]⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
theorem cmp_eq {W' : Type} [AddCommGroup W'] [Module ℂ W'] {σ' : Representation ℂ M W'} (U : Subgroup G) {a : W →ₗ[ℂ] W'}
    (ha : EqOn σ σ' ⊤ a) : EqOn (leviInducedRepresentation j U σ) (leviInducedRepresentation j U σ') ⊤ (cmp U ha) := fun _ _ _ => rfl
theorem char_ext (h : IsLeviSubgroupDatum DM lam) (χ : M →* ℝ) (p : ∀ m, 0 < χ m) (hK : ∀ k ∈ DM.K, χ k = 1)
    (ht : ∀ x, DM.Cen x → χ (DM.t x) = 1) (m) : χ m = 1 := by
  have := congrArg Units.val (h.char χ.toHomUnits (fun k hk => Units.ext (hK k hk)) (DM.pow_G0 m))
  rw [MonoidHom.coe_toHomUnits, map_mul, map_inv, ht _ (DM.hc_mem m).2, inv_one, mul_one, map_pow] at this
  exact (pow_eq_one_iff_of_nonneg (p m).le JD.NN_pos.ne').1 this
def rch (DM : JD v (Fin n) M) (f : (Fin n → ℤ) → ℝ) (hf : ∀ x y, f (x + y) = f x + f y) : M →* ℝ where
  toFun m := qv v ^ (f (DM.hc m) / JD.NN (Fin n))
  map_one' := by
    have := hf 0 0
    rw [add_zero, left_eq_add] at this; simp [DM.hc_K (one_mem _), this]
  map_mul' a b := by rw [DM.hc_mul, hf, add_div, Real.rpow_add (residueCard_pos₃ v)]
theorem leviRealCharacter_pos (f hf m) : 0 < rch DM f hf m := Real.rpow_pos_of_pos (residueCard_pos₃ v) _
theorem realCharacter_eq_one_of_mem_normOne (f hf) {m} (h : m ∈ DM.G0) : rch DM f hf m = 1 := by
  rw [← map_one (rch DM f hf)]; simp only [rch, MonoidHom.coe_mk, OneHom.coe_mk, DM.mem_G0.1 h, DM.hc_K (one_mem _)]
theorem realCharacter_torus_eq_rpow (f hf) {x} (hx : x ∈ DM.Λ) (c : DM.Cen x) : rch DM f hf (DM.t x) = qv v ^ f x := by
  have : ∀ k : ℕ, f (k • x) = k * f x := fun k => by
    induction k with
    | zero => have := hf 0 0; rw [add_zero, left_eq_add] at this; simp [this]
    | succ k ih => rw [succ_nsmul, hf, ih]; push_cast; ring
  have hN : (JD.NN (Fin n) : ℝ) ≠ 0 := by exact_mod_cast JD.NN_pos.ne'
  simp only [rch, MonoidHom.coe_mk, OneHom.coe_mk, DM.hc_t hx, DM.avg_of_cen c, this, mul_div_cancel_left₀ _ hN]
def leviHalfSumRealCharacter (DM : JD v (Fin n) M) (ν μ : Fin n → ℤ) : M →* ℝ :=
  rch DM (fun x => SS' ν μ 0 x / 2) fun x y => by rw [leviRootSum_add]; push_cast; ring
def dl (DM : JD v (Fin n) M) (ν μ : Fin n → ℤ) : M →* ℂˣ :=
  (Complex.ofRealHom.toMonoidHom.comp (leviHalfSumRealCharacter DM ν μ)).toHomUnits
theorem leviModulus_eq_leviHalfSumRealCharacter (m) : (dl DM ν μ m : ℂ) = leviHalfSumRealCharacter DM ν μ m := rfl
theorem dl_eq_one_of_mem_G0 {m} (h : m ∈ DM.G0) : dl DM ν μ m = 1 := Units.ext (by rw [leviModulus_eq_leviHalfSumRealCharacter, leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ h]; simp)
theorem dl_inv_eq_one_of_mem_G0 {m} (h : m ∈ DM.G0) : (dl DM ν μ)⁻¹ m = 1 := by simp [dl_eq_one_of_mem_G0 h]
def IsLeviIdentification.normalisedJacquetModule (L : IsLeviIdentification D DM j ν lam μ) (π : Representation ℂ G V) : Representation ℂ M (V ⧸ cv π (D.U μ)) :=
  tw (L.jac π) (dl DM ν μ)
abbrev nS (DM : JD v (Fin n) M) (ν μ : Fin n → ℤ) (σ : Representation ℂ M W) : Representation ℂ M W := tw σ (dl DM ν μ)⁻¹
theorem IsLeviIdentification.jac_smooth (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) : Smooth (L.jac π) :=
  smooth_comp (D.jac_smooth hs) _ (L.cont.subtype_mk _)
theorem IsLeviIdentification.smooth_nJ (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) : Smooth (L.normalisedJacquetModule π) :=
  DM.smooth_tw (fun _ => dl_eq_one_of_mem_G0) (L.jac_smooth hs)
theorem IsLeviIdentification.nJ_quotient_mk (L : IsLeviIdentification D DM j ν lam μ) (m) (x : V) : L.normalisedJacquetModule π m (Submodule.Quotient.mk x) =
    (dl DM ν μ m : ℂ) • Submodule.Quotient.mk (π (j m) x) := rfl
theorem smooth_nS (hs : Smooth σ) : Smooth (nS DM ν μ σ) := DM.smooth_tw (fun _ => dl_inv_eq_one_of_mem_G0) hs
theorem IsExhaustedByCompactSubgroups.kill {U : Subgroup G} (h : IsExhaustedByCompactSubgroups U) (hs : Smooth π) {A : Submodule ℂ V} (hA : ∀ u ∈ U, ∀ x ∈ A, π u x ∈ A)
    (T : V →ₗ[ℂ] W) (hT : ∀ u ∈ U, ∀ x ∈ A, T (π u x) = T x) {x} (hx : x ∈ A) (h0 : x ∈ LB.cv π U) : T x = 0 := by
  obtain ⟨J, a, b, c⟩ := h.cv h0
  let π' : Representation ℂ J V := π.comp J.subtype
  have hA' : Inv π' A := fun j => hA j.1 (a j.2)
  have := isCompact_iff_compactSpace.1 b
  obtain ⟨e, h1, h2⟩ := mean (smooth_sub (smooth_comp hs J.subtype continuous_subtype_val) hA')
    (J := ⊤) (A := ⊤) (by simpa using isCompact_univ) ⟨x, hx⟩ fun j _ => ⟨j, trivial, rfl⟩
  have e0 := (ej_eq_of_mem_fx_of_sub_mem_cv hs b (e := e.1) (fun j hj => congrArg Subtype.val (h1 ⟨j, hj⟩ trivial))
    (coinvariantsKer_le₂ (π := π') (S := LB.cv π J) (fun a _ ξ => action_sub_mem_coinvariantsKer a.2 ξ) ((eqOn_val hA').cv _ h2))).symm.trans (ej_eq_zero_of_mem_cv hs b c)
  have := coinvariantsKer_le₂ (π := sub π' A hA') (S := LinearMap.ker (T ∘ₗ A.subtype)) (fun u _ ξ => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hT u.1 (a u.2) ξ.1 ξ.2) h2
  simpa [e0] using this
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem IsLeviIdentification.mod (L : IsLeviIdentification D DM j ν lam μ) {l} (hl : ∀ m, j m ∈ D.P l) (m) : ∃ c : ℝ≥0,
    (c : ℝ) = rch DM (fun x => -(SS' ν μ l x : ℝ)) (fun x y => by rw [leviRootSum_add]; push_cast; ring) m ∧
    (hm (D.U μ ⊓ D.P l)).map (fun x => (j m)⁻¹ * x * j m) = c • hm (D.U μ ⊓ D.P l) := by
  have cW := (D.U_closed μ).inter (D.P_closed l)
  have hB := (L.gt.big μ).sub cW inf_le_left
  have H := haarMeasure_subgroup_spec cW hB
  have nm : ∀ m x, x ∈ D.U μ ⊓ D.P l ↔ (j m)⁻¹ * x * j m ∈ D.U μ ⊓ D.P l := fun m x =>
    and_congr (norm_iff (D.conj_mem_unipotentRadical₂ μ) (D.L_le μ (L.mem m)) x)
      (((D.P l).mul_mem_cancel_right (hl m)).trans ((D.P l).mul_mem_cancel_left (inv_mem (hl m)))).symm
  choose A hA using fun m => H.conj _ (nm m)
  have one : ∀ k ∈ DM.K, A k = 1 := fun k hk =>
    mod_uniq H hB ((hA k).symm.trans (mod_one H cW (nm k) D.K_open D.K_cpt (L.K.2 hk)))
  have mul : ∀ a b, A (a * b) = A a * A b := fun a b => mod_uniq H hB (by
    rw [← hA, mul_smul, ← hA b, ← Measure.map_smul (hf := by fun_prop), ← hA a, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp [mul_assoc])
  have pos : ∀ a, 0 < (A a : ℝ) := fun a => lt_of_le_of_ne (A a).2 fun e => by
    have := mul a a⁻¹
    rw [mul_inv_cancel, one 1 (one_mem _), show A a = 0 from NNReal.coe_injective e.symm] at this; simp at this
  refine ⟨A m, ?_, hA m⟩
  set r := rch DM (fun x => -(SS' ν μ l x : ℝ)) (fun x y => by rw [leviRootSum_add]; push_cast; ring)
  have := char_ext L.gm ⟨⟨fun a => A a / r a, by simp [one 1 (one_mem _)]⟩, fun a b => by simp [mul]; ring⟩
    (fun a => div_pos (pos a) (leviRealCharacter_pos _ _ a)) (fun k hk => by simp [one k hk, r, realCharacter_eq_one_of_mem_normOne _ _ (DM.K_le_G0 hk)])
    (fun x c => by
      obtain ⟨a, h1, h2⟩ := L.gt.mod_t μ l x
      have : A (DM.t x) = a := mod_uniq H hB (by rw [← hA, L.t, h2])
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, this, h1, r, realCharacter_torus_eq_rpow _ _ (L.gm.all x) c]
      exact div_self (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne') m
  exact (div_eq_one_iff_eq (leviRealCharacter_pos _ _ m).ne').1 this
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' κ : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ M W}
def Gd (lam lam' : Fin n → ℤ) (s : Equiv.Perm (Fin n)) : Prop := ∀ a b, lam (s a) = lam (s b) ↔ lam' a = lam' b
theorem perm_conj_apply₂ (s : Equiv.Perm (Fin n)) (g : GL (Fin n) (Fv F v)) (a b) :
    (permGL _ s * g * (permGL _ s)⁻¹).val (s a) (s b) = g.val a b := by
  rw [← perm_conj]; congr 3; group
section cw
variable (h : IsLeviSubgroupDatum DM lam) (h' : IsLeviSubgroupDatum DM' lam') (g : Gd lam lam' s)
include h h' g
theorem exists_weylConjugate (m : M') : ∃ x, DM.φ x = permGL _ s * DM'.φ m * (permGL _ s)⁻¹ :=
  (h.rng _).2 (mem_weightLeviGL.2 fun a b c => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    rw [perm_conj_apply₂]; exact DM'.blk m a b fun r => c ((g a b).2 ((h'.r a b).1 r)))
def cw : M' →* M where
  toFun m := (exists_weylConjugate h h' g m).choose
  map_one' := DM.emb.injective (by rw [(exists_weylConjugate h h' g 1).choose_spec]; simp)
  map_mul' a b := DM.emb.injective (by
    rw [(exists_weylConjugate h h' g (a * b)).choose_spec, DM.φ.map_mul, (exists_weylConjugate h h' g a).choose_spec, (exists_weylConjugate h h' g b).choose_spec]
    simp [mul_assoc])
theorem phi_cw_eq_permGL_conj (m) : DM.φ (cw h h' g m) = permGL _ s * DM'.φ m * (permGL _ s)⁻¹ := (exists_weylConjugate h h' g m).choose_spec
theorem weylConjugation_val (m a b) : (DM.φ (cw h h' g m)).val (s a) (s b) = (DM'.φ m).val a b := by rw [phi_cw_eq_permGL_conj, perm_conj_apply₂]
theorem continuous_weylConjugation : Continuous (cw h h' g) := DM.emb.isInducing.continuous_iff.2 (by
  have := DM'.emb.continuous
  exact ((this.const_mul _).mul_const _).congr fun m => (phi_cw_eq_permGL_conj h h' g m).symm)
theorem weylConjugation_torus (x) : cw h h' g (DM'.t (x ∘ s)) = DM.t x := DM.emb.injective (Units.ext (Matrix.ext fun a b => by
  obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
  rw [weylConjugation_val, DM.φ_t (h.all _), DM'.φ_t (h'.all _)]; simp [uniformizerTorus_val, diagonal_apply]))
theorem cw_mem_J_iff {x} : cw h h' g x ∈ DM.J m ↔ x ∈ DM'.J m := by
  refine ⟨fun e => ?_, fun e => show DM.φ _ ∈ _ from phi_cw_eq_permGL_conj h h' g x ▸ principalCongruenceSubgroupGL_conj (permGL_mem s) e⟩
  have := principalCongruenceSubgroupGL_conj (inv_mem (permGL_mem s)) e
  rw [phi_cw_eq_permGL_conj] at this
  show DM'.φ x ∈ PrincipalCongruenceSubgroupGL v _ m
  simpa [mul_assoc] using this
theorem weylConjugation_mem_maximalCompact {x} (e : x ∈ DM'.K) : cw h h' g x ∈ DM.K :=
  show DM.φ _ ∈ _ from phi_cw_eq_permGL_conj h h' g x ▸ mul_mem (mul_mem (permGL_mem s) e) (inv_mem (permGL_mem s))
theorem cw_mem_U_iff {x} : cw h h' g x ∈ DM.U κ ↔ x ∈ DM'.U (κ ∘ s) :=
  ⟨fun e => mem_unipotentRadicalGL.2 fun a b c => by rw [← weylConjugation_val h h' g, mem_unipotentRadicalGL.1 e _ _ c]; simp [one_apply],
   fun e => mem_unipotentRadicalGL.2 fun a b c => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    rw [weylConjugation_val, mem_unipotentRadicalGL.1 e a b c]; simp [one_apply]⟩
theorem cw_surjective : Function.Surjective (cw h h' g) := fun m => by
  obtain ⟨x, e⟩ := (h'.rng ((permGL _ s)⁻¹ * DM.φ m * permGL _ s)).2 (mem_weightLeviGL.2 fun a b c => by
    rw [perm_conj]; exact DM.blk m _ _ fun r => c ((g a b).1 ((h.r _ _).1 r)))
  exact ⟨x, DM.emb.injective (by rw [phi_cw_eq_permGL_conj, e]; group)⟩
theorem cen_comp_iff {x} : DM'.Cen (x ∘ s) ↔ DM.Cen x := by
  simp only [JD.Cen, h.r, h'.r, ← g _ _]
  exact ⟨fun e a b => by simpa using e (s.symm a) (s.symm b), fun e a b => e _ _⟩
theorem cw_mem_G0 {x} (e : x ∈ DM'.G0) : cw h h' g x ∈ DM.G0 := by
  have := h'.char (MonoidHom.comp (⟨⟨fun m => Multiplicative.ofAdd (DM.hc m), by simp [DM.hc_K (one_mem _)]⟩,
    fun a b => by simp [DM.hc_mul]⟩ : M →* Multiplicative (Fin n → ℤ)) (cw h h' g))
    (fun k hk => by simp [DM.hc_K (weylConjugation_mem_maximalCompact h h' g hk)]) e
  simpa [DM.mem_G0] using this
end cw
theorem IsLeviIdentification.levi_embedding_weyl_conj (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (g : Gd lam lam' s) (hs : ∀ a, ν (s a) = ν a) (m) :
    j (cw L.gm L'.gm g m) = D.w s * j' m * (D.w s)⁻¹ :=
  D.emb.injective (by rw [L.φ, phi_cw_eq_permGL_conj, map_mul, map_mul, map_inv, L.gt.φ_w hs, L'.φ])
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem IsLeviIdentification.mem_induced_iff_mem_compactInduction (L : IsLeviIdentification D DM j ν lam μ) {f} : f ∈ leviInductionSpace j (D.U μ) σ ↔ f ∈ compactInductionSubmodule (σ.comp L.pm) Set.univ := by
  refine ⟨fun h => ⟨h.1, fun p g => ?_, ⟨_, D.K_cpt, fun g _ => ?_⟩, fun _ _ => trivial⟩, fun h => ⟨h.1, fun m u hu g => ?_⟩⟩
  · have := h.2 (L.pm p) _ (D.conj_mem_unipotentRadical₂ μ _ (inv_mem (D.L_le μ (L.mem (L.pm p)))) _ (L.mul_inv_pm_mem_U p)) g
    simpa [mul_assoc] using this
  · obtain ⟨p, k, a, b, c⟩ := D.iwa μ (L.gt.all μ) g; exact ⟨p, a, k, b, c.symm⟩
  · have h1 := D.L_le μ (L.mem m); have h2 := D.U_le μ hu
    have := h.2.1 (⟨j m, h1⟩ * ⟨u, h2⟩) g
    rwa [map_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, L.pm_apply_j, L.leviComponent_unipotent hu, map_one, mul_one] at this
theorem IsLeviIdentification.E_smooth (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) : Smooth (σ.comp L.pm : Representation ℂ (D.P μ) W) :=
  smooth_iff.2 fun y => by
    obtain ⟨m, hm, hy⟩ := DM.exists_mem_fixedVectors_congruence hs y
    filter_upwards [continuous_subtype_val.continuousAt.eventually_mem ((D.J_open m).mem_nhds (D.J m).one_mem)] with p hp
    exact hy _ (L.pm_mem_J hm p hp)
structure Semi (L : IsLeviIdentification D DM j ν lam μ) (σ : Representation ℂ M W) (μ' : Fin n → ℤ) (s : Equiv.Perm (Fin n))
    (A B : Submodule ℂ (leviInductionSpace j (D.U μ) σ)) (Φ : leviInductionSpace j (D.U μ) σ →ₗ[ℂ] W) : Prop where
  fine : ∀ a b, ν a = ν b → μ (s a) = μ (s b) → μ' a = μ' b
  zero : ∀ f ∈ B, f ∈ A ⊔ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ') → Φ f = 0
  sep : ∀ f ∈ B, (∀ q ∈ D.P μ', Φ (leviInducedRepresentation j (D.U μ) σ q f) = 0) → f ∈ A ⊔ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')
  inv : ∀ f ∈ B, ∀ u ∈ D.U μ', Φ (leviInducedRepresentation j (D.U μ) σ u f) = Φ f
  inv' : ∀ f ∈ B, ∀ u ∈ D.U (μ ∘ s) ⊓ D.L μ', Φ (leviInducedRepresentation j (D.U μ) σ u f) = Φ f
  cmp : ∀ a (ha : EqOn σ σ ⊤ a), ∀ f ∈ B, Φ (cmp _ ha f) = a (Φ f)
  eqv : ∀ (M' : Type) [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] (DM' : JD v (Fin n) M') (j' : M' →* G) lam'
    (L' : IsLeviIdentification D DM' j' ν lam' μ') (g : Gd lam lam' s), ∀ f ∈ B, ∀ m, (dl DM' ν μ' m : ℂ) • Φ (leviInducedRepresentation j (D.U μ) σ (j' m) f) =
      (dl DM ν μ (cw L.gm L'.gm g m) : ℂ) • σ (cw L.gm L'.gm g m) (Φ f)
  ne : (D.U μ' ≤ D.P (μ ∘ s) ∨ D.U μ' = D.U (-(μ ∘ s))) → Nontrivial W → ∃ f ∈ B, Φ f ≠ 0
theorem IsLeviIdentification.filt (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hc : DM.Cusp σ) (μ') : ∃ (N : ℕ)
    (A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ)) (s : Fin N → Equiv.Perm (Fin n)), A 0 = ⊥ ∧ A N = ⊤ ∧
    (∀ i : Fin N, A i ≤ A (i + 1)) ∧ (∀ i, ∀ q ∈ D.P μ', ∀ f ∈ A i, leviInducedRepresentation j (D.U μ) σ q f ∈ A i) ∧
    (∀ i a (ha : EqOn σ σ ⊤ a), ∀ f ∈ A i, cmp _ ha f ∈ A i) ∧ (∀ i a, ν (s i a) = ν a) ∧
    (∀ i k, (∀ a, μ (s i a) = μ (s k a)) → i = k) ∧
    (∃ i, s i = 1) ∧
    ∀ i : Fin N, ((∃ a b, ν a = ν b ∧ μ (s i a) = μ (s i b) ∧ μ' a ≠ μ' b) ∧
      A (i + 1) ≤ A i ⊔ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ')) ∨ ∃ Φ, Semi L σ μ' (s i) (A i) (A (i + 1)) Φ := by
  obtain ⟨N, s, h1, c, h0⟩ : ∃ (N : ℕ) (s : Fin N → Equiv.Perm (Fin n)), (∀ j a, ν (s j a) = ν a) ∧
      (WhittakerFunctionals.Cells (D.P μ) (D.P μ') fun j => D.w (s j)) ∧ ∃ i, s i = 1 := by
    obtain ⟨N, s, h1, c⟩ := L.gt.cells μ μ'
    obtain ⟨i, hi⟩ := c.cov (D.w 1)
    refine ⟨N, Function.update s i 1, fun k a => ?_, c.congr fun k => ?_, i, by simp⟩ <;> by_cases e : k = i
    · simp [e]
    · simp [e, h1]
    · simpa [e] using hi
    · simpa [e] using WhittakerFunctionals.self_mem_doubleCoset₂ _
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P μ') fun j => D.w (s j)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => (compactInductionSubmodule E (O i)).comap (Submodule.subtype _)
  have hE := L.E_smooth hs
  have cE : ∀ a, EqOn σ σ ⊤ a → ∀ p, a * E p = E p * a := fun a ha p => LinearMap.ext fun y => ha _ y trivial
  have st : ∀ i, ∀ q ∈ D.P μ', ∀ f ∈ A i, X q f ∈ A i := fun i q hq f hf => rt_mem_compactInductionSubmodule hf fun g hg => by
    simp only [O, WhittakerFunctionals.OO, Set.mem_iUnion, mem_Z] at hg ⊢
    obtain ⟨k, hk, a, ha, b, hb, e⟩ := hg
    exact ⟨k, hk, a, ha, b * q⁻¹, mul_mem hb (inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  refine ⟨N, A, s, eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by_contra fun e => by
    simpa [O, WhittakerFunctionals.OO] using hf.2.2.2 g e), eq_top_iff.2 fun f _ => by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 f.2,
    fun i f hf => ⟨hf.1, hf.2.1, hf.2.2.1, fun g e => (WhittakerFunctionals.OO_succ_eq_union_doubleCoset (G := G) i).ge (Or.inl (hf.2.2.2 g e))⟩, st,
    fun i a ha f hf => comp_mem_compactInductionSubmodule hf (cE a ha), h1, fun i k e => by_contra fun ne => c.ne i k ne (mem_Z.2
      ⟨D.w (s i) * (D.w (s k))⁻¹, fun a b hab => ?_, 1, one_mem _, by simp⟩), h0, fun i => ?_⟩
  · obtain ⟨b, rfl⟩ := (s k).surjective b
    have := mul_permGL (s k) (D.φ (D.w (s i) * (D.w (s k))⁻¹)) a b
    rw [← L.gt.φ_w (h1 k), ← map_mul, inv_mul_cancel_right, L.gt.φ_w (h1 i)] at this
    rw [← this]; exact one_apply_ne fun e' => by rw [← e, ← show a = s i b from e'] at hab; exact lt_irrefl _ hab
  have ge := L.gt.geo h1 c i
  have pw := L.gt.Pw (μ := μ) (h1 i)
  have hA : ∀ f : leviInductionSpace j (D.U μ) σ, f ∈ A (i + 1) ↔ f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) :=
    fun f => by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; rfl
  have tr : ∀ f : leviInductionSpace j (D.U μ) σ, f.1 ∈ compactInductionSubmodule E (O i) ⊔ Submodule.span ℂ {x | ∃ y ∈ D.U μ', ∃ h ∈ compactInductionSubmodule E
      (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)), x = rt y h - h} → f ∈ A i ⊔ cv X (D.U μ') := fun f hf => by
    have : f.1 ∈ (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _) := by
      revert hf; generalize f.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a
  by_cases bad : ∃ a b, ν a = ν b ∧ μ (s i a) = μ (s i b) ∧ μ' a ≠ μ' b
  · refine .inl ⟨bad, fun f hf => tr f (ge.sep hE ((hA f).1 hf) fun q _ J _ _ ℓ hℓ => ?_)⟩
    obtain ⟨a, b, e1, e2, e3⟩ := bad
    have : ∀ y, ℓ y = 0 := fun y => coinvariantsKer_le₂ (S := LinearMap.ker ℓ) (fun m hm y => by
      have hp := D.L_le μ (L.mem m)
      have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
      have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
      have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := μ' ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
      rw [rho_eq h2] at this
      simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
      simpa [sub_eq_zero] using this) ((hc (μ' ∘ (s i).symm) (L.gm.all _) fun c => e3 (by
        simpa using L.cen.1 c (s i a) (s i b) ((L.e _ _).2 ⟨by rw [h1, h1, e1], e2⟩))).ge trivial)
    simp [this]
  right
  have fine : ∀ a b, ν a = ν b → μ (s i a) = μ (s i b) → μ' a = μ' b := fun a b x y => by_contra fun z => bad ⟨a, b, x, y, z⟩
  have rU : ∀ r ∈ D.U (μ ∘ s i), ∀ y, rho E (D.w (s i)) r y = y := fun r hr y => by
    rw [rho_eq (pw.ge (D.U_le _ hr))]
    exact (congrArg (fun m => σ m y) (L.leviComponent_unipotent ((L.gt.weyl_conj_mem_unipotent_iff (h1 i)).2 hr) _)).trans (by simp)
  have tv : ∀ r ∈ D.U μ' ⊓ Pw (D.P μ) (D.w (s i)), ∀ y, rho E (D.w (s i)) r y = y := fun r hr => rU r (mem_unipotentRadicalGL.2 fun a b e => by
    by_cases c : ν a = ν b ∧ μ (s i a) = μ (s i b)
    · exact mem_unipotentRadicalGL.1 hr.1 a b (fine a b c.1 c.2).le
    · rw [one_apply_ne (by rintro rfl; simp at c)]
      by_cases c' : ν a = ν b
      · exact pw.le hr.2 a b (lt_of_le_of_ne e fun e' => c ⟨c', e'⟩)
      · exact D.blk r a b fun r => c' ((L.gt.r a b).1 r))
  obtain ⟨Φ, p1, p2, p3, p4, p5, p6⟩ := ge.phi tv hE
  have inv : ∀ f ∈ A (i + 1), ∀ u ∈ D.U μ', Φ (X u f).1 = Φ f.1 := fun f hf u hu => p3 u hu _ ((hA f).1 hf)
  refine ⟨Φ ∘ₗ Submodule.subtype _, fine, fun f hf h => ?_, fun f hf h => tr f (p5 _ ((hA f).1 hf) h), inv,
    fun f hf u hu => ?_, fun a ha f hf => p4 a (cE a ha) _ ((hA f).1 hf), fun M' _ _ _ DM' j' lam' L' g f hf m => ?_,
    fun h _ => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    have ha' : a ∈ A (i + 1) := (hA a).2 ⟨ha.1, ha.2.1, ha.2.2.1, fun g e => Or.inl (ha.2.2.2 g e)⟩
    rw [map_add, show (Φ ∘ₗ Submodule.subtype _) a = 0 from p1 _ ha, zero_add]
    exact (D.exh (L.gt.all μ')).kill (smooth_leviInducedRepresentation _) (fun u hu => st _ u (D.U_le _ hu)) _ (fun u hu f hf => inv f hf u hu)
      (by simpa using sub_mem hf ha') hb
  · obtain ⟨k, hk⟩ := D.shrink (isCompact_singleton (x := u)) (by simpa using hu.1) one_pos
    have hJ := hk _ (L.gt.all _) (D.gap_nsmul _ k) u rfl
    have ho : IsOpen ((D.J 1).comap (MulAut.conj (D.t (k • μ ∘ s i))).toMonoidHom : Set G) :=
      (D.J_open 1).preimage (f := fun x => D.t (k • μ ∘ s i) * x * (D.t (k • μ ∘ s i))⁻¹) (by fun_prop)
    have uP := pw.ge (D.U_le _ hu.1)
    have n1 := norm_iff (D.conj_mem_unipotentRadical₂ μ') (D.L_le _ hu.2)
    have := p2 u (D.L_le _ hu.2) uP 1 1 (mod_one ge.hν ge.cV n1 ho (D.isCompact_conj_congruenceSubgroup _ 1) hJ)
      (mod_one ge.hν₁ ge.cW (fun x => and_congr (n1 x) (((Pw _ _).mul_mem_cancel_right uP).trans
        ((Pw _ _).mul_mem_cancel_left (inv_mem uP))).symm) ho (D.isCompact_conj_congruenceSubgroup _ 1) hJ) _ ((hA f).1 hf)
    simpa [rU u hu.1] using this
  · have e := L.levi_embedding_weyl_conj L' g (h1 i) m
    have hl : ∀ m, j' m ∈ D.P (μ ∘ s i) := fun m => pw.le (mem_conjSubgroup_iff_mul_mul_inv.2 (L.levi_embedding_weyl_conj L' g (h1 i) m ▸ D.L_le μ (L.mem _)))
    obtain ⟨a, a1, a2⟩ := L'.mod (l := 0) (fun m a b e => by simp at e) m
    obtain ⟨b, b1, b2⟩ := L'.mod hl m
    rw [show D.U μ' ⊓ D.P 0 = D.U μ' from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    have := p2 _ (D.L_le _ (L'.mem m)) (pw.ge (hl m)) a b a2 b2 _ ((hA f).1 hf)
    rw [rho_eq (pw.ge (hl m))] at this
    simp only [← e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
    refine (congrArg _ this).trans ?_
    rw [smul_smul, leviModulus_eq_leviHalfSumRealCharacter, leviModulus_eq_leviHalfSumRealCharacter, a1, b1]; congr 1
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_inj]
    have key := char_ext L'.gm ⟨⟨fun m => leviHalfSumRealCharacter DM' ν μ' m * (rch DM' (fun x => -(SS' ν μ' 0 x : ℝ)) (fun x y => by
      rw [leviRootSum_add]; push_cast; ring) m / rch DM' (fun x => -(SS' ν μ' (μ ∘ s i) x : ℝ)) (fun x y => by
      rw [leviRootSum_add]; push_cast; ring) m) / leviHalfSumRealCharacter DM ν μ (cw L.gm L'.gm g m), by simp⟩, fun a b => by
        simp only [map_mul]; ring⟩ (fun m => div_pos (mul_pos (leviRealCharacter_pos _ _ _) (div_pos (leviRealCharacter_pos _ _ _) (leviRealCharacter_pos _ _ _)))
        (leviRealCharacter_pos _ _ _)) (fun k hk => by
        simp [leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ (DM'.K_le_G0 hk), realCharacter_eq_one_of_mem_normOne _ _ (DM.K_le_G0 (weylConjugation_mem_maximalCompact L.gm L'.gm g hk))]) (fun x c => by
        obtain ⟨x, rfl⟩ : ∃ y, x = y ∘ s i := ⟨x ∘ (s i).symm, by ext; simp⟩
        have := SS'_key (ν := ν) (μ := μ') (l := μ ∘ s i) (fun a b e => ⟨fun e' => ((L.e _ _).1 ((g a b).2
          ((L'.e a b).2 ⟨e, e'⟩))).2, fine a b e⟩) (x ∘ s i)
        rw [leviRootSum_comp_perm (h1 i)] at this
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, weylConjugation_torus, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ (L'.gm.all _) c,
          realCharacter_torus_eq_rpow _ _ (L.gm.all _) ((cen_comp_iff L.gm L'.gm g).1 c), ← Real.rpow_sub (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]
        rw [← Real.rpow_zero (qv v)]; congr 1
        have : ((SS' ν μ' 0 (x ∘ s i) + SS' ν μ 0 x : ℤ) : ℝ) = (2 * SS' ν μ' (μ ∘ s i) (x ∘ s i) : ℤ) := by rw [this]
        push_cast at this; linarith) m
    exact (div_eq_one_iff_eq (leviRealCharacter_pos _ _ _).ne').1 key
  · obtain ⟨y, y0⟩ := exists_ne (0 : W)
    obtain ⟨m0, hm0, hy⟩ := DM.exists_mem_fixedVectors_congruence hs y
    obtain ⟨m1, -, h2⟩ := D.exists_J (((continuous_const_mul (D.w (s i))).isOpen_preimage _ ge.op').mem_nhds
      (by simpa using Or.inr (WhittakerFunctionals.self_mem_doubleCoset₂ _)))
    have wK := L.gt.w_K (h1 i)
    obtain ⟨f, f1, f2, f3⟩ := WhittakerFunctionals.exists_sec (E := E) (D.w (s i)) y (D.J (m0 + m1)) (D.J_open _) (D.J_cpt _) fun p hp =>
      hy _ (L.pm_mem_J hm0 p (by simpa [mul_assoc] using D.J_conj wK (D.J_anti (Nat.le_add_right _ _) hp)))
    have hf : f ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) :=
      ⟨f1.1, f1.2.1, f1.2.2.1, fun g e => by
        obtain ⟨p, hp⟩ := by_contra fun h => e (f3 g h)
        rcases h2 _ (D.J_anti (Nat.le_add_left _ _) hp) with h | h
        · exact .inl (by simpa [mul_assoc] using ge.st p p.2 1 (one_mem _) _ h)
        · obtain ⟨a, ha, b, hb, e⟩ := mem_Z.1 h
          exact .inr (mem_Z.2 ⟨p * a, mul_mem p.2 ha, b, hb, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e]; group⟩)⟩
    refine ⟨⟨f, up hf⟩, (hA _).2 hf, p6 f hf y (D.J (m0 + m1) ⊓ D.U μ') ⟨inf_le_right, (D.J_cpt _).inter_right ge.cV, _,
      (D.J_open (m0 + m1)).mem_nhds (one_mem _), fun x a b => ⟨a, b⟩⟩ (fun x hx e => ?_)
      (fun x hx => by simpa using f2 1 x hx.1) y0⟩
    rcases h with h | h
    · exact ⟨x, ⟨hx, pw.ge (h hx)⟩, 1, one_mem _, by simp⟩
    · obtain ⟨p, hp⟩ := by_contra fun h => e (f3 _ h)
      obtain ⟨u, hu, p', hp', e'⟩ := D.iwahori (μ := -(μ ∘ s i)) (by omega) (L.gt.all _) (inv_mem hp)
      have h3 : x * u ∈ D.P (- -(μ ∘ s i)) := by
        rw [show x * u = (D.w (s i))⁻¹ * p * D.w (s i) * p'⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e']; group]
        exact mul_mem (by rw [neg_neg, ← pw, mem_conjSubgroup_iff_mul_mul_inv]; simp [mul_assoc]) (inv_mem hp'.1)
      have := rad_opp (mul_mem (h.le hx) hu.1 : x * u ∈ D.U _) h3
      refine ⟨1, one_mem _, x, ⟨?_, hx⟩, by simp⟩
      rw [eq_inv_of_mul_eq_one_left (D.emb.injective (this.trans (map_one _).symm))]; exact (D.J _).inv_mem hu.2
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
section abs
variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def HasInvariantEigenfunctional (π : Representation ℂ G V) (U : Subgroup G) (t : G) (z : ℂ) : Prop := ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧
  (∀ u ∈ U, ∀ y, l (π u y) = l y) ∧ ∀ y, l (π t y) = z * l y
def Ex (π : Representation ℂ G V) (U : Subgroup G) (t : G) (z : ℂ) : Prop :=
  ∀ p : ℂ[X], (∀ y, aeval (π t) p y ∈ cv π U) → p.eval z = 0
variable {π : Representation ℂ G V} {τ : Representation ℂ G W} {U : Subgroup G} {t : G} {z : ℂ}
theorem aeval_int {A : Module.End ℂ V} {B : Module.End ℂ W} {T : V →ₗ[ℂ] W} {C : Submodule ℂ V} (hC : ∀ y ∈ C, A y ∈ C)
    (h : ∀ y ∈ C, T (A y) = B (T y)) (p : ℂ[X]) : ∀ y ∈ C, T (aeval A p y) = aeval B p (T y) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q a b => intro y hy; simp [a y hy, b y hy]
  | monomial k a ih =>
    intro y hy
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval B), aeval_X, aeval_X, Module.End.mul_apply, ih _ (hC y hy), h y hy]; rfl
theorem aeval_eig {A : Module.End ℂ V} {T : V →ₗ[ℂ] W} {C : Submodule ℂ V} (hC : ∀ y ∈ C, A y ∈ C)
    (h : ∀ y ∈ C, T (A y) = z • T y) (p : ℂ[X]) (y) (hy : y ∈ C) : T (aeval A p y) = p.eval z • T y := by
  rw [aeval_int (B := algebraMap ℂ _ z) hC (fun y hy => by simp [h y hy]) p y hy, aeval_algebraMap_apply_eq_algebraMap_eval]
  simp
theorem HasInvariantEigenfunctional.of {q : V →ₗ[ℂ] W} (q0 : q ≠ 0) (h1 : ∀ u ∈ U, ∀ y, q (π u y) = q y) (h2 : ∀ y, q (π t y) = z • q y) :
    HasInvariantEigenfunctional π U t z := by
  obtain ⟨y, hy⟩ := not_forall.1 fun e => q0 (LinearMap.ext e)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  exact ⟨l ∘ₗ q, fun e => by simpa [hl] using LinearMap.congr_fun e y, fun u hu y => by simp [h1 u hu],
    fun y => by simp [h2]⟩
theorem map_eq_zero_of_mem_coinvariantKernel {q : V →ₗ[ℂ] W} (h1 : ∀ u ∈ U, ∀ y, q (π u y) = q y) {y} (h : y ∈ cv π U) : q y = 0 :=
  coinvariantsKer_le₂ (S := LinearMap.ker q) (fun u hu y => by simp [h1 u hu]) h
theorem HasInvariantEigenfunctional.ex (h : HasInvariantEigenfunctional π U t z) : Ex π U t z := fun p hp => by
  obtain ⟨l, l0, h1, h2⟩ := h
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  have := map_eq_zero_of_mem_coinvariantKernel h1 (hp y)
  rw [aeval_eig (C := ⊤) (by simp) (fun y _ => h2 y) p y trivial] at this
  exact (mul_eq_zero.1 this).resolve_right hy
theorem HasInvariantEigenfunctional.ne_top (h : HasInvariantEigenfunctional π U t z) : cv π U ≠ ⊤ := fun e => by
  simpa using h.ex 1 fun y => e.ge trivial
theorem HasInvariantEigenfunctional.comp {H : Type} [Group H] {ρ : Representation ℂ H W} {U' : Subgroup H} {t' : H} {c : ℂ} (e : W →ₗ[ℂ] V)
    (he : Function.Surjective e) (h1 : ∀ u ∈ U', ∃ u' ∈ U, ∀ y, e (ρ u y) = π u' (e y))
    (h2 : ∀ y, e (ρ t' y) = c • π t (e y)) (h : HasInvariantEigenfunctional π U t z) : HasInvariantEigenfunctional ρ U' t' (c * z) := by
  obtain ⟨l, l0, a, b⟩ := h
  refine ⟨l ∘ₗ e, fun z => l0 (LinearMap.ext fun y => ?_), fun u hu y => ?_, fun y => by simp [h2, b, mul_assoc]⟩
  · obtain ⟨y, rfl⟩ := he y; exact LinearMap.congr_fun z y
  · obtain ⟨u', hu', k⟩ := h1 u hu; simp [k, a u' hu']
theorem lower {T : Module.End ℂ V} (Z : Set ℂ) (C : ℕ → Submodule ℂ V) (N : ℕ) (hC : ∀ i, ∀ y ∈ C i, T y ∈ C i)
    (h : ∀ i < N, ∃ p : ℂ[X], (∀ z ∈ Z, p.eval z ≠ 0) ∧ ∀ y ∈ C (i + 1), aeval T p y ∈ C i) :
    ∃ p : ℂ[X], (∀ z ∈ Z, p.eval z ≠ 0) ∧ ∀ y ∈ C N, aeval T p y ∈ C 0 := by
  induction N with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨p, a, b⟩ := ih fun i hi => h i (by omega)
    obtain ⟨q, c, d⟩ := h N (by omega)
    exact ⟨p * q, fun z hz => by simp [a z hz, c z hz], fun y hy => by simpa using b _ (d y hy)⟩
theorem avoid {Λ κ : Type} [AddCommGroup Λ] [Finite κ] (f : κ → Λ →+ ℝ) (h : ∀ y, ∃ a, f a y = 0) : ∃ a, f a = 0 := by
  classical
  by_contra! H
  choose w hw using fun a => not_forall.1 fun e => H a (AddMonoidHom.ext e)
  have : ∀ s : Finset κ, ∃ y, ∀ a ∈ s, f a y ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b s _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset ((insert b s).image fun a => ⌊-f a y / f a (w b)⌋₊)
      refine ⟨y + m • w b, fun a ha e => ?_⟩
      rw [map_add, map_nsmul, nsmul_eq_mul] at e
      by_cases z : f a (w b) = 0
      · rcases Finset.mem_insert.1 ha with rfl | ha
        exacts [hw _ z, hy a ha (by simpa [z] using e)]
      · refine hm (Finset.mem_image.2 ⟨a, ha, ?_⟩)
        rw [show -f a y / f a (w b) = m by field_simp; linarith, Nat.floor_natCast]
  have _ := Fintype.ofFinite κ
  obtain ⟨y, hy⟩ := this Finset.univ
  obtain ⟨a, ha⟩ := h y
  exact hy a (by simp) ha
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem mem_coinvariantKernel_of_injective (hU : IsExhaustedByCompactSubgroups U) (hs : Smooth π) (hs' : Smooth τ) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (i : Function.Injective T)
    {y} (h : T y ∈ cv τ U) : y ∈ cv π U := by
  obtain ⟨J, a, b, c⟩ := hU.cv h
  refine cv_mono a ((ej_eq_zero_iff_mem_cv hs b).1 (i ?_))
  rw [e.ej hs b hs', ej_eq_zero_of_mem_cv hs' b c, map_zero]
theorem Ex.inj (hU : IsExhaustedByCompactSubgroups U) (hs : Smooth π) (hs' : Smooth τ) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (i : Function.Injective T)
    (h : Ex π U t z) : Ex τ U t z := fun p hp => h p fun y => mem_coinvariantKernel_of_injective hU hs hs' e i (by
  rw [aeval_int (C := ⊤) (by simp) (e t) p y trivial]; exact hp _)
theorem sup_cv_inf_sup_cv_le (hU : IsExhaustedByCompactSubgroups U) (hs : Smooth π) {A B : Submodule ℂ V} (hA : Inv π A) (hB : Inv π B) :
    (A ⊔ cv π U) ⊓ (B ⊔ cv π U) ≤ (A ⊓ B) ⊔ cv π U := by
  rintro x ⟨h1, h2⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, hb, d, hd, e⟩ := Submodule.mem_sup.1 h2
  obtain ⟨J, j1, j2, j3⟩ := hU.cv (show a - b ∈ cv π U by
    rw [show a - b = d - c by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm]]; exact sub_mem hd hc)
  have e2 : ej hs j2 a = ej hs j2 b := by rw [← sub_eq_zero, ← map_sub, ej_eq_zero_of_mem_cv hs j2 j3]
  refine add_mem ?_ (Submodule.mem_sup_right hc)
  rw [← sub_sub_cancel (ej hs j2 a) a]
  exact sub_mem (Submodule.mem_sup_left ⟨ej_mem_of_invariant hs j2 (fun j _ => hA j) ha, e2 ▸ ej_mem_of_invariant hs j2 (fun j _ => hB j) hb⟩)
    (Submodule.mem_sup_right (cv_mono j1 (ej_sub_mem_cv hs j2 a)))
end abs
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {z : ℂ}
theorem cong (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) (r : ℂ[X]) (y : fx π (D.J m)) :
    aeval (π (D.t μ)) r y.1 - (aeval (D.Uop hs m μ) r y).1 ∈ cv π (D.U μ) := by
  have := aeval_int (A := D.Uop hs m μ) (B := D.jac π μ ⟨_, D.t_L h μ⟩) (T := (cv π (D.U μ)).mkQ ∘ₗ Submodule.subtype _)
    (C := ⊤) (by simp) (fun y _ => (Submodule.Quotient.eq _).2 (cv_mono inf_le_left (D.Uop_sub hs hm h h le_rfl y))) r y trivial
  have h2 := aeval_int (A := π (D.t μ)) (B := D.jac π μ ⟨_, D.t_L h μ⟩) (T := (cv π (D.U μ)).mkQ)
    (C := ⊤) (by simp) (fun y _ => rfl) r y.1 trivial
  exact (Submodule.Quotient.eq _).1 (h2.trans this.symm)
theorem ex_of_eig (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) (hz : z ≠ 0) (e : (D.Uop hs m μ).HasEigenvalue z) :
    Ex π (D.U μ) (D.t μ) z := fun p hp => by_contra fun p0 => by
  obtain ⟨y, hy⟩ := e.exists_hasEigenvector
  have h1 := sub_mem (hp y.1) (cong D hs hm h p y)
  rw [sub_sub_cancel, Module.End.aeval_apply_of_hasEigenvector hy] at h1
  obtain ⟨J, a, b, c⟩ := (D.exh h).cv (((cv π (D.U μ)).smul_mem_iff p0).1 h1)
  obtain ⟨k, hk⟩ := D.shrink b a hm
  have := ej_eq_zero_of_mem_cv hs (D.J_cpt m) (action_mem_coinvariantsKer_of_conj (hk _ (nsmul_mem h k) (D.gap_nsmul μ k)) c)
  rw [← D.Uop_val, D.Uop_pow hs hm h, hy.pow_apply] at this
  exact hy.2 (Subtype.ext (by simpa [hz] using this))
theorem ne_top (hs : Smooth π) (hi : Irred π) (h : μ ∈ D.Λ) (hx : x ∈ D.Λ) (c : (D.levi μ h).Cen x)
    (e : Ex π (D.U μ) (D.t x) z) : cv π (D.U μ) ⊔ LinearMap.range (π (D.t x) - z • 1) ≠ ⊤ := fun top => by
  set D' := D.levi μ h
  have ha := D.jac_adm (D.irr_adm hs hi) h
  obtain ⟨m, hm, hg⟩ := D'.fg_level ha.1 (D.jac_fg h hs (irr_fg hi))
  have := fd_adm ha (D'.J_open m)
  let T := D.jac π μ (D'.t x)
  have cm : EqOn (D.jac π μ) (D.jac π μ) ⊤ T := fun g y _ => by rw [← pi_mul, D'.t_cen hx c, pi_mul]
  have hT : ∀ y ∈ fx (D.jac π μ) (D'.J m), T y ∈ fx (D.jac π μ) (D'.J m) := fun y hy j hj => by rw [← cm j y trivial, hy j hj]
  have tm : ∀ y, (cv π (D.U μ)).mkQ (π (D.t x) y) = T ((cv π (D.U μ)).mkQ y) := fun y => by
    rw [← D.levi_t h hx]; rfl
  let A := T.restrict hT
  have sur : Function.Surjective (A - z • 1 : Module.End ℂ _) := fun y => by
    obtain ⟨w, hw⟩ := (cv π (D.U μ)).mkQ_surjective y.1
    obtain ⟨a, ha', _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := w)))
    refine ⟨⟨_, ej_mem_fx ha.1 (D'.J_cpt m) ((cv π (D.U μ)).mkQ b)⟩, Subtype.ext ?_⟩
    rw [← ej_eq_self_of_mem_fx ha.1 (D'.J_cpt m) y.2, ← hw, map_add, show (cv π (D.U μ)).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).2 ha']
    simp only [LinearMap.sub_apply, map_sub, tm, zero_add, ← cm.ej ha.1 (D'.J_cpt m) ha.1, LinearMap.smul_apply,
      Module.End.one_apply, map_smul]
    rfl
  have r := (Module.End.hasEigenvalue_iff_isRoot_charpoly A z).2 (e A.charpoly fun y => by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (aeval_int (C := ⊤) (by simp) (fun y _ => tm y) _ y trivial).trans ?_
    refine gen_le' (π := D.jac π μ) (A := LinearMap.ker (aeval T A.charpoly)) (fun g w hw => ?_) (hg.ge trivial)
    rw [LinearMap.mem_ker, ← aeval_int (C := ⊤) (A := T) (T := D.jac π μ g) (by simp) (fun y _ => (cm g y trivial).symm) _ w trivial,
      show aeval T A.charpoly w = _ from (aeval_int (C := ⊤) (A := A) (T := Submodule.subtype _) (by simp) (fun _ _ => rfl) _
        ⟨w, hw⟩ trivial).symm, A.aeval_self_charpoly]
    simp)
  obtain ⟨y, hy⟩ := r.exists_hasEigenvector
  exact hy.2 (LinearMap.injective_iff_surjective.2 sur (by simp [hy.apply_eq_smul]))
theorem hasInvariantEigenfunctional_of_sup_ne_top {U : Subgroup G} {t : G} (h : cv π U ⊔ LinearMap.range (π t - z • 1) ≠ ⊤) : HasInvariantEigenfunctional π U t z :=
  HasInvariantEigenfunctional.of (q := Submodule.mkQ _) (fun e => h (by rw [← Submodule.ker_mkQ (cv π U ⊔ _), e]; simp))
    (fun u hu y => (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left (action_sub_mem_coinvariantsKer hu y)))
    fun y => (Submodule.Quotient.eq _).2 (Submodule.mem_sup_right (S := cv π U) (LinearMap.mem_range_self (π t - z • 1) y))
theorem HasInvariantEigenfunctional.ne_sup {U : Subgroup G} {t : G} (h : HasInvariantEigenfunctional π U t z) : cv π U ⊔ LinearMap.range (π t - z • 1) ≠ ⊤ := fun e => by
  obtain ⟨l, l0, a, b⟩ := h
  refine l0 (LinearMap.ker_eq_top.1 (top_le_iff.1 (e.ge.trans (sup_le (fun y => map_eq_zero_of_mem_coinvariantKernel a) ?_))))
  rintro _ ⟨y, rfl⟩; simp [b]
theorem Ex.qe (hs : Smooth π) (hi : Irred π) (h : μ ∈ D.Λ) (hx : x ∈ D.Λ) (c : (D.levi μ h).Cen x)
    (e : Ex π (D.U μ) (D.t x) z) : HasInvariantEigenfunctional π (D.U μ) (D.t x) z := hasInvariantEigenfunctional_of_sup_ne_top (ne_top D hs hi h hx c e)
theorem HasInvariantEigenfunctional.eig (hs : Smooth π) (hi : Irred π) (h : μ ∈ D.Λ) (e : HasInvariantEigenfunctional π (D.U μ) (D.t μ) z) :
    ∃ m, 0 < m ∧ (D.Uop hs m μ).HasEigenvalue z := by
  obtain ⟨l, l0, a, b⟩ := e
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  obtain ⟨m, hm, h1⟩ := (D.levi μ h).exists_mem_fixedVectors_congruence (D.jac_smooth hs) (Submodule.Quotient.mk y)
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  obtain ⟨w, hw, e⟩ := (D.jacquet hs hm h).ge h1
  have w0 : l w ≠ 0 := fun z => hy (by simpa [z] using map_eq_zero_of_mem_coinvariantKernel a ((Submodule.Quotient.eq _).1 e.symm))
  refine ⟨m, hm, by_contra fun k => ?_⟩
  rw [Module.End.hasEigenvalue_iff, not_not, Module.End.eigenspace_def, LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective] at k
  obtain ⟨u, hu⟩ := k ⟨w, hw⟩
  have := map_eq_zero_of_mem_coinvariantKernel a (cv_mono inf_le_left (D.Uop_sub hs hm h h le_rfl u))
  refine w0 ((congrArg (fun y => l y.1) hu).symm.trans ?_)
  simpa [b] using this
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac Module
section geo
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P Q V : Subgroup G} {w : G} {O : Set G} {ν ν₁ : Measure G}
  (c : Geo P Q V w O ν ν₁) {E : Representation ℂ P Y} {B : Submodule ℂ Y}
  (tr : ∀ r ∈ V ⊓ Pw P w, ∀ y, rho E w r y - y ∈ B)
include c tr
theorem inv' {f : G → Y} {O'} (hf : f ∈ compactInductionSubmodule E O') (ℓ : Dual ℂ (Y ⧸ B)) : ∀ r ∈ V ⊓ Pw P w, ∀ x,
    ℓ (B.mkQ (f (w * (r * x)))) = ℓ (B.mkQ (f (w * x))) :=
  fun r hr x => by rw [compactInduction_apply_mul_eq_rho hf w r hr.2]; exact congrArg ℓ ((Submodule.Quotient.eq _).2 (tr r hr _))
theorem exists_phi : ∃ Φ : (G → Y) →ₗ[ℂ] Y ⧸ B, ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∀ J, IsCompactOpenIn V J →
    Supp V (V ⊓ Pw P w) J (fun x => f (w * x)) → ∀ ℓ : Dual ℂ (Y ⧸ B),
      ℓ (Φ f) = LL (V ⊓ Pw P w) ν ν₁ J fun x => ℓ (B.mkQ (f (w * x))) := by
  have := c.hν.fin
  have ct : ∀ f : compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∀ ℓ : Dual ℂ (Y ⧸ B),
      Continuous fun x => ℓ (B.mkQ (f.1 (w * x))) := fun f ℓ => lc_cont (f.2.1.lt w).isLocallyConstant fun y => ℓ (B.mkQ y)
  have H : ∀ f : compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∃ y, ∀ J, IsCompactOpenIn V J →
      Supp V (V ⊓ Pw P w) J (fun x => f.1 (w * x)) → ∀ ℓ : Dual ℂ (Y ⧸ B),
      ℓ y = LL (V ⊓ Pw P w) ν ν₁ J fun x => ℓ (B.mkQ (f.1 (w * x))) := fun f => by
    obtain ⟨J, hJ, s⟩ := (c.supp f.2).ex
    obtain ⟨t, r, a, -, e⟩ := quad _ (f.2.1.lt w).isLocallyConstant ν J hJ.2.1
    refine ⟨B.mkQ (((ν₁.real (J ⊓ (V ⊓ Pw P w) : Subgroup G) : ℝ) : ℂ)⁻¹ • ∑ m ∈ t, a m • f.1 (w * r m)), fun J' hJ' s' ℓ => ?_⟩
    rw [quotientIntegral_eq_of_support c.big c.hν c.hν₁ c.cW inf_le_left hJ hJ' (ct f ℓ) (s.of fun x e => by simp [e])
      (s'.of fun x e => by simp [e]) (inv' c tr f.2 ℓ), LL]
    refine Eq.trans ?_ (congrArg (· / _) (e (ℓ ∘ₗ B.mkQ)).symm)
    simp [div_eq_inv_mul]
  choose Φ hΦ using H
  have ext : ∀ {x y : Y ⧸ B}, (∀ L : Dual ℂ (Y ⧸ B), L x = L y) → x = y := fun h =>
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => by rw [map_sub, h, sub_self])
  refine (LinearMap.exists_extend ⟨⟨Φ, fun f g => ext fun ℓ => ?_⟩, fun a f => ext fun ℓ => ?_⟩).imp
    fun Ψ e f hf J hJ s ℓ => (congrArg ℓ (LinearMap.congr_fun e ⟨f, hf⟩)).trans (hΦ ⟨f, hf⟩ J hJ s ℓ)
  · obtain ⟨J, hJ, ⟨s1, s2⟩, s3⟩ := (((c.supp f.2).and c.big (c.supp g.2)).and c.big (c.supp (f + g).2)).ex
    rw [map_add, hΦ _ J hJ s1, hΦ _ J hJ s2, hΦ _ J hJ s3]
    simp only [LL, Submodule.coe_add, Pi.add_apply, map_add]
    rw [integral_add ((ct f ℓ).continuousOn.integrableOn_compact hJ.2.1)
      ((ct g ℓ).continuousOn.integrableOn_compact hJ.2.1), add_div]
  · obtain ⟨J, hJ, s1, s2⟩ := ((c.supp f.2).and c.big (c.supp (a • f).2)).ex
    rw [RingHom.id_apply, map_smul, hΦ _ J hJ s1, hΦ _ J hJ s2]
    simp only [LL, Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, integral_const_mul, mul_div_assoc]
theorem low (hE : Smooth E) (hB : ∀ ℓ : Dual ℂ Y, (∀ r ∈ V ⊓ Pw P w, ∀ y, ℓ (rho E w r y) = ℓ y) → B ≤ LinearMap.ker ℓ)
    {s : G} (hs : s ∈ Q) (hs' : s ∈ Pw P w) (cen : ∀ q ∈ Q, s⁻¹ * q * s * q⁻¹ ∈ V) (st : ∀ y ∈ B, rho E w s y ∈ B)
    {a a₁ : ℝ≥0} (m : ν.map (fun x => s⁻¹ * x * s) = a • ν) (m₁ : ν₁.map (fun x => s⁻¹ * x * s) = a₁ • ν₁)
    (p : ℂ[X]) (hp : ∀ y, aeval ((((a : ℝ) : ℂ) / ((a₁ : ℝ) : ℂ)) • rho E w s) p y ∈ B) {f}
    (hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G))) : aeval (rtL s) p f ∈ compactInductionSubmodule E O ⊔
      Submodule.span ℂ {x | ∃ y ∈ V, ∃ h ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), x = SymplecticTransfer.rt y h - h} := by
  obtain ⟨Φ, h⟩ := exists_phi c tr
  have ext : ∀ {x y : Y ⧸ B}, (∀ L : Dual ℂ (Y ⧸ B), L x = L y) → x = y := fun h =>
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => by rw [map_sub, h, sub_self])
  have ct : ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∀ ℓ : Dual ℂ (Y ⧸ B),
      Continuous fun x => ℓ (B.mkQ (f (w * x))) := fun f hf ℓ => lc_cont (hf.1.lt w).isLocallyConstant fun y => ℓ (B.mkQ y)
  set d : ℂ := ((a : ℝ) : ℂ) / ((a₁ : ℝ) : ℂ)
  let R := B.mapQ B _ st
  have p2 : ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), Φ (SymplecticTransfer.rt s f) = d • R (Φ f) := fun f hf => ext fun ℓ => by
    obtain ⟨J, hJ, s1, s2⟩ := ((c.supp hf).and c.big (c.supp (c.rt hf hs))).ex
    have e : ∀ x, SymplecticTransfer.rt s f (w * x) = rho E w s (f (w * (s⁻¹ * x * s * 1))) := fun x => by
      rw [← compactInduction_apply_mul_eq_rho hf w s hs']; simp [mul_assoc]
    have sV := norm_iff c.nm hs
    rw [h _ (c.rt hf hs) J hJ s2, map_smul, ← LinearMap.comp_apply, h f hf J hJ s1, smul_eq_mul,
      ← LL_comp_conj_mul_eq c.big c.hν c.hν₁ c.cW inf_le_left sV (fun x => and_congr (sV x) (by
        exact (((Pw P w).mul_mem_cancel_right hs').trans ((Pw P w).mul_mem_cancel_left ((Pw P w).inv_mem hs'))).symm))
      V.one_mem m m₁ hJ (ct f hf _) (s1.of fun x e => by simp [e])
      (s2.of fun x e' => (congrArg (fun y => ℓ (B.mkQ y)) ((e x).symm.trans e')).trans (by simp)) (inv' c tr hf _)]
    simp only [e]; rfl
  have p3 : ∀ x ∈ V, ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), Φ (SymplecticTransfer.rt x f) = Φ f := fun x hx f hf => ext fun ℓ => by
    obtain ⟨J, hJ, s1, s2⟩ := ((c.supp hf).and c.big (c.supp (c.rt hf (c.le hx)))).ex
    have := LL_comp_conj_mul_eq (s := 1) (c := 1) (c₁ := 1) c.big c.hν c.hν₁ c.cW inf_le_left (by simp) (by simp) hx (by simp) (by simp) hJ
      (ct f hf ℓ) (s1.of fun x e => by simp [e])
      (s2.of fun x e => by simpa [mul_assoc] using congrArg (fun y => ℓ (B.mkQ y)) e) (inv' c tr hf _)
    rw [h _ (c.rt hf (c.le hx)) J hJ s2, h f hf J hJ s1]; simpa [mul_assoc] using this
  have hF := G2.aeval_mem (T := rtL s) (fun f hf => c.rt hf hs) p f hf
  refine c.sep hE hF fun q hq J hJ sp ℓ hℓ => ?_
  have z : Φ (SymplecticTransfer.rt q (aeval (rtL s) p f)) = 0 := by
    refine (aeval_int (A := rtL s) (B := d • R) (T := Φ ∘ₗ rtL q) (fun f hf => c.rt hf hs) (fun f hf => ?_) p f hf).trans ?_
    · have := p2 _ (c.rt (c.rt hf hq) (c.le (cen q hq)))
      rw [p3 _ (cen q hq) _ (c.rt hf hq), rightTranslate_rightTranslate, rightTranslate_rightTranslate] at this
      refine Eq.trans (congrArg Φ ?_) this
      show SymplecticTransfer.rt q (SymplecticTransfer.rt s f) = _
      rw [rightTranslate_rightTranslate]; congr 1; group
    · obtain ⟨y, hy⟩ := B.mkQ_surjective ((Φ ∘ₗ rtL q) f)
      rw [← hy, ← aeval_int (A := d • rho E w s) (C := ⊤) (by simp) (fun y _ => by simp [R])  p y trivial]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hp y)
  have := h _ (c.rt hF hq) J hJ sp (B.liftQ ℓ (hB ℓ hℓ))
  rw [z, map_zero, LL, eq_comm, div_eq_zero_iff] at this
  exact this.resolve_right (by exact_mod_cast (c.hν₁.real_pos (hJ.inf c.cW inf_le_left)).ne')
end geo
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ ν lam κ x : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} {z : ℂ}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem geoEx (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hx : ∀ a b, ν a = ν b → κ a = κ b → x a = x b)
    (H : Ex (leviInducedRepresentation j (D.U μ) σ) (D.U κ) (D.t x) z) : ∃ s : Equiv.Perm (Fin n), (∀ a, ν (s a) = ν a) ∧ ∃ z',
      Ex σ (DM.U (κ ∘ s.symm)) (DM.t (x ∘ s.symm)) z' ∧
      ‖z‖ = qv v ^ (-(SS' ν κ 0 x - SS' ν κ (μ ∘ s) x : ℝ)) * ‖z'‖ := by
  by_contra no
  obtain ⟨N, s, h1, c⟩ := L.gt.cells μ κ
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P κ) fun j => D.w (s j)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => (compactInductionSubmodule E (O i)).comap (Submodule.subtype _)
  have hE := L.E_smooth hs
  have st : ∀ i, ∀ q ∈ D.P κ, ∀ f ∈ A i, X q f ∈ A i := fun i q hq f hf => rt_mem_compactInductionSubmodule hf fun g hg => by
    simp only [O, WhittakerFunctionals.OO, Set.mem_iUnion, mem_Z] at hg ⊢
    obtain ⟨k, hk, a, ha, b, hb, e⟩ := hg
    exact ⟨k, hk, a, ha, b * q⁻¹, mul_mem hb (inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  have tL := D.t_L (L.gt.all x)
  have tc : ∀ y ∈ cv X (D.U κ), X (D.t x) y ∈ cv X (D.U κ) := fun y => D.torus_apply_mem_jacquetKernel (L.gt.all x)
  obtain ⟨p, p0, hp⟩ := lower (T := X (D.t x)) {z} (fun i => A i ⊔ cv X (D.U κ)) N (fun i => by
    refine sup_le (b := cv X (D.U κ)) (c := (A i ⊔ cv X (D.U κ)).comap (X (D.t x))) (fun y hy => ?_) fun y hy => ?_
    exacts [Submodule.mem_sup_left (st i _ (D.L_le _ (tL κ)) y hy), Submodule.mem_sup_right (tc y hy)]) (fun i hi => by
    let i : Fin N := ⟨i, hi⟩
    have ge := L.gt.geo h1 c i
    have pw := L.gt.Pw (μ := μ) (h1 i)
    obtain ⟨a, a1, a2⟩ := L.gt.mod_t κ 0 x
    obtain ⟨b, b1, b2⟩ := L.gt.mod_t κ (μ ∘ s i) x
    rw [show D.U κ ⊓ D.P 0 = D.U κ from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    set d : ℂ := ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ)
    have dn : d = ((qv v ^ (-(SS' ν κ 0 x - SS' ν κ (μ ∘ s i) x : ℝ)) : ℝ) : ℂ) := by
      rw [neg_sub', Real.rpow_sub (residueCard_pos₃ v), ← a1, ← b1, Complex.ofReal_div]
    have dp := Real.rpow_pos_of_pos (residueCard_pos₃ v) (-(SS' ν κ 0 x - SS' ν κ (μ ∘ s i) x : ℝ))
    have d0 : d ≠ 0 := dn ▸ Complex.ofReal_ne_zero.2 dp.ne'
    obtain ⟨p, hp⟩ := not_forall.1 fun e : Ex σ (DM.U (κ ∘ (s i).symm)) (DM.t (x ∘ (s i).symm)) (d⁻¹ * z) =>
      no ⟨s i, h1 i, _, e, by rw [norm_mul, norm_inv, dn, Complex.norm_of_nonneg dp.le, mul_inv_cancel_left₀ dp.ne']⟩
    rw [Classical.not_imp] at hp
    have tP := pw.ge (D.L_le _ (tL _))
    have et : rho E (D.w (s i)) (D.t x) = σ (DM.t (x ∘ (s i).symm)) := by
      have : D.w (s i) * D.t x * (D.w (s i))⁻¹ = j (DM.t (x ∘ (s i).symm)) := D.emb.injective (Units.ext (Matrix.ext fun a b => by
        obtain ⟨a, rfl⟩ := (s i).surjective a; obtain ⟨b, rfl⟩ := (s i).surjective b
        rw [L.gt.w_conj' (h1 i), L.t, D.φ_t (L.gt.all _), D.φ_t (L.gt.all _)]; simp [uniformizerTorus_val, diagonal_apply]))
      rw [rho_eq tP]; simp only [this, E, MonoidHom.comp_apply, L.pm_apply_j]
    refine ⟨p.comp (C d⁻¹ * Polynomial.X), by simpa using hp.2, ?_⟩
    refine sup_le (c := (A i ⊔ cv X (D.U κ)).comap (aeval (X (D.t x)) _)) (fun f hf => ?_)
      fun y hy => Submodule.mem_sup_right (G2.aeval_mem tc _ y hy)
    have hf' : f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P κ : Set G)) := by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; exact hf
    have := low ge (B := cv σ (DM.U (κ ∘ (s i).symm))) (fun r hr y => by
      rw [rho_eq hr.2]
      refine action_sub_mem_coinvariantsKer (π := σ) (mem_unipotentRadicalGL.2 fun a b e => ?_) y
      have := (L.gt.weyl_conj_mem_unipotent_iff (μ := κ ∘ (s i).symm) (h1 i)).2 (show r ∈ _ by simpa [Function.comp_def] using hr.1)
      rw [L.leviComponent_val, ← leviPartMatrix_one (μ := μ)]; simp only [leviPartMatrix, of_apply]; split_ifs
      exacts [mem_unipotentRadicalGL.1 this a b e, rfl]) hE (fun ℓ hℓ => coinvariantsKer_le₂ fun m hm y => by
      have hp := D.L_le μ (L.mem m)
      have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
      have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
      have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := κ ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
      rw [rho_eq h2] at this
      simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
      simpa [sub_eq_zero] using this) (D.L_le _ (tL κ)) tP (fun q hq => by
      obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec (L.gt.all κ) hq
      have cm := congrArg Subtype.val ((D.levi κ (L.gt.all κ)).t_cen (L.gt.all x)
        (fun a b r => hx a b ((L.gt.r a b).1 r.1) r.2) ⟨l, hl⟩)
      simp only [Subgroup.coe_mul, D.levi_t _ (L.gt.all x)] at cm
      convert mul_mem (D.conj_mem_unipotentRadical₂ κ _ (inv_mem (D.L_le _ (tL κ))) u hu) (inv_mem hu) using 1
      rw [mul_assoc _ (u * l), mul_assoc u, ← cm]; group) (fun y hy => et ▸ DM.torus_apply_mem_jacquetKernel (L.gm.all _) hy) a2 b2
      (p.comp (C d⁻¹ * Polynomial.X)) (fun y => by
        rw [comp_eq_aeval, ← aeval_algHom_apply, et]
        show aeval (aeval (d • σ (DM.t (x ∘ (s i).symm))) (C d⁻¹ * Polynomial.X)) p y ∈ _
        simpa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ d0, mul_inv_cancel₀ d0] using hp.1 y) hf'
    rw [← show ∀ p, (aeval (X (D.t x)) p f).1 = aeval (rtL (D.t x)) p f.1 from fun p => aeval_int (T := Submodule.subtype _)
      (C := ⊤) (by simp) (fun _ _ => rfl) p f trivial] at this
    rw [Submodule.mem_comap]
    generalize aeval (X (D.t x)) (p.comp (C d⁻¹ * Polynomial.X)) f = g at this
    have : g.1 ∈ (A i ⊔ cv X (D.U κ)).map (Submodule.subtype _) := by
      revert this; generalize g.1 = z; revert z
      refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U κ)).map (Submodule.subtype _))
        (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, hy, h, hh, rfl⟩
      exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
    obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a)
  refine p0 z rfl (H p fun y => ?_)
  have a0 : A 0 = ⊥ := eq_bot_iff.2 fun f hf => Subtype.ext (funext fun g => by_contra fun e => by
    simpa [O, WhittakerFunctionals.OO] using hf.2.2.2 g e)
  simpa [a0] using hp y (Submodule.mem_sup_left (by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 y.2))
theorem preservesBlocks_of_levi (L : IsLeviIdentification D DM j ν lam μ) {s : Equiv.Perm (Fin n)} (h1 : ∀ a, ν (s a) = ν a)
    (h : ∀ a b, ν a = ν b → μ (s a) = μ (s b) → μ a = μ b) : Gd lam lam s := fun a b => by
  have := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun p : Fin n × Fin n => lam (s p.1) = lam (s p.2))
    (t := Finset.univ.filter fun p => lam p.1 = lam p.2) (fun p => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L.e, h1]; exact fun e => ⟨e.1, h _ _ e.1 e.2⟩)
    (Finset.card_bijective (s.prodCongr s) (Equiv.bijective _) (by simp)).ge
  simpa using Finset.ext_iff.1 this (a, b)
def Val (L : IsLeviIdentification D DM j ν lam μ) (σ : Representation ℂ M W) (y : Fin n → ℤ) (s : Equiv.Perm (Fin n)) (α : ℂ) : Prop :=
  ∃ g : Gd lam lam s, ∀ w, tw σ (dl DM ν μ) (cw L.gm L.gm g (DM.t y)) w = (dl DM ν μ (DM.t y) * α) • w
theorem mf (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hi : Irred σ) (hc : DM.Cusp σ) {y} (hy : DM.Cen y) (Z : Set ℂ)
    (h : ∀ s s', ∀ α ∈ Z, ∀ α' ∈ Z, Val L σ y s α → Val L σ y s' α' → ∀ a, μ (s a) = μ (s' a))
    (Y : Submodule ℂ (leviInductionSpace j (D.U μ) σ)) (hY : ∀ q ∈ D.P μ, ∀ f ∈ Y, leviInducedRepresentation j (D.U μ) σ q f ∈ Y)
    (le : cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ) ≤ Y) : ∃ p : ℂ[X], (∀ z ∈ Z, p.eval z ≠ 0) ∧
      ((∀ f ∈ Y, aeval (leviInducedRepresentation j (D.U μ) σ (D.t y)) p f ∈ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ)) ∨
        ∀ f, aeval (leviInducedRepresentation j (D.U μ) σ (D.t y)) p f ∈ Y) := by
  obtain ⟨N, A, s, a0, aN, mo, st, -, h1, un, -, H⟩ := L.filt hs hc μ
  set X := leviInducedRepresentation j (D.U μ) σ
  have jP : ∀ m, j m ∈ D.P μ := fun m => D.L_le _ (L.mem m)
  have tP : D.t y ∈ D.P μ := L.t y ▸ jP _
  have tc : ∀ f ∈ cv X (D.U μ), X (D.t y) f ∈ cv X (D.U μ) := fun f => D.torus_apply_mem_jacquetKernel (L.gt.all y)
  have key : ∀ i : Fin N, A (i + 1) ≤ A i ⊔ cv X (D.U μ) ∨ ∃ α, Val L σ y (s i) α ∧
      (∀ f ∈ A (i + 1), aeval (X (D.t y)) (Polynomial.X - C α) f ∈ A i ⊔ cv X (D.U μ)) ∧
      (Y ⊓ A (i + 1) ≤ A i ⊔ cv X (D.U μ) ∨ A (i + 1) ≤ A i ⊔ Y) := fun i => (H i).imp And.right fun ⟨Φ, S⟩ => by
    have g := preservesBlocks_of_levi L (h1 i) S.fine
    have ev := S.eqv M DM j lam L g
    have k0 : ∀ f ∈ A (i + 1), Φ f = 0 → f ∈ A i ⊔ cv X (D.U μ) := fun f hf z => S.sep f hf fun q hq => by
      obtain ⟨m, u, hu, rfl⟩ := L.dec hq
      have := ev _ (st _ _ (D.U_le _ hu) f hf) m
      rw [S.inv f hf u hu, z, map_zero, smul_zero, smul_eq_zero, ← pi_mul] at this
      exact this.resolve_left (Units.ne_zero _)
    have e : cw L.gm L.gm g (DM.t y) = DM.t (y ∘ (s i).symm) := by
      rw [← weylConjugation_torus L.gm L.gm g (y ∘ (s i).symm)]; simp [Function.comp_def]
    obtain ⟨c, hc⟩ := DM.cen_scalar hs hi (y ∘ (s i).symm) (L.gm.all _) ((cen_comp_iff L.gm L.gm g).1 (by convert hy; ext; simp))
    have d0 := (dl DM ν μ (DM.t y)).ne_zero
    have vl : ∀ w, tw σ (dl DM ν μ) (cw L.gm L.gm g (DM.t y)) w = (dl DM ν μ (DM.t y) * ((dl DM ν μ (DM.t y) : ℂ)⁻¹ *
        (dl DM ν μ (DM.t (y ∘ (s i).symm)) * c))) • w := fun w => by
      rw [mul_inv_cancel_left₀ d0, tw_apply, e, hc]; simp [smul_smul]
    refine ⟨_, ⟨g, vl⟩, fun f hf => k0 _ (G2.aeval_mem (st _ _ tP) _ f hf) ?_, or_iff_not_imp_left.2 fun nz f hf => ?_⟩
    · have := (ev f hf (DM.t y)).trans (vl _)
      rw [mul_smul, L.t] at this
      have := smul_right_injective _ d0 this
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, map_smul]
      exact sub_eq_zero.2 this
    · have top : (Y ⊓ A (i + 1)).map Φ = ⊤ := ((irr_tw (χ := dl DM ν μ) hi).2 _ (by
        rintro m _ ⟨f, hf, rfl⟩
        obtain ⟨m, rfl⟩ := cw_surjective L.gm L.gm g m
        exact ⟨_, Submodule.smul_mem _ _ ⟨hY _ (jP m) f hf.1, st _ _ (jP m) f hf.2⟩,
          (map_smul Φ _ _).trans (ev f hf.2 m)⟩)).resolve_left fun z => nz fun f hf => k0 f hf.2 (z.le ⟨f, hf, rfl⟩)
      obtain ⟨f', hf', e⟩ := top.ge (Submodule.mem_top (x := Φ f))
      simpa using add_mem (sup_le_sup_left le _ (k0 _ (sub_mem hf hf'.2) (by simp [e]))) (Submodule.mem_sup_right hf'.1)
  have XC : ∀ α ∉ Z, ∀ z ∈ Z, (Polynomial.X - C α).eval z ≠ 0 := fun α a z b => by
    simpa [sub_eq_zero] using fun e : z = α => a (e ▸ b)
  by_cases sp : ∃ k : Fin N, (∃ α ∈ Z, Val L σ y (s k) α) ∧ A (k + 1) ≤ A k ⊔ Y
  · obtain ⟨k, ⟨α, hα, vα⟩, hk⟩ := sp
    obtain ⟨p, p0, hp⟩ := lower (T := X (D.t y)) Z (fun i => A i ⊔ Y) N (fun i => sup_le (c := (A i ⊔ Y).comap (X (D.t y)))
      (fun f hf => Submodule.mem_sup_left (st i _ tP f hf)) fun f hf => Submodule.mem_sup_right (hY _ tP f hf)) (fun i hi => by
      have one : A (i + 1) ≤ A i ⊔ Y → ∃ p : ℂ[X], (∀ z ∈ Z, p.eval z ≠ 0) ∧ ∀ f ∈ A (i + 1) ⊔ Y, aeval (X (D.t y)) p f ∈ A i ⊔ Y :=
        fun e => ⟨1, by simp, fun f hf => by simpa using sup_le e le_sup_right hf⟩
      rcases key ⟨i, hi⟩ with e | ⟨β, b1, b2, -⟩
      · exact one (e.trans (sup_le_sup_left le _))
      by_cases z : β ∈ Z
      · exact one (by have := un _ _ (h _ _ _ z _ hα b1 vα); subst this; exact hk)
      · exact ⟨_, XC β z, sup_le (c := (A i ⊔ Y).comap (aeval (X (D.t y)) _)) (fun f hf => sup_le_sup_left le _ (b2 f hf))
          fun f hf => Submodule.mem_sup_right (G2.aeval_mem (hY _ tP) _ f hf)⟩)
    exact ⟨p, p0, .inr fun f => by simpa [a0] using hp f (by simp [aN])⟩
  obtain ⟨p, p0, hp⟩ := lower (T := X (D.t y)) Z (fun i => Y ⊓ A i ⊔ cv X (D.U μ)) N (fun i =>
    sup_le (c := (Y ⊓ A i ⊔ cv X (D.U μ)).comap (X (D.t y)))
      (fun f hf => Submodule.mem_sup_left ⟨hY _ tP f hf.1, st i _ tP f hf.2⟩) fun f hf => Submodule.mem_sup_right (tc f hf))
    (fun i hi => by
      have md : ∀ f ∈ Y, f ∈ A i ⊔ cv X (D.U μ) → f ∈ Y ⊓ A i ⊔ cv X (D.U μ) := fun f a b => by
        rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ le, sup_comm]; exact ⟨b, a⟩
      have one : Y ⊓ A (i + 1) ≤ A i ⊔ cv X (D.U μ) → ∃ p : ℂ[X], (∀ z ∈ Z, p.eval z ≠ 0) ∧
          ∀ f ∈ Y ⊓ A (i + 1) ⊔ cv X (D.U μ), aeval (X (D.t y)) p f ∈ Y ⊓ A i ⊔ cv X (D.U μ) :=
        fun e => ⟨1, by simp, fun f hf => by
          simpa using sup_le (a := Y ⊓ A (i + 1)) (fun f hf => md f hf.1 (e hf)) le_sup_right hf⟩
      rcases key ⟨i, hi⟩ with e | ⟨β, b1, b2, b3⟩
      · exact one (inf_le_right.trans e)
      by_cases z : β ∈ Z
      · exact one (b3.resolve_right fun e => sp ⟨⟨i, hi⟩, ⟨β, z, b1⟩, e⟩)
      · exact ⟨_, XC β z, sup_le (c := (Y ⊓ A i ⊔ cv X (D.U μ)).comap (aeval (X (D.t y)) _))
          (fun f hf => md _ (G2.aeval_mem (hY _ tP) _ f hf.1) (b2 f hf.2))
          fun f hf => Submodule.mem_sup_right (G2.aeval_mem tc _ f hf)⟩)
  exact ⟨p, p0, .inl fun f hf => by simpa [a0] using hp f (Submodule.mem_sup_left ⟨hf, by simp [aN]⟩)⟩
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {z : ℂ}
def S (κ x : ι → ℤ) : ℤ := ∑ a, ∑ b, if κ b < κ a then x a - x b else 0
theorem S_add (κ x y : ι → ℤ) : S κ (x + y) = S κ x + S κ y := by
  simp only [S, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
def ModulusExponentHom (κ : ι → ℤ) : (ι → ℤ) →+ ℤ := AddMonoidHom.mk' (S κ) (S_add κ)
theorem modulusExponent_eq_of_refines {κ κ' x : ι → ℤ} (h : ∀ a b, κ a < κ b → κ' a < κ' b) (c : ∀ a b, κ a = κ b → x a = x b) : S κ' x = S κ x :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rcases lt_trichotomy (κ b) (κ a) with e | e | e
    · simp [e, h _ _ e]
    · simp [c _ _ e]
    · simp [e.not_gt, (h _ _ e).not_gt]
theorem S_perm {ι' : Type} [Fintype ι'] [DecidableEq ι'] (s : ι' ≃ ι) (κ x : ι → ℤ) : S (κ ∘ s) (x ∘ s) = S κ x :=
  Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => rfl
theorem le_of_torus_mem_doubleCoset {k j : ℕ} (h : ν ∈ D.Λ) {a0} (h0 : ν a0 < 0) (hm : ∀ a, ν a0 ≤ ν a) {a b} (ha : a ∈ D.K) (hb : b ∈ D.K)
    (e : D.t (k • ν) = a * D.t (j • ν) * b) : k ≤ j := by
  let c : ι → ℤ := fun _ => -(j * ν a0)
  have e2 : tG v (c + k • ν) = D.φ a * tG v (c + j • ν) * D.φ b := by
    rw [tG_map_add, tG_map_add, ← D.φ_t (nsmul_mem h k), ← D.φ_t (nsmul_mem h j), e, map_mul, map_mul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, tG_commute_of_mem_levGL (mem_weightLeviGL.2 fun a b e => absurd rfl e)]
  have i : IsIntegralMatrix₃ v (tG v (c + j • ν)).val := fun a b => by
    rw [uniformizerTorus_val, diagonal_apply]; split_ifs
    · rw [norm_unif_zpow]
      exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by have := hm a; simp [c]; nlinarith [Int.natCast_nonneg j])
    · simp
  have := (((mem_integralGLSubgroup.1 ha).1.mul i).mul (mem_integralGLSubgroup.1 hb).1) a0 a0
  rw [← Units.val_mul, ← Units.val_mul, ← e2, uniformizerTorus_val, diagonal_apply_eq, norm_unif_zpow,
    zpow_le_one_iff_right₀ (one_lt_residueCard₇ v)] at this
  simp [c] at this
  exact_mod_cast (show (k : ℤ) ≤ j by nlinarith)
variable [MeasurableSpace G] [BorelSpace G]
theorem norm_sq_lt_of_QE_of_not_cen (μ0 : Measure G) [μ0.IsHaarMeasure] (hs : Smooth π) (hi : Irred π) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (pos : ∀ x, x ≠ 0 → 0 < (ip x x).re) (inv : ∀ g x y, ip (π g x) (π g y) = ip x y) {S : Set G}
    (hS : (D.G0 : Set G) ⊆ S) (sq : ∀ x, ∫⁻ g in S, ‖ip x (π g x)‖ₑ ^ 2 ∂μ0 < ⊤) (h : μ ∈ D.Λ) (nc : ¬ D.Cen μ) {c : NNReal}
    (hc : IsMod (D.U μ) (D.t μ) c) {lam : ℂ} (e : HasInvariantEigenfunctional π (D.U μ) (D.t μ) lam) : ‖lam‖ ^ 2 < c := not_le.1 fun le => by
  have := hi.1
  obtain ⟨m, hm, ev⟩ := e.eig D hs hi h
  obtain ⟨x, ex⟩ := ev.exists_hasEigenvector
  have xn : ip x.1 x.1 ≠ 0 := fun e => by simpa [e] using pos x.1 fun e => ex.2 (Subtype.ext e)
  have orth : ∀ y, ip x.1 (ej hs (D.J_cpt m) y) = ip x.1 y := fun y => by
    rw [← sub_eq_zero, ← map_sub]
    exact coinvariantsKer_le₂ (S := LinearMap.ker (ip x.1)) (fun a ha ξ => by
      rw [LinearMap.mem_ker, map_sub, ← inv a x ξ, x.2 a ha, sub_self]) (ej_sub_mem_cv _ _ y)
  have ha := D.avg_mem h
  obtain ⟨d, hd⟩ := D.cen_scalar hs hi _ ha (D.avg_cen μ)
  have d1 : ‖d‖ = 1 := by
    have := congrArg norm (inv (D.t (D.avg μ)) x.1 x.1)
    simp only [hd, LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, smul_eq_mul, norm_mul, RingHom.id_apply,
      Complex.norm_conj, ← mul_assoc] at this
    have := mul_right_cancel₀ (norm_ne_zero_iff.2 xn) (this.trans (one_mul _).symm)
    nlinarith [norm_nonneg d]
  let ν := NN ι • μ + -D.avg μ
  have hν : ν ∈ D.Λ := add_mem (nsmul_mem h _) (neg_mem ha)
  have gk : ∀ k : ℕ, D.t (k • ν) = D.t μ ^ (NN ι * k) * (D.t (D.avg μ) ^ k)⁻¹ := fun k => by
    rw [smul_add, D.t_add (nsmul_mem (nsmul_mem h _) _) (nsmul_mem (neg_mem ha) _), smul_smul, D.t_nsmul h,
      D.t_nsmul (neg_mem ha), D.t_neg ha, mul_comm k, inv_pow]
  have g1 : D.t ν ∈ D.G0 := by
    rw [mem_G0, D.t_add (nsmul_mem h _) (neg_mem ha), D.t_neg ha, hc_mul, hc_inv, D.hc_t ha, D.avg_of_cen (D.avg_cen μ),
      D.hc_t (nsmul_mem h _), add_neg_eq_zero]
    exact funext fun a => by simp [avg, Finset.mul_sum, mul_left_comm]
  obtain ⟨a0, -, m0⟩ := Finset.exists_min_image Finset.univ ν (by
    by_contra k; exact nc fun a => absurd ⟨a, Finset.mem_univ a⟩ k)
  have n0 : ν a0 < 0 := not_le.1 fun p => nc fun a b r => by
    have z : ∀ a, ν a = 0 := fun a => by
      have := congrFun ((D.hc_t hν).symm.trans g1) a
      simp only [avg, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, D.co_ne a, false_or] at this
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => p.trans (m0 _ (Finset.mem_univ _))).1 this ⟨a, D.r.refl a⟩
        (@Finset.mem_univ _ (_) _)
    have h1 := z a; have h2 := z b; have h3 := D.avg_cen μ a b r
    simp only [ν, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul] at h1 h2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NN_pos (ι := ι)).ne' : (NN ι : ℤ) ≠ 0) (by omega)
  let Ω := fun k : ℕ => (D.J m : Set G) * {D.t (k • ν)} * (D.J m : Set G)
  have mΩ : ∀ k, MeasurableSet (Ω k) := fun k => (D.J_open m).mul_left.measurableSet
  have g0 : ∀ k : ℕ, D.t (k • ν) ∈ D.G0 := fun k => D.t_nsmul hν k ▸ pow_mem g1 k
  have key : ∀ k : ℕ, ‖ip x.1 x.1‖ₑ ^ 2 * μ0 (D.J m) ≤ ∫⁻ g in Ω k, ‖ip x.1 (π g x.1)‖ₑ ^ 2 ∂μ0 := fun k => by
    set g := D.t (k • ν)
    have cm : ∀ y, Commute (D.t (D.avg μ) ^ k) y := fun y => Commute.pow_left (D.t_cen ha (D.avg_cen μ) y) k
    have v1 := D.vol_bd μ0 hm h hc (NN ι * k) (g := g) fun y => by
      simp only [g, gk, _root_.mul_inv_rev, inv_inv]; rw [(cm _).eq, mul_assoc _ _ y, (cm y).eq, ((cm _).inv_left.eq).symm]; group
    have c1 : ‖ip x.1 (π g x.1)‖ₑ = ‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ := by
      have e1 : ip x.1 (π (D.t μ ^ (NN ι * k)) x.1) = lam ^ (NN ι * k) * ip x.1 x.1 := by
        rw [← orth, ← D.t_nsmul h, ← Uop_val, D.Uop_pow hs hm h, ex.pow_apply]; simp
      have e2 : π (D.t μ ^ (NN ι * k)) x.1 = d ^ k • π g x.1 := by
        rw [← inv_mul_cancel_right (D.t μ ^ (NN ι * k)) (D.t (D.avg μ) ^ k), pi_mul, map_pow π (D.t (D.avg μ)), hd]
        simp [g, gk, _root_.smul_pow]
      rw [e2, map_smul, smul_eq_mul] at e1
      have := congrArg enorm e1
      rwa [enorm_mul, enorm_mul, enorm_pow, enorm_pow, ← ofReal_norm d, d1, ENNReal.ofReal_one, one_pow,
        one_mul] at this
    have c2 : ∀ y ∈ Ω k, ‖ip x.1 (π y x.1)‖ₑ ^ 2 = (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ 2 := by
      rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
      rw [← c1]; simp only [pi_mul _ b, pi_mul a, x.2 b hb]
      rw [← inv a x.1 (π g x.1), x.2 a ha]
    have c4 : (c : ℝ≥0∞) ≤ ‖lam‖ₑ ^ 2 := by rw [enorm_eq_nnnorm]; exact_mod_cast le
    rw [setLIntegral_congr_fun (mΩ k) c2, setLIntegral_const]
    calc _ ≤ ‖ip x.1 x.1‖ₑ ^ 2 * ((‖lam‖ₑ ^ 2) ^ (NN ι * k) * μ0 (Ω k)) := by gcongr; exact v1.trans (by gcongr)
      _ = _ := by ring
  have dj : Pairwise (Function.onFun Disjoint Ω) := fun j k ne => Set.disjoint_left.2 (by
    rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩ ⟨_, ⟨a', ha', _, rfl, rfl⟩, b', hb', e⟩
    simp only at e
    have m1 := D.J_le m ((D.J m).mul_mem ((D.J m).inv_mem ha') ha)
    have m2 := D.J_le m ((D.J m).mul_mem hb ((D.J m).inv_mem hb'))
    have e1 : D.t (k • ν) = a'⁻¹ * a * D.t (j • ν) * (b * b'⁻¹) := by
      rw [← inv_mul_cancel_left a' (D.t (k • ν)), ← mul_inv_cancel_right (a' * _) b', e]; group
    exact ne (le_antisymm (le_of_torus_mem_doubleCoset D hν n0 (fun a => m0 a (Finset.mem_univ _)) (inv_mem m1) (inv_mem m2) (by rw [e1]; group))
      (le_of_torus_mem_doubleCoset D hν n0 (fun a => m0 a (Finset.mem_univ _)) m1 m2 e1)))
  refine (sq x.1).not_ge (le_trans ?_ (lintegral_mono_set (s := ⋃ k, Ω k) (Set.iUnion_subset fun k => ?_)))
  · rw [lintegral_iUnion mΩ dj]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (mul_ne_zero (by simpa using xn)
      ((D.J_open m).measure_pos μ0 ⟨1, one_mem _⟩).ne')).ge.trans (ENNReal.tsum_le_tsum key)
  · rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
    exact hS (mul_mem (mul_mem (D.K_le_G0 (D.J_le m ha)) (g0 k)) (D.K_le_G0 (D.J_le m hb)))
theorem vol_up (μ0 : Measure G) [μ0.IsHaarMeasure] (hm : 0 < m) (h : μ ∈ D.Λ) {c : NNReal}
    (hc : IsMod (D.U μ) (D.t μ) c) : c * μ0 ((D.J m : Set G) * {D.t μ} * (D.J m : Set G)) ≤ μ0 (D.J m) := by
  obtain ⟨ν, hν, e⟩ := hc
  set g := D.t μ
  let B : Subgroup (D.U μ) := ((D.J m).comap (MulAut.conj g⁻¹).toMonoidHom).comap (D.U μ).subtype
  have hB : ∀ x, x ∈ B ↔ g⁻¹ * x.1 * g ∈ D.J m := fun x => by simp [B, Subgroup.mem_subgroupOf]
  have ho : IsOpen (B : Set (D.U μ)) := by
    rw [show (B : Set (D.U μ)) = (fun x => g⁻¹ * x.1 * g) ⁻¹' D.J m from Set.ext hB]
    exact (D.J_open m).preimage (by fun_prop)
  have le : ∀ x ∈ D.U μ, g⁻¹ * x * g ∈ D.J m → x ∈ D.J m := fun x hx hj => by
    have h2 := D.L_le μ (D.t_L h μ)
    simpa [mul_assoc, g] using D.conj_P hm h (mul_mem (mul_mem (inv_mem h2) (D.U_le μ hx)) h2) hj
  have cp : IsCompact {x : D.U μ | x.1 ∈ D.J m} := (D.U_closed μ).isClosedEmbedding_subtypeVal.isCompact_preimage (D.J_cpt m)
  obtain ⟨T, h1, h2, h3⟩ := exists_coset_reps ho cp fun b hb j hj => mul_mem hb (le _ j.2 ((hB j).1 hj))
  have a1 : T.card * (c * ν {x | x.1 ∈ D.J m}) ≤ ν {x | x.1 ∈ D.J m} := by
    refine le_trans (le_of_eq ?_) (measure_mono (s := ⋃ s ∈ T, (fun x => s⁻¹ * x) ⁻¹' B) fun x hx => ?_)
    · rw [measure_biUnion_finset]
      · simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul]
        rw [show (B : Set (D.U μ)) = {x | g⁻¹ * x.1 * g ∈ (D.J m : Set G)} from Set.ext hB, e _ (D.J_open m).measurableSet]; rfl
      · intro s hs s' hs' ne
        refine Set.disjoint_left.2 fun x a b => ne (h3 s hs s' hs' ?_)
        simpa [mul_assoc] using B.mul_mem a (B.inv_mem b)
      · exact fun _ _ => (ho.preimage (by fun_prop)).measurableSet
    · obtain ⟨s, a, b⟩ := Set.mem_iUnion₂.1 hx
      simpa using (D.J m).mul_mem (h1 s a) (le _ (s⁻¹ * x).2 ((hB _).1 b))
  have a2 : μ0 ((D.J m : Set G) * {g} * (D.J m : Set G)) ≤ T.card * μ0 (D.J m) := by
    refine (measure_mono (t := ⋃ s ∈ T, (fun x => (s.1 * g)⁻¹ * x) ⁻¹' D.J m) ?_).trans
      ((measure_biUnion_finset_le _ _).trans_eq (by simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul]))
    rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
    obtain ⟨u, hu, p, hp, rfl⟩ := D.iwahori hm h ha
    obtain ⟨s, a, hs⟩ := h2 ⟨u, hu.1⟩ hu.2
    have := D.conj_P hm (neg_mem h) hp.1 hp.2
    rw [D.t_neg h, inv_inv] at this
    refine Set.mem_iUnion₂.2 ⟨s, a, ?_⟩
    simpa [mul_assoc, g] using (D.J m).mul_mem ((D.J m).mul_mem ((hB _).1 hs) this) hb
  have n0 : ν {x | x.1 ∈ D.J m} ≠ 0 :=
    (((D.J_open m).preimage continuous_subtype_val).measure_pos ν ⟨1, (D.J m).one_mem⟩).ne'
  have a3 : (T.card * c : ENNReal) ≤ 1 := by
    rw [← mul_assoc] at a1
    exact (ENNReal.mul_le_mul_iff_left n0 cp.measure_lt_top.ne).1 (by rwa [one_mul])
  calc _ ≤ c * (T.card * μ0 (D.J m)) := by gcongr
    _ = T.card * c * μ0 (D.J m) := by ring
    _ ≤ 1 * _ := by gcongr
    _ = _ := one_mul _
theorem leviRootSum_zero_eq_rootSum {n : ℕ} (κ x : Fin n → ℤ) : SS' 0 κ 0 x = S κ x := by simp [SS', S]
theorem exists_isModulus_unipotent_torus {n : ℕ} (κ x : Fin n → ℤ) : ∃ c : ℝ≥0, (c : ℝ) = qv v ^ (-(S κ x : ℝ)) ∧
    IsMod ((glD v (Fin n)).U κ) ((glD v _).t x) c := by
  obtain ⟨c, a, b⟩ := (gt_gl (v := v)).mod_t κ 0 x
  rw [show (glD v _).U κ ⊓ (glD v _).P 0 = (glD v _).U κ from inf_eq_left.2 fun x _ a b e => by simp at e] at b
  have := locallyCompactSpace_closed_subgroup ((glD v _).U_closed κ)
  refine ⟨c, leviRootSum_zero_eq_rootSum κ x ▸ a, haarAny _, inferInstance, fun s hs => ?_⟩
  have := congrArg (· s) b
  have m : Measurable fun y => ((glD v (Fin n)).t x)⁻¹ * y * (glD v _).t x := by fun_prop
  simp only [hm] at this
  rwa [Measure.map_apply m hs, Measure.smul_apply, Measure.map_apply measurable_subtype_coe (m hs),
    Measure.map_apply measurable_subtype_coe hs] at this
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD
theorem tsum_pow_norm_sq_ne_top_of_spectrum {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) {c : ℝ≥0} (c0 : 0 < c)
    (h : ∀ z ∈ spectrum ℂ a, ‖z‖ ^ 2 < c) : ∑' k : ℕ, ‖a ^ k‖ₑ ^ 2 * ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k ≠ ⊤ := by
  have hs : spectralRadius ℂ a < (NNReal.sqrt c : ℝ≥0) := by
    rcases subsingleton_or_nontrivial A with _ | _
    · simpa [spectrum.SpectralRadius.of_subsingleton] using c0
    · exact spectrum.spectralRadius_lt_of_forall_lt a fun z hz => NNReal.coe_lt_coe.1 (by simpa using Real.lt_sqrt_of_sq_lt (h z hz))
  obtain ⟨r, r1, r2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have r3 : r ^ 2 * c⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one c0]; exact_mod_cast (Real.lt_sqrt r.2).1 (by simpa using NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 r2))
  have : Summable fun k : ℕ => ‖a ^ k‖₊ ^ 2 * c⁻¹ ^ k := by
    rw [← NNReal.summable_coe]
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (r := (r ^ 2 * c⁻¹ : ℝ≥0)) (by positivity)
      (by exact_mod_cast r3)) ?_
    filter_upwards [(spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const r1,
      eventually_gt_atTop 0] with k hk k0
    have k1 : (0 : ℝ) < k := by exact_mod_cast k0
    have := ENNReal.rpow_lt_rpow hk k1
    rw [← ENNReal.rpow_mul, one_div_mul_cancel k1.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at this
    have : ‖a ^ k‖₊ ≤ r ^ k := by exact_mod_cast this.le
    rw [Real.norm_of_nonneg (by positivity)]
    norm_cast
    rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]; gcongr
  simpa only [enorm_eq_nnnorm, ENNReal.coe_mul, ENNReal.coe_pow] using ENNReal.tsum_coe_ne_top_iff_summable.2 this
theorem tsum_pi {κ : Type} [Fintype κ] (f : κ → ℕ → ℝ≥0∞) : ∑' k : κ → ℕ, ∏ c, f c (k c) ≤ ∏ c, ∑' j, f c j := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (Finset.sum_le_sum_of_subset (t := Fintype.piFinset fun c => s.image (· c)) fun k hk =>
    Fintype.mem_piFinset.2 fun c => Finset.mem_image_of_mem _ hk).trans ?_
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod' fun c _ => ENNReal.sum_le_tsum _
theorem exists_psi (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (l : E →ₗ[ℂ] ℂ) (y : E) :
    ∃ (N : Module.End ℂ E → ℝ≥0∞) (C : ℝ≥0), N 1 ≤ 1 ∧ (∀ a b, N (a * b) ≤ N a * N b) ∧ (∀ a, ‖l (a y)‖ₑ ≤ C * N a) ∧
      ∀ a (c : ℝ≥0), 0 < c → (∀ z, a.HasEigenvalue z → ‖z‖ ^ 2 < c) →
        ∑' k : ℕ, N (a ^ k) ^ 2 * ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k ≠ ⊤ := by
  obtain ⟨d, ⟨e⟩⟩ : ∃ d, Nonempty (E ≃ₗ[ℂ] (Fin d → ℂ)) := ⟨_, ⟨(Module.finBasis ℂ E).equivFun⟩⟩
  let Ψ := (e.conjAlgEquiv ℂ).trans (Module.End.toContinuousLinearMap _)
  let L := LinearMap.toContinuousLinearMap (l ∘ₗ e.symm.toLinearMap)
  refine ⟨fun a => ‖Ψ a‖ₑ, ‖L‖₊ * ‖e y‖₊, ?_, fun a b => ?_, fun a => ?_, fun a c c0 h => ?_⟩
  · simpa [enorm_eq_nnnorm] using (show ‖(1 : _ →L[ℂ] _)‖₊ ≤ 1 from ContinuousLinearMap.norm_id_le)
  · simp only [map_mul, enorm_eq_nnnorm]; exact_mod_cast nnnorm_mul_le _ _
  · rw [show l (a y) = L (Ψ a (e y)) from congrArg l ((e.symm_apply_apply _).symm.trans (congrArg e.symm
      (congrArg (fun w => e (a w)) (e.symm_apply_apply y).symm))), ENNReal.coe_mul, mul_assoc, mul_comm (‖e y‖₊ : ℝ≥0∞)]
    exact (L.le_opENorm _).trans (by gcongr; exacts [le_rfl, ContinuousLinearMap.le_opENorm _ _])
  · simp only [map_pow]
    exact tsum_pow_norm_sq_ne_top_of_spectrum _ c0 fun z hz => h z (by rwa [AlgEquiv.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin n) (Fv F v)) V}
abbrev NonMaximalIndex (n : ℕ) := {c : Fin n // ∃ b, c < b}
def ε (c : NonMaximalIndex n) : Fin n → ℤ := fun a => if a ≤ c.1 then 1 else 0
theorem ε_anti (c : NonMaximalIndex n) : Antitone (ε c) := fun a b h => by
  unfold ε; split_ifs with p q q
  exacts [le_rfl, absurd (h.trans p) q, zero_le_one, le_rfl]
theorem cone (N : ℕ) (m : ℤ) : ∀ μ : Fin n → ℤ, Antitone μ → (∀ a, m ≤ μ a) → (∃ a, μ a = m) → ∑ a, (μ a - m) = N →
    ∃ k : NonMaximalIndex n → ℕ, μ = ∑ c, k c • ε c + fun _ => m := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro μ h1 h2 ⟨b, h3⟩ h4
  by_cases T : (Finset.univ.filter fun a => m < μ a).Nonempty
  · obtain ⟨c, c1, c2⟩ := Finset.exists_max_image _ id T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at c1 c2
    have cb : c < b := not_le.1 fun e => by have := h1 e; omega
    have k : ∀ a, a ≤ c ↔ m < μ a := fun a => ⟨fun e => c1.trans_le (h1 e), c2 a⟩
    let c' : NonMaximalIndex n := ⟨c, b, cb⟩
    have p : 0 < ∑ a, ε c' a := Finset.sum_pos' (fun a _ => by unfold ε; split_ifs <;> simp) ⟨c, by simp, by simp [ε, c']⟩
    have nn : ∀ a, m ≤ (μ - ε c') a := fun a => by have := h2 a; simp only [ε, c', k, Pi.sub_apply]; split_ifs <;> omega
    have s : ∑ a, ((μ - ε c') a - m) = N - ∑ a, ε c' a := by
      rw [← h4, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by simp; ring
    have s0 : 0 ≤ ∑ a, ((μ - ε c') a - m) := Finset.sum_nonneg fun a _ => sub_nonneg.2 (nn a)
    obtain ⟨j, e⟩ := ih (∑ a, ((μ - ε c') a - m)).toNat (by omega) (μ - ε c') (fun a a' e => by
      have := h1 e; have := h2 a; have := h2 a'
      simp only [ε, c', k, Pi.sub_apply]; split_ifs <;> omega) nn ⟨b, by simp [ε, c', cb.not_ge, h3]⟩ (by omega)
    refine ⟨j + Pi.single c' 1, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_right_comm, ← e, sub_add_cancel]
  · exact ⟨0, funext fun a => by
      have : ¬ m < μ a := fun e => T ⟨a, by simpa using e⟩
      have := h2 a; simp; omega⟩
def G1 (v : Pl F) (n : ℕ) : Subgroup (GL (Fin n) (Fv F v)) :=
  ((normHom.toMonoidHom.comp detMonoidHom).comp (Units.coeHom _)).ker
theorem mem_normDetOne_iff {g} : g ∈ G1 v n ↔ ‖g.val.det‖ = 1 := Iff.rfl
theorem G1_open : IsOpen (G1 v n : Set (GL (Fin n) (Fv F v))) :=
  Subgroup.isOpen_mono (H₁ := IntegralGLSubgroup v _) (fun _ h => (mem_integralGL_iff_norm_det.1 h).2) integralGLSubgroup_open
theorem norm_det_torusElement₂ {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) : ‖(tG v μ).val.det‖ = qv v ^ (-∑ a, μ a) := by
  rw [uniformizerTorus_val, det_diagonal, norm_prod, ← Finset.sum_neg_distrib]
  simp only [norm_unif_zpow]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (residueCard_pos₃ v).ne']
theorem gl_t {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) : (glD v ι).t μ = tG v μ := (glD v ι).φ_t trivial
theorem coef_cont {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {π : Representation ℂ G V}
    (hs : Smooth π) (l : V → ℂ) (y) : Continuous fun g => l (π g y) := continuous_iff_continuousAt.2 fun g => by
  refine (continuousAt_const (y := l (π g y))).congr (EventuallyEq.symm ?_)
  have : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := (continuous_const_mul _).tendsto' _ _ (by simp)
  filter_upwards [this.eventually (smooth_iff.1 hs y)] with h e
  rw [← mul_inv_cancel_left g h, pi_mul, e]
def Neg (π : Representation ℂ (GL (Fin n) (Fv F v)) V) : Prop := ∀ c : NonMaximalIndex n, ∀ z,
  HasInvariantEigenfunctional π (unipotentRadicalGL (ε c) _) (tG v (ε c)) z → ‖z‖ ^ 2 < qv v ^ (-(S (ε c) (ε c) : ℝ))
theorem lintegral_matrixCoefficient_sq_lt_top (μ0 : Measure (GL (Fin n) (Fv F v))) [μ0.IsHaarMeasure] (hs : Smooth π) (hi : Irred π) (hu : (glD v _).HasUnitaryCentralScalars π)
    (H : Neg π) {m : ℕ} (hm : 0 < m) (l : V →ₗ[ℂ] ℂ) (hl : ∀ j ∈ (glD v _).J m, ∀ y, l (π j y) = l y)
    {y} (hy : y ∈ fx π ((glD v _).J m)) (M : (NonMaximalIndex n → ℕ) → ℤ) : ∑' k : NonMaximalIndex n → ℕ, ∫⁻ g in ((glD v (Fin n)).J m : Set (GL (Fin n) (Fv F v))) *
      {(glD v _).t (∑ c, k c • ε c + fun _ => M k)} * ((glD v (Fin n)).J m : Set (GL (Fin n) (Fv F v))), ‖l (π g y)‖ₑ ^ 2 ∂μ0 < ⊤ := by
  classical
  set D := glD v (Fin n)
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  obtain ⟨N, C, N1, N2, N3, N4⟩ := exists_psi _ (l ∘ₗ (fx π (D.J m)).subtype) ⟨y, hy⟩
  let ρ : Fin n → ℤ := fun a => -a
  have ref : ∀ μ : Fin n → ℤ, Antitone μ → ∀ a b, μ a < μ b → ρ a < ρ b := fun μ h a b e => by
    have : b < a := not_le.1 fun e' => (h e').not_gt e
    simpa [ρ] using this
  have an : ∀ (k : NonMaximalIndex n → ℕ) (s : Finset (NonMaximalIndex n)), Antitone (∑ c ∈ s, k c • ε c) := fun k s a b h => by
    simp only [Finset.sum_apply]; exact Finset.sum_le_sum fun c _ => nsmul_le_nsmul_right (ε_anti c h) _
  have bd : ∀ (k : NonMaximalIndex n → ℕ) (s : Finset (NonMaximalIndex n)), N (D.Uop hs m (∑ c ∈ s, k c • ε c)) ≤
      ∏ c ∈ s, N (D.Uop hs m (ε c) ^ k c) := fun k s => by
    induction s using Finset.induction_on with
    | empty => simpa [D.Uop_zero] using N1
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.prod_insert hc, D.Uop_add hs hm trivial trivial (κ := ρ) trivial
        (fun p hp a b e => hp a b (neg_lt_neg (ref _ (an k s) _ _ (neg_lt_neg_iff.1 e))))
        (fun p hp a b e => D.U_le _ hp a b (ref _ (by simpa using an k {c}) _ _ e)), D.Uop_pow hs hm trivial]
      exact (N2 _ _).trans (by gcongr)
  choose c hc mc using fun μ => exists_isModulus_unipotent_torus (v := v) (n := n) μ μ
  have c0 : ∀ μ, 0 < c μ := fun μ => by rw [← NNReal.coe_pos, hc]; exact Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun k => (C ^ 2 * μ0 (D.J m)) *
    ∏ a, N (D.Uop hs m (ε a) ^ k a) ^ 2 * (((c (ε a))⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k a) fun k => ?_) ?_
  · set w := ∑ c, k c • ε c
    set μ := w + fun _ => M k
    obtain ⟨d, d1, hd⟩ := hu (fun _ => M k) trivial fun _ _ _ => rfl
    have c1 : ‖l (π (D.t μ) y)‖ₑ ≤ C * N (D.Uop hs m w) := by
      have := map_eq_zero_of_mem_coinvariantKernel hl (ej_sub_mem_cv hs (D.J_cpt m) (π (D.t w) y))
      rw [map_sub, sub_eq_zero] at this
      rw [D.t_add trivial trivial, pi_mul, hd, LinearMap.smul_apply, map_smul, map_smul, enorm_smul, ← ofReal_norm d, d1,
        ENNReal.ofReal_one, one_mul, Module.End.one_apply, ← this]
      exact N3 (D.Uop hs m w)
    have c2 : (c μ)⁻¹ = ∏ a, (c (ε a))⁻¹ ^ k a := NNReal.eq (by
      have e1 : S μ μ = ∑ a, k a * S (ε a) (ε a) := by
        rw [← modulusExponent_eq_of_refines (ref μ fun a b h => add_le_add_left (an k _ h) _) fun _ _ => id, S_add, show S ρ (fun _ => M k) = 0 by simp [S],
          add_zero]
        refine (map_sum (ModulusExponentHom ρ) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [map_nsmul, nsmul_eq_mul, ← modulusExponent_eq_of_refines (ref _ (ε_anti a)) fun _ _ => id]; rfl
      simp only [NNReal.coe_prod, NNReal.coe_pow, NNReal.coe_inv, hc, e1, ← Real.rpow_neg (residueCard_pos₃ v).le, neg_neg,
        ← Real.rpow_mul_natCast (residueCard_pos₃ v).le]
      rw [← Real.rpow_sum_of_pos (residueCard_pos₃ v)]; push_cast; simp only [mul_comm])
    have c3 : μ0 ((D.J m : Set _) * {D.t μ} * (D.J m : Set _)) ≤ ((c μ)⁻¹ : ℝ≥0) * μ0 (D.J m) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (vol_up D μ0 hm trivial (mc μ)) _)
      rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (c0 μ).ne']; simp
    rw [setLIntegral_congr_fun (D.J_open m).mul_left.measurableSet (g := fun _ => ‖l (π (D.t μ) y)‖ₑ ^ 2) (by
      rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
      simp only [pi_mul, hy b hb, hl a ha]), setLIntegral_const, Finset.prod_mul_distrib, Finset.prod_pow]
    calc _ ≤ (C * ∏ c, N (D.Uop hs m (ε c) ^ k c)) ^ 2 * (((c μ)⁻¹ : ℝ≥0) * μ0 (D.J m)) :=
        mul_le_mul' (pow_le_pow_left' (c1.trans (mul_le_mul_right (bd k _) _)) 2) c3
      _ = _ := by rw [c2]; push_cast; ring
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) (D.J_cpt m).measure_lt_top) ((tsum_pi fun a j =>
    N (D.Uop hs m (ε a) ^ j) ^ 2 * (((c (ε a))⁻¹ : ℝ≥0) : ℝ≥0∞) ^ j).trans_lt (ENNReal.prod_lt_top fun a _ => Ne.lt_top ?_))
  refine N4 _ _ (c0 _) fun z hz => ?_
  by_cases z0 : z = 0
  · simpa [z0] using c0 (ε a)
  rw [hc]
  exact H a z (gl_t (v := v) (ε a) ▸ (ex_of_eig D hs hm trivial z0 hz).qe D hs hi trivial trivial fun _ _ r => r.2)
theorem est (μ0 : Measure (GL (Fin n) (Fv F v))) [μ0.IsHaarMeasure] (n0 : 0 < n) (hs : Smooth π) (hi : Irred π)
    (hu : (glD v _).HasUnitaryCentralScalars π) (H : Neg π) {m : ℕ} (l : V →ₗ[ℂ] ℂ) (hl : ∀ j ∈ (glD v _).J m, ∀ y, l (π j y) = l y) (y) :
    ∫⁻ g in G1 v n, ‖l (π g y)‖ₑ ^ 2 ∂μ0 < ⊤ := by
  classical
  set D := glD v (Fin n)
  obtain ⟨m', hm', hy⟩ := D.exists_mem_fixedVectors_congruence hs y
  replace hl : ∀ j ∈ D.J (m + m'), ∀ y, l (π j y) = l y := fun j hj => hl j (D.J_anti (by omega) hj)
  replace hy := D.fixedVectors_congruence_mono (m' := m + m') (by omega) hy
  have hm : 0 < m + m' := by omega
  generalize m + m' = m at *
  obtain ⟨T, h1, h2⟩ := cover_cosets (D.J_open m) D.K_cpt
  let M : (NonMaximalIndex n → ℕ) → ℤ := fun k => -(∑ a, (∑ c, k c • ε c) a) / n
  let Y := ⋃ k, (D.J m : Set (GL (Fin n) (Fv F v))) * {D.t (∑ c, k c • ε c + fun _ => M k)} * (D.J m : Set _)
  have mY : MeasurableSet Y := (isOpen_iUnion fun k => (D.J_open m).mul_left).measurableSet
  let Φ := fun a b => Y.indicator fun g => ‖l (π a (π g (π b⁻¹ y)))‖ₑ ^ 2
  have mΦ : ∀ a b, Measurable (Φ a b) := fun a b =>
    ((coef_cont hs (fun w => l (π a w)) _).enorm.measurable.pow_const 2).indicator mY
  rw [← lintegral_indicator G1_open.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono (g := fun g => ∑ a ∈ T, ∑ b ∈ T, Φ a b (a⁻¹ * g * b)) fun g =>
    Set.indicator_le' (g := fun g => ∑ a ∈ T, ∑ b ∈ T, Φ a b (a⁻¹ * g * b)) (fun g hg => ?_) (fun _ _ => zero_le) g) ?_
  · obtain ⟨k, hk, μ, -, k', hk', rfl⟩ := D.cartan g
    let s := Tuple.sort (-μ)
    have an : Antitone (μ ∘ s) := fun a b e => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ) e)
    have e : D.t μ = permGL _ s * D.t (μ ∘ s) * (permGL _ s)⁻¹ := Units.ext (Matrix.ext fun a b => by
      obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
      rw [perm_conj_apply₂, gl_t, gl_t]; simp [uniformizerTorus_val, diagonal_apply])
    obtain ⟨a, ha, ha'⟩ := h2 _ (mul_mem hk (permGL_mem s))
    obtain ⟨b, hb, hb'⟩ := h2 _ (mul_mem (inv_mem hk') (permGL_mem s))
    obtain ⟨a0, -, m0⟩ := Finset.exists_min_image Finset.univ (μ ∘ s) ⟨⟨0, n0⟩, by simp⟩
    replace m0 := fun a => m0 a (Finset.mem_univ _)
    obtain ⟨j, hj⟩ := cone (∑ a, ((μ ∘ s) a - (μ ∘ s) a0)).toNat _ _ an m0 ⟨a0, rfl⟩
      (Int.toNat_of_nonneg (Finset.sum_nonneg fun a _ => sub_nonneg.2 (m0 a))).symm
    have z : ∑ a, (μ ∘ s) a = 0 := by
      have := (G1 v n).mul_mem ((G1 v n).mul_mem ((G1 v n).inv_mem (mem_integralGL_iff_norm_det.1 hk).2) hg) ((G1 v n).inv_mem (mem_integralGL_iff_norm_det.1 hk').2)
      rw [mul_assoc k, inv_mul_cancel_left, mul_inv_cancel_right, mem_normDetOne_iff, gl_t, norm_det_torusElement₂] at this
      exact (Equiv.sum_comp s μ).trans (q_inj (v := v) (b := 0) (by simpa using this))
    have hM : M j = (μ ∘ s) a0 := by
      rw [hj] at z
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at z
      exact Int.ediv_eq_of_eq_mul_right (by omega) (by simp only [nsmul_eq_mul]; linarith)
    refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (f := fun b => Φ a b (a⁻¹ * (k * D.t μ * k') * b))
      (fun _ _ => zero_le) hb).trans (Finset.single_le_sum (f := fun a => ∑ b ∈ T, Φ a b (a⁻¹ * (k * D.t μ * k') * b))
      (fun _ _ => zero_le) ha))
    simp only [Φ]
    have mem : a⁻¹ * (k * D.t μ * k') * b ∈ Y := Set.mem_iUnion.2 ⟨j, _, ⟨_, ha', _, rfl, rfl⟩, _, (D.J m).inv_mem hb', by
      simp only [hM, ← hj, e]; group⟩
    rw [Set.indicator_of_mem mem]
    simp only [← pi_mul]; congr 5; group
  have m2 : ∀ a b, Measurable fun g => Φ a b (a⁻¹ * g * b) := fun a b => (mΦ a b).comp (by fun_prop)
  rw [lintegral_finsetSum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => m2 a b]
  refine ENNReal.sum_lt_top.2 fun a ha => ?_
  rw [lintegral_finsetSum _ fun b _ => m2 a b]
  refine ENNReal.sum_lt_top.2 fun b hb => ?_
  rw [lintegral_mul_left_eq_self (fun g => Φ a b (g * b)), lintegral_mul_right_eq_self (Φ a b), lintegral_indicator mY]
  refine (lintegral_iUnion_le _ _).trans_lt (lintegral_matrixCoefficient_sq_lt_top μ0 hs hi hu H hm (l ∘ₗ π a) (fun j hj y => ?_)
    (D.compact_apply_mem_fixed (inv_mem (h1 b hb)) hy) M)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hl _ (D.J_conj (h1 a ha) hj) (π a y), ← pi_mul, ← pi_mul]; simp
end LocalHarmonicAnalysis.SquareIntegrableExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' κ : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {σ : Representation ℂ M W}
theorem preservesBlocks_of_imp (h : ∀ a b, lam (s a) = lam (s b) → lam a = lam b) : Gd lam lam s := fun a b => ⟨h a b, fun e => by
  have : ∀ k : ℕ, ∀ a b, lam ((s ^ k) a) = lam ((s ^ k) b) → lam a = lam b := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro a b e; exact h a b (ih _ _ (by simpa [pow_succ] using e))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos s).ne'
  refine this k _ _ ?_
  have e' : ∀ x, (s ^ k) (s x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, ← Nat.succ_eq_add_one, ← hk, pow_orderOf_eq_one]; rfl
  rwa [e', e']⟩
theorem exists_fac' {X : Type} [AddCommGroup X] [Module ℂ X] (A : Submodule ℂ V) (f : V →ₗ[ℂ] W) (g : V →ₗ[ℂ] X)
    (h : ∀ x ∈ A, f x = 0 → g x = 0) : ∃ s : W →ₗ[ℂ] X, ∀ x ∈ A, s (f x) = g x :=
  (exists_fac (f ∘ₗ A.subtype) (g ∘ₗ A.subtype) fun x hx => h x.1 x.2 hx).imp fun _ e x hx => e ⟨x, hx⟩
def jm (U : Subgroup G) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) : V ⧸ cv π U →ₗ[ℂ] W ⧸ cv τ U :=
  Submodule.mapQ _ _ T fun _ => e.cv U
theorem jm_quotient_mk (U : Subgroup G) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (x) :
    jm U e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := rfl
theorem IsLeviIdentification.jacquetMap_equivariant (L : IsLeviIdentification D DM j ν lam μ) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) : EqOn (L.normalisedJacquetModule π) (L.normalisedJacquetModule τ) ⊤ (jm _ e) := by
  intro m x _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [L.nJ_quotient_mk, map_smul, jm_quotient_mk, jm_quotient_mk, L.nJ_quotient_mk, e _ _ trivial]
theorem SubQ.comp {H : Type} [Group H] (s : SubQ π τ) (e : H →* G) : SubQ (π.comp e : Representation ℂ H V) (τ.comp e) :=
  let ⟨A, T, a, b, c⟩ := s; ⟨A, T, fun g => a (e g), b, fun g => c (e g)⟩
theorem SubQ.tw (s : SubQ π τ) (χ : G →* ℂˣ) : SubQ (tw π χ) (tw τ χ) :=
  let ⟨A, T, a, b, c⟩ := s; ⟨A, T, inv_tw.2 a, b, fun g x hx => by simp [c g x hx]⟩
theorem IsLeviIdentification.subquotient_normalizedJacquet (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) (s : SubQ π τ) : SubQ (L.normalisedJacquetModule π) (L.normalisedJacquetModule τ) :=
  ((D.subquotient_jacquetModule hs (L.gt.all μ) s).comp L.eM).tw _
theorem irr_comp {H : Type} [Group H] {e : H →* G} (he : Function.Surjective e) :
    Irred (π.comp e : Representation ℂ H V) ↔ Irred π :=
  and_congr_right fun _ => forall_congr' fun A => imp_congr_left
    ⟨fun h g => by obtain ⟨x, rfl⟩ := he g; exact h x, fun h x => h (e x)⟩
theorem IsLeviIdentification.fg_nJ_of_fg (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) (hf : IsFinitelyGeneratedRep π) : IsFinitelyGeneratedRep (L.normalisedJacquetModule π) := by
  obtain ⟨S, hS⟩ := D.jac_fg (L.gt.all μ) hs hf
  refine ⟨S, top_le_iff.1 (hS.ge.trans (gen_le (fun g => ?_) fun x hx => mem_gen' hx))⟩
  obtain ⟨m, rfl⟩ := L.eM_surj g
  exact inv_tw.1 (gen_inv (π := L.normalisedJacquetModule π) S) m
theorem cuspidal_comp_weylConjugation (h : IsLeviSubgroupDatum DM lam) (h' : IsLeviSubgroupDatum DM' lam') (g : Gd lam lam' s) (hc : DM.Cusp σ) :
    DM'.Cusp (σ.comp (cw h h' g)) := fun κ _ c => by
  obtain ⟨κ, rfl⟩ : ∃ y, κ = y ∘ s := ⟨κ ∘ s.symm, by ext; simp⟩
  refine top_le_iff.1 ((hc κ (h.all _) (mt (cen_comp_iff h h' g).2 c)).ge.trans (coinvariantsKer_le₂ fun a ha x => ?_))
  obtain ⟨a, rfl⟩ := cw_surjective h h' g a
  exact action_sub_mem_coinvariantsKer (π := σ.comp (cw h h' g)) ((cw_mem_U_iff h h' g).1 ha) x
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
abbrev IsLeviIdentification.X (L : IsLeviIdentification D DM j ν lam μ) (σ : Representation ℂ M W) := leviInducedRepresentation j (D.U μ) (nS DM ν μ σ)
theorem equivariant_normalizedTwist {W' : Type} [AddCommGroup W'] [Module ℂ W'] {σ' : Representation ℂ M W'} {a : W →ₗ[ℂ] W'}
    (ha : EqOn σ σ' ⊤ a) : EqOn (nS DM ν μ σ) (nS DM ν μ σ') ⊤ a := fun m x _ => by simp [ha m x trivial]
abbrev IsLeviIdentification.cm (L : IsLeviIdentification D DM j ν lam μ) (μ') {a : W →ₗ[ℂ] W} (ha : EqOn σ σ ⊤ a) :=
  jm (D.U μ') (cmp_eq (j := j) (D.U μ) (equivariant_normalizedTwist (DM := DM) (ν := ν) (μ := μ) ha))
theorem IsLeviIdentification.exists_jacquet_filtration_leviInduced (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (hs : Smooth σ) (hc : DM.Cusp σ) : ∃ (N : ℕ)
    (A : ℕ → Submodule ℂ (_ ⧸ cv (L.X σ) (D.U μ'))) (s : Fin N → Equiv.Perm (Fin n)), A 0 = ⊥ ∧ A N = ⊤ ∧
    (∀ i : Fin N, A i ≤ A (i + 1)) ∧ ∃ hA : ∀ i, Inv (L'.normalisedJacquetModule (L.X σ)) (A i),
    (∀ i a (ha : EqOn σ σ ⊤ a), ∀ f ∈ A i, L.cm μ' ha f ∈ A i) ∧ (∀ i a, ν (s i a) = ν a) ∧
    (∀ i k, (∀ a, μ (s i a) = μ (s k a)) → i = k) ∧ (∃ i, s i = 1) ∧
    ∀ i : Fin N, (¬ Gd lam lam' (s i) ∧ (A (i + 1) ≤ A i ∨ (lam ≠ lam' ∧ ∃ κ, ¬ DM'.Cen κ ∧ ∀ x : A (i + 1),
      (∀ m, sub _ _ (hA _) m x ∈ cv (sub _ _ (hA (i + 1))) (DM'.U κ)) → x.1 ∈ A i))) ∨
      ∃ (g : Gd lam lam' (s i)) (S : _ →ₗ[ℂ] W), EqOn (L'.normalisedJacquetModule (L.X σ)) (σ.comp (cw L.gm L'.gm g)) (A (i + 1)) S ∧
        (∀ x ∈ A (i + 1), S x = 0 ↔ x ∈ A i) ∧ (∀ a (ha : EqOn σ σ ⊤ a), ∀ x ∈ A (i + 1), S (L.cm μ' ha x) = a (S x)) ∧
        ((D.U μ' ≤ D.P (μ ∘ s i) ∨ D.U μ' = D.U (-(μ ∘ s i))) → Nontrivial W → ∃ x ∈ A (i + 1), S x ≠ 0) := by
  obtain ⟨N, A, s, a0, aN, mono, st, cm, h1, h2, h3, H⟩ := L.filt (smooth_nS (ν := ν) (μ := μ) hs)
    (DM.cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) hc) μ'
  set Q := (cv (L.X σ) (D.U μ')).mkQ
  have mem : ∀ i f, Q f ∈ (A i).map Q ↔ f ∈ A i ⊔ cv (L.X σ) (D.U μ') := fun i f => by
    rw [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm]
  have hA : ∀ i, Inv (L'.normalisedJacquetModule (L.X σ)) ((A i).map Q) := by
    rintro i m _ ⟨f, hf, rfl⟩
    exact Submodule.smul_mem _ _ ⟨_, st i _ (D.L_le _ (L'.mem m)) f hf, rfl⟩
  refine ⟨N, fun i => (A i).map Q, s, by simp [a0], by simp [aN, Q], fun i => Submodule.map_mono (mono i), hA,
    by rintro i a ha _ ⟨f, hf, rfl⟩; exact ⟨_, cm i a (equivariant_normalizedTwist ha) f hf, rfl⟩, h1, h2, h3, fun i => ?_⟩
  rcases H i with ⟨⟨a, b, e1, e2, e3⟩, h⟩ | ⟨Φ, p⟩
  · refine .inl ⟨fun g => e3 ((L'.e a b).1 ((g a b).1 ((L.e _ _).2 ⟨by rw [h1, h1, e1], e2⟩))).2, .inl ?_⟩
    rintro _ ⟨f, hf, rfl⟩; exact (mem i f).2 (h hf)
  obtain ⟨S, hS⟩ := exists_fac' (A (i + 1)) Q Φ fun f h hf =>
    p.zero f h (Submodule.mem_sup_right ((Submodule.Quotient.mk_eq_zero _).1 hf))
  have act : ∀ m, ∀ f ∈ A (i + 1), S (L'.normalisedJacquetModule (L.X σ) m (Q f)) = (dl DM' ν μ' m : ℂ) • Φ (L.X σ (j' m) f) := fun m f hf => by
    rw [← hS _ (st _ _ (D.L_le _ (L'.mem m)) f hf), ← map_smul]; rfl
  have sep : ∀ f ∈ A (i + 1), (∀ m, S (L'.normalisedJacquetModule (L.X σ) m (Q f)) = 0) → Q f ∈ (A i).map Q := fun f hf h =>
    (mem i f).2 (p.sep f hf fun q hq => by
      obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec (L.gt.all μ') hq
      obtain ⟨m, rfl⟩ := L'.sur hl
      have := h m
      rw [act m f hf, smul_eq_zero, or_iff_right (Units.ne_zero _)] at this
      rw [pi_mul, p.inv _ (st _ _ (D.L_le _ hl) f hf) u hu, this])
  have fine : ∀ a b, lam (s i a) = lam (s i b) → lam' a = lam' b := fun a b e => by
    have := (L.e _ _).1 e
    rw [h1, h1] at this; exact (L'.e a b).2 ⟨this.1, p.fine a b this.1 this.2⟩
  by_cases g : Gd lam lam' (s i)
  · have e : EqOn (L'.normalisedJacquetModule (L.X σ)) (σ.comp (cw L.gm L'.gm g)) ((A (i + 1)).map Q) S := by
      rintro m _ ⟨f, hf, rfl⟩
      rw [act m f hf, p.eqv M' DM' j' lam' L' g f hf m, hS f hf]; simp [smul_smul]
    refine .inr ⟨g, S, e, ?_, ?_, fun a b => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨fun h => sep f hf fun m => by rw [e m _ ⟨f, hf, rfl⟩, h, map_zero],
        fun h => (hS f hf).trans (p.zero f hf ((mem i f).1 h))⟩
    · rintro a ha _ ⟨f, hf, rfl⟩
      exact (hS _ (cm _ a (equivariant_normalizedTwist ha) f hf)).trans ((p.cmp a _ f hf).trans (congrArg a (hS f hf).symm))
    · obtain ⟨f, hf, h⟩ := p.ne a b; exact ⟨_, ⟨f, hf, rfl⟩, by rwa [hS f hf]⟩
  refine .inl ⟨g, .inr ⟨by rintro rfl; exact g (preservesBlocks_of_imp fine), μ ∘ s i, fun c => g fun a b => ⟨fine a b, fun e =>
    (L.e _ _).2 ⟨by rw [h1, h1]; exact ((L'.e a b).1 e).1, L'.cen.1 c a b e⟩⟩, ?_⟩⟩
  rintro ⟨_, f, hf, rfl⟩ h
  refine sep f hf fun m => coinvariantsKer_le₂ (S := LinearMap.ker (S ∘ₗ Submodule.subtype _)) ?_ (h m)
  rintro u hu ⟨_, f, hf, rfl⟩
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  refine (act u f hf).trans ?_
  rw [dl_eq_one_of_mem_G0 (DM'.U_le_G0 (L'.gm.all _) hu), p.inv' f hf _ ⟨L'.U.2 hu, L'.mem u⟩, ← hS f hf]; simp
variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M'] [LocallyCompactSpace M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
theorem typ_le_typ_of_eq_top {G0 : Subgroup G} {ρ ρ' : CR G0} (h : typ ρ' ρ.π = ⊤) : typ ρ π ≤ typ ρ' π :=
  typ_le_of_forall_mem fun T e y => e.typ (h.ge trivial)
def IrreducibleUnitaryCuspidal.pull (ρ : IrreducibleUnitaryCuspidal DM) (h : IsLeviSubgroupDatum DM lam) (h' : IsLeviSubgroupDatum DM' lam') (g : Gd lam lam' s) : IrreducibleUnitaryCuspidal DM' :=
  mkIrreducibleUnitaryCuspidal (π := ρ.π.comp (cw h h' g)) (smooth_comp ρ.adm.1 _ (continuous_weylConjugation h h' g)) ((irr_comp (cw_surjective h h' g)).2 ρ.irr)
    (cuspidal_comp_weylConjugation h h' g ρ.cusp) (ip := ρ.ip) ⟨ρ.hip.1, ρ.hip.2.1, fun _ => ρ.hip.2.2 _⟩
theorem typ_le_typ_pull (ρ : IrreducibleUnitaryCuspidal DM) (h : IsLeviSubgroupDatum DM lam) (h' : IsLeviSubgroupDatum DM' lam') (g : Gd lam lam' s) :
    typ ρ.toCR σ ≤ typ (ρ.pull h h' g).toCR (σ.comp (cw h h' g)) := typ_le_of_forall_mem fun T e y =>
  IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := (ρ.pull h h' g).toCR) (π := σ.comp (cw h h' g)) (T := T) (fun m hm x => e _ (cw_mem_G0 h h' g hm) x) y
theorem Gd.mul {lam'' : Fin n → ℤ} {s' : Equiv.Perm (Fin n)} (g : Gd lam lam' s) (g' : Gd lam' lam'' s') :
    Gd lam lam'' (s * s') := fun a b => (g _ _).trans (g' a b)
theorem Gd.symm (g : Gd lam lam' s) : Gd lam' lam s⁻¹ := fun a b => by simpa using (g (s⁻¹ a) (s⁻¹ b)).symm
theorem weylConjugation_weylConjugation {M'' : Type} [Group M''] [TopologicalSpace M''] [IsTopologicalGroup M''] {DM'' : JD v (Fin n) M''}
    {lam'' : Fin n → ℤ} {s' : Equiv.Perm (Fin n)} (h : IsLeviSubgroupDatum DM lam) (h' : IsLeviSubgroupDatum DM' lam') (h'' : IsLeviSubgroupDatum DM'' lam'')
    (g : Gd lam lam' s) (g' : Gd lam' lam'' s') (m) : cw h h' g (cw h' h'' g' m) = cw h h'' (g.mul g') m :=
  DM.emb.injective (Units.ext (Matrix.ext fun a b => by
    obtain ⟨a, rfl⟩ := (s * s').surjective a; obtain ⟨b, rfl⟩ := (s * s').surjective b
    rw [weylConjugation_val]; exact (weylConjugation_val h h' g _ _ _).trans (weylConjugation_val h' h'' g' _ _ _)))
theorem weylConjugation_one (h : IsLeviSubgroupDatum DM lam) (g : Gd lam lam s) (e : s = 1) (m) : cw h h g m = m := by
  subst e; exact DM.emb.injective (Units.ext (Matrix.ext fun a b => weylConjugation_val h h g m a b))
def IrreducibleUnitaryCuspidal.cls (ρ : IrreducibleUnitaryCuspidal DM) (h : IsLeviSubgroupDatum DM lam) (s : {s // Gd lam lam s}) : CR DM.G0 := (ρ.pull h h s.2).toCR
theorem familyIsotypicPart_le_comp_weylConjugation (ρ : IrreducibleUnitaryCuspidal DM) (h : IsLeviSubgroupDatum DM lam) (g : Gd lam lam s) : typF (ρ.cls h) σ ≤ typF (ρ.cls h) (σ.comp (cw h h g)) :=
  iSup_le fun t => by
    have h1 : typ (ρ.cls h ⟨_, t.2.mul g⟩) ((ρ.pull h h t.2).pull h h g).π = ⊤ := eq_top_iff.2 fun y _ =>
      IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := ρ.cls h ⟨_, t.2.mul g⟩) (π := ((ρ.pull h h t.2).pull h h g).π) (T := (LinearMap.id : ρ.V →ₗ[ℂ] ρ.V))
        (fun m _ x => (congrArg (fun a => ρ.π a x) (weylConjugation_weylConjugation h h h t.2 g m)).symm) y
    exact (typ_le_typ_pull (ρ.pull h h t.2) h h g).trans ((typ_le_typ_of_eq_top h1).trans (typ_le_typF (𝒯 := ρ.cls h) ⟨_, t.2.mul g⟩))
theorem cls_cw' (ρ : IrreducibleUnitaryCuspidal DM) (h : IsLeviSubgroupDatum DM lam) (g : Gd lam lam s) : typF (ρ.cls h) (σ.comp (cw h h g)) ≤ typF (ρ.cls h) σ := by
  convert familyIsotypicPart_le_comp_weylConjugation (σ := σ.comp (cw h h g)) ρ h g.symm
  ext m x; simp only [MonoidHom.comp_apply, weylConjugation_weylConjugation]; rw [weylConjugation_one h _ (mul_inv_cancel s)]
theorem typ_le_typF_cls (ρ : IrreducibleUnitaryCuspidal DM) (h : IsLeviSubgroupDatum DM lam) : typ ρ.toCR σ ≤ typF (ρ.cls h) σ :=
  have g : Gd lam lam 1 := fun _ _ => Iff.rfl
  have h1 : typ (ρ.cls h ⟨1, g⟩) ρ.π = ⊤ := eq_top_iff.2 fun y _ => IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := ρ.cls h ⟨1, g⟩) (π := ρ.π)
    (T := (LinearMap.id : ρ.V →ₗ[ℂ] ρ.V)) (fun m _ x => congrArg (fun a => ρ.π a x) (weylConjugation_one h g rfl m)) y
  (typ_le_typ_of_eq_top h1).trans (typ_le_typF (𝒯 := ρ.cls h) ⟨1, g⟩)
theorem ind_fin {N : ℕ} {p : ℕ → Prop} (h0 : p 0) (h : ∀ i : Fin N, p i → p (i + 1)) : p N := by
  have : ∀ k ≤ N, p k := fun k hk => by
    induction k with
    | zero => exact h0
    | succ k ih => exact h ⟨k, hk⟩ (ih (by omega))
  exact this N le_rfl
theorem IsLeviIdentification.typF_nJ_eq_top (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (hs : Smooth σ) (hc : DM.Cusp σ) {I : Type} [Finite I]
    {𝒯 : I → CR DM.G0} (h : ∀ s (g : Gd lam lam s), (∀ a, ν (s a) = ν a) → typF 𝒯 (σ.comp (cw L.gm L.gm g)) = ⊤) :
    typF 𝒯 (L'.normalisedJacquetModule (L.X σ)) = ⊤ := by
  obtain ⟨N, A, s, a0, aN, mono, hA, -, hν, -, -, H⟩ := L.exists_jacquet_filtration_leviInduced L' hs hc
  have sm := L'.smooth_nJ (smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ σ) (D.U μ))
  refine top_le_iff.1 (aN ▸ ind_fin (p := fun i => A i ≤ _) (by simp [a0]) fun i ih x hx => ?_)
  rcases H i with ⟨-, h | ⟨h, -⟩⟩ | ⟨g, S, e, k, -⟩
  · exact ih (h hx)
  · exact absurd rfl h
  · have sm' := smooth_comp hs _ (continuous_weylConjugation L.gm L.gm g)
    obtain ⟨y, h1, h2, -⟩ := exists_familyIsotypicPart_sub_mem_familyAnnihilator (𝒯 := 𝒯) L.gm.ok (smooth_sub sm (hA _)) ⟨x, hx⟩
    have := eq_zero_of_mem_typF_of_mem_annF L.gm.ok sm' ((h _ g (hν i)).ge trivial) ((e.sub (hA _)).eq0.map_mem_familyAnnihilator L.gm.ok _ sm' h2)
    simpa using add_mem (ih ((k (x - y.1) (sub_mem hx y.2)).1 this)) ((eqOn_val (hA _)).eq0.map_mem_familyIsotypicPart h1)
theorem IsLeviIdentification.cuspidal_support_unique (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (hs : Smooth σ) (hc : DM.Cusp σ) {I : Type}
    [Finite I] {𝒯 : I → IrreducibleUnitaryCuspidal DM'} (h : typF (fun i => (𝒯 i).toCR) (L'.normalisedJacquetModule (L.X σ)) ≠ ⊥) : ∃ (s : Equiv.Perm (Fin n))
    (g : Gd lam lam' s), (∀ a, ν (s a) = ν a) ∧ typF (fun i => (𝒯 i).toCR) (σ.comp (cw L.gm L'.gm g)) ≠ ⊥ := by
  obtain ⟨N, A, s, a0, aN, mono, hA, -, h1, -, -, H⟩ := L.exists_jacquet_filtration_leviInduced L' hs hc
  have sm := L'.smooth_nJ (smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ σ) (D.U μ))
  by_contra! hn
  refine h (eq_bot_iff.2 fun x hx => ind_fin (N := N) (p := fun i => ∀ x ∈ A i, x ∈ typF _ (L'.normalisedJacquetModule (L.X σ)) → x = 0)
    (by simp +contextual [a0]) (fun i ih x hx h => ih x ?_ h) x (by simp [aN]) hx)
  have h' := mem_typF_sub L'.gm.ok sm (hA _) (x := ⟨x, hx⟩) h
  rcases H i with ⟨-, h | ⟨-, κ, c, h⟩⟩ | ⟨g, S, e, k, -⟩
  · exact h hx
  · exact h ⟨x, hx⟩ fun m => familyIsotypicPart_le_coinvariantKernel 𝒯 (L'.gm.all κ) c (invariant_typF L'.gm.ok m _ h')
  · exact (k x hx).1 ((hn _ g (h1 i)).le ((e.sub (hA _)).eq0.map_mem_familyIsotypicPart h'))
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ μ' ν lam : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {σ : Representation ℂ M W} {σ' : Representation ℂ M W'}
theorem jm_injective {U : Subgroup G} (h : IsExhaustedByCompactSubgroups U) (hs : Smooth τ) {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (hi : Function.Injective T) :
    Function.Injective (jm U e) := (injective_iff_map_eq_zero _).2 fun x hx => by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hr : ∀ x, r (T x) = x := LinearMap.congr_fun hr
  have := h.kill hs (A := LinearMap.range T) (by rintro u - _ ⟨x, rfl⟩; exact ⟨_, e u x trivial⟩) ((cv π U).mkQ ∘ₗ r)
    (by
      rintro u hu _ ⟨x, rfl⟩
      rw [← e u x trivial, LinearMap.comp_apply, LinearMap.comp_apply, hr, hr]
      exact (Submodule.Quotient.eq _).2 (action_sub_mem_coinvariantsKer hu x)) ⟨x, rfl⟩ ((Submodule.Quotient.mk_eq_zero _).1 hx)
  simpa [hr] using this
theorem jm_surjective {U : Subgroup G} {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (h : Function.Surjective T) :
    Function.Surjective (jm U e) := fun y => by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := h y; exact ⟨_, jm_quotient_mk U e x⟩
theorem cmp_inj (U : Subgroup G) {a : W →ₗ[ℂ] W'} (ha : EqOn σ σ' ⊤ a) (h : Function.Injective a) :
    Function.Injective (cmp (j := j) U ha) := fun f g e =>
  Subtype.ext (funext fun x => h (congrFun (congrArg Subtype.val e) x))
def ut (DM : JD v (Fin n) M) (σ : Representation ℂ M W) : Representation ℂ M ((Fin n → ℤ) →₀ W) where
  toFun m := Finsupp.lmapDomain W ℂ (· + DM.hc m) ∘ₗ Finsupp.mapRange.linearMap (σ m)
  map_one' := Finsupp.lhom_ext fun x w => by simp [DM.hc_K (one_mem _)]
  map_mul' a b := Finsupp.lhom_ext fun x w => by simp [DM.hc_mul, add_assoc, add_comm (DM.hc a)]
theorem ut_single_eq_single_add (m x w) : ut DM σ m (Finsupp.single x w) = Finsupp.single (x + DM.hc m) (σ m w) := by simp [ut]
theorem ut_apply_add_hc (m f x) : ut DM σ m f (x + DM.hc m) = σ m (f x) :=
  Finsupp.mapDomain_apply_of_injective (add_left_injective _) _ x
def su : ((Fin n → ℤ) →₀ W) →ₗ[ℂ] W := Finsupp.lsum ℂ fun _ => LinearMap.id
theorem universalTwist_sum_equivariant : EqOn (ut DM σ) σ ⊤ su := fun m f _ => LinearMap.congr_fun
  (Finsupp.lhom_ext fun x w => by simp [ut_single_eq_single_add, su] : su ∘ₗ ut DM σ m = σ m ∘ₗ su) f
theorem su_surjective : Function.Surjective (su : ((Fin n → ℤ) →₀ W) →ₗ[ℂ] W) := fun w => ⟨Finsupp.single 0 w, by simp [su]⟩
theorem Eq0_ut_lsingle (x) : IsSubgroupEquivariant DM.G0 σ (ut DM σ) (Finsupp.lsingle x) := fun m hm w => by simp [ut_single_eq_single_add, DM.mem_G0.1 hm]
theorem smooth_ut (hs : Smooth σ) : Smooth (ut DM σ) := smooth_iff.2 fun f => by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => filter_upwards [a, b] with m a b; rw [map_add, a, b]
  | single x w =>
    filter_upwards [smooth_iff.1 hs w, DM.K_open.mem_nhds DM.K.one_mem] with m a b
    rw [ut_single_eq_single_add, a, DM.hc_K b, add_zero]
theorem cusp_ut_of_cusp (hc : DM.Cusp σ) : DM.Cusp (ut DM σ) := fun κ h c => eq_top_iff.2 fun f _ => by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => exact add_mem (a trivial) (b trivial)
  | single x w =>
    exact coinvariantsKer_le₂ (S := (cv (ut DM σ) (DM.U κ)).comap (Finsupp.lsingle x)) (fun a ha ξ => by
      rw [Submodule.mem_comap, map_sub, Eq0_ut_lsingle x a (DM.U_le_G0 h ha)]; exact action_sub_mem_coinvariantsKer ha _) ((hc κ h c).ge trivial)
theorem ut_sub_injective {a b : M} (h : DM.hc a ≠ DM.hc b) : Function.Injective (ut DM σ a - ut DM σ b) :=
  (injective_iff_map_eq_zero _).2 fun f hf => by_contra fun f0 => h (by
    rw [LinearMap.sub_apply, sub_eq_zero] at hf
    have m : ∀ c x, x ∈ f.support ↔ x + DM.hc c ∈ (ut DM σ c f).support := fun c x => by
      simp only [Finsupp.mem_support_iff, ut_apply_add_hc, ne_eq, pi_eq_zero]
    have S : ∀ c, ∑ x ∈ (ut DM σ c f).support, x = ∑ x ∈ f.support, (x + DM.hc c) := fun c =>
      (Finset.sum_bij' (fun x _ => x + DM.hc c) (fun x _ => x - DM.hc c) (fun x hx => (m c x).1 hx)
        (fun x hx => (m c _).2 (by simpa using hx)) (by simp) (by simp) fun _ _ => rfl).symm
    have := (S a).symm.trans (hf ▸ S b)
    simp only [Finset.sum_add_distrib, Finset.sum_const, add_right_inj] at this
    exact smul_right_injective _ (Finset.card_pos.2 (Finsupp.support_nonempty_iff.2 f0)).ne' this)
def IsSymmetricCentralElement (lam : Fin n → ℤ) (p : (Fin n → ℤ) →₀ ℂ) : Prop :=
  (∀ x ∈ p.support, ∀ a b, lam a = lam b → x a = x b) ∧ ∀ s, Gd lam lam s → ∀ x, p (x ∘ s) = p x
def centralOperator (DM : JD v (Fin n) M) (p : (Fin n → ℤ) →₀ ℂ) (σ : Representation ℂ M W) : End ℂ W :=
  ∑ x ∈ p.support, p x • σ (DM.t x)
variable {p : (Fin n → ℤ) →₀ ℂ}
theorem EqOn.map_centralOperator {A T} (e : EqOn σ σ' A T) {x} (hx : x ∈ A) : T (centralOperator DM p σ x) = centralOperator DM p σ' (T x) := by
  simp [Jac.centralOperator, LinearMap.sum_apply, e _ x hx]
theorem centralOperator_mem_invariant {A} (hA : Inv σ A) {x} (hx : x ∈ A) : centralOperator DM p σ x ∈ A := by
  rw [centralOperator, LinearMap.sum_apply]; exact A.sum_mem fun y _ => A.smul_mem _ (hA _ x hx)
theorem t_eq (h : IsLeviSubgroupDatum DM lam) {x} (c : DM.Cen x) : EqOn σ σ ⊤ (σ (DM.t x)) := fun m w _ => by
  rw [← pi_mul, ← pi_mul, DM.t_cen (h.all x) c]
theorem IsLeviSubgroupDatum.cen (h : IsLeviSubgroupDatum DM lam) {x} : DM.Cen x ↔ ∀ a b, lam a = lam b → x a = x b := by simp only [JD.Cen, h.r]
theorem equivariant_centralOperator (h : IsLeviSubgroupDatum DM lam) (hp : IsSymmetricCentralElement lam p) : EqOn σ σ ⊤ (centralOperator DM p σ) := fun m w _ => by
  simp only [centralOperator, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [t_eq h (h.cen.2 (hp.1 x hx)) m w trivial]
theorem zop_comp_cw (h : IsLeviSubgroupDatum DM lam) (hp : IsSymmetricCentralElement lam p) (g : Gd lam lam s) : centralOperator DM p (σ.comp (cw h h g)) = centralOperator DM p σ := by
  refine (Finset.sum_bij' (fun x _ => x ∘ s) (fun x _ => x ∘ s.symm) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => by ext; simp) (fun x _ => by ext; simp) fun x _ => ?_).symm
  · rwa [Finsupp.mem_support_iff, hp.2 s g, ← Finsupp.mem_support_iff]
  · rwa [Finsupp.mem_support_iff, hp.2 s.symm g.symm, ← Finsupp.mem_support_iff]
  · rw [hp.2 s g, MonoidHom.comp_apply, weylConjugation_torus]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem IsLeviIdentification.cmp_surj (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) {a : W →ₗ[ℂ] W'} (ha : EqOn σ σ' ⊤ a)
    (h : Function.Surjective a) : Function.Surjective (cmp (j := j) (D.U μ) ha) := fun f => by
  classical
  have hs' := ha.smooth (by rwa [Submodule.map_top, LinearMap.range_eq_top]) hs
  obtain ⟨m, hm, hf⟩ := D.exists_mem_fixedVectors_congruence (smooth_leviInducedRepresentation (j := j) (σ := σ') (D.U μ)) f
  replace hf : ∀ g, ∀ x ∈ D.J m, f.1 (g * x) = f.1 g := fun g x hx => congrFun (congrArg Subtype.val (hf x hx)) g
  obtain ⟨T, h1, h2⟩ := cover_cosets (D.J_open m) D.K_cpt
  have h3 : ∀ g, f.1 g ≠ 0 → ∃ t ∈ T, ∃ p : D.P μ, t⁻¹ * (p : G)⁻¹ * g ∈ D.J m := fun g _ => by
    obtain ⟨p, k, a, b, rfl⟩ := D.iwa μ (L.gt.all μ) g
    obtain ⟨t, c, d⟩ := h2 k b; exact ⟨t, c, ⟨p, a⟩, by simpa using d⟩
  clear h2
  induction T using Finset.induction_on generalizing f with
  | empty => exact ⟨0, Subtype.ext (funext fun g => by_contra fun e => by simpa using h3 g (Ne.symm (by simpa using e)))⟩
  | insert t T _ ih =>
    have ht := h1 t (by simp)
    have fE := (L.mem_induced_iff_mem_compactInduction.1 f.2).2.1
    obtain ⟨y, -, y1, y2⟩ := ha.fx hs (DM.J_cpt m) inv_top hs' (y := f.1 t) (fun x hx => by
      rw [← f.2.2 x 1 (one_mem _), ← hf t _ (D.J_conj (inv_mem ht) (L.J.2 hx))]; congr 1; group) (by
      obtain ⟨y, e⟩ := h (f.1 t); exact ⟨y, trivial, e⟩)
    obtain ⟨g, g1, g2, g3⟩ := WhittakerFunctionals.exists_sec (E := σ.comp L.pm) t y (D.J m) (D.J_open _) (D.J_cpt _) fun p hp =>
      y1 _ (L.pm_mem_J hm p (by simpa [mul_assoc] using D.J_conj ht hp))
    have val : ∀ x (p : D.P μ), t⁻¹ * (p : G)⁻¹ * x ∈ D.J m → a (g x) = f.1 x := fun x p hp => by
      have e : x = p * t * (t⁻¹ * (p : G)⁻¹ * x) := by group
      rw [e, g2 p _ hp, hf _ _ hp, fE, MonoidHom.comp_apply, ha _ _ trivial, y2]
      try rfl
    refine (ih (f - cmp _ ha ⟨g, L.mem_induced_iff_mem_compactInduction.2 g1⟩) (fun x z hz => ?_) (fun x hx => h1 x (by simp [hx])) fun x hx => ?_).elim
      fun f' e => ⟨f' + ⟨g, L.mem_induced_iff_mem_compactInduction.2 g1⟩, by rw [map_add, e]; simp⟩
    · show f.1 _ - a (g _) = f.1 _ - a (g _)
      by_cases c : ∃ p : D.P μ, t⁻¹ * (p : G)⁻¹ * x ∈ D.J m
      · obtain ⟨p, hp⟩ := c
        rw [val x p hp, val _ p (by rw [← mul_assoc]; exact mul_mem hp hz), sub_self, sub_self]
      · rw [hf x z hz, g3 x c, g3 _ fun ⟨p, hp⟩ => c ⟨p, by rwa [← mul_assoc, (D.J m).mul_mem_cancel_right hz] at hp⟩]
    · replace hx : f.1 x - a (g x) ≠ 0 := hx
      by_cases c : ∃ p : D.P μ, t⁻¹ * (p : G)⁻¹ * x ∈ D.J m
      · obtain ⟨p, hp⟩ := c; exact absurd (by rw [val x p hp, sub_self]) hx
      · obtain ⟨t', a, b⟩ := h3 x (by rwa [g3 x c, map_zero, sub_zero] at hx)
        exact ⟨t', (Finset.mem_insert.1 a).resolve_left (by rintro rfl; exact c b), b⟩
theorem IsLeviIdentification.subquotient_leviInducedRepresentation (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (s : SubQ σ σ') :
    SubQ (leviInducedRepresentation j (D.U μ) σ) (leviInducedRepresentation j (D.U μ) σ') := by
  obtain ⟨A, T, hA, hT, e⟩ := s
  refine ((cmp_eq (D.U μ) (eqOn_val hA)).subquotient_of_injective (cmp_inj _ _ A.subtype_injective)).trans
    ⟨⊤, _, inv_top, ?_, cmp_eq _ (e.sub hA)⟩
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact L.cmp_surj (smooth_sub hs hA) _ fun y => let ⟨x, a, b⟩ := hT.ge (Submodule.mem_top (x := y)); ⟨⟨x, a⟩, b⟩
theorem IsLeviIdentification.cm_cm (L : IsLeviIdentification D DM j ν lam μ) {a b : End ℂ W} (ha : EqOn σ σ ⊤ a) (hb : EqOn σ σ ⊤ b) (h : ∀ w, a (b w) = b (a w))
    (x) : L.cm μ' ha (L.cm μ' hb x) = L.cm μ' hb (L.cm μ' ha x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => h _))
theorem IsLeviIdentification.key0 (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (hs : Smooth σ) (hc : DM.Cusp σ) (hp : IsSymmetricCentralElement lam p)
    (hi : ∀ x y, DM.Cen x → DM.Cen y → x ≠ y → Function.Injective (σ (DM.t x) - σ (DM.t y))) (x) :
    L.cm μ' (equivariant_centralOperator (σ := σ) L.gm hp) x = centralOperator DM p (L'.normalisedJacquetModule (L.X σ)) x := by
  obtain ⟨N, A, s, a0, aN, mono, hA, cm, -, h2, -, H⟩ := L.exists_jacquet_filtration_leviInduced L' hs hc
  set R := L'.normalisedJacquetModule (L.X σ)
  let T := centralOperator DM p R - L.cm μ' (equivariant_centralOperator (σ := σ) L.gm hp)
  have cR : ∀ {a} (ha : EqOn σ σ ⊤ a) m x, L.cm μ' ha (R m x) = R m (L.cm μ' ha x) := fun ha m x => L'.jacquetMap_equivariant _ m x trivial
  have c' : ∀ {s} (g : Gd lam lam s) {x}, DM.Cen (x ∘ s) → DM.Cen x := fun g => (cen_comp_iff L.gm L.gm g).1
  let d := fun {s} (g : Gd lam lam s) x (c : DM.Cen (x ∘ s)) => R (DM.t (x ∘ s)) - L.cm μ' (t_eq (σ := σ) L.gm (c' g c))
  have Td : ∀ {s} (g : Gd lam lam s) x c y, T (d g x c y) = d g x c (T y) := fun g x c y => by
    simp only [T, d, LinearMap.sub_apply, map_sub]
    rw [equivariant_centralOperator L.gm hp _ _ trivial, cR, (L'.jacquetMap_equivariant _).map_centralOperator trivial,
      L.cm_cm (equivariant_centralOperator L.gm hp) _ fun w => equivariant_centralOperator L.gm hp _ w trivial]
    abel
  have H' : ∀ i : Fin N, A (i + 1) ≤ A i ∨ ∃ g : Gd lam lam (s i), (∀ y ∈ A (i + 1), T y ∈ A i) ∧
      ∀ x c, ∀ y ∈ A (i + 1), d g x c y ∈ A i := fun i => by
    rcases H i with ⟨-, h | ⟨h, -⟩⟩ | ⟨g, S, e, k, q, -⟩
    · exact .inl h
    · exact absurd rfl h
    · refine .inr ⟨g, fun y hy => (k _ (sub_mem (centralOperator_mem_invariant (hA _) hy) (cm _ _ _ _ hy))).1 ?_,
        fun x c y hy => (k _ (sub_mem (hA _ _ _ hy) (cm _ _ _ _ hy))).1 ?_⟩
      · rw [map_sub, e.map_centralOperator hy, q _ _ y hy, zop_comp_cw L.gm hp, sub_self]
      · rw [map_sub, e _ y hy, q _ _ y hy, MonoidHom.comp_apply, weylConjugation_torus, sub_self]
  refine (sub_eq_zero.1 (ind_fin (N := N) (p := fun i => ∀ y ∈ A i, T y = 0) (by simp +contextual [a0])
    (fun i ih y hy => ?_) x (by simp [aN]))).symm
  rcases H' i with h | ⟨g, h1, h3⟩
  · exact ih y (h hy)
  refine ind_fin (N := i) (p := fun k => ∀ z ∈ A k, (∀ x c, d g x c z = 0) → z = 0) (by simp +contextual [a0])
    (fun k ihk z hz h => ?_) _ (h1 y hy) fun x c => by rw [← Td g x c, ih _ (h3 x c y hy)]
  rcases H' ⟨k, k.2.trans i.2⟩ with h' | ⟨g', -, h4⟩
  · exact ihk z (h' hz) h
  set s' := s ⟨k, k.2.trans i.2⟩
  have c1 : DM.Cen (μ ∘ s') := L.gm.cen.2 fun a b e => ((L.e _ _).1 ((g' a b).2 e)).2
  have e1 : (μ ∘ s' ∘ (s i).symm) ∘ s i = μ ∘ s' := by ext; simp
  have c2 : DM.Cen ((μ ∘ s' ∘ (s i).symm) ∘ s i) := e1 ▸ c1
  have ne : μ ∘ s' ∘ (s i).symm ≠ μ := fun e => k.2.ne (congrArg Fin.val (h2 ⟨k, _⟩ i fun a => by
    simpa using congrFun e (s i a)))
  have ea : EqOn σ σ ⊤ (σ (DM.t (μ ∘ s' ∘ (s i).symm)) - σ (DM.t μ)) := fun m w _ => by
    simp [t_eq L.gm (c' g c2) m w trivial, t_eq L.gm (c' g' c1) m w trivial]
  have e2 : L.cm μ' ea z = d g' μ c1 z - d g _ c2 z := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [d, e1, LinearMap.sub_apply, sub_sub_sub_cancel_left]; rfl
  refine (injective_iff_map_eq_zero _).1 (jm_injective (D.exh (L.gt.all μ')) (smooth_leviInducedRepresentation _) _ (cmp_inj _ (equivariant_normalizedTwist ea)
    (hi _ _ (c' g c2) (c' g' c1) ne))) z (ihk _ (by rw [e2, h _ c2, sub_zero]; exact h4 μ c1 z hz) fun x c => ?_)
  have := congrArg (L.cm μ' ea) (h x c)
  simp only [d, LinearMap.sub_apply, map_sub, map_zero] at this ⊢
  rwa [cR, L.cm_cm ea _ fun w => ea _ w trivial] at this
theorem IsLeviIdentification.key (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (hs : Smooth σ) (hc : DM.Cusp σ) (hp : IsSymmetricCentralElement lam p) (x) :
    L.cm μ' (equivariant_centralOperator (σ := σ) L.gm hp) x = centralOperator DM p (L'.normalisedJacquetModule (L.X σ)) x := by
  have e := cmp_eq (j := j) (D.U μ) (equivariant_normalizedTwist (DM := DM) (ν := ν) (μ := μ) (universalTwist_sum_equivariant (DM := DM) (σ := σ)))
  obtain ⟨x, rfl⟩ := jm_surjective (U := D.U μ') e (L.cmp_surj (smooth_nS (smooth_ut hs)) _ su_surjective) x
  rw [← (L'.jacquetMap_equivariant e).map_centralOperator trivial, ← L.key0 L' (smooth_ut hs) (cusp_ut_of_cusp hc) hp fun x y a b c => ut_sub_injective (by
    rw [DM.hc_t (L.gm.all _), DM.hc_t (L.gm.all _), DM.avg_of_cen a, DM.avg_of_cen b]
    exact fun e => c (smul_right_injective _ JD.NN_pos.ne' e))]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => (universalTwist_sum_equivariant.map_centralOperator trivial).symm))
end LocalHarmonicAnalysis.Jac
end
end

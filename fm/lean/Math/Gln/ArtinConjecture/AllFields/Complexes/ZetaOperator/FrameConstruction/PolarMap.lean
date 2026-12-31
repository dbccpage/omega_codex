import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.ProductRules
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamClass
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLiftMain
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Pole
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S T : Set (Pl K)} {φ : R →+* R'} {la : (Af K)ˣ → R}
  {H : Hyp n R X S} {b : Bool} {κ : X.KroneckerData R} {κ' : X.KroneckerData (Cyc R q)} [NeZero q] {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K}
  {ψ : Fin (r + 1) → Chr p K} {e : ℤ} {c : R} {ω ω₀ : Fix R q (X.one S (univ R (τ σ))).Ch} {i₀ : H.low.Ch →ₗ[R] (H.high 1 {b}).Ch}
  {J : (H.ext q).low.Ch ⊗[Cyc R q] (X.one S (univ R (τ σ))).Ch →ₗ[Cyc R q] ((H.ext q).high (univ R (τ σ)) {b}).Ch}
  {cY : CyclicPatchedModules.Cap r → Module.End R (H.high 1 {b}).Ch}

theorem deg_cons (i : CyclicPatchedModules.Cap r) (η) : CyclicPatchedModules.deg (i :: η) = CyclicPatchedModules.capDeg i + CyclicPatchedModules.deg η := rfl

theorem length_le : ∀ η : List (CyclicPatchedModules.Cap r), η.length ≤ CyclicPatchedModules.deg η
  | [] => le_rfl
  | i :: η => by have := length_le η; rw [deg_cons, List.length_cons, CyclicPatchedModules.capDeg]; split_ifs <;> omega

theorem IsEndFactorisation.cap {χ θ} {τ : Chr q K} {J : H.low.Ch ⊗[R] (X.one S χ).Ch →ₗ[R] (H.high χ {b}).Ch} (j : IsEndFactorisation J) (cy : IsCyc R q) (df : IsDef (S := S) χ θ τ)
    (Q : Quo (H.ext q) H θ χ (H.augmentationCoefficientMap q)) : ∃ (c₁ : _) (F : Module.End R (H.high χ {b}).Ch), RankOneChains.IsCap X S χ τ 1 c₁ ∧ IsHom (-1) c₁ ∧
      IsIteratedBockstein R q (change (H.augmentationCoefficientMap q) ((H.ext q).high θ {b}) (H.high χ {b})) 1 F ∧ IsHom (-1) F ∧ Sim R (F ∘ₗ J) (J ∘ₗ LinearMap.lTensor _ c₁) := by
  have r₁ := RankOneChains.isRed X Q.src.1 fun x => (Q.chr x).symm
  have rB := (Q.goodEdge b).isRed
  have rY := (Q.goodHigh {b}).isRed
  obtain ⟨c₁, b₁⟩ := r₁.exists_isIteratedBockstein cy 1
  obtain ⟨cB, bB⟩ := rB.exists_isIteratedBockstein cy 1
  obtain ⟨F, bY⟩ := rY.exists_isIteratedBockstein cy 1
  exact ⟨c₁, F, ⟨θ, df.val, b₁⟩, r₁.isHom_of_isIteratedBockstein cy b₁, bY, rY.isHom_of_isIteratedBockstein cy bY, j.comm (rB.isHom_of_isIteratedBockstein cy bB)
    (hom_lTensor (ord_low j.ok).dg r₁.down (r₁.isHom_of_isIteratedBockstein cy b₁)) (rY.isHom_of_isIteratedBockstein cy bY) (Q.cap_end cy bB b₁) (.of (rB.iteratedBockstein_natural_up_to_homotopy cy rY bB bY
      (comm_edge Q.src b).hom .zero fun x => ((Q.edge b).map (Q.high _) (isMap_edge b) (isMap_edge b) (fun _ => rfl) x).symm))⟩

variable (S) in
abbrev zetaOnDerivedInvariants {N : ℕ} {W : Type} [AddCommGroup W] [Module (Cyc R q) W] {Ψ : OrdinaryCoefficientSystem N K (Cyc R q) W} (κ' : X.KroneckerData (Cyc R q)) (la : (Af K)ˣ → R) :
    Module.End R (Fix R q Ψ.Ch) := Fix.map (X.zeta S (kernel κ' N N) (fun x => algebraMap R (Cyc R q) (la x)) Ψ)

namespace Modp
variable (h : Modp H u σ τ ψ)
include h

theorem retr : IsRetr p S (τ σ) := ⟨h.basis.pow, h.basis.smooth σ, u σ, h.basis.root, by rw [h.basis.dual, if_pos rfl]⟩

def ν (B) : (H.high 1 B).Ch →ₗ[R] Fix R q ((H.ext q).high (univ R (τ σ)) B).Ch := ((h.red σ B).linear_norm h.cyc).mk' _

theorem hom_ν (B) : IsHom 0 (h.ν B) := (h.red σ B).isHom_norm h.cyc

theorem hom_word {B} {cap : CyclicPatchedModules.Cap r → Module.End R (H.high 1 B).Ch} (hc : Caps σ τ cap) (η) : IsHom (-CyclicPatchedModules.deg η) (η.map cap).prod :=
  hom_prod fun i _ => h.hom_cap hc i

theorem isHom_zetaOnDerivedInvariants (κ' : X.KroneckerData (Cyc R q)) (cl : IsClassFn S la) (B) : IsHom 0 (zetaOnDerivedInvariants (Ψ := (H.ext q).high (univ R (τ σ)) B) S κ' la) :=
  Fix.isHom_map ((ord_high (h.quo σ).src B).hom κ' (cls_map cl _))

theorem ν_zeta (k : IsKroneckerKernelImage (algebraMap R (Cyc R q)) κ κ') (cl : IsClassFn S la) {B} (x) : h.ν B (X.zeta S (kernel κ _ _) la _ x) = zetaOnDerivedInvariants S κ' la (h.ν B x) := by
  have a (x) : (Cyc.aug R q).toRingHom (algebraMap R _ x) = x := (Cyc.aug R q).commutes x
  refine ((h.red σ B).map_norm h.cyc (h.red σ B) (fun x => ?_) x).symm
  simpa only [a, Hyp.red] using (((h.quo σ).high B).zeta (κ := κ') (κ' := κ) (fun _ _ _ _ => by rw [k, a]) h.ok.lev le_rfl (cls_map cl (algebraMap R (Cyc R q))) x).symm

theorem zeta_J (j : IsEndFactorisation J) (k : IsKroneckerKernelImage (algebraMap R (Cyc R q)) κ κ') (bd : HasBdry κ' S n b (algebraMap R _ c)) (cl : IsClassFn S la) (m : ω ∈ DifferentialGrading.X e) (cy : d ω = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → Module.End R H.low.Ch) (g : ι → (Af K)ˣ), (∀ i, IsHom 0 (z i)) ∧
      (∀ x, c • X.zeta S (kernel κ n n) (bv S la κ) H.low x = ∑ i, zetaOne κ S (fun y => la (g i * y)) • z i x) ∧
      Sim R (fun x => zetaOnDerivedInvariants S κ' la (Fix.map J (tms H _ ω x))) fun x => ∑ i, Fix.map J (tms H _ (zetaOnDerivedInvariants S κ' (fun y => la (g i * y)) ω) (z i x)) := by
  obtain ⟨ι, _, l, g, ce, eq⟩ := cls_decomp X h.ok.lev.finite cl
  have up {l : (Af K)ˣ → R} (cl : IsClassFn S l) := cls_map cl (algebraMap R (Cyc R q))
  have cd (i) := cls_div X h.ok.lev h.ok.nil (ce i)
  have hz (i) : IsHom 0 ⇑(c • X.zeta S (kernel κ n n) (fun x => eps p .univ R x⁻¹ * l i x) H.low) := ((ord_low h.ok).hom κ (cd i)).smul (ord_low h.ok).dg c
  refine ⟨ι, ‹_›, _, g, hz, fun x => by simp only [zeta_bv_eq_sum (ord_low h.ok) κ cl ce eq, Finset.smul_sum, LinearMap.smul_apply, smul_smul, mul_comm c], ?_⟩
  have s := Sim.of (bd (H.ext q) _ j.ok S h.ok.lev le_rfl ι (fun x => algebraMap R _ (la x)) _ _ (fun i => ⟨up (ce i), up (cls_shift cl (g i))⟩)
    fun x y => by simp only [eq x y, map_sum, map_mul])
  simp only [Finset.smul_sum, ← TensorProduct.map_smul_left] at s
  have hE := (ord_low j.ok).dg
  have hC := (ord_one j.ok).dg
  replace s := j.comm (e₁ := 0) ((ord_edge j.ok b).hom κ' (up cl)) ?_ ((ord_high j.ok _).hom κ' (up cl)) s
    (.of_eq ((comm_edge j.ok b).zeta ((ord_edge j.ok b).std κ' (up cl)) le_rfl))
  · refine ((sim_fix _ _ s).right (isHom_tms h.ok m cy)).congr (fun _ => rfl) fun x => ?_
    rw [fix_comp, fix_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (map_times₂ h.ok (hz i).deg (fun x => ?_) _ x).symm
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, ← (hom_up q h.ok).low.zeta k h.ok.lev le_rfl (cd i)]
    simp only [map_mul, eps_map h.ok.nil]
  · rw [LinearMap.coe_sum, Finset.sum_fn]
    exact IsHom.sum fun i _ => hom_map hE hC hE hC (((ord_low j.ok).hom κ' (cls_div X h.ok.lev j.ok.nil (up (ce i)))).smul hE _)
      ((ord_one j.ok).hom κ' (up (cls_shift cl (g i))))

theorem cap_J (j : IsEndFactorisation J) (hc : Caps σ τ cY) (κ' : X.KroneckerData (Cyc R q)) (cl : IsClassFn S la) (a) :
    ∃ (c₁ : _) (F : Module.End R (Fix R q ((H.ext q).high (univ R (τ σ)) {b}).Ch)), RankOneChains.IsCap X S (univ R (τ σ)) (τ a) 1 c₁ ∧ IsHom (-1) c₁ ∧ IsHom (-1) F ∧
      Sim R (fun x => F (h.ν _ x)) (fun x => h.ν _ (cY (some a) x)) ∧ Sim R (fun x => zetaOnDerivedInvariants S κ' la (F x)) (fun x => F (zetaOnDerivedInvariants S κ' la x)) ∧
      ∀ e, ∀ ω ∈ DifferentialGrading.X e, d ω = 0 → Sim R (fun x => F (Fix.map J (tms H _ ω x))) fun x => Fix.map J (tms H _ (Fix.map c₁ ω) x) := by
  have cy : IsCyc (Cyc R q) q := ⟨p, Fact.out, by rw [← map_natCast (algebraMap R _), h.ch, map_zero], h.basis.pow⟩
  obtain ⟨θ, df⟩ := exists_def (h.basis.smooth a) (univ R (τ σ))
  have Q := h.df' j.ok df
  obtain ⟨c₁, F, i₁, h₁, bo, hF, s⟩ := j.cap cy df Q
  refine ⟨c₁, Fix.map F, i₁, h₁, Fix.isHom_map hF, .of ((h.red σ _).map_norm_htpy h.cyc (h.red σ _) ((h.quo σ).cap cy h.df' h.df df (h.isDef a) bo (hc (some a)))),
    sim_fix (_ ∘ₗ F) (F ∘ₗ _) ((Q.goodHigh _).cap_zeta cy bo κ' (cls_map cl (algebraMap R _))), fun e ω m c => ?_⟩
  exact ((sim_fix _ _ s).right (isHom_tms h.ok m c)).congr (fun _ => rfl) fun x =>
    congrArg (Fix.map J) (map_times₂ h.ok (F := .id) (F' := .id) IsHom.id.deg (fun _ => rfl) c₁ x).symm

theorem act_ν (hc : Caps σ τ cY) (k : ℕ) : ∃ (η : _) (s : R), CyclicPatchedModules.deg η = k ∧ Sim R (fun x => Fix.act k (h.ν _ x)) fun x => h.ν _ (s • (η.map cY).prod x) := by
  have dg := (h.red σ {b}).up
  have one {k i} (bo : IsIteratedBockstein R q (H.red (τ σ) {b}) k (cY i)) (hk : k = 1 ∨ k = 2) : Sim R (fun x => Fix.act k (h.ν _ x)) fun x => h.ν _ (-cY i x) :=
    ((Sim.of ((h.red σ _).norm_comp_bockstein_homotopic h.cyc bo hk)).symm.left (F := -.id) IsHom.id.neg).congr (fun _ => (neg_neg _).symm) fun _ => map_neg _ _
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨[], 1, rfl, .of_eq fun x => by rw [Fix.act_zero dg, one_smul]; rfl⟩
  | one => exact ⟨[some σ], -1, rfl, (one (hc (some σ)) (.inl rfl)).congr (fun _ => rfl) fun x => by rw [neg_one_smul]; rfl⟩
  | more k ih _ =>
    obtain ⟨η, s, e, ih⟩ := ih
    refine ⟨none :: η, -s, by rw [deg_cons, e]; exact add_comm _ _, ((ih.left (Fix.isHom_act dg h.cyc 2)).trans
      ((one (hc none) (.inr rfl)).right (F := s • (η.map cY).prod) ((h.hom_word hc η).smul (ord_high h.ok _).dg s))).congr (fun _ => Fix.act_add_two dg) fun x => ?_⟩
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.smul_apply, map_smul, neg_smul, map_neg]

variable (i₀ J ω₀) in
structure IsBase : Prop where
  bdd : ∃ B, ExactAbove (H.high 1 {b}).Ch B
  hom : IsHom (deg K * n + r : ℕ) i₀
  j : IsEndFactorisation J
  top : IsTop X S (τ σ) ω₀
  sim : Sim R (fun x => h.ν _ (i₀ x)) fun x => Fix.map J (tms H _ ω₀ x)

theorem exists_base (κ : X.KroneckerData R) (bdd : ∃ B, ExactAbove (H.high 1 {b}).Ch B) {cW : CyclicPatchedModules.Cap r → Module.End R (H.high 1 .univ).Ch} (hc : Caps σ τ cW) :
    ∃ m : H.low.Ch →ₗ[R] (H.high 1 .univ).Ch, IsHom (deg K * n + r : ℕ) m ∧ (∃ ω J, h.IsBase ω (inc _ (H.high 1 {b}) ∘ₗ m) J) ∧ ∀ η, CyclicPatchedModules.deg η = r →
      Sim R (fun x => H.theta (kernel κ _ _) ((η.map cW).prod (m x)))
        fun x => ∑ a, CyclicPatchedModules.alt (some a :: η) • X.zeta S (kernel κ n n) (fun x => ((ψ a x).toAdd.val : R)) H.low x := by
  obtain ⟨m, ω, c, hm, top, fe, k⟩ := mirror κ h.ok h.ch h.basis b (h.red σ _)
  obtain ⟨J, j⟩ := exists_J (h.quo σ).src b
  have hs : IsHom 0 ⇑(c⁻¹.val • .id : Module.End R H.low.Ch) := IsHom.id.smul (ord_low h.ok).dg _
  replace hm := hom_comp (e := (deg K * n + r : ℕ)) hm hs (by rw [← h.basis.card, zero_add])
  refine ⟨_, hm, ⟨_, J, bdd, hom_comp (comm_res h.ok (Set.subset_univ _)).hom hm, j, top_smul top c⁻¹, ((j.fromEnd fe).right hs).congr (fun _ => rfl) fun x => ?_⟩,
    fun η e => ((Sim.of (k cW (h.red · _) hc η e)).right hs).congr (fun _ => rfl) fun x => ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, LinearMap.id_apply, id]
  · simp only [Finset.mul_sum, ← mul_assoc]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (((ord_low h.ok).lin κ _).sum _ _ fun a => cls_map (h.basis.cls a) fun y => (y.toAdd.val : R)).symm
    rw [LinearMap.smul_apply, map_smul, smul_smul, mul_right_comm, c.mul_inv, one_mul, Int.cast_smul_eq_zsmul]; rfl

namespace IsBase
variable {h} (I : h.IsBase ω₀ i₀ J)
include I

theorem cancel {P : Type} [AddCommGroup P] [DifferentialGrading P] [Module R P] (hP : IsDifferentialGraded R P) (pr : Module.Projective R P) {f g : P →ₗ[R] (H.high 1 {b}).Ch} (e : ℤ)
    (hf : IsHom e f) (hg : IsHom e g) (s : Sim R (fun x => h.ν _ (f x)) fun x => h.ν _ (g x)) : Sim R f g :=
  .of ((h.red σ _).norm_cancel h.cyc I.bdd.choose_spec hP hf hg
    (htpy_of_sim (h.red σ _).up hP (hom_comp (e := e) (h.hom_ν _) hf).deg (hom_comp (e := e) (h.hom_ν _) hg).deg s))

theorem down (κ : X.KroneckerData R) : Sim R (fun x => i₀ (X.zeta S (kernel κ n n) 1 H.low x)) fun _ => 0 := by
  obtain ⟨ω, top, fe⟩ := Zeta.down κ h.ok h.ch h.retr b
  obtain ⟨a, y, e⟩ := top.gen _ I.top.1
  have hz := (ord_low h.ok).hom κ (la := 1) (cls_const 1)
  refine I.cancel (ord_low h.ok).dg ((h.quo σ).goodLow.isRed.projective h.cyc) (g := 0) _ (hom_comp I.hom hz rfl) .zero ?_
  exact ((I.sim.trans ((sim_tms_of_eq_smul_add_d h.ok e).left (Fix.isHom_map I.j.hom))).right hz).trans
    (((I.j.fromEnd fe).symm.right (F := a • .id) (IsHom.id.smul (ord_low h.ok).dg a)).congr
      (fun x => by simp only [LinearMap.smul_apply, map_smul, LinearMap.id_apply]) fun _ => map_zero _)

theorem sum {ι : Type} [Fintype ι] {z : ι → Module.End R H.low.Ch} (hz : ∀ i, IsHom 0 (z i)) {a : ι → R} {ω : ι → Fix R q (X.one S (univ R (τ σ))).Ch}
    (e : ∀ i, ∃ y, ω i = a i • ω₀ + d y) : Sim R (fun x => ∑ i, Fix.map J (tms H _ (ω i) (z i x))) fun x => h.ν _ (i₀ (∑ i, a i • z i x)) := by
  simp only [map_sum]
  refine .sum _ fun i => ?_
  obtain ⟨y, e⟩ := e i
  have s := ((sim_tms_of_eq_smul_add_d h.ok e).left (Fix.isHom_map I.j.hom)).right (hz i)
  have t := I.sim.symm.right (F := a i • z i) ((hz i).smul (ord_low h.ok).dg (a i))
  exact s.trans t

variable (k : IsKroneckerKernelImage (algebraMap R (Cyc R q)) κ κ')
include k

theorem zeta (bd : HasBdry κ' S n b (algebraMap R _ c)) (cl : IsClassFn S la) :
    Sim R (fun x => X.zeta S (kernel κ _ _) la (H.high 1 {b}) (i₀ x)) fun x => i₀ (c • X.zeta S (kernel κ n n) (bv S la κ) H.low x) := by
  obtain ⟨ι, _, z, g, hz, eq, s⟩ := h.zeta_J I.j k bd cl I.top.deg I.top.cycle
  have hE := (ord_low h.ok).dg
  have hb : IsHom 0 fun x => c • X.zeta S (kernel κ n n) (bv S la κ) H.low x := by simp only [eq]; exact .sum fun i _ => (hz i).smul hE _
  refine I.cancel hE ((h.quo σ).goodLow.isRed.projective h.cyc) (deg K * n + r : ℕ) (hom_comp ((ord_high h.ok _).hom κ cl) I.hom)
    (hom_comp (f := c • X.zeta S (kernel κ n n) (bv S la κ) H.low) I.hom hb) ?_
  refine (((I.sim.left (h.isHom_zetaOnDerivedInvariants κ' cl _)).trans s).trans (I.sum hz (a := fun i => zetaOne κ S fun y => la (g i * y)) fun i => ?_)).congr
    (fun x => h.ν_zeta k cl _) fun x => congrArg (fun y => h.ν _ (i₀ y)) (eq x)
  have := RankOneChains.zeta_inv X h.ok.lev h.ch h.basis κ' (cls_map (cls_shift cl (g i)) (algebraMap R (Cyc R q))) I.top.1
  rwa [one_map k h.ok.lev h.ok.nil (cls_shift cl (g i)), AlgHom.commutes] at this

theorem words (hc : Caps σ τ cY) (po : RankOneChains.IsPolar p S la) : ∃ c₁ : Fin (r + 1) → Module.End (Cyc R q) (X.one S (univ R (τ σ))).Ch,
    (∀ a, RankOneChains.IsCap X S _ (τ a) 1 (c₁ a)) ∧ ∀ (m : ℕ) (l : List (Fin (r + 1))), ∀ ω ∈ DifferentialGrading.X (rk S), d ω = 0 → ∃ (η : _) (z : Module.End R H.low.Ch),
      CyclicPatchedModules.deg η = m + l.length ∧ IsHom 0 z ∧
      Sim R (fun x => zetaOnDerivedInvariants S κ' la (Fix.map J (Fix.act m (tms H _ (Fix.map (l.map c₁).prod ω) x)))) fun x => h.ν _ ((η.map cY).prod (i₀ (z x))) := by
  choose c₁ F i₁ h₁ hF sν sZ sJ using h.cap_J I.j hc κ' po.cls
  refine ⟨c₁, i₁, fun m l ω mem cy => ?_⟩
  have hE := (ord_low h.ok).dg
  obtain ⟨η, z, e, hz, s⟩ : ∃ (η : _) (z : Module.End R H.low.Ch), CyclicPatchedModules.deg η = l.length ∧ IsHom 0 z ∧
      Sim R (fun x => zetaOnDerivedInvariants S κ' la (Fix.map J (tms H _ (Fix.map (l.map c₁).prod ω) x))) fun x => h.ν _ ((η.map cY).prod (i₀ (z x))) := by
    induction l with
    | nil =>
      obtain ⟨c, bd⟩ := exists_bdry k h.ok.nil S n b
      obtain ⟨ι, _, z, g, hz, -, s⟩ := h.zeta_J I.j k bd po.cls mem cy
      choose a ha using fun i => I.top.gen _ (RankOneChains.isInv_zeta X h.ok.lev h.ch h.basis κ' (polar_map h.ok.lev po (algebraMap R _) (g i)) mem cy)
      refine ⟨[], ∑ i, a i • z i, rfl, ?_⟩
      rw [LinearMap.coe_sum, Finset.sum_fn]
      exact ⟨.sum fun i _ => (hz i).smul hE _, s.trans (I.sum hz ha)⟩
    | cons a l ih =>
      obtain ⟨η, z, e, hz, s⟩ := ih
      have w := Fix.isHom_map (hom_prod (e := fun _ => 1) (l := l) fun i _ => h₁ i)
      have c : d (Fix.map (l.map c₁).prod ω) = 0 := by rw [w.comm, cy, map_zero]
      exact ⟨some a :: η, z, by rw [deg_cons, e]; exact add_comm _ _, hz, ((((sJ a _ _ (w.deg mem) c).symm.left (h.isHom_zetaOnDerivedInvariants κ' po.cls _)).trans
        (((sZ a).right (Fix.isHom_map I.j.hom)).right (isHom_tms h.ok (w.deg mem) c))).trans (s.left (hF a))).trans
          ((((sν a).right (h.hom_word hc η)).right I.hom).right hz)⟩
  obtain ⟨η', a, e', t⟩ := h.act_ν hc m
  have o := ord_high I.j.ok {b}
  refine ⟨η' ++ η, a • z, by rw [← e, ← e']; simp [CyclicPatchedModules.deg], hz.smul hE a,
    ((s.left (Fix.isHom_act o.dg h.cyc m)).trans (((t.right (h.hom_word hc η)).right I.hom).right hz)).congr (fun x => ?_) fun x => ?_⟩
  · simp only [Fix.map_act ((ord_low I.j.ok).dg.tensor (ord_one I.j.ok).dg) o.dg I.j.hom.deg, zetaOnDerivedInvariants,
      Fix.map_act o.dg o.dg (o.hom κ' (cls_map po.cls (algebraMap R (Cyc R q)))).deg, Int.negOnePow_even _ (X.even_deg.mul_right n).natCast, Int.negOnePow_zero,
      Units.val_one, one_pow, one_smul]
  · simp only [List.map_append, List.prod_append, Module.End.mul_apply, LinearMap.smul_apply, map_smul]

theorem pole (hc : Caps σ τ cY) {Bd} (ex : ExactAbove H.low.Ch Bd) {la'} (po : RankOneChains.IsPolar p S la) (po' : RankOneChains.IsPolar p S la') (l : List ((Af K)ˣ → R))
    (cl : ∀ x ∈ l, IsClassFn S x) : ∃ k : List (CyclicPatchedModules.Cap r) → (H.high 1 .univ).Ch →ₗ[R] H.low.Ch, (∀ η, IsHom (CyclicPatchedModules.deg η - (deg K * n + r : ℕ)) (k η)) ∧
      ∀ N > Bd + deg K * n + 2 * r, Sim R (fun x => X.zeta S (kernel κ _ _) la _ ((l.map (X.zeta S (kernel κ _ _) · (H.high 1 {b}))).prod
        (X.zeta S (kernel κ _ _) la' _ (inc _ _ x)))) fun x => ∑ η ∈ CyclicPatchedModules.words r N, (η.map cY).prod (i₀ (k η x)) := by
  have o := ord_high h.ok {b}
  have hW := (ord_high h.ok .univ).dg
  have pr := (h.red σ .univ).projective h.cyc
  have le := Set.empty_subset ({b} : Set Bool)
  have rz {la} (cl : IsClassFn S la) := (comm_res h.ok le).zeta (o.std κ cl) le_rfl
  obtain ⟨f, ef, hf, z⟩ : ∃ f : (H.high 1 .univ).Ch →ₗ[R] (H.high 1 {b}).Ch, (∀ x, (l.map (X.zeta S (kernel κ _ _) · (H.high 1 {b}))).prod
      (X.zeta S (kernel κ _ _) la' _ (inc _ _ x)) = f x) ∧ IsHom 0 f ∧ Sim R (fun x => h.ν ∅ (inc _ _ (f x))) fun _ => 0 := by
    induction l with
    | nil =>
      refine ⟨X.zeta S (kernel κ _ _) la' _ ∘ₗ inc _ _, fun _ => rfl, hom_comp (o.hom κ po'.cls) (comm_res h.ok (Set.subset_univ _)).hom,
        (Sim.of (Zeta.pole h.ok h.ch h.retr (isKernel κ _ _) po'.cls po'.kills)).congr (fun x => ?_) fun _ => rfl⟩
      have : inc _ (H.high 1 ∅) ∘ₗ inc (H.high 1 .univ) (H.high 1 {b}) = inc _ _ := Sys.hom_ext fun s _ f m => by
        rw [LinearMap.comp_apply, (isMap_res (Set.subset_univ _)).map_of m, (isMap_res (Set.subset_univ _)).map_of m]
        exact ((isMap_res le).map_of (by exact m)).trans (by simp)
      rw [LinearMap.comp_apply, rz po'.cls, ← this]; rfl
    | cons a l ih =>
      obtain ⟨ca, cl⟩ := List.forall_mem_cons.1 cl
      obtain ⟨f, ef, hf, z⟩ := ih cl
      exact ⟨X.zeta S (kernel κ _ _) a _ ∘ₗ f, fun x => congrArg (X.zeta S (kernel κ _ _) a _) (ef x), hom_comp (o.hom κ ca) hf,
        (z.left (h.isHom_zetaOnDerivedInvariants κ' ca _)).congr (fun x => by rw [LinearMap.comp_apply, rz ca, h.ν_zeta k ca]) fun _ => (map_zero _).symm⟩
  simp only [ef]
  obtain ⟨e, he, s⟩ := fix_lift h.cyc (ord_edge I.j.ok b).dg (h.red σ {b}).up (h.red σ ∅).up hW (h.red σ ∅).proj (X.exact_rel (End.allow_mono le))
    (hom_comp (h.hom_ν _) hf) (z.congr (fun x => (h.red σ _).map_norm h.cyc (h.red σ ∅) (fun x => ((h.quo σ).res le x).symm) (f x)) fun _ => rfl)
  obtain ⟨c₁, i₁, wd⟩ := I.words k hc po
  obtain ⟨ι, _, m, w, ω, g, P, t⟩ := RankOneChains.expand X h.ok.lev h.ch h.basis H h.ok i₁ (e := -(deg K * n : ℕ)) (B := Bd + deg K * n + r + 1) (fun m l => ex m (by omega)) hW
    (hom_comp (Fix.isHom_map (hom_end I.j.ok b)) he)
  choose η z dη hz sz using fun i => wd (m i) (w i) (ω i) (P i).2.2.1 (P i).2.2.2.1
  have hg (i) : IsHom (CyclicPatchedModules.deg (η i) - (deg K * n + r : ℕ)) (z i ∘ₗ g i) := hom_comp (hz i) (P i).2.2.2.2 (by rw [dη]; omega)
  replace s := ((s.trans ((sim_fix _ _ I.j.sim).right he)).trans ((Sim.of t).left (Fix.isHom_map I.j.hom))).left (h.isHom_zetaOnDerivedInvariants κ' po.cls _)
  simp only [map_sum] at s
  replace s := I.cancel hW pr (g := ∑ i, (((η i).map cY).prod ∘ₗ i₀) ∘ₗ z i ∘ₗ g i) 0 (hom_comp (o.hom κ po.cls) hf)
    (by rw [LinearMap.coe_sum, Finset.sum_fn]; exact .sum fun i _ => hom_comp (hom_comp (h.hom_word hc _) I.hom rfl) (hg i))
    ((s.trans (.sum _ fun i => (sz i).right (P i).2.2.2.2)).congr (fun x => h.ν_zeta k po.cls _) fun x => by rw [LinearMap.sum_apply, map_sum]; rfl)
  refine ⟨fun a => ∑ i with η i = a, z i ∘ₗ g i, fun a => ?_, fun N lt => s.congr (fun _ => rfl) fun x => ?_⟩
  · simp only [LinearMap.coe_sum, Finset.sum_fn]
    exact .sum fun i m => (Finset.mem_filter.1 m).2 ▸ hg i
  · simp only [LinearMap.sum_apply, map_sum]
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := η) (t := CyclicPatchedModules.words r N) (fun i _ => (Set.Finite.mem_toFinset _).2 ?_) _)
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i m => by rw [(Finset.mem_filter.1 m).2]; rfl
    · have := length_le (η i); have := dη i; have := (P i).1; have := (P i).2.1
      change (η i).length ≤ N; omega

end ArtinAllFields.Zeta.FrameConstruction.Modp.IsBase

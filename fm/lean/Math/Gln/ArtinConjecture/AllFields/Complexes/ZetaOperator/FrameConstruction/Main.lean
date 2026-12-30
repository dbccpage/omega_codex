import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.FiveComplexes
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.PolarMap
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLiftBoundary
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
open scoped CategoryTheory ArtinAllFields.CyclicPatchedModules
open CyclicPatchedModules (mat Cap capDeg ParameterIdeal spanPSupIU)
variable {p n q r : ℕ} [Fact p.Prime] {K A R R' : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R'] [Algebra ℤ_[p] R'] {X : Side p K} {S T : Set (Pl K)} {la : (Af K)ˣ → A}

structure Setup (κ : X.KroneckerData A) (H : Hyp n A X S) (δ : (Af K)ˣ →* Aˣ) (U : Fin (r + 1) → A) (τ : Fin (r + 1) → Chr q K) (ψ : Fin (r + 1) → Chr p K) (b : Bool) (Bd : ℕ) where
  (R₁ R₂ : Type)
  [ring₁ : CommRing R₁] [ring₂ : CommRing R₂] [alg₁ : Algebra ℤ_[p] R₁] [alg₂ : Algebra ℤ_[p] R₂]
  (φ₁ : A →+* R₁) (φ₂ : A →+* R₂) (φ : R₁ →+* R₂) (H₁ : Hyp n R₁ X S) (H₂ : Hyp n R₂ X S)
  (w₁ : H.W →ₛₗ[φ₁] H₁.W) (w₂ : H.W →ₛₗ[φ₂] H₂.W) (w : H₁.W →ₛₗ[φ] H₂.W) (κ₁ : X.KroneckerData R₁) (κ₂ : X.KroneckerData R₂) (u : Fin (r + 1) → Kˣ) (σ : Fin (r + 1))
  params : U = params S δ u
  ker₁ : RingHom.ker φ₁ = ParameterIdeal U
  ker₂ : RingHom.ker φ₂ = spanPSupIU p U
  surj : Function.Surjective φ₂
  φ_comp : ∀ x, φ (φ₁ x) = φ₂ x
  w_comp : ∀ x, w (w₁ x) = w₂ x
  k₁ : IsKroneckerKernelImage φ₁ κ κ₁
  k₂ : IsKroneckerKernelImage φ₂ κ κ₂
  q₁ : Quo H H₁ δ 1 w₁
  q₂ : Quo H H₂ δ 1 w₂
  hom : Hom H₁ H₂ 1 1 w
  modp : Modp H₂ u σ τ ψ
  low : ExactAbove H₂.low.Ch Bd
  control : ∃ B, ExactAbove (H₂.high 1 {b}).Ch B
  coact : ∀ a, ∃ (Δ : A →+* Cyc R₂ q) (F : (H.high δ {b}).Ch →ₛₗ[Δ] ((H₂.ext q).high (univ R₂ (τ a)) {b}).Ch), IsHom 0 F ∧
    (∀ x, H₂.red (τ a) {b} (F x) = change w₂ _ _ x) ∧ (∀ x, Cyc.aug R₂ q (Δ x) = φ₂ x) ∧ ∀ a', Δ (U a') = if a = a' then per R₂ q 0 else 0

attribute [instance] Setup.ring₁ Setup.ring₂ Setup.alg₁ Setup.alg₂
variable [NeZero q] {κ : X.KroneckerData A} {H : Hyp n A X S} {δ : (Af K)ˣ →* Aˣ} {U : Fin (r + 1) → A} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} {Bd : ℕ}

structure Data (G : Given K A) (P : Setup κ H δ U τ ψ G.b Bd) where
  {k : Skel G} {m₀ : Model k ⊥ (.id A) κ H δ} {m₁ : Model k (ParameterIdeal U) P.φ₁ P.κ₁ P.H₁ 1} {m₂ : Model k (spanPSupIU p U) P.φ₂ P.κ₂ P.H₂ 1} {c : Bool → P.R₁ˣ}
  {m : P.H₂.low.Ch →ₗ[P.R₂] (P.H₂.high 1 .univ).Ch} {cB : ∀ s, Cap r → Module.End P.R₂ (P.H₂.edge 1 (s == G.b)).Ch}
  {cW : Cap r → Module.End P.R₂ (P.H₂.high 1 .univ).Ch} {cY : Cap r → Module.End P.R₂ (P.H₂.high 1 {G.b}).Ch}
  {aug : ∀ s, CyclicPatchedModules.Mat (k.B s) G.E} {Θ : CyclicPatchedModules.Mat k.W G.E} {i₀ : CyclicPatchedModules.Mat G.E G.Y} {capB : ∀ s, Cap r → CyclicPatchedModules.Mat (k.B s) (k.B s)} {capW : Cap r → CyclicPatchedModules.Mat k.W k.W}
  {capY : Cap r → CyclicPatchedModules.Mat G.Y G.Y}
  o₁ : m₀.Above m₁ P.w₁
  o₂ : m₀.Above m₂ P.w₂
  hB : ∀ s, EdgeCaps P.σ τ (cB s)
  hW : Caps P.σ τ cW
  hY : Caps P.σ τ cY
  hm : IsHom (deg K * n + r : ℕ) m
  base : ∃ ω J, P.modp.IsBase ω (inc _ (P.H₂.high 1 {G.b}) ∘ₗ m) J
  mirror : ∀ η, CyclicPatchedModules.deg η = r → Sim P.R₂ (fun x => P.H₂.theta (kernel P.κ₂ _ _) ((η.map cW).prod (m x)))
    fun x => ∑ a, CyclicPatchedModules.alt (some a :: η) • X.zeta S (kernel P.κ₂ n n) (fun x => ((ψ a x).toAdd.val : P.R₂)) P.H₂.low x
  rep_augmentation : ∀ s, Rep (m₁.B s) m₁.E (deg K * n : ℕ) (aug s) ⇑((c s).val • P.H₁.aug _)
  rΘ : Rep m₁.W m₁.E (deg K * n : ℕ) Θ (P.H₁.theta (kernel P.κ₁ _ _))
  ri : Rep m₂.E m₂.Y (-(deg K * n : ℕ) - r) i₀ (inc _ _ ∘ₗ m)
  rB : ∀ s i, Rep (m₂.B s) (m₂.B s) (capDeg i) (capB s i) (cB s i)
  rW : ∀ i, Rep m₂.W m₂.W (capDeg i) (capW i) (cW i)
  rY : ∀ i, Rep m₂.Y m₂.Y (capDeg i) (capY i) (cY i)
  edge : ∀ s, Sim P.R₁ (fun x => P.H₁.theta (kernel P.κ₁ _ _) (endIn P.H₁ 1 (s == G.b) x))
    fun x => X.zeta S (kernel P.κ₁ n n) (fun x => if s == G.b then 1 else (eps p .univ P.R₁ x⁻¹ : P.R₁)) P.H₁.low ((c s).val • P.H₁.aug _ x)

variable {G : Given K A}

theorem exists_data (P : Setup κ H δ U τ ψ G.b Bd) {E : Red H.low.Ch ⊥ (.id A) G.E} {Y : Red (H.high δ {G.b}).Ch ⊥ (.id A) G.Y}
    (tE : Twisted S κ (G.χ / eps p .univ A) G.oE E) (tY : Twisted S κ G.χ G.oY Y) : ∃ D : Data G P, D.m₀.E = E ∧ D.m₀.Y = Y := by
  obtain ⟨k, m₀, e⟩ := exists_model P.q₁ tE tY
  have fg : (ParameterIdeal U).FG := Submodule.fg_span (Set.finite_range U)
  obtain ⟨m₁, o₁⟩ := m₀.push P.q₁ P.k₁ P.ker₁ fg
  obtain ⟨m₂, o₂⟩ := m₀.push P.q₂ P.k₂ P.ker₂ ((Submodule.fg_span_singleton _).sup fg)
  choose cB hB using fun s => P.modp.exists_edgeCaps (s == G.b)
  obtain ⟨cW, hW⟩ := P.modp.exists_caps .univ
  obtain ⟨cY, hY⟩ := P.modp.exists_caps {G.b}
  obtain ⟨m, hm, ⟨ω, J, I⟩, mi⟩ := P.modp.exists_base P.κ₂ P.control hW
  choose c hc using fun s => theta_edge P.κ₁ m₁.ok (s == G.b)
  choose aug rep_augmentation using fun s => (m₁.B s).exists_rep m₁.E (f := (c s).val • P.H₁.aug _) ((hom_aug m₁.ok _).smul m₁.E.dg _).deg (deg K * n : ℕ)
  obtain ⟨Θ, rΘ⟩ := m₁.W.exists_rep m₁.E (isHom_theta m₁.ok (isKernel P.κ₁ _ _)).2.deg (deg K * n : ℕ)
  obtain ⟨i₀, ri⟩ := m₂.E.exists_rep m₂.Y I.hom.deg (-(deg K * n : ℕ) - r)
  choose capB rB using fun s i => (m₂.B s).exists_rep (m₂.B s) (P.modp.hom_edgeCap (hB s) i).deg (capDeg i)
  choose capW rW using fun i => m₂.W.exists_rep m₂.W (P.modp.hom_cap hW i).deg (capDeg i)
  choose capY rY using fun i => m₂.Y.exists_rep m₂.Y (P.modp.hom_cap hY i).deg (capDeg i)
  exact ⟨⟨o₁, o₂, hB, hW, hY, hm, ⟨ω, J, I⟩, mi, rep_augmentation, rΘ, ri, rB, rW, rY, fun s => (Sim.of (hc s)).congr (fun _ => rfl) fun _ => map_smul _ _ _⟩, e⟩

namespace Data
variable {P : Setup κ H δ U τ ψ G.b Bd} (D : Data G P)

abbrev frame : CyclicPatchedModules.Frame r G.E G.Y := ⟨D.k.W, D.k.B, D.k.incl, D.k.proj, D.aug, D.Θ, D.i₀, D.capB, D.capW, D.capY⟩

theorem over_change : Over D.m₁.E D.m₂.E (change P.w _ _) := fun i x => by rw [D.o₁.E, D.o₂.E, P.q₁.low.comp P.hom.low P.q₂.low P.w_comp]

theorem rΘ₂ : Rep D.m₂.W D.m₂.E (deg K * n : ℕ) D.Θ (P.H₂.theta (kernel P.κ₂ _ _)) :=
  D.rΘ.push (x := change P.w _ _) (fun i x => by rw [D.o₁.W, D.o₂.W, (P.q₁.high _).comp (P.hom.high _) (P.q₂.high _) P.w_comp]) D.over_change (by
    rw [show kernel P.κ₂ n (n + 1) = fun s U => P.φ (kernel P.κ₁ _ _ s U) from funext₂ fun _ _ => by rw [P.k₁, P.k₂, P.φ_comp]]
    exact theta_change ⟨P.φ, alg_map D.m₁.ok.nil P.φ⟩ D.m₁.ok D.m₂.ok P.hom.types P.w P.hom.π (isKernel P.κ₁ _ _))

theorem exists_unit_rep_aug_second (s) : ∃ c : P.R₂ˣ, Rep (D.m₂.B s) D.m₂.E (deg K * n : ℕ) (D.aug s) fun x => c.val • P.H₂.aug _ x :=
  ⟨Units.map P.φ.toMonoidHom (D.c s), (D.rep_augmentation s).push (x := change P.w _ _)
    (fun i x => by rw [D.o₁.B s, D.o₂.B s, (P.q₁.edge _).comp (P.hom.edge _) (P.q₂.edge _) P.w_comp]) D.over_change fun x => by
      simp only [LinearMap.smul_apply, map_smulₛₗ, P.hom.aug]; rfl⟩

theorem deriv (a) : ∃ Δ : Derivation ℤ A (A ⧸ spanPSupIU p U), (∀ b, Δ (U b) = if a = b then 1 else 0) ∧ CyclicPatchedModules.IsDeriv Δ (D.capY (some a)) := by
  obtain ⟨Δ, F, hF, e, au, va⟩ := P.coact a
  obtain ⟨d, hd⟩ := exists_deriv P.modp.cyc P.surj P.ker₂ au
  have re := P.modp.red a {G.b}
  refine ⟨d, fun b => ?_, isDeriv (a := D.m₀.Y) re (fun y z => ?_) hF (fun i x => (D.o₂.Y i x).trans (e _).symm) (fun _ m => P.ker₂.ge m)
    (fun x y => (hd x y).1) (D.hY (some a)) (D.rY (some a))⟩
  · have z : P.φ₂ (U b) = 0 := P.ker₂.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨b, rfl⟩))
    split_ifs with h
    exacts [(hd _ 1).2 ⟨1, by simp [va, z, h]⟩, (hd _ 0).2 ⟨0, by simp [va, z, h]⟩]
  · have := re.proj
    obtain ⟨x, rfl⟩ := P.modp.cyc.exact z
    rw [re.smul, P.modp.cyc.aug_per, zero_smul]

theorem laws : D.frame.Laws p U (deg K * n : ℕ) (fun s => G.oE.Z S fun x => (if s = G.b then (eps p .univ A x : A) else 1) * G.χ x⁻¹)
    fun a => G.oE.Z S fun x => ((ψ a x).toAdd.val : A) * G.χ x⁻¹ := by
  obtain ⟨ω, J, I⟩ := D.base
  have nil := D.m₀.ok.nil
  have cl (s) := cls_map (cls_eps X D.m₀.ok.lev nil) fun e => if s = G.b then e.val else 1
  refine ⟨fun s => (D.rep_augmentation s).isChainMap_of_rep ((hom_aug D.m₁.ok _).smul D.m₁.E.dg _), D.rΘ.isChainMap_of_rep (isHom_theta D.m₁.ok (isKernel P.κ₁ _ _)).2, D.ri.isChainMap_of_rep I.hom,
    fun s i => (D.rB s i).isChainMap_of_rep (P.modp.hom_edgeCap (D.hB s) i), fun i => (D.rW i).isChainMap_of_rep (P.modp.hom_cap D.hW i), fun i => (D.rY i).isChainMap_of_rep (P.modp.hom_cap D.hY i),
    fun i => ?_, fun i => ?_, D.deriv, fun a => ?_, ?_, fun s => ?_, ?_, fun η e => ?_⟩
  · exact ((D.rW i).comp (D.m₂.incl false)).null ((D.m₂.incl false).comp (D.rB false i)) (P.modp.cap_endIn (D.hB false) D.hW i).symm
  · exact ((D.rY i).comp D.m₂.proj).null (D.m₂.proj.comp (D.rW i)) (P.modp.cap_res D.hW D.hY i).symm
  · exact ((Rep.id (D.m₀.B true)).smul (U a)).null₀ ((sim_unit D.m₀.ok _ (P.modp.basis.unit a)).congr (fun x => congrArg (· • x) (congrFun P.params a)) fun _ => rfl)
  · obtain ⟨pt, hp, s⟩ := exists_point D.m₁.ok (true == G.b)
    replace hp : IsHom _ ⇑((D.c true)⁻¹.val • pt) := hp.smul (D.m₁.B true).dg _
    obtain ⟨F, k⟩ := D.m₁.E.exists_rep (D.m₁.B true) hp.deg (-(deg K * n : ℕ))
    exact ⟨F, k.isChainMap_of_rep hp, ((D.rep_augmentation true).comp k).null (.id _) (s.congr (fun x => by
      simp only [LinearMap.smul_apply, map_smul, smul_smul, Units.inv_mul, Units.mul_inv, one_smul]) fun _ => rfl)⟩
  · refine (D.rΘ.comp (D.m₁.incl s)).null ((D.m₁.letter nil (cl s) _ fun x => ?_).comp (D.rep_augmentation s)) (D.edge s)
    by_cases h : s = G.b <;> simp [h, eps_map nil]
  · refine (D.ri.comp (D.m₂.letter nil (cl false) 1 fun x => ?_)).null₀ (I.down P.κ₂)
    split_ifs <;> simp [eps_map nil, eps_one X P.modp.ch]
  · have hm := hom_comp (e := (deg K * n : ℕ)) (P.modp.hom_word D.hW η) D.hm
    obtain ⟨F, k⟩ := D.m₂.E.exists_rep D.m₂.W hm.deg (-(deg K * n : ℕ))
    have dz (a) := (D.m₂.letter nil (cls_map (P.modp.basis.cls a) fun y => (y.toAdd.val : A)) (fun x => ((ψ a x).toAdd.val : P.R₂)) fun x => by
      rw [eps_one X P.modp.ch, Units.val_one, mul_one, map_natCast]).zsmul (CyclicPatchedModules.alt (some a :: η))
    exact ⟨F, k.isChainMap_of_rep hm, (D.m₂.proj.comp k).null ((Rep.word D.rY η).comp D.ri)
      ((Sim.prod (P.modp.hom_cap D.hW) (P.modp.hom_cap D.hY) (P.modp.cap_res D.hW D.hY) η).right D.hm),
      (D.ri.comp (((D.rΘ₂.comp k).cast 0).sub (.sum .univ dz))).null₀
        (((D.mirror η e).left I.hom).imp fun _ h x => (sub_zero _).trans ((map_sub _ _ _).trans (h x)))⟩

theorem isBdry (f : D.frame.FrameOperator) {e : P.H₁.low.Ch → P.H₁.low.Ch} {y w b} (rE : Rep D.m₁.E D.m₁.E 0 (mat f.onE) e) (rY : Rep D.m₁.Y D.m₁.Y 0 (mat f.onX) y)
    (rW : Rep D.m₁.W D.m₁.W 0 (mat f.onW) w) (rB : Rep (D.m₁.B false) (D.m₁.B false) 0 (mat (f.onB false)) b) (lin : ∀ (a : P.R₁) x, e (a • x) = a • e x)
    (hi : ∀ x, endIn P.H₁ 1 _ (b x) = w (endIn P.H₁ 1 _ x)) (hp : ∀ x, inc _ _ (w x) = y (inc _ _ x))
    (s : Sim P.R₁ (fun x => P.H₁.aug _ (b x)) fun x => e (P.H₁.aug _ x)) : f.IsBdry U (deg K * n : ℕ) :=
  ⟨(D.m₁.incl false).inter rB rW (.of_eq hi), D.m₁.proj.inter rW rY (.of_eq hp),
    (D.rep_augmentation false).inter rB rE ((s.smul D.m₁.E.dg (D.c false).val).congr (fun _ => rfl) fun _ => lin _ _)⟩

abbrev zetaFrameOperator (T : Set (Pl K)) (la : (Af K)ˣ → A) : D.frame.FrameOperator := ⟨G.oE.Z T (bdLetter κ T G.χ la), G.oY.Z T la, D.k.oW.Z T la, fun s => (D.k.oB s).Z T la⟩

theorem isBdry_zeta {c : A} (bd : HasBdry P.κ₁ S n (false == G.b) (P.φ₁ c)) (lev : IsLev p T) (le : S ⊆ T) (cl : IsClassFn T la) :
    CyclicPatchedModules.Frame.FrameOperator.IsBdry U (deg K * n : ℕ) { D.zetaFrameOperator T la with onE := c • G.oE.Z T (bdLetter κ T G.χ la) : D.frame.FrameOperator } := by
  have c' := cls_map (cls_mul D.m₁.tY.cls le cl) P.φ₁
  have z := ((ord_high D.m₁.ok .univ).mono lev le).std P.κ₁ c'
  exact D.isBdry _ ((D.m₁.bd D.m₀.ok.nil P.k₁ lev le cl).hsmul c) (D.m₁.tY.zeta lev le cl) (D.m₁.tW.zeta lev le cl) ((D.m₁.tB false).zeta lev le cl)
    (fun a x => by simp only [map_smul]; exact smul_comm _ _ _) ((comm_endIn D.m₁.ok _).zeta z le) ((comm_res D.m₁.ok (Set.subset_univ _)).zeta z le) (aug_zeta D.m₁.ok bd lev le c')

theorem isBdry_hecke {v} (hv : v ∉ S) (i) : CyclicPatchedModules.Frame.FrameOperator.IsBdry (Φ := D.frame) U (deg K * n : ℕ)
    ⟨G.oE.T v (i + 1) - (G.χ (unif v) : A) • G.oE.T v i, G.oY.T v (i + 1), D.k.oW.T v (i + 1), fun s => (D.k.oB s).T v (i + 1)⟩ := by
  have := X.totallyComplex
  have e : (eps p .univ A (unif v)⁻¹ : A) = Ideal.absNorm v.asIdeal := by
    rw [map_inv]; exact Units.inv_eq_of_mul_eq_one_right (eps_unif .univ (fun m => hv (D.m₀.ok.lev.wild m)) trivial)
  refine D.isBdry _ ((D.m₁.tE.hecke hv _).hsub ((D.m₁.tE.hecke hv _).hsmul _)) (D.m₁.tY.hecke hv _) (D.m₁.tW.hecke hv _) ((D.m₁.tB false).hecke hv _)
    (fun a x => ?_) (fun x => ?_) (fun x => ?_) (.of_eq fun x => ?_) <;>
  simp only [map_smul, (comm_endIn D.m₁.ok _).hecke hv, (comm_res D.m₁.ok (Set.subset_univ _)).hecke hv, aug_hecke D.m₁.ok hv, div_val, e, map_mul, map_natCast] <;> module

theorem isZeta (cl : IsClassFn S la) : (D.zetaFrameOperator S la).IsZeta p U (deg K * n : ℕ) := by
  have lev := D.m₀.ok.lev
  have nil := D.m₀.ok.nil
  have c₀ := cls_mul D.m₁.tY.cls le_rfl cl
  have c₂ := cls_map c₀ P.φ₂
  have z := (ord_high D.m₀.ok .univ).std κ c₀
  have W := D.m₂.tW.zeta lev le_rfl cl
  have Y := D.m₂.tY.zeta lev le_rfl cl
  have B (s) := (D.m₂.tB s).zeta lev le_rfl cl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_, fun s i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (((D.m₀.tB s).zeta lev le_rfl cl).seq (D.m₀.incl s)).ext ((D.m₀.incl s).seq (D.m₀.tW.zeta lev le_rfl cl)) ((comm_endIn D.m₀.ok _).zeta z le_rfl)
  · exact ((D.m₀.tW.zeta lev le_rfl cl).seq D.m₀.proj).ext (D.m₀.proj.seq (D.m₀.tY.zeta lev le_rfl cl)) ((comm_res D.m₀.ok (Set.subset_univ _)).zeta z le_rfl)
  · obtain ⟨c, bd⟩ := exists_bdry P.k₁ nil S n (s == G.b)
    exact ⟨c, c.isUnit, (D.rep_augmentation s).inter ((D.m₁.tB s).zeta lev le_rfl cl) ((D.m₁.bd nil P.k₁ lev le_rfl cl).hsmul c.val)
      (((aug_zeta D.m₁.ok bd lev le_rfl (cls_map c₀ P.φ₁)).smul D.m₁.E.dg (D.c s).val).congr (fun _ => rfl) fun x => by
        simp only [LinearMap.smul_apply, map_smul]; exact smul_comm _ _ _)⟩
  · obtain ⟨ω, J, I⟩ := D.base
    obtain ⟨κ', k⟩ := exists_isKroneckerKernelImage P.κ₂ D.m₂.ok.nil (algebraMap _ (Cyc P.R₂ q))
    obtain ⟨c, bd⟩ := exists_bdry (φ := (algebraMap _ (Cyc P.R₂ q)).comp P.φ₂) (κ := κ) (κ' := κ') (fun _ _ _ _ => by rw [k, P.k₂]; rfl) nil S n G.b
    exact ⟨c, c.isUnit, D.ri.inter ((D.m₂.bd nil P.k₂ lev le_rfl cl).hsmul c.val) Y (I.zeta k (c := P.φ₂ c) bd c₂).symm⟩
  · exact (D.rB s i).inter (B s) (B s) (((P.modp.quo _).goodEdge _).cap_zeta P.modp.cyc (D.hB s i) P.κ₂ c₂).symm
  · exact (D.rW i).inter W W (((P.modp.quo _).goodHigh _).cap_zeta P.modp.cyc (D.hW i) P.κ₂ c₂).symm
  · exact (D.rY i).inter Y Y (((P.modp.quo _).goodHigh _).cap_zeta P.modp.cyc (D.hY i) P.κ₂ c₂).symm

theorem isPolar {bound : ℤ → ℕ} (hb : ∀ i, i.natAbs + Bd + deg K * n + 2 * r < bound i) {la'} (cl : IsClassFn S la) (cl' : IsClassFn S la')
    (po : RankOneChains.IsPolar p S fun x => P.φ₂ (la x * G.χ x)) (po' : RankOneChains.IsPolar p S fun x => P.φ₂ (la' x * G.χ x)) (l : List ((Af K)ˣ → A)) (hl : ∀ x ∈ l, IsClassFn S x) :
    (D.zetaFrameOperator S la * (l.map (D.zetaFrameOperator S)).prod * D.zetaFrameOperator S la').IsPolar p U (deg K * n : ℕ) bound := by
  have lev := D.m₀.ok.lev
  have c₂ {la : (Af K)ˣ → A} (cl : IsClassFn S la) := cls_map (cls_mul D.m₁.tY.cls le_rfl cl) P.φ₂
  refine ⟨fun s => ?_, ?_⟩
  · have w (l : List ((Af K)ˣ → A)) (hl : ∀ x ∈ l, IsClassFn S x) : ∃ F : Module.End P.R₂ (P.H₂.edge 1 (s == G.b)).Ch, IsHom 0 F ∧
        Rep (D.m₂.B s) (D.m₂.B s) 0 (mat ((l.map (D.zetaFrameOperator S)).prod.onB s)) F := by
      induction l with
      | nil => exact ⟨1, IsHom.id, .id _⟩
      | cons a l ih =>
        obtain ⟨ca, hl⟩ := List.forall_mem_cons.1 hl
        obtain ⟨F, hF, k⟩ := ih hl
        exact ⟨_, hom_comp ((ord_edge D.m₂.ok _).hom P.κ₂ (c₂ ca)) hF, k.seq ((D.m₂.tB s).zeta lev le_rfl ca)⟩
    obtain ⟨F, hF, rF⟩ := w (la :: l) (List.forall_mem_cons.2 ⟨cl, hl⟩)
    obtain ⟨k, hk, e⟩ := P.modp.polar_edge (D.hB s) P.κ₂ po'
    obtain ⟨c, ra⟩ := D.exists_unit_rep_aug_second s
    replace hk (η) : IsHom ((deg K * n : ℕ) + CyclicPatchedModules.deg η) ⇑(c⁻¹.val • F ∘ₗ k η) := (hom_comp hF (hk η) (add_zero _)).smul (D.m₂.B s).dg _
    choose M rM using fun η => D.m₂.E.exists_rep (D.m₂.B s) (hk η).deg (-(deg K * n : ℕ) - CyclicPatchedModules.deg η)
    refine ⟨M, fun η => (rM η).isChainMap_of_rep (hk η), (((D.m₂.tB s).zeta lev le_rfl cl').seq rF).null_sum
      (fun η => (((rM η).comp ra).comp (Rep.word (D.rB s) η)).cast 0) fun i => ?_⟩
    obtain ⟨t, st, e⟩ := e (bound i)
    refine ⟨_, st.left hF, fun x m => ?_⟩
    simp only [e (-i) (by have := hb i; omega) x m, map_sum, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul, Units.inv_mul, Units.mul_inv, one_smul]
  · have w : Rep D.m₂.Y D.m₂.Y 0 (mat (l.map (D.zetaFrameOperator S)).prod.onX)
        ((l.map fun la x => P.φ₂ (la x * G.χ x)).map (X.zeta S (kernel P.κ₂ _ _) · (P.H₂.high 1 {G.b}))).prod := by
      induction l with
      | nil => exact .id _
      | cons a l ih => exact (ih (List.forall_mem_cons.1 hl).2).seq (D.m₂.tY.zeta lev le_rfl (List.forall_mem_cons.1 hl).1)
    obtain ⟨ω, J, I⟩ := D.base
    obtain ⟨κ', k⟩ := exists_isKroneckerKernelImage P.κ₂ D.m₂.ok.nil (algebraMap _ (Cyc P.R₂ q))
    obtain ⟨k, hk, e⟩ := I.pole k D.hY P.low po po' (l.map fun la x => P.φ₂ (la x * G.χ x)) (by rw [List.forall_mem_map]; exact fun a m => c₂ (la := a) (hl a m))
    choose M rM using fun η => D.m₂.W.exists_rep D.m₂.E (hk η).deg ((deg K * n : ℕ) + r - CyclicPatchedModules.deg η)
    exact ⟨M, fun η => (rM η).isChainMap_of_rep (hk η), (D.m₂.proj.seq ((D.m₂.tY.zeta lev le_rfl cl').seq (w.seq (D.m₂.tY.zeta lev le_rfl cl)))).null_sum
      (fun η => (((Rep.word D.rY η).comp D.ri).comp (rM η)).cast 0) fun i => ⟨_, e (bound i) (by have := hb i; omega), fun _ _ => rfl⟩⟩

include D in
theorem framed {bound : ℤ → ℕ} (hb : ∀ i, i.natAbs + Bd + deg K * n + 2 * r < bound i) {c : A} (bd : HasBdry P.κ₁ S n (false == G.b) (P.φ₁ c)) :
    Framed κ S n G.χ U ψ G.b c bound G.oE G.oY := by
  have po {la : (Af K)ˣ → A} (h : RankOneChains.IsPolar p S fun x => Ideal.Quotient.mk (spanPSupIU p U) (la x)) : RankOneChains.IsPolar p S fun x => P.φ₂ (la x) := by
    have := polar_map D.m₀.ok.lev h (Ideal.Quotient.lift _ P.φ₂ fun _ m => P.ker₂.ge m) 1
    simp only [one_mul] at this; exact this
  exact ⟨D.frame, D.m₀.isSplit (P.q₁.goodHigh _).good.1, D.laws, ⟨D.zetaFrameOperator S, fun _ cl => ⟨D.isZeta cl, rfl, rfl⟩, fun _ _ l a b => D.isPolar hb a.1 b.1 (po a.2) (po b.2) l⟩,
    fun T lev le la cl => ⟨_, D.isBdry_zeta bd lev le cl, rfl, rfl⟩, fun v hv i => ⟨_, D.isBdry_hecke hv i, rfl, rfl⟩⟩

end ArtinAllFields.Zeta.FrameConstruction.Data

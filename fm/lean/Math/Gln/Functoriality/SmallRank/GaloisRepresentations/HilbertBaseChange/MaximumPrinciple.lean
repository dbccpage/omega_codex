import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace HilbertGaloisRepresentation.HeckeMaximumPrinciple
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem fin_T : {δ : GLw w 2 ⧸ KOs w 2 | δ.out ∈ HeckeDoubleCoset₂ w 2 1}.Finite := by
  have := (LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 2) 1).2
  simpa only [mem_T_iff] using this

variable (w) in
def TT : Finset (GLw w 2 ⧸ KOs w 2) := (fin_T (w := w)).toFinset

theorem mem_TT {δ : GLw w 2 ⧸ KOs w 2} : δ ∈ TT w ↔ δ.out ∈ HeckeDoubleCoset₂ w 2 1 := by simp [TT]

theorem card_TT : (TT w).card = qw w + 1 := by
  have h1 := finsum_Tset_eq_sum_subspaces (w := w) (N := 2) (j := 1) (by omega) (M := ℕ) (fun _ => 1)
  have h2 := sum_map_tailProjection (k := kw w) (m := 1) (fun _ => (1 : ℕ)) 1
  have e1 : subspacesOfDimPred (kw w) 1 1 = {⊥} := by
    ext S
    simp only [mem_subspacesOfDimPred, Finset.mem_singleton]
    constructor
    · intro h; exact Submodule.finrank_eq_zero.1 (by omega)
    · rintro rfl; simp
  have e2 : subs (kw w) 1 1 = {⊤} := by
    ext S
    simp only [mem_subspacesOfDim_iff, Finset.mem_singleton]
    constructor
    · intro h; exact Submodule.eq_top_of_finrank_eq (by simp [h])
    · rintro rfl; simp
  rw [e1, e2] at h2
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_singleton, pow_one, card_residueField_eq] at h1 h2
  rw [finsum_eq_sum_of_support_subset _ (s := TT w) (fun δ h => by
    simp only [Function.mem_support] at h
    by_contra h'
    exact h (if_neg (fun e => h' (mem_TT.2 e))))] at h1
  rw [Finset.sum_congr rfl (fun δ hδ => if_pos (mem_TT.1 hδ))] at h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
  simp only [show 2 - 1 = 1 from rfl] at h1
  have h3 : (subs (kw w) 2 1).card = 1 + qw w := by simpa using h2
  omega

theorem eq_of_sum {ι : Type} (s : Finset ι) (g : ι → ℂ) {v c : ℂ} (hc : ‖c‖ = 1) (hv : v ≠ 0)
    (hb : ∀ j ∈ s, ‖g j‖ ≤ ‖v‖) (hs : ∑ j ∈ s, g j = s.card * c * v) : ∀ j ∈ s, g j = c * v := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc
  have he : c * v ≠ 0 := mul_ne_zero hc0 hv
  set r : ι → ℂ := fun j => g j / (c * v) with hr
  have nb : ∀ j ∈ s, ‖r j‖ ≤ 1 := fun j hj => by
    simp only [hr, norm_div, norm_mul, hc, one_mul]
    exact div_le_one_of_le₀ (hb j hj) (norm_nonneg _)
  have sr : ∑ j ∈ s, r j = s.card := by
    simp only [hr, ← Finset.sum_div, hs]
    field_simp
  have sre : ∑ j ∈ s, (1 - (r j).re) = 0 := by
    rw [Finset.sum_sub_distrib, ← Complex.re_sum, sr]
    simp
  have nn : ∀ j ∈ s, 0 ≤ 1 - (r j).re := fun j hj =>
    sub_nonneg.2 ((Complex.re_le_norm _).trans (nb j hj))
  intro j hj
  have r1 : (r j).re = 1 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 sre j hj
    linarith
  have r2 : (r j).im = 0 := by
    have h := nb j hj
    have h2 : ‖r j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r j)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, r1] at h2
    nlinarith
  have : r j = 1 := Complex.ext r1 r2
  simpa [hr, div_eq_one_iff_eq he] using this

variable {Γ : Type} [Group Γ]

structure MaximumPrincipleData (f : Γ → ℂ) (i : GLw w 2 →* Γ) (c : ℂ) : Prop where
  nc : ‖c‖ = 1
  maximalCompactInvariant : ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x
  t1 : ∀ x, ∑ δ ∈ TT w, f (x * i δ.out) = ((qw w : ℂ) + 1) * c * f x
  t2 : ∀ x, f (x * i (zs w 2)) = c ^ 2 * f x
  fin : (Set.range f).Finite

def Mx (f : Γ → ℂ) (i : GLw w 2 →* Γ) (x : Γ) : Prop := f x ≠ 0 ∧ ∀ h, ‖f (x * i h)‖ ≤ ‖f x‖

variable {f : Γ → ℂ} {i : GLw w 2 →* Γ} {c : ℂ}

theorem Mx.of {x : Γ} (hx : Mx f i x) {a : GLw w 2} {s : ℂ} (hs : ‖s‖ = 1) (e : f (x * i a) = s * f x) :
    Mx f i (x * i a) := by
  have n : ‖f (x * i a)‖ = ‖f x‖ := by rw [e, norm_mul, hs, one_mul]
  refine ⟨fun h => hx.1 (norm_eq_zero.1 (by rw [← n, h, norm_zero])), fun h => ?_⟩
  rw [n, mul_assoc, ← map_mul]
  exact hx.2 _

namespace MaximumPrincipleData
variable (P : MaximumPrincipleData f i c)
include P

theorem c0 : c ≠ 0 := fun e => by have := P.nc; simp [e] at this

theorem step {x : Γ} (hx : Mx f i x) {a : GLw w 2} (ha : a ∈ HeckeDoubleCoset₂ w 2 1) : f (x * i a) = c * f x := by
  obtain ⟨k, hk, e⟩ := out_mk (K := KOs w 2) a
  have hm : ((a : GLw w 2 ⧸ KOs w 2)) ∈ TT w := mem_TT.2 (by rw [e]; exact LocalHeckeLift.mul_mem_Tset_right hk ha)
  have := eq_of_sum (TT w) (fun δ => f (x * i δ.out)) P.nc hx.1 (fun δ _ => hx.2 _)
    (by rw [P.t1 x, card_TT]; push_cast; ring) _ hm
  simp only [e, map_mul] at this
  rwa [← mul_assoc, P.maximalCompactInvariant k hk] at this

theorem z_inv (x : Γ) : f (x * i (zs w 2)⁻¹) = (c ^ 2)⁻¹ * f x := by
  have := P.t2 (x * i (zs w 2)⁻¹)
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
  rw [this, inv_mul_cancel_left₀ (pow_ne_zero _ P.c0)]

theorem step_inv {x : Γ} (hx : Mx f i x) {a : GLw w 2} (ha : a ∈ HeckeDoubleCoset₂ w 2 1) : f (x * i a⁻¹) = c⁻¹ * f x := by
  have hb : zs w 2 * a⁻¹ ∈ HeckeDoubleCoset₂ w 2 1 := (inv_T (N := 2) (j := 1) (by omega) a⁻¹).1 (by simpa using ha)
  have e : a⁻¹ = (zs w 2 * a⁻¹) * (zs w 2)⁻¹ := by rw [zs_mul_comm]; group
  rw [e, map_mul, ← mul_assoc, P.z_inv, P.step hx hb, ← mul_assoc]
  congr 1
  have := P.c0
  field_simp

variable (f i c) in
def H : Subgroup (GLw w 2) where
  carrier := {h | ∃ n : ℤ, Valued.v h.val.det = WithZero.exp (-n) ∧
    ∀ x, Mx f i x → f (x * i h) = c ^ n * f x ∧ f (x * i h⁻¹) = c ^ (-n) * f x}
  one_mem' := ⟨0, by simp, fun x _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    have nz : ∀ k : ℤ, ‖c ^ k‖ = 1 := fun k => by rw [norm_zpow, P.nc, _root_.one_zpow]
    refine ⟨n + m, ?_, fun x hx => ?_⟩
    · rw [Units.val_mul, det_mul, map_mul, hn, hm, ← WithZero.exp_add]; congr 1; ring
    · have x1 := Mx.of hx (nz n) (ha x hx).1
      have x2 := Mx.of hx (nz (-m)) (hb x hx).2
      constructor
      · rw [map_mul, ← mul_assoc, (hb _ x1).1, (ha x hx).1, ← mul_assoc, zpow_add₀ P.c0, mul_comm (c ^ n)]
      · rw [_root_.mul_inv_rev, map_mul, ← mul_assoc, (ha _ x2).2, (hb x hx).2, ← mul_assoc, ← zpow_add₀ P.c0]
        congr 2; ring
  inv_mem' := by
    rintro a ⟨n, hn, ha⟩
    refine ⟨-n, ?_, fun x hx => ?_⟩
    · have e : Valued.v a.val.det * Valued.v (a⁻¹).val.det = 1 := by
        rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel]; simp
      rw [hn] at e
      have e2 : WithZero.exp n * WithZero.exp (-n) = 1 := by rw [← WithZero.exp_add]; simp
      rw [neg_neg]
      calc _ = (WithZero.exp n * WithZero.exp (-n)) * Valued.v (a⁻¹).val.det := by rw [e2, one_mul]
        _ = _ := by rw [mul_assoc, e, mul_one]
    · simpa [inv_inv] using And.comm.1 (ha x hx)

theorem K_H {k : GLw w 2} (hk : k ∈ KOs w 2) : k ∈ H f i c P :=
  ⟨0, by simpa using v_det_K hk, fun x _ => ⟨by simp [P.maximalCompactInvariant k hk], by simpa using P.maximalCompactInvariant _ (inv_mem hk) x⟩⟩

theorem T_H {a : GLw w 2} (ha : a ∈ HeckeDoubleCoset₂ w 2 1) : a ∈ H f i c P :=
  ⟨1, by simpa using v_det_T (N := 2) (j := 1) (by omega) ha, fun x hx =>
    ⟨by simpa using P.step hx ha, by simpa using P.step_inv hx ha⟩⟩

variable (w) in
def DiagonalTorusEmbedding : (Ew E w)ˣ →* GLw w 2 where
  toFun := LocalHeckeLift.dj 1
  map_one' := Units.ext (by rw [LocalHeckeLift.partialDiagonal_val]; ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply])
  map_mul' := LocalHeckeLift.dj_map_mul 1

theorem D_H (x : (Ew E w)ˣ) : DiagonalTorusEmbedding w x ∈ H f i c P := by
  have hx : Valued.v x.val ≠ 0 := by simp
  set n : ℤ := -WithZero.log (Valued.v x.val) with hn
  have e : Valued.v x.val = WithZero.exp (-n) := by rw [hn, neg_neg, WithZero.exp_log hx]
  have hp : DiagonalTorusEmbedding w (pw w) ∈ H f i c P := P.T_H (diagUniformizer_mem_heckeDoubleCoset 1)
  have hy : Valued.v (x * (pw w) ^ (-n)).val = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, e, valuation_uniformizer₃, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have : x = (x * (pw w) ^ (-n)) * (pw w) ^ n := by group
  rw [this, map_mul, map_zpow]
  exact mul_mem (P.K_H (LocalHeckeLift.partialDiagonal_mem_integral 1 hy)) (zpow_mem hp n)

theorem diagonal_mem_H (t : Fin 2 → (Ew E w)ˣ) : SymplecticTransfer.dg t ∈ H f i c P := by
  have hP : SymplecticTransfer.permGL (Ew E w) (Equiv.swap (0 : Fin 2) 1) ∈ KOs w 2 := by
    rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.permGL_mem _
  set Q := SymplecticTransfer.permGL (Ew E w) (Equiv.swap (0 : Fin 2) 1)
  have hY : (Q⁻¹ * DiagonalTorusEmbedding w (t 1) * Q).val = diagonal ![1, (t 1).val] := by
    refine Matrix.ext fun a b => ?_
    rw [mul_assoc, SymplecticTransfer.permGL_inv_mul, SymplecticTransfer.mul_permGL]
    show (LocalHeckeLift.dj 1 (t 1) : GLw w 2).val _ _ = _
    rw [LocalHeckeLift.partialDiagonal_val]
    fin_cases a <;> fin_cases b <;> simp
  have : SymplecticTransfer.dg t = DiagonalTorusEmbedding w (t 0) * (Q⁻¹ * DiagonalTorusEmbedding w (t 1) * Q) := by
    refine Units.ext ?_
    rw [Units.val_mul, hY]
    show (SymplecticTransfer.dg t).val = (LocalHeckeLift.dj 1 (t 0) : GLw w 2).val * _
    rw [LocalHeckeLift.partialDiagonal_val, diagonal_mul_diagonal]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [SymplecticTransfer.dg]
  rw [this]
  exact mul_mem (P.D_H _) (mul_mem (mul_mem (inv_mem (P.K_H hP)) (P.D_H _)) (P.K_H hP))

theorem H_top (g : GLw w 2) : g ∈ H f i c P := by
  obtain ⟨k, hk, t, k', hk', rfl⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL g
  rw [← LocalHeckeLift.kos_eq] at hk hk'
  exact mul_mem (mul_mem (P.K_H hk) (P.diagonal_mem_H t)) (P.K_H hk')

theorem act {x : Γ} (hx : Mx f i x) (h : GLw w 2) : Mx f i (x * i h) := by
  obtain ⟨n, -, e⟩ := P.H_top h
  exact Mx.of hx (by rw [norm_zpow, P.nc, _root_.one_zpow]) (e x hx).1

theorem apply_mul_eq_of_max_of_det_eq_one {x : Γ} (hx : Mx f i x) {h : GLw w 2} (hd : h.val.det = 1) : f (x * i h) = f x := by
  obtain ⟨n, hn, e⟩ := P.H_top h
  rw [hd, map_one] at hn
  have : n = 0 := by
    have := WithZero.exp_injective (hn.symm.trans (by simp : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0))
    omega
  simpa [this] using (e x hx).1

theorem det (y : Γ) {h : GLw w 2} (hd : h.val.det = 1) : f (y * i h) = f y := by
  by_cases hy : ∃ h', f (y * i h') ≠ 0
  · obtain ⟨h', hh'⟩ := hy
    have hf : (Set.range fun g => ‖f (y * i g)‖).Finite :=
      (P.fin.image (‖·‖)).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨h₀, rfl⟩, hm⟩ := Set.exists_max_image _ id hf ⟨_, ⟨h', rfl⟩⟩
    have hx : Mx f i (y * i h₀) := by
      refine ⟨fun e => hh' ?_, fun g => ?_⟩
      · have := hm _ ⟨h', rfl⟩
        simp only [id, e, norm_zero] at this
        exact norm_le_zero_iff.1 this
      · have := hm _ ⟨h₀ * g, rfl⟩
        simpa [mul_assoc] using this
    have := P.act hx h₀⁻¹
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at this
    exact P.apply_mul_eq_of_max_of_det_eq_one this hd
  · simp only [not_exists, not_not] at hy
    have := hy 1
    rw [map_one, mul_one] at this
    rw [hy, this]
end MaximumPrincipleData
end HilbertGaloisRepresentation.HeckeMaximumPrinciple
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

variable (w) in
abbrev un : Ew E w := (SymplecticTransfer.unif w).val

theorem uniformizer_ne_zero₁₃ : un w ≠ 0 := (SymplecticTransfer.unif w).ne_zero

variable (w) in
def eta : GLw w 2 := ⟨!![0, 1; un w, 0], !![0, (un w)⁻¹; 1, 0], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃]⟩

variable (w) in
def zu : GLw w 2 := ⟨!![un w, 0; 0, un w], !![(un w)⁻¹, 0; 0, (un w)⁻¹], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃], by
    simp [Matrix.mul_fin_two, Matrix.one_fin_two, uniformizer_ne_zero₁₃]⟩

theorem eta_sq : eta w * eta w = zu w :=
  Units.ext (by simp [eta, zu, Matrix.mul_fin_two])

theorem zu_mul_comm (g : GLw w 2) : zu w * g = g * zu w := by
  refine Units.ext ?_
  simp only [Units.val_mul, zu]
  rw [Matrix.eta_fin_two g.val]
  simp [Matrix.mul_fin_two, mul_comm]

theorem mul_zu_comm (g : GLw w 2) : g * zu w = zu w * g := (zu_mul_comm g).symm

theorem conj_val (k : GLw w 2) : (eta w * k * (eta w)⁻¹).val =
    !![k.val 1 1, k.val 1 0 / un w; k.val 0 1 * un w, k.val 0 0] := by
  have e : ((eta w)⁻¹).val = !![0, (un w)⁻¹; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, e]
  show !![0, 1; un w, 0] * k.val * _ = _
  rw [Matrix.eta_fin_two k.val]
  simp [Matrix.mul_fin_two, uniformizer_ne_zero₁₃, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem conj_inv (k : GLw w 2) : (eta w)⁻¹ * k * eta w = eta w * k * (eta w)⁻¹ := by
  have h : (eta w * eta w) * k = k * (eta w * eta w) := by rw [eta_sq, zu_mul_comm]
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc (eta w) (eta w) k,  h]

theorem conj_det (g k : GLw w 2) : (g * k * g⁻¹).val.det = k.val.det := by
  have : g.val.det * (g⁻¹).val.det = 1 := by rw [← det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm g.val.det, mul_assoc, this, mul_one]

theorem norm_uniformizer_eq_inv_qv : ‖un w‖ = (SymplecticTransfer.qv w)⁻¹ := SymplecticTransfer.norm_unif w

theorem conj_I {k : GLw w 2} (hk : k ∈ AutomorphicRepresentationsGL.Iw w 2) : eta w * k * (eta w)⁻¹ ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  obtain ⟨h1, h2⟩ := SimpleTraceFormula.Iw.mem_I.1 hk
  obtain ⟨h3, h4⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 h1
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have hc : ‖k.val 1 0‖ ≤ (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.norm_lt_one_iff _).1 (h2 1 0 (by simp))
  have hb : ‖k.val 0 1‖ ≤ 1 := h3 0 1
  have q1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  have c01 : ‖k.val 1 0 / un w‖ ≤ 1 := by
    rw [norm_div, norm_uniformizer_eq_inv_qv]
    exact div_le_one_of_le₀ hc (inv_pos.2 q0).le
  have c10 : ‖k.val 0 1 * un w‖ < 1 := by
    rw [norm_mul, norm_uniformizer_eq_inv_qv]
    exact (mul_le_of_le_one_left (inv_pos.2 q0).le hb).trans_lt q1
  refine SimpleTraceFormula.Iw.mem_I.2 ⟨SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, by rw [conj_det, h4]⟩, fun a b e => ?_⟩
  · rw [conj_val]
    fin_cases a <;> fin_cases b
    · exact h3 1 1
    · exact c01
    · exact c10.le
    · exact h3 0 0
  · have e' : a = 1 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := e'
    rw [conj_val]
    exact c10

theorem mem_I_iff {k : GLw w 2} (hk : k ∈ KOs w 2) : (eta w)⁻¹ * k * eta w ∈ KOs w 2 ↔ k ∈ AutomorphicRepresentationsGL.Iw w 2 := by
  rw [conj_inv, LocalHeckeLift.kos_eq]
  constructor
  · intro h
    have h1 : ‖k.val 1 0 / un w‖ ≤ 1 := by
      have := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).1 0 1
      rwa [conj_val] at this
    have q1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
    have q0 : (0 : ℝ) < (SymplecticTransfer.qv w)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)
    rw [norm_div, norm_uniformizer_eq_inv_qv, div_le_one q0] at h1
    rw [LocalHeckeLift.kos_eq] at hk
    refine SimpleTraceFormula.Iw.mem_I.2 ⟨hk, fun a b e => ?_⟩
    have e' : a = 1 ∧ b = 0 := by omega
    obtain ⟨rfl, rfl⟩ := e'
    exact h1.trans_lt q1
  · intro h
    exact SimpleTraceFormula.Iw.I_le (conj_I h)

theorem valuation_uniformizer_eq_exp_neg_one : Valued.v (un w) = WithZero.exp (-1 : ℤ) := by
  have q1 : (1 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
  have n1 : ‖un w‖ < 1 := by rw [norm_uniformizer_eq_inv_qv]; exact inv_lt_one_of_one_lt₀ q1
  have v1 : Valued.v (CC.pw w).val < 1 := by
    rw [CC.valuation_uniformizer₃, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have p1 : ‖(CC.pw w).val‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 v1
  have p2 : ‖(CC.pw w).val‖ ≤ ‖un w‖ := by rw [norm_uniformizer_eq_inv_qv]; exact (SymplecticTransfer.norm_lt_one_iff _).1 p1
  have n0 : ‖un w‖ ≠ 0 := norm_ne_zero_iff.2 uniformizer_ne_zero₁₃
  have p3 : Valued.v ((CC.pw w).val / un w) ≤ 1 := (LocalHeckeLift.nv' _).1 (by
    rw [norm_div]; exact div_le_one_of_le₀ p2 (norm_nonneg _))
  have hv : Valued.v (un w) ≠ 0 := by simp [uniformizer_ne_zero₁₃]
  have u1 : Valued.v (un w) < 1 := Valued.toNormedField.norm_lt_one_iff.1 n1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v (un w) = WithZero.exp n := ⟨_, (WithZero.exp_log hv).symm⟩
  rw [map_div₀, CC.valuation_uniformizer₃, hn, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp] at p3
  rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp] at u1
  rw [hn]
  congr 1
  omega

variable (w) in
def sw : GLw w 2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
  by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

theorem sw_mem_KO : sw w ∈ IntegralGLSet w 2 := by
  have h : ∀ a b, Valued.v ((sw w).val a b) ≤ 1 := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [sw]
  have h' : (sw w)⁻¹ = sw w := inv_eq_of_mul_eq_one_left (Units.ext (by simp [sw, Matrix.mul_fin_two, Matrix.one_fin_two]))
  exact ⟨h, by rw [h']; exact h⟩

theorem eta_T : eta w ∈ HeckeDoubleCoset₂ w 2 1 := by
  refine ⟨sw w, sw_mem_KO, 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), un w, valuation_uniformizer_eq_exp_neg_one, ?_⟩
  have hd : Matrix.diagonal (fun i : Fin 2 => if i.val < 1 then un w else 1) = !![un w, 0; 0, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  show !![0, 1; un w, 0] = !![0, 1; 1, 0] * _ * (1 : Matrix (Fin 2) (Fin 2) (Ew E w))
  rw [mul_one, hd]
  simp [Matrix.mul_fin_two]

variable (w) in
abbrev IwahoriCosetSpace : Type := KOs w 2 ⧸ (AutomorphicRepresentationsGL.Iw w 2).subgroupOf (KOs w 2)

variable (w) in
def fw (k : IwahoriCosetSpace w) : GLw w 2 ⧸ KOs w 2 := ((k.out.1 * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2)

theorem fw_injective₂ : Function.Injective (fw w) := by
  intro a b e
  have h := QuotientGroup.eq.1 e
  have h' : (eta w)⁻¹ * (a.out.1⁻¹ * b.out.1) * eta w ∈ KOs w 2 := by
    convert h using 1; group
  have hm := (mem_I_iff (mul_mem (inv_mem a.out.2) b.out.2)).1 h'
  rw [← a.out_eq, ← b.out_eq]
  exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using hm)

theorem fw_mk_eq_mul_eta {k : GLw w 2} (hk : k ∈ KOs w 2) :
    fw w ((⟨k, hk⟩ : KOs w 2) : IwahoriCosetSpace w) = ((k * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2) := by
  obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw w 2).subgroupOf (KOs w 2)) (⟨k, hk⟩ : KOs w 2)
  have hc : c.1.1 ∈ AutomorphicRepresentationsGL.Iw w 2 := Subgroup.mem_subgroupOf.1 c.2
  refine QuotientGroup.eq.2 ?_
  have := (mem_I_iff (inv_mem c.1.2)).2 (inv_mem hc)
  rw [e]
  convert this using 1
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
  group

theorem fw_out_mem_Tset (k : IwahoriCosetSpace w) : (fw w k).out ∈ HeckeDoubleCoset₂ w 2 1 := by
  obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) (k.out.1 * eta w)
  show Quotient.out ((k.out.1 * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2) ∈ _
  erw [e]
  exact LocalHeckeLift.mul_mem_Tset_right hc (LocalHeckeLift.mul_mem_Tset_left k.out.2 eta_T)

instance : Finite (IwahoriCosetSpace w) := Finite.of_injective (β := TT w) (fun k => ⟨fw w k, mem_TT.2 (fw_out_mem_Tset k)⟩)
  fun _ _ e => fw_injective₂ (congrArg Subtype.val e)

instance : Fintype (IwahoriCosetSpace w) := Fintype.ofFinite _

theorem TT_eq : TT w = Finset.univ.image (fw w) := by
  ext δ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_TT]
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, e⟩ := LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset h (eta_T (w := w))
    refine ⟨((⟨u, hu⟩ : KOs w 2) : IwahoriCosetSpace w), ?_⟩
    rw [fw_mk_eq_mul_eta, ← QuotientGroup.out_eq' δ, e]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hv)
  · rintro ⟨k, rfl⟩
    exact fw_out_mem_Tset k

theorem card_iwahori_cosets_eq_qw_add_one : Fintype.card (IwahoriCosetSpace w) = qw w + 1 := by
  rw [← card_TT (w := w), TT_eq, Finset.card_image_of_injective _ fw_injective₂, Finset.card_univ]

section hecke
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w 2 →* Module.End ℂ V} {y : V}

theorem hecke_T_one_eq_sum_iwahori_cosets (hy : y ∈ subgroupFixedVectors (KOs w 2) ρ) :
    hk (KOs w 2) ρ (HeckeIndicator₂ w 2 1) y = ∑ k : IwahoriCosetSpace w, ρ (k.out.1 * eta w) y := by
  rw [LocalHeckeLift.heckeOperator_eq_finsum (LocalHeckeLift.heckeFunction_heckeIndicator 1), finsum_eq_sum_of_support_subset (s := TT w) _ (fun δ h => by
    simp only [Function.mem_support] at h
    by_contra h'
    refine h ?_
    rw [show HeckeIndicator₂ w 2 1 δ.out = 0 from Set.indicator_of_notMem (fun e => h' (mem_TT.2 e)) _, zero_smul]),
    TT_eq, Finset.sum_image fun _ _ _ _ e => fw_injective₂ e]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) (k.out.1 * eta w)
  rw [show HeckeIndicator₂ w 2 1 (fw w k).out = 1 from Set.indicator_of_mem (fw_out_mem_Tset k) _, one_smul]
  show ρ (Quotient.out ((k.out.1 * eta w : GLw w 2) : GLw w 2 ⧸ KOs w 2)) y = _
  erw [e]
  exact Hk.fix_mul hy _ hc

theorem zu_mem_Tset : zu w ∈ HeckeDoubleCoset₂ w 2 2 := by
  refine ⟨1, (LocalHeckeLift.mem_kos _).1 (one_mem _), 1, (LocalHeckeLift.mem_kos _).1 (one_mem _), un w, valuation_uniformizer_eq_exp_neg_one, ?_⟩
  have hd : Matrix.diagonal (fun i : Fin 2 => if i.val < 2 then un w else 1) = !![un w, 0; 0, un w] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  show !![un w, 0; 0, un w] = (1 : Matrix (Fin 2) (Fin 2) (Ew E w)) * _ * (1 : Matrix (Fin 2) (Fin 2) (Ew E w))
  rw [mul_one, one_mul, hd]

theorem hecke_T_two_eq_apply_zu (hy : y ∈ subgroupFixedVectors (KOs w 2) ρ) : hk (KOs w 2) ρ (HeckeIndicator₂ w 2 2) y = ρ (zu w) y := by
  rw [LocalHeckeLift.heckeOperator_eq_finsum (LocalHeckeLift.heckeFunction_heckeIndicator 2), finsum_eq_single _ ((zu w : GLw w 2) : GLw w 2 ⧸ KOs w 2) (fun δ h => ?_)]
  · obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 2) (zu w)
    have : Quotient.out ((zu w : GLw w 2) : GLw w 2 ⧸ KOs w 2) ∈ HeckeDoubleCoset₂ w 2 2 := by
      erw [e]; exact LocalHeckeLift.mul_mem_Tset_right hc zu_mem_Tset
    rw [show HeckeIndicator₂ w 2 2 _ = 1 from Set.indicator_of_mem this _, one_smul]
    show ρ (Quotient.out ((zu w : GLw w 2) : GLw w 2 ⧸ KOs w 2)) y = _
    erw [e]
    exact Hk.fix_mul hy _ hc
  · rw [show HeckeIndicator₂ w 2 2 δ.out = 0 from Set.indicator_of_notMem (fun hm => h ?_) _, zero_smul]
    obtain ⟨u, hu, v, hv, e⟩ := LocalHeckeLift.exists_eq_mul_mul_of_mem_Tset hm (zu_mem_Tset (w := w))
    rw [← QuotientGroup.out_eq' δ, e, mul_zu_comm u, mul_assoc]
    exact QuotientGroup.mk_mul_of_mem _ (mul_mem hu hv)
end hecke

theorem det_gen {S : Subgroup (GLw w 2)} (hK : KOs w 2 ≤ S) (hE : ∀ k ∈ KOs w 2, eta w * k * (eta w)⁻¹ ∈ S)
    {h : GLw w 2} (hd : h.val.det = 1) : h ∈ S := by
  have hK' : ∀ g, g ∈ SymplecticTransfer.IntegralGLSubgroup (F := E) w (Fin 2) → g ∈ S := fun g hg => hK (by rw [LocalHeckeLift.kos_eq]; exact hg)
  set w0 : GLw w 2 := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩ with hw0
  have w0K : w0 ∈ SymplecticTransfer.IntegralGLSubgroup (F := E) w (Fin 2) := SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    fin_cases a <;> fin_cases b <;> simp [w0], by simp [w0, Matrix.det_fin_two]⟩
  set P : Fin 2 → (Ew E w)ˣ := ![SymplecticTransfer.unif w, (SymplecticTransfer.unif w)⁻¹] with hP
  have hPS : SymplecticTransfer.dg P ∈ S := by
    have : SymplecticTransfer.dg P = w0 * (eta w * w0 * (eta w)⁻¹) := Units.ext (by
      rw [Units.val_mul, conj_val, SymplecticTransfer.diagonalGL_val]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [w0, P, Matrix.mul_apply, Fin.sum_univ_two, uniformizer_ne_zero₁₃, neg_div, Units.val_inv_eq_inv_val])
    rw [this]
    exact mul_mem (hK' _ w0K) (hE _ (by rw [LocalHeckeLift.kos_eq]; exact w0K))
  obtain ⟨k, hk, t, k', hk', e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL h
  obtain ⟨a0, u0, hu0, e0⟩ := SymplecticTransfer.exists_unif_zpow (t 0)
  obtain ⟨a1, u1, hu1, e1⟩ := SymplecticTransfer.exists_unif_zpow (t 1)
  have q1 : (1 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  have hs : a0 + a1 = 0 := by
    have h1 := congrArg (‖·‖) hd
    simp only [e, Units.val_mul, det_mul, norm_mul, (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk).2, (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk').2, one_mul, mul_one,
      SymplecticTransfer.det_diagonalGL₂, Fin.prod_univ_two, e0, e1, SymplecticTransfer.norm_unif_zpow, hu0, hu1, norm_one] at h1
    rw [← zpow_add₀ (SymplecticTransfer.residueCard_pos₃ w).ne', zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ w).le q1.ne'] at h1
    omega
  have ht : t = ![u0, u1] * P ^ a0 := by
    funext i
    fin_cases i
    · simp [e0, P, mul_comm]
    · simp [e1, P, mul_comm, show a1 = -a0 by omega, _root_.zpow_neg, _root_.inv_zpow']
  have hu : SymplecticTransfer.dg ![u0, u1] ∈ SymplecticTransfer.IntegralGLSubgroup (F := E) w (Fin 2) := SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    fin_cases a <;> fin_cases b <;> simp [SymplecticTransfer.diagonalGL_val, hu0, hu1], by simp [SymplecticTransfer.det_diagonalGL₂, hu0, hu1]⟩
  rw [e, ht, SymplecticTransfer.diagonalGL_mul₂, ← SymplecticTransfer.diagonalGLHom_apply (P ^ a0), map_zpow, SymplecticTransfer.diagonalGLHom_apply]
  exact mul_mem (mul_mem (hK' _ hk) (mul_mem (hK' _ hu) (zpow_mem hPS _))) (hK' _ hk')

theorem e_fact {k k' : GLw w 2} (hk : k ∈ KOs w 2) (hk' : k' ∈ KOs w 2) :
    ∃ κ ∈ KOs w 2, ∃ g : GLw w 2, g.val.det = 1 ∧ k * eta w * (k' * eta w) * κ = zu w * g := by
  set D := Matrix.GeneralLinearGroup.det (n := Fin 2) (R := Ew E w) with hD
  set d := D k * D k' with hdd
  have v1 : Valued.v d.val = 1 := by
    simp only [hdd, Units.val_mul, map_mul]
    rw [show (D k).val = k.val.det from rfl, show (D k').val = k'.val.det from rfl, v_det_K hk, v_det_K hk', one_mul]
  have v2 : Valued.v (d⁻¹).val = 1 := by simp [v1]
  refine ⟨LocalHeckeLift.dj 1 d⁻¹, LocalHeckeLift.partialDiagonal_mem_integral 1 v2, (zu w)⁻¹ * (k * eta w * (k' * eta w) * LocalHeckeLift.dj 1 d⁻¹), ?_, by group⟩
  have e1 : D (LocalHeckeLift.dj 1 d⁻¹) = d⁻¹ := Units.ext (by
    show (LocalHeckeLift.dj 1 d⁻¹ : GLw w 2).val.det = _
    rw [LocalHeckeLift.partialDiagonal_val, Matrix.det_diagonal, Fin.prod_univ_two]; simp)
  have e2 : D (zu w) = D (eta w) * D (eta w) := by rw [← eta_sq, map_mul]
  have : D ((zu w)⁻¹ * (k * eta w * (k' * eta w) * LocalHeckeLift.dj 1 d⁻¹)) = 1 := by
    apply Units.ext
    simp only [map_mul, map_inv, e1, e2]
    simp only [hdd, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one]
    field_simp
  exact congrArg Units.val this
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] (i : GLw w 2 →* Γ)

theorem rightTranslation_apply₅ (g : Γ) (f : Γ → ℂ) (x : Γ) : UnitarySimilitudeShimura.rt Γ g f x = f (x * g) := rfl

def trK (f : Γ → ℂ) (x : Γ) : ℂ := ∑ k : IwahoriCosetSpace w, f (x * i k.out.1)

theorem finsum_translate_eq_iwahoriTrace (f : Γ → ℂ) : (∑ᶠ k : IwahoriCosetSpace w, SymplecticTransfer.rt (i k.out.1) f) = trK i f := by
  rw [finsum_eq_sum_of_fintype]
  funext x
  simp [trK, SymplecticTransfer.rt, Finset.sum_apply]

def IsInvariantUnderMaximalCompact (f : Γ → ℂ) : Prop := ∀ k ∈ KOs w 2, ∀ x, f (x * i k) = f x

abbrev TT' (j : ℕ) : Module.End ℂ (Γ → ℂ) := hk (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i) (HeckeIndicator₂ w 2 j)

variable {i}

theorem IsInvariantUnderMaximalCompact.fix {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) : f ∈ subgroupFixedVectors (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i) :=
  Hk.mem_subgroupFixedVectors₂.2 fun a ha => funext fun x => hf a ha x

theorem IsInvariantUnderMaximalCompact.of_fix {f : Γ → ℂ} (hf : f ∈ subgroupFixedVectors (KOs w 2) ((UnitarySimilitudeShimura.rt Γ).comp i)) : IsInvariantUnderMaximalCompact i f :=
  fun a ha x => congrFun (Hk.mem_subgroupFixedVectors₂.1 hf a ha) x

theorem IsInvariantUnderMaximalCompact.T {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) (j : ℕ) : IsInvariantUnderMaximalCompact i (TT' i j f) :=
  IsInvariantUnderMaximalCompact.of_fix (Hk.heckeOperator_mem_fixedVectors₃ (LocalHeckeLift.heckeFunction_heckeIndicator j) hf.fix)

theorem T1_apply {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) (x : Γ) :
    TT' i 1 f x = ∑ k : IwahoriCosetSpace w, f (x * i (k.out.1 * eta w)) := by
  rw [TT', hecke_T_one_eq_sum_iwahori_cosets hf.fix]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [MonoidHom.comp_apply, rightTranslation_apply₅]

theorem T2_apply {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) (x : Γ) : TT' i 2 f x = f (x * i (zu w)) := by
  rw [TT', hecke_T_two_eq_apply_zu hf.fix]; rfl

theorem iwahoriTrace_translate_eta {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) : trK i (SymplecticTransfer.rt (i (eta w)) f) = TT' i 1 f := by
  funext x
  rw [T1_apply hf]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [SymplecticTransfer.rt, mul_assoc]

theorem iwahoriTrace_eq_smul_of_invariant {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) : trK i f = ((qw w : ℂ) + 1) • f := by
  funext x
  simp only [trK, fun k : IwahoriCosetSpace w => hf _ k.out.2 x, Finset.sum_const, Finset.card_univ, card_iwahori_cosets_eq_qw_add_one, Pi.smul_apply,
    smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

theorem iwahoriTrace_translate_eta_eta {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f) :
    trK i (SymplecticTransfer.rt (i (eta w)) (SymplecticTransfer.rt (i (eta w)) f)) = ((qw w : ℂ) + 1) • TT' i 2 f := by
  funext x
  have : ∀ k : IwahoriCosetSpace w, SymplecticTransfer.rt (i (eta w)) (SymplecticTransfer.rt (i (eta w)) f) (x * i k.out.1) = f (x * i (zu w)) := fun k => by
    simp only [SymplecticTransfer.rt, mul_assoc, ← map_mul, eta_sq, mul_zu_comm]
    rw [map_mul, ← mul_assoc, hf _ k.out.2]
  simp only [trK, this, Finset.sum_const, Finset.card_univ, card_iwahori_cosets_eq_qw_add_one, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    T2_apply hf]
  push_cast; ring

theorem e_mod (A : AddSubgroup ℂ) {f : Γ → ℂ} (hf : IsInvariantUnderMaximalCompact i f)
    (hD : ∀ x (g : GLw w 2), g.val.det = 1 → f (x * i g) - f x ∈ A) (x : Γ) :
    TT' i 1 (TT' i 1 f) x - ((qw w : ℂ) + 1) ^ 2 * TT' i 2 f x ∈ A := by
  rw [T1_apply (hf.T 1), T2_apply hf]
  simp only [T1_apply hf]
  have e : ((qw w : ℂ) + 1) ^ 2 * f (x * i (zu w)) = ∑ k : IwahoriCosetSpace w, ∑ k' : IwahoriCosetSpace w, f (x * i (zu w)) := by
    simp only [Finset.sum_const, Finset.card_univ, card_iwahori_cosets_eq_qw_add_one, nsmul_eq_mul]; push_cast; ring
  rw [e, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun k' _ => ?_
  obtain ⟨κ, hκ, g, hg, e⟩ := e_fact k.out.2 k'.out.2
  have e2 : i (k.out.1 * eta w) * i (k'.out.1 * eta w) * i κ = i (zu w) * i g := by
    rw [← map_mul, ← map_mul, ← map_mul, e]
  have : f (x * i (k.out.1 * eta w) * i (k'.out.1 * eta w)) = f (x * i (zu w) * i g) := by
    rw [← hf κ hκ, mul_assoc, mul_assoc, ← mul_assoc (i _), e2, mul_assoc]
  rw [this]
  exact hD _ g hg

theorem ihara (A : AddSubgroup ℂ) {Y Y' : Γ → ℂ} (hY : IsInvariantUnderMaximalCompact i Y) (hY' : IsInvariantUnderMaximalCompact i Y')
    (h : ∀ x, Y x + Y' (x * i (eta w)) ∈ A) :
    (∀ x (g : GLw w 2), g.val.det = 1 → Y (x * i g) - Y x ∈ A) ∧
      ∀ x (g : GLw w 2), g.val.det = 1 → Y' (x * i g) - Y' x ∈ A := by
  let S : (Γ → ℂ) → Subgroup (GLw w 2) := fun F =>
    { carrier := {g | ∀ x, F (x * i g) - F x ∈ A}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by
        have := A.add_mem (hb (x * i a)) (ha x)
        rw [sub_add_sub_cancel] at this
        rwa [map_mul, ← mul_assoc]
      inv_mem' := fun {a} ha x => by
        have := A.neg_mem (ha (x * i a⁻¹))
        rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub] at this }
  have K1 : ∀ F, IsInvariantUnderMaximalCompact i F → KOs w 2 ≤ S F := fun F hF k hk x => by
    show F (x * i k) - F x ∈ A
    rw [hF k hk, sub_self]; exact A.zero_mem
  refine ⟨fun x g hg => det_gen (K1 Y hY) (fun k hk z => ?_) hg x, fun x g hg => det_gen (K1 Y' hY') (fun k hk z => ?_) hg x⟩
  · have e : z * i (eta w * k * (eta w)⁻¹) * i (eta w) = z * i (eta w) * i k := by
      simp only [← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    have := A.sub_mem (h (z * i (eta w * k * (eta w)⁻¹))) (h z)
    rwa [e, hY' k hk, add_sub_add_right_eq_sub] at this
  · have e : z * i (eta w * k * (eta w)⁻¹) * i (eta w)⁻¹ = z * i (eta w)⁻¹ * i k := by
      rw [← conj_inv]; simp only [← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    have h1 := h (z * i (eta w * k * (eta w)⁻¹) * i (eta w)⁻¹)
    have h2 := h (z * i (eta w)⁻¹)
    rw [mul_assoc _ (i (eta w)⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one] at h1 h2
    have := A.sub_mem h1 h2
    rwa [e, hY k hk, add_sub_add_left_eq_sub] at this
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ]

theorem sum_translate {M : Type} [AddCommMonoid M] (F : GLw w 2 → M) (hF : ∀ g, ∀ j ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2, F (g * j) = F g)
    {c : GLw w 2} (hc : c ∈ KOs w 2) : ∑ k : IwahoriCosetSpace w, F (c * k.out.1) = ∑ k : IwahoriCosetSpace w, F k.out.1 := by
  let σ : IwahoriCosetSpace w ≃ IwahoriCosetSpace w := MulAction.toPerm (⟨c, hc⟩ : KOs w 2)
  have h : ∀ k : IwahoriCosetSpace w, F (c * k.out.1) = F (σ k).out.1 := fun k => by
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw (K := E) w 2).subgroupOf (KOs w 2)) (⟨c, hc⟩ * k.out : KOs w 2)
    have e' : σ k = ((⟨c, hc⟩ * k.out : KOs w 2) : IwahoriCosetSpace w) := by
      show (⟨c, hc⟩ : KOs w 2) • k = _
      conv_lhs => rw [← k.out_eq']
      rfl
    rw [e', e, Subgroup.coe_mul, Subgroup.coe_mul]
    exact (hF _ _ (Subgroup.mem_subgroupOf.1 j.2)).symm
  simp only [h]
  exact Equiv.sum_comp σ (fun k => F k.out.1)

structure Lc (i : GLw w 2 →* Γ) (p : Γ →* GLw w 2) (U : Subgroup Γ) : Prop where
  pa : ∀ h, p (i h) = h
  comm : ∀ h g, p g = 1 → Commute (i h) g
  pU : ∀ u ∈ U, p u ∈ KOs w 2
  iU : ∀ k ∈ KOs w 2, i k ∈ U

variable (w) in
def U' (p : Γ →* GLw w 2) (U : Subgroup Γ) : Subgroup Γ := U ⊓ (AutomorphicRepresentationsGL.Iw (K := E) w 2).comap p

variable {i : GLw w 2 →* Γ} {p : Γ →* GLw w 2} {U : Subgroup Γ} {Δ : Subgroup Γ}

theorem I_K {j : GLw w 2} (hj : j ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2) : j ∈ KOs w 2 := by
  rw [LocalHeckeLift.kos_eq]; exact SimpleTraceFormula.Iw.I_le hj

namespace Lc
variable (L : Lc i p U)
include L

theorem iI {j : GLw w 2} (hj : j ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2) : i j ∈ U' w p U :=
  ⟨L.iU j (I_K hj), by show p (i j) ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2; rw [L.pa]; exact hj⟩

theorem split {u : Γ} (hu : u ∈ U) : i (p u)⁻¹ * u ∈ U' w p U ∧ p (i (p u)⁻¹ * u) = 1 := by
  have h1 : p (i (p u)⁻¹ * u) = 1 := by rw [map_mul, L.pa, inv_mul_cancel]
  exact ⟨⟨mul_mem (L.iU _ (inv_mem (L.pU u hu))) hu, by show p (i (p u)⁻¹ * u) ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2; rw [h1]; exact one_mem _⟩, h1⟩

theorem U'_le : U' w p U ≤ U := inf_le_left

theorem mem_SK_iwahori_level_of_mem_SK {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ U) : f ∈ FormsOfLevel₃ Δ ℂ (U' w p U) :=
  ⟨hf.1, fun k hk x => hf.2 k (L.U'_le hk) x⟩

theorem invariant_of_mem_SK {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ U) : IsInvariantUnderMaximalCompact i f := fun k hk x => hf.2 _ (L.iU k hk) x

theorem iwahoriTrace_mem_SK {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ (U' w p U)) : trK i f ∈ FormsOfLevel₃ Δ ℂ U := by
  refine ⟨fun γ hγ x => ?_, fun u hu x => ?_⟩
  · simp only [trK, mul_assoc, hf.1 γ hγ]
  · obtain ⟨h1, h2⟩ := L.split hu
    have e : ∀ k : IwahoriCosetSpace w, f (x * u * i k.out.1) = f (x * i (p u * k.out.1)) := fun k => by
      have : u = i (p u) * (i (p u)⁻¹ * u) := by rw [map_inv, mul_inv_cancel_left]
      conv_lhs => rw [this]
      rw [mul_assoc, mul_assoc, ← (L.comm k.out.1 _ h2).eq, ← mul_assoc, ← mul_assoc, hf.2 _ h1, map_mul, mul_assoc]
    simp only [trK, e]
    exact sum_translate (fun g => f (x * i g)) (fun g j hj => by rw [map_mul, ← mul_assoc, hf.2 _ (L.iI hj)])
      (L.pU u hu)

theorem eta_mem {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ (U' w p U)) : SymplecticTransfer.rt (i (eta w)) f ∈ FormsOfLevel₃ Δ ℂ (U' w p U) := by
  refine ⟨fun γ hγ x => ?_, fun u hu x => ?_⟩
  · simp only [SymplecticTransfer.rt, mul_assoc, hf.1 γ hγ]
  · obtain ⟨h1, h2⟩ := L.split hu.1
    have hI : p u ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2 := hu.2
    have e : u * i (eta w) = i (eta w) * (i ((eta w)⁻¹ * p u * eta w) * (i (p u)⁻¹ * u)) := by
      have := (L.comm (eta w) _ h2).eq
      rw [map_mul, map_mul, map_inv]
      calc u * i (eta w) = i (p u) * ((i (p u)⁻¹ * u) * i (eta w)) := by rw [map_inv, mul_assoc, mul_inv_cancel_left]
        _ = _ := by rw [← this]; group
    show f (x * u * i (eta w)) = f (x * i (eta w))
    rw [mul_assoc, e, ← mul_assoc, hf.2 _ (mul_mem (L.iI (by rw [conj_inv]; exact conj_I hI)) h1)]

end Lc

variable (Δ) in
def ind (V : Subgroup Γ) (g : Γ) (x : Γ) : ℂ := if ∃ δ ∈ Δ, ∃ u ∈ V, x = δ * g * u then 1 else 0

theorem ind_mem (V : Subgroup Γ) (g : Γ) : ind Δ V g ∈ FormsOfLevel₃ Δ ℂ V := by
  refine ⟨fun γ hγ x => ?_, fun k hk x => ?_⟩
  · unfold ind
    congr 1
    refine propext ⟨fun ⟨δ, hδ, u, hu, e⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem hγ) hδ, u, hu, ?_⟩,
      fun ⟨δ, hδ, u, hu, e⟩ => ⟨γ * δ, mul_mem hγ hδ, u, hu, by rw [e]; group⟩⟩
    have : x = γ⁻¹ * (γ * x) := by group
    rw [this, e]; group
  · unfold ind
    congr 1
    refine propext ⟨fun ⟨δ, hδ, u, hu, e⟩ => ⟨δ, hδ, u * k⁻¹, mul_mem hu (inv_mem hk), ?_⟩,
      fun ⟨δ, hδ, u, hu, e⟩ => ⟨δ, hδ, u * k, mul_mem hu hk, by rw [e]; group⟩⟩
    have : x = x * k * k⁻¹ := by group
    rw [this, e]; group

namespace Lc
variable (L : Lc i p U)
include L

theorem iwahoriTrace_indicator_eq_smul (g : Γ) : trK i (ind Δ (U' w p U) g) = trK i (ind Δ (U' w p U) g) g • ind Δ U g := by
  have hm := L.iwahoriTrace_mem_SK (ind_mem (Δ := Δ) (U' w p U) g)
  funext x
  by_cases hx : ∃ δ ∈ Δ, ∃ u ∈ U, x = δ * g * u
  · obtain ⟨δ, hδ, u, hu, rfl⟩ := hx
    rw [hm.2 u hu, hm.1 δ hδ, Pi.smul_apply, smul_eq_mul, ind, if_pos ⟨δ, hδ, u, hu, rfl⟩, mul_one]
  · rw [Pi.smul_apply, smul_eq_mul, ind, if_neg hx, mul_zero]
    refine Finset.sum_eq_zero fun k _ => if_neg fun ⟨δ, hδ, u, hu, e⟩ => hx ⟨δ, hδ, u * (i k.out.1)⁻¹,
      mul_mem (L.U'_le hu) (inv_mem (L.iU _ k.out.2)), by rw [← mul_assoc, ← e]; group⟩

theorem iwahoriTrace_indicator_apply_eq_card (g : Γ) : trK i (ind Δ (U' w p U) g) g =
    ((Finset.univ.filter fun k : IwahoriCosetSpace w => ∃ δ ∈ Δ, ∃ u ∈ U' w p U, g * i k.out.1 = δ * g * u).card : ℂ) := by
  simp [trK, ind, Finset.sum_boole]

theorem one_le_n (g : Γ) :
    1 ≤ (Finset.univ.filter fun k : IwahoriCosetSpace w => ∃ δ ∈ Δ, ∃ u ∈ U' w p U, g * i k.out.1 = δ * g * u).card := by
  refine Finset.card_pos.2 ⟨((1 : KOs w 2) : IwahoriCosetSpace w), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul ((AutomorphicRepresentationsGL.Iw (K := E) w 2).subgroupOf (KOs w 2)) (1 : KOs w 2)
  refine ⟨1, one_mem _, i (Quotient.out ((1 : KOs w 2) : IwahoriCosetSpace w)).1, L.iI ?_, by rw [one_mul]⟩
  rw [e, one_mul]
  exact Subgroup.mem_subgroupOf.1 j.2

theorem n_le (g : Γ) (S : Finset Γ) (hS : ∀ u ∈ U, g * u * g⁻¹ ∈ Δ → u ∈ S) :
    (Finset.univ.filter fun k : IwahoriCosetSpace w => ∃ δ ∈ Δ, ∃ u ∈ U' w p U, g * i k.out.1 = δ * g * u).card ≤ S.card := by
  have ex : ∀ k : IwahoriCosetSpace w, (∃ δ ∈ Δ, ∃ u ∈ U' w p U, g * i k.out.1 = δ * g * u) →
      ∃ u, u ∈ U ∧ g * u * g⁻¹ ∈ Δ ∧ ∃ u' ∈ U' w p U, i k.out.1 = u * u' := fun k ⟨δ, hδ, u', hu', e⟩ =>
    ⟨i k.out.1 * u'⁻¹, mul_mem (L.iU _ k.out.2) (inv_mem (L.U'_le hu')),
      by rw [show g * (i k.out.1 * u'⁻¹) * g⁻¹ = δ from by rw [← mul_assoc, e]; group]; exact hδ, u', hu', by group⟩
  let φ : IwahoriCosetSpace w → Γ := fun k => if h : (∃ δ ∈ Δ, ∃ u ∈ U' w p U, g * i k.out.1 = δ * g * u) then
    Classical.choose (ex k h) else 1
  refine Finset.card_le_card_of_injOn φ (fun k hk => ?_) (fun k hk k' hk' e => ?_)
  · have h := (Finset.mem_filter.1 hk).2
    have := Classical.choose_spec (ex k h)
    simp only [φ, dif_pos h]
    exact hS _ this.1 this.2.1
  · have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 hk')).2
    obtain ⟨-, -, u₁, hu₁, e₁⟩ := Classical.choose_spec (ex k h)
    obtain ⟨-, -, u₂, hu₂, e₂⟩ := Classical.choose_spec (ex k' h')
    simp only [φ, dif_pos h, dif_pos h'] at e
    have hk : i ((k'.out.1)⁻¹ * k.out.1) ∈ U' w p U := by
      rw [map_mul, map_inv, e₁, e₂, e]
      simpa [mul_assoc] using mul_mem (inv_mem hu₂) hu₁
    have hI : (k'.out.1)⁻¹ * k.out.1 ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2 := by
      have : p (i ((k'.out.1)⁻¹ * k.out.1)) ∈ AutomorphicRepresentationsGL.Iw (K := E) w 2 := hk.2
      rwa [L.pa] at this
    rw [← k.out_eq', ← k'.out_eq']
    exact (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using hI))).symm
end Lc
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {V P J : Type} [AddCommGroup V] [Module ℂ V] (T : P → Module.End ℂ V)

theorem not_mem_sum (E : J → Submodule ℂ V) (c : J → P → ℂ) (hE : ∀ j p, ∀ φ ∈ E j, T p φ = c j p • φ)
    (χ : P → ℂ) (hc : ∀ j, c j ≠ χ) (F : Finset J) :
    ∀ g, (∀ p, T p g = χ p • g) → g ∈ ⨆ j ∈ F, E j → g = 0 := by
  induction F using Finset.induction_on with
  | empty => intro g _ hg; simpa using hg
  | insert j₀ F hj ih =>
    intro g hg hm
    rw [Finset.iSup_insert, Submodule.mem_sup] at hm
    obtain ⟨e, he, b, hb, rfl⟩ := hm
    obtain ⟨p, hp⟩ : ∃ p, c j₀ p ≠ χ p := by
      by_contra h; exact hc j₀ (funext fun p => by_contra fun h' => h ⟨p, h'⟩)
    have st : ∀ x ∈ ⨆ j ∈ F, E j, T p x - c j₀ p • x ∈ ⨆ j ∈ F, E j := fun x hx => by
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hx)
      refine Submodule.iSup_induction _ (motive := fun x => T p x ∈ ⨆ j ∈ F, E j) hx (fun j y hy => ?_)
        (by simp) (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      refine Submodule.iSup_induction _ (motive := fun y => T p y ∈ ⨆ j ∈ F, E j) hy (fun hj z hz => ?_)
        (by simp) (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      rw [hE j p z hz]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hz))
    have h1 : T p (e + b) - c j₀ p • (e + b) = (χ p - c j₀ p) • (e + b) := by
      rw [hg p, sub_smul]
    have h2 : T p (e + b) - c j₀ p • (e + b) = T p b - c j₀ p • b := by
      rw [map_add, hE j₀ p e he, smul_add]; abel
    have h3 := ih _ (fun p' => by
      rw [map_smul, hg p', smul_comm]) (h1 ▸ h2 ▸ st b hb)
    rcases smul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h).symm hp
    · exact h

theorem exists_eigenfunctional (E : J → Submodule ℂ V) (c : J → P → ℂ) (hE : ∀ j p, ∀ φ ∈ E j, T p φ = c j p • φ)
    (χ : P → ℂ) {f : V} (hf0 : f ≠ 0) (hf : ∀ p, T p f = χ p • f) :
    ∃ L : V →ₗ[ℂ] ℂ, L f ≠ 0 ∧ ∀ φ ∈ ⨆ j, E j, ∀ p, L (T p φ) = χ p * L φ := by
  set B : Submodule ℂ V := ⨆ j : {j // c j ≠ χ}, E j with hB
  have hfB : f ∉ B := fun h => by
    obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.1 h
    exact hf0 (not_mem_sum T (fun j : {j // c j ≠ χ} => E j) (fun j => c j) (fun j => hE j) χ (fun j => j.2) F f hf hF)
  obtain ⟨L, hL, hLB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hfB inferInstance
  have hz : ∀ x ∈ B, L x = 0 := fun x hx => by
    have : L x ∈ B.map L := Submodule.mem_map_of_mem hx
    rw [hLB] at this; exact this
  refine ⟨L, hL, fun φ hφ p => ?_⟩
  refine Submodule.iSup_induction _ (motive := fun φ => L (T p φ) = χ p * L φ) hφ (fun j y hy => ?_) (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, mul_add])
  by_cases h : c j = χ
  · rw [hE j p y hy, h, map_smul, smul_eq_mul]
  · have hyB : y ∈ B := Submodule.mem_iSup_of_mem (⟨j, h⟩ : {j // c j ≠ χ}) hy
    rw [hz y hyB, hz _ (by rw [hE j p y hy]; exact Submodule.smul_mem _ _ hyB), mul_zero]

theorem poly_op {R : Type} [CommRing R] (φ : R →+* ℂ) (G : Module.End ℂ V → Prop) (hC : ∀ r, G (φ r • 1))
    (hA : ∀ a b, G a → G b → G (a + b)) (hM : ∀ a b, G a → G b → G (a * b)) (hT : ∀ p, G (T p))
    (W : Submodule ℂ V) (hW : ∀ p, ∀ v ∈ W, T p v ∈ W) (Q : MvPolynomial P R) :
    ∃ τ, G τ ∧ (∀ (a : P → R) v, (∀ p, T p v = φ (a p) • v) → τ v = φ (MvPolynomial.eval a Q) • v) ∧
      (∀ v ∈ W, τ v ∈ W) ∧ ∀ (a : P → R) (L : V →ₗ[ℂ] ℂ), (∀ p, ∀ v ∈ W, L (T p v) = φ (a p) * L v) →
        ∀ v ∈ W, L (τ v) = φ (MvPolynomial.eval a Q) * L v := by
  induction Q using MvPolynomial.induction_on with
  | C r => exact ⟨φ r • 1, hC r, fun a v _ => by simp, fun v hv => by simpa using W.smul_mem _ hv,
      fun a L _ v _ => by simp⟩
  | add Q Q' ih ih' =>
    obtain ⟨τ, g, e, w, l⟩ := ih
    obtain ⟨τ', g', e', w', l'⟩ := ih'
    exact ⟨τ + τ', hA _ _ g g', fun a v h => by simp [e a v h, e' a v h, add_smul],
      fun v hv => W.add_mem (w v hv) (w' v hv), fun a L h v hv => by simp [l a L h v hv, l' a L h v hv, add_mul]⟩
  | mul_X Q p ih =>
    obtain ⟨τ, g, e, w, l⟩ := ih
    refine ⟨τ * T p, hM _ _ g (hT p), fun a v h => ?_, fun v hv => w _ (hW p v hv), fun a L h v hv => ?_⟩
    · rw [Module.End.mul_apply, h p, map_smul, e a v h, smul_smul]; simp [mul_comm]
    · rw [Module.End.mul_apply, l a L h _ (hW p v hv), h p v hv]; simp [mul_assoc]
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] {i : GLw w 2 →* Γ}

variable (i) in
def levelRaisingOperator : Module.End ℂ (Γ → ℂ) := TT' i 1 * TT' i 1 - (((qw w : ℂ) + 1) ^ 2) • TT' i 2

theorem TT_comm (j : ℕ) {γ : Γ} (h : ∀ g, Commute (i g) γ) (φ : Γ → ℂ) :
    TT' i j (UnitarySimilitudeShimura.rt Γ γ φ) = UnitarySimilitudeShimura.rt Γ γ (TT' i j φ) := by
  rw [TT', Hk.hk_eq (LocalHeckeLift.heckeFunction_heckeIndicator j), LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp only [LinearMap.smul_apply, map_zsmul, MonoidHom.comp_apply]
  congr 1
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, (h _).eq]

theorem eop_translate_of_commute {γ : Γ} (h : ∀ g, Commute (i g) γ) (φ : Γ → ℂ) :
    levelRaisingOperator i (UnitarySimilitudeShimura.rt Γ γ φ) = UnitarySimilitudeShimura.rt Γ γ (levelRaisingOperator i φ) := by
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, TT_comm _ h, map_sub, map_smul]

variable {p : Γ →* GLw w 2} {V : Subgroup Γ} {Δ : Subgroup Γ}

theorem hecke_T_one_mem_SK (L : Lc i p V) {φ : Γ → ℂ} (hφ : φ ∈ FormsOfLevel₃ Δ ℂ V) : TT' i 1 φ ∈ FormsOfLevel₃ Δ ℂ V := by
  have hK := L.invariant_of_mem_SK hφ
  refine ⟨fun γ hγ x => ?_, fun u hu x => ?_⟩
  · simp only [T1_apply hK, mul_assoc, hφ.1 γ hγ]
  · obtain ⟨h1, h2⟩ := L.split hu
    have e : ∀ k : IwahoriCosetSpace w, φ (x * u * i (k.out.1 * eta w)) = φ (x * i (p u * k.out.1 * eta w)) := fun k => by
      have : u = i (p u) * (i (p u)⁻¹ * u) := by rw [map_inv, mul_inv_cancel_left]
      conv_lhs => rw [this]
      rw [mul_assoc, mul_assoc, ← (L.comm _ _ h2).eq, ← mul_assoc, ← mul_assoc, hφ.2 _ (L.U'_le h1),
        show p u * k.out.1 * eta w = p u * (k.out.1 * eta w) from mul_assoc _ _ _]
      simp only [map_mul, mul_assoc]
    rw [T1_apply hK, T1_apply hK, Finset.sum_congr rfl fun k _ => e k]
    refine sum_translate (fun g => φ (x * i (g * eta w))) (fun g j hj => ?_) (L.pU u hu)
    have hj' : (eta w)⁻¹ * j * eta w ∈ KOs w 2 := (mem_I_iff (I_K hj)).2 hj
    show φ (x * i (g * j * eta w)) = φ (x * i (g * eta w))
    rw [show g * j * eta w = g * eta w * ((eta w)⁻¹ * j * eta w) by group, map_mul, ← mul_assoc, hK _ hj']

theorem hecke_T_two_mem_SK (L : Lc i p V) {φ : Γ → ℂ} (hφ : φ ∈ FormsOfLevel₃ Δ ℂ V) : TT' i 2 φ ∈ FormsOfLevel₃ Δ ℂ V := by
  have hK := L.invariant_of_mem_SK hφ
  refine ⟨fun γ hγ x => ?_, fun u hu x => ?_⟩
  · simp only [T2_apply hK, mul_assoc, hφ.1 γ hγ]
  · obtain ⟨h1, h2⟩ := L.split hu
    rw [T2_apply hK, T2_apply hK]
    have : u = i (p u) * (i (p u)⁻¹ * u) := by rw [map_inv, mul_inv_cancel_left]
    rw [this, mul_assoc, mul_assoc, ← (L.comm _ _ h2).eq, ← mul_assoc, ← mul_assoc, hφ.2 _ (L.U'_le h1), mul_assoc x,
      ← map_mul, mul_zu_comm, map_mul, ← mul_assoc, hK _ (L.pU u hu)]

theorem eop_mem_SK (L : Lc i p V) {φ : Γ → ℂ} (hφ : φ ∈ FormsOfLevel₃ Δ ℂ V) : levelRaisingOperator i φ ∈ FormsOfLevel₃ Δ ℂ V := by
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
  exact Submodule.sub_mem _ (hecke_T_one_mem_SK L (hecke_T_one_mem_SK L hφ)) (Submodule.smul_mem _ _ (hecke_T_two_mem_SK L hφ))

theorem hecke_T_one_apply_mem_subring (S : Subring ℂ) {φ : Γ → ℂ} (hK : IsInvariantUnderMaximalCompact i φ) (hS : ∀ x, φ x ∈ S) (x : Γ) : TT' i 1 φ x ∈ S := by
  rw [T1_apply hK]; exact Subring.sum_mem _ fun k _ => hS _

theorem hecke_T_two_apply_mem_subring (S : Subring ℂ) {φ : Γ → ℂ} (hK : IsInvariantUnderMaximalCompact i φ) (hS : ∀ x, φ x ∈ S) (x : Γ) : TT' i 2 φ x ∈ S := by
  rw [T2_apply hK]; exact hS _

theorem eop_apply_mem_subring (S : Subring ℂ) {φ : Γ → ℂ} (hK : IsInvariantUnderMaximalCompact i φ) (hS : ∀ x, φ x ∈ S) (x : Γ) : levelRaisingOperator i φ x ∈ S := by
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  refine S.sub_mem (hecke_T_one_apply_mem_subring S (hK.T 1) (hecke_T_one_apply_mem_subring S hK hS) x) (S.mul_mem ?_ (hecke_T_two_apply_mem_subring S hK hS x))
  exact S.pow_mem (S.add_mem (natCast_mem S _) S.one_mem) _

theorem eig_t {α : Fin 2 → ℂ} {y : Γ → ℂ} (h : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) y α) :
    TT' i 1 y = (α 0 + α 1) • y ∧ (qw w : ℂ) • TT' i 2 y = (α 0 * α 1) • y := by
  obtain ⟨-, t, ht, hp⟩ := h
  have e : ∏ a, (X - Polynomial.C (α a)) = X ^ 2 + Polynomial.C (-(α 0 + α 1)) * X + Polynomial.C (α 0 * α 1) := by
    rw [Fin.prod_univ_two]; simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring
  rw [e] at hp
  have c1 := congrArg (coeff · 1) hp
  have c0 := congrArg (coeff · 0) hp
  simp [hpoly, Finset.sum_range_succ, coeff_monomial, coeff_X, coeff_C] at c1 c0
  refine ⟨by rw [TT', ht 1 (by norm_num)]; congr 1; linear_combination -c1, ?_⟩
  rw [TT', ht 2 (by norm_num), smul_smul, c0]

theorem qw_cast_ne_zero : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [← card_residueField_eq]; exact Fintype.card_ne_zero)

theorem eig_t2 {α : Fin 2 → ℂ} {y : Γ → ℂ} (h : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) y α) :
    TT' i 2 y = (α 0 * α 1 / qw w) • y := by
  have h2 := (eig_t h).2
  have : TT' i 2 y = ((qw w : ℂ))⁻¹ • ((qw w : ℂ) • TT' i 2 y) := by rw [smul_smul, inv_mul_cancel₀ qw_cast_ne_zero, one_smul]
  rw [this, h2, smul_smul]
  congr 1
  have := qw_cast_ne_zero (w := w)
  field_simp

theorem eop_eq_smul_of_eigenvector {α : Fin 2 → ℂ} {y : Γ → ℂ} (h : EigV w 2 ((UnitarySimilitudeShimura.rt Γ).comp i) y α) :
    levelRaisingOperator i y = ((α 0 + α 1) ^ 2 - ((qw w : ℂ) + 1) ^ 2 * (α 0 * α 1 / qw w)) • y := by
  have h1 := (eig_t h).1
  have h2' := eig_t2 h
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, h1, map_smul, h2']
  module

theorem eop_eq_zero_of_det_one_invariant {φ : Γ → ℂ} (hK : IsInvariantUnderMaximalCompact i φ) (hD : ∀ x (g : GLw w 2), g.val.det = 1 → φ (x * i g) = φ x) :
    levelRaisingOperator i φ = 0 := by
  funext x
  have := e_mod ⊥ hK (fun x g hg => by rw [hD x g hg, sub_self]; exact AddSubgroup.zero_mem _) x
  rw [AddSubgroup.mem_bot] at this
  simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, this]
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {d : CMQuaternionData}

theorem spl {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := by
  obtain ⟨x, h1, -, h2⟩ := h
  intro e; rw [e] at h2; exact h2 h1

variable (d) in
def iOf (w : Pl d.K) : GLw w 2 →* d.Γ := if h : ∃ i, IsSplitPlaceEmbedding d.C w i then h.choose else 1

section kit
variable (kit : AdelicUnitaryGroupFacts d)
include kit

theorem iOf_spec {w : Pl d.K} (hw : conjPlace d.K w ≠ w) : IsSplitPlaceEmbedding d.C w (iOf d w) := by
  obtain ⟨i, hi, -⟩ := kit.inc w hw
  have h : ∃ i, IsSplitPlaceEmbedding d.C w i := ⟨i, hi⟩
  simp only [iOf, dif_pos h]
  exact h.choose_spec

theorem iOf_eq {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) : i = iOf d w := by
  obtain ⟨i₀, -, -, -, -, hu, -⟩ := kit.inc w hw
  rw [hu i hi, hu _ (iOf_spec kit hw)]

theorem cont_p {w : Pl d.K} (hw : conjPlace d.K w ≠ w) : Continuous (pw d.C w) := by
  obtain ⟨i₀, -, -, h, -⟩ := kit.inc w hw
  exact h

theorem lc {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) {U : Subgroup d.Γ}
    (hU : d.At U i (KOs w 2)) : Lc i (pw d.C w) U := by
  obtain ⟨i₀, -, -, -, hc, hu, -⟩ := kit.inc w hw
  exact ⟨fun h => (hi h).1, fun h g e => by rw [hu i hi]; exact hc h g e, hU.2.1, hU.2.2⟩

theorem det_i {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) {h : GLw w 2}
    (hd : h.val.det = 1) : (i h).1.val.det = 1 := by
  obtain ⟨i₀, -, -, -, -, hu, hD, -⟩ := kit.inc w hw
  rw [hu i hi]; exact hD h hd

theorem comm_i {w s : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i)
    {i' : GLw s 2 →* d.Γ} (hs : IsSplitPlaceEmbedding d.C s i') (h1 : w ≠ s) (h2 : w ≠ conjPlace d.K s) (g : GLw w 2) (g' : GLw s 2) :
    Commute (i g) (i' g') := by
  obtain ⟨i₀, -, -, -, hc, hu, -⟩ := kit.inc w hw
  rw [hu i hi]
  exact hc g _ ((hs g').2 w h1 h2)

theorem lc' {w s : Pl d.K} (hw : conjPlace d.K w ≠ w) {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) {U : Subgroup d.Γ}
    (hU : d.At U i (KOs w 2)) (h1 : w ≠ s) (h2 : w ≠ conjPlace d.K s) : d.At (U' s (pw d.C s) U) i (KOs w 2) := by
  refine ⟨hi, fun u hu => hU.2.1 u hu.1, fun k hk => ⟨hU.2.2 k hk, ?_⟩⟩
  show pw d.C s (i k) ∈ AutomorphicRepresentationsGL.Iw (K := d.K) s 2
  rw [(hi k).2 s h1.symm (fun e => h2 (by rw [e, cPl_cPl]))]
  exact one_mem _

theorem oc' {s : Pl d.K} (hs : conjPlace d.K s ≠ s) {U : Subgroup d.Γ} (hU : d.IsOpenCompactLevel U) : d.IsOpenCompactLevel (U' s (pw d.C s) U) := by
  have hc := cont_p kit hs
  have ho : IsOpen ((AutomorphicRepresentationsGL.Iw (K := d.K) s 2 : Subgroup _) : Set (GLw s 2)) := SimpleTraceFormula.Iw.I_open
  have hcl : IsClosed ((AutomorphicRepresentationsGL.Iw (K := d.K) s 2 : Subgroup _) : Set (GLw s 2)) := Subgroup.isClosed_of_isOpen _ ho
  exact ⟨hU.1.inter (ho.preimage hc), hU.2.inter_right (hcl.preimage hc)⟩

theorem glob_det {s : Pl d.K} (hs : conjPlace d.K s ≠ s) {i : GLw s 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C s i) {U : Subgroup d.Γ}
    (hU : IsOpen (U : Set d.Γ)) (A : AddSubgroup ℂ) {Y : d.Γ → ℂ} (hY : Y ∈ FormsOfLevel₃ d.Δ ℂ U)
    (h : ∀ x (g : GLw s 2), g.val.det = 1 → Y (x * i g) - Y x ∈ A) (x g : d.Γ) (hg : g.1.val.det = 1) :
    Y (x * g) - Y x ∈ A := by
  obtain ⟨i₀, -, -, -, hc, hu, -⟩ := kit.inc s hs
  obtain rfl := hu i hi
  have := kit.top
  set V : Subgroup d.Γ := U.comap (MulAut.conj x⁻¹).toMonoidHom with hVd
  have hV : IsOpen (V : Set d.Γ) := hU.preimage (f := fun y => x⁻¹ * y * x⁻¹⁻¹)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hd : (x * g * x⁻¹ : d.Γ).1.val.det = 1 := by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm x.1.val.det, mul_assoc, ← det_mul, ← Units.val_mul,
      mul_inv_cancel, hg]
    simp
  obtain ⟨δ, hδ, h', hh, u, hu', e⟩ := kit.sa s i V _ hs hi hV hd
  have hu2 : x⁻¹ * u * x ∈ U := by
    have : x⁻¹ * u * x⁻¹⁻¹ ∈ U := hu'
    simpa using this
  set p := pw d.C s x with hp
  have hx0 : pw d.C s ((i p)⁻¹ * x) = 1 := by rw [map_mul, map_inv, (hi p).1, inv_mul_cancel]
  have hcomm : ∀ a, i a * ((i p)⁻¹ * x) = ((i p)⁻¹ * x) * i a := fun a =>
    (hc a _ hx0).eq
  have e1 : x * i (p⁻¹ * h' * p) = i h' * x := by
    have hx : x = i p * ((i p)⁻¹ * x) := by group
    calc x * i (p⁻¹ * h' * p) = i p * (((i p)⁻¹ * x) * i (p⁻¹ * h' * p)) := by group
      _ = i p * (i (p⁻¹ * h' * p) * ((i p)⁻¹ * x)) := by rw [hcomm]
      _ = i h' * x := by simp only [map_mul, map_inv]; group
  have e2 : x * g = δ * (x * i (p⁻¹ * h' * p)) * (x⁻¹ * u * x) := by
    have : x * g = (x * g * x⁻¹) * x := by group
    rw [this, e, e1]; group
  have hd' : (p⁻¹ * h' * p).val.det = 1 := by
    have := conj_det p⁻¹ h'
    rwa [inv_inv, hh] at this
  rw [e2, hY.2 _ hu2, hY.1 δ hδ]
  exact h x _ hd'

theorem ihara_int {s v : Pl d.K} (hs : conjPlace d.K s ≠ s) (hv : conjPlace d.K v ≠ v) {i : GLw s 2 →* d.Γ}
    {iv : GLw v 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C s i) (hiv : IsSplitPlaceEmbedding d.C v iv) {U : Subgroup d.Γ} (hUo : IsOpen (U : Set d.Γ))
    (hUs : d.At U i (KOs s 2)) (hUv : d.At U iv (KOs v 2)) (S : Subring ℂ) {z z' : d.Γ → ℂ}
    (hz : z ∈ FormsOfLevel₃ d.Δ ℂ U) (hz' : z' ∈ FormsOfLevel₃ d.Δ ℂ U) (h : ∀ x, z x + z' (x * i (eta s)) ∈ S) :
    (∀ x, levelRaisingOperator iv z x ∈ S) ∧ ∀ x, levelRaisingOperator iv z' x ∈ S := by
  have Ls := lc kit hs hi hUs
  have Lv := lc kit hv hiv hUv
  obtain ⟨a, b⟩ := ihara S.toAddSubgroup (Ls.invariant_of_mem_SK hz) (Ls.invariant_of_mem_SK hz') h
  have key : ∀ Y ∈ FormsOfLevel₃ d.Δ ℂ U, (∀ x (g : GLw s 2), g.val.det = 1 → Y (x * i g) - Y x ∈ S.toAddSubgroup) →
      ∀ x, levelRaisingOperator iv Y x ∈ S := fun Y hY hA x => by
    have := e_mod S.toAddSubgroup (Lv.invariant_of_mem_SK hY) (fun x g hg =>
      glob_det kit hs hi hUo _ hY hA x (iv g) (det_i kit hv hiv hg)) x
    simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact this
  exact ⟨key z hz a, key z' hz' b⟩
end kit

def heckeEigenvalues (α : Fin 2 → ℂ) (q : ℕ) (j : Fin 2) : ℂ := if j = 0 then α 0 + α 1 else α 0 * α 1 / q

variable (d) in
def Op (p : Pl d.K × Fin 2) : Module.End ℂ (d.Γ → ℂ) := TT' (iOf d p.1) (p.2.val + 1)

theorem op_eig {w : Pl d.K} {α : Fin 2 → ℂ} {y : d.Γ → ℂ} (h : EigV w 2 (d.ρ (iOf d w)) y α) (j : Fin 2) :
    Op d (w, j) y = heckeEigenvalues α (qw w) j • y := by
  fin_cases j
  · exact (eig_t h).1
  · exact eig_t2 h

theorem Op_mem {w : Pl d.K} {V Δ : Subgroup d.Γ} {p : d.Γ →* GLw w 2} (L : Lc (iOf d w) p V) (j : Fin 2)
    {φ : d.Γ → ℂ} (hφ : φ ∈ FormsOfLevel₃ Δ ℂ V) : Op d (w, j) φ ∈ FormsOfLevel₃ Δ ℂ V := by
  fin_cases j
  · exact hecke_T_one_mem_SK L hφ
  · exact hecke_T_two_mem_SK L hφ

theorem Op_int {w : Pl d.K} (S : Subring ℂ) {φ : d.Γ → ℂ} (hK : IsInvariantUnderMaximalCompact (iOf d w) φ) (hS : ∀ x, φ x ∈ S) (j : Fin 2) (x : d.Γ) :
    Op d (w, j) φ x ∈ S := by
  fin_cases j
  · exact hecke_T_one_apply_mem_subring S hK hS x
  · exact hecke_T_two_apply_mem_subring S hK hS x

theorem Op_comm {w : Pl d.K} (j : Fin 2) {γ : d.Γ} (h : ∀ g, Commute (iOf d w g) γ) (φ : d.Γ → ℂ) :
    Op d (w, j) (UnitarySimilitudeShimura.rt d.Γ γ φ) = UnitarySimilitudeShimura.rt d.Γ γ (Op d (w, j) φ) := TT_comm _ h φ

variable (d) in
def sys (x : Submodule ℂ (d.Γ → ℂ)) (w : Pl d.K) : Fin 2 → ℂ :=
  if h : ∃ α, ∀ f ∈ x, f ∈ subgroupFixedVectors (KOs w 2) (d.ρ (iOf d w)) → EigV w 2 (d.ρ (iOf d w)) f α then h.choose else 0

theorem sys_spec (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {f : d.Γ → ℂ}
    (hf : f ∈ x) (hK : IsInvariantUnderMaximalCompact (iOf d w) f) : EigV w 2 (d.ρ (iOf d w)) f (sys d x w) := by
  have h := kit.scal x w _ hx hw (iOf_spec kit hw)
  simp only [sys, dif_pos h]
  exact h.choose_spec f hf hK.fix

theorem eigen_sys_of_mem_of_ne_zero (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) {V : Subgroup d.Γ} (hV : d.IsOpenCompactLevel V) {g : d.Γ → ℂ}
    (hg : g ∈ x) (hgV : g ∈ FormsOfLevel₃ d.Δ ℂ V) (h0 : g ≠ 0) : d.IsHeckeEigenform V g (sys d x) := by
  refine ⟨hV, hgV, h0, fun w i hw hA => ?_⟩
  have hc := spl hw
  have e := iOf_eq kit hc hA.1
  subst e
  exact sys_spec kit hx hc hg (lc kit hc hA.1 hA |>.invariant_of_mem_SK hgV)
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] (i : GLw w 2 →* Γ)

theorem iwahoriTrace_eq_sum (f : Γ → ℂ) : trK i f = ∑ k : IwahoriCosetSpace w, SymplecticTransfer.rt (i k.out.1) f := by
  funext x; rw [Finset.sum_apply]; rfl

theorem iwahoriTrace_sub (f g : Γ → ℂ) : trK i (f - g) = trK i f - trK i g := by
  funext x; simp [trK, Finset.sum_sub_distrib]

theorem iwahoriTrace_smul (c : ℂ) (f : Γ → ℂ) : trK i (c • f) = c • trK i f := by
  funext x; simp [trK, Finset.mul_sum]

theorem iwahoriTrace_mem_of_translation_stable {x : Submodule ℂ (Γ → ℂ)} (hx : ∀ g, ∀ f ∈ x, SymplecticTransfer.rt g f ∈ x) {f : Γ → ℂ} (hf : f ∈ x) : trK i f ∈ x := by
  rw [iwahoriTrace_eq_sum]; exact Submodule.sum_mem _ fun k _ => hx _ _ hf

section solve
variable {X : Type} [AddCommGroup X] [Module ℂ X] {q t1 t2 c : ℂ}

theorem solve1 (hD : c * ((q + 1) ^ 2 * t2 - t1 ^ 2) = 1) (u u' : X) :
    u - (q + 1) • (c • (((q + 1) * t2) • u - t1 • u')) - t1 • (c • ((q + 1) • u' - t1 • u)) = 0 := by
  match_scalars <;> first | ring1 | linear_combination -hD

theorem solve2 (hD : c * ((q + 1) ^ 2 * t2 - t1 ^ 2) = 1) (u u' : X) :
    u' - t1 • (c • (((q + 1) * t2) • u - t1 • u')) - (q + 1) • t2 • (c • ((q + 1) • u' - t1 • u)) = 0 := by
  match_scalars <;> first | ring1 | linear_combination -hD
end solve

theorem solve_new {p : Γ →* GLw w 2} {U Δ : Subgroup Γ} (Ls : Lc i p U) {x : Submodule ℂ (Γ → ℂ)}
    (st : ∀ g, ∀ f ∈ x, SymplecticTransfer.rt g f ∈ x) {q t1 t2 c : ℂ} (hq : q = (qw w : ℂ)) (hc : c * ((q + 1) ^ 2 * t2 - t1 ^ 2) = 1)
    (e1 : ∀ y ∈ x, y ∈ FormsOfLevel₃ Δ ℂ U → TT' i 1 y = t1 • y) (e2 : ∀ y ∈ x, y ∈ FormsOfLevel₃ Δ ℂ U → TT' i 2 y = t2 • y)
    {h : Γ → ℂ} (hx' : h ∈ x) (hh : h ∈ FormsOfLevel₃ Δ ℂ (U' w p U)) :
    ∃ y ∈ x, y ∈ FormsOfLevel₃ Δ ℂ U ∧ ∃ y' ∈ x, y' ∈ FormsOfLevel₃ Δ ℂ U ∧ ∃ n ∈ x, n ∈ FormsOfLevel₃ Δ ℂ (U' w p U) ∧
      (trK i n = 0 ∧ trK i (SymplecticTransfer.rt (i (eta w)) n) = 0) ∧ h = n + y + SymplecticTransfer.rt (i (eta w)) y' := by
  subst hq
  have hu : trK i h ∈ x := iwahoriTrace_mem_of_translation_stable i st hx'
  have hu' : trK i (SymplecticTransfer.rt (i (eta w)) h) ∈ x := iwahoriTrace_mem_of_translation_stable i st (st _ _ hx')
  have su : trK i h ∈ FormsOfLevel₃ Δ ℂ U := Ls.iwahoriTrace_mem_SK hh
  have su' : trK i (SymplecticTransfer.rt (i (eta w)) h) ∈ FormsOfLevel₃ Δ ℂ U := Ls.iwahoriTrace_mem_SK (Ls.eta_mem hh)
  generalize hud : trK i h = u at *
  generalize hud' : trK i (SymplecticTransfer.rt (i (eta w)) h) = u' at *
  obtain ⟨y, hy⟩ : ∃ y, y = c • ((((qw w : ℂ) + 1) * t2) • u - t1 • u') := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = c • (((qw w : ℂ) + 1) • u' - t1 • u) := ⟨_, rfl⟩
  have yx : y ∈ x := hy ▸ x.smul_mem _ (x.sub_mem (x.smul_mem _ hu) (x.smul_mem _ hu'))
  have yx' : y' ∈ x := hy' ▸ x.smul_mem _ (x.sub_mem (x.smul_mem _ hu') (x.smul_mem _ hu))
  have ys : y ∈ FormsOfLevel₃ Δ ℂ U := hy ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ su) (Submodule.smul_mem _ _ su'))
  have ys' : y' ∈ FormsOfLevel₃ Δ ℂ U := hy' ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ su') (Submodule.smul_mem _ _ su))
  refine ⟨y, yx, ys, y', yx', ys', h - y - SymplecticTransfer.rt (i (eta w)) y', x.sub_mem (x.sub_mem hx' yx) (st _ _ yx'),
    Submodule.sub_mem _ (Submodule.sub_mem _ hh (Ls.mem_SK_iwahori_level_of_mem_SK ys)) (Ls.eta_mem (Ls.mem_SK_iwahori_level_of_mem_SK ys')), ⟨?_, ?_⟩, by abel⟩
  · rw [iwahoriTrace_sub, iwahoriTrace_sub, iwahoriTrace_eq_smul_of_invariant (Ls.invariant_of_mem_SK ys), iwahoriTrace_translate_eta (Ls.invariant_of_mem_SK ys'), e1 y' yx' ys', hud, hy, hy']
    exact solve1 hc u u'
  · show trK i (SymplecticTransfer.rt (i (eta w)) h - SymplecticTransfer.rt (i (eta w)) y - SymplecticTransfer.rt (i (eta w)) (SymplecticTransfer.rt (i (eta w)) y')) = 0
    rw [iwahoriTrace_sub, iwahoriTrace_sub, iwahoriTrace_translate_eta (Ls.invariant_of_mem_SK ys), iwahoriTrace_translate_eta_eta (Ls.invariant_of_mem_SK ys'), e1 y yx ys, e2 y' yx' ys', hud', hy, hy']
    exact solve2 hc u u'

variable {d : CMQuaternionData}

theorem new_iff {s : Pl d.K} (i : GLw s 2 →* d.Γ) (n : d.Γ → ℂ) :
    d.New i n ↔ trK i n = 0 ∧ trK i (SymplecticTransfer.rt (i (eta s)) n) = 0 := by
  have e : ∀ f : d.Γ → ℂ, d.trI i f = trK i f := finsum_translate_eq_iwahoriTrace i
  refine ⟨fun h => ⟨by rw [← e]; exact h.1, by rw [← e]; exact h.2 _ rfl⟩, fun h => ⟨by rw [e]; exact h.1, fun η hη => ?_⟩⟩
  have : η = eta s := Units.ext hη
  rw [e, this]; exact h.2

structure DD (d : CMQuaternionData) (s v : Pl d.K) (U : Subgroup d.Γ) : Prop where
  kit : AdelicUnitaryGroupFacts d
  gen : SatakeRatioForcesDetOneInvariance
  ss : SplitE d.E₀ s
  sv : SplitE d.E₀ v
  oc : d.IsOpenCompactLevel U
  As : d.At U (iOf d s) (KOs s 2)
  Av : d.At U (iOf d v) (KOs v 2)
  v1 : v ≠ s
  v2 : v ≠ conjPlace d.K s

namespace DD
variable {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U)
include D

theorem localFactorDecomposition_holds : Lc (iOf d s) (pw d.C s) U := lc D.kit (spl D.ss) (iOf_spec D.kit (spl D.ss)) D.As
theorem localFactorDecomposition_level : Lc (iOf d v) (pw d.C v) U := lc D.kit (spl D.sv) (iOf_spec D.kit (spl D.sv)) D.Av
theorem Lv' : Lc (iOf d v) (pw d.C v) (U' s (pw d.C s) U) :=
  lc D.kit (spl D.sv) (iOf_spec D.kit (spl D.sv)) (lc' D.kit (spl D.sv) (iOf_spec D.kit (spl D.sv)) D.Av D.v1 D.v2)

theorem cr {β : Fin 2 → ℂ} (gen : ∀ a b, β a ≠ (qw s : ℂ) * β b) :
    (((qw s : ℂ) + 1) ^ 2 * (β 0 * β 1 / qw s) - (β 0 + β 1) ^ 2)⁻¹ *
      (((qw s : ℂ) + 1) ^ 2 * (β 0 * β 1 / qw s) - (β 0 + β 1) ^ 2) = 1 := by
  have q0 : (qw s : ℂ) ≠ 0 := qw_cast_ne_zero
  refine inv_mul_cancel₀ ?_
  have e : ((qw s : ℂ) + 1) ^ 2 * (β 0 * β 1 / qw s) - (β 0 + β 1) ^ 2 =
      (β 0 - qw s * β 1) * (β 1 - qw s * β 0) / qw s := by
    field_simp; ring
  rw [e]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 (gen 0 1)) (sub_ne_zero.2 (gen 1 0))) q0

theorem dec {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) :
    (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → levelRaisingOperator (iOf d v) g = 0) ∨
    ((∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) ∧
      ∀ h ∈ x, h ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → ∃ y ∈ x, y ∈ FormsOfLevel₃ d.Δ ℂ U ∧ ∃ y' ∈ x, y' ∈ FormsOfLevel₃ d.Δ ℂ U ∧
        ∃ n ∈ x, n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ∧ d.New (iOf d s) n ∧ h = n + y + SymplecticTransfer.rt (iOf d s (eta s)) y') := by
  have kit := D.kit
  have hcs := spl D.ss
  have hcv := spl D.sv
  have hiv := iOf_spec kit hcv
  have Ls := D.localFactorDecomposition_holds
  have Lv' := D.Lv'
  set i := iOf d s with hi
  by_cases H : ∃ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ∧ g ≠ 0 ∧ d.Det g
  · left
    obtain ⟨g₀, h1, h2, h3, h4⟩ := H
    have k0 := Lv'.invariant_of_mem_SK h2
    have z := eop_eq_zero_of_det_one_invariant k0 (fun x g hg => congrFun (h4 _ (det_i kit hcv hiv hg)) x)
    rw [eop_eq_smul_of_eigenvector (sys_spec kit hx hcv h1 k0)] at z
    have c0 := (smul_eq_zero.1 z).resolve_right h3
    intro g hg hgs
    rw [eop_eq_smul_of_eigenvector (sys_spec kit hx hcv hg (Lv'.invariant_of_mem_SK hgs)), c0, zero_smul]
  · right
    have hH : ∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g := fun g a b c e => H ⟨g, a, b, c, e⟩
    refine ⟨hH, fun h hx' hh => ?_⟩
    have st := hx.2.1
    have hu : trK i h ∈ x := iwahoriTrace_mem_of_translation_stable i st hx'
    have hu' : trK i (SymplecticTransfer.rt (i (eta s)) h) ∈ x := iwahoriTrace_mem_of_translation_stable i st (st _ _ hx')
    have su : trK i h ∈ FormsOfLevel₃ d.Δ ℂ U := Ls.iwahoriTrace_mem_SK hh
    have su' : trK i (SymplecticTransfer.rt (i (eta s)) h) ∈ FormsOfLevel₃ d.Δ ℂ U := Ls.iwahoriTrace_mem_SK (Ls.eta_mem hh)
    by_cases H0 : ∃ y₀ ∈ x, y₀ ∈ FormsOfLevel₃ d.Δ ℂ U ∧ y₀ ≠ 0
    · obtain ⟨y₀, a1, a2, a3⟩ := H0
      have gen := D.gen d U y₀ _ kit (eigen_sys_of_mem_of_ne_zero kit hx D.oc a1 a2 a3) (hH y₀ a1 (Ls.mem_SK_iwahori_level_of_mem_SK a2) a3) s i D.ss D.As
      obtain ⟨y, p1, p2, y', p3, p4, n, p5, p6, p7, p8⟩ := solve_new i Ls st rfl (D.cr gen)
        (fun y p1 p2 => (eig_t (sys_spec kit hx hcs p1 (Ls.invariant_of_mem_SK p2))).1)
        (fun y p1 p2 => eig_t2 (sys_spec kit hx hcs p1 (Ls.invariant_of_mem_SK p2))) hx' hh
      exact ⟨y, p1, p2, y', p3, p4, n, p5, p6, (new_iff _ _).2 p7, p8⟩
    · have z0 : ∀ y ∈ x, y ∈ FormsOfLevel₃ d.Δ ℂ U → y = 0 := fun y p1 p2 => by
        by_contra e; exact H0 ⟨y, p1, p2, e⟩
      refine ⟨0, x.zero_mem, Submodule.zero_mem _, 0, x.zero_mem, Submodule.zero_mem _, h, hx', hh,
        (new_iff _ _).2 ⟨z0 _ hu su, z0 _ hu' su'⟩, ?_⟩
      funext z; simp [SymplecticTransfer.rt]
end DD
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
section gen
variable {Γ : Type} [Group Γ] {Δ V : Subgroup Γ}

theorem ind_one (g : Γ) {δ u : Γ} (hδ : δ ∈ Δ) (hu : u ∈ V) : ind Δ V g (δ * g * u) = 1 := if_pos ⟨δ, hδ, u, hu, rfl⟩

theorem ind_span (Y : Finset Γ) : ∀ φ ∈ FormsOfLevel₃ Δ ℂ V, (∀ x, φ x ≠ 0 → ∃ δ ∈ Δ, ∃ y ∈ Y, ∃ u ∈ V, x = δ * y * u) →
    ∃ c : Γ → ℂ, (∀ y, c y = 0 ∨ ∃ x, c y = φ x) ∧ φ = ∑ y ∈ Y, c y • ind Δ V y := by
  induction Y using Finset.induction_on with
  | empty =>
    intro φ _ h
    refine ⟨0, fun _ => .inl rfl, ?_⟩
    funext x
    by_contra e
    obtain ⟨_, _, y, hy, -⟩ := h x (by simpa using e)
    simp at hy
  | insert y₀ Y hy ih =>
    intro φ hφ h
    have hv : ∀ x, (∃ δ ∈ Δ, ∃ u ∈ V, x = δ * y₀ * u) → φ x = φ y₀ := fun x ⟨δ, hδ, u, hu, e⟩ => by
      rw [e, hφ.2 u hu, hφ.1 δ hδ]
    have e' : ∀ x, (φ - φ y₀ • ind Δ V y₀) x = if ∃ δ ∈ Δ, ∃ u ∈ V, x = δ * y₀ * u then 0 else φ x := fun x => by
      by_cases hx : ∃ δ ∈ Δ, ∃ u ∈ V, x = δ * y₀ * u
      · simp [ind, if_pos hx, hv x hx]
      · simp [ind, if_neg hx]
    obtain ⟨c, c1, c2⟩ := ih (φ - φ y₀ • ind Δ V y₀) (Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ (ind_mem V y₀)))
      (fun x hx => by
        rw [e'] at hx
        by_cases hd : ∃ δ ∈ Δ, ∃ u ∈ V, x = δ * y₀ * u
        · simp [if_pos hd] at hx
        · rw [if_neg hd] at hx
          obtain ⟨δ, hδ, y, hy', u, hu, e⟩ := h x hx
          rcases Finset.mem_insert.1 hy' with rfl | hm
          · exact absurd ⟨δ, hδ, u, hu, e⟩ hd
          · exact ⟨δ, hδ, y, hm, u, hu, e⟩)
    refine ⟨Function.update c y₀ (φ y₀), fun y => ?_, ?_⟩
    · by_cases e : y = y₀
      · subst e; exact .inr ⟨y, by simp⟩
      · rw [Function.update_of_ne e]
        rcases c1 y with h0 | ⟨x, hx⟩
        · exact .inl h0
        · rw [hx, e' x]
          split_ifs
          · exact .inl rfl
          · exact .inr ⟨x, rfl⟩
    · have hs : ∑ y ∈ Y, Function.update c y₀ (φ y₀) y • ind Δ V y = ∑ y ∈ Y, c y • ind Δ V y :=
        Finset.sum_congr rfl fun y hm => by
          rw [Function.update_of_ne (by rintro rfl; exact hy hm)]
      rw [Finset.sum_insert hy, Function.update_self, hs, ← c2]
      abel
end gen

section int
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

def ComplexImageOfIntegers : Subring ℂ := (Ol l).toSubring.map ι.toRingHom

theorem mem_complexImageOfIntegers_iff {z : ℂ} : z ∈ ComplexImageOfIntegers ι ↔ ‖ι.symm z‖ ≤ 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : ι.symm (ι y) = y := ι.symm_apply_apply y
    simpa [this] using mem_padicClosureIntegers_iff_norm_le_one₂.1 hy
  · intro h
    exact ⟨ι.symm z, mem_padicClosureIntegers_iff_norm_le_one₂.2 h, by simp⟩

theorem coe_mem_complexImageOfIntegers (x : Ol l) : ι x ∈ ComplexImageOfIntegers ι := ⟨x, x.2, rfl⟩

variable {ι}
theorem eig_int {Γ : Type} (T : Module.End ℂ (Γ → ℂ)) {g : Γ → ℂ} (hf : (Set.range g).Finite) (h0 : g ≠ 0) {t : ℂ}
    (hT : T g = t • g) (hi : ∀ c : ℂ, (∀ x, c * g x ∈ ComplexImageOfIntegers ι) → ∀ x, T (c • g) x ∈ ComplexImageOfIntegers ι) : t ∈ ComplexImageOfIntegers ι := by
  obtain ⟨x₁, hx₁⟩ : ∃ x, g x ≠ 0 := by
    by_contra e; exact h0 (funext fun x => by_contra fun h => e ⟨x, h⟩)
  have hfin : (Set.range fun x => ‖ι.symm (g x)‖).Finite :=
    (hf.image fun z => ‖ι.symm z‖).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
  obtain ⟨_, ⟨x₀, rfl⟩, hm⟩ := Set.exists_max_image _ id hfin ⟨_, ⟨x₁, rfl⟩⟩
  have n1 : ‖ι.symm (g x₁)‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hx₁)
  have n0 : ‖ι.symm (g x₀)‖ ≠ 0 := fun e => n1 (le_antisymm (by simpa [e] using hm _ ⟨x₁, rfl⟩) (norm_nonneg _))
  have g0 : g x₀ ≠ 0 := fun e => n0 (by simp [e])
  have := hi (g x₀)⁻¹ (fun x => (mem_complexImageOfIntegers_iff ι).2 (by
    rw [map_mul, map_inv₀, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hm _ ⟨x, rfl⟩) (norm_nonneg _))) x₀
  rw [map_smul, hT, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc,
    inv_mul_cancel₀ g0, mul_one] at this
  exact this

theorem norm_l : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

theorem l_ne : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero

theorem exists_scale {Y : Type} (s : Finset Y) (c : Y → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y ∈ s, κ * c y ∈ ComplexImageOfIntegers ι := by
  set C : ℝ := ∑ y ∈ s, ‖ι.symm (c y)‖ + 1 with hC
  have C0 : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 C0) (norm_l (l := l))
  refine ⟨ι ((l : Ql l) ^ N), (map_ne_zero ι).2 (pow_ne_zero _ l_ne), fun y hy => (mem_complexImageOfIntegers_iff ι).2 ?_⟩
  rw [map_mul, ι.symm_apply_apply, norm_mul, norm_pow]
  have h1 : ‖ι.symm (c y)‖ ≤ C := by
    have := Finset.single_le_sum (f := fun y => ‖ι.symm (c y)‖) (fun _ _ => norm_nonneg _) hy
    linarith
  calc _ ≤ ‖(l : Ql l)‖ ^ N * C := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_right hN.le C0.le
    _ = 1 := inv_mul_cancel₀ C0.ne'
end int

variable {d : CMQuaternionData} {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}

theorem evl_eq_of_vals {α : Pl d.K → Fin 2 → ℂ} {R : Finset (Pl d.K)} {a : Pl d.K × Fin 2 → Ol l} (h : Vals d ι R α a)
    {w : Pl d.K} (hw : w ∉ R) (hs : SplitE d.E₀ w) (j : Fin 2) : heckeEigenvalues (α w) (qw w) j = ι (a (w, j)) := by
  obtain ⟨h0, h1⟩ := h w hw hs
  fin_cases j
  · exact h0.symm
  · show α w 0 * α w 1 / qw w = _
    rw [← h1]
    exact mul_div_cancel_left₀ _ qw_cast_ne_zero

theorem exists_L (kit : AdelicUnitaryGroupFacts d) {U : Subgroup d.Γ} {f : d.Γ → ℂ} {α R a} (eg : d.IsHeckeEigenform U f α) (out : Out d U R)
    (vals : Vals d ι R α a) : ∃ L : (d.Γ → ℂ) →ₗ[ℂ] ℂ,
      (∀ w j, w ∉ R → SplitE d.E₀ w → ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (Op d (w, j) φ) = ι (a (w, j)) * L φ) ∧
      (∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, (∀ x, φ x ∈ ComplexImageOfIntegers ι) → L φ ∈ ComplexImageOfIntegers ι) ∧ ∃ g₀, L (ind d.Δ U g₀) ≠ 0 := by
  let P : Type := {p : Pl d.K × Fin 2 // p.1 ∉ R ∧ SplitE d.E₀ p.1}
  let J : Type := {x : Submodule ℂ (d.Γ → ℂ) // d.IsIsotypicPiece x}
  have At : ∀ w, w ∉ R → SplitE d.E₀ w → d.At U (iOf d w) (KOs w 2) := fun w h1 h2 =>
    out w h1 _ h2 (iOf_spec kit (spl h2))
  have hE : ∀ (j : J) (p : P), ∀ φ ∈ j.1 ⊓ FormsOfLevel₃ d.Δ ℂ U, Op d p.1 φ = heckeEigenvalues (sys d j.1 p.1.1) (qw p.1.1) p.1.2 • φ :=
    fun j p φ hφ => op_eig (sys_spec kit j.2 (spl p.2.2) hφ.1
      ((lc kit (spl p.2.2) (iOf_spec kit (spl p.2.2)) (At _ p.2.1 p.2.2)).invariant_of_mem_SK hφ.2)) _
  have hf : ∀ p : P, Op d p.1 f = ι (a p.1) • f := fun p => by
    have := op_eig (eg.eig p.1.1 _ p.2.2 (At _ p.2.1 p.2.2)) p.1.2
    rw [evl_eq_of_vals vals p.2.1 p.2.2] at this
    exact this
  obtain ⟨L₀, L1, L2⟩ := exists_eigenfunctional (fun p : P => Op d p.1) (fun j : J => j.1 ⊓ FormsOfLevel₃ d.Δ ℂ U)
    (fun j p => heckeEigenvalues (sys d j.1 p.1.1) (qw p.1.1) p.1.2) hE (fun p => ι (a p.1)) eg.ne hf
  have hsp : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, φ ∈ ⨆ j : J, j.1 ⊓ FormsOfLevel₃ d.Δ ℂ U := fun φ hφ => by
    have := kit.span U eg.oc hφ
    rwa [iSup_subtype'] at this
  obtain ⟨Y, hY⟩ := kit.cls U eg.oc.1
  obtain ⟨κ, κ0, hκ⟩ := exists_scale (ι := ι) Y (fun y => L₀ (ind d.Δ U y))
  have dec : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, ∃ c : d.Γ → ℂ, (∀ y, c y = 0 ∨ ∃ x, c y = φ x) ∧ φ = ∑ y ∈ Y, c y • ind d.Δ U y :=
    fun φ hφ => ind_span Y φ hφ fun x _ => hY x
  refine ⟨κ • L₀, fun w j h1 h2 φ hφ => ?_, fun φ hφ hi => ?_, ?_⟩
  · have := L2 φ (hsp φ hφ) ⟨(w, j), h1, h2⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [this]; ring
  · obtain ⟨c, c1, c2⟩ := dec φ hφ
    rw [c2, map_sum]
    refine Subring.sum_mem _ fun y hy => ?_
    rw [map_smul, smul_eq_mul]
    have := hκ y hy
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine Subring.mul_mem _ ?_ this
    rcases c1 y with h | ⟨x, h⟩
    · rw [h]; exact Subring.zero_mem _
    · rw [h]; exact hi x
  · by_contra hc
    have hz : ∀ y, L₀ (ind d.Δ U y) = 0 := fun y => by
      by_contra e
      exact hc ⟨y, by simpa [κ0] using e⟩
    obtain ⟨c, -, c2⟩ := dec f eg.mem
    apply L1
    rw [c2, map_sum]
    exact Finset.sum_eq_zero fun y _ => by rw [map_smul, hz, smul_zero]
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair

section gen
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {Γ : Type} [Group Γ] (i : GLw w 2 →* Γ)

theorem iwahoriTrace_add (f g : Γ → ℂ) : trK i (f + g) = trK i f + trK i g := by
  funext x; simp [trK, Finset.sum_add_distrib]

theorem map_iwahoriTrace_of_comm_translate {τ : Module.End ℂ (Γ → ℂ)} (h : ∀ (γ : GLw w 2) φ, τ (UnitarySimilitudeShimura.rt Γ (i γ) φ) = UnitarySimilitudeShimura.rt Γ (i γ) (τ φ))
    (φ : Γ → ℂ) : τ (trK i φ) = trK i (τ φ) := by
  rw [iwahoriTrace_eq_sum, iwahoriTrace_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => h _ φ
end gen

variable {d : CMQuaternionData} {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}

structure Gd {s : Pl d.K} (ι : Ql l ≃+* ℂ) (U U₁ : Subgroup d.Γ) (i : GLw s 2 →* d.Γ) (τ : Module.End ℂ (d.Γ → ℂ)) :
    Prop where
  m1 : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U₁, τ φ ∈ FormsOfLevel₃ d.Δ ℂ U₁
  m0 : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, τ φ ∈ FormsOfLevel₃ d.Δ ℂ U
  int : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U₁, (∀ x, φ x ∈ ComplexImageOfIntegers ι) → ∀ x, τ φ x ∈ ComplexImageOfIntegers ι
  cm : ∀ (γ : GLw s 2) φ, τ (UnitarySimilitudeShimura.rt d.Γ (i γ) φ) = UnitarySimilitudeShimura.rt d.Γ (i γ) (τ φ)

theorem dec_all {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U) {τ : Module.End ℂ (d.Γ → ℂ)}
    (G : Gd ι U (U' s (pw d.C s) U) (iOf d s) τ) {X : Finset (Submodule ℂ (d.Γ → ℂ))} (hP : ∀ x ∈ X, d.IsIsotypicPiece x)
    (hX : FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ≤ ⨆ x : X, x.1 ⊓ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U))
    (kill : ∀ x ∈ X, (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) →
      ∀ n ∈ x, n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → n ≠ 0 → d.New (iOf d s) n → τ n = 0)
    {h : d.Γ → ℂ} (hh : h ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U)) :
    ∃ z ∈ FormsOfLevel₃ d.Δ ℂ U, ∃ z' ∈ FormsOfLevel₃ d.Δ ℂ U, τ (levelRaisingOperator (iOf d v) h) = z + UnitarySimilitudeShimura.rt d.Γ (iOf d s (eta s)) z' := by
  have kit := D.kit
  have hcv := spl D.sv
  have hiv := iOf_spec kit hcv
  have his := iOf_spec kit (spl D.ss)
  have Lv := D.localFactorDecomposition_level
  have Lv' := D.Lv'
  have cmE : ∀ (γ : GLw s 2) φ, levelRaisingOperator (iOf d v) (UnitarySimilitudeShimura.rt d.Γ (iOf d s γ) φ) = UnitarySimilitudeShimura.rt d.Γ (iOf d s γ) (levelRaisingOperator (iOf d v) φ) :=
    fun γ φ => eop_translate_of_commute (fun g => comm_i kit hcv hiv his D.v1 D.v2 g γ) φ
  refine Submodule.iSup_induction _ (motive := fun φ => ∃ z ∈ FormsOfLevel₃ d.Δ ℂ U, ∃ z' ∈ FormsOfLevel₃ d.Δ ℂ U,
    τ (levelRaisingOperator (iOf d v) φ) = z + UnitarySimilitudeShimura.rt d.Γ (iOf d s (eta s)) z') (hX hh) (fun x φ hφ => ?_) ?_ ?_
  · rcases D.dec (hP x.1 x.2) with c | ⟨c1, c2⟩
    · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by rw [c φ hφ.1 hφ.2]; simp⟩
    · obtain ⟨y, p1, p2, y', p3, p4, n, p5, p6, p7, p8⟩ := c2 φ hφ.1 hφ.2
      have hn : τ (levelRaisingOperator (iOf d v) n) = 0 := by
        by_cases n0 : n = 0
        · simp [n0]
        · rw [eop_eq_smul_of_eigenvector (sys_spec kit (hP x.1 x.2) hcv p5 (Lv'.invariant_of_mem_SK p6)), map_smul,
            kill x.1 x.2 c1 n p5 p6 n0 p7, smul_zero]
      refine ⟨τ (levelRaisingOperator (iOf d v) y), G.m0 _ (eop_mem_SK Lv p2), τ (levelRaisingOperator (iOf d v) y'), G.m0 _ (eop_mem_SK Lv p4), ?_⟩
      have e : φ = n + y + UnitarySimilitudeShimura.rt d.Γ (iOf d s (eta s)) y' := p8
      rw [e, map_add, map_add, map_add, map_add, hn, zero_add, cmE, G.cm]
  · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
  · rintro a b ⟨z₁, h1, z₁', h2, e₁⟩ ⟨z₂, h3, z₂', h4, e₂⟩
    exact ⟨z₁ + z₂, Submodule.add_mem _ h1 h3, z₁' + z₂', Submodule.add_mem _ h2 h4, by
      rw [map_add, map_add, e₁, e₂, map_add]; abel⟩

theorem key {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U) {τ : Module.End ℂ (d.Γ → ℂ)}
    (G : Gd ι U (U' s (pw d.C s) U) (iOf d s) τ) {X : Finset (Submodule ℂ (d.Γ → ℂ))} (hP : ∀ x ∈ X, d.IsIsotypicPiece x)
    (hX : FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ≤ ⨆ x : X, x.1 ⊓ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U))
    (kill : ∀ x ∈ X, (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) →
      ∀ n ∈ x, n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → n ≠ 0 → d.New (iOf d s) n → τ n = 0)
    (L : (d.Γ → ℂ) →ₗ[ℂ] ℂ) {Ae As Qa : ℂ} (hLe : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (levelRaisingOperator (iOf d v) φ) = Ae * L φ)
    (hLs : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (TT' (iOf d s) 1 φ) = As * L φ)
    (hLq : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (τ φ) = Qa * L φ) (hLi : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, (∀ x, φ x ∈ ComplexImageOfIntegers ι) → L φ ∈ ComplexImageOfIntegers ι)
    {h : d.Γ → ℂ} (hh : h ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U)) (hi : ∀ x, h x ∈ ComplexImageOfIntegers ι) :
    ∃ w₁ ∈ ComplexImageOfIntegers ι, ∃ w₂ ∈ ComplexImageOfIntegers ι, Ae * (Qa * (Ae * L (trK (iOf d s) h))) = ((qw s : ℂ) + 1) * w₁ + As * w₂ := by
  have kit := D.kit
  have hcs := spl D.ss
  have hcv := spl D.sv
  have his := iOf_spec kit hcs
  have hiv := iOf_spec kit hcv
  have Ls := D.localFactorDecomposition_holds
  have Lv := D.localFactorDecomposition_level
  have Lv' := D.Lv'
  have cmE : ∀ (γ : GLw s 2) φ, levelRaisingOperator (iOf d v) (UnitarySimilitudeShimura.rt d.Γ (iOf d s γ) φ) = UnitarySimilitudeShimura.rt d.Γ (iOf d s γ) (levelRaisingOperator (iOf d v) φ) :=
    fun γ φ => eop_translate_of_commute (fun g => comm_i kit hcv hiv his D.v1 D.v2 g γ) φ
  obtain ⟨z, hz, z', hz', e1⟩ := dec_all D G hP hX kill hh
  have hI : ∀ x, z x + z' (x * iOf d s (eta s)) ∈ ComplexImageOfIntegers ι := fun x => by
    have := G.int _ (eop_mem_SK Lv' hh) (eop_apply_mem_subring (ComplexImageOfIntegers ι) (Lv'.invariant_of_mem_SK hh) hi) x
    rwa [e1] at this
  obtain ⟨a1, a2⟩ := ihara_int kit hcs hcv his hiv D.oc.1 D.As D.Av (ComplexImageOfIntegers ι) hz hz' hI
  have sz := eop_mem_SK Lv hz
  have sz' := eop_mem_SK Lv hz'
  refine ⟨L (levelRaisingOperator (iOf d v) z), hLi _ sz a1, L (levelRaisingOperator (iOf d v) z'), hLi _ sz' a2, ?_⟩
  have e2 : trK (iOf d s) (levelRaisingOperator (iOf d v) (τ (levelRaisingOperator (iOf d v) h))) =
      ((qw s : ℂ) + 1) • levelRaisingOperator (iOf d v) z + TT' (iOf d s) 1 (levelRaisingOperator (iOf d v) z') := by
    rw [e1, map_add, eop_translate_of_commute (fun g => comm_i kit hcv hiv his D.v1 D.v2 g _), iwahoriTrace_add, iwahoriTrace_eq_smul_of_invariant (Ls.invariant_of_mem_SK sz)]
    rw [← iwahoriTrace_translate_eta (Ls.invariant_of_mem_SK sz')]
    rfl
  have e3 : trK (iOf d s) (levelRaisingOperator (iOf d v) (τ (levelRaisingOperator (iOf d v) h))) =
      levelRaisingOperator (iOf d v) (τ (levelRaisingOperator (iOf d v) (trK (iOf d s) h))) := by
    rw [map_iwahoriTrace_of_comm_translate _ cmE h, map_iwahoriTrace_of_comm_translate _ G.cm, map_iwahoriTrace_of_comm_translate _ cmE]
  have hψ := Ls.iwahoriTrace_mem_SK hh
  have := congrArg L (e3.symm.trans e2)
  rw [hLe _ (G.m0 _ (eop_mem_SK Lv hψ)), hLq _ (eop_mem_SK Lv hψ), hLe _ hψ, map_add, map_smul, hLs _ sz', smul_eq_mul] at this
  exact this
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {d : CMQuaternionData} {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}

theorem Op_G {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U) {R : Finset (Pl d.K)} (out : Out d U R)
    (p : {p : Pl d.K × Fin 2 // p.1 ∉ insert s (insert (conjPlace d.K s) R) ∧ SplitE d.E₀ p.1}) :
    Gd ι U (U' s (pw d.C s) U) (iOf d s) (Op d p.1) := by
  have kit := D.kit
  obtain ⟨⟨w, j⟩, h1, h2⟩ := p
  simp only [Finset.mem_insert, not_or] at h1
  obtain ⟨n1, n2, n3⟩ := h1
  have hw := spl h2
  have hi := iOf_spec kit hw
  have A := out w n3 _ h2 hi
  have L0 := lc kit hw hi A
  have L1 := lc kit hw hi (lc' kit hw hi A n1 n2)
  exact ⟨fun φ hφ => Op_mem L1 j hφ, fun φ hφ => Op_mem L0 j hφ, fun φ hφ hS x => Op_int _ (L1.invariant_of_mem_SK hφ) hS j x,
    fun γ φ => Op_comm j (fun g => comm_i kit hw hi (iOf_spec kit (spl D.ss)) n1 n2 g γ) φ⟩

theorem exists_tau {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U) {R : Finset (Pl d.K)} (out : Out d U R)
    (a : Pl d.K × Fin 2 → Ol l) (L : (d.Γ → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ w j, w ∉ R → SplitE d.E₀ w → ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (Op d (w, j) φ) = ι (a (w, j)) * L φ)
    (Q : MvPolynomial {p : Pl d.K × Fin 2 // p.1 ∉ insert s (insert (conjPlace d.K s) R) ∧ SplitE d.E₀ p.1} (Ol l)) :
    ∃ τ, Gd ι U (U' s (pw d.C s) U) (iOf d s) τ ∧
      (∀ (b : {p : Pl d.K × Fin 2 // p.1 ∉ insert s (insert (conjPlace d.K s) R) ∧ SplitE d.E₀ p.1} → Ol l) n,
        (∀ p, Op d p.1 n = ι (b p) • n) → τ n = ι (MvPolynomial.eval b Q) • n) ∧
      ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (τ φ) = ι (MvPolynomial.eval (fun p => a p.1) Q) * L φ := by
  have kit := D.kit
  have GG := fun p => Op_G (ι := ι) D out p
  obtain ⟨τ, g, e, -, l'⟩ := poly_op (fun p => Op d p.1) (ι.toRingHom.comp (Ol l).subtype)
    (Gd ι U (U' s (pw d.C s) U) (iOf d s))
    (fun r => ⟨fun φ hφ => Submodule.smul_mem _ _ hφ, fun φ hφ => Submodule.smul_mem _ _ hφ,
      fun φ _ hS x => Subring.mul_mem _ (coe_mem_complexImageOfIntegers ι r) (hS x), fun γ φ => by simp⟩)
    (fun a b ga gb => ⟨fun φ hφ => Submodule.add_mem _ (ga.m1 φ hφ) (gb.m1 φ hφ),
      fun φ hφ => Submodule.add_mem _ (ga.m0 φ hφ) (gb.m0 φ hφ),
      fun φ hφ hS x => Subring.add_mem _ (ga.int φ hφ hS x) (gb.int φ hφ hS x),
      fun γ φ => by simp only [LinearMap.add_apply, ga.cm, gb.cm, map_add]⟩)
    (fun a b ga gb => ⟨fun φ hφ => ga.m1 _ (gb.m1 φ hφ), fun φ hφ => ga.m0 _ (gb.m0 φ hφ),
      fun φ hφ hS x => ga.int _ (gb.m1 φ hφ) (gb.int φ hφ hS) x,
      fun γ φ => by simp only [Module.End.mul_apply, ga.cm, gb.cm]⟩)
    GG (FormsOfLevel₃ d.Δ ℂ U) (fun p v hv => (GG p).m0 v hv) Q
  refine ⟨τ, g, fun b n h => e b n h, fun φ hφ => l' (fun p => a p.1) L (fun p v hv => ?_) φ hφ⟩
  have h2 := p.2
  simp only [Finset.mem_insert, not_or] at h2
  exact hL _ _ h2.1.2.2 h2.2 v hv

theorem exists_X (kit : AdelicUnitaryGroupFacts d) {V : Subgroup d.Γ} (hV : d.IsOpenCompactLevel V) :
    ∃ X : Finset (Submodule ℂ (d.Γ → ℂ)), (∀ x ∈ X, d.IsIsotypicPiece x) ∧ FormsOfLevel₃ d.Δ ℂ V ≤ ⨆ x : X, x.1 ⊓ FormsOfLevel₃ d.Δ ℂ V := by
  obtain ⟨Y, hY⟩ := kit.cls V hV.1
  have h1 : ∀ y : d.Γ, ∃ F : Finset {x // d.IsIsotypicPiece x}, ind d.Δ V y ∈ ⨆ j ∈ F, j.1 ⊓ FormsOfLevel₃ d.Δ ℂ V := fun y => by
    have := kit.span V hV (ind_mem V y)
    rw [iSup_subtype'] at this
    exact Submodule.mem_iSup_iff_exists_finset.1 this
  choose F hF using h1
  refine ⟨(Y.biUnion F).image Subtype.val, fun x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact j.2
  · obtain ⟨c, -, rfl⟩ := ind_span Y φ hφ fun x _ => hY x
    refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
    refine (iSup₂_le fun j hj => ?_ : (⨆ j ∈ F y, j.1 ⊓ FormsOfLevel₃ d.Δ ℂ V) ≤ _) (hF y)
    exact le_iSup (fun x : ((Y.biUnion F).image Subtype.val : Finset _) => x.1 ⊓ FormsOfLevel₃ d.Δ ℂ V)
      ⟨j.1, Finset.mem_image.2 ⟨j, Finset.mem_biUnion.2 ⟨y, hy, hj⟩, rfl⟩⟩

theorem range_fin (kit : AdelicUnitaryGroupFacts d) {V : Subgroup d.Γ} (hV : IsOpen (V : Set d.Γ)) {g : d.Γ → ℂ} (hg : g ∈ FormsOfLevel₃ d.Δ ℂ V) :
    (Set.range g).Finite := by
  obtain ⟨Y, hY⟩ := kit.cls V hV
  refine (Y.finite_toSet.image g).subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hY x
  exact ⟨y, hy, by rw [hg.2 u hu, hg.1 δ hδ]⟩

theorem int_sys (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} (hx : d.IsIsotypicPiece x) {V : Subgroup d.Γ} (hV : IsOpen (V : Set d.Γ))
    {w : Pl d.K} (hw : conjPlace d.K w ≠ w) (A : d.At V (iOf d w) (KOs w 2)) {g : d.Γ → ℂ} (hg : g ∈ x) (hs : g ∈ FormsOfLevel₃ d.Δ ℂ V)
    (h0 : g ≠ 0) (j : Fin 2) : heckeEigenvalues (sys d x w) (qw w) j ∈ ComplexImageOfIntegers ι := by
  have L := lc kit hw (iOf_spec kit hw) A
  refine eig_int (Op d (w, j)) (range_fin kit hV hs) h0 (op_eig (sys_spec kit hx hw hg (L.invariant_of_mem_SK hs)) j) fun c hc y => ?_
  exact Op_int _ (L.invariant_of_mem_SK (Submodule.smul_mem _ c hs)) hc j y
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {l : ℕ} [Fact l.Prime]

theorem num {m c n B : ℕ} {A lam Qv : Ql l} (hn1 : 1 ≤ n) (hn2 : n ≤ B)
    (hc : ‖(l : Ql l)‖ ^ c ≤ ‖A‖ * ‖A‖ * ‖(B.factorial : Ql l)‖ * ‖lam‖) (A0 : A ≠ 0) (l0 : lam ≠ 0) (t : Ol l)
    (e : A * (Qv * (A * ((n : Ql l) * lam))) = (l : Ql l) ^ (m + c) * t) : ‖Qv‖ ≤ ‖(l : Ql l)‖ ^ m := by
  have nn : (n : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB : ‖(B.factorial : Ql l)‖ ≤ ‖(n : Ql l)‖ := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega) hn2
    rw [hk, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (natCast_mem (Ol l) k))
  have t1 : ‖(t : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 t.2
  have e1 := congrArg norm e
  simp only [norm_mul, norm_pow, pow_add] at e1
  set P : ℝ := ‖A‖ * ‖A‖ * ‖(n : Ql l)‖ * ‖lam‖ with hP
  have P0 : 0 < P := by
    have := norm_pos_iff.2 A0; have := norm_pos_iff.2 nn; have := norm_pos_iff.2 l0
    positivity
  have lm : 0 ≤ ‖(l : Ql l)‖ ^ m := by positivity
  have h1 : ‖Qv‖ * P = ‖(l : Ql l)‖ ^ m * ‖(l : Ql l)‖ ^ c * ‖(t : Ql l)‖ := by rw [← e1, hP]; ring
  have h2 : ‖(l : Ql l)‖ ^ c ≤ P := hc.trans (by
    rw [hP]; gcongr)
  have h3 : ‖Qv‖ * P ≤ ‖(l : Ql l)‖ ^ m * P := by
    rw [h1]
    calc _ ≤ ‖(l : Ql l)‖ ^ m * ‖(l : Ql l)‖ ^ c * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  exact le_of_mul_le_mul_right h3 P0

theorem dvd_of {m : ℕ} (x : Ol l) (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m) : (l : Ol l) ^ m ∣ x := by
  have h0 : (l : Ql l) ^ m ≠ 0 := pow_ne_zero _ l_ne
  refine ⟨⟨x / l ^ m, mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
  · simp [mul_div_cancel₀ _ h0]

variable {d : CMQuaternionData} {ι : Ql l ≃+* ℂ}

theorem ind_int {V : Subgroup d.Γ} (g x : d.Γ) : ind d.Δ V g x ∈ ComplexImageOfIntegers ι := by
  unfold ind; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem cong_step {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U) {τ : Module.End ℂ (d.Γ → ℂ)}
    (G : Gd ι U (U' s (pw d.C s) U) (iOf d s) τ) {X : Finset (Submodule ℂ (d.Γ → ℂ))} (hP : ∀ x ∈ X, d.IsIsotypicPiece x)
    (hX : FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ≤ ⨆ x : X, x.1 ⊓ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U))
    (kill : ∀ x ∈ X, (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) →
      ∀ n ∈ x, n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → n ≠ 0 → d.New (iOf d s) n → τ n = 0)
    (L : (d.Γ → ℂ) →ₗ[ℂ] ℂ) {Ae : ℂ} {As Qa : Ol l} (hLe : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (levelRaisingOperator (iOf d v) φ) = Ae * L φ)
    (hLs : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (TT' (iOf d s) 1 φ) = ι As * L φ)
    (hLq : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (τ φ) = ι Qa * L φ) (hLi : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, (∀ x, φ x ∈ ComplexImageOfIntegers ι) → L φ ∈ ComplexImageOfIntegers ι)
    (g₀ : d.Γ) (S : Finset d.Γ) (hS : ∀ u ∈ U, g₀ * u * g₀⁻¹ ∈ d.Δ → u ∈ S) (A0 : Ae ≠ 0)
    (l0 : L (ind d.Δ U g₀) ≠ 0) {m c : ℕ}
    (hc : ‖(l : Ql l)‖ ^ c ≤ ‖ι.symm Ae‖ * ‖ι.symm Ae‖ * ‖(S.card.factorial : Ql l)‖ * ‖ι.symm (L (ind d.Δ U g₀))‖)
    (ha : (l : Ol l) ^ (m + c) ∣ As) (hq : l ^ (m + c) ∣ qw s + 1) : (l : Ol l) ^ m ∣ Qa := by
  have Ls := D.localFactorDecomposition_holds
  obtain ⟨w₁, m₁, w₂, m₂, e⟩ := key D G hP hX kill L hLe hLs hLq hLi (ind_mem (Δ := d.Δ) _ g₀) (ind_int g₀)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (Finset.univ.filter fun k : IwahoriCosetSpace s => ∃ δ ∈ d.Δ, ∃ u ∈ U' s (pw d.C s) U,
    g₀ * iOf d s k.out.1 = δ * g₀ * u).card := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ Ls.one_le_n g₀
  have n2 : n ≤ S.card := hn ▸ Ls.n_le g₀ S hS
  have e0 : L (trK (iOf d s) (ind d.Δ (U' s (pw d.C s) U) g₀)) = (n : ℂ) * L (ind d.Δ U g₀) := by
    rw [Ls.iwahoriTrace_indicator_eq_smul g₀, Ls.iwahoriTrace_indicator_apply_eq_card g₀, ← hn, map_smul, smul_eq_mul]
  rw [e0] at e
  obtain ⟨e₁, he₁⟩ := hq
  obtain ⟨e₂, he₂⟩ := ha
  have i1 : ι.symm w₁ ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 ((mem_complexImageOfIntegers_iff ι).1 m₁)
  have i2 : ι.symm w₂ ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 ((mem_complexImageOfIntegers_iff ι).1 m₂)
  have e' := congrArg ι.symm e
  simp only [map_mul, map_add, map_natCast, map_one, ι.symm_apply_apply] at e'
  refine dvd_of _ (num n1 n2 hc ((map_ne_zero ι.symm).2 A0) ((map_ne_zero ι.symm).2 l0)
    ((e₁ : Ol l) * ⟨_, i1⟩ + e₂ * ⟨_, i2⟩) ?_)
  rw [e']
  have c1 : ((qw s : Ql l) + 1) = (l : Ql l) ^ (m + c) * e₁ := by exact_mod_cast congrArg (Nat.cast (R := Ql l)) he₁
  have c2 : (As : Ql l) = (l : Ql l) ^ (m + c) * e₂ := by
    have := congrArg (Subtype.val) he₂
    simpa using this
  have c3 : ((((e₁ : Ol l) * ⟨_, i1⟩ + e₂ * ⟨_, i2⟩ : Ol l)) : Ql l) = (e₁ : Ql l) * ι.symm w₁ + e₂ * ι.symm w₂ := by
    have : (((e₁ : ℕ) : Ol l) : Ql l) = (e₁ : Ql l) := map_natCast (Ol l).subtype e₁
    rw [← this]
    rfl
  rw [c1, c2, c3]
  ring
end HilbertGaloisRepresentation.IsRamificationPair
end
end
section
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC HilbertGaloisRepresentation.HeckeMaximumPrinciple QuaternionJacquetLanglands HilbertGaloisRepresentation.A
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsRamificationPair
variable {d : CMQuaternionData} {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}

def Aev (ι : Ql l ≃+* ℂ) (a : Pl d.K × Fin 2 → Ol l) (v : Pl d.K) : ℂ :=
  ι (a (v, 0)) ^ 2 - ((qw v : ℂ) + 1) ^ 2 * ι (a (v, 1))

theorem exists_new_iwahori_eigenforms {s v : Pl d.K} {U : Subgroup d.Γ} (D : DD d s v U) {R : Finset (Pl d.K)} {a : Pl d.K × Fin 2 → Ol l}
    (out : Out d U R) (hsR : s ∉ R) (hvR : v ∉ R) (L : (d.Γ → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ w j, w ∉ R → SplitE d.E₀ w → ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, L (Op d (w, j) φ) = ι (a (w, j)) * L φ)
    (hLi : ∀ φ ∈ FormsOfLevel₃ d.Δ ℂ U, (∀ x, φ x ∈ ComplexImageOfIntegers ι) → L φ ∈ ComplexImageOfIntegers ι) (g₀ : d.Γ) (S : Finset d.Γ)
    (hS : ∀ u ∈ U, g₀ * u * g₀⁻¹ ∈ d.Δ → u ∈ S) (A0 : Aev ι a v ≠ 0) (l0 : L (ind d.Δ U g₀) ≠ 0) {m c : ℕ}
    (hc : ‖(l : Ql l)‖ ^ c ≤ ‖ι.symm (Aev ι a v)‖ * ‖ι.symm (Aev ι a v)‖ * ‖(S.card.factorial : Ql l)‖ *
      ‖ι.symm (L (ind d.Δ U g₀))‖) (ha : (l : Ol l) ^ (m + c) ∣ a (s, 0)) (hq : l ^ (m + c) ∣ qw s + 1) :
    ∃ (J : Type) (_ : Fintype J) (g : J → d.Γ → ℂ) (β : J → Pl d.K → Fin 2 → ℂ),
      Cong d ι m (insert s (insert (conjPlace d.K s) R)) a β ∧ ∀ j, d.New (iOf d s) (g j) ∧ ¬ d.Det (g j) ∧
        d.IsHeckeEigenform (U ⊓ (AutomorphicRepresentationsGL.Iw s 2).comap (pw d.C s)) (g j) (β j) := by
  have kit := D.kit
  have hcs := spl D.ss
  have hoc := oc' kit hcs D.oc
  have Lv := D.localFactorDecomposition_level
  obtain ⟨X, hP, hX⟩ := exists_X kit hoc
  let Good : Submodule ℂ (d.Γ → ℂ) → Prop := fun x =>
    (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) ∧
      ∃ n, n ∈ x ∧ n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ∧ n ≠ 0 ∧ d.New (iOf d s) n
  let J : Type := {x : X // Good x.1}
  have : Finite J := inferInstance
  let gf : J → d.Γ → ℂ := fun j => j.2.2.choose
  have gs : ∀ j : J, gf j ∈ j.1.1 ∧ gf j ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) ∧ gf j ≠ 0 ∧ d.New (iOf d s) (gf j) :=
    fun j => j.2.2.choose_spec
  let bf : J → Pl d.K × Fin 2 → Ol l := fun j p =>
    if h : ι.symm (heckeEigenvalues (sys d j.1.1 p.1) (qw p.1) p.2) ∈ Ol l then ⟨_, h⟩ else 0
  have hbf : ∀ (j : J) (p : Pl d.K × Fin 2), p.1 ∉ insert s (insert (conjPlace d.K s) R) → SplitE d.E₀ p.1 →
      ι (bf j p) = heckeEigenvalues (sys d j.1.1 p.1) (qw p.1) p.2 := fun j p h1 h2 => by
    simp only [Finset.mem_insert, not_or] at h1
    have hw := spl h2
    have hi := iOf_spec kit hw
    have hm := int_sys (ι := ι) kit (hP _ j.1.2) hoc.1 hw (lc' kit hw hi (out _ h1.2.2 _ h2 hi) h1.1 h1.2.1) (gs j).1
      (gs j).2.1 (gs j).2.2.1 p.2
    have hm' : ι.symm (heckeEigenvalues (sys d j.1.1 p.1) (qw p.1) p.2) ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 ((mem_complexImageOfIntegers_iff ι).1 hm)
    simp only [bf, dif_pos hm']
    exact ι.apply_symm_apply _
  refine ⟨J, Fintype.ofFinite J, gf, fun j => sys d j.1.1, ⟨bf, fun j w h1 h2 => ?_, fun Q hQ => ?_⟩, fun j => ?_⟩
  · refine ⟨hbf j (w, 0) h1 h2, ?_⟩
    rw [hbf j (w, 1) h1 h2]
    exact mul_div_cancel₀ _ qw_cast_ne_zero
  · obtain ⟨τ, G, e, lq⟩ := exists_tau (ι := ι) D out a L hL Q
    have kill : ∀ x ∈ X, (∀ g ∈ x, g ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → g ≠ 0 → ¬ d.Det g) →
        ∀ n ∈ x, n ∈ FormsOfLevel₃ d.Δ ℂ (U' s (pw d.C s) U) → n ≠ 0 → d.New (iOf d s) n → τ n = 0 :=
      fun x hx c1 n n1 n2 n3 n4 => by
        let j : J := ⟨⟨x, hx⟩, c1, n, n1, n2, n3, n4⟩
        have h := e (fun p => bf j p.1) n (fun p => by
          obtain ⟨⟨w, k⟩, h1, h2⟩ := p
          have h3 := h1
          simp only [Finset.mem_insert, not_or] at h3
          have hw := spl h2
          have hi := iOf_spec kit hw
          rw [hbf j (w, k) h1 h2]
          exact op_eig (sys_spec kit (hP _ hx) hw n1
            ((lc kit hw hi (lc' kit hw hi (out _ h3.2.2 _ h2 hi) h3.1 h3.2.1)).invariant_of_mem_SK n2)) k)
        rw [h, hQ j]; simp
    refine cong_step D G hP hX kill L (Ae := Aev ι a v) (As := a (s, 0)) (fun φ hφ => ?_) (hL s 0 hsR D.ss) lq hLi g₀ S hS A0 l0 hc
      ha hq
    have t1 : ∀ ψ ∈ FormsOfLevel₃ d.Δ ℂ U, L (TT' (iOf d v) 1 ψ) = ι (a (v, 0)) * L ψ := hL v 0 hvR D.sv
    have t2 : ∀ ψ ∈ FormsOfLevel₃ d.Δ ℂ U, L (TT' (iOf d v) 2 ψ) = ι (a (v, 1)) * L ψ := hL v 1 hvR D.sv
    simp only [levelRaisingOperator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
    rw [t1 _ (hecke_T_one_mem_SK Lv hφ), t1 _ hφ, t2 _ hφ, Aev]
    ring
  · obtain ⟨p1, p2, p3, p4⟩ := gs j
    exact ⟨p4, j.2.1 _ p1 p2 p3, eigen_sys_of_mem_of_ne_zero kit (hP _ j.1.2) hoc p1 p2 p3⟩

theorem Aev_ne {U : Subgroup d.Γ} {f : d.Γ → ℂ} {α R a} {v : Pl d.K} (hv : v ∉ R) (sv : SplitE d.E₀ v)
    (vals : Vals d ι R α a) (gen : ∀ i j, α v i ≠ (qw v : ℂ) * α v j) : Aev ι a v ≠ 0 := by
  obtain ⟨h0, h1⟩ := vals v hv sv
  have q0 : (qw v : ℂ) ≠ 0 := qw_cast_ne_zero
  intro e
  have : (α v 0 - qw v * α v 1) * (α v 1 - qw v * α v 0) = 0 := by
    simp only [Aev, h0] at e
    linear_combination (-(qw v : ℂ)) * e - ((qw v : ℂ) + 1) ^ 2 * h1 + h1 * 0
  rcases mul_eq_zero.1 this with h | h
  · exact gen 0 1 (sub_eq_zero.1 h)
  · exact gen 1 0 (sub_eq_zero.1 h)

theorem levelRaising_modPrimePower (hG : SatakeRatioForcesDetOneInvariance) : LRz := by
  intro d l _ ι U f α R a kit eg nd out vals
  obtain ⟨L, hL, hLi, g₀, l0⟩ := exists_L kit eg out vals
  obtain ⟨v₁, a1, a2, -⟩ := UnitarySimilitudeShimura.E.eSplit d.K d.E₀ d.base R ∅ (by simp)
  obtain ⟨v₂, b1, b2, -⟩ := UnitarySimilitudeShimura.E.eSplit d.K d.E₀ d.base (insert v₁ (insert (conjPlace d.K v₁) R)) ∅ (by simp)
  simp only [Finset.mem_insert, not_or] at b1
  obtain ⟨b1, b3, b4⟩ := b1
  set S := (kit.fin U eg.oc.2 g₀).toFinset with hSd
  have hS : ∀ u ∈ U, g₀ * u * g₀⁻¹ ∈ d.Δ → u ∈ S := fun u h1 h2 => by
    simp [hSd, h1, h2]
  have At : ∀ w, w ∉ R → SplitE d.E₀ w → d.At U (iOf d w) (KOs w 2) := fun w h1 h2 =>
    out w h1 _ h2 (iOf_spec kit (spl h2))
  have hA : ∀ v, v ∉ R → SplitE d.E₀ v → Aev ι a v ≠ 0 := fun v h1 h2 =>
    Aev_ne (U := U) (f := f) h1 h2 vals (hG d U f α kit eg nd v _ h2 (At v h1 h2))
  set Pv : Pl d.K → ℝ := fun v => ‖ι.symm (Aev ι a v)‖ * ‖ι.symm (Aev ι a v)‖ * ‖(S.card.factorial : Ql l)‖ *
    ‖ι.symm (L (ind d.Δ U g₀))‖ with hPv
  have pos : ∀ v, v ∉ R → SplitE d.E₀ v → 0 < Pv v := fun v h1 h2 => by
    have n1 := norm_pos_iff.2 ((map_ne_zero ι.symm).2 (hA v h1 h2))
    have n2 := norm_pos_iff.2 ((map_ne_zero ι.symm).2 l0)
    have n3 : 0 < ‖(S.card.factorial : Ql l)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    simp only [hPv]
    positivity
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (lt_min (pos v₁ a1 a2) (pos v₂ b4 b2)) (norm_l (l := l))
  refine ⟨c, fun s i m hsR hscR hs hi ha hq => ?_⟩
  obtain rfl := iOf_eq kit (spl hs) hi
  by_cases hv : v₁ ≠ s ∧ v₁ ≠ conjPlace d.K s
  · exact exists_new_iwahori_eigenforms ⟨kit, hG, hs, a2, eg.oc, At s hsR hs, At v₁ a1 a2, hv.1, hv.2⟩ out hsR a1 L hL hLi g₀ S hS
      (hA v₁ a1 a2) l0 (hc.le.trans (min_le_left _ _)) ha hq
  · have hv' : v₂ ≠ s ∧ v₂ ≠ conjPlace d.K s := by
      by_cases e : v₁ = s
      · subst e; exact ⟨b1, b3⟩
      · have e' : v₁ = conjPlace d.K s := by
          by_contra e''; exact hv ⟨e, e''⟩
        subst e'
        exact ⟨fun h => b3 (by rw [h, cPl_cPl]) |>.elim, b1⟩
    exact exists_new_iwahori_eigenforms ⟨kit, hG, hs, b2, eg.oc, At s hsR hs, At v₂ b4 b2, hv'.1, hv'.2⟩ out hsR b4 L hL hLi g₀ S hS
      (hA v₂ b4 b2) l0 (hc.le.trans (min_le_right _ _)) ha hq
end HilbertGaloisRepresentation.IsRamificationPair
namespace HilbertGaloisRepresentation.A
theorem levelRaising_of_satakeRatio (hG : SatakeRatioForcesDetOneInvariance) : LRz := HilbertGaloisRepresentation.IsRamificationPair.levelRaising_modPrimePower hG
end HilbertGaloisRepresentation.A
end
end

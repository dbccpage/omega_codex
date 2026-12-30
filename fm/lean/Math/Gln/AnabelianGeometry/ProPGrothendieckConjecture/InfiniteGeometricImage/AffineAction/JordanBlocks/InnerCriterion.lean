import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.JordanBlocks.UnipotentClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}

theorem hom_on_subgroup_sub {O : Subgroup Y.Q} {a b : Y.Q → ℂ_[p]} (ha : IsZeroExtendedHom O a) (hb : IsZeroExtendedHom O b) : IsZeroExtendedHom O (a - b) :=
  ⟨ha.1.sub hb.1, fun y o => by simp [ha.2.1 y o, hb.2.1 y o], fun y u z v => by
    simp only [Pi.sub_apply, ha.2.2 y u z v, hb.2.2 y u z v]; ring⟩

variable (τ : Multiplicative ℤ_[p] →* MulAut Y.Q) (c : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => τ z.1 z.2)
include c

theorem exists_compact_line_inner_group_pow_mem_layer : ∃ D : Subgroup (MulAut Y.Q), IsCompactOverInner D ∧ (∀ k, k ∈ D ↔ ∃ y z, k = conj y * τ z) ∧
    ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → ∀ k ∈ D, ∃ n ≠ 0, ∀ j : ℕ, ∃ y ∈ O, ∃ z, k ^ (n * j) = conj y * τ (z ^ j) := by
  let _ : TopologicalSpace (Y.Q ⋊[τ] Multiplicative ℤ_[p]) := .induced SemidirectProduct.equivProd inferInstance
  have i : Topology.IsInducing (SemidirectProduct.equivProd (φ := τ)) := ⟨rfl⟩
  have c1 : Continuous (SemidirectProduct.left (φ := τ)) := continuous_fst.comp i.continuous
  have c2 : Continuous (SemidirectProduct.right (φ := τ)) := continuous_snd.comp i.continuous
  have : IsTopologicalGroup (Y.Q ⋊[τ] Multiplicative ℤ_[p]) :=
    { continuous_mul := i.continuous_iff.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := i.continuous_iff.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv) }
  have : CompactSpace (Y.Q ⋊[τ] Multiplicative ℤ_[p]) := (SemidirectProduct.equivProd.toHomeomorphOfIsInducing i).symm.compactSpace
  have ct := fun z => c.comp (Continuous.prodMk_right z)
  let κ : Y.Q ⋊[τ] Multiplicative ℤ_[p] →* MulAut Y.Q := SemidirectProduct.lift conj τ fun z => MonoidHom.ext fun q => MulEquiv.ext fun y => by simp
  have ke : ∀ e, κ e = conj e.left * τ e.right := fun _ => rfl
  refine ⟨κ.range, ⟨by rintro _ ⟨q, rfl⟩; exact ⟨.inl q, SemidirectProduct.lift_inl ..⟩, _, _, _, ‹_›, ‹_›, κ,
    (c1.fst'.mul (c.comp (c2.fst'.prodMk continuous_snd))).mul c1.fst'.inv, rfl⟩,
    fun k => ⟨by rintro ⟨e, rfl⟩; exact ⟨e.left, e.right, ke e⟩, by rintro ⟨y, z, rfl⟩; exact ⟨⟨y, z⟩, rfl⟩⟩, ?_⟩
  rintro O cO _ ⟨e, rfl⟩
  let H : Subgroup (Y.Q ⋊[τ] Multiplicative ℤ_[p]) :=
    ⟨⟨⟨{e | e.left ∈ O}, fun a b => mul_mem a (cO.2 _ (ct _) _ b)⟩, one_mem O⟩, fun a => cO.2 _ (ct _) _ (inv_mem a)⟩
  have := H.quotient_finite_of_isOpen (cO.1.preimage c1)
  obtain ⟨n, n0, -, hn⟩ := H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite e
  refine ⟨n, n0.ne', fun j => ⟨((e ^ n) ^ j).left, pow_mem hn j, (e ^ n).right, ?_⟩⟩
  rw [← map_pow, pow_mul, ke, show ((e ^ n) ^ j).right = (e ^ n).right ^ j from map_pow SemidirectProduct.rightHom _ _]

theorem Vu_of_Vu_zpowers {D : Subgroup (MulAut Y.Q)}
    (hD : ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → ∀ k ∈ D, ∃ n ≠ 0, ∀ j : ℕ, ∃ y ∈ O, ∃ z, k ^ (n * j) = conj y * τ (z ^ j))
    (vu : IsVirtuallyUnipotentOnLayers (.zpowers (τ (ofAdd 1)))) : IsVirtuallyUnipotentOnLayers D := by
  intro k hk O cO
  obtain ⟨a, a0, N, m, eo, -⟩ := vu _ (Subgroup.mem_zpowers _) O cO
  obtain ⟨n, n0, h⟩ := hD O cO k hk
  obtain ⟨y, yO, z, e⟩ := h a
  refine ⟨n * a, mul_ne_zero n0 a0, _, m, fun l hl => ?_, rfl⟩
  rw [e]
  have ze : z ^ a = ofAdd (z.toAdd * a) := by rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]
  have cτ : Continuous (τ (z ^ a)) := c.comp (Continuous.prodMk_right _)
  have st : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → (pb (conj y * τ (z ^ a)) - 1) l = (pb (τ (z ^ a)) - 1) l ∧ IsZeroExtendedHom O ((pb (τ (z ^ a)) - 1) l) := fun l hl =>
    ⟨congrArg (fun f : Y.Q → ℂ_[p] => f ∘ ⇑(τ (z ^ a)) - l) (C.form_comp_conj hl yO), hom_on_subgroup_sub (C.isForm_comp_of_isOpenInvariant hl cτ (C.Ke_of_Cr cO cτ)) hl⟩
  have key : ∀ (m : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom O l → ((pb (conj y * τ (z ^ a)) - 1) ^ m) l = ((pb (τ (z ^ a)) - 1) ^ m) l := by
    intro m
    induction m with
    | zero => intro l _; rfl
    | succ m ih =>
      intro l hl
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, (st l hl).1, ih _ (st l hl).2]
  refine (key m l hl).trans ?_
  rw [ze]
  exact unipotent_closure_powers τ c hl.1 a m (eo l hl) _

theorem conj_line_mul_inv_scaled_mem_inner {s : MulAut Y.Q} (cs : Continuous s) {q : ℤ_[p]ˣ} (rel : s * τ (ofAdd 1) * s⁻¹ * (τ (ofAdd q.1))⁻¹ ∈ In Y) (z : ℤ_[p]) :
    s * τ (ofAdd z) * s⁻¹ * (τ (ofAdd (q * z)))⁻¹ ∈ In Y := by
  have nI : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ g; exact ⟨g y, by ext; simp⟩⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ_[p] → MulAut Y.Q, F = fun z => s * τ (ofAdd z) * s⁻¹ * (τ (ofAdd (q * z)))⁻¹ := ⟨_, rfl⟩
  have cf : Continuous fun a : (ℤ_[p] × Y.Q) × Y.Q => F a.1.1 a.2 := by
    have e : (fun a : (ℤ_[p] × Y.Q) × Y.Q => F a.1.1 a.2) = fun a => s (τ (ofAdd a.1.1) (s⁻¹ (τ (ofAdd (q * a.1.1))⁻¹ a.2))) := by
      funext a; rw [hF, map_inv]; rfl
    rw [e]
    have z1 : Continuous fun a : (ℤ_[p] × Y.Q) × Y.Q => a.1.1 := continuous_fst.comp continuous_fst
    exact cs.comp (c.comp ((continuous_ofAdd.comp z1).prodMk ((C.continuous_inv_mulAut_of_t2 cs).comp
      (c.comp ((continuous_ofAdd.comp (continuous_const.mul z1)).inv.prodMk continuous_snd)))))
  have cS : IsClosed {a : ℤ_[p] × Y.Q | ∀ x, F a.1 x = a.2 * x * a.2⁻¹} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (cf.comp (continuous_id.prodMk continuous_const))
      ((continuous_snd.mul continuous_const).mul continuous_snd.inv)
  have cl := isClosedMap_fst_of_compactSpace _ cS
  have nat : ∀ n : ℕ, F n ∈ In Y := fun n => by
    have r : (QuotientGroup.mk' (In Y)) s * (QuotientGroup.mk' (In Y)) (τ (ofAdd 1)) * ((QuotientGroup.mk' (In Y)) s)⁻¹
        = (QuotientGroup.mk' (In Y)) (τ (ofAdd q.1)) := mul_inv_eq_one.1 (by simpa using (QuotientGroup.eq_one_iff (N := In Y) _).2 rel)
    have e1 : τ (ofAdd (n : ℤ_[p])) = τ (ofAdd 1) ^ n := by rw [← nsmul_one, ofAdd_nsmul, map_pow]
    have e2 : τ (ofAdd (q * (n : ℤ_[p]))) = τ (ofAdd q.1) ^ n := by rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
    refine (QuotientGroup.eq_one_iff (N := In Y) _).1 ?_
    change (QuotientGroup.mk' (In Y)) (F n) = 1
    rw [hF]
    simp only [map_mul, map_inv, e1, e2, map_pow]
    rw [← conj_pow, r, mul_inv_cancel]
  have m : z ∈ Prod.fst '' {a : ℤ_[p] × Y.Q | ∀ x, F a.1 x = a.2 * x * a.2⁻¹} := closure_minimal (by
    rintro _ ⟨n, rfl⟩
    obtain ⟨y, hy⟩ := nat n
    exact ⟨(n, y), fun x => by rw [← hy]; rfl, rfl⟩) cl (PadicInt.denseRange_natCast z)
  obtain ⟨⟨_, y⟩, h, rfl⟩ := m
  rw [hF] at h
  exact ⟨y, MulEquiv.ext fun x => (h x).symm⟩

theorem mem_normalizer_line_inner_group {D : Subgroup (MulAut Y.Q)} (hD : ∀ k, k ∈ D ↔ ∃ y z, k = conj y * τ z) {s : MulAut Y.Q} (cs : Continuous s) {q : ℤ_[p]ˣ}
    (rel : s * τ (ofAdd 1) * s⁻¹ * (τ (ofAdd q.1))⁻¹ ∈ In Y) : s ∈ Subgroup.normalizer (D : Set (MulAut Y.Q)) := by
  have A : ∀ z : ℤ_[p], s * τ (ofAdd z) * s⁻¹ ∈ D := fun z => by
    obtain ⟨y, hy⟩ := conj_line_mul_inv_scaled_mem_inner τ c cs rel z
    exact (hD _).2 ⟨y, ofAdd (q * z), by rw [hy]; group⟩
  have B : ∀ z : ℤ_[p], s⁻¹ * τ (ofAdd z) * s⁻¹⁻¹ ∈ D := fun z => by
    obtain ⟨y, hy⟩ := conj_line_mul_inv_scaled_mem_inner τ c cs rel (q⁻¹.1 * z)
    rw [Units.mul_inv_cancel_left] at hy
    refine (hD _).2 ⟨s⁻¹ y⁻¹, ofAdd (q⁻¹.1 * z), ?_⟩
    have e : τ (ofAdd z) = (conj y)⁻¹ * s * τ (ofAdd (q⁻¹.1 * z)) * s⁻¹ := by rw [hy]; group
    have f : conj (s⁻¹ y⁻¹) = s⁻¹ * (conj y)⁻¹ * s := by ext x; simp
    rw [e, f]; group
  exact P.cg_nz (fun σ => ∀ z : ℤ_[p], σ * τ (ofAdd z) * σ⁻¹ ∈ D) A B fun σ h k hk => by
    obtain ⟨y, z, rfl⟩ := (hD k).1 hk
    have f : conj (σ y) = σ * conj y * σ⁻¹ := by ext x; simp
    have g : σ * (conj y * τ z) * σ⁻¹ = conj (σ y) * (σ * τ z * σ⁻¹) := by rw [f]; group
    change σ * (conj y * τ z) * σ⁻¹ ∈ D
    rw [g]
    exact D.mul_mem ((hD _).2 ⟨σ y, 1, by simp⟩) (h z.toAdd)

theorem eq_one_of_trivial_on_homs {U : Subgroup Y.Q} (cU : IsOpenCharacteristicSubgroup U) {l₀ : Y.Q → ℂ_[p]} (h0 : IsZeroExtendedHom U l₀) (n0 : lg (τ (ofAdd 1)) l₀ ≠ 0) {y : Y.Q} {z : Multiplicative ℤ_[p]}
    (h : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ ⇑(conj y * τ z) = l) : z = 1 := by
  by_contra z1
  have cc : ∀ g : Y.Q, Continuous (conj g) := fun g => (C.hasMultiplier_conj_one g).1
  have hc : ∀ (g : Y.Q) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom U l → IsZeroExtendedHom U (l ∘ conj g) := fun g l hl => C.isForm_comp_of_isOpenInvariant hl (cc g) (C.Ke_of_Cr cU (cc g))
  have a : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ τ z = l ∘ conj y⁻¹ := fun l hl => by
    rw [← h (l ∘ conj y⁻¹) (hc _ _ hl)]; funext x; simp [mul_assoc]
  have b : ∀ (m : ℕ) (l : Y.Q → ℂ_[p]), IsZeroExtendedHom U l → l ∘ τ (z ^ m) = l ∘ conj (y⁻¹ ^ m) := by
    intro m
    induction m with
    | zero => intro l _; simp
    | succ m ih =>
      intro l hl
      rw [pow_succ, pow_succ, map_mul, map_mul]
      change (l ∘ τ (z ^ m)) ∘ τ z = (l ∘ conj (y⁻¹ ^ m)) ∘ conj y⁻¹
      rw [ih l hl, a _ (hc _ _ hl)]
  have := U.quotient_finite_of_isOpen cU.1
  obtain ⟨m, m0, -, hm⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite y⁻¹
  have f := (b m l₀ h0).trans (C.form_comp_conj h0 hm)
  rw [show z ^ m = ofAdd (m • z.toAdd) by rw [ofAdd_nsmul, ofAdd_toAdd]] at f
  exact n0 (log_eq_zero_of_fixed_by_line_point τ c h0.1 (smul_ne_zero m0.ne' fun o => z1 (toAdd_eq_zero.1 o)) f)

end ProPGrothendieck.SO.A

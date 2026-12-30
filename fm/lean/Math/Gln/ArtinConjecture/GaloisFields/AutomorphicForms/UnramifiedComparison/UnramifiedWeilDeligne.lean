import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open LocalCorrespondence (WD)
open ArtinGalois.Par (mult)
open ArtinGalois.Pair (ps)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := rfl

def weilDegreeHom₁₂ (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ where
  toFun w := .ofAdd (LocalCorrespondence.LF.deg w)
  map_one' := rfl
  map_mul' a b := by rw [deg_mul]; rfl

theorem deg_zpow (a : x.W) (j : ℤ) : LocalCorrespondence.LF.deg (a ^ j) = j * LocalCorrespondence.LF.deg a := by
  have h : Multiplicative.toAdd (weilDegreeHom₁₂ x (a ^ j)) = Multiplicative.toAdd ((weilDegreeHom₁₂ x a) ^ j) := by rw [map_zpow]
  rw [toAdd_zpow] at h
  exact h.trans (smul_eq_mul ..)

theorem deg_pow (a : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (a ^ m) = m * LocalCorrespondence.LF.deg a := by
  simpa using deg_zpow a (m : ℤ)

def unramifiedQuasiCharacter (x : LocalCorrespondence.LF) (z : ℂˣ) : x.W →* ℂˣ where
  toFun w := z ^ (-LocalCorrespondence.LF.deg w)
  map_one' := by simp [show LocalCorrespondence.LF.deg (1 : x.W) = 0 from rfl]
  map_mul' a b := by rw [deg_mul, neg_add, _root_.zpow_add]

theorem unramifiedQuasiCharacter_eq_one_of_deg_eq_zero (z : ℂˣ) (w : x.W) (h : LocalCorrespondence.LF.deg w = 0) : unramifiedQuasiCharacter x z w = 1 := by
  simp [unramifiedQuasiCharacter, h]

theorem rho_zero {V : WD x n} (hV : V.inv = ⊤) {w : x.W} (hw : LocalCorrespondence.LF.deg w = 0) : V.ρ w = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun a => ?_
  have ha : a ∈ V.inv := hV ▸ Submodule.mem_top
  simp only [WD.inv, Submodule.mem_iInf] at ha
  have := ha w hw
  simpa [LinearMap.mem_ker, Matrix.sub_mulVec, sub_eq_zero] using this

theorem inv_top {V : WD x n} (h : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w = 1) : V.inv = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  simp only [WD.inv, Submodule.mem_iInf]
  intro w hw
  simp [h w hw]

theorem eig_eq {V : WD x n} (hV : V.inv = ⊤) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (z : ℂˣ) :
    (⨅ w, LinearMap.ker (V.ρ w - (unramifiedQuasiCharacter x z w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin : Submodule ℂ (Fin n → ℂ)) =
      Module.End.eigenspace (V.ρ Φ).mulVecLin (z : ℂ) := by
  ext a
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  refine ⟨fun h => by simpa [unramifiedQuasiCharacter, hΦ] using h Φ, fun h w => ?_⟩
  have hi : V.ρ Φ⁻¹ *ᵥ a = ((z⁻¹ : ℂˣ) : ℂ) • a := by
    have e : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ a) = a := by rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_smul] at e
    conv_rhs => rw [← e]
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hp : ∀ j : ℤ, V.ρ (Φ ^ j) *ᵥ a = ((z ^ j : ℂˣ) : ℂ) • a := by
    intro j
    induction j with
    | zero => simp
    | succ k ih => rw [_root_.zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, _root_.zpow_add_one, Units.val_mul, mul_comm]
    | pred k ih => rw [_root_.zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, hi, Matrix.mulVec_smul, ih, smul_smul, _root_.zpow_sub_one, Units.val_mul, mul_comm]
  have hd : LocalCorrespondence.LF.deg ((Φ ^ (-LocalCorrespondence.LF.deg w))⁻¹ * w) = 0 := by
    rw [← _root_.zpow_neg, deg_mul, deg_zpow, hΦ]; ring
  have hw : V.ρ w = V.ρ (Φ ^ (-LocalCorrespondence.LF.deg w)) := by
    conv_lhs => rw [show w = Φ ^ (-LocalCorrespondence.LF.deg w) * ((Φ ^ (-LocalCorrespondence.LF.deg w))⁻¹ * w) by group]
    rw [map_mul, rho_zero hV hd, mul_one]
  rw [hw, hp]
  rfl

theorem eigs {V : WD x n} (hV : V.inv = ⊤) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ∃ R : Multiset ℂ, R.card = n ∧ (0 : ℂ) ∉ R ∧ (∀ m : ℕ, V.tr (Φ ^ m) = ps R m) ∧
      (∀ z : ℂˣ, mult V (unramifiedQuasiCharacter x z) = R.count (z : ℂ)) ∧ (V.ρ Φ).charpoly.roots = R := by
  set f : Module.End ℂ (Fin n → ℂ) := (V.ρ Φ).mulVecLin with hf
  set E := fun z : ℂ => Module.End.eigenspace f z
  let s : Finset ℂ := f.finite_hasEigenvalue.toFinset
  have hs : ∀ z, z ∉ s → E z = ⊥ := fun z hz => by
    simpa [s, Module.End.hasEigenvalue_iff] using hz
  have h0 : E 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    rw [Module.End.mem_eigenspace_iff, zero_smul] at ha
    have e : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ a) = a := by rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [show V.ρ Φ *ᵥ a = 0 from ha, Matrix.mulVec_zero] at e
    exact e.symm
  have htop : (⨆ z : s, E z) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun z => ?_
    rw [(V.ss Φ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    by_cases hz : z ∈ s
    · exact le_iSup (fun z : s => E z) ⟨z, hz⟩
    · exact (hs z hz).trans_le bot_le
  have hI : DirectSum.IsInternal fun z : s => E z :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨(Module.End.eigenspaces_iSupIndep f).comp Subtype.coe_injective, htop⟩
  let R : Multiset ℂ := ∑ z : s, Multiset.replicate (Module.finrank ℂ (E z)) (z : ℂ)
  have htr : ∀ m : ℕ, V.tr (Φ ^ m) = ps R m := by
    intro m
    have he : ∀ (z : s), ∀ a ∈ E z, (f ^ m) a = ((z : ℂ) ^ m) • a := by
      intro z a ha
      rw [Module.End.mem_eigenspace_iff] at ha
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, Module.End.mul_apply, ha, map_smul, ih, smul_smul, pow_succ, mul_comm]
    have hm : ∀ z : s, Set.MapsTo (f ^ m) (E z) (E z) := fun z a ha => by
      show (f ^ m) a ∈ E z
      rw [he z a ha]; exact Submodule.smul_mem _ _ ha
    have e : (f ^ m) = Matrix.toLin' (V.ρ (Φ ^ m)) := by
      rw [map_pow, hf, ← Matrix.toLin'_apply', Matrix.toLin'_pow]
    have h := LinearMap.trace_eq_sum_trace_restrict hI hm
    have et : V.tr (Φ ^ m) = LinearMap.trace ℂ (Fin n → ℂ) (f ^ m) := by
      rw [e, Matrix.trace_toLin'_eq]; rfl
    refine (et.trans h).trans ?_
    rw [show ps R m = ∑ z : s, ps (Multiset.replicate (Module.finrank ℂ (E z)) (z : ℂ)) m from
      map_sum ({ toFun := fun t => ps t m, map_zero' := by simp [ps], map_add' := fun x y => by simp [ps] } :
        Multiset ℂ →+ ℂ) _ _]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : LinearMap.restrict _ (hm z) = ((z : ℂ) ^ m) • (LinearMap.id : E z →ₗ[ℂ] E z) :=
      LinearMap.ext fun a => Subtype.ext (he z a.1 a.2)
    rw [this, map_smul, LinearMap.trace_id]
    simp [ps, mul_comm]
  have hcount : ∀ z : ℂ, R.count z = Module.finrank ℂ (E z) := by
    intro z
    rw [Multiset.count_sum']
    by_cases hz : z ∈ s
    · rw [Finset.sum_eq_single ⟨z, hz⟩]
      · simp
      · intro b _ hb
        simp [Multiset.count_replicate, show (b : ℂ) ≠ z from fun e => hb (Subtype.ext e)]
      · simp
    · rw [hs z hz, finrank_bot]
      exact Finset.sum_eq_zero fun b _ => by
        simp [Multiset.count_replicate, show (b : ℂ) ≠ z from fun e => hz (e ▸ b.2)]
  refine ⟨R, ?_, ?_, htr, fun z => ?_, ?_⟩
  · have h := htr 0
    simpa [WD.tr, ps] using h.symm
  · rw [← Multiset.count_eq_zero, hcount, h0, finrank_bot]
  · rw [hcount]
    show Module.finrank ℂ _ = _
    rw [eig_eq hV hΦ]
  · refine Multiset.ext' fun z => ?_
    rw [Polynomial.count_roots, hcount, ← Matrix.charpoly_mulVecLin, ← hf, ← LinearMap.finrank_maxGenEigenspace_eq,
      (V.ss Φ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]

theorem mult_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {c : ι → ℂ} {U : WD x n}
    (hc : ∀ i, c i = 0) (h : WD.IsSum V c U) (μ : x.W →* ℂˣ) (I : Finset ι) :
    ∑ i ∈ I, mult (V i) μ ≤ mult U μ := by
  obtain ⟨hn, j, hj, hr⟩ := h
  let T : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hj]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single i a, ?_⟩
    simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hi : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi_fintype]; simp [hn])).2 hs
  refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans ?_
  unfold mult
  rw [← Module.finrank_pi_fintype]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict _ (T ∘ₗ LinearMap.pi fun i => Submodule.subtype _ ∘ₗ LinearMap.proj i) fun a => ?_) ?_
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro w
    simp only [T, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha := (Submodule.mem_iInf _).1 (a i).2 w
    have e := (hr i).2 w
    simp only [hc i, LocalCorrespondence.LF.nrm, mul_zero, Complex.cpow_zero, one_smul] at e
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at ha
    simp [sub_eq_zero]
    rw [e, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul]
  · intro a b hab
    have := hi (congrArg Subtype.val hab)
    exact funext fun i => Subtype.ext (congrFun this i)

theorem eigs_le {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {c : ι → ℂ} {U : WD x n} {k : ℕ} {W : WD x k}
    (hc : ∀ i, c i = 0) (h : WD.IsSum V c U) (hW : W.inv = ⊤) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (I : Finset ι)
    (hV : ∀ i ∈ I, (V i).inv = ⊤) (hm : ∀ z : ℂˣ, mult U (unramifiedQuasiCharacter x z) = mult W (unramifiedQuasiCharacter x z))
    (hk : ∑ i ∈ I, d i = k) (m : ℕ) : ∑ i ∈ I, (V i).tr (Φ ^ m) = W.tr (Φ ^ m) := by
  obtain ⟨R, hR, hR0, hRt, hRm, -⟩ := eigs hW hΦ
  choose P hP hP0 hPt hPm hPr using fun i : I => eigs (hV i.1 i.2) hΦ
  have hle : ∑ i : I, P i ≤ R := by
    refine Multiset.le_iff_count.2 fun z => ?_
    rw [Multiset.count_sum']
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Multiset.count_eq_zero.2 hR0, fun i => Multiset.count_eq_zero.2 (hP0 i)]
    · calc ∑ i : I, (P i).count z = ∑ i : I, mult (V i) (unramifiedQuasiCharacter x (Units.mk0 z hz)) :=
            Finset.sum_congr rfl fun i _ => (hPm i (Units.mk0 z hz)).symm
        _ = ∑ i ∈ I, mult (V i) (unramifiedQuasiCharacter x (Units.mk0 z hz)) :=
            Finset.sum_coe_sort I fun i => mult (V i) (unramifiedQuasiCharacter x (Units.mk0 z hz))
        _ ≤ mult U (unramifiedQuasiCharacter x (Units.mk0 z hz)) := mult_sum hc h _ I
        _ = R.count z := by rw [hm, hRm]; rfl
  have he : ∑ i : I, P i = R := Multiset.eq_of_le_of_card_le hle (by
    rw [hR, Multiset.card_sum, ← hk, ← Finset.sum_coe_sort I]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => (hP i).symm))
  rw [hRt, ← he, ← Finset.sum_coe_sort I]
  simp only [hPt]
  exact (map_sum ({ toFun := fun t => ps t m, map_zero' := by simp [ps], map_add' := fun x y => by simp [ps] } :
    Multiset ℂ →+ ℂ) _ _).symm

theorem tr_iso {V U : WD x n} (h : V.Iso U) : U.tr = V.tr := by
  obtain ⟨X, -, hX⟩ := h
  funext w
  have e : U.ρ w = X.val * V.ρ w * X⁻¹.val := by
    rw [← hX w, mul_assoc, Units.mul_inv, mul_one]
  simp only [WD.tr, e]
  rw [Matrix.trace_units_conj]

theorem tensor_unramified_iff_character_unramified {l : ℕ} {V : WD x n} {c : WD x 1} {U : WD x l} (hn : 0 < n) (h : V.IsTensorProductWD c U) (hV : V.Unr) :
    U.Unr ↔ c.Unr := by
  obtain ⟨hl, t, ht, hr⟩ := h
  have hcN : c.N = 0 := by
    obtain ⟨k, hk⟩ := c.nil
    have : ∀ k, (c.N ^ k) 0 0 = (c.N 0 0) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
    have h0 : c.N 0 0 = 0 := by
      have := (this k).symm.trans (congrFun (congrFun hk 0) 0)
      exact eq_zero_of_pow_eq_zero this
    ext i j; fin_cases i; fin_cases j; exact h0
  have hext : ∀ A B : LocalCorrespondence.Mat l, (∀ a b, A *ᵥ t a b = B *ᵥ t a b) → A = B := by
    intro A B e
    apply Matrix.toLin'.injective
    refine LinearMap.ext_on ht ?_
    rintro _ ⟨a, b, rfl⟩
    simpa using e a b
  have hN : U.N = 0 := hext _ _ fun a b => by
    rw [(hr a b).1, hV.1, hcN]; simp
  have hρ : ∀ w, LocalCorrespondence.LF.deg w = 0 → U.ρ w = (c.ρ w 0 0) • (1 : LocalCorrespondence.Mat l) := fun w hw => hext _ _ fun a b => by
    rw [(hr a b).2 w, rho_zero hV.2 hw, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have : c.ρ w *ᵥ b = c.ρ w 0 0 • b := by
      funext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    rw [this, map_smul]
  refine ⟨fun hU => ⟨hcN, inv_top fun w hw => ?_⟩, fun hc => ⟨hN, inv_top fun w hw => ?_⟩⟩
  · have h1 := congrFun (congrFun ((hρ w hw).symm.trans (rho_zero hU.2 hw)) ⟨0, by omega⟩) ⟨0, by omega⟩
    ext i j; fin_cases i; fin_cases j
    simpa using h1
  · rw [hρ w hw, rho_zero hc.2 hw]; simp

theorem tensor_unramified_iff_of_character_unramified {l : ℕ} {V : WD x n} {c : WD x 1} {U : WD x l} (_hn : 0 < n) (h : V.IsTensorProductWD c U) (hc : c.Unr) :
    U.Unr ↔ V.Unr := by
  obtain ⟨hl, t, ht, hr⟩ := h
  let e : Fin 1 → ℂ := fun _ => 1
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin l → ℂ) := t.flip e
  have hs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    refine ⟨b 0 • a, ?_⟩
    have hb : b = b 0 • e := by funext i; fin_cases i; simp [e]
    rw [map_smul]
    show b 0 • t a e = t a b
    conv_rhs => rw [hb, map_smul]
  have hi : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl])).2 hs
  have hext : ∀ A B : LocalCorrespondence.Mat l, (∀ a, A *ᵥ T a = B *ᵥ T a) → A = B := fun A B h => by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    obtain ⟨a, rfl⟩ := hs y
    simpa using h a
  have hN : ∀ a, U.N *ᵥ T a = T (V.N *ᵥ a) := fun a => by
    show U.N *ᵥ t a e = t (V.N *ᵥ a) e
    rw [(hr a e).1, hc.1]; simp
  have hρ : ∀ w, LocalCorrespondence.LF.deg w = 0 → ∀ a, U.ρ w *ᵥ T a = T (V.ρ w *ᵥ a) := fun w hw a => by
    show U.ρ w *ᵥ t a e = t (V.ρ w *ᵥ a) e
    rw [(hr a e).2 w, rho_zero hc.2 hw, Matrix.one_mulVec]
  refine ⟨fun h => ⟨?_, inv_top fun w hw => ?_⟩, fun h => ⟨hext _ _ fun a => ?_, inv_top fun w hw => hext _ _ fun a => ?_⟩⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun a => hi ?_
    simp [← hN, h.1]
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun a => hi ?_
    simp [← hρ w hw, rho_zero h.2 hw]
  · rw [hN, h.1]; simp
  · rw [hρ w hw, rho_zero h.2 hw]; simp

end ArtinGaloisProofs.UnramifiedTensorGaloisPlaces

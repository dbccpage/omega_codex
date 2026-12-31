import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DivergenceTheorem.Rays
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z Filter Topology Set
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.z6div
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem alt_det {n : ℕ} (o : Fin (n + 1) ≃ X.ι) (f : X.H [⋀^Fin (n + 1)]→L[ℝ] ℂ) (L : X.H →ₗ[ℝ] X.H) :
    f (fun i => L (X.e (o i))) = ((LinearMap.det L : ℝ) : ℂ) * f (fun i => X.e (o i)) := by
  let b : Module.Basis (Fin (n + 1)) ℝ X.H := (Module.Basis.ofEquivFun (ArtinGaloisProofs.z6quo.entryCoordinatesEquiv X)).reindex o.symm
  have hb : ∀ i, b i = X.e (o i) := fun i => by
    apply (ArtinGaloisProofs.z6quo.entryCoordinatesEquiv X).injective
    funext j
    obtain ⟨a, p, q⟩ := j
    simp [b, ArtinGaloisProofs.z6quo.entryCoordinatesEquiv, Setup.e, Pi.single_apply]
  have e1 : (fun i => L (X.e (o i))) = L ∘ b := funext fun i => by simp [hb]
  have e2 : (fun i => X.e (o i)) = (b : Fin (n + 1) → X.H) := funext fun i => (hb i).symm
  rw [e1, e2]
  set g := f.toAlternatingMap
  have h2 : ∀ h : X.H [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ, h (L ∘ b) = LinearMap.det L * h b := fun h => by
    conv_lhs => rw [h.eq_smul_basis_det b]
    rw [AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_eq_mul, mul_comm]
  show g (L ∘ b) = _ * g b
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    exact h2 (Complex.reLm.compAlternatingMap g)
  · rw [Complex.im_ofReal_mul]
    exact h2 (Complex.imLm.compAlternatingMap g)

theorem nat {n : ℕ} (o : Fin (n + 1) ≃ X.ι) (bt bt' : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) (g : GL (Fin N) K) {x : X.H}
    (hx : x ∈ X.cone) (hbt : DifferentiableAt ℝ bt (X.act g x))
    (heq : ∀ y ∈ X.cone, ∀ v, bt' y v = bt (X.act g y) (fun i => X.act g (v i))) :
    extDeriv bt' x (fun i => X.e (o i)) = (ArtinGaloisProofs.z6quo.cc g : ℂ) * extDeriv bt (X.act g x) (fun i => X.e (o i)) := by
  let A : X.H →L[ℝ] X.H := LinearMap.toContinuousLinearMap (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)
  have hA : ∀ y, A y = X.act g y := fun y => rfl
  have hev : bt' =ᶠ[𝓝 x] fun y => (bt (A y)).compContinuousLinearMap (fderiv ℝ A y) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    ext v
    rw [A.fderiv, ContinuousAlternatingMap.compContinuousLinearMap_apply, heq y hy v]
    rfl
  rw [hev.extDeriv_eq, extDeriv_pullback (f := ⇑A) (r := ⊤) (x := x) (hA x ▸ hbt) A.contDiff.contDiffAt (by simp), A.fderiv,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have := alt_det X o (extDeriv bt (A x)) (ArtinGaloisProofs.z6quo.coneActionLinear₂ X g)
  rw [← ArtinGaloisProofs.z6quo.det_coneActionLinear X g]
  exact this

def nu (x : X.H) : X.H := (X.detProduct₂ x) ^ (-(1 / ((N * X.Φ.card : ℕ) : ℝ))) • x

theorem nu_smul (hΦ : Nonempty X.Φ) {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) : nu X (r • x) = nu X x := by
  have hd := d_pos X hΦ
  have hp := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
  unfold nu
  rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, Real.mul_rpow (pow_pos hr _).le hp.le, smul_smul, mul_assoc]
  congr 1
  have : (r ^ (N * X.Φ.card)) ^ (-(1 / ((N * X.Φ.card : ℕ) : ℝ))) = r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Nat.cast_mul, mul_neg, mul_one_div_cancel (by exact_mod_cast hd.ne'),
      Real.rpow_neg_one]
  rw [this, mul_comm (X.detProduct₂ x ^ _), ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

theorem contDiffOn_nu : ContDiffOn ℝ ∞ (nu X) X.cone :=
  ((contDiff_dete₂ X).contDiffOn.rpow_const_of_ne fun x hx => (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx).ne').smul contDiffOn_id

theorem nu_cone {x : X.H} (hx : x ∈ X.cone) : nu X x ∈ X.cone :=
  ArtinGaloisProofs.z6quo.smul_cone X (Real.rpow_pos_of_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx) _) hx

theorem nu_inv (hΦ : Nonempty X.Φ) {x : X.H} (hx : x ∈ X.cone) :
    x = (X.detProduct₂ x) ^ (1 / ((N * X.Φ.card : ℕ) : ℝ)) • nu X x := by
  have hp := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
  unfold nu
  rw [smul_smul, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_smul]

theorem bump {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ) :
    ∃ (b : X.H → ℝ) (L : Set X.H), IsCompact L ∧ L ⊆ X.cone ∧ ContDiffOn ℝ ∞ b X.cone ∧ (∀ x, 0 ≤ b x) ∧
      (∀ x, b x ≤ 1) ∧ (∀ x ∈ C, 0 < b x) ∧ (∀ x ∈ X.cone, b x ≠ 0 → x ∈ RaysOver X L) ∧
      (∀ x ∈ X.cone, ∀ r : ℝ, 0 < r → b (r • x) = b x) := by
  have hK0 : IsCompact (nu X '' C) := hC.image_of_continuousOn ((contDiffOn_nu X).continuousOn.mono hCc)
  have hK0c : nu X '' C ⊆ X.cone := by rintro _ ⟨x, hx, rfl⟩; exact nu_cone X (hCc hx)
  obtain ⟨L, hL, hKL, hLc⟩ := exists_compact_between hK0 (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hK0c
  obtain ⟨κ, hκs, hκd, hκr⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := ⊤)
  refine ⟨fun x => κ (nu X x), L, hL, hLc, ?_, fun x => (hκr ⟨_, rfl⟩).1, fun x => (hκr ⟨_, rfl⟩).2, ?_, ?_, ?_⟩
  · exact hκd.comp_contDiffOn (contDiffOn_nu X)
  · intro x hx
    have h1 : nu X x ∈ Function.support κ := by rw [hκs]; exact hKL ⟨x, hx, rfl⟩
    exact lt_of_le_of_ne (hκr ⟨_, rfl⟩).1 (Ne.symm h1)
  · intro x hx hb
    have h1 : nu X x ∈ L := interior_subset (hκs ▸ hb)
    exact ⟨_, Real.rpow_pos_of_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx) _, nu X x, h1, nu_inv X hΦ hx⟩
  · intro x hx r hr
    simp only [nu_smul X hΦ hr hx]

theorem ray_bd (hΦ : Nonempty X.Φ) {L : Set X.H} (hL : IsCompact L) (hLc : L ⊆ X.cone) {l1 l2 : ℝ} (hl1 : 0 < l1) :
    ∃ L' : Set X.H, IsCompact L' ∧ L' ⊆ X.cone ∧ ∀ r : ℝ, 0 < r → ∀ x ∈ L,
      l1 ≤ X.detProduct₂ (r • x) → X.detProduct₂ (r • x) ≤ l2 → r • x ∈ L' := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, Set.empty_subset _, fun r _ x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨p, hp, hlo⟩ := hL.exists_isMinOn hne (contDiff_dete₂ X).continuous.continuousOn
  obtain ⟨q, hq, hhi⟩ := hL.exists_isMaxOn hne (contDiff_dete₂ X).continuous.continuousOn
  have hε1 := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hLc hp)
  have hε2 := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hLc hq)
  set d := N * X.Φ.card
  have hd : 1 ≤ d := by have := d_pos X hΦ; exact_mod_cast this
  set ρ1 := min 1 (l1 / X.detProduct₂ q)
  set ρ2 := max 1 (l2 / X.detProduct₂ p)
  have hρ1 : 0 < ρ1 := lt_min one_pos (div_pos hl1 hε2)
  refine ⟨(fun z : ℝ × X.H => z.1 • z.2) '' (Icc ρ1 ρ2 ×ˢ L),
    (isCompact_Icc.prod hL).image (continuous_fst.smul continuous_snd), ?_, fun r hr x hx h1 h2 => ?_⟩
  · rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact ArtinGaloisProofs.z6quo.smul_cone X (hρ1.trans_le hr.1) (hLc hx)
  refine ⟨(r, x), ⟨⟨?_, ?_⟩, hx⟩, rfl⟩
  · rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul] at h1
    have hx2 : X.detProduct₂ x ≤ X.detProduct₂ q := hhi hx
    by_contra hlt
    push Not at hlt
    have hr1 : r < 1 := hlt.trans_le (min_le_left _ _)
    have hrd : r ^ d ≤ r := by
      calc r ^ d ≤ r ^ 1 := pow_le_pow_of_le_one hr.le hr1.le hd
        _ = r := pow_one r
    have : l1 ≤ r * X.detProduct₂ q := h1.trans (mul_le_mul hrd hx2 (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hLc hx)).le hr.le)
    have : l1 / X.detProduct₂ q ≤ r := by rw [div_le_iff₀ hε2]; linarith
    exact absurd (hlt.trans_le (min_le_right _ _)) (not_lt.2 this)
  · rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul] at h2
    have hx1 : X.detProduct₂ p ≤ X.detProduct₂ x := hlo hx
    by_contra hlt
    push Not at hlt
    have hr1 : 1 < r := (le_max_left _ _).trans_lt hlt
    have hrd : r ≤ r ^ d := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ d := pow_le_pow_right₀ hr1.le hd
    have : r * X.detProduct₂ p ≤ l2 := (mul_le_mul hrd hx1 hε1.le (pow_pos hr _).le).trans h2
    have : r ≤ l2 / X.detProduct₂ p := by rw [le_div_iff₀ hε1]; linarith
    exact absurd ((le_max_right _ _).trans_lt hlt) (not_lt.2 this)

theorem stab_mem' {g : GL (Fin N) K} {a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} :
    iK K N g • a = a ↔ a.out⁻¹ * iK K N g * a.out ∈ X.U := by
  conv_lhs => rw [← QuotientGroup.out_eq' a, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul]
  rw [mul_assoc]

def cosetCutoff (b : X.H → ℝ) (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ℝ := if q ∈ Aq then b x else 0

theorem exists_adet_bounds (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) : ∃ β1 β2 : ℝ, 0 < β1 ∧ 0 < β2 ∧ ∀ q ∈ Aq, β1 ≤ Setup.adet q.out ∧ Setup.adet q.out ≤ β2 := by
  refine ⟨∏ q ∈ Aq, min 1 (Setup.adet q.out), 1 + ∑ q ∈ Aq, Setup.adet q.out,
    Finset.prod_pos fun q _ => lt_min one_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _),
    by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Aq) => (ArtinGaloisProofs.z6quo.adelicDet_pos₃ (K := K) (N := N) (Quotient.out i)).le)],
    fun q hq => ⟨?_, ?_⟩⟩
  · rw [← Finset.mul_prod_erase Aq _ hq]
    calc min 1 (Setup.adet q.out) * ∏ x ∈ Aq.erase q, min 1 (Setup.adet x.out) ≤ min 1 (Setup.adet q.out) * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun i _ => (lt_min one_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)).le)
            fun i _ => min_le_left _ _) (lt_min one_pos (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)).le
      _ ≤ _ := by rw [mul_one]; exact min_le_right _ _
  · have h := Finset.single_le_sum (f := fun i : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => Setup.adet i.out)
      (fun i _ => (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _).le) hq
    linarith

theorem loc_fin (hΦ : Nonempty X.Φ) {b : X.H → ℝ} {L : Set X.H} (hL : IsCompact L) (hLc : L ⊆ X.cone)
    (hbs : ∀ x ∈ X.cone, b x ≠ 0 → x ∈ RaysOver X L) (Aq : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) {x : X.H} (hx : x ∈ X.cone)
    (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ V : Set X.H, IsOpen V ∧ x ∈ V ∧ V ⊆ X.cone ∧ ∃ S : Finset (GL (Fin N) K),
      ∀ g ∉ S, ∀ y ∈ V, cosetCutoff X b Aq (X.act g y) (iK K N g • q) = 0 := by
  obtain ⟨C0, hC0, hxC0, hC0c⟩ := exists_compact_subset (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx
  rcases C0.eq_empty_or_nonempty with h0 | hne
  · rw [h0, interior_empty] at hxC0; exact absurd hxC0 (Set.notMem_empty x)
  obtain ⟨p, hp, hlo⟩ := hC0.exists_isMinOn hne (contDiff_dete₂ X).continuous.continuousOn
  obtain ⟨p', hp', hhi⟩ := hC0.exists_isMaxOn hne (contDiff_dete₂ X).continuous.continuousOn
  obtain ⟨β1, β2, hβ1, hβ2, hβ⟩ := exists_adet_bounds X Aq
  have hα := ArtinGaloisProofs.z6quo.adelicDet_pos₃ (K := K) (N := N) q.out
  have hδ1 := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hC0c hp)
  obtain ⟨L', hL', hL'c, hL'p⟩ := ray_bd X hΦ hL hLc (l1 := X.detProduct₂ p * Setup.adet q.out / β2)
    (l2 := X.detProduct₂ p' * Setup.adet q.out / β1) (div_pos (mul_pos hδ1 hα) hβ2)
  have key : ∀ g : GL (Fin N) K, (∃ y ∈ C0, cosetCutoff X b Aq (X.act g y) (iK K N g • q) ≠ 0) →
      iK K N g • q ∈ Aq ∧ ∃ y ∈ C0, X.act g y ∈ L' := by
    rintro g ⟨y, hy, hne⟩
    have hq' : iK K N g • q ∈ Aq := by by_contra h; exact hne (by simp [cosetCutoff, h])
    have hb : b (X.act g y) ≠ 0 := by simpa [cosetCutoff, hq'] using hne
    obtain ⟨r, hr, ℓ, hℓ, he⟩ := hbs _ (ArtinGaloisProofs.z6quo.act_cone X g (hC0c hy)) hb
    refine ⟨hq', y, hy, he ▸ hL'p r hr ℓ hℓ ?_ ?_⟩
    all_goals
      have hm := ArtinGaloisProofs.z6quo.m_T X g (y, q)
      simp only [ArtinGaloisProofs.z6quo.T, Setup.m] at hm
      rw [he] at hm
      have hb1 := (hβ _ hq').1
      have hb2 := (hβ _ hq').2
      have hd1 : X.detProduct₂ p ≤ X.detProduct₂ y := hlo hy
      have hd2 : X.detProduct₂ y ≤ X.detProduct₂ p' := hhi hy
      have hpos := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (ArtinGaloisProofs.z6quo.smul_cone X hr (hLc hℓ))
      have hapos := ArtinGaloisProofs.z6quo.adelicDet_pos₃ (K := K) (N := N) (iK K N g • q).out
    · rw [div_le_iff₀ hβ2]
      calc X.detProduct₂ p * Setup.adet q.out ≤ X.detProduct₂ y * Setup.adet q.out := mul_le_mul_of_nonneg_right hd1 hα.le
        _ = X.detProduct₂ (r • ℓ) * Setup.adet (iK K N g • q).out := hm.symm
        _ ≤ X.detProduct₂ (r • ℓ) * β2 := mul_le_mul_of_nonneg_left hb2 hpos.le
    · rw [le_div_iff₀ hβ1]
      calc X.detProduct₂ (r • ℓ) * β1 ≤ X.detProduct₂ (r • ℓ) * Setup.adet (iK K N g • q).out := mul_le_mul_of_nonneg_left hb1 hpos.le
        _ = X.detProduct₂ y * Setup.adet q.out := hm
        _ ≤ X.detProduct₂ p' * Setup.adet q.out := mul_le_mul_of_nonneg_right hd2 hα.le
  have hfin : {g : GL (Fin N) K | iK K N g • q ∈ Aq ∧ ∃ y ∈ C0, X.act g y ∈ L'}.Finite := by
    have : {g : GL (Fin N) K | iK K N g • q ∈ Aq ∧ ∃ y ∈ C0, X.act g y ∈ L'} ⊆
        ⋃ q' ∈ Aq, {g : GL (Fin N) K | iK K N g • q = q' ∧ ∃ y ∈ C0, X.act g y ∈ L'} := by
      rintro g ⟨hg, hy⟩
      exact Set.mem_biUnion hg ⟨rfl, hy⟩
    refine Set.Finite.subset (Set.Finite.biUnion Aq.finite_toSet fun q' _ => ?_) this
    rcases Set.eq_empty_or_nonempty {g : GL (Fin N) K | iK K N g • q = q' ∧ ∃ y ∈ C0, X.act g y ∈ L'} with h | ⟨g₀, hg₀q, -⟩
    · rw [h]; exact Set.finite_empty
    set C1 := C0 ∪ X.act g₀⁻¹ '' L'
    have hC1 : IsCompact C1 := hC0.union (hL'.image (ArtinGaloisProofs.z6quo.continuous_setup_act X g₀⁻¹))
    have hC1c : C1 ⊆ X.cone := Set.union_subset hC0c (by
      rintro _ ⟨z, hz, rfl⟩; exact ArtinGaloisProofs.z6quo.act_cone X _ (hL'c hz))
    refine ((ArtinGaloisProofs.StabilizerFiniteness.stab_finite X hC1 hC1c q.out).image fun h => g₀ * h).subset ?_
    rintro g ⟨hgq, y, hy, hgy⟩
    refine ⟨g₀⁻¹ * g, ⟨?_, y, Or.inl hy, Or.inr ⟨X.act g y, hgy, ?_⟩⟩, by simp⟩
    · rw [← stab_mem', map_mul, mul_smul, hgq, ← hg₀q, map_inv, inv_smul_smul]
    · rw [ArtinGaloisProofs.z6quo.act_mul]
  refine ⟨interior C0, isOpen_interior, hxC0, interior_subset.trans hC0c, hfin.toFinset, fun g hg y hy => ?_⟩
  by_contra hne
  exact hg (hfin.mem_toFinset.2 (key g ⟨y, interior_subset hy, hne⟩))

end ArtinGaloisProofs.z6div

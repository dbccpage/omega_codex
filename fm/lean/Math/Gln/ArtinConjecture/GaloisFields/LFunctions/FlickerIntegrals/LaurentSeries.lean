import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.SeriesRegrouping
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_x3cont2
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem psi_inv (Q : QL G) : Continuous ⇑(Q.Dx.ψ⁻¹) ∧ Q.Dx.ψ⁻¹ ≠ 1 := by
  refine ⟨?_, inv_ne_one.2 Q.Dx.ne⟩
  have : ⇑(Q.Dx.ψ⁻¹) = fun a => Q.Dx.ψ (-a) := funext fun a => AddChar.inv_apply _ a
  rw [this]
  exact Q.Dx.cont.comp continuous_neg

theorem whittakerModel_mem_right_translate (Q : QL G) {r : ℕ} {σ : LocalCorrespondence.Irr Q.x r} {ψ : AddChar Q.x.K Circle} {W : Q.x.G r → ℂ}
    (hW : W ∈ σ.Wh ψ) (g : Q.x.G r) : (fun h => W (h * g)) ∈ σ.Wh ψ := by
  obtain ⟨L, a, hL, rfl⟩ := hW
  exact ⟨L, σ.π g a, hL, funext fun h => by simp only [map_mul, Module.End.mul_apply]⟩

theorem whittaker_left_invariant_baseUnipotent (Q : QL G) {r : ℕ} {σ : LocalCorrespondence.Irr Q.x r} {W : Q.x.G r → ℂ} (hW : W ∈ σ.Wh Q.Dx.ψ⁻¹)
    (u : Q.y.G r) (hu : IsUpperUnitriangularBase Q u) (g : Q.x.G r) : W (upG Q u * g) = W g := by
  obtain ⟨L, a, hL, rfl⟩ := hW
  have hv : ∀ i j, (upG Q u).val i j = Q.e.f (u.val i j) := fun i j => rfl
  have h := hL (upG Q u) (fun i j hij => by rw [hv, hu.1 hij, map_zero])
    (fun i => by rw [hv, hu.2 i, map_one]) (σ.π g a)
  simp only [map_mul, Module.End.mul_apply]
  rw [h]
  have he : (∑ i, ∑ j, if i.val + 1 = j.val then (upG Q u).val i j else 0) =
      Q.e.f (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) := by
    simp only [map_sum, apply_ite Q.e.f, map_zero, hv]
  rw [he, AddChar.inv_apply, ← map_neg, Q.triv]
  simp

theorem eLast_mul (Q : QL G) {r' : ℕ} (h : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.y.K) :
    Q.eLast (r' + 1) ᵥ* h = h (Fin.last r') := by
  funext j
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last r')]
  · simp [QL.eLast]
  · intro i _ hi
    have : ¬ i.val = r' := fun e => hi (Fin.ext (by simpa using e))
    simp [QL.eLast, this]
  · simp

def gF (Q : QL G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) : Q.x.G r → ℂ :=
  fun a => Q.InertPartialOrbitalIntegral n r Φ a.val (Q.eLast r) * W' a

def Jmu (Q : QL G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (g : Q.x.G r)
    (μ : Fin r → ℤ) : ℂ :=
  (∏ i, (Q.y.q : ℂ) ^ (((r : ℤ) - 1 - 2 * i.val) * μ i)) *
    ∫ kk, gF Q n r Φ W' (upG Q (pt Q.Dy μ kk) * g) ∂(Q.Dy.dk r)

theorem absDet_iwasawaPoint_mul (Q : QL G) {r : ℕ} (g : Q.x.G r) (j : ℤ) (hj : ‖g.val.det‖ = (Q.x.q : ℝ) ^ (-j))
    (μ : Fin r → ℤ) (kk : RamanujanSelberg.KO Q.y.v r) (s : ℂ) :
    Q.absDetPow (upG Q (pt Q.Dy μ kk) * g) s = ((Q.x.q : ℂ) ^ (-s)) ^ ((∑ i, μ i) + j) := by
  unfold QL.absDetPow
  refine cpow_norm _ _ s ?_
  rw [Units.val_mul, det_mul, norm_mul, hj]
  rw [show (upG Q (pt Q.Dy μ kk)).val.det = Q.e.f ((pt Q.Dy μ kk).val.det) from (RingHom.map_det _ _).symm,
    norm_e_exp Q _ _ (norm_det_pt _ _ _), neg_add, zpow_add₀ q_pos.ne']

theorem orbit_series (Q : QL G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ)
    (g : Q.x.G r) (j : ℤ) (hj : ‖g.val.det‖ = (Q.x.q : ℝ) ^ (-j)) (s : ℂ)
    (h : IntNAbs Q.Dy fun h : Q.y.G r =>
      Q.InertPartialOrbitalIntegral n r Φ (upG Q h * g).val (Q.eLast r) * W' (upG Q h * g) * Q.absDetPow (upG Q h * g) s) :
    (Summable fun μ : Fin r → ℤ => Jmu Q n r Φ W' g μ * ((Q.x.q : ℂ) ^ (-s)) ^ ((∑ i, μ i) + j)) ∧
    LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G r =>
      Q.InertPartialOrbitalIntegral n r Φ (upG Q h * g).val (Q.eLast r) * W' (upG Q h * g) * Q.absDetPow (upG Q h * g) s) =
      ∑' μ : Fin r → ℤ, Jmu Q n r Φ W' g μ * ((Q.x.q : ℂ) ^ (-s)) ^ ((∑ i, μ i) + j) := by
  have e : ∀ μ : Fin r → ℤ, (∏ i, (Q.y.q : ℂ) ^ (((r : ℤ) - 1 - 2 * i.val) * μ i)) *
      ∫ kk, LocalCorrespondence.ev (fun h : Q.y.G r =>
        Q.InertPartialOrbitalIntegral n r Φ (upG Q h * g).val (Q.eLast r) * W' (upG Q h * g) * Q.absDetPow (upG Q h * g) s)
        (diagonal (fun i => (Q.Dy.ϖ ^ μ i).val) * kk.1.val) ∂Q.Dy.dk r =
      Jmu Q n r Φ W' g μ * ((Q.x.q : ℂ) ^ (-s)) ^ ((∑ i, μ i) + j) := fun μ => by
    rw [Jmu, mul_assoc, ← integral_mul_const]
    congr 2
    funext kk
    rw [ev_pt, absDet_iwasawaPoint_mul Q g j hj]
    rfl
  refine ⟨Summable.of_norm_bounded h fun μ => ?_, ?_⟩
  · rw [← e μ, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  · rw [LocalCorrespondence.iwasawaIntegral₂]
    exact tsum_congr e

theorem lower (Q : QL G) (n r' : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G (r' + 1) → ℂ)
    (g : Q.x.G (r' + 1)) (hW : GaugeW Q.Dx (fun _ : Unit => fun h => W' (h * g)))
    (heq : ∀ (h : Q.y.G (r' + 1)) (xr : Fin (r' + 1) → Q.y.K),
      Q.InertPartialOrbitalIntegral n (r' + 1) Φ (Q.up h.val * g.val) xr = Q.InertPartialOrbitalIntegral n (r' + 1) Φ g.val (xr ᵥ* h.val))
    (hF : HasCompactSupport (Q.InertPartialOrbitalIntegral n (r' + 1) Φ g.val)) (j : ℤ) :
    ∃ d : ℕ, ∀ μ : Fin (r' + 1) → ℤ, Jmu Q n (r' + 1) Φ W' g μ ≠ 0 → -(d : ℤ) ≤ (∑ i, μ i) + j := by
  obtain ⟨c, C, A, _, hg⟩ := hW
  obtain ⟨B, hB⟩ := hF.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (((r' : ℝ) + 1) * B) (q_gt_one (x := Q.y))
  refine ⟨(((r' : ℤ) + 1) * ((N : ℤ) + c * r') - j).toNat, fun μ hμ => ?_⟩
  obtain ⟨kk, hkk⟩ : ∃ kk, gF Q n (r' + 1) Φ W' (upG Q (pt Q.Dy μ kk) * g) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hμ
    simp [Jmu, hc]
  obtain ⟨k', hk'⟩ := split Q μ kk
  have h1 := left_ne_zero_of_mul hkk
  have h2 : W' (upG Q (pt Q.Dy μ kk) * g) ≠ 0 := right_ne_zero_of_mul hkk
  have hadj := (hg () μ k').1 (by rw [ev_pt, ← hk']; exact h2)
  have h3 : Q.InertPartialOrbitalIntegral n (r' + 1) Φ g.val ((pt Q.Dy μ kk).val (Fin.last r')) ≠ 0 := by
    intro h0
    apply h1
    show Q.InertPartialOrbitalIntegral n (r' + 1) Φ (Q.up (pt Q.Dy μ kk).val * g.val) (Q.eLast (r' + 1)) = 0
    rw [heq, eLast_mul]
    exact h0
  have hb := hB _ (subset_tsupport _ h3)
  obtain ⟨i₀, hi₀⟩ := row_big kk
  have hlast : -(N : ℤ) ≤ μ (Fin.last r') := by
    by_contra hlt
    push Not at hlt
    have e1 : ‖(pt Q.Dy μ kk).val (Fin.last r') i₀‖ ≤ B := (norm_le_pi_norm _ i₀).trans hb
    rw [pt_val, dg, diagonal_mul, norm_mul, norm_uniformizer_zpow₄] at e1
    have e2 : (Q.y.q : ℝ) ^ N ≤ (Q.y.q : ℝ) ^ (-μ (Fin.last r')) := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ q_gt_one.le (by omega)
    have e3 : (Q.y.q : ℝ) ^ (-μ (Fin.last r')) ≤
        ((r' : ℝ) + 1) * ((Q.y.q : ℝ) ^ (-μ (Fin.last r')) * ‖kk.1.val (Fin.last r') i₀‖) := by
      rw [mul_left_comm]
      exact le_mul_of_one_le_right (zpow_pos q_pos _).le hi₀
    have e4 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (r' : ℝ) + 1)
    linarith
  have hall : ∀ i, -((N : ℤ) + c * r') ≤ μ i := fun i => by
    have := chain μ c hadj i
    linarith
  have hs : ∑ _i : Fin (r' + 1), -((N : ℤ) + c * r') ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => hall i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have h5 := Int.self_le_toNat (((r' : ℤ) + 1) * ((N : ℤ) + c * r') - j)
  linarith

end ArtinGaloisProofs.a5y_x3cont2

open ArtinGaloisProofs.a5y_x3cont2 in
theorem ArtinGalois.EllipticWhittakerLocal.yX3cont_holds : ArtinGalois.EllipticWhittakerLocal.FoldingContinuityUniform := by
  unfold ArtinGalois.EllipticWhittakerLocal.FoldingContinuityUniform ArtinGalois.EllipticWhittakerLocal.X3contUSt ArtinGalois.EllipticWhittakerLocal.X3contSt
  intro F k _ _ _ _ _ hU h1 hEq hLC hSupp hFold hConv G m r' _ hr Q hKx hKy
  have hA : (1 : ℝ) ≤ (Q.x.q : ℝ) ^ (2 * (r' + 1)) := one_le_pow₀ q_gt_one.le
  obtain ⟨C₀, hC⟩ := hConv G m r' hr Q hKx hKy _ hA
  refine ⟨C₀, fun ω Φ hΦ σ' hgen hexp W' hW => ?_⟩
  obtain ⟨hψc, hψn⟩ := psi_inv Q
  have hgauge := hU Q.x Q.Dx (r' + 1) σ' _ hψc hψn hgen hexp W' hW
  obtain ⟨C, V, hCc, hCd, hV, hFV, hFs⟩ := hSupp G m r' hr Q ω Φ hΦ
  obtain ⟨V1, hV1, hWV⟩ := (h1 Q.x Q.Dx (r' + 1) σ' _ hψc hψn W' hW).2
  obtain ⟨A, w, hA'⟩ := hFold G r' Q hKx hKy C (V ∩ V1 ∩ {M | ‖M.det‖ = 1}) hCc hCd
    (Filter.inter_mem (Filter.inter_mem hV hV1) (unit_det_nhds _))
  have hj : ∀ g : Q.x.G (r' + 1), ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ (-j) := fun g => norm_exp (det_ne g)
  choose j hj using hj
  have hlow : ∀ g : Q.x.G (r' + 1), ∃ d : ℕ, ∀ μ : Fin (r' + 1) → ℤ,
      Jmu Q (m + 1) (r' + 1) Φ W' g μ ≠ 0 → -(d : ℤ) ≤ (∑ i, μ i) + j g := fun g =>
    lower Q (m + 1) r' Φ W' g (h1 Q.x Q.Dx (r' + 1) σ' _ hψc hψn _ (whittakerModel_mem_right_translate Q hW g)).1
      (fun h xr => hEq G m r' hr Q ω Φ hΦ h g.val xr) (hLC G m r' hr Q ω Φ hΦ g).2 (j g)
  choose d hd using hlow
  set D := ∑ g ∈ A, d g with hD
  refine ⟨D, fun N => ∑ g ∈ A, w g * cfA (fun μ : Fin (r' + 1) → ℤ => (∑ i, μ i) + j g)
    (Jmu Q (m + 1) (r' + 1) Φ W' g) D N, fun s hs => ?_⟩
  have habs := fun g => (hC ω Φ hΦ σ' W' hW hgauge s g).1 hs
  have hfold := hA' (fun a => Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a.val (Q.eLast (r' + 1)) * W' a * Q.absDetPow a s)
    (fun u g hu => by
      show _ * _ * _ = _ * _ * _
      rw [whittaker_left_invariant_baseUnipotent Q hW u hu g, show (upG Q u * g).val = Q.up u.val * g.val from rfl,
        hEq G m r' hr Q ω Φ hΦ u g.val, eLast_mul]
      congr 1
      · congr 2
        funext i
        by_cases hi : i = Fin.last r'
        · subst hi; simp [QL.eLast, hu.2]
        · have hlt : i < Fin.last r' := lt_of_le_of_ne (Fin.le_last i) hi
          have : ¬ i.val = r' := fun e => hi (Fin.ext (by simpa using e))
          simp [QL.eLast, this]
          exact hu.1 (show id i < id (Fin.last r') from hlt)
      · unfold QL.absDetPow
        have hdu : u.val.det = 1 := by
          rw [Matrix.det_of_isUpperTriangular hu.1]
          exact Finset.prod_eq_one fun i _ => hu.2 i
        rw [show (upG Q u * g).val = Q.up u.val * g.val from rfl, det_mul, show (Q.up u.val).det = Q.e.f u.val.det from (RingHom.map_det _ _).symm, hdu, map_one,
          one_mul])
    (fun a p hp => by
      show _ * _ * _ = _ * _ * _
      rw [hFV a p hp.1.1, show W' (a * p) = W' a from hWV () a p hp.1.2]
      unfold QL.absDetPow
      rw [Units.val_mul, det_mul, norm_mul, hp.2, mul_one])
    (fun a ha => hFs a fun h0 => ha (by
      show _ * _ * _ = (0 : ℂ)
      rw [h0, Pi.zero_apply, zero_mul, zero_mul]))
    habs
  have hX : (Q.x.q : ℂ) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast (q_pos (x := Q.x)).ne'))
  have hser := fun g => orbit_series Q (m + 1) (r' + 1) Φ W' g (j g) (hj g) s (habs g)
  have hsum := hasSum_sum (s := A) fun g hg => (assemble _ _ _ hX D
    (fun μ hμ => le_trans (neg_le_neg (by exact_mod_cast Finset.single_le_sum (fun a _ => Nat.zero_le (d a)) hg))
      (hd g μ hμ)) (hser g).1).mul_left (w g)
  convert hsum using 1
  · funext N
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  · unfold QL.InertUnfoldedZetaIntegral
    rw [hfold, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by rw [(hser g).2]; ring

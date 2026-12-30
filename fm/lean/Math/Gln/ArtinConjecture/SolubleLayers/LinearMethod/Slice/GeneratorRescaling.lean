import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BaseField
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Rescaling
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.Generators
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

open Iwasawa G.Can.KuriharaRescaling

theorem rescale {θ : KuriharaNumbers.Sys D.B D.K X.Λ} {x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ O} {W : ι → Marked p} {τ : ι → 𝔾 p} {a : ι → ℤ_[p]} {Dn}
    (h : θ.IsKurihara₂ x (fun i => ⟨(W i).w, τ i, (W i).φ⟩) Dn) (pow : ∀ i, IsPow D.K (W i).τ (τ i) (a i))
    (mem : ∀ i, (W i).τ ∈ D.K) (one : ∀ i, cl D.K x.T.S (W i).τ = 1) :
    θ.IsKurihara₂ x W fun J => (∏ i ∈ J, x.coef (algebraMap _ _ (a i))) * Dn J := by
  intro T k hQ
  have (i : ι) : ∃ c : KuriharaNumbers.Rg D.B X.Λ T, (x.raise k).f c = x.coef (algebraMap _ _ (a i)) ∧
      algebraMap _ _ (of X.Λ (cl D.K T.S (τ i)) - 1) = algebraMap _ _ (of X.Λ (cl D.K T.S (W i).τ) - 1) * c := by
    obtain ⟨c, hc⟩ := sq_dvd (p := p) (R := Iwasawa X.Λ (Cl D.K.toSubgroup T.S))
      (fun u : IsUnit _ => X.p_mem_maximalIdeal (by simpa using u.map (Iwasawa.aug _ _))) (x := of _ (cl D.K T.S (W i).τ)) (y := of _ (cl D.K T.S (τ i)))
      (a := algebraMap X.Λ _ (algebraMap _ X.Λ (a i))) fun n => by
        obtain ⟨m, g, hg, d, e⟩ := pow i n
        refine ⟨m, of _ (toCl _ T.S ⟨g, hg⟩), fun u : IsUnit _ => by simpa using u.map (Iwasawa.aug _ _), ?_, ?_⟩
        · simpa only [map_pow, map_sub, map_natCast] using
            map_dvd (algebraMap X.Λ (Iwasawa X.Λ (Cl D.K.toSubgroup T.S))) (map_dvd (algebraMap _ X.Λ) d)
        · rw [e, cl_of_mem (mem i), cl_of_mem (mul_mem (pow_mem (mem i) m) (pow_mem hg _))]
          simp only [← map_pow, ← map_mul]; rfl
    refine ⟨_, ?_, by rw [hc, RingHom.map_mul]⟩
    have e (r) : (x.raise k).f (algebraMap _ _ r) = x.iwasawaTwist (System.lower D.K.toSubgroup X.Λ (show x.T.S ⊆ T.S from k) r) :=
      congrArg x.f ((Edge.map_algebraMap _ _ r).trans (by simp))
    rw [e, map_add (System.lower _ _ _), map_mul (System.lower _ _ _), map_sub, System.lower_of, one, AlgHom.commutes]
    simp [KuriharaNumbers.BoundaryTwist.coef]
  choose c h1 hc using this
  have e := h T k hQ
  simp only [hc] at e
  obtain ⟨s, d, u, e, hd⟩ := e
  refine ⟨s, fun J => d J * ∏ i ∈ J, c i, u, e.trans (Finset.sum_congr rfl fun J _ => ?_), fun J => ?_⟩
  · simp only [Expansion.mono, Finset.prod_mul_distrib]; ring
  · rw [RingHom.map_mul, hd, map_prod, Finset.prod_congr rfl fun i _ => h1 i]
    simp only [KuriharaNumbers.Sys.cof, System.cofactor]; ring

theorem Can.Up.AK_eq_prod_mul_part {y L} (u : Can.Up M Q y L) {Q' : Finset D.Probe} (s : (BundledLayer.K D.toR).Splits Q') {f : Q' → Q} (inj : Injective f)
    (g : Q' → D.GK) (h : ∀ q, (g q).1 • (f q).1.w = q.1.w) (t J) :
    M.BaseFieldPolynomials false y.x Q' t J = (∏ q ∈ J, y.x.tw.coef (algebraMap ℤ_[p] _ (eps p (g q)))) * G.part f (M.BaseFieldPolynomials false y.x Q t) J := by
  have m (Q : Finset D.Probe) : (fun q => (lnK Q q).mark (Fld.K (D := D)).U) = fun q => q.1.toMarked :=
    funext fun q => (PlaceAboveAuxiliaryPrime.mark_of_split inf_le_right).trans (one_smul (𝔾 p) _)
  have a' := at_K s (u.anti.thru Q') false
  have t1 := u.laws.through y.near (u.atK false) t fun _ => rfl
  have t2 := u.laws.through y.near a' t fun _ => rfl
  rw [Meas.BaseFieldPolynomials, Meas.BaseFieldPolynomials, u.laws.A_eq y.near a' t fun _ => rfl, u.laws.A_eq y.near (u.atK false) t fun _ => rfl, m, m]
  rw [m] at t1 t2
  obtain ⟨φ, hφ, φq⟩ := G.MkFrame.exists_φ D.toR
  let W (q : Q') : Marked p := ⟨q.1.w, g q * (f q).1.τ * (g q).1⁻¹, q.1.φ⟩
  have eφ (q : Q') : q.1.φ = g q * (f q).1.φ * (g q).1⁻¹ := by
    rw [← φq, ← h, (hφ _ (G.MkFrame.line_of_probe _ _)).2 _ (D.setting_le_conjugationFixedField (g q).2), φq]
  have deep (q : Q') : (W q).IsDeep D.K := by
    simp only [W, eφ, ← h]
    exact (f q).1.isDeep.conj fun _ => (Subgroup.mul_mem_cancel_right _ (inv_mem (g q).2)).trans (Subgroup.mul_mem_cancel_left _ (g q).2)
  have t3 : (M.sys t false .K).Through (y.x.to .K 1) W := ⟨t2.norm, t2.base.toKuriharaRichHypotheses, deep, t2.base.notMem, t2.base.inj, t2.base.root, t2.base.simple⟩
  have k := rescale (W := fun q : Q' => q.1.toMarked) (a := fun q => eps p (g q)) t3.isKur (fun q n => by
    have mv := q.1.isDeep.deep.1
    have := isPow_tame mv q.1.isDeep.isTau.1.1 (deep q).isTau.1.1 q.1.tame_τ (fun _ k => Place.eps_eq_one_of_mem_I (fun a => t2.base.notMem q (t2.norm.level.2 a)) k) n
    rw [show q.1.w.tame (W q).τ = eps p (g q) by
      rw [← h, Place.tame_smul, Place.tame_conj _ _ (Place.eps_eq_one_of_mem_I (fun a => t1.base.notMem (f q) (t1.norm.level.2 a))
        (f q).1.isDeep.isTau.1.1), (f q).1.tame_τ, mul_one]] at this
    obtain ⟨m, k, hk, e⟩ := this
    exact ⟨m, k, D.K_fixed _ (mv.toAbsoluteGalois_eq_one_of_mem_inertia hk), e⟩) (fun q => q.1.τK.2) fun q => cl_eq_one_of_mem_I (t2.base.notMem q) q.1.isDeep.isTau.1.1
  have cj (S : Set (Place p)) (a b : D.GK) : cl D.K S (a * b * a⁻¹ : D.GK) = cl D.K S b := by rw [cl_coe, cl_coe]; simp
  rw [(t1.comp ⟨f, inj⟩).kuriharaNumber_congr (Q' := W) (fun q => ⟨g q, (g q).2, h q⟩) fun T q =>
    ⟨cj _ (g q) (f q).1.τK, (congrArg _ (eφ q)).trans (cj _ (g q) (f q).1.φK)⟩,
    show (y.x.to .K 1).coef = y.x.tw.coef by rw [Pt.to, KuriharaNumbers.BoundaryTwist.mul_one]; exact RingHom.ext fun _ => congrArg y.x.f ((Edge.map_algebraMap _ _ _).trans (by simp))] at k
  simp only [G.part, KuriharaNumbers.Sys.poly, t2.unique k, t1.kuriharaNumber_comp, Finset.map_eq_image]
  exact mul_left_comm ..

theorem exists_sqrt (y : Gen X) (g : D.GK) : ∃ s, y.V.red s = 1 ∧ s * s = y.x.tw.coef (algebraMap ℤ_[p] _ (eps p g)) := by
  let j := y.x.tw.coef.comp (algebraMap ℤ_[p] X.Λ)
  refine ⟨j (D.sqrtEps g), ?_, by rw [← D.sqrtEps_spec.1 g, ← j.map_mul, sq]; rfl⟩
  obtain ⟨c, e⟩ : (p : ℤ_[p]) ∣ D.sqrtEps g - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.sqrtEps_spec.2.1]
  simp [eq_add_of_sub_eq e]

theorem pminor_scale (s : ι → O) (A : Matrix ι ι O) (J) : pminor (.of fun a b => s a * A a b * s b) J = (∏ a ∈ J, s a * s a) * pminor A J := by
  have : (Matrix.of fun a b => s a * A a b * s b).submatrix (Subtype.val : J → ι) (Subtype.val : J → ι) =
      .diagonal (fun a : J => s a) * A.submatrix Subtype.val Subtype.val * .diagonal fun a : J => s a := by ext; simp
  rw [pminor, pminor, this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_coe_sort, Finset.prod_mul_distrib]; ring

end ArtinSoluble.L.SliceTheory

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Summand
namespace ArtinSoluble.L.Rep.Patch
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Lev D.K} {Λ A R k ν : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
  [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Field k] [Fintype ν] [DecidableEq ν] {γ τ φ : D.GK} {w : Place p}

theorem local_det (s : k →+* R) {P T' F' : Matrix ν ν R} {T F : Matrix ν ν k} (hP : IsUnit P) (hT : s.mapMatrix T * P = P * T')
    (hF : s.mapMatrix F * P = P * F') {δ t y f} (ht : s δ * t = 1) (hf : y * f = (1 : R)) (N : Matrix ν ν k) :
    (∃ M, (t • T' - 1) * M * (t • T' - 1) = t • T' - 1) ∧
      ∃ M M', (M * (t • T' - 1) + M' * (f • F' - 1)).det = (F + N * (T - δ • 1)).charpoly.eval₂ s y := by
  obtain ⟨P, rfl⟩ := hP
  obtain ⟨c, hc⟩ : ∃ c : Matrix ν ν R →ₐ[R] Matrix ν ν R, ∀ M, c M = P⁻¹.1 * M * P.1 :=
    ⟨MulSemiringAction.toAlgHom R _ (ConjAct.toConjAct P⁻¹), fun _ => rfl⟩
  obtain rfl : c (s.mapMatrix T) = T' := by rw [hc, mul_assoc, hT, Units.inv_mul_cancel_left]
  obtain rfl : c (s.mapMatrix F) = F' := by rw [hc, mul_assoc, hF, Units.inv_mul_cancel_left]
  have e : t • c (s.mapMatrix T) - 1 = t • c (s.mapMatrix (T - δ • 1)) := by
    rw [map_sub, show s.mapMatrix (δ • 1 : Matrix ν ν k) = s δ • 1 by simp [Matrix.smul_one_eq_diagonal], map_sub, map_smul, map_one, smul_sub,
      smul_smul, mul_comm, ht, one_smul]
  rw [e]
  generalize T - δ • 1 = U
  refine ⟨?_, -(s δ • c (s.mapMatrix N)), -(y • 1), ?_⟩
  · obtain ⟨M, hM⟩ := ArtinSoluble.R.Nine.exists_mul_mul_self (Matrix.toLinAlgEquiv' U)
    obtain ⟨M, rfl⟩ := Matrix.toLinAlgEquiv'.surjective M
    rw [← map_mul, ← map_mul] at hM
    refine ⟨s δ • c (s.mapMatrix M), ?_⟩
    simp only [smul_mul_smul, ← map_mul, Matrix.toLinAlgEquiv'.injective hM, mul_assoc t, ht, mul_one]
  rw [← eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, eq_comm, ← Matrix.det_units_conj' P, ← hc, ← s.mapMatrix_apply, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal]
  simp only [map_sub, map_add, map_mul, map_smul, map_one, neg_mul, mul_sub, smul_mul_smul, ht, hf, one_smul, one_mul, mul_one]
  congr 1; abel

theorem Tied.dvd [IsLocalRing R] [IsNoetherianRing R] {θ : Sys D Λ} {x : 𝔸 D.B Λ S →+* R} {ρ r l e a} (t : Tied θ ρ γ A x r l e (plucker₂ a))
    (ha : ∃ I, IsUnit (plucker₂ a I)) (hw : Marked.IsDeep ⟨w, τ, φ⟩ D.K) (hR : w ∈ D.R)
    (gen : ∀ z ∈ (S.S \ pPlaces p) \ w.prime D.K, Gen ((maximalIdeal R).comap x) z) {δ H} (hv : θ.Vanishes τ φ δ H) (j : Λ →+* k) (s : k →+* R)
    (hs : x.comp (algebraMap Λ _) = s.comp j) {V : MatRep D.GK (ZMod p) k} (tr : ∀ g, (V g).trace = j (ρ.trace g))
    (hδ : s (j δ) * x (univ D.B Λ S τ) = 1) {y} (hy : y * (D.branch R θ.b φ * x (univ D.B Λ S φ)) = 1) (N) :
    (H.reverse.map j).eval₂ s y ∣ (V φ + N * (V τ - j δ • 1)).charpoly.eval₂ s y := by
  obtain ⟨P, hP, cj⟩ := t.irr.conj (r' := V.map s) fun g => by
    rw [← Det.trace_of r, ← t.det, Det.trace_map, hs, MatRep.map_apply, ← AddMonoidHom.map_trace, tr]; rfl
  obtain ⟨reg, M, M', e⟩ := local_det s hP (T := V τ) (F := V φ) (cj τ) (cj φ) (δ := j δ) (t := D.branch R θ.b τ * x (univ D.B Λ S τ))
    (by rwa [branch_inertia _ hw.isTau.1.1, Units.val_one, one_mul]) hy N
  obtain ⟨n, Q, d, thru, kurihara₂, h⟩ := t.exists_dvd ha hw hR gen reg
  refine .trans ?_ (e ▸ h M M')
  refine (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (map_kuriharaNumber_eq_zero hv hw (t.good.R_subset hR) thru kurihara₂ _ (by rwa [← x.comp_apply, hs]) ?_)
  rw [Ideal.Quotient.eq_zero_iff_dvd, apply_at, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, D.map_branch, hs, eval₂_map]
  exact ⟨_, (ArtinSoluble.R.Nine.eval₂_reflect_of_mul _ hy le_rfl).symm⟩

theorem pow_dvd_iff {k' : Type} [Field k'] (s : k →+* k') (α : k) (n : ℕ) (P : k[X]) :
    (X - C α) ^ n ∣ P ↔ PowerSeries.X ^ n ∣ P.eval₂ (PowerSeries.C.comp s) (.X + .C (s α)) := by
  have : P.eval₂ (PowerSeries.C.comp s) (.X + .C (s α)) = ↑((P.comp (X + C α)).map s) := by
    rw [← eval₂_C_X_eq_coe, eval₂_map, eval₂_comp]; simp
  rw [this, X_sub_C_pow_dvd_iff, X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff]; simp

variable {Y : ArtinSoluble.R.Slice D.toR} [Y.Principal]

theorem OnAxis.pow_dvd {θ ρ} (h : OnAxis (X := Y) S γ θ ρ) (hw : Marked.IsDeep ⟨w, τ, φ⟩ D.K) (hR : w ∈ D.R)
    (tame : AreTame S fun i => (![γ, τ, φ] i).1) (sep : ∀ z ∈ (S.S \ pPlaces p) \ w.prime D.K, Sep S ![γ, τ, φ] z) {δ H}
    (hv : θ.Vanishes τ φ δ H) (hδ : residue _ δ = 1) (hm : H.reverse.Monic) {n : ℕ}
    (hH : H.reverse.map (residue _) = (X - C (residue Y.Λ (D.branch Y.Λ θ.b φ))) ^ n) {j : Y.Λ →+* k} (hj : Function.Injective j)
    {V : MatRep D.GK (ZMod p) k} (tr : ∀ g, (V g).trace = j (ρ.trace g)) (α N) :
    (X - C α) ^ (H.reverse.map j).rootMultiplicity α ∣ (V φ + N * (V τ - j δ • 1)).charpoly := by
  by_cases hα : (H.reverse.map j).IsRoot α
  swap
  · rw [rootMultiplicity_eq_zero hα, pow_zero]; exact one_dvd _
  obtain ⟨k', _, s, x, xa, xu, gen, 𝔮, le, _, h𝔮⟩ := exists_point tame j hj ![1, j δ, α] ![1, 1, D.branch Y.Λ θ.b φ] (fun i => by
    fin_cases i
    · exact ⟨one_pow _, X - C 1, 1, monic_X_sub_C _, by simp, by simp⟩
    · exact ⟨one_pow _, X - C δ, 1, monic_X_sub_C _, by simp, by simp [hδ]⟩
    · exact ⟨D.branch_sq _ _, _, n, hm, (eval_map ..).symm.trans hα, hH⟩) Y.𝔓
  have x0 : s (1 * j 1) * x (univ D.B Y.Λ S γ) = 1 := xu 0
  have x1 : s (j δ * j 1) * x (univ D.B Y.Λ S τ) = 1 := xu 1
  have x2 : s (α * j (D.branch Y.Λ θ.b φ)) * x (univ D.B Y.Λ S φ) = 1 := xu 2
  simp only [j.map_one, s.map_one, mul_one, one_mul, s.map_mul, D.map_branch, mul_assoc] at x0 x1 x2
  have ne := left_ne_zero_of_mul_eq_one x2
  obtain ⟨F, F0, Fa, Fu⟩ := deform tame x ![0, 0, .C (s α) * (.X + .C (s α))⁻¹ - 1] fun i => by fin_cases i <;> simp [mul_inv_cancel₀ ne]
  have ker : (maximalIdeal _).comap F = RingHom.ker x := by
    rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.comap_ker]; exact congrArg _ (RingHom.ext F0)
  let _ := (F.comp (algebraMap (Iwasawa Y.Λ (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  have F0 : F (univ D.B Y.Λ S γ) = .C (x (univ D.B Y.Λ S γ)) * (1 + 0) := Fu 0
  have F1 : F (univ D.B Y.Λ S τ) = .C (x (univ D.B Y.Λ S τ)) * (1 + 0) := Fu 1
  have F2 : F (univ D.B Y.Λ S φ) = .C (x (univ D.B Y.Λ S φ)) * (1 + (.C (s α) * (.X + .C (s α))⁻¹ - 1)) := Fu 2
  obtain ⟨r, l, e, a, t, ha⟩ := h.exists_summand h𝔮 (y := F) (fun _ => rfl) (Units.ext (F0.trans (by rw [x0]; simp))) (ker.le.trans le)
  refine (pow_dvd_iff s ..).2 (((pow_dvd_iff s ..).1 (pow_rootMultiplicity_dvd _ α)).trans
    (t.dvd ha hw hR (fun z hz => ker ▸ gen z (sep z hz)) hv j _ (RingHom.ext fun a => (Fa a).trans (congrArg _ (xa a))) tr ?_ ?_ N))
  · rw [F1, add_zero, mul_one, RingHom.comp_apply, ← map_mul, x1, map_one]
  have a := PowerSeries.mul_inv_cancel (PowerSeries.X + PowerSeries.C (s α)) (by simpa using ne)
  have b := congrArg PowerSeries.C x2
  rw [map_mul, map_mul, map_one, D.map_branch] at b
  rw [F2]
  linear_combination a + (PowerSeries.X + PowerSeries.C (s α)) * (PowerSeries.X + PowerSeries.C (s α))⁻¹ * b

theorem exists_level {θ : Bool → Sys D Y.Λ} {ρ} (h : Laws θ) (hρ : IsDet ρ Y.H) (tie : ∀ b, (θ b).KuriharaIdentity ρ) (irr : ρ.IrreducibleAt ⊤ Y.𝔓)
    (tr : ∀ g, Ideal.Quotient.mk Y.𝔓 (ρ.trace g) = (Y.V g).trace)
    (frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → ρ.poly φ = Y.H w)
    (hw : Marked.IsDeep ⟨w, τ, φ⟩ D.K) (hR : w ∈ D.R) : ∃ S γ, (∀ b, OnAxis S γ (θ b) ρ) ∧ AreTame S (fun i => (![γ, τ, φ] i).1) ∧
      ∀ z ∈ (S.S \ pPlaces p) \ w.prime D.K, Sep S ![γ, τ, φ] z := by
  let S₀ : Lev D.K := ⟨D.pR, D.isGoodModulus_basePlaces.toIsLevel⟩
  obtain ⟨z, hz, good, deep, γ, fr, ell, ω, root, simple⟩ := h.pivot _ S₀.level.toIsPrimeSet
  rw [← frob z (fun a => hz (.inr a)) good deep γ fr] at root simple
  obtain ⟨k, _, x, -⟩ := exists_generic (S := S₀) Y.Λ (g := Empty.elim) nofun
  obtain ⟨S, -, roomy, t3, t4, -⟩ := exists_roomy x (T := S₀) D.isGoodModulus_basePlaces subset_rfl hw ⟨.inr hR, hw.moving.not_mem_pPlaces⟩
    (fun a => hz (.inl a)) good deep fr ell
  have sep : ∀ z ∈ (S.S \ pPlaces p) \ w.prime D.K, Sep S ![γ, τ, φ] z := fun z hz => by
    obtain ⟨t, m, ht⟩ := t4 z ⟨hz.1.1, not_or.2 ⟨hz.1.2, hz.2⟩⟩
    exact sep_of_tame ht 3 m fun i => ⟨i.castSucc, Fin.castSucc_ne_last i, by fin_cases i <;> rfl⟩
  refine ⟨S, γ, fun b => ⟨⟨roomy.good, roomy.two.imp fun _ => And.left, (h.H_eq b).symm ▸ hρ,
    ⟨(D.good_iff good.1 fr).1 good, ArtinSoluble.R.Nine.eps_frob deep fr, ell, root⟩, ArtinSoluble.R.Main.branch_eq_one D.toR _ ω⟩, h.toHeckeLaws, h.H_eq b,
    h.isTrue b, tie b, tr, irr, simple, roomy, tame_comp t3 (fun _ => 0) (fun _ _ _ => rfl) fun _ => rfl, fun v hv => ?_⟩,
    tame_comp t3 id Function.injective_id fun i => by fin_cases i <;> rfl, sep⟩
  by_cases m : v ∈ w.prime D.K
  · obtain ⟨g, hg, rfl⟩ := m
    exact (sep_of_tame t3 1 hw.isTau.1.1 fun _ => ⟨0, by decide, rfl⟩).smul ⟨g, hg⟩
  · obtain ⟨t, m, a, h1, h2⟩ := sep v ⟨hv, m⟩
    exact ⟨t, m, a, h1, fun _ => h2 0⟩

open ArtinSoluble.R.Nine in
theorem patching {θ : Bool → Sys D Y.Λ} {ρ} (h : Laws θ) (hρ : IsDet ρ Y.H) (tie : ∀ b, (θ b).KuriharaIdentity ρ) (irr : ρ.IrreducibleAt ⊤ Y.𝔓)
    (tr : ∀ g, Ideal.Quotient.mk Y.𝔓 (ρ.trace g) = (Y.V g).trace)
    (frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → ρ.poly φ = Y.H w) [IsDomain R] {j : Y.Λ →+* R}
    (hj : Function.Injective j) {V : MatRep D.GK (ZMod p) R} (hV : ∀ g, (V g).trace = j (ρ.trace g)) (hw : w ∈ D.R)
    (hq : Marked.IsOver ⟨w, τ, φ⟩ D.K) : (V φ).charpolyRev = (Y.Hplus ⟨w, τ, φ⟩ * Y.Hminus ⟨w, τ, φ⟩).map j ∧
    ∀ e : Y.Λ[X], (Y.Hplus ⟨w, τ, φ⟩).reverse ∣ e → (Y.Hminus ⟨w, τ, φ⟩).reverse ∣ 1 - e →
      V τ = 1 + (j (Y.δ ⟨w, τ, φ⟩) - 1) • aeval (V φ) (e.map j) := by
  have deep := D.R_deep w hw
  have hω : D.ω φ = -1 := D.R_ω w hw _ hq.isFrob
  obtain ⟨S, γ, ax, tame, sep⟩ := exists_level h hρ tie irr tr frob ⟨hq, deep⟩ hw
  obtain ⟨a0, a1, a2⟩ := h.Hplus_spec _ hw hq
  obtain ⟨b0, b1, b2⟩ := h.Hminus_spec _ hw hq
  let H (b) := cond b Y.Hminus Y.Hplus ⟨w, τ, φ⟩
  let δ (b) := cond b (Y.δ ⟨w, τ, φ⟩) 1
  choose d1 hm d2 hr using fun b => reverse_spec (residue Y.Λ) (H := H b) (k := cond b (p / 2) (p / 2 + 1))
    ((D.branch Y.Λ b φ).isUnit.map (residue Y.Λ)).ne_zero (by cases b; exacts [a0, b0]) (by cases b; exacts [a1, b1])
    (by cases b <;> simp [H, a2, b2, hω])
  obtain ⟨κ, _, _, i, hi⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (e : R →+* κ), Function.Injective e :=
    ⟨AlgebraicClosure (FractionRing R), inferInstance, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap _ _),
      (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)⟩
  have key (b α) (N : Matrix (ZMod p) (ZMod p) κ) : (X - C α) ^ (((H b).reverse.map j).map i).rootMultiplicity α ∣
      ((V φ).map i + N * (V τ - j (δ b) • 1).map i).charpoly := by
    rw [map_map, show (V τ - j (δ b) • 1).map i = V.map i τ - i.comp j (δ b) • 1 by simp [Matrix.map_sub, Matrix.smul_one_eq_diagonal]]
    exact (ax b).pow_dvd ⟨hq, deep⟩ hw tame sep (h.vanishes b w hw τ φ hq)
      (by cases b; exacts [map_one _, Ideal.Quotient.eq.2 (Y.𝔓_le (h.δ_axis _ hw hq))]) (hm b) (by rw [h.b_eq]; exact hr b)
      (j := i.comp j) (hi.comp hj) (V := V.map i) (fun g => (AddMonoidHom.map_trace i _).symm.trans (congrArg i (hV g))) α N
  have hc (b) : Commute (V τ - j (δ b) • 1) (V φ) := (Commute.map (Subtype.ext
    (deep.commute ⟨w.I_le_D hq.isTau.1.1, τ.2⟩ ⟨hq.isFrob.mem_D, φ.2⟩) : τ * φ = φ * τ) V).sub_left ((Commute.one_left _).smul_left _)
  obtain ⟨e, h1, h2⟩ := blocks i hi (hc false) (hc true) ((hm false).map j) ((hm true).map j)
    (by
      rw [map_map, map_map]
      refine isCoprime_of_map (hm false) (residue Y.Λ) (i.comp j) (hi.comp hj) ?_
      rw [hr, hr]
      exact (isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (by
        simpa [hω, one_add_one_eq_two] using Bundle.two_ne (κ := ResidueField Y.Λ) (odd D.toR) (PComplete.mem_maximalIdeal p Y.Λ)))).pow)
    (by
      have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (odd D.toR)
      simp only [(hm _).natDegree_map, d2, ZMod.card, cond]; omega) (key false) (key true)
  have hrr (b) : ((H b).reverse.map j).reverse = (H b).map j := by
    rw [reverse, (hm b).natDegree_map, reflect_map, d2, reverse, d1, reflect_reflect]
  refine ⟨by rw [← Matrix.reverse_charpoly, e, reverse_mul_of_domain, hrr, hrr, Polynomial.map_mul]; rfl, fun e ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  simp only [H, δ, cond, map_one, one_smul] at h1 h2
  have k1 : (V τ - 1) * aeval (V φ) ((1 - e).map j) = 0 := by rw [hy, Polynomial.map_mul, map_mul, ← mul_assoc, h1, zero_mul]
  have k2 : (V τ - j (Y.δ ⟨w, τ, φ⟩) • 1) * aeval (V φ) (e.map j) = 0 := by rw [hx, Polynomial.map_mul, map_mul, ← mul_assoc, h2, zero_mul]
  rw [Polynomial.map_sub, Polynomial.map_one, map_sub, map_one] at k1
  rw [← sub_eq_zero, ← (congrArg₂ (· + ·) k1 k2).trans (add_zero _)]
  simp only [sub_mul, mul_sub, sub_smul, one_smul, mul_one, one_mul, smul_mul_assoc]
  abel

end ArtinSoluble.L.Rep.Patch

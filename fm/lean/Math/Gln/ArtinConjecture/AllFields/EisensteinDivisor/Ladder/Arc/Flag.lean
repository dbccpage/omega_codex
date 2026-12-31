import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicErrors
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Order
noncomputable section
namespace ArtinAllFields.EisensteinLadder.ArcFlags
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃ PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' Ω Γ : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [Field Ω]
  {Th : Theory E O} {n m : ℕ} {A : Set (Place p)} {S : F.Lev} (H : Hyp Th n) {σ : Site Th n A S} (a : σ.Arc)

theorem map_algebraMap (f : R →+* R') {t s} (h : f t = s) (r) : Cone.map (n := n) f h (algebraMap R _ r) = algebraMap R' _ (f r) := by
  ext; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite f]

include H

theorem eq_side {v} (w : Wild v) {π : Equiv.Perm (Fin (n + 2))} (h : HasFlag (fun g : Dec v => a.x g) fun i g => a.ι (σ.Γ.j (Lo.localChar σ.Γ.x v (π i) g))) :
    π = side (up v) := by
  let P := σ.𝒜.P.map σ.Γ.c
  obtain ⟨φ, e⟩ := flat_hom P.t (c_last σ)
  let Ψ := (Cone.map a.ι a.ι.map_zero).comp φ.toRingHom
  replace e (y) : (Ψ (Ot.of _ y)).m = flat (a.ι ∘ P.t) (y.map a.ι) := by rw [← map_flat, ← e]; rfl
  have h₁ : HasFlag (fun g : Dec v => Ot.of P.t (P.x g).y) fun i g => P.δ v (π i) g := Lo.flag_comap h Ψ
    (fun y z k => Matrix.ext fun i l => a.inj (mul_left_cancel₀ (a := wt (Function.update (a.ι ∘ P.t) (.last n) 1) i l)
      (Finset.prod_ne_zero_iff.2 fun j _ => by split_ifs; exacts [t_ne a j, one_ne_zero]) (congrFun₂ ((e y).symm.trans ((congrArg Cone.m k).trans (e z))) i l)))
    (fun g => Cone.ext (by rw [e, a.x_eq, map_flat]; rfl))
    fun i g => (congrArg (Cone.map a.ι a.ι.map_zero) (φ.commutes _)).trans ((map_algebraMap ..).trans (by rw [(above H σ).wild v w g g.2]; rfl))
  have u := (Lo.uni_map (σ.isLocPt.uni v) σ.Γ.c).uinv P.t
  let c := MulSemiringAction.toAlgHom σ.Γ.C (Ot P.t)
    (ConjAct.toConjAct (⟨Ot.of _ (uinv P.t (P.k v)), Ot.of _ (P.k v), congrArg El.y u.2.1, congrArg El.y u.2.2⟩ : (Ot P.t)ˣ))
  have h₂ : HasFlag (fun g : Dec v => Ot.of P.t (P.loc v g).y) fun i g => P.δ v (π i) g := Lo.flag_map h₁ c.toRingHom (fun _ => rfl) fun _ _ => c.commutes _
  have k : (InitialPoints₂.pt σ.Γ.c).ker = I0 _ _ S := by
    change (RingHom.ker ((residue _).comp σ.Γ.c)).comap σ.𝒜.ι = _
    rw [InitialPoints₂.ker_res, σ.Γ.cmp.comap, ← InitialPoints₂.I0_eq]
    exact ArtinAllFields.Sheet.comap_map_of_flat σ.𝒜.flat σ.Γ.ready.isPrime_I0 σ.isPrime_I0.ne_top
  have cl := σ.Γ.ready.toClean
  have sp : (P.map (residue _)).SpansAt v := ((cl.general (z := InitialPoints₂.pt σ.Γ.c)
    ((map_natCast _ p).trans (by simpa using (residue_eq_zero_iff _).2 (σ.Γ.sends.le (InitialPoints₂.p_mem _)))) (by have := cl.dim_generic k; omega)).2.2 v w).2.2
  refine HasFlag.eq_side (residue _ ∘ P.t) (fun g : Dec v => (P.loc v g).y.map (residue _)) (le_antisymm (Submodule.span_le.2 ?_) (sp.ge.trans (Submodule.span_mono ?_)))
    (Lo.flag_map h₂ (Lo.orderMap _ (residue _)) (fun _ => rfl) fun _ _ => Lo.orderMap_algebraMap ..)
  · rintro _ ⟨g, rfl⟩ i l o; simp [P, σ.isLocPt.tri v w g g.2 i l o]
  · rintro _ ⟨g, m, rfl⟩; exact ⟨⟨g, m.1⟩, by simp⟩

theorem galAt (h : ∀ m, CycAt Th σ.Γ.x (σ.t ^ m)) (h2 : ∃ r, LiftsBy a.x a.T 2 r) (hG : ∀ g h : Option (Full (n + 1)) → F.G, gram a.T g h = 0) :
    GalAt Th σ.Γ.x.centre := by
  obtain ⟨r, hr, tr⟩ := h2.choose_spec.exists_rep n.succ_pos (fun m => isArc H a (h m)) hG
  obtain ⟨_, _, -⟩ := σ.domain_X H
  have krull {f} (d : ∀ m, σ.t ^ m ∣ f) : f = 0 := by_contra fun ne =>
    let ⟨_, k⟩ := FiniteMultiplicity.of_not_isUnit (a := σ.t) (fun u => (u.map σ.Γ.j).ne_zero ((σ.j_eq_zero H).2 dvd_rfl)) ne; k (d _)
  obtain ⟨K, _, κ, inj⟩ : ∃ (K : Type) (_ : Field K) (κ : a.Ω⟦X⟧ →+* K), Function.Injective κ := ⟨_, inferInstance, _, IsFractionRing.injective _ (FractionRing a.Ω⟦X⟧)⟩
  have := charZero_of_injective_ringHom (κ.comp PowerSeries.C).injective
  let t : Fin (n + 1) → K := Pi.mulSingle (.last n) (κ X)
  have ht (j) : t j ≠ 0 := by by_cases c : j = .last n <;> simp [t, c, map_eq_zero_iff κ inj, X_ne_zero]
  let μ : Cone (n + 1) (κ X) →ₐ[K] Mat (n + 1) K := .ofLinearMap (toMatLin t ∘ₗ ⟨⟨Cone.m, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (toMat_one t)
    fun a b => (congrArg (toMat t) (mul_eq a b)).trans (toMat_orderMul ..)
  let Θ := μ.toRingHom.comp (Cone.map (t := X) κ rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : F.G →* Mat (n + 1) K, ∀ g, ρ g = toMat t ((r g).m.map κ) := ⟨Θ.toMonoidHom.comp r, fun _ => rfl⟩
  replace tr (g) : (ρ g).trace = κ.comp a.arc (a.tr g) := by rw [hρ, trace_toMat]; exact ((congrArg κ (tr g)).trans (map_sum ..)).symm
  have sp : Submodule.span K (.range ρ) = ⊤ := by
    rw [funext hρ]
    refine Lo.span_toMat ((span_iff _).2 ((isArc H a (h 0)).spans.imp fun f => mt fun z => ?_)) fun j => (ht j).isUnit
    have := congrArg constantCoeff ((map_eq_zero_iff κ inj).1 ((κ.map_det (.of fun i (c : Full (n + 1)) => (r (f i)).m c.1 c.2)).trans z))
    rw [RingHom.map_det, map_zero] at this
    unfold full; simp only [← hr]; exact this
  have loc {v} (hv : v ∈ S) {g : F.G} (hg : ↑g ∈ v.D) := sub_eq_zero.1 (krull fun m => tr_loc a (h m) hv hg)
  have rev (g) {Q : Polynomial σ.Γ.X} (z : Q.coeff 0 = 1) (e : ∀ k, a.tr (g ^ k) = newton (n + 2) Q.coeff k) : (ρ g).charpolyRev = Q.map (κ.comp a.arc) := by
    refine Polynomial.ext (congrFun (eq_of_newton (N := n + 2) (a := ⇑(ρ g).charpolyRev.coeff) (b := ⇑(Q.map (κ.comp a.arc)).coeff) (by rw [Polynomial.coeff_map, z, map_one, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]) fun k => ?_))
    rw [newton_charpolyRev, ← map_pow, tr, e, map_newton, funext (Polynomial.coeff_map _)]
  refine ⟨_, _, _, _, _, σ.Γ.x, κ.comp a.arc, ρ, ?_, rfl, inj.comp ((injective_iff_map_eq_zero a.arc).2 fun f z => krull fun m => (dvd_iff H a).1 (z ▸ dvd_zero _)),
    sp, fun g m => ?_, fun v o φ f => rev φ ((H.one.atLevel σ.Γ.ready.large _).hecke_deg σ.Γ.x σ.Γ.sheet.on v o).1 fun k => ?_,
    fun v hv g hg => rev g (by simp [Fld.Lev.locPoly, Polynomial.coeff_zero_prod]) fun k => ?_, fun v w => ?_⟩
  · have := ArtinAllFields.Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p O)
    have := FFinite.of_completeNoetherianLocal p O
    obtain ⟨R, _, _, y, g, ch, -, -, e, su, k⟩ := isSheet_chart H.one σ.Γ.ready.large (δ := .univ O _) (RingHom.Flat.id _) (.of_bijective Function.bijective_id) σ.Γ.sheet
    exact ⟨R, _, _, y, g, ch, su, k, e.symm⟩
  · refine Matrix.ext_iff_trace_mul_left.2 (LinearMap.congr_fun (LinearMap.ext_on_range (f := Matrix.traceLinearMap _ K K ∘ₗ .mulRight K (ρ g))
      (g := Matrix.traceLinearMap _ K K ∘ₗ .mulRight K 1) sp fun x => ?_))
    simp [← map_mul, tr, a.level x g m]
  · obtain ⟨w, fw, e⟩ := a.hecke (φ ^ k)
    exact e.trans (neg_eq_of_add_eq_zero_right (krull fun m => (h m).pow v w φ k ⟨o, φ, f, by simp⟩ fw))
  · have : S.loc v ↑(g ^ k) = S.loc v g ^ k := map_pow (MonoidHom.mk' (fun g : ↥(v.D ⊓ F.G) => S.loc v g) fun a b => S.loc_mul a.2 b.2) ⟨g, hg, g.2⟩ k
    rw [loc hv (g := g ^ k) (pow_mem hg k), this, Fld.Lev.locPoly, ← Lo.rev_diagonal, newton_charpolyRev, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp only [map_pow, Units.val_pow_eq_pow_val, Pi.pow_apply]
  obtain ⟨π, f⟩ := exists_hasFlag (ρ.comp (Dec v).subtype) (fun i => (κ.comp a.arc).toMonoidHom.comp (Lo.localChar σ.Γ.x v i))
    (fun g => (tr g).trans ((congrArg _ (loc (S.mem_primes.1 (w.mem S)) g.2)).trans (map_sum ..)))
    ((distinct a (w.mem S)).imp fun g i _ _ e => i (congrArg constantCoeff (inj e)))
  have f' : HasFlag (fun g : Dec v => r g) fun i g => a.arc (Lo.localChar σ.Γ.x v (π i) g) := Lo.flag_comap f Θ
    (fun y z k => Cone.ext (Matrix.ext fun i l => inj (mul_left_cancel₀ (a := wt t i l)
      (Finset.prod_ne_zero_iff.2 fun j _ => by split_ifs; exacts [ht j, one_ne_zero]) (congrFun₂ k i l))))
    (fun g => (hρ g).symm) fun _ _ => (congrArg μ (map_algebraMap ..)).trans (μ.commutes _)
  obtain rfl := eq_side H a w (π := π) (Lo.flag_map f' red (hr ·) fun _ _ => by rw [red, map_algebraMap, a.const])
  exact f

end ArtinAllFields.EisensteinLadder.ArcFlags

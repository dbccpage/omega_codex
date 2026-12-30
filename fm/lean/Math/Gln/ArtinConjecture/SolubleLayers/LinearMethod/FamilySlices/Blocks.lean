import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.RamifiedEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Defs
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Polarised
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Cut
open Filter Topology Polynomial Ultra Main.LayerFamilies

theorem mem_I_of_hasDeg {v : QPlace} {a b n} (ha : Z.HasDeg v a n) (hb : Z.HasDeg v b n) : a⁻¹ * b ∈ v.I := by
  obtain ⟨x, hx, ha⟩ := ha
  obtain ⟨y, hy, hb⟩ := hb
  have (n : ℕ) : (x ^ n)⁻¹ * y ^ n ∈ v.I := by
    induction n with
    | zero => simp
    | succ n ih => convert mul_mem (QPlace.conj_mem_I (inv_mem hx.mem_D) ih) (hx.isFrob_iff.1 hy) using 1; group
  convert mul_mem (mul_mem (inv_mem ha) (this n)) hb using 1; group

theorem exists_aut {Ω : Type} [Field Ω] (i j : Qb →+* Ω) : ∃ σ : GQ, ∀ x, j (σ x) = i x := by
  have := charZero_of_injective_ringHom j.injective
  let _ := j.toAlgebra
  exact ⟨i.toRatAlgHom.restrictNormal' Qb, i.toRatAlgHom.restrictNormal_commutes Qb⟩

theorem exists_conj {k : IntermediateField ℚ Qb} [NumberField k] {v w} (W : Z.Weil k v w) {i} (o : RegularReciprocity.St.Over w i) :
    ∃ σ ∈ k.fixingSubgroup, ∀ u (g : GQ), RegularReciprocity.St.IsWeilGroupImage i u g → σ * g * σ⁻¹ = W.θ u := by
  obtain ⟨σ, e⟩ := exists_aut i W.i
  refine ⟨σ, fun x => W.i.injective ((e x).trans ((o x).trans (W.isOver x).symm)), fun u g h => W.eq_θ fun x => ?_⟩
  exact (e _).trans ((h _).trans (congrArg _ ((e _).symm.trans (congrArg _ (σ.apply_symm_apply x)))))

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {Bz : Z.Base J.p}

theorem ι_eq (h : Bz.Fits) (z) : Bz.ι z = algebraMap (PadicHodge.Qp J.p) _ (J.iC.symm z) := by
  rw [← J.iC.apply_symm_apply z, h.ι, J.iC.symm_apply_apply]; rfl

theorem exists_sum {k : DworkFamily.St.Fld} [NumberField k] {v : QPlace} {w} (lies : ArtinGalois.Fam.Lies v.ideal w) {π : Z.Form} {n} {φ : RamanujanSelberg.G k n → ℂ} (is : π.IsUnitaryFormOf φ)
    {ar ε r} (L : LocalCorrespondence.IsLocalLanglandsData ar ε r) {V} (par : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) {U : Fin n → LocalCorrespondence.WD _ 1} (s : LocalCorrespondence.WD.IsSum U 0 V)
    {i} (o : RegularReciprocity.St.Over w i) {τ Φ} {t f : GQ} (it : RegularReciprocity.St.IsWeilGroupImage i τ t) (iΦ : RegularReciprocity.St.IsWeilGroupImage i Φ f) (dτ : LocalCorrespondence.LF.deg τ = 0) (dΦ : LocalCorrespondence.LF.deg Φ = -1)
    (sq : ∀ j, ‖Bz.ι ((U j).ρ Φ 0 0) ^ 2 - 1‖ < 1) (near : ∀ j u, LocalCorrespondence.LF.deg u = 0 → ‖Bz.ι ((U j).ρ u 0 0) - 1‖ < 1) :
    ∃ (σ : GQ) (γ : Fin n → _), σ ∈ k.fixingSubgroup ∧ (σ * t * σ⁻¹ ∈ v.I ∧ Z.IsFrob π.G v (σ * f * σ⁻¹) ∧ π.IsSumAt Bz.ι v γ ∧
      ∃ n, ∀ j, ∀ g ∈ v.I ⊓ π.G, γ j g ^ J.p ^ n = 1) ∧
      (∀ j, γ j (σ * t * σ⁻¹) = Bz.ι ((U j).ρ τ 0 0)) ∧ ∀ j, γ j (σ * f * σ⁻¹) = Bz.ι ((U j).ρ Φ 0 0) := by
  obtain rfl : pl k v = w := IsDedekindDomain.HeightOneSpectrum.ext lies.2
  have W : Z.Weil k v (pl k v) := (Z.Weil.nonempty _ _).some
  obtain ⟨σ, m, e⟩ := exists_conj W o
  choose γ hγ ord using fun j => W.exists_char_pro Bz.ι (U j) dΦ two_pos (sq j)
  refine ⟨σ, γ, m, ?_⟩
  rw [e _ _ it, e _ _ iΦ, show π.G = k.fixingSubgroup by obtain ⟨_, _, _, _, _, _, rfl⟩ := is; rfl]
  refine ⟨⟨?_, W.frob _ dΦ, Pol.isSumAt is L W par s hγ, (eventually_all.2 fun j => ord j (near j)).exists⟩, fun j => (hγ j).2 _, fun j => (hγ j).2 _⟩
  have := mem_I_of_hasDeg (W.frob _ dΦ).2 (W.frob (Φ * τ) (by rw [Z.Weil.deg_mul, dΦ, dτ, add_zero])).2
  rwa [W.θ.map_mul, inv_mul_cancel_left] at this

variable (J) in
def block (b : Bool) : Finset (Fin J.p) := cond b (Finset.univ.filter (J.b + 1 ≤ ·.1)) (Finset.univ.filter (·.1 < J.b + 1))

set_option maxHeartbeats 800000 in
theorem exists_sumLim (hF : Main.FamilyTheorems) (M : G.Model Bz) {q : Marked J.p} (hw : q.w ∈ M.S.R) (hq : q.IsOver M.S.K) {χ y Fs} (ap : G.fam.Appr χ y Fs)
    {π : ℕ → Z.Form} (is : ∀ᶠ m in NatHyperfilter, (π m).IsUnitaryFormOf (Fs m)) : ∃ v t f γ, IsSumLim Bz.ι M.S.K π q v t f γ ∧ ∀ b,
      (∀ j ∈ block J b, HasLim (fun m => γ m j (t m)) (ArtinGalois.Fam.cstQ J.p (y (M.e (cond b (M.Y.δ q) 1))))) ∧
      ∀ i, HasLim (fun m => (∏ j ∈ block J b, (1 - C (γ m j (f m)) * X)).coeff i)
        (ArtinGalois.Fam.cstQ J.p (y (M.e ((cond b M.Y.Hminus M.Y.Hplus q).coeff i)))) := by
  obtain ⟨i, w, τ, Φ, ov, ⟨dg, v, t, f, ⟨g, hg, eq⟩, mk⟩, ⟨-, -, -, -, blk⟩, ar, ε, r, δ, L, dia, eδ⟩ := M.blocks q hw hq
  obtain ⟨ex, blk⟩ := blk χ y Fs ap ar ε r L
  obtain ⟨U, hU⟩ := Filter.skolem.1 ex
  obtain ⟨lp, lm, unr, lim⟩ := blk U hU
  have up {a : ℕ → PadicHodge.Qp J.p} {z} (h : Tendsto a NatHyperfilter (𝓝 z)) := ((continuous_algebraMap (PadicHodge.Qp J.p) ℂ_[J.p]).tendsto _).comp h
  have one {x} {V : LocalCorrespondence.WD x 1} (h : V.Unr) {u} (d : LocalCorrespondence.LF.deg u = 0) : Bz.ι (V.ρ u 0 0) = 1 := by rw [Fam.LimitFieldTwists.unr_one h d]; simp
  have near : ∀ j, ∀ᶠ m in NatHyperfilter, ∀ u : {u // LocalCorrespondence.LF.deg u = 0}, ‖Bz.ι ((U m j).ρ u.1 0 0) - 1‖ < 1 := fun j => by
    obtain lt | le := lt_or_ge j.1 (J.b + 1)
    · exact unr.mono fun m h u => by rw [one (h j lt) u.2]; simp
    by_contra h
    have : ∀ m, Nonempty {u : (LocalCorrespondence.lf (w m)).W // LocalCorrespondence.LF.deg u = 0} := fun m => ⟨_, (dg m).1⟩
    obtain ⟨u, h⟩ := Filter.skolem.1 ((Ultrafilter.eventually_not.2 h).mono fun _ => not_forall.1)
    obtain ⟨d, hd⟩ := (hF.f8_2a _ _ _ _ _ G.fam i _ ov Φ fun m => (dg m).2).2 ar ε r L _ fun m => (u m).2
    simp only [ι_eq M.base] at h
    refine Ultrafilter.eventually_not.1 h (((up (lim i _ d ov (fun m => (u m).2) hd j le)).sub_const 1).norm.eventually_lt_const ?_)
    obtain ⟨a, e⟩ : ∃ a, d = Iwasawa.of c.O (1, a) := hd.elim fun _ ⟨_, h⟩ => ⟨_, h.2.2⟩
    rw [e, show y (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ (Iwasawa.of c.O (1, a))) = _ from ap.1.2.2.2.1 (1, a), map_one, Units.val_one, one_mul,
      ← (algebraMap (PadicHodge.Qp J.p) ℂ_[J.p]).map_one, ← map_sub, norm_algebraMap']
    exact ArtinSoluble.D.BoundaryPointRing.norm_char_sub ⟨χ.δ, χ.cδ.of_coeHom_comp⟩ a
  have sq {z} {P : Prop} [Decidable P] (h : ‖J.iC.symm z - if P then 1 else -1‖ < 1) : ‖Bz.ι z ^ 2 - 1‖ < 1 := by
    rw [← norm_algebraMap' ℂ_[J.p], map_sub, ← ι_eq M.base] at h
    split_ifs at h
    · rw [map_one] at h; exact (Z.Weil.norm_pow_sub h 2).trans_lt h
    · rw [map_neg, map_one, ← norm_neg, neg_sub', neg_neg] at h; rw [← neg_sq]; exact (Z.Weil.norm_pow_sub h 2).trans_lt h
  have T := (mk.and (is.and (hU.and (eventually_all.2 near)))).mono fun m h =>
    exists_sum (Bz := Bz) h.1.1 h.2.1 L h.2.2.1.1.choose_spec.1 h.2.2.1.1.choose_spec.2 h.1.2.choose_spec.1 h.1.2.choose_spec.2.2.1
      h.1.2.choose_spec.2.2.2 (dg m).1 (dg m).2 (fun j => sq (h.2.2.1.2 j)) fun j u d => h.2.2.2 j ⟨u, d⟩
  obtain ⟨σ, T⟩ := T.choice
  obtain ⟨γ, T⟩ := T.choice
  replace hg : g ∈ M.S.K := (M.fits.K g).2 hg
  have lift {a : ℕ → PadicHodge.Qp J.p} {z b} (h : Tendsto a NatHyperfilter (𝓝 z)) (e : ∀ᶠ m in NatHyperfilter, b m = algebraMap _ ℂ_[J.p] (a m)) : HasLim b (ArtinGalois.Fam.cstQ J.p z) :=
    (hasLim_const_iff.2 (up h)).congr (e.mono fun _ => Eq.symm)
  have poly {s : Finset (Fin J.p)} {P : M.Y.𝕋[X]}
      (h : ArtinGalois.Fam.PolynomialTendsto (fun n => ∏ j ∈ s, (1 - C (J.iC.symm ((U n j).ρ (Φ n) 0 0)) * X)) ((P.map M.e.toRingHom).map y)) (i) :
      HasLim (fun m => (∏ j ∈ s, (1 - C (γ m j (σ m * f m * (σ m)⁻¹)) * X)).coeff i) (ArtinGalois.Fam.cstQ J.p (y (M.e (P.coeff i)))) := by
    have := h i
    rw [coeff_map, coeff_map] at this
    refine lift this (T.mono fun m h => ?_)
    simp only [← coeff_map, h.2.2.2, ι_eq M.base, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
  refine ⟨v, σ * t * σ⁻¹, σ * f * σ⁻¹, γ, ⟨⟨g, hg, congrArg (·.w) eq⟩, ⟨ofSeq _ σ * g, mul_mem ((fieldSeq M.fits.K σ).2 (T.mono fun _ => And.left)) hg, ?_⟩,
    T.mono fun _ h => h.2.1⟩, Bool.forall_bool.2 ⟨⟨fun j hj => ?_, poly lp⟩, fun j hj => ?_, poly lm⟩⟩
  · simp only [map_mul, map_inv, ← show g * q.τ * g⁻¹ = ofSeq _ t from congrArg (·.τ) eq, ← show g * q.φ * g⁻¹ = ofSeq _ f from congrArg (·.φ) eq,
      mul_assoc, mul_inv_rev, and_self]
  · rw [cond_false, M.e.map_one, y.map_one, RingHom.map_one]
    exact HasLim.one.congr ((T.and unr).mono fun m h => ((h.1.2.2.1 j).trans (one (h.2 j (Finset.mem_filter.1 hj).2) (dg m).1)).symm)
  · rw [cond_true, eδ]
    exact lift (lim i τ δ ov (fun m => (dg m).1) dia j (Finset.mem_filter.1 hj).2) (T.mono fun m h => (h.2.2.1 j).trans (ι_eq M.base _))

end ArtinSoluble.L.Cut

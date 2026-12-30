import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Axis
noncomputable section
namespace ArtinSoluble.X.J.Ind
open Filter Topology Main Main.LayerFamilies Iwasawa
open DworkFamily.St (Gal)
open scoped Classical
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {Bz : Z.Base J.p} (M : G.Model Bz) {A : Type} [CommRing A]

theorem integralCharacter_val {g} (h : g ∈ grpM G) : (G.A.psiIntegral c g).1 = psi G g := congrArg Subtype.val (show G.A.psiIntegral c g = _ from dif_pos (G.seed.2.2.1 _ h))

theorem mem_inducingSubgroup_iff {g} (h : g ∈ M.S.kF) : toAbsoluteGalois J.p g ∈ grpM G ↔ M.S.rot g = 0 := by
  have ⟨E, F⟩ : g ∈ M.S.E.E ∧ g ∈ M.S.F := by first | exact h | exact And.symm h
  rw [grpM, LayerFamilies.mem_sup, G.A.hM, M.fits.rot _ F]
  exact ⟨(·.2.2), (⟨LayerFamilies.mem_sup.2 ⟨(M.fits.E _).1 E, (M.fits.F _).1 F⟩, (M.fits.F _).1 F, ·⟩)⟩

theorem psi_small (j g) (hg : g ∈ M.S.kF) (e : M.S.act g j = j) : ‖(M.eO ((M.Y.ψ j g).1 - 1)).1‖ < 1 := by
  obtain ⟨⟨t, ht⟩, -, rfl⟩ := R.HeckeFamilyGluing.exists_act M.S j 0
  have tk := M.S.K_le_kF ht
  obtain ⟨h, hh, k⟩ : ∃ h ∈ M.S.kF, g * t = t * h := ⟨_, mul_mem (inv_mem tk) (mul_mem hg tk), (mul_inv_cancel_left _ _).symm⟩
  have F {g} (h : g ∈ M.S.kF) : g ∈ M.S.F := by first | exact h.2 | exact h.1
  have r : M.S.rot h = 0 := by
    rw [← M.S.act_mul (F hg) (F tk), k, M.S.act_mul (F tk) (F hh)] at e
    rcases Int.units_eq_one_or (M.S.ω t) with s | s <;> simpa [R.Setting.act, s] using e
  have := M.Y.ψ_mul 0 g hg t tk
  rw [k, M.Y.ψ_mul 0 t tk h hh, show M.S.act h 0 = 0 by simp [R.Setting.act, r], mul_comm, mul_left_inj] at this
  rw [← this, M.eO.map_sub, M.eO.map_one, M.ψ h hh r]
  exact (congrArg (‖· - 1‖) (integralCharacter_val ((mem_inducingSubgroup_iff M hh).2 r))).trans_lt (G.A.prop _ ((mem_inducingSubgroup_iff M hh).2 r))

theorem pow_dvd {x : c.O} {k : ℕ} (h : ‖x.1‖ < ‖(J.p : PadicAlgCl J.p) ^ k‖) : (J.p : c.O) ^ k ∣ x :=
  ⟨⟨x.1 / J.p ^ k, c.Ep.div_mem x.2.1 (pow_mem (natCast_mem _ _) _), show ‖_‖ ≤ (1 : ℝ) from (norm_div _ _).trans_le (div_le_one_of_le₀ h.le (norm_nonneg _))⟩,
    Subtype.ext (mul_div_cancel₀ x.1 (NeZero.ne ((J.p : PadicAlgCl J.p) ^ k))).symm⟩

def toAxisIwasawa : Iwasawa M.Y.O M.S.W →+* G.A.AxisIwasawaAlgebra c := (push c.O M.toAxisHom).toRingHom.comp (mapCoeff _ M.eO.toRingHom)
theorem toAxisIwasawa_of (w) : toAxisIwasawa M (of _ w) = of c.O (M.toAxisHom w) := by simp [toAxisIwasawa]
theorem toAxisIwasawa_algebraMap (o) : toAxisIwasawa M (algebraMap M.Y.O _ o) = algebraMap c.O _ (M.eO o) := by simp [toAxisIwasawa]

def chr (f : G.A.AxisIwasawaAlgebra c →+* A) (g : GQ) : A := f (algebraMap c.O _ (G.A.psiIntegral c g)) * f (of c.O (G.A.xi g))

theorem map_inducedCharacter_apply (f : G.A.AxisIwasawaAlgebra c →+* A) (g x y) :
    (G.A.InducedAxisMatrix c g).map f x y = if (G.A.t x)⁻¹ * g * G.A.t y ∈ grpM G then chr f ((G.A.t x)⁻¹ * g * G.A.t y) else 0 :=
  (apply_ite f _ _ _).trans (if_congr .rfl (f.map_mul _ _) f.map_zero)

theorem exists_conj (f : G.A.AxisIwasawaAlgebra c →+* A) (r : MatRep M.S.GK (ZMod J.p) A) (hr : ∀ g, r g 0 0 = f.comp (toAxisIwasawa M) (M.Y.ind g 0 0)) :
    ∃ (P : Matrix (Fin J.p) (ZMod J.p) A) (Q : Matrix (ZMod J.p) (Fin J.p) A), P * Q = 1 ∧ Q * P = 1 ∧
    ∀ g : M.S.GK, (G.A.InducedAxisMatrix c (toAbsoluteGalois J.p g)).map f = P * r g * Q := by
  obtain ⟨P, Q, pq, h⟩ := CrystallineBoundaryPoints.exists_conj r ((toAbsoluteGalois J.p).toMonoidHom.comp (Subgroup.subtype _)) (grpM G) (chr f) (fun x hx y hy => by
      rw [chr, show G.A.xi (x * y) = G.A.xi x * G.A.xi y from G.A.isW.hom x hx y hy, show G.A.psiIntegral c (x * y) = G.A.psiIntegral c x * G.A.psiIntegral c y from
        Subtype.ext (by rw [Subring.coe_mul, integralCharacter_val hx, integralCharacter_val hy, integralCharacter_val (mul_mem hx hy), (psi_char G).mul x hx y hy]),
        MonoidHom.map_mul, RingHom.map_mul, f.map_mul, f.map_mul, mul_mul_mul_comm]; rfl) 0 (fun g => by
      rw [hr]
      have r := mem_inducingSubgroup_iff M (M.S.K_le_kF g.2)
      change f.comp (toAxisIwasawa M) (if 0 = M.S.act g 0 then algebraMap _ _ (M.Y.ψ 0 g).val * of _ (M.S.ξ 0 g) else 0) = _
      rw [apply_ite (f.comp _)]
      refine if_ctx_congr (Iff.trans (by rw [R.Setting.act, mul_zero, add_zero, eq_comm]) r.symm) (fun k => ?_) fun _ => RingHom.map_zero _
      rw [RingHom.map_mul, f.comp_apply, f.comp_apply, toAxisIwasawa_of, toAxisIwasawa_algebraMap, M.ψ g (M.S.K_le_kF g.2) (r.1 k), show M.toAxisHom (M.S.ξ 0 g) = G.A.xi (toAbsoluteGalois J.p g) from
        Multiplicative.toAdd.injective (funext fun i => (M.toWax_apply _ (i.cast M.fits.d.symm)).trans (M.fits.ξ g g.2 (r.1 k) _))]; rfl) G.A.t
    (fun x y h => G.A.cos.2.1 x y ((mem_M_iff le_rfl (mul_mem (inv_mem (G.A.cos.1 x)) (G.A.cos.1 y))).2 h))
    fun x => ⟨⟨ofAbsGaloisRat J.p (G.A.t x), (M.fits.K _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact G.A.cos.1 x)⟩, 1, one_mem _, ((mul_one _).trans (toAbsGaloisRat_ofAbsGaloisRat ..)).symm⟩
  exact ⟨P, Q, pq, (Matrix.mul_eq_one_comm_of_equiv (ZMod.finEquiv J.p).toEquiv).1 pq, fun g => Matrix.ext fun x y => (map_inducedCharacter_apply f _ x y).trans (h g x y).symm⟩

theorem rev_conj {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n) {P : Matrix m n A} {Q : Matrix n m A} (h : Q * P = 1)
    (N : Matrix n n A) : (P * N * Q).charpolyRev = N.charpolyRev := by
  have := Matrix.charpoly_mul_comm' (P * N) Q
  rw [← Matrix.mul_assoc, h, one_mul, Fintype.card_congr e] at this
  rw [← Matrix.reverse_charpoly, (Polynomial.isRegular_X_pow _).left this, Matrix.reverse_charpoly]

theorem charpolyRev_inducedCharacter (g : M.S.GK) : (G.A.InducedAxisMatrix c (toAbsoluteGalois J.p g)).charpolyRev = (M.Y.ind g).charpolyRev.map (toAxisIwasawa M) := by
  obtain ⟨P, Q, -, qp, h⟩ := exists_conj M (.id _) (M.Y.ind.map (toAxisIwasawa M)) fun _ => rfl
  exact (congrArg Matrix.charpolyRev (h g)).trans ((rev_conj (ZMod.finEquiv J.p).toEquiv qp _).trans (by rw [← T.KatzSeriesTwists.rev_map]; rfl))

theorem toAxisIwasawa_injective : Function.Injective (toAxisIwasawa M) := by
  let i : G.A.Wax →ₜ* M.S.W := ⟨⟨⟨fun x => .ofAdd fun i => x.toAdd (Fin.cast M.fits.d i), rfl⟩, fun _ _ => rfl⟩,
    continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)⟩
  have inv : i.comp M.toAxisHom = .id _ := DFunLike.ext _ _ fun x => Multiplicative.toAdd.injective (funext (M.toWax_apply x))
  refine Function.LeftInverse.injective (g := fun x => mapCoeff _ M.eO.symm.toRingHom (push c.O i x)) fun x => ?_
  change mapCoeff _ _ (push c.O i (push c.O M.toAxisHom (mapCoeff _ _ x))) = _
  rw [push_push, inv, push_id, mapCoeff_mapCoeff, M.eO.symm_toRingHom_comp_toRingHom, mapCoeff_id]

theorem iwLim_of {W : Type} [CommGroup W] [TopologicalSpace W] [IsTopologicalGroup W] {p} {x : ℕ → Iwasawa A W} {y}
    (h : ∀ (B : Type) [CommRing B] (f : Iwasawa A W →+* B) (k : ℕ), ((p : ℕ) : B) ^ k = 0 → IsLocallyConstant (fun w => f (of A w)) → ∀ᶠ n in NatHyperfilter, f (x n) = f y) :
    ArtinGalois.Fam.IsIwasawaUltralimit p x y := fun U k =>
  (h _ ((Ideal.Quotient.mk (.span {(p : Level A U) ^ k})).comp (proj U : Iwasawa A W →ₐ[A] _).toRingHom) k (Ideal.Quotient.mk_singleton_self _)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun w => (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := U.toSubgroup))).eventually_eq w).mono
      fun _ e => by simp [e])).mono fun n e => by rw [map_sub]; exact Ideal.Quotient.eq.1 e

variable (G) in
theorem iwLim {s : ℕ → GQ} {g} (h : Tendsto s NatHyperfilter (𝓝 g)) (i) :
    ArtinGalois.Fam.IsIwasawaUltralimit J.p (fun n => (G.A.InducedAxisMatrix c (s n)).charpolyRev.coeff i) ((G.A.InducedAxisMatrix c g).charpolyRev.coeff i) := iwLim_of fun B _ f k z l => by
  have loc (g : GQ) : ∀ᶠ x in 𝓝 g, (if x ∈ grpM G then chr f x else 0) = if g ∈ grpM G then chr f g else 0 := by
    by_cases m : g ∈ grpM G
    · have n := (open_M G).mem_nhds m
      have cp : ContinuousAt (psi G) g := ((continuous_id.matrix_elem 0 0).comp_continuousOn G.A.rep.2).continuousAt n
      filter_upwards [n, (show ContinuousAt G.A.xi g from G.A.isW.cont.continuousAt n).eventually (l.eventually_eq _),
        Metric.tendsto_nhds.1 cp _ (norm_pos_iff.2 (NeZero.ne ((J.p : PadicAlgCl J.p) ^ k)))] with x (mx : x ∈ grpM G) a b
      rw [dist_eq_norm, ← integralCharacter_val m, ← integralCharacter_val mx] at b
      have := map_dvd (f.comp (algebraMap c.O _)) (pow_dvd (x := G.A.psiIntegral c x - G.A.psiIntegral c g) b)
      rw [map_pow, map_natCast, z, zero_dvd_iff, map_sub, sub_eq_zero] at this
      rw [if_pos m, if_pos mx]; exact congrArg₂ (· * ·) this a
    · exact (((grpM G).isClosed_of_isOpen (open_M G)).isOpen_compl.eventually_mem m).mono fun x h => (if_neg h).trans (if_neg m).symm
  refine (eventually_all.2 fun x => eventually_all.2 fun y => ((h.const_mul (G.A.t x)⁻¹).mul_const (G.A.t y)).eventually (loc _)).mono fun n e => ?_
  simp only [← map_inducedCharacter_apply] at e
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← T.KatzSeriesTwists.rev_map, ← T.KatzSeriesTwists.rev_map, Matrix.ext e]

theorem isFrob_of {k : DworkFamily.St.Fld} [NumberField k] {v : QPlace} {φ i} (h : v.IsFrob φ) (hi : i ∈ v.I) (m : φ ^ Z.resDeg (Gal k) v * i ∈ Gal k) :
    DworkFamily.St.IsFrob k v.ideal (φ ^ Z.resDeg (Gal k) v * i)⁻¹ := ⟨inv_mem m, fun x => by
  rw [qN_eq_absNorm_pl, absNorm_place, mul_inv_rev, ← inv_pow, mul_smul, ← sub_add_sub_cancel _ (φ⁻¹ ^ Z.resDeg (Gal k) v • x)]
  exact add_mem (inv_mem hi _) (frob_pow (v := v) (q := v.char) (g := φ⁻¹) h _ x)⟩

theorem exists_frob (k : DworkFamily.St.Fld) [NumberField k] (v : QPlace) : ∃ f, DworkFamily.St.IsFrob k v.ideal f := by
  obtain ⟨φ, h⟩ := v.exists_isFrob
  have cj {g i : GQ} (hg : g ∈ v.D) (hi : i ∈ v.I) : g * i * g⁻¹ ∈ v.I := fun x => by
    have : g • (i • g⁻¹ • x - g⁻¹ • x) ∈ (g • v).ideal := Ideal.smul_mem_pointwise_smul g _ v.ideal (hi (g⁻¹ • x))
    rw [show g • v = v from hg, smul_sub, smul_inv_smul] at this; rwa [mul_smul, mul_smul]
  have n : v.D ≤ Subgroup.normalizer (v.I : Set GQ) := fun g hg i => ⟨cj hg, fun h => by simpa [mul_assoc] using cj (inv_mem hg) h⟩
  obtain ⟨a, ha, i, hi, e⟩ := (Subgroup.coe_mul_of_left_le_normalizer_right _ v.I (inf_le_left.trans n)).le
    (((resDeg_spec (k := k) h).2 _).2 dvd_rfl)
  exact ⟨_, isFrob_of h (inv_mem hi) ((congrArg (· ∈ Gal k) (eq_mul_inv_of_mul_eq e)).mp ha.2)⟩

theorem eq_charpolyRev_of_frobenius (hS : ArtinGalois.Fam.WeightRingProperties) {w Q} (h : G.A.IsInducedFrobeniusPolynomial c w Q) {v : ℕ → QPlace} (l : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (v n).ideal (w n))
    (mv : (Place.ofSeq J.p v).IsMoving) (φ : M.S.GK) (hφ : (Place.ofSeq J.p v).IsFrob M.S.K φ) : Q = (M.Y.ind φ).charpolyRev.map (toAxisIwasawa M) := by
  choose s hs using fun n => (v n).exists_isFrob
  have t : Tendsto (fun n => s n ^ Z.resDeg (Gal G.D.K) (v n) * 1) NatHyperfilter (𝓝 (toAbsoluteGalois J.p φ)) := by
    have eq {a b} (h : a⁻¹ * b ∈ (Place.ofSeq J.p v).I) : toAbsoluteGalois J.p a = toAbsoluteGalois J.p b := by simpa [inv_mul_eq_one] using mv.toAbsoluteGalois_eq_one_of_mem_inertia h
    obtain ⟨-, φ₀, h0, e⟩ := hφ
    have h1 := Place.isFrobQ_ofSeq (p := J.p) hs
    rw [← eq e, map_pow, eq (a := φ₀) (b := ofSeq J.p s) ((Place.Aux.frob_iff h0).1 h1), toAbsGaloisRat_ofSeq]
    exact ((tendsto_ultralimit s).pow _).congr' (((fieldSeq M.fits.K).resDeg v).mono fun n e => (congrArg (s n ^ ·) e.symm).trans (mul_one _).symm)
  have (n : ℕ) : ∃ P f, (ArtinGalois.Fam.Lies P (w n) ∧ DworkFamily.St.IsFrob G.D.K P f) ∧
      (ArtinGalois.Fam.Lies (v n).ideal (w n) ∧ s n ^ Z.resDeg (Gal G.D.K) (v n) * 1 ∈ Gal G.D.K → s n ^ Z.resDeg (Gal G.D.K) (v n) * 1 = f⁻¹) := by
    by_contra no
    obtain ⟨u, e⟩ := place_surjective₃ (w n)
    obtain ⟨f, hf⟩ := exists_frob G.D.K u
    exact no ⟨_, f, ⟨⟨u.isMaximal, e ▸ rfl⟩, hf⟩, fun h => (no ⟨_, _, ⟨h.1, isFrob_of (hs n) (one_mem _) h.2⟩, fun _ => (inv_inv _).symm⟩).elim⟩
  choose P f a b using this
  rw [← charpolyRev_inducedCharacter]
  exact Polynomial.ext fun i => ((hS J G.D c).2.2.2.2.2.2 G.A.Wax _).unique (h P f a i)
    (iwLim G (t.congr' ((l.and (t ((FrobeniusInertiaGalois₂.isOpen_Gal G.D.K).mem_nhds ((M.fits.K _).1 φ.2)))).mono b)) i)

end ArtinSoluble.X.J.Ind

import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Determinant.TaylorCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Determinant.IdeleNorm
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalDeterminant
open ArtinSoluble Gal RankInduction₂
open ArtinSoluble.L (PField artin)
open ArtinSoluble.L.Blk (recip weilToGalois recip_eq_iff denseRange_weilToGalois)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p}
  [NormedField C] [NormedAlgebra ℂ_[p] C] [Algebra O C]

local instance isCNL_ser_unit : CA.IsCNL (Ser O Unit) := Rep.isCompleteNoetherianLocal_series_of_finite
local instance pComplete_one : PComplete p (Ser O Unit) := .of_mem _ (Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem))
theorem two_lt (D : Setting p) : 2 < p := by have := D.B.seven_le; omega

variable (C) in
structure IsLT {v : D.K.Prime} (χ : Dec v → Ser O Unit) : Prop where
  cont : IsCont (Ser O Unit) χ
  eq : ∀ {g} {K : PField p} [FiniteDimensional ℚ_[p] K], D.B.place g = v.place → D.𝒦 g = K → ∀ (w : L.Blk.weil K) (x : Dec v), x.1.1 = D.B.dec g (weilToGalois w) →
    tay C (χ x) = ser C (nm (tp D.B g) (recip w).val)

theorem isLT [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Algebra (OO W) C] {𝔱 : ComplexChoices W D} (ov : Over C 𝔱) {u χ} (h : 𝔱.IsChi u χ) : IsLT C χ := by
  refine ⟨h.chr.cont, fun hg hK w x e => ?_⟩
  obtain ⟨a, i, j⟩ := exists_local_global_reciprocity 𝔱.V (wildLev D.K) hg hK ((recip_eq_iff w _).1 rfl)
  rw [hg, ← e] at i
  obtain ⟨z, hz⟩ := a.isUnit.map (𝔱.V.π u)
  rw [h.eq _ x a i, ← j, ← hz]
  letI := (Polynomial.eval₂RingHom ((algebraMap _ (Ser (OO W) Unit)).comp (((Pat.ultraLimitHom W).comp (Pi.constRingHom _ _)).comp (𝔱.j u))) (Ser.X _ ())).toAlgebra
  exact taylor_power_eq_series (two_lt D) ov.le (((Pat.ultraLimitHom W).comp (Pi.constRingHom _ _)).comp (𝔱.j u))
    (fun a => (ov.j u a).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] C a.1)) rfl (An.isPw_prod_embIn z _) (An.exists_near_pw_prod_embIn (two_lt D) z)

theorem IsLT.par [CharZero C] {v : WildPrime D.K} {χ : Dec v.1 → Ser O Unit} {χ' : Dec (base D v).1 → Ser O Unit} (h : IsLT C χ) (h' : IsLT C χ') (x) : χ x = χ' (Lo.pull v x) := by
  obtain ⟨g, -, e⟩ := D.B.exists_place v.2
  obtain ⟨m, c⟩ := Lo.carry_spec v
  obtain ⟨f, ct, hf⟩ : ∃ f : (D.𝒦 g).fixingSubgroup → Dec v.1, Continuous f ∧ ∀ s, (f s).1.1 = D.B.dec g s :=
    ⟨fun s => ⟨D.loc g s, show _ ∈ v.1.place.D from e ▸ D.loc_mem s⟩, (D.loc g).continuous.subtype_mk _, fun _ => rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, f s = x := (D.exists_loc (g := g) (by rw [e]; exact x.2) (D.K_le_F x.1.2)).imp fun s e => Subtype.ext (Subtype.ext ((hf s).trans e))
  refine denseRange_weilToGalois.induction_on s ((h.cont.comp ct).isClosed_eq ((h'.cont.comp Lo.pull_cont).comp ct)) fun w => tay_injective (C := C) ?_
  rw [h.eq e rfl w _ (hf _), h'.eq (g := g * carry D v) (by rw [D.B.place_mul, e, ← c, inv_smul_smul]) (fld_right _ m g) w _ (by rw [Lo.pull_val, hf, dec_right]), tp_mul_right_of_mem m]

theorem w_mem : (uB O D).w ∈ IsLocalRing.maximalIdeal _ := Ser.X_mem _

theorem isClosed_det {I : Ideal (𝔹 O D)} (le : blks O D ≤ I) (v : DistinguishedWildPrimes D) {X : Dec v.1.1 → Ser O Unit} (c : IsCont (Ser O Unit) X) (φ : Ser O Unit →ₐ[O] 𝔹 O D) :
    IsClosed {g | ((uB O D).c v g).det - φ (X g) * ∏ i, (uB O D).δ v g i ∈ I} := by
  obtain ⟨B, _, _, _, f, s, k⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : CA.IsCNL B) (f : 𝔹 O D →ₐ[O] B), Function.Surjective f ∧ RingHom.ker f = blks O D :=
    ⟨𝔹 O D ⧸ blks O D, _, _, inferInstance, Ideal.Quotient.mkₐ O _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have l := IsLocalHom.of_surjective f.toRingHom s
  have : IsLocalHom f := ⟨l.1⟩
  have : IsLocalHom φ.toRingHom := ⟨(Ser.isLocalHom_ser φ).1⟩
  have b := (blks_le_ker_iff_isBlk f).1 k.ge
  have e (r) : r ∈ I ↔ f r ∈ I.map f := by rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' f s, k, sup_eq_left.2 le]
  simp only [e, map_sub, map_mul, map_prod, AlgHom.map_det]
  exact ((IsCont.det (b.cont v)).sub (((c.localHom φ.toRingHom).localHom f.toRingHom).mul (.prod .univ fun i _ => (b.chr v i).cont))).isClosed_mem (I.map f)

theorem IsLT.det {v : DistinguishedWildPrimes D} {χ : Dec v.1.1 → Ser O Unit} (h : IsLT C χ) {R : Type} [CommRing R] [Algebra C R] [Algebra O R] [IsScalarTower O C R] {y : 𝔹 O D →ₐ[O] R}
    (le : blks O D ≤ RingHom.ker y) (nil : IsNilpotent (y (uB O D).w)) {K : PField p} [FiniteDimensional ℚ_[p] K] {e : K.fixingSubgroup ≃ₜ* Dec v.1.1}
    (pin : EveryFieldAutomorphy.IsPin D e) (d : DetAt C ((uB O D).map y) e) (x) :
    ((uB O D).c v x).det - Ser.ev O (fun _ => (uB O D).w) (χ (cond (up v.1.1) x x⁻¹)) * ∏ i, (uB O D).δ v x i ∈ RingHom.ker y := by
  obtain ⟨g, hg, mv, hK, he⟩ := pin
  obtain ⟨m, nil⟩ := nil
  have : L.HasQuad K := hK ▸ inferInstance
  have ct : Continuous fun x : Dec v.1.1 => cond (up v.1.1) x x⁻¹ := by cases up v.1.1; exacts [continuous_inv, continuous_id]
  have su : Function.Surjective fun x : Dec v.1.1 => cond (up v.1.1) x x⁻¹ := by cases up v.1.1; exacts [inv_surjective, Function.surjective_id]
  refine (su.denseRange.comp ((EquivLike.surjective e).denseRange.comp denseRange_weilToGalois (map_continuous e)) ct).induction_on x (isClosed_det le v (h.cont.comp ct) _) fun w => ?_
  have pw := An.isPw_prod_embIn (recip w) true
  have d := d w _ ((norm_padicLog_le_inv (two_lt D) pw).trans An.WeightCharacter.norm_p.ge) (by rw [chi_eq]; exact exp_padicLog_pow_eq (two_lt D) pw (norm_movingNorm_recip_sq w)) m nil
  have X := Ser.ev_X (O := O) (fun _ => w_mem (O := O) (D := D)) ()
  have k := map_nil (C := C) (y.comp (Ser.ev O fun _ => (uB O D).w)) (m := m) (by rwa [AlgHom.comp_apply, X]) (χ (e (weilToGalois w)))
  simp only [h.eq hg hK w _ (he _), show tp D.B g = true from @decide_eq_true _ (_) mv.2, ser, PowerSeries.coeff_mk, AlgHom.comp_apply, X] at k
  replace d := d.trans (congrArg (· * _) k.symm)
  simp only [RingHom.mem_ker, map_sub, map_mul, map_prod, sub_eq_zero, AlgHom.map_det, Function.comp]
  simp only [repAt, chrAt, EveryFieldAutomorphy.side] at d
  generalize e (weilToGalois w) = x, up v.1.1 = b at d ⊢
  cases b
  · rw [cond_false, cond_false, inv_inv]; exact (Matrix.det_transpose _).symm.trans d
  · exact d

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalDeterminant

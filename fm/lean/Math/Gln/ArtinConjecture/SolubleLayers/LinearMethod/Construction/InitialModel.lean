import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.BaseField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.Satake
noncomputable section
namespace ArtinSoluble.L
open Main R.Construct L.Construct
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : Main.Ground Δ c} {Bl : Base B.p}

namespace Construct

instance : NumberField Δ.d7.frakKCompositumM where
  to_finiteDimensional := (InfiniteGalois.isOpen_iff_finite _).1 <| Subgroup.isOpen_mono (fun g h => by
    simp only [ArtinGalois.Data.Kf, mem_sup] at h
    exact mem_sup.2 ⟨h.1.1.2, (Δ.d6.hM _).2 (((Δ.d6.hMt _).1 h.2).imp id (·.1))⟩) (isOpen_K1 Δ.d7 (isOpen_Gal Δ.d7.kk))

variable (Δ) in
theorem allCrys (Bz : Z.Base B.p) : ∃ _ : NumberField ↥(Δ.d7.frakKCompositumM ⊔ Δ.d9.F), AllCrys (Δ.d7.frakKCompositumM ⊔ Δ.d9.F) Δ.d8.ψ := by
  have := BoundaryDataConstruction.fd_F Δ.d9
  have nf := FrobeniusInertiaGalois₂.nf (Δ.d7.frakKCompositumM ⊔ Δ.d9.F)
  have mul := Δ.d8.hψ.1.1
  refine ⟨nf, fun a ha b hb => mul a (mem_sup.1 ha).1 b (mem_sup.1 hb).1, Δ.d8.hψ.1.2.mono (Gal_anti le_sup_left), fun j P hj => ?_⟩
  obtain ⟨a, ha⟩ := Δ.d8.cos.2.2 1 (one_mem _)
  rw [mul_one] at ha
  have ha' := inv_mem_iff.1 ha
  refine (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws _) (H := DworkFamily.St.localGaloisSubgroup j (Δ.d2.k ⊔ Δ.d9.F) P) ((PadicHodge.trans _).op P j (Δ.d7.frakKCompositumM ⊔ Δ.d9.F) hj nf.to_finiteDimensional).1
    (fun s hs => ⟨hs.1, Gal_anti (sup_le_sup_right (le_sup_left.trans le_sup_left) _) hs.2⟩) (X := 1) fun s hs => ?_).1
    (Δ.d9.large.2.2.1 P ⟨hj.max, (hj _).2 (by simpa using ArtinSoluble.P.Log.norm_p_lt)⟩ j hj a).1
  have m : PadicHodge.res j s ∈ DworkFamily.St.Gal Δ.d7.frakKCompositumM := (mem_sup.1 hs.2).1
  have comm (x y : GL (Fin 1) (Qp B.p)) : x * y = y * x := by
    ext i j; simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
  rw [inv_one, mul_one, one_mul]
  change _ = Δ.d8.ψ (_ * PadicHodge.res j s * _)
  rw [mul _ (mul_mem ha m) _ ha', comm, ← mul _ ha' _ (mul_mem ha m), mul_inv_cancel_left]

variable (Δ) in
theorem isRepL (Bz : Z.Base B.p) (g) :
    PadicHodge.IsRepL (PadicHodge.localGaloisComap (Bz.emb g) Δ.d7.frakKCompositumM (Bz.inducedPlace g).ideal) fun s => Δ.d8.ψ (PadicHodge.res (Bz.emb g) s) :=
  ⟨((PadicHodge.trans _).op _ _ _ (Bz.ind_inducedPlace g) inferInstance).1, fun x hx y hy => by simp only [map_mul]; exact Δ.d8.hψ.1.1 _ hx.2 _ hy.2,
    Δ.d8.hψ.1.2.comp ((PadicHodge.trans _).inj (Bz.emb g)).2.1.continuousOn fun _ hx => hx.2⟩

theorem wtOf_mul_complexConjugation (Bz : Z.Base B.p) (g) {c : GQ} (hc : GQ.IsComplexConjugation c) : wtOf Δ.d8.ψ (Bz.emb (g * c)) = -wtOf Δ.d8.ψ (Bz.emb g) := by
  have r := isRepL Δ Bz g
  have ci : c⁻¹ = c := let ⟨ι, h⟩ := hc; inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun x => ι.injective (by simp [h]))
  refine (P.wt_congr r.1 fun s hs => ?_).trans (P.wt_inv r.1 (P.Slope.isChar r))
  simp only [P.Slope.chr, Pi.inv_apply]
  rw [← Bz.loc_eq_res, Bz.loc_mul_left, ci, Bz.loc_eq_res, Δ.d8.hψ.2.2.2.1 c hc _ hs.2, map_inv]

theorem exists_characterWeights (h : PartB2 Δ) (hL : Linear Δ.d8) (hB : Bl.IsOf Δ) (G : Main.Ground Δ c) :
    ∃ W : CharacterWeights Δ.d8 Bl.toZ, ∀ g, wtOf Δ.d8.ψ (Bl.toZ.emb g) = W.w g := by
  obtain ⟨_, cr⟩ := allCrys Δ Bl.toZ
  choose w hw using fun g => cr.exists_wt Δ.d3.ι (Bl.toZ.emb g)
  choose t tK tr _ using fun a => (h.inOmega G).ground.onto a 1
  have pl : (Bl.toZ.inducedPlace 1).ideal = Δ.d3.P := Ideal.ext fun x => (Bl.toZ.ind_inducedPlace 1 x).trans (by
    rw [emb_apply, hB.j_eq']; exact (Δ.d3.hP x).symm)
  refine ⟨⟨w, t, h.c6, hL, pl, fun g hg => Int.cast_injective (α := Qp B.p) ?_,
    fun g => Int.cast_injective (α := Qp B.p) (by rw [← hw, wtOf_mul_complexConjugation _ _ isComplexConjugation_conj₆, hw, Int.cast_neg]),
    fun a => (mem_sup.1 (mem_sup.1 (mem_sup.1 (tK a)).1).1).2, tr⟩, hw⟩
  obtain ⟨-, -, -, -, -, ht⟩ := Δ.d8.hψ.2.2.2.2 _ (isOver (Bl.toZ.char_inducedPlace g)) _ (Bl.toZ.ind_inducedPlace _)
    fun x hx => by rw [emb_apply, hB.j_eq', mem_Gal.1 (quadChar_eq_one.1 hg) x hx]
  have r := isRepL Δ Bl.toZ g
  rw [← hw]
  exact (P.weight_eq_neg_of_hodgeTateWeight r.1 (P.Slope.isChar r) (fun s _ => (P.Slope.val_chr s).symm) (i := -Δ.d8.w (Bl.toZ.emb g)) (ht 1)).trans (by simp)

theorem satake (hB : Bl.IsOf Δ) {w : GQ → ℤ} (hw : ∀ g, wtOf Δ.d8.ψ (Bl.toZ.emb g) = w g) (g : GQ) {K : PField B.p}
    [FiniteDimensional ℚ_[B.p] K] (hK : ∀ s ∈ K.fixingSubgroup, Bl.toZ.loc g s ∈ Gal (Δ.d7.frakKCompositumM ⊔ Δ.d9.F)) (u : Kˣ) {m : Qp B.p}
    (hm : m = (Δ.d8.ψ (Bl.toZ.loc g (art K u))).val 0 0 / ∏ σ : Emb B.p K, σ u ^ w (Bl.toZ.loc 1 (extend σ) * g)) :
    (‖(u : K)‖ = 1 → m = 1) ∧ ‖B.iC m‖ = 1 ∧ ∀ (γ : GQ) (Γ : Qp B.p ≃+* Qp B.p), (∀ x, Γ (Bl.j x) = Bl.j (γ x)) →
      ‖Γ.symm m‖ = ‖(u : K)‖ ^ (-∑ σ : Emb B.p K, w (γ * (Bl.toZ.loc 1 (extend σ) * g))) := by
  obtain ⟨_, cr⟩ := allCrys Δ Bl.toZ
  choose v hv using cr.exists_wt Δ.d3.ι
  have vw (g) : v (Bl.toZ.emb g) = w g := Int.cast_injective ((hv _).symm.trans (hw g))
  have e1 (s : PadicAbsoluteGaloisGroup₂ B.p) : (s : Qp B.p →+* Qp B.p).comp (Bl.toZ.emb g) = Bl.toZ.emb (Bl.toZ.loc 1 s * g) :=
    RingHom.ext fun x => (Bl.toZ.emb_loc 1 s (g x)).symm
  have e2 {γ : GQ} {Γ : Qp B.p ≃+* Qp B.p} (h : ∀ x, Γ (Bl.j x) = Bl.j (γ x)) (g) : Γ.toRingHom.comp (Bl.toZ.emb g) = Bl.toZ.emb (γ * g) :=
    RingHom.ext fun x => by simp [emb_apply, h]
  rw [Bl.toZ.loc_eq_res g] at hK hm
  obtain ⟨a, b⟩ := cr.satake Δ.d3.ι hv (Bl.toZ.emb g) hK u (m := m) (by simpa only [e1, vw] using hm)
  refine ⟨a, ?_, fun γ Γ h => by simpa only [e1, e2 h, vw] using (b Γ).1⟩
  let Γ := B.iC.trans (starRingAut.trans B.iC.symm)
  have k (x) : B.iC (Γ x) = starRingEnd ℂ (B.iC x) := B.iC.apply_symm_apply _
  have : ‖B.iC (m * Γ m)‖ = 1 := (B.iC.toMonoidHom.isOfFinOrder ((b Γ).2 (Bl.toZ.emb_bijective.2.forall.2 fun g => by
    rw [e2 (γ := Qb.conj) fun x => B.iC.injective (by rw [k, hB.j_eq, ← Δ.toC, ← Δ.toC, Qb.toComplex_conj])]
    have := wtOf_mul_complexConjugation (Δ := Δ) Bl.toZ g (c := g⁻¹ * (Qb.conj * g)) ⟨(Qb.toC : Qb →+* ℂ).comp (g : Qb →+* Qb), fun x => by simp [Qb.toComplex_conj]⟩
    rw [mul_inv_cancel_left, hv, hv] at this
    exact_mod_cast this))).norm_eq_one
  rw [map_mul, k, norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg (B.iC m)]

section
variable (h : PartB2 Δ) (M : G.Model Bl.toZ) {x g : 𝔾 B.p}

def psi (j : ZMod B.p) (x : 𝔾 B.p) : (Qp B.p)ˣ := Units.map ((ArtinGalois.Fam.Oof B c.Ep).subtype.comp M.eO.toRingHom).toMonoidHom (M.Y.ψ j x)

theorem psi_mul (j) (hx : x ∈ M.S.kF) (hg : g ∈ M.S.kF) : psi M j (x * g) = psi M (M.S.act g j) x * psi M j g := by
  rw [psi, M.Y.ψ_mul j x hx g hg, map_mul]; rfl

theorem act_eq (hx : x ∈ M.S.F) (j) : M.S.act x j = Δ.d6.c (toAbsoluteGalois _ x) + Δ.d2.ω (toAbsoluteGalois _ x) * j := by
  rw [R.Setting.act, M.fits.rot x hx, M.fits.ω, G.initialFamilyOf.2.1, G.initialFamilyOf.2.2.1]

theorem chE_eq_one_iff : chE Δ.d2 (toAbsoluteGalois _ x) = 1 ↔ x ∈ M.S.E.E := by rw [M.fits.E, Δ.base.2.2.2.2]; exact quadChar_eq_one

include h
theorem toAbsoluteGalois_mem_gal_kp (hx : x ∈ M.S.F) : toAbsoluteGalois _ x ∈ Gal Δ.d2.kp := (h.inOmega G).gal_le_gal_subfield ((M.fits.F x).1 hx)

theorem exists_conj (j) : ∃ t ∈ M.S.kF, Δ.d6.c (toAbsoluteGalois _ t) = j ∧ ∀ x ∈ M.S.kF, M.S.act x j = j →
    toAbsoluteGalois _ (t⁻¹ * x * t) ∈ Gal (Δ.d7.frakKCompositumM ⊔ Δ.d9.F) ∧ (psi M j x : Qp B.p) = (Δ.d8.ψ (toAbsoluteGalois _ (t⁻¹ * x * t))).val 0 0 := by
  obtain ⟨t, tω, r⟩ := M.S.rot_surj j
  have ht := M.S.K_le_kF (M.S.Kω_le_K tω)
  have a0 (x) : M.S.act x 0 = M.S.rot x := by simp [R.Setting.act]
  rw [← a0] at r
  refine ⟨t, ht, by simpa [act_eq M ht.1] using r, fun x hx e => ?_⟩
  have hy := mul_mem (mul_mem (inv_mem ht) hx) ht
  have y0 : M.S.act (t⁻¹ * x * t) 0 = 0 := by
    rw [M.S.act_mul (mul_mem (inv_mem ht) hx).1 ht.1, r, M.S.act_mul (inv_mem ht).1 hx.1, e, ← r, ← M.S.act_mul (inv_mem ht).1 ht.1]; simp
  have k := psi_mul M 0 ht hy
  rw [y0, show t * (t⁻¹ * x * t) = x * t by group, psi_mul M 0 hx ht, r, mul_comm, mul_right_inj] at k
  rw [k]
  generalize t⁻¹ * x * t = y at hy y0
  have yF := (M.fits.F y).1 hy.1
  have kp := toAbsoluteGalois_mem_gal_kp h M hy.1
  refine ⟨mem_sup.2 ⟨mem_sup.2 ⟨mem_sup.2 ⟨(mem_k kp).2 ((chE_eq_one_iff M).2 hy.2), Gal_anti (h.inOmega G).kkp_le_field yF⟩,
    (Δ.d6.hM _).2 ⟨kp, by simpa [act_eq M hy.1] using y0⟩⟩, Gal_anti (h.inOmega G).ge yF⟩, ?_⟩
  have v : (psi M 0 y : Qp B.p) = _ := congrArg Subtype.val (M.ψ y hy ((a0 y).symm.trans y0))
  rw [ArtinGalois.Fam.F0.psiIntegral] at v
  split_ifs at v
  · rw [← G.initialFamilyOf.1]; exact v
  · exact (Units.ne_zero _ v).elim

theorem psi_cont (j) : ContinuousOn (psi M j) M.S.kF := by
  obtain ⟨t, -, -, e⟩ := exists_conj h M j
  have le := M.S.K1_le_K.trans M.S.K_le_kF
  replace e := fun x (hx : x ∈ M.S.K1) => e x (le hx) (M.S.act_K1 hx j)
  have c1 : ContinuousOn (psi M j) M.S.K1 := Units.isEmbedding_val₀.continuousOn_iff.2 <|
    (((continuous_apply_apply 0 0).comp_continuousOn Δ.d8.hψ.1.2).comp (f := fun x => toAbsoluteGalois B.p (t⁻¹ * x * t)) (by fun_prop)
      fun x hx => (mem_sup.1 (e x hx).1).1).congr fun x hx => (e x hx).2
  intro g hg
  have n : (M.S.K1 : Set _) ∈ nhds (g⁻¹ * g) := M.S.K1.isOpen.mem_nhds (by simp)
  have l := (continuous_const_mul g⁻¹).continuousAt (x := g)
  refine ((((c1.continuousAt n).comp l).const_mul (psi M j g)).congr ?_).continuousWithinAt
  filter_upwards [l.preimage_mem_nhds n] with x (hx : g⁻¹ * x ∈ M.S.K1)
  simpa [M.S.act_K1 hx] using (psi_mul M j hg (le hx)).symm
end

theorem side_mul (hB : Bl.IsOf Δ) (g x : 𝔾 B.p) :
    Bl.side (g * x) = if chE Δ.d2 (toAbsoluteGalois _ x) * chR Δ.d2 (toAbsoluteGalois _ x) = 1 then Bl.side g else !Bl.side g := by
  have : g * x ∈ Bl.E₀ ↔ (g ∈ Bl.E₀ ↔ x ∈ Bl.E₀) := Subgroup.mul_mem_iff_of_index_two Bl.index_E₀
  rw [Bool.eq_iff_iff]
  split_ifs with k <;> rw [← hB.mem_E₀] at k <;> simp [Base.side, this, k]

theorem loc_mem_D (Bz : Z.Base B.p) (g s) : Bz.loc g s ∈ (Bz.inducedPlace g).D := (Bz.mem_D_inducedPlace g).2 ⟨s, rfl⟩

theorem side_dec (hB : Bl.IsOf Δ) (g s) :
    Bl.side (g * Bl.dec g s) = if chR Δ.d2 (Bl.toZ.loc (toAbsoluteGalois _ g) s) = 1 then Bl.side g else !Bl.side g := by
  rw [side_mul hB, toAbsoluteGalois_dec_eq_loc, (dec_split Δ.d3 (Bl.toZ.char_inducedPlace _) (loc_mem_D _ _ s)).1, one_mul]

theorem place_dec (g s) : Bl.place (g * Bl.dec g s) = Bl.place g := by
  rw [Bl.place_mul]; exact inv_mem (Bl.mem_D.2 ⟨s, rfl⟩)

theorem exists_flip (Δ : Main.Data B) (Bz : Z.Base B.p) (g) : ∃ s, chR Δ.d2 (Bz.loc g s) = -1 :=
  let ⟨_, hd, e⟩ := exists_inert Δ.d3 (Bz.char_inducedPlace g); let ⟨s, k⟩ := (Bz.mem_D_inducedPlace g).1 hd; ⟨s, k ▸ e⟩

theorem exists_emb (hB : Bl.IsOf Δ) {v} (hv : v ∈ pPlaces B.p) (t) : ∃ g, Bl.place g = v ∧ Bl.side g = t := by
  obtain ⟨g, -, rfl⟩ := Bl.exists_place hv
  obtain ⟨s, e⟩ := exists_flip Δ Bl.toZ (toAbsoluteGalois _ g)
  rcases Bool.eq_or_eq_not t (Bl.side g) with rfl | rfl
  exacts [⟨g, rfl, rfl⟩, ⟨_, place_dec g s, by simp [side_dec hB, e]⟩]

theorem exists_w (hB : Bl.IsOf Δ) (W : CharacterWeights Δ.d8 Bl.toZ) :
    ∃ w : Place B.p → ZMod B.p → Bool → ℤ, ∀ g j, w (Bl.place g) j (Bl.side g) = W.f (toAbsoluteGalois _ g) j := by
  choose! e e1 e2 using fun v => exists_emb hB (v := v)
  refine ⟨fun v j t => W.f (toAbsoluteGalois _ (e v t)) j, fun g j => ?_⟩
  replace e1 := e1 _ (Bl.place_mem g) (Bl.side g)
  replace e2 := e2 _ (Bl.place_mem g) (Bl.side g)
  obtain ⟨x, hx⟩ := mul_left_surjective g (e (Bl.place g) (Bl.side g))
  simp only [← hx, Bl.place_mul] at e1 e2 ⊢
  obtain ⟨s, rfl⟩ := (Bl.mem_D (g := g) (x := x)).1 (inv_mem_iff.1 e1)
  rw [map_mul, toAbsoluteGalois_dec_eq_loc, W.f_dec _ (Bl.toZ.char_inducedPlace _) (loc_mem_D _ _ s) (by simpa [side_dec hB] using e2)]

section
variable (h : PartB2 Δ) (M : PreModel G Bl) {W : CharacterWeights Δ.d8 Bl.toZ} (hW : ∀ g, wtOf Δ.d8.ψ (Bl.toZ.emb g) = W.w g)
  {w : Place B.p → ZMod B.p → Bool → ℤ} (hw : ∀ g j, w (Bl.place g) j (Bl.side g) = W.f (toAbsoluteGalois _ g) j)
include h hW hw

theorem generic {L : LimitField B.p} (hL : L ≤ M.S.K) {g} (hg : g ∈ Bl.E₀) (u : (Bl.fld L g)ˣ) (m : ZMod B.p → Qp B.p)
    (hm : ∀ j, m j = psi M.toMain j (Bl.dec g (art _ u)) / ∏ σ : Emb B.p (Bl.fld L g), σ u ^ w (Bl.place g) j (side σ)) :
    (∀ j, ‖B.iC (m j)‖ = 1) ∧ (‖(u : Bl.fld L g)‖ = 1 → ∀ j, m j = 1) ∧ (‖(u : Bl.fld L g)‖ ≠ 1 → Function.Injective m) := by
  have : Bl.Over L.toSubgroup := M.setting.isOver (hL.trans M.S.K_le_kF)
  have sd (s) : side (AlgHom.comp (AlgEquiv.toAlgHom s) (Bl.fld L g).val) = Bl.side (g * Bl.dec g s) := by
    rw [Bl.side_eq hg, Bl.dec_apply]; congr 1; group
  have sd' (σ : Emb B.p (Bl.fld L g)) := (congrArg side (AlgHom.ext fun x => (extend_apply σ x).symm)).trans (sd (extend σ))
  have key (j) : (‖(u : Bl.fld L g)‖ = 1 → m j = 1) ∧ ‖B.iC (m j)‖ = 1 ∧ ∀ (γ : GQ) (Γ : Qp B.p ≃+* Qp B.p), (∀ x, Γ (Bl.j x) = Bl.j (γ x)) →
      ‖Γ.symm (m j)‖ = ‖(u : Bl.fld L g)‖ ^ (-∑ σ : Emb B.p (Bl.fld L g), W.f (γ * toAbsoluteGalois _ g * Bl.toZ.loc (toAbsoluteGalois _ g) (extend σ)) j) := by
    obtain ⟨t, ht, ct, e⟩ := exists_conj h M.toMain j
    have e' (s) (hs : s ∈ (Bl.fld L g).fixingSubgroup) :=
      have k : Bl.dec g s ∈ M.S.kF := M.S.K_le_kF (hL (Bl.loc L g ⟨s, hs⟩).2)
      e _ k (M.S.act_K1 (M.S.K1_split _ (Bl.place_mem g) ⟨Bl.mem_D.2 ⟨s, rfl⟩, k.1⟩) j)
    simp only [map_mul, map_inv, toAbsoluteGalois_dec_eq_loc, ← Bl.toZ.loc_mul_left] at e'
    have f (γ s) : W.f (γ * toAbsoluteGalois _ g * Bl.toZ.loc (toAbsoluteGalois _ g) s) j = W.w (γ * (Bl.toZ.loc 1 s * (toAbsoluteGalois _ g * toAbsoluteGalois _ t))) := by
      have := Bl.toZ.loc_mul_left 1 (toAbsoluteGalois _ g) s
      rw [one_mul] at this
      simp [this, ← mul_assoc, W.w_mul _ (toAbsoluteGalois_mem_gal_kp h M.toMain ht.1), (chE_eq_one_iff M.toMain).2 ht.2, ct]
    simp only [f]
    refine satake M.isOf hW _ (fun s hs => (e' s hs).1) u ?_
    rw [hm, (e' _ (art _ u).2).2]
    refine congrArg _ (Finset.prod_congr rfl fun σ _ => ?_)
    rw [sd', ← place_dec g (extend σ), hw, map_mul, toAbsoluteGalois_dec_eq_loc]
    exact congrArg _ (by simpa only [one_mul] using f 1 (extend σ))
  refine ⟨fun j => (key j).2.1, fun hu j => (key j).1 hu, fun hu a b e => ?_⟩
  obtain ⟨s, hs⟩ := exists_flip Δ Bl.toZ (toAbsoluteGalois _ g)
  refine W.generic (Bl.toZ.char_inducedPlace (toAbsoluteGalois _ g)) (fun σ : Emb B.p (Bl.fld L g) => Bl.toZ.loc (toAbsoluteGalois _ g) (extend σ))
    (fun _ => loc_mem_D _ _ _) (o := s.toAlgHom.comp (Bl.fld L g).val) ((Int.units_eq_one_or _).resolve_left fun k => ?_) fun γ => ?_
  · have := (sd s).symm.trans (sd' _)
    rw [side_dec M.isOf, side_dec M.isOf, if_pos k, hs] at this
    simp at this
  obtain ⟨Γ, hΓ⟩ := exists_aut Bl.j (γ * (toAbsoluteGalois _ g)⁻¹).toRingEquiv
  have k (j) := (key j).2.2 (γ * (toAbsoluteGalois _ g)⁻¹) Γ hΓ
  rw [inv_mul_cancel_right] at k
  exact neg_injective (zpow_right_injective₀ (norm_pos_iff.2 u.ne_zero) hu ((k a).symm.trans (e ▸ k b)))

def seed (hM : R.Hecke M.Y) : M.setting.Seed where
  ψ := psi M.toMain
  ψ_mul j _ hg _ := psi_mul _ j hg
  cont := psi_cont h _
  fixed j x e := by
    obtain ⟨t, -, -, k⟩ := exists_conj h M.toMain j
    have hx := M.S.K_le_kF ((M.fits.K x).2 (e ▸ one_mem _))
    have : psi M.toMain j 1 = 1 := by simpa using psi_mul M.toMain j (one_mem _) (one_mem _)
    rw [← this, Units.ext_iff, (k 1 (one_mem _) (M.S.act_one j)).2, (k x hx ?_).2]
    · simp only [map_mul, e, map_one]
    · rw [act_eq _ hx.1, e, ← map_one (toAbsoluteGalois B.p), ← act_eq M.toMain (one_mem _), M.S.act_one]
  unr j v hv x hI hx := by
    obtain ⟨t, -, -, k⟩ := exists_conj h M.toMain j
    obtain ⟨m, e⟩ := k x hx (M.S.act_K1 (M.S.K1_unram v ⟨hI, hx.1⟩) j)
    obtain i | ⟨q, hq, i⟩ := R.Setting.Aux.toAbsGaloisRat_eq_one_or_mem_inertia (w := t⁻¹ • v) (by simpa using hv) (g := t⁻¹ * x * t) (by simpa [Place.mem_I_smul, mul_assoc] using hI)
    · rw [Units.ext_iff, e, i, show Δ.d8.ψ 1 = 1 by simpa using Δ.d8.hψ.1.1 1 (one_mem _) 1 (one_mem _)]; rfl
    rw [Units.ext_iff, e, Δ.d8.hψ.2.2.1 _ q.isMaximal (fun h => hq (QPlace.char_eq_of_mem Fact.out h)) _ ⟨i, (mem_sup.1 m).1⟩]; rfl
  pro_p j x hx e := by
    obtain ⟨t, -, -, k⟩ := exists_conj h M.toMain j
    rw [(k x hx e).2]; exact Δ.d8.hψ.2.1 _ (mem_sup.1 (k x hx e).1).1
  ψ_c j x hx e := (congrArg (Units.map _) (hM.ψ_c j x hx e)).trans (map_inv _ _)
  w := w
  w_smul v hv x hx j t := by
    obtain ⟨g, e, rfl⟩ := exists_emb M.isOf (v := x • v) (by simpa using hv) t
    have kp := toAbsoluteGalois_mem_gal_kp h M.toMain hx.1
    have := hw (g * x) j
    rw [map_mul, W.f_mul _ kp, ← act_eq M.toMain hx.1, ← hw] at this
    simpa [Bl.place_mul, e, side_mul M.isOf, (chE_eq_one_iff M.toMain).2 hx.2, quadChar_eq_one.2 (mem_sup.1 kp).2] using this.symm
  w_c v hv j t := by
    obtain ⟨g, e, s⟩ := exists_emb M.isOf (v := M.S.c • v) (by simpa using hv) (!t)
    have kp := toAbsoluteGalois_mem_gal_kp h M.toMain M.S.c_mem_F
    have := hw (g * M.S.c) j
    rw [map_mul, W.f_mul _ kp, ← act_eq M.toMain M.S.c_mem_F, ← hw] at this
    simpa [Bl.place_mul, e, s, side_mul M.isOf, (Int.units_eq_one_or _).resolve_left ((chE_eq_one_iff M.toMain).not.2 M.S.c_notMem_E),
      quadChar_eq_one.2 (mem_sup.1 kp).2, neg_eq_iff_eq_neg] using this.symm
  w_range v hv t := by
    obtain ⟨g, rfl, rfl⟩ := exists_emb M.isOf hv t
    simp only [hw]; exact W.range _ Δ.base.1 Δ.base.2.1 _
  opposite v hv := by
    obtain ⟨g, rfl, e⟩ := exists_emb M.isOf (v := v) (by obtain ⟨x, -, rfl⟩ := hv; simpa using M.S.E.v_mem) true
    obtain ⟨s, hs⟩ := exists_flip Δ Bl.toZ (toAbsoluteGalois _ g)
    have a := e ▸ hw g
    have b (j) : w (Bl.place g) j false = W.f (toAbsoluteGalois _ g * Bl.toZ.loc (toAbsoluteGalois _ g) s) j := by
      rw [← toAbsoluteGalois_dec_eq_loc, ← map_mul, ← hw, place_dec, side_dec M.isOf, hs, e]; rfl
    have hg : g⁻¹ ∈ M.S.E.E := M.S.E.smul_v_mem_P.1 (by rw [M.v_eq, ← Bl.place_mul, one_mul]; exact hv)
    simpa [a, b, Basic.top, Δ.base.1, Δ.base.2.1] using W.opposite ((chE_eq_one_iff M.toMain).2 (inv_mem_iff.1 hg)) (loc_mem_D _ _ s) hs
  crys L hL g hg j u hu := eq_of_div_eq_one ((generic h M hW hw hL hg u _ fun _ => rfl).2.1 hu j)
  generic L hL g hg u := have k := generic h M hW hw hL hg u _ fun _ => rfl
    ⟨_, fun _ => M.isOf.fits.ι _, k.1, fun hu => B.iC.injective.comp (k.2.2 hu)⟩
end
end Construct

theorem exists_model (h : PartB2 Δ) (hL : Linear Δ.d8) (hB : Bl.IsOf Δ) (M : G.Model Bl.toZ) (hM : R.Hecke M.Y) :
    ∃ M' : Model G Bl, M'.toMain = M := by
  obtain ⟨W, hW⟩ := exists_characterWeights h hL hB G
  obtain ⟨w, hw⟩ := exists_w hB W
  exact ⟨⟨hB.preModel h M, hM, Construct.seed h _ hW hw hM, fun _ _ => rfl⟩, rfl⟩

end ArtinSoluble.L

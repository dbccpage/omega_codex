import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AxisCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeVertices
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.LayerLemmas
namespace ArtinSoluble.L.PatchedFamilies.EulerAxis
open Main.LayerFamilies Crys.CrystallineJets
open DworkFamily.St (Gal)
open ArtinGalois.Data (LieOverSamePlace)
open PadicHodge (Qp)
open L.Construct (chE)
open R.Construct (samePl_iff quadChar_complexConjugation_eq_one_iff quadChar_eq_one)
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} (G : Main.Ground Δ c) (B : Z.Base J.p) {g h : GQ}

theorem mem_H : g ∈ grpM G ↔ g ∈ Gal G.A.M ∧ chE Δ.d2 g = 1 := by
  rw [grpM, Main.LayerFamilies.mem_sup, and_comm]
  refine and_congr_right fun m => (Main.LayerFamilies.mem_sup.trans (and_iff_left ((G.A.hM g).1 m).1)).trans ?_
  rw [Δ.base.2.2.2.2]; exact quadChar_eq_one.symm

theorem cx (hc : GQ.IsComplexConjugation h) : chE Δ.d2 h = -1 ∧ h ∈ (Gal G.A.M).normalCore := by
  refine ⟨(Int.units_eq_one_or _).resolve_left (by simp [quadChar_complexConjugation_eq_one_iff hc, Δ.d2.prime.1.ne_zero]), fun g => ?_⟩
  obtain ⟨ι, e⟩ := hc
  exact (G.A.hM _).2 (((G.A.hMt _).1 (FrobeniusInertiaGalois₂.mem_Gal.2 (G.A.real _ ⟨ι.comp (g.symm : Qb →+* Qb), fun x => by simp [e]⟩))).imp id (·.1))

theorem le_H : Gal (G.D.K ⊔ G.A.M) ≤ grpM G := fun _ h => (mem_M_iff le_rfl (Main.LayerFamilies.mem_sup.1 h).1).1 h

theorem exists_fld (F : DworkFamily.St.Fld) [NumberField F] (g) : ∃ K : PField J.p, FiniteDimensional ℚ_[J.p] K ∧ PadicHodge.localGaloisComap (B.emb g) F (B.inducedPlace g).ideal = K.fixingSubgroup := by
  have o := ((PadicHodge.trans _).op _ _ F (B.ind_inducedPlace g) inferInstance).1
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o⟩
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact o), e.symm⟩

open ArtinSoluble.P in
theorem exists_nu (sm : LieOverSamePlace G.A.Gv (B.inducedPlace g).ideal G.A.Pv) : ∃ ν k, Z.IsChar (grpM G) .univ ν ∧ Z.PadicHeckeCharacter.HasSenWeights B ν k ∧ (∀ h ∈ grpM G, k (g * h) = 2) ∧
    (∀ h, h ∉ Gal G.A.M ↔ k (g * h) = 0) ∧ ∀ x ∈ grpM G, ∀ y ∈ grpM G, G.A.xi x = G.A.xi y → ν x = ν y := by
  classical
  have o : IsOpen (grpM G : Set GQ) := Subgroup.isOpen_mono (le_H G) (FrobeniusInertiaGalois₂.isOpen_Gal _)
  have : NumberField ↥(G.D.kF ⊔ G.A.M) := { to_finiteDimensional := (InfiniteGalois.isOpen_iff_finite _).1 o }
  obtain ⟨e₁, n₁⟩ := cx G L.Construct.isComplexConjugation_conj₆
  obtain ⟨e₀, n₀⟩ := cx G G.A.hc0
  have m₀ := Subgroup.normalCore_le _ n₀
  let k (x : GQ) : ℤ := if g⁻¹ * x ∈ Gal G.A.M then chE Δ.d2 (g⁻¹ * x) else 0
  have km (x) {a} (m : a ∈ Gal G.A.M) : k (x * a) = k x * chE Δ.d2 a := by simp only [k, ← mul_assoc, mul_mem_cancel_right m, map_mul _ _ a, Units.val_mul, ite_mul, zero_mul]
  obtain ⟨μ, ch, w, -⟩ := Z.PadicHeckeCharacter.exists_alg (B := B) (k := k) (w := 0) o (fun x => (mem_H G).2 ⟨mul_mem (inv_mem (Subgroup.normalCore_le _ n₁)) (n₁ x), by simp [e₁]⟩)
    (fun x a m => by simp [km x ((mem_H G).1 m).1, ((mem_H G).1 m).2]) fun x => by
      have := km x (n₁ x⁻¹); simp [← mul_assoc, e₁] at this; simp [this]
  have cj {x} (m : x ∈ grpM G) : G.A.c0 * x * G.A.c0⁻¹ ∈ grpM G := (mem_H G).2 ⟨mul_mem (mul_mem m₀ ((mem_H G).1 m).1) (inv_mem m₀), by simp [((mem_H G).1 m).2]⟩
  obtain ⟨ℓ, add, co, an, un, w⟩ : ∃ ℓ : GQ → Qp J.p, (∀ x ∈ grpM G, ∀ y ∈ grpM G, ℓ (x * y) = ℓ x + ℓ y) ∧ ContinuousOn ℓ (grpM G) ∧ (∀ x, ℓ (G.A.c0 * x * G.A.c0⁻¹) = -ℓ x) ∧
      ℓ 1 = 0 ∧ ∀ x, P.HasWt (fun s => ℓ (B.loc x s)) 1 ((2 * k x : ℤ) : _) := by
    have ad {x y} (a : x ∈ grpM G) (b : y ∈ grpM G) : padicLogarithm (μ (x * y)) = padicLogarithm (μ x) + padicLogarithm (μ y) := by rw [ch.mul x a y b, padicLogarithm_mul₂ (Z.PadicHeckeCharacter.char_norm o ch a) (Z.PadicHeckeCharacter.char_norm o ch b)]
    have co : ContinuousOn (fun x => padicLogarithm (μ x)) (grpM G) := fun x m => (continuousAt_padicLogarithm (Z.PadicHeckeCharacter.char_norm o ch m)).comp_continuousWithinAt (ch.cont x m)
    have sq : G.A.c0 * G.A.c0 = 1 := let ⟨ι, h⟩ := G.A.hc0; AlgEquiv.ext fun x => ι.injective (by simp [h])
    refine ⟨fun x => padicLogarithm (μ x) - padicLogarithm (μ (G.A.c0 * x * G.A.c0⁻¹)), fun x a y b => ?_, co.sub (co.comp (f := (G.A.c0 * · * G.A.c0⁻¹)) (by fun_prop) fun _ => cj), fun x => ?_, by simp, fun x => ?_⟩
    · dsimp only; rw [ad a b, ← conj_mul, ad (cj a) (cj b)]; ring
    · dsimp only; rw [show G.A.c0 * (G.A.c0 * x * G.A.c0⁻¹) * G.A.c0⁻¹ = (G.A.c0 * G.A.c0) * x * (G.A.c0 * G.A.c0)⁻¹ by simp only [mul_assoc, mul_inv_rev], sq]; simp
    · simpa [km x (inv_mem m₀), e₀, B.loc_mul_left, two_mul, Pi.sub_def] using (w x).sub (w (x * G.A.c0⁻¹))
  obtain ⟨E, cE, hE⟩ := Z.PadicHeckeCharacter.exists_exp J.p
  replace ch : Z.IsChar (grpM G) .univ fun x => E (ℓ x) := ⟨cE.comp_continuousOn co, by simp [un], fun x a y b => by rw [add x a y b, E.map_add_eq_mul], by simp⟩
  replace w : Z.PadicHeckeCharacter.HasSenWeights B (fun x => E (ℓ x)) fun x => 2 * k x := Z.PadicHeckeCharacter.hasSenWeights_of_log o (fun x _ => (hE _).2) w
  refine ⟨_, _, ch, w, fun x m => ?_, fun x => by simp only [k, inv_mul_cancel_left, mul_eq_zero, two_ne_zero, false_or, ite_eq_right_iff, Units.ne_zero, imp_false], fun x a y b e => congrArg E (by_contra fun ne => ?_)⟩
  · simp only [k, inv_mul_cancel_left, (mem_H G).1 m]; rfl
  have ram (v : QPlace) (n : ¬ LieOverSamePlace G.A.Gv v.ideal G.A.Pv) (n' : ¬ LieOverSamePlace G.A.Gv v.ideal (open Pointwise in G.A.c0 • G.A.Pv)) {i} (I : i ∈ v.I) (m : i ∈ grpM G) : ℓ i = 0 := by
    rw [← (hE (ℓ i)).2]
    obtain hv | hv := ne_or_eq v.char J.p
    · exact w.padicLog_inertia_eq_zero (K := G.D.kF ⊔ G.A.M) ch hv m I
    obtain ⟨z, rfl⟩ := B.exists_inducedPlace hv
    obtain ⟨K, _, eq⟩ := exists_fld B (G.D.kF ⊔ G.A.M) z
    refine (padicLogarithm_eq_zero_iff (Z.PadicHeckeCharacter.char_norm o ch m)).2 ((at_p w ch eq).1 (fun s => mul_eq_zero_of_right _ (if_neg fun r => ?_)) i I m)
    obtain ⟨P, eP⟩ : ∃ P : QPlace, P.ideal = G.A.Pv := ⟨⟨_, G.A.hPv.1⟩, rfl⟩
    rw [← eP] at sm n n'
    obtain ⟨r, mr, e⟩ : ∃ r ∈ Gal G.A.M, r • B.inducedPlace g = B.inducedPlace z := ⟨_, inv_mem r, by
      rw [← B.inducedPlace_mul, mul_inv_cancel_left, ← one_mul (B.loc 1 s), B.inducedPlace_mul, B.inducedPlace_mul,
        MulAction.mem_stabilizer_iff.1 (inv_mem ((B.mem_D_inducedPlace 1).2 ⟨s, rfl⟩)), ← B.inducedPlace_mul, one_mul]⟩
    obtain ⟨t, mt, et⟩ := samePl_iff.1 sm
    have gv (x) (a : x ∈ Gal G.A.M) (b : chE Δ.d2 x = 1) : x * t ∈ Gal G.A.Gv := mul_mem (FrobeniusInertiaGalois₂.Gal_anti G.A.hGv.2 ((mem_H G).2 ⟨a, b⟩)) mt
    rw [← et, ← mul_smul] at e
    obtain s | s := Int.units_eq_one_or (chE Δ.d2 r)
    · exact n (samePl_iff.2 ⟨_, gv r mr s, e⟩)
    exact n' ((samePl_iff (v := G.A.c0 • P)).2 ⟨_, gv _ (mul_mem mr (inv_mem n₀ t)) (by simp [s, e₀]), by rw [← e, ← mul_smul]; congr 1; group⟩)
  obtain ⟨l, cl, nl, bd⟩ := exists_form (sub_ne_zero.2 ne) ((Subgroup.isClosed_of_isOpen _ o).isCompact.image_of_continuousOn co)
  choose! f hf using show ∀ x ∈ grpM G, ∃ z : ℤ_[J.p], z.1 = l (ℓ x) from fun x m => ⟨⟨_, bd _ ⟨x, m, rfl⟩⟩, rfl⟩
  obtain ⟨L, hL, -⟩ := G.A.isW.univ f (fun x a y b => PadicInt.ext (by rw [PadicInt.coe_add, hf x a, hf y b, hf _ (mul_mem a b), add x a y b, map_add]))
    (Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((cl.comp_continuousOn co).congr hf))
    (fun x a => PadicInt.ext (by rw [PadicInt.coe_neg, hf x a, hf _ (cj a), an, map_neg]))
    fun P hP n n' i m => PadicInt.ext (by rw [hf i m.2, ram ⟨P, hP⟩ n n' m.1 m.2, map_zero]; rfl)
  exact nl (by rw [map_sub, ← hf x a, ← hf y b, hL x a, hL y b, show G.A.a x = G.A.a y from e, sub_self])

theorem apart {i j} (d : h ∈ (B.inducedPlace g).D) (m : (G.A.t i)⁻¹ * h * G.A.t j ∈ Gal G.A.M) : i = j ∧ (G.A.t i)⁻¹ * h * G.A.t j ∈ Gal (G.D.K ⊔ G.A.M) := by
  have tF (i) := FrobeniusInertiaGalois₂.Gal_anti G.D.hFK (G.A.cos.1 i)
  have k := (Main.LayerFamilies.mem_sup.1 (G.A.spl (B.inducedPlace g).ideal ⟨(B.inducedPlace g).isMaximal, by simpa using (B.inducedPlace g).char_mem⟩
    ⟨CrystallineEulerFactor.mem_dec d, (mul_mem_cancel_left (inv_mem (tF i))).1 ((mul_mem_cancel_right (tF j)).1 ((G.A.hM _).1 m).1)⟩)).1
  have a := Main.LayerFamilies.mem_sup.2 ⟨t_mem G k i j, m⟩
  obtain ⟨s, rfl⟩ := (B.mem_D_inducedPlace g).1 d
  have b := ((CrystallineEulerFactor.split G (B.char_inducedPlace (g * G.A.t i))).ge ⟨(B.mem_D_inducedPlace _).2 ⟨s, B.loc_mul_left ..⟩, t_mem G k i i⟩).2
  exact ⟨G.A.cos.2.1 i j ((congrArg (· ∈ Gal (G.D.K ⊔ G.A.M)) (by group)).mp (mul_mem (inv_mem (SetLike.mem_coe.1 b)) a)), a⟩

variable {K : PField J.p} [FiniteDimensional ℚ_[J.p] K] (eq : PadicHodge.localGaloisComap (B.emb g) G.D.K (B.inducedPlace g).ideal = K.fixingSubgroup)
variable {G B}
include eq

theorem loc_eq (i) : PadicHodge.localGaloisComap (B.emb (g * G.A.t i)) (G.D.K ⊔ G.A.M) (B.inducedPlace (g * G.A.t i)).ideal = K.fixingSubgroup := by
  rw [← eq]; ext s
  refine (and_iff_right (LarsenPink.res_dec (B.ind_inducedPlace _) s)).trans (.trans ?_ (and_iff_right (LarsenPink.res_dec (B.ind_inducedPlace _) s)).symm)
  rw [← B.loc_eq_res, ← B.loc_eq_res]
  refine (and_congr_right_iff.1 (SetLike.ext_iff.1 (CrystallineEulerFactor.split G (B.char_inducedPlace _)) _) ((B.mem_D_inducedPlace (g * G.A.t i)).2 ⟨s, rfl⟩)).trans ?_
  rw [B.loc_mul_left]
  exact (mul_mem_cancel_right (G.A.cos.1 i)).trans (mul_mem_cancel_left (inv_mem (G.A.cos.1 i)))

theorem loc_mem (i) (s : K.fixingSubgroup) : B.loc (g * G.A.t i) s ∈ grpM G := by rw [B.loc_eq_res]; exact le_H G ((loc_eq eq i).ge s.2).2

variable (G B g K) in
def Unram (i : Fin J.p) : Prop := ∀ u : Kˣ, ‖u.1‖ = 1 → G.A.xi (B.loc (g * G.A.t i) (art K u)) = 1

theorem distinct {i j} (ui : Unram G B g K i) (uj : Unram G B g K j) {u : Kˣ} (n : ‖u.1‖ ≠ 1)
    (e : G.A.xi (B.loc (g * G.A.t i) (art K u)) = G.A.xi (B.loc (g * G.A.t j) (art K u))) : i = j := by
  obtain ⟨z, hz⟩ := B.exists_inducedPlace (v := ⟨_, G.A.hPv.1⟩) (QPlace.char_eq_of_mem J.fp.out (by simpa using G.A.hPv.2.ge G.D.hvv))
  obtain ⟨ν, k, ch, w, k2, k0, fa⟩ := exists_nu G B (g := z) (by rw [hz]; rfl)
  obtain ⟨γ, hγ⟩ : ∃ γ, ∀ s j, γ * (B.loc 1 s * (g * G.A.t j)) = z * ((G.A.t i)⁻¹ * B.loc g s * G.A.t j) :=
    ⟨z * (G.A.t i)⁻¹ * g⁻¹, fun s j => by rw [← one_mul g, B.loc_mul_left]; group⟩
  obtain ⟨Γ, hΓ⟩ := L.Construct.exists_aut (B.emb 1) γ.toRingEquiv
  have key {j} (uj : Unram G B g K j) := ((at_p w (Z.PadicHeckeCharacter.char_res ch (le_H G)) (loc_eq eq j)).2 fun u n =>
    (fa _ (loc_mem eq j _) 1 (one_mem _) ((uj u n).trans xi_one.symm)).trans ch.one).2 γ Γ hΓ u
  have a := key ui
  rw [fa _ (loc_mem eq i _) _ (loc_mem eq j _) e] at a
  have := zpow_right_injective₀ (norm_pos_iff.2 u.ne_zero) n (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one a) (a.trans (key uj).symm))
  simp only [hγ] at this
  have ap (s j) := apart G B (i := i) (j := j) ((B.mem_D_inducedPlace g).2 ⟨s, rfl⟩)
  by_contra ne
  refine (Finset.sum_pos' (fun σ _ => ?_) ⟨K.val, Finset.mem_univ _, ?_⟩).ne' (this.trans (Fintype.sum_eq_zero _ fun σ => (k0 _).1 fun m => ne (ap _ _ m).1))
  · exact (em _).elim (fun m => zero_le_two.trans (k2 _ (le_H G (ap (L.Construct.extend σ) i m).2)).ge) fun m => ((k0 _).1 m).ge
  rw [← B.loc_mul_left, k2 _ (loc_mem eq i ⟨_, L.Construct.extend_apply K.val⟩)]; exact two_pos

theorem ramified (hi : G.D.LiesAbovePlaceSet₂ G.D.P (pl G.D.K (B.inducedPlace g))) : ∃ i, ¬ Unram G B g K i := by
  obtain ⟨f, mf, sm⟩ : ∃ f ∈ Gal G.D.F, LieOverSamePlace G.A.Gv (B.inducedPlace (g * f)).ideal G.A.Pv := by
    obtain ⟨u, hu, Q, hQ, a, b⟩ := hi
    obtain ⟨P, l, vv⟩ := Main.LayerFamilies.LayerGroundFields.of_mem_P hu
    obtain ⟨R, hR, s, sm, -⟩ := G.A.small P vv
    obtain ⟨x, mx, ex⟩ := (samePl_iff (A := G.D.K) (w := ⟨Q, hQ⟩) (v := B.inducedPlace g)).1 a
    obtain ⟨y, my, ey⟩ := (samePl_iff (A := G.D.F) (w := ⟨P, l.1⟩) (v := ⟨Q, hQ⟩)).1 (l.2.trans b.symm)
    obtain ⟨z, mz, ez⟩ := (samePl_iff (A := G.D.kF) (w := ⟨R, hR⟩) (v := ⟨P, l.1⟩)).1 s.symm
    exact ⟨(z * y * x)⁻¹, inv_mem (mul_mem (mul_mem (FrobeniusInertiaGalois₂.Gal_anti le_sup_right mz) my) (FrobeniusInertiaGalois₂.Gal_anti G.D.hFK mx)), by rwa [B.inducedPlace_mul, inv_inv, mul_smul, mul_smul, ex, ey, ez]⟩
  obtain ⟨x, mx, cc, -⟩ := G.A.onto (G.A.cc f) 1 (.inl rfl)
  obtain ⟨i, mi⟩ := G.A.cos.2.2 x mx
  have fx : f⁻¹ * x ∈ Gal G.D.F := mul_mem (inv_mem mf) (FrobeniusInertiaGalois₂.Gal_anti G.D.hFK mx)
  have m := (G.A.hM _).2 ⟨fx, by rcases G.A.ωpm f with e | e <;> simpa [cc, e] using G.A.cocyc f mf _ fx⟩
  obtain ⟨ν, k, ch, w, -, k0, fa⟩ := exists_nu G B sm
  refine ⟨i, fun ui => (k0 _).2 (.trans (congrArg k ?_) (((at_p w (Z.PadicHeckeCharacter.char_res ch (le_H G)) (loc_eq eq i)).2 fun u n =>
    (fa _ (loc_mem eq i _) 1 (one_mem _) ((ui u n).trans xi_one.symm)).trans ch.one).1 K.val))
    (mul_mem (mul_mem m (inv_mem (Main.LayerFamilies.mem_sup.1 mi).2)) ((mem_H G).1 (loc_mem eq i ⟨_, L.Construct.extend_apply K.val⟩)).1)⟩
  rw [← one_mul (g * G.A.t i), B.loc_mul_left]; group

end ArtinSoluble.L.PatchedFamilies.EulerAxis

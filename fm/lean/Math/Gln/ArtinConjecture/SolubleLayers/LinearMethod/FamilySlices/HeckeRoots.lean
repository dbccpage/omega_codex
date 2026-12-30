import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Polarised
namespace ArtinSoluble.L.Cut
open Polynomial Filter ArtinGalois.Fam Main.LayerFamilies
open DworkFamily.St (Gal)
open scoped Pointwise
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J}

theorem exp_symm {b i j : ℕ} (h : i + j = 2 * b + 1) :
    ((i * (i - 1) / 2 : ℕ) : ℤ) - (i * b : ℕ) = ((j * (j - 1) / 2 : ℕ) : ℤ) - (j * b : ℕ) := by
  have k (i : ℕ) : 2 * ((i * (i - 1) / 2 : ℕ) : ℤ) = i * (i - 1) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, Nat.two_mul_div_two_of_even i.even_mul_pred_self]; cases i <;> simp
  zify at h
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [mul_sub, mul_sub, k, k]; push_cast; linear_combination (i - j : ℤ) * h

theorem mk_mul {n} (a b : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra.mk D c (a * b) = AbstractLevelHeckeAlgebra.mk D c a * AbstractLevelHeckeAlgebra.mk D c b := rfl

theorem coeff_heckePolynomial₂ (w) {i n} (hi : i ≤ J.p) (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)) : ((LimitHeckePolynomial₂ D c w).coeff i).at n =
    (-1) ^ i * ringZPow (Ideal.absNorm (w n).asIdeal : AbstractLevelHeckeAlgebra D c n) ((i * (i - 1) / 2 : ℕ) - (i * J.b : ℕ)) * AbstractLevelHeckeAlgebra.mk D c (HeckeGenerator n (w n) i) := by
  have k {R : Type} [CommRing R] (a : ℕ → R) : (∑ j ∈ Finset.range (D.N + 1), monomial j (a j)).coeff i = a i := by
    simp [coeff_monomial, hi]
  rw [LimitHeckePolynomial₂, k]
  refine (dif_pos h).trans ((k _).trans (congrArg _ ?_))
  rw [ArtinGalois.Fam.T, HeckeGenerator, dif_pos h]; split_ifs <;> rfl

theorem act_heckeOperator {g : GQ} (hg : g ∉ Gal J.E) {n w i} (hi : i ≤ J.p) (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (h' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (mvF g w)) :
    AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (HeckeGenerator n w i)) = AbstractLevelHeckeAlgebra.mk D c (HeckeGenerator n (mvF g w) (J.p - i)) * AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator n (mvF g w)) := by
  rw [← mk_mul, HeckeGenerator, dif_pos h]
  cases i with
  | zero =>
    rw [dif_neg (by simp), if_pos rfl, map_one, HeckeGenerator, InverseCentralHeckeGenerator, dif_pos h', dif_pos h', dif_pos ⟨J.fp.1.pos, le_rfl⟩]
    refine Eq.symm ((Ideal.Quotient.eq (I := heckeRelationIdeal D c n)).2 ?_)
    exact Ideal.subset_span ⟨⟨_, h'⟩, rfl⟩
  | succ i => rw [dif_pos ⟨i.succ_pos, hi⟩, galoisActionFreeHeckeAlgebra, MvPolynomial.aeval_X]; exact congrArg _ (if_neg hg)

theorem dual_heckePolynomial {R : Type} [CommRing R] (π : bT D c →+* R) (ae : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter, t.at n = 0) → π t = 0) {g : GQ} (hg : g ∉ Gal J.E)
    (inv : ∀ t t', ActRel g t t' → π t' = π t) {w w'} (o : Off D w) (o' : Off D w') (mv : ∀ n, mvF g (w n) = w' n)
    (nm : ∀ n, Ideal.absNorm (w' n).asIdeal = Ideal.absNorm (w n).asIdeal) :
    letI H := (LimitHeckePolynomial₂ D c w).map π
    H.coeff 0 = 1 ∧ H.natDegree ≤ J.p ∧ H.reflect J.p = C (H.coeff J.p) * (LimitHeckePolynomial₂ D c w').map π := by
  obtain ⟨f, hf⟩ : ∃ f : (∀ n, AbstractLevelHeckeAlgebra D c n) →+* R, ∀ t, π t = f t.at := ⟨π, fun _ => rfl⟩
  have cg {s t} (h : ∀ᶠ n in NatHyperfilter, s n = t n) : f s = f t := sub_eq_zero.1 <| (f.map_sub s t).symm.trans <|
    (hf (s - t : ∀ n, AbstractLevelHeckeAlgebra D c n)).symm.trans (ae _ (h.mono fun _ => sub_eq_zero.2))
  let t (w : ℕ → RamanujanSelberg.Pl D.K) i := f fun n => AbstractLevelHeckeAlgebra.mk D c (HeckeGenerator n (w n) i)
  have co {w} (o : Off D w) {i} (hi : i ≤ J.p) : ((LimitHeckePolynomial₂ D c w).map π).coeff i =
      (-1) ^ i * f (fun n => ringZPow (Ideal.absNorm (w n).asIdeal) ((i * (i - 1) / 2 : ℕ) - (i * J.b : ℕ))) * t w i := by
    rw [coeff_map, hf, ← f.map_one, ← f.map_neg, ← f.map_pow, ← f.map_mul, ← f.map_mul]
    exact cg (Eventually.mono o fun n => coeff_heckePolynomial₂ w hi)
  have t0 {w} (o : Off D w) : t w 0 = 1 := (cg (Eventually.mono o fun n h => by rw [HeckeGenerator, dif_pos h]; rfl)).trans f.map_one
  have q0 : f (fun n => ringZPow (Ideal.absNorm (w n).asIdeal) ((0 * (0 - 1) / 2 : ℕ) - (0 * J.b : ℕ))) = 1 :=
    (cg (.of_forall fun n => by simp [ringZPow])).trans f.map_one
  have ac {i} (hi : i ≤ J.p) : t w i = t w' (J.p - i) * f fun n => AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator n (w' n)) := by
    have := inv (fun n => AbstractLevelHeckeAlgebra.mk D c (HeckeGenerator n (w n) i)) (fun n => AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g (HeckeGenerator n (w n) i))) fun n => ⟨_, rfl, rfl⟩
    refine ((hf _).symm.trans (this.symm.trans (hf _))).trans ((cg ?_).trans (f.map_mul ..))
    filter_upwards [o, o'] with n a b
    rw [Pi.mul_apply]; rw [← mv] at b ⊢; exact act_heckeOperator hg hi a b
  have dg (w) : ((LimitHeckePolynomial₂ D c w).map π).natDegree ≤ J.p := natDegree_map_le.trans <|
    natDegree_sum_le_of_forall_le _ _ fun i h => (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.1 h)
  refine ⟨by rw [co o (Nat.zero_le _), t0 o, q0]; simp, dg w, Polynomial.ext fun i => ?_⟩
  rw [coeff_reflect, coeff_C_mul]
  obtain h | h := lt_or_ge J.p i
  · rw [revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt ((dg w).trans_lt h), coeff_eq_zero_of_natDegree_lt ((dg w').trans_lt h), mul_zero]
  have s : (-1 : R) ^ (J.p - i) = (-1) ^ J.p * (-1) ^ i := by rw [← pow_sub_mul_pow _ h, mul_assoc, ← mul_pow]; simp
  rw [revAt_le h, co o (Nat.sub_le ..), co o le_rfl, co o' h, exp_symm (i := J.p) (j := 0) J.hp, q0, exp_symm ((Nat.sub_add_cancel h).trans J.hp),
    ac le_rfl, ac (Nat.sub_le ..), Nat.sub_self, t0 o', Nat.sub_sub_self h, s]
  simp only [nm]; ring

theorem dual_HT (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) {𝔊 : Loci D c} {φ} (𝓕 : FamilyThroughAnchor 𝔊 φ) {g : GQ} (gF : g ∈ Gal D.F) (gE : g ∉ Gal J.E) {v : ℕ → QPlace}
    (o : Off D fun n => pl _ (v n)) (o' : Off D fun n => pl _ (g • v n)) :
    letI H := 𝓕.FamilyHeckePolynomial fun n => pl _ (v n)
    H.coeff 0 = 1 ∧ H.natDegree ≤ J.p ∧ H.reflect J.p = C (H.coeff J.p) * 𝓕.FamilyHeckePolynomial fun n => pl _ (g • v n) := by
  obtain ⟨H, C, rfl, h, -⟩ := hF.up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨⟨-, -, -, inv, -⟩, -, -, -, -, -, -, -, -, -, -, ae, -⟩ := (hM.fake J D c H C 𝓕.can h).2 φ 𝓕
  have nr {g h : GQ} (gF : g ∈ Gal D.F) (k : h ∈ D.K.fixingSubgroup) : g * h * g⁻¹ ∈ D.K.fixingSubgroup := fun x =>
    (congrArg g (k ⟨_, 𝓕.ok.2 _ (inv_mem gF) x x.2⟩)).trans (g.apply_symm_apply x)
  refine dual_heckePolynomial 𝓕.πT (fun t h => (congrArg (algebraMap _ 𝓕.TT) (ae t h)).trans (RingHom.map_zero _)) gE
    (fun t t' h => congrArg (algebraMap _ 𝓕.TT) (inv g ⟨gF, 𝓕.ok.2 g gF⟩ t t' h)) o o' (fun n => ?_) fun n => ?_
  · obtain ⟨P, m, a, b⟩ : MapsPlaceTo₅ D g (pl _ (v n)) (mvF g (pl _ (v n))) := Classical.epsilon_spec ⟨pl _ (g • v n), (v n).ideal, (v n).isMaximal, rfl, rfl⟩
    obtain ⟨h, k, e⟩ := Pol.place_eq_iff_exists_smul₂.1 (show pl D.K ⟨P, m⟩ = pl _ (v n) from IsDedekindDomain.HeightOneSpectrum.ext a)
    exact (show _ = pl D.K (g • ⟨P, m⟩) from IsDedekindDomain.HeightOneSpectrum.ext b.symm).trans
      (Pol.place_eq_iff_exists_smul₂.2 ⟨_, nr gF k, by rw [← e]; simp [mul_smul]⟩)
  · rw [absNorm_place, absNorm_place, Z.resDeg_conj fun h => ⟨fun k => by simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using nr (inv_mem gF) k, nr gF⟩,
      QPlace.char_smul]

variable {Δ : Main.Data J} {G : Main.Ground Δ c} {Bz : Z.Base J.p} (M : G.Model Bz)

theorem H_seq {g : 𝔾 J.p} {v} (h : g • Place.ofSeq J.p v ∉ M.S.pR) : (Off G.D fun n => pl _ (toAbsoluteGalois J.p g • v n)) ∧
    (M.Y.H (g • Place.ofSeq J.p v)).map M.e.toRingHom = G.fam.FamilyHeckePolynomial fun n => pl _ (toAbsoluteGalois J.p g • v n) := by
  obtain ⟨k, hk, e⟩ : ∃ k ∈ M.S.K, g • Place.ofSeq J.p v = k • Place.ofSeq J.p fun n => toAbsoluteGalois J.p g • v n :=
    ⟨g * (ofAbsGaloisRat _ (toAbsoluteGalois _ g))⁻¹, M.S.K_fixed _ (by simp), by rw [← Place.ofSeq_smul, ← mul_smul]; exact congrArg (· • _) (inv_mul_cancel_right ..).symm⟩
  rw [e] at h ⊢
  replace h := mt (M.S.isGoodModulus_basePlaces.stable k hk _) h
  rw [M.H_smul _ k hk]
  exact ⟨(M.fake.level _ _ fun _ => rfl).1.1 (M.level ▸ h), M.H _ _ h fun _ => ⟨QPlace.isMaximal _, rfl⟩⟩

theorem dual_H (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) (w) (h : w ∉ M.S.pR) :
    (M.Y.H w).coeff 0 = 1 ∧ (M.Y.H w).natDegree ≤ J.p ∧ (M.Y.H w).reflect J.p = C ((M.Y.H w).coeff J.p) * M.Y.H (M.S.c • w) := by
  have h' : M.S.c • w ∉ M.S.pR := fun m => h (inv_smul_smul M.S.c w ▸
    ((isLevel_pPlaces M.S.F.toSubgroup).union M.S.R_primeSet).stable _ (M.S.F.toSubgroup.inv_mem M.S.c_mem_F) _ m)
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨o, e⟩ := H_seq M h
  rw [← mul_smul] at h'
  obtain ⟨o', e'⟩ := H_seq M h'
  simp only [_root_.map_mul, mul_smul] at o' e'
  have k := dual_HT hF hM G.fam ((M.fits.F _).1 M.S.c_mem_F) (mt (M.fits.E _).2 M.S.c_notMem_E) o o'
  have i : Function.Injective M.e.toRingHom := M.e.injective
  rwa [← e, ← e', coeff_map, coeff_map, map_eq_one_iff _ i, natDegree_map_eq_of_injective i, reflect_map, ← map_C, ← Polynomial.map_mul,
    (Polynomial.map_injective _ i).eq_iff] at k

theorem blk_zero (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) {w Φ P Q} (h : G.fam.IsBlk w Φ P Q) {ar ε r} (L : LocalCorrespondence.IsLocalLanglandsData ar ε r) : P.coeff 0 = 1 ∧ Q.coeff 0 = 1 := by
  have one {s : Finset (Fin J.p)} {a : ℕ → _ → PadicAlgCl J.p} {P : G.fam.TT[X]} {x} (h : PolynomialTendsto (fun n => ∏ j ∈ s, (1 - C (a n j) * X)) (P.map x)) :
      x (P.coeff 0 - 1) = 0 := by
    rw [x.map_sub, x.map_one, sub_eq_zero, ← coeff_map]
    exact tendsto_nhds_unique (h 0) (by simp [coeff_zero_prod])
  constructor <;> refine by_contra fun n => ?_
  all_goals
    obtain ⟨χ, x, Fs, ap, n⟩ := (points G hF hM).1 _ (sub_ne_zero.2 n)
    obtain ⟨ex, k⟩ := h.2.2.2.2 χ x Fs ap ar ε r L
    obtain ⟨U, hU⟩ := Filter.skolem.1 ex
  exacts [n (one (k U hU).1), n (one (k U hU).2.1)]

end ArtinSoluble.L.Cut

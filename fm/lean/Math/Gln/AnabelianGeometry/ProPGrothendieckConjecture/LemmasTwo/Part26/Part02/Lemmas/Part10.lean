import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.W Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.B (discComap)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt NormsSupportedOn mem_level_iff_pow_dvd isOpen_level_of_continuous)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.V (exists_eq_smul_principalUnit)
variable {p : ℕ} [hp : Fact p.Prime]
theorem bg_comp_of_surjOn {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {r : P →* Q} (c : Continuous r) {I I'} {τ : Q →* Multiplicative ℤ_[p]} (h : ∀ q ∈ I', ∃ d ∈ I, r d = q) (g : NormsSupportedOn I' τ) : NormsSupportedOn I (τ.comp r) := by
  obtain ⟨a, t, t1, t2, g⟩ := g
  obtain ⟨t, t3, rfl⟩ := h t t1
  refine ⟨a.comp c, t, t3, t2, fun k => ?_⟩
  obtain ⟨l, y, z, l1, y1, z1, n⟩ := g k
  obtain ⟨y, y2, rfl⟩ := h y y1.1
  have e (i) : r (t ^ i.1 * y * (t ^ i.1)⁻¹) = z i := by simp [z1]
  refine ⟨l.comp ((r.comp (Subgroup.subtype _)).codRestrict _ fun d => d.2), y, fun i => ⟨_, show r _ ∈ LevelSubgroupAt τ k from e i ▸ (z i).2⟩, l1.comp ((c.comp continuous_subtype_val).subtype_mk _), ⟨y2, y1.2⟩, fun _ => rfl, ?_⟩
  convert n using 4 with i
  exact congrArg l (Subtype.ext (e i))
theorem eventually_lt_pow_mul_pow_nhdsLT_one (i j : ℕ) {a σ : ℝ} (o : σ < a ^ j) : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), σ < (ρ ^ i * a) ^ j :=
  eventually_nhdsWithin_of_eventually_nhds (((((continuous_pow i).mul continuous_const).pow j).tendsto' 1 _ (by simp)).eventually_const_lt o)
variable {X : Fr p} {ζ : ℕ → Qb p} {v : AbsoluteValue X.T.KK ℝ} {D : Derivation (Qb p) X.T.KK X.T.KK} {W : ResidueDisc₂ X.T.KK} {s : X.T.KK}
theorem LayerProPTower.exists_descended_tower (st : ST) {U : OpenSubgroup X.P} (b : LayerProPTower X U.toSubgroup) {τ t e} (h : T1.H.IsNormCompatibleClasses τ t e) (c : Continuous τ) (l : Lw b.Y) (k : l.K = ⊥) (lk : ∀ k d, d ∈ LevelSubgroupAt τ k ↔ b.r d ∈ B.CharacterLevelSubgroup₂ l.τ k) :
    ∃ E w, l.IsNormCompatibleCuspidalFamily ⊤ (b.r t) E w ∧ ∀ d, E 0 (b.r d) = e 0 d := by
  have : ∀ k, ∃ E, A.P.OrdinarySubgroupMapCondition (B.CharacterLevelSubgroup₂ l.τ k) E ∧ ∀ d ∈ LevelSubgroupAt τ k, E (b.r d) = e k d := fun k => by
    obtain ⟨f, f1, f2⟩ := exists_continuous_monoidHom_of_additive (h.2 k).1 (h.2 k).2.1
    obtain ⟨g, g1, g2⟩ := b.exists_descended_padicInt_character st (isOpen_level_of_continuous c) (lk k) f f1
    obtain ⟨E, e1, e2⟩ := exists_continuousOn_additive_extension g g1
    exact ⟨E, e2, fun d m => (e1 ⟨_, (lk k d).1 m⟩).symm.trans ((congrArg toAdd (g2 ⟨d, m⟩ _ rfl)).trans (f2 _))⟩
  choose E e1 e2 using this
  have gl : ∀ {H} {E : b.Y.Q → ℤ_[p]}, A.P.OrdinarySubgroupMapCondition H E → B.IsClassKillingSubgroup l.K H E := fun {H E} a => k ▸ ⟨bot_le, a, fun d o => by simpa [show d = 1 from o] using a.2 1 H.one_mem 1 H.one_mem⟩
  have nl (k) (g d) (m : d ∈ LevelSubgroupAt τ k) : g⁻¹ * d * g ∈ LevelSubgroupAt τ k := mem_level_iff_pow_dvd.2 (by simpa using mem_level_iff_pow_dvd.1 m)
  have n2 (k) : ∀ q ∈ B.CharacterLevelSubgroup₂ l.τ k, (b.r t)⁻¹ * q * b.r t ∈ B.CharacterLevelSubgroup₂ l.τ k := b.ok.2.1.forall.2 fun d m => by simpa using (lk k _).1 (nl k t d ((lk k d).2 m))
  refine ⟨E, fun k d => E k ((b.r t)⁻¹ * d * b.r t) - E k d, fun k => ⟨gl (by simpa using e1 k), gl ⟨((e1 k).1.comp (by fun_prop) (n2 k)).sub (e1 k).1, fun x m y n => ?_⟩, b.ok.2.1.forall.2 fun d _ => ⟨fun _ => by simp, fun m => ?_⟩⟩,
    fun d => e2 0 d (mem_level_iff_pow_dvd.2 (by simp))⟩
  · beta_reduce
    rw [(e1 k).2 x m y n, sub_add_sub_comm, ← (e1 k).2 _ (n2 k x m) _ (n2 k y n)]
    congr 2; group
  rw [← lk] at m
  rw [e2 k d (mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_level_iff_pow_dvd.1 m))), (h.2 k).2.2 d m]
  exact Finset.sum_congr rfl fun i _ => by rw [← e2 _ _ (nl _ _ d m)]; simp
theorem exists_curve_classes_leafData_on_circles (st : ST) (e2 : E2) {c : MulAut X.P} (kn : ∀ d, c d * d⁻¹ ∈ ProPQuotientKernel p ⊤) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (nv : H.NormalizedValueCondition p v) (hD : ∀ a ∈ fx (Qb p) X.T.af ⊤, D a ∈ fx (Qb p) X.T.af ⊤)
    (sm : IsSmoothWithCoordinate v D (fx _ X.T.af ⊤) s) (dk : IsDiscParameter₂ v D (fx _ X.T.af ⊤) W s) (ds : D s = 1) {τ : X.P →* Multiplicative ℤ_[p]} {t} {m : Fin 3 → X.T.KK} {n : ℕ} (n0 : n ≠ 0) (hm : ∀ i, m i ∈ fx (Qb p) X.T.af ⊤ ∧ v (m i) ≤ 1 ∧ ClassWithFormAndTowers₂ X v D ζ τ t (m i) 1)
    (lτ : ClassHasFormWithBound X v D ζ ⊤ (toAdd ∘ τ) (m 0) 1) (u0 : W.valuation (m 0) = 1) (u1 : W.valuation (m 1 / s ^ n) = 1) (u2 : W.valuation (D (m 2 / m 0)) = 1) : ∃ κ l : Qb p, ‖κ‖ = 1 ∧ ‖l‖ = 1 ∧
      (∀ k, ∃ y, Km X.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ ∀ ρ w, 0 < ρ → ρ < 1 → crC p W s ρ w → w (y ^ p ^ k - 1 - κ • s) < ρ) ∧
      (∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ (ϖ : Qb p) w, ‖ϖ‖ = ρ → crC p W s ρ w → ∀ I : Subgroup X.P, I = X.TowerInertiaSet w → NormsSupportedOn I τ ∧ ∃ t ∈ I, ClassWithFormAndTowers₂ X w D ζ τ t (l • s ^ n) (ρ ^ n)) ∧
      ∀ k ≥ 2, ∀ J, J ≡ 1 [MOD p - 1] → (p : ℝ)⁻¹ < ‖ζ k - 1‖ ^ (J * (8 * p)) → ∃ (f : LevelSubgroupAt τ k →* Multiplicative ℤ_[p]) (μ : Qb p), (∀ d d', d'.1 = c d.1 → f d' = f d) ∧ ‖μ‖ = ‖ζ k - 1‖ ^ J ∧
        ∀ (ϖ : Qb p) w, ϖ ≠ 0 → ‖ϖ‖ < 1 → crC p W s ‖ϖ‖ w → IsLeadApproximation X.T w D ζ f (algebraMap _ _ μ) ‖μ‖ := by
  obtain ⟨b⟩ := (st p X ⊤).1
  obtain ⟨D', s, hD', rfl, ⟨na, vc⟩, sm, dk, dx, ad⟩ := b.orderComparison_ad z nv hD sm dk ds
  choose m' mL em using fun i => LayerProPTower.exists_mem_fx_iota_eq (b := b) (O' := ⊤) (O := ⊤) (fun d _ => d.2) (hm i).1
  obtain rfl : m = fun i => b.ι (m' i) := (funext em).symm
  have uu : ∀ {a}, W.valuation (b.ι a) = 1 → (discComap b.ι W).valuation a = 1 := fun o => (Valuation.isEquiv_iff_val_eq_one.1 (CurveTowers.T.B.b1_eq _ _)).2 o
  replace u0 := uu u0
  replace u1 := uu (by rwa [← map_pow, ← map_div₀] at u1)
  replace u2 := uu (by rwa [← map_div₀, ← hD'] at u2)
  have dn : ∀ {e : (⊤ : Subgroup X.P) →* Multiplicative ℤ_[p]} {ξ}, IsLeadApproximation X.T v D ζ e (b.ι ξ) 1 → ∃ e' : (⊤ : OpenSubgroup b.Y.Q).toSubgroup →* Multiplicative ℤ_[p], (∀ d, e' ⟨b.r d, trivial⟩ = e d) ∧ IsLeadApproximation b.T (b.curveCondition v) D' ζ e' ξ 1 := fun {e ξ} l =>
    let ⟨e', a, u⟩ := b.exists_descended_padicInt_character st (O := ⊤) (O' := ⊤) isOpen_univ (fun _ => .rfl) (e.comp (Subgroup.subtype _)) (l.1.comp continuous_subtype_val)
    ⟨e', fun d => u ⟨d, trivial⟩ _ rfl, LayerProPTower.ld_descend_crv hD' (fun d => ⟨trivial, trivial, u ⟨d, trivial⟩ _ rfl⟩) a l⟩
  obtain ⟨e, e1, lτ⟩ := lτ
  obtain rfl : e = τ.comp (⊤ : Subgroup _).subtype := MonoidHom.ext e1
  obtain ⟨τ', hτ, lτ'⟩ := dn lτ
  let L : Lw b.Y := ⟨⊤, ⊥, τ', 0, 0, ⟨bot_le, lτ'.1, fun d o => by rw [show d = 1 from Subtype.ext o, map_one]⟩, isClosed_singleton, by rw [Subgroup.bot_subgroupOf]; infer_instance⟩
  have lk : ∀ k d, d ∈ LevelSubgroupAt (τ.comp (⊤ : Subgroup _).subtype) k ↔ b.r d ∈ B.CharacterLevelSubgroup₂ L.τ k := fun k d => by rw [mem_level_iff_pow_dvd, ← hτ, B.mem_Lk_iff]; exact ⟨fun o => ⟨trivial, o⟩, fun o => o.2⟩
  choose e nc g g1 g2 using fun i => show ∃ e, _ ∧ ∃ g, _ from (hm i).2.2
  choose g' g3 g4 using fun i => dn (g2 i)
  have tw (i) : ∀ d : L.U.toSubgroup, L.τ d = ofAdd 1 → d.1 ∈ (⊤ : OpenSubgroup b.Y.Q) → ∃ E w, L.IsNormCompatibleCuspidalFamily (⊤ : OpenSubgroup b.Y.Q) d E w ∧ ∀ c, (g' i c).toAdd = E 0 c := fun ⟨q, _⟩ o _ => by
    obtain ⟨d, rfl⟩ := b.ok.2.1 q
    obtain ⟨E, w, a, u⟩ := b.exists_descended_tower st (nc_of_other_generator (nc i) ((hτ d).symm.trans o)) lτ.1 L rfl lk
    exact ⟨E, w, a, fun ⟨q, _⟩ => by obtain ⟨d, rfl⟩ := b.ok.2.1 q; exact (congrArg toAdd (g3 i d)).trans ((g1 i d).trans (u d).symm)⟩
  have tb : V.ClassHasNonvanishingForm b.T (b.curveCondition v) D' ζ (discComap b.ι W) s L (m' 0) := ⟨rfl, rfl, mL 0, lτ', by rwa [dx, div_one]⟩
  have s0 : s ≠ 0 := fun o => sm.2.2.2.1 (by rw [o, map_zero])
  obtain ⟨κ₀, κ2, a, gL, gW, eg⟩ := exists_eq_smul_principalUnit vc dk (mL 0) u0
  obtain ⟨sj, κ, κ1, ro⟩ := generalDiscSecondLemma_of_lu K.lu_holds₂ p _ _ _ D' ζ ⊤ s na vc z sm _ dk τ' _ (by rw [dx, map_one]) (fun V o d _ i => (b.ok.2.2.2.2.2.1.2 ⟨V, fun c => o.1.2 _ (isAlgebraic_algebraMap c), o.1.1⟩ d fun y => (i y).symm) ▸ one_mem _) lτ'
    (by rw [eg, abv_smul_eq_norm_mul vc, κ2, (val_eq_one_and_mem_of_valuation_sub_one_lt dk.1 gW).1, mul_one]) ⟨κ₀, a, gL, gW, by simp [dx, κ2, eg]⟩
  obtain ⟨l, l1, h, hL, hW, eh⟩ := exists_eq_smul_principalUnit vc dk (div_mem (mL 1) (pow_mem sm.1.1 n)) u1
  rw [div_eq_iff (pow_ne_zero _ s0)] at eh
  let r : X.P →* b.Y.Q := b.r.comp (Subgroup.topEquiv (G := X.P)).symm.toMonoidHom
  have cr : Continuous r := b.ok.1.comp (continuous_id.subtype_mk _)
  refine ⟨κ, l, κ1, l1, fun k => (ro k).elim fun y o => ⟨_, LayerProPTower.km_iota (b := b) (e' := τ') (fun d => ⟨trivial, trivial, hτ d⟩) o.1, fun ρ w r0 r1 ck => by simpa [b.inducedAbsoluteValue_apply] using o.2 ρ _ r0 r1 (b.orderComparison_ck ck)⟩, ?_, fun k k2 J j1 j2 => ?_⟩
  swap
  · obtain ⟨d, hd⟩ := sj (ofAdd 1)
    obtain ⟨E, w', n1, hE⟩ := tw 2 d hd trivial
    obtain ⟨f, ξ, -, f1, f2, f3⟩ := ad _ e2 L _ _ tb ⟨fun _ _ => trivial, mL 2, (hm 2).2.1, _, g4 2, tw 2⟩ u2 k k2 J d E w' j1 j2 hd n1 ⟨_, hE, g4 2⟩
    obtain ⟨μ, μ1, mx⟩ := ad _ (CurveTowers.X.circleAuxiliaryStatement_of₂ (form_statement_of_smooth_layers K.lu_holds₂)) L _ _ f ξ _ tb f1 f3
    refine ⟨f.comp ((r.comp (Subgroup.subtype _)).codRestrict _ fun d => (lk k ⟨d, trivial⟩).1 d.2), μ, fun d d' o => congrArg f (Subtype.ext (show r d' = r d from mul_inv_eq_one.1 ?_)), μ1.trans f2,
      fun ϖ w ϖ0 ϖ1 ck => b.ι.commutes μ ▸ LayerProPTower.ld_iota_of_ld_crv hD' z (fun d o => ⟨(lk k d).2 o, rfl⟩) (f1.1.comp ((cr.comp continuous_subtype_val).subtype_mk _)) (mx ϖ _ ϖ0 ϖ1 (b.orderComparison_ck ck))⟩
    rw [← map_inv, ← map_mul, o]
    exact ((b.mem_proPQuotientKernel_iff_map_eq_one _).1 (kn d)).2
  have ri := ad _ (passageToBoundary_of_generalDiscFirstLemma K.lu_holds₂ (x_c1 B.h0_of))
  obtain ⟨⟨ρ₁, a1, r3⟩, ρ₂, a2, r4⟩ := And.intro ((ri _ (mL 1)).2 _ (g4 1)) ((ri _ (mL 0)).2 _ lτ')
  filter_upwards [r3, r4, (ri _ (sub_mem hL (one_mem _))).1 hW, (ri _ (sub_mem gL (one_mem _))).1 gW, eventually_lt_pow_mul_pow_nhdsLT_one n 1 (a1.trans_eq (pow_one 1).symm),
    eventually_lt_pow_mul_pow_nhdsLT_one (n + 1) 1 ((norm_sub_one_pos_and_lt_one (show IsPrimitiveRoot (ζ 1) p by simpa using (z 1).1)).2.trans_eq (pow_one 1).symm), Ioo_mem_nhdsLT one_pos] with ρ r3 r4 r7 r8 r9 r12 ⟨ϖ2, ϖ1⟩ ϖ w e0 ck₀ I hI₀
  subst e0
  rw [pow_one, mul_one] at r9 r12
  have ck := b.orderComparison_ck ck₀
  have ϖ0 := norm_pos_iff.1 ϖ2
  have wc := fun c => (ck.2.1 c).1
  have ws : b.curveCondition w s = ‖ϖ‖ := by simpa using (ck.2.1 0).2
  have w0 : b.curveCondition w (l • s ^ n) = ‖ϖ‖ ^ n := by simp [abv_smul_eq_norm_mul wc, l1, ws]
  have l0 : IsLeadApproximation b.T (b.curveCondition w) D' ζ (g' 1) (l • s ^ n) (‖ϖ‖ ^ n) := ⟨(g4 1).1, (r3 ϖ _ rfl ck).2.mono fun j o y i => by
    rw [← sub_add_sub_cancel _ (m' 1), show m' 1 - _ = l • s ^ n * (h - 1) by simp only [eh, Algebra.smul_def]; ring]
    exact et_alt ck.1 ((o y i).trans r9) (by rw [map_mul, w0]; exact mul_lt_of_lt_one_right (pow_pos ϖ2 _) (r7 ϖ _ rfl ck))⟩
  obtain ⟨S, eS⟩ : ∃ S, ϖ • S = s := ⟨_, smul_inv_smul₀ ϖ0 s⟩
  obtain ⟨sw, -⟩ := (x_c1 B.h0_of p _ _ _ D' ζ ⊤ s na vc z sm _ dk ϖ ϖ0 ϖ1).2 _ S _ ck eS rfl
  obtain ⟨⟨I', hI, cI, -⟩, -⟩ := K.lu_holds₂ p _ _ _ _ ζ ⊤ S ck.1 wc z sw
  have eX : algebraMap _ _ ϖ * D' S = 1 := by rw [← Algebra.smul_def, ← D'.map_smul, eS, dx]
  rw [inv_eq_of_mul_eq_one_left eX] at sw
  have A0 := left_ne_zero_of_mul_eq_one eX
  obtain ⟨⟨d, dI, hd⟩, y, yI, y1, y2⟩ := CurveTowers.X.x_in (form_statement_of_smooth_layers K.lu_holds₂) ck.1 wc z sw eX (w_sc (lead_mono_radius (r4 ϖ _ rfl ck) a2.le) A0) (by rw [map_mul, eg, abv_smul_eq_norm_mul wc, κ2, g2_one ck.1 (r8 ϖ _ rfl ck) (map_one _), mul_one]) (w_sc l0 A0) (by rw [map_mul, w0])
    (mul_lt_mul_of_pos_left (pow_lt_one₀ ϖ2.le ϖ1 n0) ((b.curveCondition w).pos A0)) (by rwa [wc, ← pow_succ']) hI cI
  obtain ⟨E, w', n1, hE⟩ := tw 1 d hd trivial
  have up : ∀ q ∈ I', ∃ d ∈ I, r d = q := fun q o => ((b.mem_inertia_iff_exists_mem_inertia ck₀.1 q).1 (hI.le o)).elim fun d u => ⟨d, hI₀.ge u.1, u.2⟩
  obtain ⟨α, β, sf⟩ := b.ok.2.2.2.2.2.2.2
  obtain ⟨x, x1, x2⟩ := up _ dI
  refine ⟨(MonoidHom.ext fun d => hτ ⟨d, trivial⟩ : (τ'.comp (Subgroup.topEquiv (G := b.Y.Q)).symm.toMonoidHom).comp r = τ) ▸ bg_comp_of_surjOn cr up (CurveTowers.X.completeNormSupportLemma_holds p _ α β L I' (τ'.comp (Subgroup.topEquiv (G := b.Y.Q)).symm.toMonoidHom) sf rfl (fun _ => rfl) d E w' dI hd n1 ⟨y, yI, y1, by rwa [← hE]⟩),
    x, x1, e 1, nc_of_other_generator (nc 1) ((hτ _).symm.trans ((congrArg τ' (Subtype.ext x2)).trans hd)), g 1, g1 1, ?_⟩
  simpa using LayerProPTower.ld_iota_of_ld_crv (e := g 1) hD' z (fun d _ => ⟨trivial, g3 1 d⟩) (g2 1).1 l0
end ProPGrothendieck.MotivicMarkedExtensions.T1.B

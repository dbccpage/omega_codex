import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.LineGerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.Nonvanishing

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem map_mul_mul_eq_expSeries_mul_of_cross_eq {p : ℕ} [Fact p.Prime] (g : ℂ_[p]⟦X⟧ ≃+* ℂ_[p]⟦X⟧) {c a a' b b' : ℂ_[p]} (n : c ≠ 0) {f f' P Q : ℂ_[p]⟦X⟧}
    (y : f * (c • ex a' * g f') * c • ex b * g P * Q = f' * (c • ex a * g f) * c • ex b' * P * g Q) : g (f' * P) * (f * Q) = ex (a + -b + -a' + b') * (f' * P) * g (f * Q) := by
  refine mul_left_cancel₀ (pow_ne_zero 2 ((map_ne_zero_iff _ C_injective).2 n)) ?_
  simp only [expSeries_add₂, smul_eq_C_mul, map_mul] at y ⊢
  linear_combination ex (-b) * ex (-a') * y - C c ^ 2 * f * g f' * g P * Q * (expSeries_neg_mul b + ex (-b) * ex b * expSeries_neg_mul a')
theorem m4_of (cd : ProPGrothendieck.HyperbolicCurves.SubdiscAnalyticVanishing) (bd : ProPGrothendieck.HyperbolicCurves.NonscalarActionConsequence) (r9 : ProPGrothendieck.HyperbolicCurves.R9) (j1 : ProPGrothendieck.HyperbolicCurves.J1) (y6 : ProPGrothendieck.HyperbolicCurves.Y6) : ProPGrothendieck.HyperbolicCurves.M4 := by
  rintro p _ Y S _ h x hs ch X A tg cs rfl Y₀ S₀ A₀ u tg₀ cs₀ nh h6 uq j3 ⟨S₁, f₁, ub⟩ nb R ⟨l, m, V, G, lf, fo, hb₀, lw, rg, gd, bz, rel⟩
  obtain ⟨h₀, x₀, hs₀⟩ := (systemsCocyclesSecondHomology_holds p Y₀ ⊤).1 isOpen_univ
  have ch₀ : SubgroupLayerCondition (⊤ : Subgroup Y₀.Q) := fun _ _ _ => Iff.rfl
  obtain ⟨hl, wv, -⟩ := lf.hb
  have U := (m4_H S hs (.inl ⟨0, by omega⟩)).U
  have l0 : l ≠ 0 := by
    rintro rfl
    let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, hl.1, fun u o => (o trivial).elim⟩
    have := kernelValuesFinrank_holds p Y S ⊤ h x hs ch X A tg cs ζ ⟨0, fun _ _ => one_pow _⟩
    rw [show A.KernelCocycleValues ⊤ x ζ.1 = ⊥ from Submodule.span_eq_bot.2 ?_, finrank_bot] at this
    · omega
    rintro _ ⟨c, z, rfl, b⟩
    obtain ⟨t, q⟩ := lf.bb 0 1 ζ c ⟨by simp, by simp [ζ]⟩ one_ne_zero z fun i => congrFun b _
    exact funext fun j => (q _ trivial).trans (by simp [ζ])
  have nz : ∀ {Y : ClosedProPSurfaceGroup p} {h} {x : Ix h → Y.Q} {l : Y.Q → ℂ_[p]}, Y.IsSurfaceSystemOf ⊤ x → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l ≠ 0 → ∃ i, l (x i) ≠ 0 := fun hs z n => not_forall.1 fun o =>
    n (funext fun a => (((systemsCocyclesSecondHomology_holds p _ ⊤).2 _ _ hs).2.2.1 _ _ _ _ z (dp_z0 z) rfl).2 (funext o) trivial)
  obtain ⟨i, x0⟩ := nz hs hl.1 l0
  obtain ⟨i₀, x1⟩ := nz hs₀ hb₀.1 (mt (uq.1 l hl.1).2.1 l0)
  have U₀ := (m4_H S₀ hs₀ i₀).U
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨a, e₀, en₀⟩ := exists_enumeratesComplementOfPair i₀
  have r3 := add_self_le_of_enumeratesComplementOfPair en
  obtain ⟨-, u₀, n₀, -⟩ := galoisActionAndLayers_holds p X Y.odd Y₀.Q A₀ tg₀
  obtain ⟨-, u₁, n₁, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  have ul : ∀ (t : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → u m = t • u l → m = t • l := fun t m z o => neg_add_eq_zero.1 (neg_smul t l ▸ (uq.1 _ (d1_lin (-t) hl.1 z)).2.1 (by
    rw [(uq.1 l hl.1).2.2 _ _ z, o, neg_smul, neg_add_cancel])) |>.symm
  have wv₀ : A₀.HasWeight₂ ⊤ 1 (u l) := ⟨hb₀.1, k2_nr.2 ((((k2_nr.1 (n₁ ⊤).1).and (k2_nr.1 wv.2)).and (k2_nr.1 uq.2)).mono fun s ⟨⟨⟨κ, k, _⟩, w⟩, q⟩ μ o v _ => by
    have z := e1_gal (ψ' := 1) (X.res s) hl.1 fun _ _ => (map_one (galoisExtendCompletion _)).symm
    have z0 := dp_z0 z
    have u0 : u 0 = 0 := by simpa using (uq.1 _ z0).2.2 1 _ z0
    have := (uq.1 _ z).2.2 (zC p (X.χ s) ^ 1) _ z0
    rw [u0, add_zero, add_zero, (q μ κ o k l hl.1).2, ← show l ∘ κ = zC p (X.χ s) ^ 1 • X.res s • l from funext fun a => w κ k a trivial, (q μ κ o k l hl.1).1] at this
    exact congrFun this v)⟩
  obtain ⟨V₀, vz, R₀, f, f1, R1, R2, eu⟩ : ∃ V₀ : Fin a → A₀.P, (∀ j, X.ev (V₀ j) G = 0) ∧ A₀.HasNormalizedRows x₀ i₀ e₀ (u l) V₀ := j3.elim
    (fun j3 => j3 p Y₀ S₀ ⊤ h₀ x₀ hs₀ ch₀ X A₀ tg₀ cs₀ rfl a i₀ e₀ _ G en₀ hb₀ wv₀ x1 lw rg bz) fun bf =>
      (j1 p Y₀ S₀ ⊤ h₀ x₀ hs₀ ch₀ X A₀ tg₀ cs₀ rfl a i₀ e₀ _ G en₀ hb₀ wv₀ x1 (gd bf) rg bz).imp fun _ o => ⟨o.1, o.2.imp fun _ o => ⟨1, fun _ => ⟨one_mem _, one_ne_zero⟩, by
        simpa only [Pi.one_apply, show ∀ σ, ga σ 1 = 1 from fun σ => map_one (seriesGaloisRingEquiv σ), one_mul, mul_one] using o⟩⟩
  obtain ⟨k, ki, R', R3, R4, er⟩ := r9 p Y S ⊤ h x hs ch X A tg cs rfl r i e l m V en lf x0
  obtain ⟨β, b1, b2, b3⟩ := ub l hl.1
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and (nearOne_and (nearOne_and (n₀ ⊤).1 (n₁ ⊤).1) (nearOne_and uq.2 ⟨S₁, f₁, b3⟩)) (nearOne_and (nearOne_and wv₀.2 wv.2) (nearOne_and eu er)))
    (k2_nr.2 ((eventually_all.2 fun j => k2_nr.1 ((n₀ ⊤).2.2 (V₀ j))).and (eventually_all.2 fun j => k2_nr.1 ((n₁ ⊤).2.2 (V (k j))))))
  choose! g₀ g1 g2 using fun s o => (hT s o).2.1
  choose! g g3 g4 using fun s o => (hT s o).2.2
  choose μ' gμ _ using fun s : X.PointwiseFixingSubgroup T => (hT s s.2).1.1.1.1
  choose κ' gκ _ using fun s : X.PointwiseFixingSubgroup T => (hT s s.2).1.1.1.2
  obtain ⟨μ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup T →* MulAut Y₀.Q, ⇑k = μ' := ⟨.mk' μ' fun a b => u₀ _ _ _ (gμ _) (galoisAction_mul (gμ a) (gμ b)), rfl⟩
  obtain ⟨κ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup T →* MulAut Y.Q, ⇑k = κ' := ⟨.mk' κ' fun a b => u₁ _ _ _ (gκ _) (galoisAction_mul (gκ a) (gκ b)), rfl⟩
  let D := (trivialOnHomsSubgroup₃ p ch₀).comap μ
  have : D.Normal := ⟨fun n m g => show IsTrivialOnHoms p ⊤ _ by simpa using tv_conj₂ ch₀ (gμ g).1 m⟩
  have w₀ : ∀ s v, u l (μ s v) = cyclotomicScalar (X.res s) * X.res s • u l v := fun s v => by rw [(hT s s.2).1.2.1.1 _ (gμ s) v trivial, pow_one]; rfl
  have w : ∀ s v, l (κ s v) = cyclotomicScalar (X.res s) * X.res s • l v := fun s v => by rw [(hT s s.2).1.2.1.2 _ (gκ s) v trivial, pow_one]; rfl
  have d₀ : ∀ s ∈ D, ∀ v, u l (μ s v) = u l v := fun s o v => o.2 _ hb₀.1 v trivial
  have d : ∀ s ∈ D, ∀ v, l (κ s v) = l v := fun s o => congrFun ((ul 1 (l ∘ κ s) (zc_comp_mulAut_of_mapsTo hl.1 (gκ s).1 fun _ => id) (by
    rw [((hT s s.2).1.1.2.1 _ _ (gμ s) (gκ s) l hl.1).1, one_smul]; exact funext (d₀ s o))).trans (one_smul _ _))
  obtain ⟨M₀, F₀, o₀, a1, a2, a3, a4, a5, -⟩ := line_germs_adjugate_det_ne_zero S₀ hs₀ hb₀ en₀ x1 A₀ _ μ gμ _ w₀ D d₀
  obtain ⟨M, F, o, c1, c2, c3, c4, c5, ⟨ψ, c6, c7⟩, c8⟩ := line_germs_adjugate_det_ne_zero S hs hl en x0 A _ κ gκ _ w D d
  obtain ⟨δ, -, ⟨ψ₀, p1, p2⟩, p3⟩ := bd p Y S ⊤ h x hs ch X A tg cs rfl Y₀ S₀ A₀ u tg₀ cs₀ nh h6 uq nb r i e T en fT ⟨ψ, fun a m => c7 a ((fo.2 a).2 m), c6⟩
  obtain ⟨N, γ, c, bN, γ1, γ2⟩ := exists_kronecker_adjugate_minor_det_ne_zero _ (p3 ψ₀ p1 p2).2
  have : ∀ n, ∃ s : D, κ s = γ n := fun n => by
    obtain ⟨⟨s, m, t, ν, t', v⟩, -⟩ := γ1 n
    exact ⟨⟨⟨s, m⟩, show IsTrivialOnHoms p ⊤ _ from u₀ _ _ _ t' (gμ ⟨s, m⟩) ▸ v⟩, u₁ _ _ _ (gκ _) t⟩
  choose γ' hγ using this
  obtain rfl := funext hγ
  have z1 : ∀ {Q : Type} [TopologicalSpace Q] [Group Q] {l : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l 1 = 0 ∧ ∀ a, l a⁻¹ = -l a := fun {_ _ _ l} z => by
    have : l 1 = 0 := by simpa using map_mul_of_trivial_cocycle z 1 1
    exact ⟨this, fun a => eq_neg_of_add_eq_zero_left (by rw [← map_mul_of_trivial_cocycle z, inv_mul_cancel, this])⟩
  let L : AddSubgroup ℂ_[p] :=
    { carrier := Set.range fun z : Y.Q × Y₀.Q => l z.1 + u l z.2
      zero_mem' := ⟨1, by simp [(z1 hl.1).1, (z1 hb₀.1).1]⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp only [Prod.fst_mul, Prod.snd_mul, map_mul_of_trivial_cocycle hl.1, map_mul_of_trivial_cocycle hb₀.1]; ring⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp only [Prod.fst_inv, Prod.snd_inv, (z1 hl.1).2, (z1 hb₀.1).2]; ring⟩ }
  have L₀ : Set.range (u l) ⊆ L := by rintro _ ⟨a, rfl⟩; exact ⟨(1, a), by simp [(z1 hl.1).1]⟩
  have Ls : ∀ s a b, l (κ s a) + u l (μ s b) = cyclotomicScalar (X.res s) * X.res s • (l a + u l b) := fun s a b => by rw [w, w₀, ← mul_add]; exact congrArg _ (map_add (galoisExtendCompletion _) _ _).symm
  have e0 : ∀ (s : X.Au) (a : ℂ_[p]), zC p (X.χ s) • ex a ≠ 0 := fun s a => smul_ne_zero (cyclotomicScalar_ne_zero (X.res s)) (right_ne_zero_of_mul_eq_one (expSeries_neg_mul a))
  have := charZero_of_injective_ringHom (f := (C : ℂ_[p] →+* _)) C_injective
  obtain ⟨z, hz⟩ := exists_ratio_relation_of_matrix_cocycle y6 (a3 L L₀ R₀ R1 R2) (c3 L (by rintro _ ⟨a, rfl⟩; exact ⟨(a, 1), by simp [(z1 hb₀.1).1]⟩) R' R3 R4)
    (fun s f => k2_rr' _ (by rintro _ ⟨a, rfl⟩; exact ⟨(_, _), Ls s _ _⟩) (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨((κ s).symm a.1, (μ s).symm a.2), rfl⟩, by simp [← Ls]⟩)) (by omega)
    (fun s j => zC p (X.χ s) • ex (u l (A₀.π (g₀ s j))) * ga (X.res s) (f j)) (fun _ => f) (fun s j => zC p (X.χ s) • ex (l (A.π (g s j))))
    (fun s => ⟨fun j => ⟨mul_ne_zero (e0 _ _) ((map_ne_zero_iff _ (seriesGaloisRingEquiv _).injective).2 (f1 j).2), (f1 j).2⟩, fun j => e0 _ _⟩)
    (fun s => (hT s s.2).1.2.2.1 _ _ _ _ (gμ s) (fun j => ⟨(g1 s s.2 j).1, g2 s s.2 j⟩) a1 (a2 s)) (fun s => (hT s s.2).1.2.2.2 _ _ _ _ (gκ s) (fun j => ⟨(g3 s s.2 j).1, g4 s s.2 j⟩) c1 (c2 s))
    (.of fun j k => formalClassCoordinates (u l) x₀ i₀ e₀ (β (F (e k))) j) (fun q => formalClassCoordinates_map_ne_zero U en c4 hs₀ U₀ hb₀.1 en₀ a4 β (fun c o => (b1 c o).1) x0 x1
      (fun c t o q => ul t _ (cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp)) ((b1 c o).2.symm.trans q)) ⟨0, by omega⟩ (funext fun j => congrFun (congrFun q j) _))
    (fun s o => ((hT _ s⁻¹.2).1.1.2.2 _ _ (gμ _) (gκ _) (inv_mem o)).elim fun ε q => ⟨_, _, mul_ne_zero (pow_ne_zero _ (coeff_zero_exp_sub_one_and_ne_zero x0).2) (right_ne_zero_of_mul_eq_one (expSeries_neg_mul ε)),
      formalClassCoordinates_matrix_intertwines hs U hl.1 en c4 hs₀ U₀ hb₀.1 en₀ a4 β (fun c o => (b1 c o).1) b2 (gκ _).1 (d _ (inv_mem o)) (d₀ _ (inv_mem o)) q (map_inv μ s ▸ a5 s o) (map_inv κ s ▸ c5 s o) fun _ _ => rfl⟩)
    γ' c bN (c8 ψ₀ (fun φ m q => (cd p Y S ⊤ h x hs ch X A tg cs rfl φ m).1 l o fo ⟨0, fun _ _ => by simp [c1]⟩ (fun _ _ => congrFun c1 _) q ψ₀ p1) N _ c γ2)
  let t := Fin.castLE (show 3 ≤ r by omega)
  refine ⟨fun j => V₀ (z (t j)), fun j => V (k (t j)), fun j n jn => ?_⟩
  have ne : k (t j) ≠ k (t n) := (ki.comp (Fin.castLE_injective _)).ne jn
  refine ⟨fun q => ne (index_eq_of_conj_on_line tg lf q).symm, ?_⟩
  refine (show V ∘ ![k (t j), k (t n)] = ![V (k (t j)), V (k (t n))] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) ▸ rel ![V₀ (z (t j)), V₀ (z (t n))] ![k (t j), k (t n)] ne (Fin.forall_fin_two.2 ⟨vz _, vz _⟩) ?_
  obtain ⟨P, P1, Q, Q1, P0, Q0, q⟩ := hz (t j) (t n)
  obtain ⟨_, ⟨b, rfl⟩, y⟩ := k2_ind j_l1 Y.odd (V (k (t j))).2.1 L (isCompact_range (((continuousOn_univ.1 hl.1.2.1).comp continuous_fst).add ((continuousOn_univ.1 hb₀.1.2.1).comp continuous_snd)))
    (mul_mem (seriesRing_mono L₀ (f1 (z (t n))).1) P1) (mul_mem (seriesRing_mono L₀ (f1 (z (t j))).1) Q1) (mul_ne_zero (f1 _).2 P0) (mul_ne_zero (f1 _).2 Q0)
    (fun s => u l (A₀.π (g₀ s (z (t j)))) + -l (A.π (g s (t j))) + -u l (A₀.π (g₀ s (z (t n)))) + l (A.π (g s (t n)))) ⟨T, fT, fun s o => map_mul_mul_eq_expSeries_mul_of_cross_eq (seriesGaloisRingEquiv (X.res s)) (cyclotomicScalar_ne_zero (X.res s)) (q ⟨s, o⟩)⟩
  refine ⟨b.1, b.2, k2_nr.2 (((k2_nr.1 y).and (k2_nr (R := (· ∈ X.PointwiseFixingSubgroup T)).1 ⟨T, fT, fun _ => id⟩)).mono fun s ⟨y, o⟩ v v' b => ?_)⟩
  rw [k2_pi A₀ (b 0).1 (g1 s o (z (t j))).1 ((b 0).2.1.symm.trans (g2 s o _)), k2_pi A₀ (b 1).1 (g1 s o (z (t n))).1 ((b 1).2.1.symm.trans (g2 s o _)),
    k2_pi A (b 0).2.2.1 (g3 s o (t j)).1 ((b 0).2.2.2.symm.trans (g4 s o _)), k2_pi A (b 1).2.2.1 (g3 s o (t n)).1 ((b 1).2.2.2.symm.trans (g4 s o _)), ← y, sub_eq_add_neg, sub_eq_add_neg]
end ProPGrothendieck.HyperbolicCurves

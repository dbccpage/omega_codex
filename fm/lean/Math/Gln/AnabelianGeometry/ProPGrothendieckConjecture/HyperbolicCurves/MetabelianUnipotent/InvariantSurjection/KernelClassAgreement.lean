import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.StableLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.RowOrthogonality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.OrthogonalDeformation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
def h1c_C : Prop := A2' fun _ _ _ _ _ A₀ A u _ x => LiftsToCocyclesOverFiniteSet A₀ A u → NoBasePointOverMarkedValues A₀ u → ¬ ScalarActionNearOne A₀ A → ∀ u', LiftsToCocyclesOverFiniteSet A₀ A u' → (∀ l, A.HasWeight₂ ⊤ 1 l → u' l = u l) → (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → A₀.bz 1 (u c - u' c) = 0) →
  ∀ S ∈ A₀.𝓩, ∃ l, A.HasWeight₂ ⊤ 1 l ∧ l ≠ 0 ∧ (∃ z ∈ S, A₀.bz 1 (u l) z = 0) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → A.bz 1 c = 0 → sy (l ∘ x) (c ∘ x) = 0 → u c = u' c
theorem h1c_core (o1 : O1) (y7 : Y7) (j4 : J4) : h1c_C := by
  rintro p _ Y S _ h x hs ch X A tg cs rfl Y₀ S₀ A₀ u tg₀ cs₀ nh h6 uq ⟨S₁, f₁, ub⟩ nb₀ nb u' ⟨S₂, f₂, ub'⟩ uw uz Z hZ
  obtain ⟨l, m, V, G, lf, fo, hb₀, lw, rg, gd, bz, rel⟩ := h1c_line p Y S ⊤ h x hs ch X A tg cs rfl Y₀ S₀ A₀ u tg₀ cs₀ nh h6 uq nb₀ Z hZ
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
  have wv₀ := weight_one_map uq tg wv
  obtain ⟨V₀, I, R₀, f, vz, ⟨f1, R1, R2, eu⟩, jf⟩ := j4 p Y₀ S₀ ⊤ h₀ x₀ hs₀ ch₀ X A₀ tg₀ cs₀ rfl a i₀ e₀ _ G en₀ hb₀ wv₀ x1 lw rg bz
  obtain ⟨k, ki, R', R3, R4, er⟩ := r9_holds p Y S ⊤ h x hs ch X A tg cs rfl r i e l m V en lf x0
  obtain ⟨β, b1, b2, b3⟩ := ub l hl.1
  obtain ⟨β', b1', b2', b3'⟩ := ub' l hl.1
  rw [uw l wv] at b1' b2' b3'
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and (nearOne_and (nearOne_and (n₀ ⊤).1 (n₁ ⊤).1) (nearOne_and uq.2 (nearOne_and ⟨S₁, f₁, b3⟩ ⟨S₂, f₂, b3'⟩))) (nearOne_and (nearOne_and wv₀.2 wv.2) (nearOne_and eu er)))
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
  obtain ⟨δ, -, ⟨ψ₀, p1, p2⟩, p3⟩ := j_bd p Y S ⊤ h x hs ch X A tg cs rfl Y₀ S₀ A₀ u tg₀ cs₀ nh h6 uq nb r i e T en fT ⟨ψ, fun a m => c7 a ((fo.2 a).2 m), c6⟩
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
  have un : ∀ a j n, IsParallelPair A₀ A u a (V (k j)) → IsParallelPair A₀ A u a (V (k n)) → j = n := fun a j n q q' => ki (index_eq_of_conj_on_line tg lf (conjugate_of_isParallelPair tg nh q' q))
  have hI : ∀ n j, V₀ n ∈ Z ∧ IsParallelPair A₀ A u (V₀ n) (V (k j)) → n ∈ I := fun n j q =>
    (vz n).2.1.2 (gd _ (vz n).1 ((exists_orthogonal_hom_form_ne_zero S hs tg cs nh wv (V (k j))).imp fun c o => ⟨o.1, mt (q.2 c o.1).1 o.2.2⟩))
  have alg := h1c_alg y7 (a3 L L₀ R₀ R1 R2) (c3 L (by rintro _ ⟨a, rfl⟩; exact ⟨(a, 1), by simp [(z1 hb₀.1).1]⟩) R' R3 R4)
    (fun s f => k2_rr' _ (by rintro _ ⟨a, rfl⟩; exact ⟨(_, _), Ls s _ _⟩) (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨((κ s).symm a.1, (μ s).symm a.2), rfl⟩, by simp [← Ls]⟩)) (by omega)
    (fun s j => zC p (X.χ s) • ex (u l (A₀.π (g₀ s j))) * ga (X.res s) (f j)) (fun _ => f) (fun s j => zC p (X.χ s) • ex (l (A.π (g s j))))
    (fun s => ⟨fun j => ⟨mul_ne_zero (e0 _ _) ((map_ne_zero_iff _ (seriesGaloisRingEquiv _).injective).2 (f1 j).2), (f1 j).2⟩, fun j => e0 _ _⟩) I
    (fun s => (hT s s.2).1.2.2.1 _ _ _ _ (gμ s) (fun j => ⟨(g1 s s.2 j).1, g2 s s.2 j⟩) a1 (a2 s)) (fun s => (hT s s.2).1.2.2.2 _ _ _ _ (gκ s) (fun j => ⟨(g3 s s.2 j).1, g4 s s.2 j⟩) c1 (c2 s))
    γ' c bN (c8 ψ₀ (fun φ m q => (subdiscAnalyticVanishing_holds p Y S ⊤ h x hs ch X A tg cs rfl φ m).1 l o fo ⟨0, fun _ _ => by simp [c1]⟩ (fun _ _ => congrFun c1 _) q ψ₀ p1) N _ c γ2) _ hI fun z hz => h1c_three (S := (· ∈ Z)) (z := V₀ ∘ z) (V := V ∘ k) (by omega) un fun j n jn =>
    (Fin.exists_fin_two.1 (rel ![V₀ (z j), V₀ (z n)] ![k j, k n] (ki.ne jn) (Fin.forall_fin_two.2 ⟨(vz _).1, (vz _).1⟩) (by
      obtain ⟨P, P1, Q, Q1, P0, Q0, q⟩ := hz j n
      obtain ⟨_, ⟨b, rfl⟩, y⟩ := k2_ind j_l1 Y.odd (V (k j)).2.1 L (isCompact_range (((continuousOn_univ.1 hl.1.2.1).comp continuous_fst).add ((continuousOn_univ.1 hb₀.1.2.1).comp continuous_snd)))
        (mul_mem (seriesRing_mono L₀ (f1 (z n)).1) P1) (mul_mem (seriesRing_mono L₀ (f1 (z j)).1) Q1) (mul_ne_zero (f1 _).2 P0) (mul_ne_zero (f1 _).2 Q0)
        (fun s => u l (A₀.π (g₀ s (z j))) + -l (A.π (g s j)) + -u l (A₀.π (g₀ s (z n))) + l (A.π (g s n))) ⟨T, fT, fun s o => map_mul_mul_eq_expSeries_mul_of_cross_eq (seriesGaloisRingEquiv (X.res s)) (cyclotomicScalar_ne_zero (X.res s)) (q ⟨s, o⟩)⟩
      refine ⟨b.1, b.2, k2_nr.2 (((k2_nr.1 y).and (k2_nr (R := (· ∈ X.PointwiseFixingSubgroup T)).1 ⟨T, fT, fun _ => id⟩)).mono fun s ⟨y, o⟩ v v' b => ?_)⟩
      rw [k2_pi A₀ (b 0).1 (g1 s o (z j)).1 ((b 0).2.1.symm.trans (g2 s o _)), k2_pi A₀ (b 1).1 (g1 s o (z n)).1 ((b 1).2.1.symm.trans (g2 s o _)),
        k2_pi A (b 0).2.2.1 (g3 s o j).1 ((b 0).2.2.2.symm.trans (g4 s o _)), k2_pi A (b 1).2.2.1 (g3 s o n).1 ((b 1).2.2.2.symm.trans (g4 s o _)), ← y, sub_eq_add_neg, sub_eq_add_neg]))).imp_right (·.2)
  have key : ∀ β : (Y.Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Y₀.Q → ℂ_[p]⟦X⟧, (∀ c, IsFormalCocycle l c → IsFormalCocycle (u l) (β c)) → β (ex ∘ l - 1) = ex ∘ u l - 1 →
      (∀ s ∈ D, ∃ ε : ℂ_[p], ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ s) = ex ε • β c ∘ μ s + b • (ex ∘ u l - 1)) → ∀ n c, IsFormalCocycle l c →
      (∀ j, V₀ n ∈ Z ∧ IsParallelPair A₀ A u (V₀ n) (V (k j)) → R' j ⬝ᵥ formalClassCoordinates l x i e c = 0) → R₀ n ⬝ᵥ formalClassCoordinates (u l) x₀ i₀ e₀ (β c) = 0 := fun β b1 b2 b3 n c o q => by
    have := alg (.of fun j k => formalClassCoordinates (u l) x₀ i₀ e₀ (β (F (e k))) j) (fun s o => (b3 _ (inv_mem o)).elim fun ε q => ⟨_, _, mul_ne_zero (pow_ne_zero _ (coeff_zero_exp_sub_one_and_ne_zero x0).2) (right_ne_zero_of_mul_eq_one (expSeries_neg_mul ε)),
      formalClassCoordinates_matrix_intertwines hs U hl.1 en c4 hs₀ U₀ hb₀.1 en₀ a4 β b1 b2 (gκ _).1 (d _ (inv_mem o)) (d₀ _ (inv_mem o)) q (map_inv μ s ▸ a5 s o) (map_inv κ s ▸ c5 s o) fun _ _ => rfl⟩) n _ q
    rw [show (Matrix.of fun j k => formalClassCoordinates (u l) x₀ i₀ e₀ (β (F (e k))) j) *ᵥ formalClassCoordinates l x i e c = (ex (l (x i)) - 1) ^ 2 • formalClassCoordinates (u l) x₀ i₀ e₀ (β c) from funext fun j => (map_formalCocycle_eq_sum_formalClassCoordinates hs U hl.1 en c4 (formalClassCoordinates (u l) x₀ i₀ e₀ ∘ₗ β) (by simp [b2, formalClassCoordinates_exp_sub_one]) o j).symm,
      dotProduct_smul, smul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ (coeff_zero_exp_sub_one_and_ne_zero x0).2)
  have k1 := key β (fun c o => (b1 c o).1) b2 fun s o => (hT _ s.2).1.1.2.2.1 _ _ (gμ _) (gκ _) o
  have k2 := key β' (fun c o => (b1' c o).1) b2' fun s o => (hT _ s.2).1.1.2.2.2 _ _ (gμ _) (gκ _) o
  have bz0 : ∀ n, A₀.bz 1 (u l) (V₀ n) = 0 := fun n => (bz _).trans (by simp [(vz n).1])
  refine ⟨l, wv, l0, by_contra fun q => formalClassCoordinates_map_ne_zero U en c4 hs₀ U₀ hb₀.1 en₀ a4 β (fun c o => (b1 c o).1) x0 x1 (fun c t o q => ul t _ (cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp)) ((b1 c o).2.symm.trans q)) ⟨0, by omega⟩
    (Matrix.eq_zero_of_mulVec_eq_zero R2 (funext fun n => k1 n _ (c4 _).1 fun j w => (q ⟨_, w.1, bz0 n⟩).elim)), fun c z o y => ?_⟩
  clear alg key hT eu er
  obtain ⟨d, d1, rfl⟩ := h1c_lift U x0 c4 z y
  have δ0 : ∀ d, IsFormalCocycle l d → (fun a => coeff 0 ((β d - β' d) a)) = u (fun a => coeff 0 (d a)) - u' fun a => coeff 0 (d a) := fun d o => by
    rw [← (b1 d o).2, ← (b1' d o).2]; exact funext fun a => map_sub _ _ _
  have δ1 : ∀ d, IsFormalCocycle l d → IsFormalCocycle (u l) (β d - β' d) := fun d o => sub_mem (H := formalCocycleModule (u l)) (b1 d o).1 (b1' d o).1
  have δ2 : ∀ d, IsFormalCocycle l d → A₀.bz 1 (fun a => coeff 0 ((β d - β' d) a)) = 0 := fun d o => δ0 d o ▸ uz _ (cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp))
  have k3 := fun n d o q => show R₀ n ⬝ᵥ formalClassCoordinates (u l) x₀ i₀ e₀ (β d - β' d) = 0 by rw [map_sub, dotProduct_sub, k1 n d o q, k2 n d o q, sub_zero]
  have vc := fun d => h1c_vc U₀ x1 a4 hs₀ hb₀.1 en₀ (d := d)
  have a0 := pow_ne_zero 2 (coeff_zero_exp_sub_one_and_ne_zero x1).2
  refine sub_eq_zero.1 ((δ0 d d1).symm.trans (funext (jf _ _ _ (vc _ (δ1 d d1)) (δ2 d d1) (fun n m => k3 n d d1 fun j w => (m (hI n j w)).elim) fun n m => ?_)))
  have O := fun d o => o1 p Y₀ S₀ ⊤ h₀ x₀ hs₀ ch₀ X A₀ tg₀ cs₀ rfl a i₀ e₀ _ (V₀ n) _ d _ _ hb₀ (bz0 n) ((vz n).2.2 m).2 (vc d o)
  obtain ⟨E, E1, E2, E3⟩ := O _ (δ1 d d1)
  rw [← E3]
  by_cases w : ∃ j, V₀ n ∈ Z ∧ IsParallelPair A₀ A u (V₀ n) (V (k j))
  swap
  · rw [(mul_eq_zero.1 (E1.symm.trans (k3 n d d1 fun j q => (w ⟨j, q⟩).elim))).resolve_left a0, map_zero]
  obtain ⟨j, -, w⟩ := w
  obtain ⟨c', z', y', o'⟩ := exists_orthogonal_hom_form_ne_zero S hs tg cs nh wv (V (k j))
  obtain ⟨d', d2, rfl⟩ := h1c_lift U x0 c4 z' y'
  obtain ⟨E', E4, E5, -⟩ := O _ (δ1 d' d2)
  obtain ⟨B, B1, B2, -⟩ := O _ (b1 d d1).1
  obtain ⟨B', B3, B4, -⟩ := O _ (b1 d' d2).1
  have B0 : coeff 0 B' ≠ 0 := by rw [B4, (b1 d' d2).2]; exact mt (w _ z').1 o'
  have hv : ∀ v, R' j ⬝ᵥ v = 0 → ∀ j, V₀ n ∈ Z ∧ IsParallelPair A₀ A u (V₀ n) (V (k j)) → R' j ⬝ᵥ v = 0 := fun v q j' w' => un _ _ _ w w'.2 ▸ q
  have dm := sub_mem ((formalCocycleModule l).smul_mem (R' j ⬝ᵥ formalClassCoordinates l x i e d') d1) ((formalCocycleModule l).smul_mem (R' j ⬝ᵥ formalClassCoordinates l x i e d) d2)
  have t1 := k1 n _ dm (hv _ (by simp [mul_comm]))
  have t2 := k2 n _ dm (hv _ (by simp [mul_comm]))
  simp only [map_sub, map_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at t1 t2 E1 E4
  exact h1c_ser (ρ := R' j ⬝ᵥ formalClassCoordinates l x i e d) (ρ' := R' j ⬝ᵥ formalClassCoordinates l x i e d') a0 (fun q => B0 (by rw [(mul_eq_zero.1 (B3.symm.trans (k1 n d' d2 (hv _ q)))).resolve_left a0, map_zero]))
    (by rw [← E1, ← E4]; linear_combination t1 - t2) (by rw [← B1, ← B3]; linear_combination t1) (E2.trans (congrFun (δ2 d d1) _)) (E5.trans (congrFun (δ2 d' d2) _))
    (by rw [B2, (b1 d d1).2]; exact (w _ z).2 (congrFun o _)) B0
end ProPGrothendieck.HyperbolicCurves

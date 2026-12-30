import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.LineGerms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem surjective_on_homs_of_injective_linear {p : ℕ} [Fact p.Prime] {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {r : ℕ} {x : Fin (r + 1) → Q} {y : Fin (r + 1) → P} (U : dp_U p ⊤ x) (U₀ : dp_U p ⊤ y)
    {u : (Q → ℂ_[p]) → P → ℂ_[p]} (uq : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (u l) ∧ (u l = 0 → l = 0) ∧ ∀ (a : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → u (a • l + m) = a • u l + u m) {m} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ u l = m := by
  have e := fun w => U.2 1 w trivialGroupCharacter.2.1
  have lin : ∀ (a : ℂ_[p]) w w', u (ec ⊤ x 1 (a • w + w')) ∘ y = a • u (ec ⊤ x 1 w) ∘ y + u (ec ⊤ x 1 w') ∘ y := fun a w w' => by
    rw [show ec ⊤ x 1 (a • w + w') = a • ec ⊤ x 1 w + ec ⊤ x 1 w' from funext fun b => dp_ext U (e _).1 (d1_lin a (e _).1 (e _).1) (fun i => by simp [dp_val U (e w).1]) trivial, (uq _ (e w).1).2.2 _ _ (e w').1]
    rfl
  let f : (Fin (r + 1) → ℂ_[p]) →ₗ[ℂ_[p]] Fin (r + 1) → ℂ_[p] :=
    { toFun := fun w => u (ec ⊤ x 1 w) ∘ y
      map_add' := fun a b => by simpa using lin 1 a b
      map_smul' := fun a b => by simpa [show u (ec ⊤ x 1 0) ∘ y = 0 by simpa using lin 1 0 0] using lin a b 0 }
  obtain ⟨w, o⟩ := LinearMap.surjective_of_injective (f := f) ((injective_iff_map_eq_zero f).2 fun w o => (e w).2.1.symm.trans (by
    rw [(uq _ (e w).1).2.1 (funext fun a => dp_ext U₀ (uq _ (e w).1).1 (dp_z0 z) (congrFun o) trivial)]; rfl)) (m ∘ y)
  exact ⟨_, (e w).1, funext fun a => dp_ext U₀ (uq _ (e w).1).1 z (congrFun o) trivial⟩
theorem z3_of (z2p : ProPGrothendieck.HyperbolicCurves.Z2') : ProPGrothendieck.HyperbolicCurves.Z3 := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 g0 P _ _ _ _ _ _ A₀ y u tg₀ fr₀ uq ⟨S₁, f₁, ub⟩ nb l m V G G₀ hl hb₀ fe wv zs bz gd₀ bz₀
  have Hd := z3_H A hp r1 fr
  have U := Hd.U
  have x0 : l (x 0) ≠ 0 := fun o => by simpa [dp_val U hl.1] using fe _ trivial o _ (U.2 1 (Pi.single 0 1) (dp_z0 hl.1)).1
  obtain ⟨y, fr₀, x1⟩ : ∃ y : Fin (r + 1) → P, Fr p ⊤ y ∧ u l (y 0) ≠ 0 := by
    obtain ⟨i, o⟩ := not_forall.1 fun o : ∀ i, u l (y i) = 0 => x0 (congrFun ((uq.1 l hl.1).2.1 (funext fun a => dp_ext (z3_H A₀ hp r1 fr₀).U hb₀.1 (dp_z0 hb₀.1) o trivial)) _)
    exact ⟨_, z3_perm fr₀ (.swap 0 i), by simpa using o⟩
  have U₀ := (z3_H A₀ hp r1 fr₀).U
  have ch₀ : SubgroupLayerCondition (⊤ : Subgroup P) := fun _ _ _ => Iff.rfl
  obtain ⟨-, u₀, n₀, -⟩ := galoisActionAndLayers_holds p X hp P A₀ tg₀
  obtain ⟨-, u₁, n₁, -⟩ := galoisActionAndLayers_holds p X hp Q A tg
  have ul : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ (t : ℂ_[p]) m, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m → u m = t • u l → m = t • l := fun l hl t m z o => neg_add_eq_zero.1 (neg_smul t l ▸ (uq.1 _ (d1_lin (-t) hl z)).2.1 (by
    rw [(uq.1 l hl).2.2 _ _ z, o, neg_smul, neg_add_cancel])) |>.symm
  have wv₀ : A₀.HasWeight₂ ⊤ 1 (u l) := ⟨hb₀.1, k2_nr.2 ((((k2_nr.1 (n₁ ⊤).1).and (k2_nr.1 wv.2)).and (k2_nr.1 uq.2)).mono fun s ⟨⟨⟨κ, k, _⟩, w⟩, q⟩ μ o v _ => by
    have z := e1_gal (ψ' := 1) (X.res s) hl.1 fun _ _ => (map_one (galoisExtendCompletion _)).symm
    have z0 := dp_z0 z
    have u0 : u 0 = 0 := by simpa using (uq.1 _ z0).2.2 1 _ z0
    have := (uq.1 _ z).2.2 (zC p (X.χ s) ^ 1) _ z0
    rw [u0, add_zero, add_zero, (q μ κ o k l hl.1).2, ← show l ∘ κ = zC p (X.χ s) ^ 1 • X.res s • l from funext fun a => w κ k a trivial, (q μ κ o k l hl.1).1] at this
    exact congrFun this v)⟩
  obtain ⟨R₀, R1, ⟨V₀, R2⟩, eu⟩ := z3_rows A₀ hp r1 fr₀ hb₀ x1 tg₀ gd₀ bz₀
  obtain ⟨R, R3, -, er⟩ := z3_rows A hp r1 fr hl x0 tg zs.1 bz
  have vz : ∀ j, X.ev (V j) G = 0 := fun j => (zs.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  obtain ⟨β, b1, b2, b3⟩ := ub l hl.1
  have nt : ∀ t, HoldsNearIdentity₃ X fun s => s t = t := fun t => ⟨{t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and (nearOne_and (nearOne_and (n₀ ⊤).1 (n₁ ⊤).1) (nearOne_and uq.2 ⟨S₁, f₁, b3⟩)) (nearOne_and (nearOne_and wv₀.2 wv.2) (nearOne_and (nt A₀.t) (nt A.t))))
    (k2_nr.2 ((eventually_all.2 fun j => k2_nr.1 ((n₀ ⊤).2.2 (V₀ j))).and (eventually_all.2 fun j => k2_nr.1 ((n₁ ⊤).2.2 (V j)))))
  choose! g₀ g1 g2 using fun s o => (hT s o).2.1
  choose! g g3 g4 using fun s o => (hT s o).2.2
  choose μ' gμ _ using fun s : X.PointwiseFixingSubgroup T => (hT s s.2).1.1.1.1
  choose κ' gκ _ using fun s : X.PointwiseFixingSubgroup T => (hT s s.2).1.1.1.2
  obtain ⟨μ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup T →* MulAut P, ⇑k = μ' := ⟨.mk' μ' fun a b => u₀ _ _ _ (gμ _) (galoisAction_mul (gμ a) (gμ b)), rfl⟩
  obtain ⟨κ, rfl⟩ : ∃ k : X.PointwiseFixingSubgroup T →* MulAut Q, ⇑k = κ' := ⟨.mk' κ' fun a b => u₁ _ _ _ (gκ _) (galoisAction_mul (gκ a) (gκ b)), rfl⟩
  let D := (trivialOnHomsSubgroup₃ p ch₀).comap μ
  have : D.Normal := ⟨fun n m g => show IsTrivialOnHoms p ⊤ _ by simpa using tv_conj₂ ch₀ (gμ g).1 m⟩
  have w₀ : ∀ s v, u l (μ s v) = cyclotomicScalar (X.res s) * X.res s • u l v := fun s v => by rw [(hT s s.2).1.2.1.1 _ (gμ s) v trivial, pow_one]; rfl
  have w : ∀ s v, l (κ s v) = cyclotomicScalar (X.res s) * X.res s • l v := fun s v => by rw [(hT s s.2).1.2.1.2 _ (gκ s) v trivial, pow_one]; rfl
  have uk := fun s l z => ((hT _ s.2).1.1.2.1 _ _ (gμ s) (gκ s) l z).1
  have d₀ : ∀ s ∈ D, ∀ v, u l (μ s v) = u l v := fun s o v => o.2 _ hb₀.1 v trivial
  have tv : ∀ s ∈ D, IsTrivialOnHoms p ⊤ (κ s) := fun s o => ⟨(gκ s).1, fun l z v _ => congrFun ((ul l z 1 (l ∘ κ s) (zc_comp_mulAut_of_mapsTo z (gκ s).1 fun _ => id) (by
    rw [uk s l z, one_smul]; exact funext fun v => o.2 _ (uq.1 l z).1 v trivial)).trans (one_smul _ _)) v⟩
  have d : ∀ s ∈ D, ∀ v, l (κ s v) = l v := fun s o v => (tv s o).2 l hl.1 v trivial
  obtain ⟨M₀, F₀, a2, a3, a4, a5, -⟩ := line_germs_det_ne_zero A₀ hp r1 fr₀ hb₀ x1 _ μ gμ _ w₀ D d₀
  obtain ⟨M, F, c2, c3, c4, c5, c6, c7⟩ := line_germs_det_ne_zero A hp r1 fr hl x0 _ κ gκ _ w D d
  have di : ∀ E : Subgroup D, (E.map D.subtype).Normal → (∀ s ∈ E, ActsByScalars p ⊤ (κ s)) ∨ ∃ ζ, AutomorphismSetConditionAt (p := p) ⊤ x (E.map (κ.comp D.subtype)) ζ := fun E n =>
    (z2p p X hp Q A ⊤ r x r1 fr rfl tg r5 g0 (E.map (κ.comp D.subtype)) (by rintro _ ⟨s, -, rfl⟩; exact tv _ s.2) ⟨T, fT, by
      rintro s o k t _ ⟨a, b, rfl⟩
      obtain rfl := u₁ _ _ _ (gκ ⟨s, o⟩) t
      obtain ⟨c, e, f⟩ := n.conj_mem _ ⟨a, b, rfl⟩ ⟨s, o⟩
      exact ⟨1, trivial, c, e, by simp [show c.1 = _ from f]⟩⟩).imp (fun o s t => o _ ⟨s, t, rfl⟩) fun o => by_contra fun q =>
        (proTwoSectionsEllipticCurve_holds p Q ⊤ r x hp r1 fr).2.1 (o.imp fun δ t => ⟨t.1, t.2.1, fun ζ a b => q ⟨ζ, t.2.2 ζ a b⟩⟩)
  obtain ⟨ζ, sn⟩ := (di (commutator D) inferInstance).resolve_left fun sc => (di ⊤ (by rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype])).elim (fun o => nb ⟨T, fT, fun s t k a b => by
      obtain rfl := u₁ _ _ _ (gκ ⟨s, t⟩) a
      refine o ⟨_, (gμ ⟨s, t⟩).1, fun n z v _ => ?_⟩ trivial
      obtain ⟨n, z', rfl⟩ := surjective_on_homs_of_injective_linear U U₀ uq.1 z
      exact congrFun ((uk _ n z').symm.trans (congrArg u (funext fun v => b.2 n z' v trivial))) v⟩)
    fun ⟨ζ, o⟩ => z3_big Hd (by omega) (κ.comp D.subtype) (fun s => tv s s.2) (fun s => not_forall.1 fun q => by
      have := congrArg (coeff 1) (c6 s q)
      have t : IsTrivialOnHoms p ⊤ (κ s).symm := by have := tv _ (inv_mem s.2); rwa [map_inv] at this
      simp only [Matrix.trace, Matrix.diag, map_sum, c5 s s.2, z3_t1 c4 t] at this
      simp [x0] at this
      omega) sc ζ (by rwa [MonoidHom.range_eq_map])
  obtain ⟨γ, γ2⟩ := z3_min (fun s => mx ⊤ x (κ.comp D.subtype s) ζ.1) (S := commutator D) (by simpa only [Subgroup.coe_map, Set.image_image] using sn.2)
  have z1 : ∀ {Q : Type} [TopologicalSpace Q] [Group Q] {l : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l 1 = 0 ∧ ∀ a, l a⁻¹ = -l a := fun {_ _ _ l} z => by
    have : l 1 = 0 := by simpa using map_mul_of_trivial_cocycle z 1 1
    exact ⟨this, fun a => eq_neg_of_add_eq_zero_left (by rw [← map_mul_of_trivial_cocycle z, inv_mul_cancel, this])⟩
  let L : AddSubgroup ℂ_[p] :=
    { carrier := Set.range fun z : Q × P => l z.1 + u l z.2
      zero_mem' := ⟨1, by simp [(z1 hl.1).1, (z1 hb₀.1).1]⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp only [Prod.fst_mul, Prod.snd_mul, map_mul_of_trivial_cocycle hl.1, map_mul_of_trivial_cocycle hb₀.1]; ring⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by simp only [Prod.fst_inv, Prod.snd_inv, (z1 hl.1).2, (z1 hb₀.1).2]; ring⟩ }
  have L₀ : Set.range (u l) ⊆ L := by rintro _ ⟨a, rfl⟩; exact ⟨(1, a), by simp [(z1 hl.1).1]⟩
  have L₁ : Set.range l ⊆ L := by rintro _ ⟨a, rfl⟩; exact ⟨(a, 1), by simp [(z1 hb₀.1).1]⟩
  have Ls : ∀ s a b, l (κ s a) + u l (μ s b) = cyclotomicScalar (X.res s) * X.res s • (l a + u l b) := fun s a b => by rw [w, w₀, ← mul_add]; exact congrArg _ (map_add (galoisExtendCompletion _) _ _).symm
  obtain ⟨z, hz⟩ := z3_alg (a3 L L₀ _ (fun j => (R1 _).2) R2) (c3 L L₁ 1 (fun j k => by rw [Matrix.one_apply]; split_ifs <;> simp) (by simp))
    (fun s f => k2_rr' _ (by rintro _ ⟨a, rfl⟩; exact ⟨(_, _), Ls s _ _⟩) (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨((κ s).symm a.1, (μ s).symm a.2), rfl⟩, by simp [← Ls]⟩))
    (fun s j => ex (u l (A₀.π (g₀ s j))) * C (cyclotomicScalar (X.res s))) (fun s j => ex (l (A.π (g s j))) * C (cyclotomicScalar (X.res s))) (fun _ _ => exp_mul_C_mem_exponentialRing (L₀ ⟨_, rfl⟩) _) (fun _ _ => exp_mul_C_mem_exponentialRing (L₁ ⟨_, rfl⟩) _)
    (fun j => R ⟨V j, vz j⟩) (fun j => ⟨(R3 _).1, fun k => seriesRing_mono L₁ ((R3 _).2 k)⟩)
    (fun s j => eu _ _ _ _ _ (gμ s) (hT s s.2).1.2.2.1 (w₀ s) (g1 s s.2 j) (g2 s s.2 j) (a2 s)) (fun s j => er _ _ _ _ _ (gκ s) (hT s s.2).1.2.2.2 (w s) (g3 s s.2 j) (g4 s s.2 j) (c2 s))
    (.of fun j k => freeClassCoordinates (u l) y (β (F k)) j) (fun q => z3_C0 c4 U₀ hb₀.1 a4 β (fun c o => (b1 c o).1) x0 x1
      (fun c t o q => ul l hl.1 t _ (cocycle_lowest_coeff_of_mem_formalCocycleModule o 0 (by simp)) ((b1 c o).2.symm.trans q)) ⟨0, r1⟩ (funext fun j => congrFun (congrFun q j) _))
    (fun s o => ((hT _ s⁻¹.2).1.1.2.2 _ _ (gμ _) (gκ _) (inv_mem o)).elim fun ε q => ⟨_, _, mul_ne_zero (z3_d x0) (right_ne_zero_of_mul_eq_one (expSeries_neg_mul ε)),
      freeClassCoordinates_intertwine U hl.1 c4 U₀ hb₀.1 a4 β (fun c o => (b1 c o).1) b2 (gκ _).1 (d _ (inv_mem o)) (d₀ _ (inv_mem o)) q (map_inv μ s ▸ a5 s o) (map_inv κ s ▸ c5 s o) fun _ _ => rfl⟩)
    γ (c7 fe ζ _ (fun k => (γ k).1.1) _ γ2)
  refine ⟨fun j => V₀ (z j), fun j => (V₀ _).2, fun j n => ?_⟩
  obtain ⟨P, P1, Q, Q1, P0, Q0, q⟩ := hz j n
  obtain ⟨_, ⟨b, rfl⟩, y⟩ := k2_ind j_l1 hp (V j).2.1 L (isCompact_range (((continuousOn_univ.1 hl.1.2.1).comp continuous_fst).add ((continuousOn_univ.1 hb₀.1.2.1).comp continuous_snd))) P1 Q1 P0 Q0
    (fun s => u l (A₀.π (g₀ s (z j))) + -l (A.π (g s j)) + -u l (A₀.π (g₀ s (z n))) + l (A.π (g s n))) ⟨T, fT, fun s o => by
      have := map_mul_mul_eq_expSeries_mul_of_cross_eq (seriesGaloisRingEquiv (X.res s)) (cyclotomicScalar_ne_zero (X.res s)) (f := 1) (f' := 1) (by simpa only [one_mul, mul_one, map_one, smul_eq_C_mul, mul_comm (C _)] using q ⟨s, o⟩)
      simp only [one_mul] at this
      exact this⟩
  refine ⟨b.1, b.2, k2_nr.2 (((k2_nr.1 y).and (k2_nr (R := (· ∈ X.PointwiseFixingSubgroup T)).1 ⟨T, fT, fun _ => id⟩)).mono fun s ⟨y, o⟩ v v' b => ?_)⟩
  rw [k2_pi A₀ (b 0).1 (g1 s o (z j)).1 ((b 0).2.1.symm.trans (g2 s o _)), k2_pi A₀ (b 1).1 (g1 s o (z n)).1 ((b 1).2.1.symm.trans (g2 s o _)),
    k2_pi A (b 0).2.2.1 (g3 s o j).1 ((b 0).2.2.2.symm.trans (g4 s o _)), k2_pi A (b 1).2.2.1 (g3 s o n).1 ((b 1).2.2.2.symm.trans (g4 s o _)), ← y, sub_eq_add_neg, sub_eq_add_neg]
end ProPGrothendieck.HyperbolicCurves

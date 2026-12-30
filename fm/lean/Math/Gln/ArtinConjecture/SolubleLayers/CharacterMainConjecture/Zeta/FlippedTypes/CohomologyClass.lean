import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MixedPlaces.Completions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KroneckerClass

namespace ArtinSoluble.C.Zeta.Flip
open Z PadicHodge Rec
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {ι : Type} [Fintype ι]
  (F : IntermediateField ℚ Qb) [NumberField F] {n : ℕ} {σ : Fin (n + 1) → GQ}

theorem MixedPlaces.vec_eq (L : Leg p) (z : P.Roots p) {χ l} (h : L.Crit χ l) (j : ℤ) : ∃ Ψ, Rec.IsSchwartz Ψ ∧
    (∀ y, Ψ y = if ‖y‖ = ‖L.U.π‖ ^ (-j) then algChar l y / χ.on L.A.art y else 0) ∧
    L.vec z χ l j = L.G.bracket z (Rec.emb L.K ∘ L.s) L.v Ψ l := by
  have ok := L.base.fractionHypotheses_smooth h.1 fun i => (h.2 _).2 ⟨i, rfl⟩
  have a0 := zpow_ne_zero j L.U.ne
  rw [Leg.vec, zpow_neg, ← norm_zpow]; generalize L.U.π ^ j = a at a0; generalize χ.on L.A.art = χ at ok
  have ok' : L.G.FractionHypotheses (Rec.emb L.K ∘ L.s) L.v (fun x => onUnits (smooth χ l) (a * x)) l :=
    ⟨L.base, ⟨ok.schwartz.smooth.comp_continuous (continuous_const_mul a), ok.schwartz.compact.comp_homeomorph (.mulLeft₀ a a0)⟩,
      ok.pos, .inl (by simp [onUnits])⟩
  refine ⟨(χ a / algChar l a) • fun x => onUnits (smooth χ l) (a * x),
    ⟨ok'.schwartz.smooth.comp (χ a / algChar l a * ·), ok'.schwartz.compact.comp_left (g := (χ a / algChar l a * ·)) (mul_zero _)⟩, fun y => ?_, ?_⟩
  · have := (map_ne_zero χ).2 a0
    have : algChar l a ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((map_ne_zero τ).2 a0)
    simp only [Pi.smul_apply, onUnits, smooth, norm_mul, mul_comm ‖a‖, mul_eq_one_iff_eq_inv₀ (norm_ne_zero_iff.2 a0), map_mul, LF.algChar_mul, inv_div, smul_eq_mul]
    split_ifs; exacts [by field_simp, mul_zero _]
  · simp only [Cover.bracket, map_smul, CoverLemmas.act_frac ok a0, CoverLemmas.frac_smul ok', smul_smul]; congr 1; ring

theorem MixedPlaces.on_eq {K 𝒢 : Type} [NormedField K] [CommGroup 𝒢] [TopologicalSpace 𝒢] (χ η : Rec.Char p 𝒢) (art : Kˣ →ₜ* 𝒢) (x : K) :
    Rec.Char.on (η / χ) art x = η.on art x / χ.on art x ∧ χ.on art x ∈ Set.range (algebraMap (PadicAlgCl p) _) := by
  obtain rfl | h := eq_or_ne x 0
  · exact ⟨by simp, 0, by simp only [map_zero]⟩
  have (χ : Rec.Char p 𝒢) : χ.on art x = algebraMap (PadicAlgCl p) _ (χ (art (.mk0 x h))) := by simp [Rec.Char.on, h]; rfl
  simp only [this]; exact ⟨by rw [← map_div₀, ← Units.val_div_eq_div_val]; rfl, _, rfl⟩

set_option maxHeartbeats 1000000 in
open Classical in
theorem exists_class (h : IsFlip t star) (le : grp F ≤ t.k) (mu : ∃ ζ : F, IsPrimitiveRoot ζ p) (hσ : t.IsEnum (grp F) σ) (g : ι → GQ)
    (mem : ∀ i, B.inducedPlace (g i) ∈ t.mixed) (bij : ∀ v ∈ t.mixed, ∃! i, pl F v = pl F (B.inducedPlace (g i))) (z : P.Roots p) :
    ∃ (L : ι → Leg p) (e : ∀ i, F →+* (L i).K) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] E)
      (u : (GQ → ℤ) → ℂ_[p]) (μ : (∀ i, Rec.Pole p (Fin (L i).m)) → (F × F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]),
    (∀ i, (L i).IsAt t star (grp F) (g i)) ∧ (∀ i x, (e i x : PadicAlgCl p) = B.emb (g i) x) ∧ Mix.IsWtUnit u ∧
    ∀ f, IsCts (pl F '' t.conn) (pl F '' (t.conn \ t.mixed)) (pl F '' ({v | v.char = p} \ t.conn)) f →
      (∀ a, (∀ r : ℝ, (∀ x, ‖f x‖ ≤ r) → ‖μ a f‖ ≤ r) ∧ ((∀ x, f x ∈ CompletedUnramifiedIntegers p E) → μ a f ∈ CompletedUnramifiedIntegers p E)) ∧
      ∀ (k : GQ → ℤ) (ψ : ∀ i, Rec.Char p (L i).𝒢) (l : ∀ i, Emb p (L i).K → ℤ) (j : ι → ℤ) (γ : Fˣ)
        (φ : F × UnitsAt (pl F '' B.P star) → ℂ), t.Crit k → (∀ a, ∀ b ∈ grp F, k (a * b) = k a) →
        (∀ i, HasIntegerWeights ((ψ i).on (L i).A.art) (l i)) →
        (∀ i s, l i (Rec.emb _ s) = if B.inducedPlace (g i) ∈ B.P star then 1 - k (g i * B.loc (g i) s) else k (g i * B.loc (g i) s)) →
        γ ∈ UnitsAt (pl F '' ({v | v.char = p} \ t.mixed)) →
        (∀ i, ‖e i γ‖ = ‖(L i).U.π‖ ^ if B.inducedPlace (g i) ∈ B.P star then j i else -j i) →
        IsTest _ ∅ 0 φ → (∀ x, φ x ≠ 0 → ∀ v ∈ pl F '' B.P !star, v.valuation F x.1 = 1) →
        (∀ (x : F) (y : UnitsAt (pl F '' B.P star)), (∀ v ∈ pl F '' B.P !star, v.valuation F x = 1) →
          B.ι (φ (x, y)) * ∏ i, (if B.inducedPlace (g i) ∈ B.P star then Rec.Char.on ((L i).A.eps / ψ i) (L i).A.art (e i (γ * y.1))
            else (ψ i).on (L i).A.art (e i (γ * x))) =
          f (γ * x, γ * y.1) * ∏ᶠ a : GQ ⧸ grp F, B.ι (Zeta.emb F a.out (if a.out ∈ B.type star then y.1 else x)) ^ k a.out) →
        let w := fun i => (k (σ i) - 1).toNat
        let w' := fun i => (-k (Qb.conj * σ i)).toNat
        (∀ a : UnitsAt (pl F '' B.P star), a.1 ∈ UnitsAt .univ → invMon (Zeta.emb F ∘ σ) w w' a.1 • pull a φ = φ) →
        ∃ v, IsHecke _ (Zeta.emb F ∘ σ) w w' φ v ∧ pair (μ · f) (fun i => (L i).vec z (ψ i) (l i) (j i)) = u k * B.ι v *
          ∏ i, (w i).factorial / t.Ω (σ i) ^ (w i + 1) * (B.ι (2 * Real.pi * Complex.I) / t.Ω (σ i)) ^ w' i := by
  have gd := (MixedPlaces.good h).1
  obtain ⟨k, _, hk⟩ := exists_field (G := t.k) t.k.isOpen
  obtain ⟨_, _⟩ : ∃ _ : Algebra k F, IsScalarTower k F Qb := by
    have : k ≤ F := by rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.le_iff_le]; exact le.trans hk.ge
    let a := (IntermediateField.inclusion this).toRingHom.toAlgebra; exact ⟨a, .of_algebraMap_eq fun _ => rfl⟩
  obtain ⟨D, -⟩ := K.Make.boundary z
  obtain ⟨X, f₀, T, d⟩ := MixedPlaces.exists_dat h hk D
  obtain ⟨κ, _, _, _, ⟨L₀⟩⟩ := K.Make.cover D T.seven d.two
  obtain ⟨cs, hT⟩ := K.flipCocycle T L₀
  have C (i) := (MixedPlaces.nonempty_loc (B := B) (F := F) (g i)).some
  obtain ⟨S⟩ := d.nonempty_pls_of_mixed C cs mem bij
  obtain ⟨w₁, w₂, sub, St⟩ := d.setup cs S gd le hσ
  obtain ⟨m, G, s, v, E, fin, u, c, μ, base, ind, ty, u1, c1, H⟩ := St.exists_class hT z
  have oP : _ = pl F '' B.P star := (MixedPlaces.placesOver_eq_image d.rep.conn).1
  have oC : _ = pl F '' t.conn := (MixedPlaces.placesOver_eq_image (d.rep' cs).conn).1
  rw [show ThetaClass.ov F (X.conn \ (T.cm cs 0).mixed) = ThetaClass.ov F X.conn \ ThetaClass.ov F (T.cm cs 0).mixed from rfl, oC, oP, (MixedPlaces.placesOver_eq_image (d.rep' cs).mixed).1,
    d.conn, Set.image_union, d.rep.ι] at H
  have oE : pl F '' ({v | v.char = p} \ t.conn) = .range S.pl \ (pl F '' B.P star ∪ pl F '' t.mixed) := by
    rw [MixedPlaces.image_diff (W := t.conn) (MixedPlaces.placesOver_eq_image (d.rep' cs).conn).2, S.above, d.conn, Set.image_union]
  rw [oE] at sub
  choose 𝒢 _ _ _ A using fun i => exists_ab (K := (C i).K) B.odd ⟨_, mu.choose_spec.map_of_injective (C i).j.injective⟩
  let L (i) : Leg p := ⟨(C i).K, 𝒢 i, (A i).some, (LF.nonempty_unif (p := p) (K := (C i).K)).some, m i, G i, s i, v i, base i, f₀, ind i⟩
  have sd (i) : S.v i ∈ pl F '' B.P star ↔ B.inducedPlace (g i) ∈ B.P star := by rw [S.v_eq, S.memP]
  have pc (i : ι) (τ) : S.pl ((C i).cx τ) = S.v i := (S.conto i _).2 ⟨τ, rfl⟩
  have isAt (i) : (L i).IsAt t star (grp F) (g i) := ⟨(C i).field, fun a => (ty i _).trans <| by
    have e := d.sg S ((C i).cx (Rec.emb _ a)); rw [pc, sd] at e
    rw [← (d.rep' cs).mem, ← MixedPlaces.res_emb (F := F), ← (C i).emb, ← propext e]
    change ThetaClass.res k ((C i).cx (Rec.emb _ a)) = _ ↔ _
    generalize ThetaClass.res k ((C i).cx (Rec.emb _ a)) = τ
    have h1 := T.mem 0; have h2 := X.type (T.τ true 0)
    have : τ ∈ (T.cm cs 0).Φ ↔ _ := MixedPlaces.mem_flip
    rw [this]; clear * - h1 h2; by_cases m : τ ∈ X.Φ <;> simp only [m, decide_true, decide_false, T.conj] <;> grind⟩
  choose a ha using emb_onto F
  have c0 (i : ι) (τ) : c i τ ≠ 0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one (c1 i τ))
  refine ⟨L, fun i => (C i).j, E, fin, fun k => u / ∏ i, ∏ τ, c i τ ^ S.wt (k ∘ a) ((C i).cx τ), fun a => μ a ∘ₗ S.four, isAt, fun i => (C i).coe,
    ⟨fun _ => by simp [u1, c1], fun k k' => ?_⟩, fun f hf => ?_⟩
  · simp only [div_mul_div_comm, ← Finset.prod_mul_distrib, ← zpow_add₀ (c0 _ _)]
    refine congrArg _ (Fintype.prod_congr _ _ fun i => Fintype.prod_congr _ _ fun τ => congrArg _ ?_)
    simp only [MixedPlaces.Places.wt, Function.comp_apply, Pi.add_apply, Pi.zero_apply]; split_ifs <;> ring
  rw [oE, d.conn, Set.union_diff_right, MixedPlaces.image_diff S.memM, Set.image_union] at hf
  refine ⟨fun α => ?_, fun kk ψ l j γ φ crit inv wts hl hγ nγ hφ sup eq => ?_⟩
  · obtain ⟨b1, b2⟩ := (H _ (MixedPlaces.isCts_smul (S.isMixedContinuous_fourier hf) 1 sub)).1 α
    rw [one_smul] at b1 b2
    refine ⟨fun r hr => b1 r fun x => ?_, fun hr => b2 fun x => ?_⟩ <;> rw [S.four_apply] <;> specialize hr (x.1, x.2⁻¹) <;> by_cases e : f (x.1, x.2⁻¹) = 0
    · rwa [e, mul_zero, ← e]
    · rwa [norm_mul, S.norm_N hf e, one_mul]
    · rwa [e, mul_zero, ← e]
    obtain ⟨b, hb⟩ := S.N_mem x.2⁻¹
    exact (CompletedUnramifiedIntegers p E).mul_mem ⟨subset_closure (Subring.subset_closure (.inl ⟨Rec.emb E 1, _, (AlgHom.commutes _ b).trans hb⟩)), (S.norm_N hf e).le⟩ hr
  intro w w' un
  have ke (b) : (kk ∘ a) (Zeta.emb F b) = kk b := by
    rw [Function.comp_apply, ← inv _ _ ((emb_eq_iff F).1 (ha (Zeta.emb F b))), mul_inv_cancel_left]
  beta_reduce; generalize kk ∘ a = k' at ke
  have cr (i) : (L i).Crit (ψ i) (l i) := ⟨wts i, (emb_surjective (K := (L i).K)).forall.2 fun b => by
    rw [(isAt i).type, hl, ← crit]; split_ifs with m <;> simp only [m, not_true, not_false_iff, iff_true, iff_false]; omega⟩
  obtain rfl : l = fun i τ => S.wt k' ((C i).cx τ) := funext fun i => funext ((emb_surjective (K := (C i).K)).forall.2 fun b =>
    (hl i b).trans (by simp only [MixedPlaces.Places.wt, pc, sd]; rw [(C i).emb, ke]))
  choose Ψ Ψ1 Ψ2 Ψ3 using fun i => MixedPlaces.vec_eq (L i) z (cr i) (j i)
  let e (τ) := (k' τ - 1).toNat + (-k' τ).toNat
  have k1 (i) := (crit _).2 (hσ.mem i)
  have k2 (i) : ¬ 1 ≤ kk (Qb.conj * σ i) := fun h => (gd.conj_mem _).1 ((crit _).1 h) (hσ.mem i)
  have e1 : e ∘ Zeta.emb F ∘ σ = w := funext fun i => by have := k1 i; simp only [e, w, Function.comp_apply, ke]; omega
  have e2 : (fun i => e (NumberField.ComplexEmbedding.conjugate ((Zeta.emb F ∘ σ) i))) = w' :=
    funext fun i => by have := k2 i; simp only [e, w', Function.comp_apply, MixedPlaces.conj_emb, ke]; omega
  rw [MixedPlaces.image_diff S.memM, S.above] at hγ
  rw [MixedPlaces.P_not, MixedPlaces.image_diff S.memP, S.above] at sup eq
  obtain ⟨g₁, g₂, g1, g2, g3, g4, g5, g6⟩ := S.split (k := k') (a := e) (χ := fun i => (ψ i).on (L i).A.art) (Ψ := Ψ) hf
    ((emb_onto F).forall.2 fun b m => by
      rw [S.placeEmbedding, S.memM] at m
      simp only [e, MixedPlaces.Places.wt, S.placeEmbedding, S.memP, MixedPlaces.mem_P, ← d.ord b m, ← crit b, ke]; split_ifs <;> omega)
    (fun i => (L i).A.epsArtin) (fun i y => (Ψ2 i y).trans (if_congr (Eq.congr_right (by
      have : ‖(C i).j γ‖ = _ := nγ i
      simp only [MixedPlaces.sel, sd]; split_ifs at this ⊢
      exacts [by rw [map_inv₀, norm_inv, this, zpow_neg], this.symm])) rfl rfl)) hγ sup
    (fun x y hx => by
      refine Eq.trans (congrArg _ (Fintype.prod_congr _ _ fun i => ?_)) ((eq x y hx).trans (congrArg _ ?_))
      · simp only [sd, (MixedPlaces.on_eq _ _ _ _).1]
      rw [← finprod_eq_prod_of_fintype]
      refine finprod_eq_of_bijective (fun b => Zeta.emb F b.out) ⟨fun b b' e => by simpa using QuotientGroup.eq.2 ((emb_eq_iff F).1 e),
        (emb_onto F).forall.2 fun b => ⟨b, (emb_eq_iff F).2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))⟩⟩ fun b => ?_
      simp only [MixedPlaces.sel, S.placeEmbedding, S.memP, MixedPlaces.mem_P, ke]) hφ (fun i => (Ψ1 i).smooth) fun i x => h.1.range.ge (MixedPlaces.on_eq _ 1 _ _).2
  have := (H _ (MixedPlaces.isCts_smul (S.isMixedContinuous_fourier hf) _ sub)).2 e Ψ (fun i τ => S.wt k' ((C i).cx τ)) γ g₁ g₂ Ψ1 (fun i => (cr i).2)
    (fun i τ => by simp only [e, MixedPlaces.Places.wt]; split_ifs <;> omega) (fun v m => hγ v ⟨(sub m).1, (sub m).2 ∘ .inr⟩)
    (fun x => by simp only [g1, MixedPlaces.Places.mix, MixedPlaces.sel, sd, decide_eq_true_eq])
    (fun x => (g2 x).trans (by simp only [map_mul, map_prod, map_pow, MixedPlaces.Places.mon, MixedPlaces.sel, ← d.sg S, ← d.mx S, not_exists])) g3 g4 g5 φ g6 hφ
  rw [e1, e2] at this
  obtain ⟨y, y1, y2⟩ := this un
  have im : (∏ τ, τ γ ^ k' τ)⁻¹ = invMon (Zeta.emb F ∘ σ) w w' γ := by
    rw [← (gd.bijective F le hσ).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Fintype.prod_congr _ _ fun i => ?_
    have h1 : k' (Zeta.emb F (σ i)) = (w i + 1 : ℕ) := by have := k1 i; simp only [w, ke]; omega
    have h2 : k' (NumberField.ComplexEmbedding.conjugate (Zeta.emb F (σ i))) = -(w' i : ℤ) := by have := k2 i; simp only [w', MixedPlaces.conj_emb, ke]; omega
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, h1, h2, zpow_neg, zpow_natCast, mul_inv_rev, inv_inv]; rfl
  have ne : B.ι (ThetaClass.nrm (pl F '' B.P star) γ / ∏ τ, τ γ ^ k' τ) ≠ 0 := (map_ne_zero _).2 (div_ne_zero
    (finprod_mem_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun v _ => zpow_ne_zero _ (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)))
    (Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((map_ne_zero τ).2 γ.ne_zero)))
  have Ω (i) : (T.cm cs 0).Ω ⟨_, St.mem i⟩ = t.Ω (σ i) :=
    (congrArg _ (Subtype.ext (MixedPlaces.res_emb _))).trans (d.Ω cs _ (((d.rep' cs).mem _).2 (hσ.mem i)))
  have lin (r : ℂ_[p]) (α) : pair (μ · (r • S.four f)) α = r * pair (μ · (S.four f)) α := by
    simp only [pair, map_smul, smul_eq_mul, mul_left_comm _ r, tsum_mul_left]
  rw [← im, ← div_eq_mul_inv, map_mul B.ι _ y, lin] at y2
  simp only [Ω, show ∀ i, e ((Zeta.emb F ∘ σ) i) = w i from congrFun e1] at y2
  have key {c r x y q : ℂ_[p]} (h : c * (r * x) = u * (r * y) * q) (r0 : r ≠ 0) (c0 : c ≠ 0) : x = u / c * y * q := by
    clear * - h r0 c0; field_simp at h ⊢; linear_combination h
  rw [funext Ψ3]
  exact ⟨y, y1, key y2 ne (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (c0 i τ))⟩

end ArtinSoluble.C.Zeta.Flip

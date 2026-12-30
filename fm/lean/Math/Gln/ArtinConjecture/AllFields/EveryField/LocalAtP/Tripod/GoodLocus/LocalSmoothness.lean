import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.LocalSecondCohomology
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.GoodLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function IsLocalRing
open scoped Classical
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {O Λ B R U L J κ : Type} [CommRing O] [CommRing Λ] [CommRing B] [CommRing R] [CommRing U] [CommRing L] [Field κ]
  [Fintype J] {d : Exp J n} {Z : Set (Fin n ⊕ J)} {π : Equiv.Perm (Fin (n + 1))}

variable (Z π) in
def eqs (P : Loc D.K n R) (l : J → R) : Ideal R := .span (Sum.elim P.t l '' Z) ⊔ .span {P.w} ⊔
  (⨆ (v : WildPrime D.K) (g) (i) (k) (_ : Out (up v.1) i k), .span {(P.c v g).y (π i) (π k)}) ⊔ ⨆ (v) (g) (i), .span {(P.c v g).y i i - P.δ v g i}

theorem eqs_le_ker_iff [Algebra O R] [Algebra O U] {P : Loc D.K n R} {l : J → R} (f : R →ₐ[O] U) :
    eqs Z π P l ≤ RingHom.ker f ↔ (∀ q ∈ Z, f (Sum.elim P.t l q) = 0) ∧ Flagged π (P.map f) := by
  simp only [eqs, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
  rw [Ideal.span_le, Set.image_subset_iff]
  exact ⟨fun ⟨⟨⟨b, c⟩, t⟩, h⟩ => ⟨b, c, t, h⟩, fun ⟨b, c, t, h⟩ => ⟨⟨⟨b, c⟩, t⟩, h⟩⟩

theorem map_localEquations [Algebra O R] [Algebra O U] {P : Loc D.K n R} {l : J → R} (f : R →ₐ[O] U) : (eqs Z π P l).map f = eqs Z π (P.map f) (f ∘ l) := by
  simp only [eqs, Ideal.map_sup, Ideal.map_iSup, Ideal.map_span, Set.image_singleton, map_sub, ← Set.image_comp]
  rw [Sum.comp_elim]; rfl

variable [IsCNL Λ] [IsCNL U] [IsCNL B] [IsCNL L] [Algebra B κ]

theorem lift_char (hp : (p : U) ∈ maximalIdeal U) {f : Λ →+* U} (o : Surjective f) {v : D.K.Prime} {δ : Dec v → U} (h : RankInduction₂.IsChar δ)
    (m : ∀ g, δ g - 1 ∈ maximalIdeal U) : ∃ δ' : Dec v → Λ, RankInduction₂.IsChar δ' ∧ ∀ g, f (δ' g) = δ g := by
  have := IsLocalHom.of_surjective f o
  obtain ⟨_, g, b⟩ := RankInduction₂.Fr.exists_basis v
  choose x e using fun i => o (δ (g i) - 1)
  obtain ⟨χ, -, c, k⟩ := b.ex (B := Λ) (fun u => hp (by simpa using u.map f)) x fun i u => m (g i) (e i ▸ u.map f)
  exact ⟨_, c, b.ext ⟨fun a b => (congrArg f (c.mul a b)).trans (f.map_mul _ _), c.cont.localHom f, fun a t => (congrArg f (c.tors a t)).trans f.map_one⟩ h
    fun i => (congrArg f (k i)).trans (by simp [e])⟩

theorem exists_lift_isFlaggedInOrder [Algebra Λ R] [Algebra Λ U] (ok : d.Ok) (hp : (p : U) ∈ maximalIdeal U) (o : Surjective (algebraMap Λ U)) {f : R →+* U} {φ : U →+* B} (lφ : IsLocalHom φ)
    {ε} (sm : EF.Smo.Small Λ B f ((algebraMap B κ).comp φ) ε) (inj : Injective (algebraMap B κ)) {X : Loc D.K n U} {t : Fin n → R} {l : J → R}
    (hX : IsPlainLocalData d D.K.G U X (f ∘ l)) (et : f ∘ t = X.t) (fl : Flagged π X) (m : ∀ a, X.co a ∈ maximalIdeal U) (ψ : ℤ_[p] →+* B)
    (av : ∀ v i k, i ≠ k → ∃ g, φ (X.δ v g i) ≠ ψ (eps p g.1.1) * φ (X.δ v g k)) :
    ∃ Y : Loc D.K n R, IsPlainLocalData d D.K.G Λ Y l ∧ Flagged π Y ∧ Y.t = t ∧ Y.map f = X := by
  have ch (v : WildPrime D.K) (i : Fin (n + 1)) : RankInduction₂.IsChar (X.δ v · i) := ⟨(hX.δ_mul v · · i), hX.δ_cont v i, (hX.δ_tors v · i)⟩
  choose δ hδ eδ using fun v i => lift_char hp o (ch v i) fun g => m (.par (.δ v g i))
  have chr (v : WildPrime D.K) (i : Fin (n + 1)) : LocTwo.Chr ⟨⟨fun g => φ (X.δ v g i), by simp [← fl.chr, hX.c_one]⟩, fun a b => by simp [hX.δ_mul]⟩ :=
    ⟨(hX.δ_cont v i).localHom φ, fun g => by simpa using map_nonunit φ (X.δ v g i - 1) (m (.par (.δ v g i)))⟩
  have ex (v : WildPrime D.K) : ∃ Y : Dec v.1 → Mat n R, (∀ i k, IsCont Λ (Y · i k)) ∧ (∀ g, (Y g).map f = (X.c v g).y) ∧ (∀ a b, Y (a * b) = scaledMul d t l (Y a) (Y b)) ∧
      (∀ g i k, Out (up v.1) i k → Y g (π i) (π k) = 0) ∧ ∀ g i, Y g i i = algebraMap _ _ (δ v i g) := by
    obtain ⟨h, ih, out⟩ : ∃ h : Fin (n + 1) → ℤ, Injective h ∧ ∀ i k, h (π k) < h (π i) ↔ Out (up v.1) i k :=
      ⟨fun i => if up v.1 then (π.symm i).1 else -(π.symm i).1, fun i k e => π.symm.injective (by dsimp only at e; split_ifs at e <;> omega),
        fun i k => by simp only [Out, π.symm_apply_apply]; split_ifs <;> omega⟩
    have tX (g : Dec v.1) : ∀ i k, h k < h i → (X.c v g).y i k = 0 := π.surjective.forall₂.2 fun i k l => fl.tri v g i k ((out i k).1 l)
    have hw : LocTwo.Consts (scaledStructureConst d t l) := ⟨(TwistedMatrixFreeness.tw ok t l).c_left, (TwistedMatrixFreeness.tw ok t l).c_right, ok.scaledStructureConst_assoc⟩
    obtain ⟨Y, cY, fY, eY, mY⟩ := LocTwo.lift_blocks sm hw ih (β := h) (fun _ _ => id) (X := fun g i k => (X.c v g).y i k)
      (Z := fun g i k => if i = k then algebraMap _ _ (δ v i g) else 0) (fun i k => (EF.Smo.cont_of_onto o).1 (hX.c_cont v i k))
      (fun i k => by by_cases e : i = k <;> simp only [e, if_true, if_false]; exacts [(hδ v k).cont.algebraMap R, .const 0])
      (fun a b i k => by simp only [hX.c_mul, dmul_apply_eq_sum, ← et, Smo.map_scaledStructureConst₂])
      (fun a b i k => by by_cases e : i = k <;> simp [e, hw.left, (hδ _ _).mul]) (fun g i k l => by rw [tX g i k l, map_zero])
      (fun g i k l => if_neg (ne_of_apply_ne h l.ne'))
      (fun g i k l => by split_ifs with e; exacts [by rw [← e, sm.alg, eδ, fl.chr], by rw [map_zero, tX g i k (l.lt_of_ne' (ih.ne e))]])
      fun i k l => by
        simp only [fl.chr]
        exact LocTwo.noExt (by simpa using map_nonunit φ _ hp) ψ (chr v i) (chr v k) D.f1 v.2 inj (av v i k (ne_of_apply_ne h l.ne))
    exact ⟨fun g => .of (Y g), cY, fun g => Matrix.ext (fY g), fun a b => Matrix.ext (mY a b),
      fun g i k o => (eY g _ _ ((out i k).2 o).le).trans (if_neg (ne_of_apply_ne h ((out i k).2 o).ne')), fun g i => (eY g i i le_rfl).trans (if_pos rfl)⟩
  choose Y cY fY mY tY dY using ex
  refine ⟨⟨⟨0, fun v g i => algebraMap _ _ (δ v i g)⟩, t, fun v g => ⟨Y v g, 0⟩⟩, ⟨fun v a b i => by simp [(hδ v i).mul], fun v i => (hδ v i).cont.algebraMap R,
    fun v g i t => by simp [(hδ v i).tors g t], fun _ _ => rfl, fun v => ?_, mY, cY, fun v m => ?_⟩, ⟨rfl, tY, dY⟩, rfl, ?_⟩
  · have := sm.isLocalHom
    obtain ⟨z, e⟩ := ok.unit_of_map (t := t) (l := l) (y := Y v 1) f (by rw [fY, hX.c_one]; exact ok.unit_one)
    have := congrArg (scaledMul d t l · z) (mY v 1 1)
    simpa only [mul_one, ok.assoc, e, ok.mul_one] using this.symm
  · have b := base_eq_of_carry m
    have u := (LocalAtP.carry_spec v).1
    rw [show carry D v = 1 from if_pos b]
    generalize base D v = w at b u
    subst b
    intro g h e
    obtain rfl : g = h := Subtype.ext (Subtype.ext (by rwa [mul_one, one_mul] at e))
    exact ⟨(star_of_mem (one_mem _)).symm, by rw [if_pos u]⟩
  show RankInduction₂.Loc.mk (RankInduction₂.Par.mk ..) .. = ⟨⟨X.w, X.δ⟩, X.t, X.c⟩
  rw [RankInduction₂.Loc.mk.injEq, RankInduction₂.Par.mk.injEq]
  exact ⟨⟨f.map_zero.trans fl.w.symm, funext₃ fun v g i => (sm.alg _).trans (eδ v i g)⟩, et,
    funext₂ fun v g => El.ext (fY v g) (by rw [hX.c_e]; exact funext fun _ => f.map_zero)⟩

variable [IsScal p O] [Algebra O B] [Algebra O U] [Algebra O L]

section
variable (O D)
def pv : Fin n ⊕ J → PlainLocalUniversalRing O D J n := Sum.elim (uQ O D J n).t fun a => Ser.X O (.inr a)
variable (d Z π)
def floc : Ideal (PlainLocalUniversalRing O D J n) := plainLocalIdeal O D d D.K.G ⊔ eqs Z π (uQ O D J n) fun a => Ser.X O (.inr a)
def nonvanishingParameterHom : Ser O ↥Zᶜ →ₐ[O] PlainLocalUniversalRing O D J n := Ser.ev O fun q => pv D O q.1
end

theorem pars_X_eq_pv (q) : nonvanishingParameterHom D O Z (Ser.X O q) = pv D O q.1 := Ser.ev_X (by rintro ⟨q | q, _⟩ <;> exact Ser.X_mem _) q

theorem floc_le_iff (ok : d.Ok) (u : PlainLocalUniversalRing O D J n →ₐ[O] U) [IsLocalHom u] : floc D O d Z π ≤ RingHom.ker u ↔
    (IsPlainLocalData d D.K.G U ((uQ O D J n).map u) fun a => u (Ser.X O (.inr a))) ∧ (∀ q ∈ Z, u (pv D O q) = 0) ∧ Flagged π ((uQ O D J n).map u) := by
  rw [floc, sup_le_iff, Std.plainLocalIdeal_le ⟨ok, .inl rfl⟩, eqs_le_ker_iff]; rfl

set_option maxHeartbeats 400000 in
theorem jacobian (ok : d.Ok) (u : PlainLocalUniversalRing O D J n →ₐ[O] U) (ou : Surjective u) (ku : RingHom.ker u = floc D O d Z π) (w : Ser O ↥Zᶜ →ₐ[O] L) (ow : Surjective w)
    (g : L →+* U) (gw : ∀ a, g (w a) = u (nonvanishingParameterHom D O Z a)) (φ : U →ₐ[O] B) (oφ : Surjective φ) [IsDomain B] {𝔭 : Ideal (PlainLocalUniversalRing O D J n)} (k : ∀ a, φ (u a) = 0 → a ∈ 𝔭)
    (av : (uQ O D J n).Avoids O 1 𝔭) : Jacobian g (RingHom.ker φ.toRingHom) := by
  have lu : IsLocalHom u := ⟨(IsLocalHom.of_surjective u.toRingHom ou).1⟩
  have lw : IsLocalHom w := ⟨(IsLocalHom.of_surjective w.toRingHom ow).1⟩
  have gO (a : O) : g (algebraMap _ _ a) = algebraMap _ _ a := by simpa using gw (algebraMap _ _ a)
  obtain ⟨hX, zX, fl⟩ := (floc_le_iff ok u).1 ku.ge
  refine EF.Smo.jacobian_of_lift (κ := FractionRing B)
    (ou.forall.2 fun a => ⟨algebraMap _ _ (Ser.const O a), fun h => Ser.sub_const_mem_max a (lu.1 _ (by rwa [map_sub, u.commutes, ← gO]))⟩)
    oφ fun Λ R _ _ _ _ _ j f ε o ej sm => ?_
  have lj : IsLocalHom j := ⟨ow.forall.2 fun a h => ((lu.1 _ (by rw [← gw, ← ej]; exact h.map _)).of_map (nonvanishingParameterHom D O Z) a).map w⟩
  obtain ⟨τ, τ0, τ1⟩ : ∃ τ : Fin n ⊕ J → R, (∀ q ∈ Z, τ q = 0) ∧ ∀ q : ↥Zᶜ, τ q = algebraMap _ _ (j (w (Ser.X O q))) :=
    ⟨fun q => if h : q ∈ Z then 0 else algebraMap _ _ (j (w (Ser.X O ⟨q, h⟩))), fun _ h => dif_pos h, fun q => dif_neg q.2⟩
  have fτ (q : Fin n ⊕ J) : f (τ q) = u (pv D O q) := by
    by_cases h : q ∈ Z
    exacts [by rw [τ0 q h, zX q h, map_zero], by rw [τ1 ⟨q, h⟩, sm.alg, ej, gw, pars_X_eq_pv]]
  obtain ⟨Y, hY, flY, tY, fY⟩ := exists_lift_isFlaggedInOrder (X := (uQ O D J n).map u) (t := fun a => τ (.inl a)) (l := fun a => τ (.inr a)) ok (Smo.p_mem u) o
    (.of_surjective φ.toRingHom oφ) sm (IsFractionRing.injective _ _) (by simp only [comp_def, fτ]; exact hX) (funext fun a => fτ (.inl a)) fl (Pl.uQ_map_co_mem_maximalIdeal u)
    ((algebraMap O B).comp (padicIntHom p O)) fun v i l ne => (av v ne).imp fun g h e => h (k _ (by
      simp only [map_sub, map_mul, epow, AlgHom.commutes, zpow_one]; exact sub_eq_zero.2 e))
  obtain ⟨C, fin, _, lC, uC, mC⟩ := sm.exists_sub o hY.fg
  obtain ⟨_, eO⟩ : ∃ _ : Algebra O C, ∀ a, algebraMap O C a = algebraMap Λ C (j (algebraMap O L a)) :=
    ⟨((algebraMap Λ C).comp (j.comp (algebraMap O L))).toAlgebra, fun _ => rfl⟩
  have : IsLocalHom (algebraMap O C) := ⟨fun a h => by rw [eO, ← w.commutes] at h; simpa using (lw.1 _ (lj.1 _ (lC.1 _ h))).map (Ser.const O)⟩
  obtain ⟨c, ec⟩ : ∃ c : LCo D.K n ⊕ J → C, ∀ a, C.val (c a) = Sum.elim Y.co (fun a => τ (.inr a)) a :=
    ⟨fun a => ⟨_, mC _ (Submodule.subset_span ⟨a, rfl⟩)⟩, fun _ => rfl⟩
  have fc (a : LCo D.K n ⊕ J) : f (C.val (c a)) = u (Ser.X O a) := by
    rw [ec]; obtain a | a := a
    exacts [by rw [Sum.elim_inl, ← Rep.loc_co_map f, fY, Rep.loc_co_map, uQ, Rep.loc_co_of], fτ (.inr a)]
  have mc (a : LCo D.K n ⊕ J) : c a ∈ maximalIdeal C := fun h => Ser.X_mem (O := O) a (lu.1 _ (fc a ▸ (h.map C.val).map f))
  obtain ⟨z, zX⟩ : ∃ z : PlainLocalUniversalRing O D J n →ₐ[O] C, ∀ a, z (Ser.X O a) = c a := ⟨_, Ser.ev_X mc⟩
  have : IsLocalHom z := (Ser.isLocalHom_iff z).2 fun a => zX a ▸ mc a
  have ez : ((uQ O D J n).map z).map C.val = Y := by rw [uQ, Rep.loc_map_of, Rep.loc_map_of]; simp only [zX, ec]; exact Rep.loc_of_co Y
  have zτ : ∀ q, C.val (z (pv D O q)) = τ q :=
    Sum.rec (congrFun ((congrArg RankInduction₂.Loc.t ez).trans tY)) fun a => (congrArg C.val (zX (.inr a))).trans (ec _)
  have kz : floc D O d Z π ≤ RingHom.ker z := by
    rw [floc_le_iff ok]
    have m := Pl.uQ_map_co_mem_maximalIdeal z
    generalize (uQ O D J n).map z = W at ez m
    subst ez
    simp only [← zτ] at hY
    exact ⟨.of_maps (A := fun _ : Unit => Λ) ok (fun _ => C.val.toRingHom) (fun e => Subtype.ext (e ())) (fun c => EF.Smo.cont_of_sub C (c ())) (ok.locUnits m) fun _ => hY,
      fun q h => Subtype.ext ((zτ q).trans (τ0 q h)), Subtype.ext flY.w, fun v g i k o => Subtype.ext (flY.tri v g i k o), fun v g i => Subtype.ext (flY.chr v g i)⟩
  obtain ⟨s, es⟩ : ∃ s : U →+* C, ∀ a, s (u a) = z a :=
    ⟨u.toRingHom.liftOfSurjective ou ⟨z.toRingHom, ku.le.trans kz⟩, fun a => u.toRingHom.liftOfRightInverse_comp_apply _ _ _ a⟩
  refine ⟨C.val.toRingHom.comp s, C.toSubmodule, Module.Finite.iff_fg.1 fin, fun a => (s a).2, ou.forall.2 fun a => ?_, ow.forall.2 fun a => ?_⟩
  · rw [RingHom.comp_apply, es]
    exact Smo.ser_ext u.toRingHom (f.comp (C.val.toRingHom.comp z.toRingHom)) ⟨lu.1⟩ (fun a => by simp [eO, sm.alg, ej, gO]) (fun a => by simpa [zX] using fc a) a
  rw [RingHom.comp_apply, gw, es]
  refine congrArg Subtype.val (Smo.ser_ext ((algebraMap Λ C).comp (j.comp w.toRingHom)) (z.comp (nonvanishingParameterHom D O Z)).toRingHom ⟨fun _ h => lw.1 _ (lj.1 _ (lC.1 _ h))⟩
    (fun a => by simp [eO]) (fun a => Subtype.ext ?_) a)
  show C.val (z (nonvanishingParameterHom D O Z _)) = algebraMap Λ R (j (w _))
  rw [pars_X_eq_pv, zτ, τ1]

open Ideal.Quotient in
theorem smoothAt_floc (ok : d.Ok) {𝔭 : Ideal (PlainLocalUniversalRing O D J n)} (q : 𝔭.IsPrime) (l : floc D O d Z π ≤ 𝔭) (av : (uQ O D J n).Avoids O 1 𝔭) :
    SmoothAt (nonvanishingParameterHom D O Z) ⊥ (floc D O d Z π) 𝔭 := by
  have := Std.isCNL_quotient_plainLocalIdeal (O := O) (⟨ok, .inl rfl⟩ : Std D d D.K.G)
  have := EF.Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := plainLocalIdeal O D d D.K.G) (J := floc D O d Z π) le_sup_left l q
  have := EF.Smo.isCompleteNoetherianLocal_quotient_of_le l le_rfl q
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := ↥Zᶜ)
  have := isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  have : IsCNL (Ser O ↥Zᶜ ⧸ (⊥ : Ideal (Ser O ↥Zᶜ))) := Ser.isCompleteNoetherianLocal_series_quotient bot_ne_top
  refine ⟨this, q, l, bot_le, ?_⟩
  rw [← factor_ker l]
  exact jacobian ok (mkₐ O (floc D O d Z π)) mk_surjective (mkₐ_ker O _) (mkₐ O (⊥ : Ideal (Ser O ↥Zᶜ))) mk_surjective
    (Ideal.quotientMap _ (nonvanishingParameterHom D O Z).toRingHom bot_le) (fun _ => rfl) (factorₐ O l) (factor_surjective l) (fun a => eq_zero_iff_mem.1) av

theorem avoids_comap {U : Type} [CommRing U] [Algebra O U] [Algebra O R] {f : R →ₐ[O] U} {P : Loc D.K n R} {Q} (e : P.map f = Q) {𝔭 : Ideal U} (h : Q.Avoids O 1 𝔭) :
    P.Avoids O 1 (𝔭.comap f) := by
  subst e
  exact fun v i k ne => (h v ne).imp fun g h => by rwa [Ideal.mem_comap, map_sub, map_mul, epow, f.commutes]

theorem smoothAt_fl (ok : d.Ok) {S : D.K.Lev} {𝔭 : Ideal (PlainUniversalRing O D J n)} (s : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) 𝔭) (l : fl O S d Z π ≤ 𝔭)
    (av : (uP O D J n).Avoids O 1 𝔭) : SmoothAt ((plainLocalToUniversal O D J n).comp (nonvanishingParameterHom D O Z)) ⊥ (fl O S d Z π) 𝔭 := by
  have e : fl O S d Z π = plainSolutionIdeal O d D.K.G S ⊔ (eqs Z π (uQ O D J n) fun a => Ser.X O (.inr a)).map (plainLocalToUniversal O D J n) := by
    rw [map_localEquations, Smo.map_uQ_eq_uP_toLoc, show plainLocalToUniversal O D J n ∘ (fun a => Ser.X O (.inr a)) = (uP O D J n).l from funext fun a => Smo.plainLocalToUniversal_X (.inr a)]
    simp only [fl, eqs, parameters₂, sup_assoc]
  rw [e] at l ⊢
  have s := s.sup (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans l))
  exact s.comp (smoothAt_floc (π := π) ok (s.prime.comap _) (s.le.trans (Ideal.comap_mono l)) (avoids_comap Smo.map_uQ_eq_uP_toLoc av))

theorem reg_of_smooth {σ τ : Type} [Finite σ] [IsRegularLocalRing O] [IsCNL O] [IsDomain O] {f : Ser O σ →ₐ[O] Ser O τ} {I 𝔭} (s : SmoothAt f ⊥ I 𝔭) :
    RegAt I 𝔭 ∧ ∀ q, f (Ser.X O q) ∉ sat I 𝔭 := by
  obtain ⟨e, eX⟩ := Ser.exists_equiv (O := O) (σ := σ)
  have := s.prime
  refine ⟨s.regAt' (.of_ringEquiv ((RingEquiv.quotientBot _).trans e.toRingEquiv).symm), fun q m => ?_⟩
  obtain ⟨u, n, z⟩ := EF.Smo.sat_iff.1 (s.comap_sat.le (Ideal.mem_comap.2 m))
  have := congrArg e (Ideal.mem_bot.1 z)
  rw [map_mul, eX, map_zero] at this
  exact n ((map_eq_zero_iff e e.injective).1 (MvPowerSeries.X_mem_nonzeroDivisors.2 _ this) ▸ zero_mem _)

theorem plainLocalToUniversal_pv (q) : plainLocalToUniversal O D J n (pv D O q) = parameters₂ (uP O D J n) q := by cases q <;> exact Smo.plainLocalToUniversal_X _

end ArtinAllFields.EF.LocalAtP.TripodSolutions.GoodLocus

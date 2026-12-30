import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top SteinbergForms.Statement
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem core (ab : St_abs) (iw : IwahoriCosetRulesAllPlaces k) (nu' : St_nu k) (mt : St_match k) (te : St_test k) (li : St_like k) (cl : St_cls k) (sg : St_sign k) (fo : St_form k)
    (loc : Arcs.St_local k) {n ℓ : ℕ} {S : Finset (Pl k)} {D : Type} [DivisionRing D] [Algebra k D] (X : Model n S D) (ad : Admissible n k D)
    (hS : ∀ v, v ∈ S ↔ (ℓ : 𝓞 k) ∈ v.asIdeal) (ne : S.Nonempty) (h2 : ∀ v ∈ S, 2 ∉ v.asIdeal ∧ RamanujanBound.Change.SelfDual (RamanujanBound.Change.localAdditiveCharacter₂ 1 v))
    {α : Pl k → Fin n → ℂ} (h : Test n ℓ α) : OnAlgebra fun v => Finset.univ.val.map (α v) := by
  obtain ⟨φ, hφ, h0, hz, ⟨u, δ, ϖ, hu, hδ, hϖ, eq⟩, st⟩ := h
  have hn := ad.three_le
  have N := nu' n (by omega) S
  have C := adelicAnalysis_aux_three_holds k n
  have I := fun v => iw v n (by omega)
  have := N.locallyCompactBorelGroups.1
  have := N.locallyCompactBorelGroups.2
  replace hz := fun z => hz z trivial
  replace hu : u ∉ S := fun h => hu ((hS u).1 h)
  replace st := fun v hv => st v ((hS v).1 hv)
  have cz : ∀ t g, Commute (realScalarOfLogDet k n t) g := fun t => N.zz.2.2.2 _
  have cz' : ∀ z y, Commute (nu n S (blockScalarDiagonal n z)) y := fun z y => by obtain ⟨g, -, rfl⟩ := N.ovr.onto y; exact (N.zz.2.2.2 z g).map _
  have z0 : realScalarOfLogDet k n 0 = 1 := by simpa using (N.zz.2.1 0 0).symm
  let j : GL (Fin n) k × Multiplicative ℤ →* G k n := .mk' (fun p => rat p.1 * realScalarOfLogDet k n p.2.toAdd) fun p r => by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, map_mul, N.zz.2.1]; exact (cz _ _).symm.mul_mul_mul_comm ..
  let j' : Dˣ × Multiplicative ℤ →* AwayPartTimesOrders n S := .mk' (fun p => X.r (ofD k D p.1) * nu n S (realScalarOfLogDet k n p.2.toAdd)) fun p r => by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, map_mul, N.zz.2.1]; exact (cz' _ _).symm.mul_mul_mul_comm ..
  obtain ⟨ma, inj, dis, cpt⟩ := mt n (by omega) S D X j j' ne (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨⟨T₀, cu, sat⟩, m, hm, lev⟩ := id hφ
  obtain ⟨h, F, sd, hc, hs, h1, nz, ty, ⟨M, hM⟩, ko⟩ := te n (by omega) S j u δ ϖ φ (fun _ _ => rfl) hu hδ hϖ cu.1 h0 (fun _ => hz _) eq fun v hv => (st v hv).1
  have := sd.disc.countable
  have := dis.countable
  obtain ⟨T₁, far⟩ := cl.far n m hm
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl k), ∀ v ∉ T, v ∉ S ∧ v ∉ T₀ ∧ v ∉ T₁ ∧ ∀ y, h (nu n S y) ≠ 0 → gv v y ∈ KO v n :=
    ⟨S ∪ T₀ ∪ T₁ ∪ (eventually_cofinite.1 ko).toFinset, fun v hv => by simpa [not_or] using hv⟩
  have sub : S ⊆ T := fun v hv => by_contra fun h => (hT v h).1 hv
  have le : AwayCentralizerSubgroup n S T ≤ G1 n S := fun g hg => (N.mem g).2 fun v hv => ⟨0, by rw [(N.off g).2.2.1 hg.1 v hv, (I v).zero]; exact (I v).one⟩
  have hj : ∀ v ∉ T, ∀ x, finitePlaceEmbedding v x ∈ AwayCentralizerSubgroup n S T := fun v hv x => jFin_mem N sub (C.jF v x).1 fun w hw => (C.jF v x).2.2 w fun e => hv (e ▸ hw)
  have sa : ∀ {G' : Type} [Group G'] (ν : G k n →* G') w, Like (AwayCentralizerSubgroup n S T).subtype φ (ν.comp (AwayCentralizerSubgroup n S T).subtype) w → ∀ v ∉ T,
      RamanujanBound.Statement.HasSatake v (w ∘ ν) (α v) := fun ν w hw v hv => li n v φ _ _ (sat v (hT v hv).2.1) (hw.comp ((finitePlaceEmbedding v).codRestrict _ (hj v hv)))
  have ce : ∀ (y : (Ad k)ˣ) (hy : ∀ v ∈ S, pv v y.val = 1) g, φ (g * (AwayCentralizerSubgroup n S T).subtype ⟨_, scalarMatrix_mem_of_components_eq_one N T hy⟩) = φ g := fun y hy g =>
    (congrArg φ (N.zz.2.2.2 y g).eq.symm).trans (hz y g)
  have cv : ∀ w : G k n → ℂ, (∀ z g, w (blockScalarDiagonal n z * g) = w g) → ∀ (v : Pl k) z x, w (x * finitePlaceEmbedding v (blockScalarDiagonal n z)) = w x := fun w hw v z x => by
    obtain ⟨y, e⟩ := exists_localEmbedding_scalarMatrix_eq (n := n) v z; rw [e, ← (N.zz.2.2.2 y x).eq, hw]
  obtain ⟨P, Pi, hP, ζ, hζ, eP⟩ := exists_pi I (fun w => Arcs.InClass α w ∧ (∀ z g, w (blockScalarDiagonal n z * g) = w g) ∧ ∀ v ∈ S, Fix v (finitePlaceEmbedding v) (Steinberg.iwahoriSet₅ v n) w) S fun v hv => by
    obtain ⟨-, β, -, -, l⟩ := loc n (by omega) α φ hφ h0
    obtain ⟨g, l⟩ := l v
    obtain ⟨ζ, hζ, e⟩ := sg v n (by omega) α _ g φ (h2 v hv).2 l hφ h0 (cv φ hz v) (st v hv).1 (st v hv).2
    exact ⟨ζ, hζ, fun w hw => e w hw.1 (cv w hw.2.1 v) (hw.2.2 v hv)⟩
  have P1 := nu_fst N Pi fun v hv => by simpa only [ite_eq_right hv] using hP v
  have PS : ∀ v ∈ S, gv v P ∈ piI v n (-1) := fun v hv => by simpa only [ite_eq_left hv] using hP v
  have key := ab _ _ _ _ j j' _ F (nu n S) (G1 n S) (AwayCentralizerSubgroup n S T) (U1 n S) h P φ ζ N.ovr ma le ((N.mem P).2 fun v hv => ⟨_, PS v hv⟩)
    (fun y => Prod.ext (by simp [P1]) (mul_comm _ _)) sd hc hs inj dis cpt ?_ ?_ ⟨cu.1, cu.2, fun p g => ?_⟩ nz hζ ?_
  · obtain ⟨w, w0, wa, wt, wl⟩ := key
    refine fo n S D X w α ad (fun v hv => (h2 v hv).1) w0 wa.1 (fun δ y => ?_) (fun z y => ?_) ⟨M, fun κ hκ y => ?_⟩ ?_
    · simpa [j', z0] using wa.2.2 (δ, 1) y
    · obtain ⟨ξ, x, hx, e⟩ := N.approx z
      have e' : nu n S (blockScalarDiagonal n (Units.map (algebraMap k (Ad k)).toMonoidHom ξ)) = j' (Units.map (algebraMap k D).toMonoidHom ξ, 1) := by
        rw [← X.scal]; simp only [j', MonoidHom.mk'_apply, toAdd_one, Int.cast_zero, z0, map_one, mul_one]
        exact congrArg X.r (Units.ext ((Algebra.TensorProduct.includeRight (R := k) (A := Ad k) (B := D)).commutes ξ.val).symm)
      rw [e, mul_assoc, e', wa.2.2, (cz' x y).eq]; exact wl.fix _ (ce x hx) y
    · simpa using wt _ 1 (fun y => by rw [hM κ hκ, one_mul]) y
    · exact (T.eventually_cofinite_notMem.mono (sa _ w wl)).and (cl.ram n α φ hφ h0)
  · intro t a y hy ha ht
    have e := h1 _ ht
    rw [map_mul, Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, h1 a ha, nu_snd N fun v hv => (PS v hv).1,
      nu_snd N (g := y) (j := 0) fun v hv => by simp [(N.off y).2.2.1 hy.1 v hv], mul_one, mul_eq_one_iff_eq_inv] at e
    exact e.trans (funext fun _ => rfl)
  · intro y hy
    have hy' : h (nu n S y) ≠ 0 := fun e => hy (by simp [lift, e])
    obtain ⟨κ, κi, κv⟩ := C.ex 1 (fun v => if v ∈ T then 1 else gv v y) ((C.ae y).mono fun v hv => by split_ifs; exacts [one_mem _, hv])
    refine ⟨y * κ⁻¹, ⟨κ, jFin_mem N sub κi fun v hv => by rw [κv, ite_eq_left hv]⟩, by simp, lev κ (far κ κi (fun v hv => ?_) fun v => ?_), fun b => b.2.2 _ fun v hv => ?_⟩
    · rw [κv, ite_eq_left (by_contra fun h => (hT v h).2.2.1 hv)]
    · rw [κv]; split_ifs with hv; exacts [one_mem _, (hT v hv).2.2.2 y hy']
    · rw [map_mul, map_inv, κv, ite_eq_right (show v ∉ T from hv), mul_inv_cancel]
  · exact (congrArg φ (mul_assoc ..)).trans ((cu.3 p.1 _).trans (hz _ g))
  · intro w wa wt wl
    have inv : ∀ γ g, w (rat γ * g) = w g := fun γ g => by simpa [j, z0] using wa.2.2 (γ, 1) g
    have fx : ∀ κ ∈ G1 n S, (∀ y, h ((nu n S κ)⁻¹ * y) = h y) → ∀ g, w (g * κ) = w g := fun κ hκ e g => by
      simpa using wt κ 1 (lift_left _ hκ fun y => by rw [e, one_mul]) g
    refine eP w ⟨⟨⟨T, cl.cusp n w wa.1 wa.2.1 (converseParameterLists_cu_holds k n u δ ϖ w hδ hϖ wa.1 (fun γ g _ => inv γ g) fun c x g hx => ?_), sa (.id _) w wl⟩, ?_⟩,
      fun z g => ?_, fun v hv x hx => ?_⟩
    · refine wt _ _ (lift_left _ ((N.mem _).2 fun v hv => ⟨0, ?_⟩) (ty c x hx)) g
      rw [(C.jF u x).2.2 v fun e => hu (e ▸ hv), (I v).zero]; exact (I v).one
    · obtain ⟨m, hm, e⟩ := cl.near n _ (inter_mem (N.ovr.opn.mem_nhds (one_mem _)) (C.opn 1 M one_pos))
      exact ⟨m, hm, fun κ hκ => fx κ (e κ hκ).1.1 (hM κ ⟨by rw [(e κ hκ).2, Units.val_one, sub_self, norm_zero], (e κ hκ).1.2.2⟩)⟩
    · obtain ⟨ξ, x, hx, e⟩ := N.approx z
      obtain ⟨c, rfl⟩ : ∃ c, z = Units.map (algebraMap k (Ad k)).toMonoidHom ξ * x * c := ⟨_, (mul_inv_cancel_left _ z).symm⟩
      rw [scalarMatrix_mul₄, scalarMatrix_mul₄, map_mul, map_mul, mul_eq_left] at e
      rw [scalarMatrix_mul₄, scalarMatrix_mul₄, ← map_scalarMatrix, mul_assoc, mul_assoc, ← rat, inv, (N.zz.2.2.2 x _).eq, (N.zz.2.2.2 c _).eq]
      exact (wl.fix _ (ce x hx) _).trans (fx _ (dia_mem_G1_of_nu_eq_one (by omega) N e) (by simp [e]) g)
    · have e : ∀ v' ∈ S, gv v' (finitePlaceEmbedding v x) ∈ piI v' n 0 := fun v' _ => by
        rw [(I v').zero]
        by_cases e : v' = v
        · subst e; rwa [(C.jF v' x).2.1]
        · rw [(C.jF v x).2.2 v' e]; exact (I v').one
      have e1 : nu n S (finitePlaceEmbedding v x) = 1 := Prod.ext (nu_fst N (C.jF v x).1 fun v' hv' => (C.jF v x).2.2 v' fun e => hv' (e ▸ hv)) (nu_snd N fun v' hv' => (e v' hv').1)
      exact fx _ ((N.mem _).2 fun v' hv' => ⟨0, e v' hv'⟩) (by simp [e1])

theorem glue (ab : St_abs) (iw : IwahoriCosetRulesAllPlaces k) (nu' : St_nu k) (mt : St_match k) (te : St_test k) (li : St_like k) (cl : St_cls k) (sg : St_sign k) (fo : St_form k)
    (mo : St_model k) (loc : Arcs.St_local k) (tc : TrueCovers) : SteinbergFormsAreParameters k := by
  intro hk n hn
  have fin : ∀ x : 𝓞 k, x ≠ 0 → {v : Pl k | x ∈ v.asIdeal}.Finite := fun x hx =>
    (Ideal.finite_factors (I := Ideal.span {x}) (by simpa using hx)).subset fun v hv => Ideal.dvd_span_singleton.2 hv
  have bad := ((fin 2 two_ne_zero).union (eventually_cofinite.1 (RamanujanBound.Change.eventually_selfDual (E := k) one_ne_zero))).image fun v => Ideal.absNorm v.asIdeal
  refine ((mo hk n hn).sdiff bad).mono ?_
  rintro ℓ ⟨⟨hℓ, hq, ex⟩, nb⟩
  refine ⟨hℓ, hq, fun α hα => ?_⟩
  have fl := fin ℓ (Nat.cast_ne_zero.2 hℓ.ne_zero)
  obtain ⟨D, _, _, ad, ⟨X⟩⟩ := ex fl.toFinset fun v => fl.mem_toFinset
  have on := core ab iw nu' mt te li cl sg fo loc X ad (fun v => fl.mem_toFinset) ?_ (fun v hv => ?_) hα
  · exact ⟨⟨_, on, .of_forall fun _ => rfl⟩, tc k _ on⟩
  · obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 k)}) fun e => by
      have := congrArg Ideal.absNorm e
      rw [Ideal.absNorm_top, Ideal.absNorm_span_natCast, pow_eq_one_iff_of_nonneg (Nat.zero_le _) Module.finrank_pos.ne'] at this
      exact hℓ.ne_one this
    have mem := le (Ideal.mem_span_singleton_self _)
    exact ⟨⟨m, hm.isPrime, fun e => hℓ.ne_zero (by simpa [e] using mem)⟩, fl.mem_toFinset.2 mem⟩
  · have e : Ideal.absNorm v.asIdeal = ℓ := Nat.cast_injective (R := ℝ) (hq v (fl.mem_toFinset.1 hv))
    exact ⟨fun h => nb ⟨v, .inl h, e⟩, by_contra fun h => nb ⟨v, .inr h, e⟩⟩

end GeneralLinearForms.JacquetLanglandsSteinberg

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps)
section
variable {p : ℕ} [Fact p.Prime] {P Q : Type} [Group P] [TopologicalSpace P] [Pf P] [Group Q] [TopologicalSpace Q] [Pf Q]
omit [Pf P] in
theorem isConj_padic_pow_of_isConj (c : Multiplicative ℤ_[p] →ₜ* P) (c' : Multiplicative ℤ_[p] →ₜ* Q) (α : P →ₜ* Q) {u : ℤ_[p]}
    (h : IsConj (c' (ofAdd u)) (α (c (ofAdd 1)))) (t : ℤ_[p]) : IsConj (c' (ofAdd (u * t))) (α (c (ofAdd t))) := by
  obtain ⟨q, hq⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨q, (map_apply_ofAdd_eq_conj_of_one c c' α.toMonoidHom α.continuous u q hq.symm t).symm⟩
theorem Cus_rescale_rootsOfUnity {C : FunctionFieldGaloisData} {n : ℕ} {S : Finset (Place C.k C.M)} {b : Fin n → Place C.k C.M} {ε : ℕ → C.k} {π : C.H →* P} (hP : IsProPGroup₃ p P)
    (c : Fin n → Multiplicative ℤ_[p] →ₜ* P) (hε : Eps p ε) (hπ : Grp p S π) (hb : IsCuspGeneratorFamily p ε S π b fun i => c i (ofAdd 1)) (v : ℤ_[p]ˣ) :
    IsCuspGeneratorFamily p (fun e => ε e ^ (PadicInt.toZModPow e (v : ℤ_[p])).val) S π b fun i => c i (ofAdd (v : ℤ_[p])) := by
  refine ⟨hb.1, hb.2.1, fun i => ?_⟩
  obtain ⟨ν, ⟨O, h1⟩, h2⟩ := hb.2.2 i
  obtain ⟨δ, hδ⟩ := ((AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S).2.2 P π hπ).2 _ (rootSystem_pow_padic_unit hε v) (b i) O h1.1.1
  exact ⟨δ, ⟨O, hδ⟩, (puncturedCurve_key' hP hπ.1 hε ⟨O, h1⟩ hδ.1 (fun t e r ht hr => by rw [hδ.2 t e r ht hr, map_pow, map_pow]) (c i) h2).symm⟩
theorem genus_eq_of_le {g g' n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p g' n P) (S : CuspidalExtension.ProPSurfaceGroup p g n P) (hg : g' ≤ g) : g' = g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨ψ, p1, p2, p3⟩ := (surfaceUniversalProperty_holds p _ n P S P T.pro (Fin.append T.a fun _ => 1) (Fin.append T.b fun _ => 1)
    (fun i => T.c i (ofAdd 1)) ((relator_append_one ..).trans T.one)).exists
  have ψs : Function.Surjective ψ := fun x => by
    refine closure_minimal (t := (ψ.toMonoidHom.range : Set P)) (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 ?_))
      (isCompact_range ψ.continuous).isClosed (T.dense x)
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨_, (p1 (Fin.castAdd d i)).trans (Fin.append_left ..)⟩
    · exact ⟨_, (p2 (Fin.castAdd d i)).trans (Fin.append_left ..)⟩
    · exact ⟨_, p3 i⟩
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p _ n P S ψ ψs
  rcases d with _ | d
  · rfl
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨l, l1, -⟩ := (surfaceUniversalProperty_holds p _ n P S _ (padicPowersInProPGroups_holds p).2.1 (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [CuspidalExtension.rel])).exists
  have := l1 (Fin.natAdd g' 0)
  rw [τ.injective (a₁ := S.a _) (a₂ := 1) (by rw [hτ, p1, Fin.append_right, map_one]), map_one] at this
  exact absurd (congrArg toAdd this) zero_ne_one
theorem cuspExponent_of_rescaling {g n : ℕ} (S T : CuspidalExtension.ProPSurfaceGroup p g n P) (v : ℤ_[p]ˣ) (h : ∀ i, IsConj (S.c i (ofAdd (v : ℤ_[p]))) (T.c i (ofAdd 1))) (σ : P →ₜ* P) (u : ℤ_[p])
    (hσ : S.HasCuspExponent σ u) : T.HasCuspExponent σ u := by
  have h' : ∀ i (t : ℤ_[p]), IsConj (S.c i (ofAdd ((v : ℤ_[p]) * t))) (T.c i (ofAdd t)) := fun i => isConj_padic_pow_of_isConj (T.c i) (S.c i) (ContinuousMonoidHom.id P) (h i)
  refine ⟨fun i => ?_, fun l m hl hm => ?_⟩
  · obtain ⟨i', hi⟩ := hσ.1 i
    have := isConj_padic_pow_of_isConj _ _ σ hi v
    rw [mul_comm] at this
    exact ⟨i', (h' i' u).symm.trans (this.trans (σ.toMonoidHom.map_isConj (h i)))⟩
  obtain ⟨w, hw⟩ := surfaceGroups_EO_holds p g n n P P T S (ContinuousMonoidHom.id P)
  replace hw : ∀ l m : P →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → (∀ i t, m (S.c i t) = 1) → T.om l m = w * S.om l m :=
    (hw fun i => mem_closure_normalClosure_of_isConj_cusp S (h i)).1
  have k0 : ∀ (l : P →ₜ* Multiplicative ℤ_[p]) {x y : P}, IsConj x y → l x = l y := fun l _ _ h => isConj_iff_eq.1 (l.toMonoidHom.map_isConj h)
  have k1 : ∀ l : P →ₜ* Multiplicative ℤ_[p], (∀ i t, l (T.c i t) = 1) → ∀ i t, l (S.c i t) = 1 := fun l hl i t => by
    have := k0 l (h' i ((v⁻¹ : ℤ_[p]ˣ) * toAdd t))
    rwa [Units.mul_inv_cancel_left, hl, ofAdd_toAdd] at this
  have k2 : ∀ l : P →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → ∀ i t, (l.comp σ) (S.c i t) = 1 := fun l hl i t => by
    obtain ⟨i', hi⟩ := hσ.1 i
    have := k0 l (isConj_padic_pow_of_isConj _ _ σ hi (toAdd t))
    rw [hl, ofAdd_toAdd] at this
    exact this.symm
  have e1 : T.om (l ∘ σ) (m ∘ σ) = w * S.om (l ∘ σ) (m ∘ σ) := hw (l.comp σ) (m.comp σ) (k2 l (k1 l hl)) (k2 m (k1 m hm))
  have e2 := hw l m (k1 l hl) (k1 m hm)
  rw [e1, e2, hσ.2 l m (k1 l hl) (k1 m hm), mul_left_comm]
end

theorem cuspRescalingLemma_holds : CuspRescalingLemma := by
  intro p _ n L v _ hn
  obtain ⟨C, i, ⟨ic, hg, hχ, S, b, ε, π, hε, hπ, hb, hi⟩, hr⟩ := L.dm
  have hb' := Cus_rescale_rootsOfUnity L.N.S.pro L.N.S.c hε hπ hb v
  obtain ⟨g', T, h1, h2, -⟩ := exists_system_cusps_isConj_and_eq (rootSystem_pow_padic_unit hε v) hπ hb' ⟨0, hn⟩
  obtain rfl := genus_eq_of_le T L.N.S (hg ▸ h1)
  obtain ⟨c, hc⟩ := exists_conj_action_markedExtension L.N
  refine ⟨⟨T, L.N.j, L.N.π, L.N.inj, L.N.surj, L.N.ex, fun e σ h => ?_⟩, rfl, rfl,
    ⟨C, i, ⟨ic, hg, hχ, S, b, _, π, rootSystem_pow_padic_unit hε v, hπ, ⟨hb.1, hb.2.1, fun a => ?_⟩, hi⟩, hr⟩, fun a => (h2 a).symm⟩
  · obtain rfl : σ = c e := funext fun q => L.N.inj ((h q).trans (hc e q).symm)
    exact cuspExponent_of_rescaling L.N.S T v h2 ⟨(c e).toMulEquiv.toMonoidHom, (c e).continuous⟩ _ (L.N.mark e _ h)
  · obtain ⟨ν, k1, k2⟩ := hb'.2.2 a
    exact ⟨ν, k1, k2.trans (h2 a)⟩

theorem localCurveExtensionLemma_holds : LocalCurveExtensionLemma := by
  classical
  intro p _ n k L B F E _ _ _ _ _ _ _ _ _ χ M f φ a s u hφ ha h1 hf hc hu
  obtain ⟨C, i, ⟨ic, hg, hχ, S, b, ε, π, hε, hπ, hb, hi⟩, hr⟩ := L.dm
  have is : Function.Surjective i := MonoidHom.range_eq_top.1 (hr.trans (Subgroup.comap_top _))
  let S₀ := Finset.univ.image (b ∘ s)
  have mS : ∀ V, V ∈ S₀ ↔ ∃ a, (b ∘ s) a = V := fun V => by simp [S₀]
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π₀, h₀⟩, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S₀
  obtain ⟨q, q1, q2, q3, q4⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.capping_quotient_holds p C.k C.M C.Ω Q L.P π₀ π S₀ S ε _ b _ h₀ hπ
    (fun V hV => by obtain ⟨a, h⟩ := (mS V).1 hV; exact (hb.2.1 V).2 ⟨_, h⟩) hε hb
  have hG : Grp p S₀ (φ.toMonoidHom.comp π) := by
    refine ⟨φ.continuous.comp hπ.1, hφ.1.comp hπ.2.1, fun γ => ?_⟩
    rw [← h₀.2.2, ← q2]
    refine ⟨fun h => ?_, fun h => eq_of_forall_openNormal_quotient_eq fun V => ?_⟩
    · refine closure_minimal (t := (q.ker : Set L.P)) (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal ?_))
        (isClosed_eq q1 continuous_const) (hφ.2.le h)
      rintro _ ⟨c, rfl⟩
      by_cases h : b c ∈ S₀
      · obtain ⟨c', h⟩ := (mS _).1 h
        obtain rfl := hb.1 h
        simp [ha]
      · exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one (q.comp (L.N.S.c c).toMonoidHom) 1 (q1.comp (L.N.S.c c).continuous) continuous_const (q3 c h)) _
    · have := finite_quotient_openNormalSubgroup V
      obtain ⟨t, -, ht⟩ := q4 _ ((QuotientGroup.mk' V.toSubgroup).comp φ.toMonoidHom) (isPGroup_quotient_of_Pp M.S.pro V) ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp_continuous φ.continuous) fun c hc =>
        (congrArg _ (h1 c fun ⟨c', e⟩ => hc ((mS _).2 ⟨c', congrArg b e⟩))).trans (map_one (QuotientGroup.mk' V.toSubgroup))
      refine (ht _).symm.trans ?_
      rw [h, map_one, map_one]
  have hb' := Cus_rescale_rootsOfUnity (b := b ∘ s) M.S.pro (fun c => φ.comp (L.N.S.c (s c))) hε hG ⟨hb.1.comp s.injective, mS, fun c => by
    obtain ⟨ν, k1, k2⟩ := hb.2.2 (s c)
    exact ⟨ν, k1, φ.toMonoidHom.map_isConj k2⟩⟩ u⁻¹
  refine ⟨C, f.toMonoidHom.comp i, ⟨f.continuous.comp ic, hg, fun γ => (hc _).trans (hχ γ), S₀, _, _, _, rootSystem_pow_padic_unit hε u⁻¹, hG,
    ⟨hb'.1, hb'.2.1, fun c => ?_⟩, fun γ => (congrArg f (hi γ)).trans (hf _)⟩, le_antisymm ?_ ?_⟩
  · obtain ⟨ν, k1, k2⟩ := hb'.2.2 c
    have := isConj_padic_pow_of_isConj _ _ φ (hu c) (u⁻¹ : ℤ_[p]ˣ)
    rw [Units.mul_inv] at this
    exact ⟨ν, k1, k2.trans this.symm⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨i γ, rfl⟩
  · rintro x ⟨e, he⟩
    obtain ⟨y, hy⟩ := (M.ex (x * (f e)⁻¹)).1 (by rw [map_mul, map_inv]; exact mul_inv_eq_one.2 he.symm)
    obtain ⟨y, rfl⟩ := hφ.1 y
    obtain ⟨γ, hγ⟩ := is (L.N.j y * e)
    exact ⟨γ, (congrArg f hγ).trans (by rw [map_mul, hf, hy, inv_mul_cancel_right])⟩
end ProPGrothendieck.OrbifoldSurfaceGroup

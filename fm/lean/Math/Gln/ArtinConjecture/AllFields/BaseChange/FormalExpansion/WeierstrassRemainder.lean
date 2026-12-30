import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.RemainderVanishingKey
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
noncomputable section
namespace ArtinAllFields.BaseChange₃.FormalExpansion
open MvPowerSeries IsLocalRing AdicCompletionLimits
variable {p : ℕ} [Fact p.Prime] {σ ι D A B R κ : Type} [Finite σ] [CommRing D] [CommRing A] [CommRing B] [CommRing R] [Field κ] [CharP κ p]
  {I : Ideal D} {M : Submonoid D}

theorem iterate {X : Type} [AddCommGroup X] [Module D X] (N : Submodule D X) (h : ∀ y, ∃ c ∈ M, c • y ∈ N ⊔ I • ⊤) (k : ℕ) (y) :
    ∃ c ∈ M, c • y ∈ N ⊔ I ^ k • ⊤ := by
  induction k generalizing y with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ : ∃ T : Submodule D X, ∀ y, y ∈ T ↔ ∃ c : M, c.1 • y ∈ N ⊔ I ^ (k + 1) • ⊤ :=
      ⟨(Submodule.torsion' D _ M).comap (N ⊔ I ^ (k + 1) • ⊤).mkQ, fun y => exists_congr fun c => Submodule.Quotient.mk_eq_zero _⟩
    have le : N ⊔ I • ⊤ ≤ T := sup_le (fun y h => (hT y).2 ⟨1, Submodule.mem_sup_left (by simpa)⟩) <| Submodule.smul_le.2 fun a ha y _ => by
      obtain ⟨c, hc, H⟩ := ih y
      obtain ⟨n, hn, z, hz, e⟩ := Submodule.mem_sup.1 H
      refine (hT _).2 ⟨⟨c, hc⟩, ?_⟩
      rw [smul_comm, ← e, smul_add, pow_succ', mul_smul]
      exact Submodule.add_mem_sup (N.smul_mem a hn) (Submodule.smul_mem_smul ha hz)
    obtain ⟨c, hc, H⟩ := h y
    obtain ⟨d, hd⟩ := (hT _).1 (le H)
    exact ⟨d * c, mul_mem d.2 hc, by rwa [mul_smul]⟩

omit [Finite σ] in
theorem exists_rem {u : MvPowerSeries σ D →+* R} (hu : IsLocalisedAdicCompletion (I.map C) (M.map C) u) {q : MvPowerSeries σ D →ₗ[D] MvPowerSeries σ D} {Z}
    (hq : ∀ x, q (Z * x) = x) {𝔞 : Ideal R} (hZ : u Z ∈ 𝔞 ⊔ I.map (u.comp C)) (Θ : R) (k : ℕ) :
    ∃ c ∈ M, ∃ r, q r = 0 ∧ u (C c) * Θ - u r ∈ 𝔞 ⊔ (I ^ k).map (u.comp C) := by
  let _ := (u.comp C).toAlgebra
  let v : MvPowerSeries σ D →ₐ[D] R := ⟨u, fun _ => rfl⟩
  have e (J : Ideal D) (y) : y ∈ (LinearMap.ker q).map v.toLinearMap ⊔ 𝔞.restrictScalars D ⊔ J • ⊤ ↔ ∃ r, q r = 0 ∧ y - u r ∈ 𝔞 ⊔ J.map (u.comp C) := by
    rw [sup_assoc, Ideal.smul_top_eq_map, ← Submodule.restrictScalars_sup, Submodule.mem_sup]
    exact ⟨fun ⟨_, ⟨r, h, (a : u r = _)⟩, z, hz, e⟩ => ⟨r, h, by rwa [a, ← e, add_sub_cancel_left]⟩,
      fun ⟨r, h, m⟩ => ⟨u r, ⟨r, h, rfl⟩, _, m, add_sub_cancel _ _⟩⟩
  simp only [← e]
  refine iterate _ (fun y => ?_) k Θ
  obtain ⟨_, ⟨c, hc, rfl⟩, a, h⟩ := hu.dense y 1
  rw [pow_one, Ideal.map_map] at h
  refine ⟨c, hc, (e _ _).2 ⟨a - Z * q a, by simp [hq], ?_⟩⟩
  rw [map_sub, ← sub_add, map_mul]
  exact add_mem (Ideal.mem_sup_right h) (Ideal.mul_mem_right _ _ hZ)

variable [IsNoetherianRing D] (W : WeierstrassDivisionData p σ ι D)

structure WeierstrassDivisionData.Exp [IsLocalRing A] (u : MvPowerSeries σ D →+* R) (θ : R) (ρ : D →+* A) (e : ι → R →+* MvPowerSeries σ A) : Prop where
  eq : ∀ i r, e i (u r) = map ρ (W.w i r)
  red : ∀ i, Associated (map (residue A) (e i θ)) (map ((residue A).comp ρ) (W.w i W.Z))

omit [Finite σ] [IsNoetherianRing D] in
variable {W} in
theorem WeierstrassDivisionData.Exp.mem [IsLocalRing A] {u} {θ y : R} {ρ : D →+* A} {e} (h : W.Exp u θ ρ e) {k : ℕ} (hy : y ∈ Ideal.span {θ} ⊔ (I ^ k).map (u.comp C)) (i) :
    e i y ∈ Ideal.span {e i θ} ⊔ (I.map ρ ^ k).map C := by
  have : (e i).comp (u.comp C) = C.comp ρ := RingHom.ext fun a => (h.eq i _).trans ((congrArg _ ((W.w i).commutes a)).trans (map_C _ _))
  simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow, Ideal.map_map, this] using Ideal.mem_map_of_mem (e i) hy

theorem WeierstrassDivisionData.exists_ideal [IsNoetherianRing B] [IsLocalRing B] [CharP (ResidueField B) p] {x : D →+* B} (hx : Ov I M x)
    {u : MvPowerSeries σ D →+* R} (hu : IsLocalisedAdicCompletion (I.map C) (M.map C) u) {j : B →+* R} (hj : u.comp C = j.comp x) {θ : R}
    (hZ : u W.Z ∈ Ideal.span {θ} ⊔ I.map (u.comp C)) {e} (he : W.Exp u θ x e) (Θ : R) :
    ∃ L : Ideal B, Θ ∈ Ideal.span {θ} ⊔ L.map j ∧ ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [CharP (ResidueField A) p]
      (g : B →+* A) e, Ov I M (g.comp x) → W.Exp u θ (g.comp x) e → (∀ i, Test (W.zeta _) (.span {e i θ}) (e i Θ)) → L.map g = ⊥ := by
  obtain ⟨q, hq⟩ := W.div
  choose c hc r hr H using exists_rem hu hq hZ Θ
  have := hu.noetherian
  have H' {k m : ℕ} (h : k ≤ m) := sup_le_sup_left (Ideal.map_mono (Ideal.pow_le_pow_right h) : (I ^ m).map (u.comp C) ≤ _) (Ideal.span {θ}) (H m)
  obtain ⟨L, hL⟩ := have := hx.complete; AdicCompletionLimits.exists_ideal (I.map x) (fun k => (cont (r k)).map x) fun k m n hm hn => by
    have := W.key x hq (r := c n • r m - c m • r n) (by simp [hr]) he.red (I.map x ^ k) fun i => .of_mem <| he.eq i _ ▸ he.mem (by
      convert sub_mem (Ideal.mul_mem_left _ (u (C (c m))) (H' hn)) (Ideal.mul_mem_left _ (u (C (c n))) (H' hm)) using 1
      simp only [smul_eq_C_mul, map_sub, map_mul]; ring) i
    rw [Ideal.map_le_iff_le_comap, cont_le] at this ⊢
    refine fun d => Ideal.mem_comap.2 <| (Ideal.unit_mul_mem_iff_mem _ (hx.isUnit _ (hc n))).1 ?_
    simpa using Submodule.add_mem_sup (Ideal.mul_mem_left _ (x (c m)) (Ideal.mem_map_of_mem x (cont_le.1 (le_refl (cont (r n))) d))) (Ideal.mem_comap.1 (this d))
  refine ⟨L, mem_of_forall hu.le_jacobson fun k => ?_, fun A _ _ _ _ g e hg he T => eq_bot_iff.2 fun a ha => mem_of_forall hg.le_jacobson fun k => ?_⟩
  · have := congrArg (Ideal.map j) (hL k)
    simp only [Ideal.map_sup, Ideal.map_pow, Ideal.map_map, ← hj] at this
    rw [sup_assoc, Ideal.map_map, this, sup_left_comm, ← Ideal.unit_mul_mem_iff_mem _ (hu.isUnit (C (c k)) ⟨_, hc k, rfl⟩)]
    simpa [Ideal.map_map, Ideal.map_pow] using
      Submodule.add_mem_sup (Ideal.mem_map_of_mem u (mem_map_C.2 (cont_le.1 (le_refl (cont (r k)))))) (H k)
  have := W.key _ hq (hr k) he.red (I.map (g.comp x) ^ k) fun i f K => T i f fun s h => K s <| by
    convert sub_mem (Ideal.mul_mem_left _ (e i (u (C (c k)))) (Ideal.mem_sup_left h)) (Ideal.mul_mem_left _ s (he.mem (H k) i)) using 1
    simp only [map_sub, map_mul, he.eq]; ring
  simpa only [Ideal.map_sup, Ideal.map_pow, Ideal.map_map, sup_eq_right.2 this, bot_sup_eq] using Ideal.map_mono (le_sup_left.trans (hL k).le) ha

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem flat_poly [Algebra D A] [Module.Flat D A] : (MvPolynomial.map (σ := σ) (algebraMap D A)).Flat :=
  Module.Flat.isBaseChange D (MvPolynomial σ D) A (MvPolynomial σ A) Algebra.IsPushout.out

theorem flat_map [IsNoetherianRing A] {f : D →+* A} (h : f.Flat) : (map (σ := σ) f).Flat := by
  have : IsLocalization (⊥ : Submonoid (MvPolynomial σ D)) (MvPolynomial σ D) := IsLocalization.self bot_le
  have e := toAdicCompletionAlgEquiv σ D
  have c : ((map f).comp e.symm.toRingEquiv.toRingHom).comp ((algebraMap _ _).comp (algebraMap (MvPolynomial σ D) (MvPolynomial σ D))) =
      (algebraMap (MvPolynomial σ A) _).comp (MvPolynomial.map f) := by
    ext : 2 <;> simp [MvPowerSeries.algebraMap_apply']
  have K := isCpl (MvPolynomial.idealOfVars σ D) ⊥ (MvPolynomial σ D)
  rw [show (MvPolynomial.idealOfVars σ D).map (algebraMap _ (MvPolynomial σ D)) = _ from Ideal.map_id _] at K
  have := K.flat_of_comp (g := (map f).comp e.symm.toRingEquiv.toRingHom) ?_ ?_
  · convert (RingHom.Flat.of_bijective (f := e.toRingEquiv.toRingHom) e.bijective).comp this
    ext1; simp
  · rw [c, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [Ideal.mem_jacobson_bot, isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply']
  rw [c]
  refine .comp ?_ (RingHom.flat_algebraMap_iff.2 (.of_linearEquiv (toAdicCompletionAlgEquiv σ A).toLinearEquiv))
  algebraize [f]
  exact flat_poly

theorem WeierstrassDivisionData.symm (ρ : D →+* κ) {i k} (H : ∀ f, W.zeta κ ∣ map ρ (W.w k (W.z i)) * f → W.zeta κ ∣ f) (f)
    (h : W.zeta κ ∣ map ρ (W.w i (W.z k)) * f) : W.zeta κ ∣ f := by
  obtain ⟨B, _, _, a, b, su, inj, fl, e⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (a : D →+* B) (b : B →+* κ),
      Function.Surjective a ∧ Function.Injective b ∧ b.Flat ∧ ∀ r : MvPowerSeries σ D, map b (map a r) = map ρ r := by
    refine ⟨ρ.range, _, inferInstance, ρ.rangeRestrict, algebraMap _ _, ρ.rangeRestrict_surjective, Subtype.val_injective, ?_, fun _ => rfl⟩
    let _ := FractionRing.liftAlgebra ρ.range κ
    exact RingHom.flat_algebraMap_iff.2 (.trans ρ.range (FractionRing ρ.range) κ)
  have su' : Function.Surjective fun r => map a (W.w i r) := su.comp_left.comp (W.w i).surjective
  have inj' : Function.Injective (map (σ := σ) b) := inj.comp_left
  let _ := (map (σ := σ) b).toAlgebra
  have : Module.Flat (MvPowerSeries σ B) (MvPowerSeries σ κ) := flat_map fl
  have := fun h => ArtinSoluble.FlatRegular.mem_map_of_mul_mem (I := .span {map a (W.w i (W.z i))}) (J := .span {map a (W.w i (W.z i))})
    (a := map a (W.w i (W.z k))) h (b := f)
  simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, RingHom.algebraMap_toAlgebra, e, W.eq] at this
  refine this (su'.forall.2 fun x => ⟨fun ⟨y, h⟩ => ?_, fun h => h.mul_left _⟩) h
  obtain ⟨y, rfl⟩ := su' y
  have h1 := map_congr (ρ := ρ) (W.w i) (W.w k) (W.z k * x) (W.z i * y) (by simpa only [map_mul, e] using congrArg (map b) h)
  simp only [map_mul, W.eq] at h1
  obtain ⟨t, ht⟩ := ev_div (ρ := ρ) (c := fun _ : Unit => 1) (r := fun _ => W.w k y) (ζ := W.ζ) (by simpa [ev] using H _ ⟨_, h1.symm⟩)
  simp only [ev, Fintype.sum_unique, map_one, one_mul] at ht
  rw [ht, mul_left_comm] at h1
  have h2 := map_congr (ρ := ρ) (W.w k) (W.w i) x (W.z i * (W.w k).symm (t ())) (by simpa using mul_left_cancel₀ W.zeta_ne h1)
  exact ⟨map a (W.w i ((W.w k).symm (t ()))), inj' (by simpa only [map_mul, e] using h2)⟩

end ArtinAllFields.BaseChange₃.FormalExpansion

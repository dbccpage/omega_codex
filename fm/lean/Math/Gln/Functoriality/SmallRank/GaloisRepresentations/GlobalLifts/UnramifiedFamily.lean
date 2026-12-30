import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.DecompositionGroupFamilies
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One)
open PolarisedDeformation.mk1 (cs hom_cs cont_cs cont_conj₂ lift_iff aM)
open LocalLiftingRing.A (rr residueMap_algebraMap₃ mvPowerSeriesCompleteLocal)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.DecompositionGroupFamilies
open TotallyRealModularity.KhareWintenbergerLifts
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma mem_local_of_mem_inertia {K : Fld} {P : Ideal Zb} {g : G} (h : g ∈ Ine P ⊓ Gal K) : g ∈ loc K P := ⟨Ine_le_Dec P h.1, h.2⟩

lemma lim_unr {K : Fld} {P : Ideal Zb} (a : TameTaylorWilesSystems.Away l K P) (fd : FiniteDimensional ℚ_[l] E) {ρb : Rep 2 (kl l)}
    (h1 : ∀ g ∈ loc K P, ρb g = 1) {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (hr : IsLift E (loc K P) ρb (maximalIdeal A.R) r)
    (hu : Unram K P r) : Lim (loc K P) ρb A r (Uni K P) := by
  have fK := a.1
  have : NumberField K := { to_finiteDimensional := fK }
  have := a.2.1
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨⟨τ, hτ⟩, T2⟩ := TameTaylorWilesSystems.tameGal l 2 E K P a fd
  have ov : Over E (loc K P) ρb := TameTaylorWilesSystems.TameRingComponents.over_of hr
  have hu' : Unram K P ρb := fun g hg => h1 g (mem_local_of_mem_inertia hg)
  have fl : φ ∈ loc K P := ⟨frob_Dec hφ, hφ.1⟩
  have tl : τ ∈ loc K P := mem_local_of_mem_inertia hτ.1
  have h0 : (1 : Matrix (Fin 2) (Fin 2) (OE E)).map (rs E) = (ρb φ).val := by
    rw [h1 φ fl]; simp
  let B := mvPowerSeriesCompleteLocal fd (Fin 2 × Fin 2)
  let x : Matrix (Fin 2) (Fin 2) B.R := fun i j => MvPowerSeries.X (i, j)
  have xm : ∀ i j, x i j ∈ maximalIdeal B.R := fun i j => PolarisedDeformation.ca2.X_mem fd _
  obtain ⟨-, c2⟩ := T2 φ τ hφ hτ ρb 1 ov hu' h0 B
  obtain ⟨c1, -⟩ := T2 φ τ hφ hτ ρb 1 ov hu' h0 A
  obtain ⟨ρ, l1, e1, e2⟩ := c2 (1 + x) 1 (by simp) (fun i j => by
    have : (1 + x) i j - algebraMap _ B.R ((1 : Matrix (Fin 2) (Fin 2) (OE E)) i j) = x i j := by
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [this]; exact xm i j) (fun i j => by simp)
  have rφ : ∀ i j, ((r φ).val - 1) i j ∈ maximalIdeal A.R := TameTaylorWilesSystems.TameRingComponents.map_residue_eq_one_iff.1 (by
    rw [((lift_iff A).1 hr).2.2 φ fl, h1 φ fl])
  obtain ⟨u₀, hu2⟩ := PolarisedDeformation.ca2.ps_ex (σ := Fin 2 × Fin 2) A (fun p => ((r φ).val - 1) p.1 p.2) fun p => rφ _ _
  let u : B.R →ₐ[OE E] A.R := u₀
  have hu3 : ∀ i j, u (x i j) = ((r φ).val - 1) i j := fun i j => hu2 (i, j)
  have pl : IsLift E (loc K P) ρb (maximalIdeal A.R) (push (u : B.R →+* A.R) ρ) :=
    LocalLiftingRing.A.lift_push l1 u fun b hb => LocalLiftingRing.A.map_max u hb
  have ag : ∀ g ∈ loc K P, push (u : B.R →+* A.R) ρ g = r g := (c1 _ pl).2.2.2 r hr
    (Units.ext (by
      ext i j
      change u ((ρ φ).val i j) = _
      rw [e1, Matrix.add_apply, map_add, hu3]
      by_cases h : i = j <;> simp [h, Matrix.one_apply])) (Units.ext (by
      ext i j
      change u ((ρ τ).val i j) = _
      rw [e2, hu τ hτ.1]
      by_cases h : i = j <;> simp [h, Matrix.one_apply]))
  refine ⟨B, ρ, u, 1, Set.univ, l1, fun i j => by simp, fun g hg => ?_, fun b hb => ?_, fun y _ σ' hp g hg => ?_⟩
  · rw [ag g hg]; simp [cj]
  · by_cases h : b = 0
    · simp [h]
    · obtain ⟨y, hy⟩ := PolarisedDeformation.ca2.ps_pt fd _ h
      exact absurd (PolarisedDeformation.ca1.mem_van.1 hb y trivial) hy
  · have e : ρ g = 1 := by
      have a1 := ((lift_iff B).1 l1)
      refine TameTaylorWilesSystems.TameRingComponents.eq_on_inertia_of_eq_at_tau hτ (a1.1.mono TameTaylorWilesSystems.TameRingComponents.ile) (α' := fun _ => 1) (fun _ _ _ _ => by simp) (TameTaylorWilesSystems.TameRingComponents.rep_continuous_mono a1.2.1 TameTaylorWilesSystems.TameRingComponents.ile)
        (fun N => ⟨Set.univ, Filter.univ_mem, fun _ _ _ i j => by simp⟩) (fun g hg => ?_) (fun _ _ => by simp)
        (Units.ext e2) g hg
      rw [a1.2.2 g (mem_local_of_mem_inertia hg), h1 g (mem_local_of_mem_inertia hg)]
    refine TotallyRealModularity.Pg.uni_of ?_
    rw [← hp g (mem_local_of_mem_inertia hg), push, e]
    simp

lemma box_tr {F K : Fld} (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (mP : P.IsMaximal) (lP : (l : Zb) ∈ P) {s : G}
    (le : ∀ x ∈ loc K (s • P), s⁻¹ * x * s ∈ loc F P) {σ₀ σ' : Rep 2 (Ol l)} {X : GL (Fin 2) (Ol l)}
    (hb : TameTaylorWilesSystems.Box 2 1 F P σ₀) (hi : ∀ x ∈ loc K (s • P), σ' x = X * σ₀ (s⁻¹ * x * s) * X⁻¹) :
    TameTaylorWilesSystems.Box 2 1 K (s • P) σ' := by
  obtain ⟨c, M, d, bd⟩ := hb
  have t : At l K (s • P) := ⟨fK, TotallyRealModularity.SolubleFieldChebotarev.max_smul mP s, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 lP⟩
  have mv := PadicHodge.move (PadicHodge.local_admissibility_laws l) t le σ₀
  have e : Iso (loc K (s • P)) (gen fun g => σ₀ (s⁻¹ * g * s)) (gen σ') :=
    ⟨map (algebraMap (Ol l) (Ql l)) X, fun h hh => by simp only [gen, hi h hh, map_mul, map_inv]⟩
  refine ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fK le_rfl e (mv.1 c), _, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fK le_rfl e (mv.2 M d), fun j hj a ha => bd _ ?_ a ha⟩
  have := PolarisedDeformation.th2.induces_smul (j' := j.comp (s : Qb →+* Qb)) (g := s) (fun _ => rfl) hj
  rwa [inv_smul_smul] at this

lemma conj_mem_inertia₇ {F K : Fld} (hFK : F ≤ K) {P : Ideal Zb} {g : G} (hg : g ∈ Gal F) {x : G} (hx : x ∈ Ine (g • P) ⊓ Gal K) :
    g⁻¹ * x * g ∈ Ine P ⊓ Gal F := by
  refine ⟨?_, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) (Gal_anti hFK hx.2)) hg⟩
  intro a
  have h : x • (g • a) - g • a ∈ g • P := hx.1 (g • a)
  have e : x • (g • a) - g • a = g • ((g⁻¹ * x * g) • a - a) := by
    rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
  rw [e] at h
  exact Ideal.smul_mem_pointwise_smul_iff.1 h

lemma conj_sub_one_sq_eq_zero {A : Type} [CommRing A] (U : GL (Fin 2) A) (N : Matrix (Fin 2) (Fin 2) A) (h : (N - 1) ^ 2 = 0) :
    (U.val * N * U⁻¹.val - 1) ^ 2 = 0 := by
  have e : U.val * N * U⁻¹.val - 1 = U.val * (N - 1) * U⁻¹.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
  rw [e, sq, show U.val * (N - 1) * U⁻¹.val * (U.val * (N - 1) * U⁻¹.val) = U.val * (N - 1) * (U⁻¹.val * U.val) * (N - 1) * U⁻¹.val by
    simp only [mul_assoc], Units.inv_mul, mul_one, mul_assoc U.val, ← sq, h]
  simp

lemma uni_tr {K : Fld} {P' : Ideal Zb} {R : CompleteNoetherianLocalAlgebra E} {ρ₁ : Rep 2 R.R} {X : GL (Fin 2) R.R} {y : Pt R} {σ' : Rep 2 (Ol l)}
    (hp : IsPt (loc K P') (cj X ρ₁) (y : R.R →+* Ql l) σ')
    (hu : ∀ x ∈ Ine P' ⊓ Gal K, ((ρ₁ x).val.map y - 1) ^ 2 = 0) : Uni K P' σ' := fun x hx => by
  refine TotallyRealModularity.Pg.uni_of ?_
  rw [← hp x (mem_local_of_mem_inertia hx)]
  have := conj_sub_one_sq_eq_zero (map (y : R.R →+* Ql l) X) _ (hu x hx)
  simpa [push, cj, map_mul, map_inv] using this

lemma pt_tr {B : CompleteNoetherianLocalAlgebra E} {ρB : Rep 2 B.R} {X : GL (Fin 2) (OE E)} {H H₀ : Subgroup G} {s : G} {y : Pt B}
    {σ' τy : Rep 2 (Ol l)} (hc : ∀ x ∈ H, s⁻¹ * x * s ∈ H₀)
    (p : IsPt H (cj (map (aM B.R) X) (cs s ρB)) (y : B.R →+* Ql l) σ') (q : IsPt H₀ ρB (y : B.R →+* Ql l) τy) :
    ∀ g ∈ H, σ' g = map (coefficientRingInclusion₂ E) X * τy (s⁻¹ * g * s) * (map (coefficientRingInclusion₂ E) X)⁻¹ := fun g hg => by
  apply gen_inj
  change gen σ' g = _
  rw [← p g hg]
  have e1 : map (y : B.R →+* Ql l) (map (aM B.R) X) = map (algebraMap (Ol l) (Ql l)) (map (coefficientRingInclusion₂ E) X) := by
    apply Units.ext
    ext i j
    exact y.commutes _
  have e2 : push (y : B.R →+* Ql l) ρB (s⁻¹ * g * s) = gen τy (s⁻¹ * g * s) := q _ (hc g hg)
  simp only [push, gen, cj, cs, map_mul, map_inv, e1] at e2 ⊢
  rw [e2]

end TotallyRealModularity.DecompositionGroupFamilies
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs hom_cs cont_cs cont_conj₂ lift_iff aM)
open LocalLiftingRing.A (rr residueMap_algebraMap₃ mvPowerSeriesCompleteLocal)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.DecompositionGroupFamilies
open TotallyRealModularity.KhareWintenbergerLifts
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem card_T {F : Fld} (fF : FiniteDimensional ℚ F) {T : Finset (Ideal Zb)} (hT : PolarisedDeformation.GreenbergWilesCohomology.Reps F T)
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P) (spl : EllipticTateModule.SplC l F) :
    Module.finrank ℚ F ≤ (T.filter fun P => (l : Zb) ∈ P).card := by
  have ex : ∀ τ : F →ₐ[ℚ] Ql l, ∃ j : Qb →+* Ql l, ∀ a : F, j a = τ a := fun τ => by
    let _ := τ.toRingHom.toAlgebra
    let f : Qb →ₐ[F] Ql l := IsAlgClosed.lift
    exact ⟨f, fun a => f.commutes a⟩
  choose j hj using ex
  choose P mP lP iP using fun τ => EllipticTateModule.DihedralCaseInduction.exists_P (j τ)
  have ex2 : ∀ τ, ∃ P' ∈ T, Same F P' (P τ) := fun τ => by
    have := cov _ (mP τ) (lP τ)
    simpa [PolarisedDeformation.GreenbergWilesCohomology.Out] using this
  choose Q hQ sQ using ex2
  let Ψ : (F →ₐ[ℚ] Ql l) → (T.filter fun P => (l : Zb) ∈ P) := fun τ =>
    ⟨Q τ, Finset.mem_filter.2 ⟨hQ τ, (PolarisedDeformation.ke.same_symm (sQ τ)).nat (lP τ)⟩⟩
  have inj : Function.Injective Ψ := fun τ τ' e => by
    have e' : Q τ = Q τ' := congrArg Subtype.val e
    obtain ⟨a, ha, ea⟩ := sQ τ
    obtain ⟨b, hb, eb⟩ := sQ τ'
    obtain ⟨h, eh⟩ := PolarisedDeformation.th2.emb_conj (j τ) (j τ')
    have i1 := PolarisedDeformation.th2.induces_uniq (PolarisedDeformation.th2.induces_smul eh (iP τ)) (iP τ')
    rw [ea, eb, ← e'] at i1
    have lq : (l : Zb) ∈ Q τ := (Finset.mem_filter.1 (Ψ τ).2).2
    have d : b⁻¹ * h⁻¹ * a ∈ Dec (Q τ) := by
      change (b⁻¹ * h⁻¹ * a) • Q τ = Q τ
      rw [mul_smul, mul_smul, i1, inv_smul_smul]
    have := spl _ (hT.1 _ (hQ τ)) lq d
    have hF : h ∈ Gal F := by
      have e2 : h = a * (b⁻¹ * h⁻¹ * a)⁻¹ * b⁻¹ := by group
      rw [e2]
      exact mul_mem (mul_mem ha (inv_mem this)) (inv_mem hb)
    refine AlgHom.ext fun x => ?_
    rw [← hj, ← hj, ← eh, mem_Gal.1 hF x x.2]
  have := Fintype.card_le_of_injective Ψ inj
  rw [AlgHom.card] at this
  simpa using this

lemma hom_one {H : Subgroup G} {Q : Type} [Group Q] {f : G → Q} (h : IsHom H f) : f 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

lemma det_eq {F : Fld} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsHom (Gal F) r) (d : Det E (Gal F) r) {g : G} (hg : g ∈ Gal F) :
    (r g).val.det = algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E g⁻¹) := by
  have a := d g⁻¹ (inv_mem hg)
  have b : (r g⁻¹).val.det * (r g).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← h _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one h]
    simp
  calc (r g).val.det = (algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E g⁻¹) * (r g⁻¹).val.det) * (r g).val.det := by rw [a, one_mul]
    _ = _ := by rw [mul_assoc, b, mul_one]

lemma lift_mono {H H' : Subgroup G} {ρb : Rep 2 (kl l)} {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsLift E H ρb (maximalIdeal A.R) r)
    (le : H' ≤ H) : IsLift E H' ρb (maximalIdeal A.R) r :=
  ⟨h.hom.mono le, TameTaylorWilesSystems.TameRingComponents.rep_continuous_mono h.cont le, fun g hg => h.red g (le hg)⟩

theorem fin_F {F K L : Fld} {T : Finset (Ideal Zb)} {U : Set (Ideal Zb)} {s : Rep 2 (ZMod l)} {ρb : Rep 2 (kl l)}
    (fd : FiniteDimensional ℚ_[l] E) (fK : FiniteDimensional ℚ K) (fL : FiniteDimensional ℚ L) (hFK : F ≤ K)
    (hs : IsHom (Gal F) s) (hb : IsHom (Gal F) ρb) (hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g)
    (h1 : ∀ g ∈ Gal F, s g = 1 → ρb g = 1) (mT : ∀ P ∈ T, P.IsMaximal) (mU : ∀ P ∈ U, P.IsMaximal) (lU : ∀ P ∈ U, (l : Zb) ∉ P)
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (cov2 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (triv : ∀ P ∈ U, ∀ g ∈ loc K P, s g = 1) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Z : ∀ P, Set (Pt (Rv P))}
    (lo : AreUniversalLocalLifts F ρb Rv ρv)
    (bx : ∀ P : T, (l : Zb) ∈ P.1 → ∀ y ∈ Z P, ∀ σ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P.1 σ)
    (un : ∀ P : T, (l : Zb) ∉ P.1 → ∀ y ∈ Z P, ∀ g ∈ Ine P.1 ⊓ Gal F, s g = 1 → ((ρv P g).val.map y - 1) ^ 2 = 0)
    (fu : ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal K) ρb (maximalIdeal A.R) r →
      Det E (Gal K) r → (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P r) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Lim (loc K P) ρb A r (TameTaylorWilesSystems.Box 2 1 K P)) →
      (∀ P ∈ U, Lim (loc K P) ρb A r (Uni K P)) → ∀ g ∈ Gal L, IsIntegral (OE E) (r g).val.trace) :
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → FixedDeterminantLift F T ρb A r →
      (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
      ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace := by
  intro A r γ f dom l0 gl one cl kf g hg
  have le := Gal_anti hFK
  have tr : ∀ (P' : Ideal Zb) (S : Rep 2 (Ol l) → Prop), ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P' →
      (∀ (P₀ : T) (x : G), x ∈ Gal F → P' = x • P₀.1 → ∀ X : GL (Fin 2) (OE E), ∀ y ∈ Z P₀, ∀ σ',
        IsPt (loc K P') (cj (map (aM (Rv P₀).R) X) (cs x (ρv P₀))) (y : (Rv P₀).R →+* Ql l) σ' → S σ') →
      Lim (loc K P') ρb A r S := fun P' S hO h => by
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, x, hx, rfl⟩ := hO
    obtain ⟨X, eX⟩ := hX x hx
    exact lim_tr hFK hx hb eX (lo ⟨P₀, a⟩).1 gl.lift (f ⟨P₀, a⟩) (γ ⟨P₀, a⟩) (one _) (cl ⟨P₀, a⟩) (kf ⟨P₀, a⟩)
      (h ⟨P₀, a⟩ x hx rfl X)
  have key : ∀ g ∈ Gal L, IsIntegral (OE E) (r g).val.trace := fu A r dom l0 (lift_mono gl.lift le)
    (fun x hx => gl.det x (le hx)) (fun P m nU nl x hx => gl.unr P m (cov2 P m nU nl) x ⟨hx.1, le hx.2⟩)
    (fun P m lP => tr P _ (cov P m lP) fun P₀ x hx e X y hy σ' hp => by
      subst e
      have lP₀ : (l : Zb) ∈ P₀.1 := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
      have hc : ∀ z ∈ loc K (x • P₀.1), x⁻¹ * z * x ∈ loc F P₀.1 := fun z hz => conj_mem hFK hx hz
      obtain ⟨⟨σ₀, h₀⟩, -⟩ := (LocalLiftingRing.ptInt l E (Rv P₀) y fd).2.2 2 _ ρb (ρv P₀) (lo P₀).1
      exact box_tr fK (mT _ P₀.2) lP₀ hc (bx P₀ lP₀ y hy σ₀ h₀) (pt_tr hc hp h₀))
    fun P hU => by
      by_cases hO : PolarisedDeformation.GreenbergWilesCohomology.Out F T P
      · exact lim_unr ⟨fK, mU P hU, lU P hU⟩ fd (fun x hx => h1 x (le hx.2) (triv P hU x hx))
          (lift_mono gl.lift (inf_le_right.trans le)) fun x hx => gl.unr P (mU P hU) hO x ⟨hx.1, le hx.2⟩
      · refine tr P _ hO fun P₀ x hx e X y hy σ' hp => uni_tr hp fun z hz => ?_
        subst e
        have lP₀ : (l : Zb) ∉ P₀.1 := fun h => lU _ hU ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
        have zF := le hz.2
        refine un P₀ lP₀ y hy _ (conj_mem_inertia₇ hFK hx hz) ?_
        rw [hs _ (mul_mem (inv_mem hx) zF) _ hx, hs _ (inv_mem hx) _ zF, triv _ hU z (mem_local_of_mem_inertia hz), mul_one, AutomorphyLiftingStatement.IsHom.inv hs hx,
          inv_mul_cancel]
  obtain ⟨m, hm, hgm⟩ := power_mem_aux fL g
  refine tr_int _ _ (det_eq gl.lift.hom gl.det hg) hm ?_
  have := key _ hgm
  rwa [hom_pow gl.lift.hom (hom_one gl.lift.hom) hg, Units.val_pow_eq_pow_val] at this

lemma exists_map_residue_eq_map (fd : FiniteDimensional ℚ_[l] E) (i : ZMod l →+* kl l) (z : GL (Fin 2) (ZMod l)) :
    ∃ X : GL (Fin 2) (OE E), map (rs E) X = map i z := by
  let A := LocalLiftingRing.integersCompleteLocal E fd
  let m : Matrix (Fin 2) (Fin 2) A.R := fun a b => (((z.val a b).val : ℕ) : OE E)
  have e : ∀ a b, ((((z.val a b).val : ℕ) : kl l)) = i (z.val a b) := fun a b => by
    rw [← map_natCast i, ZMod.natCast_zmod_val]
  obtain ⟨u, hu⟩ := LocalLiftingRing.A.GL_lift A m (map i z) fun a b => by
    have : rr A (m a b) = (((z.val a b).val : ℕ) : kl l) := map_natCast (rr A) _
    rw [this, e]; rfl
  let X : GL (Fin 2) (OE E) := u
  refine ⟨X, Units.ext ?_⟩
  ext a b
  have h2 : X.val a b = (((z.val a b).val : ℕ) : OE E) := congrFun₂ hu a b
  change rs E (X.val a b) = i (z.val a b)
  rw [h2, map_natCast, e]

lemma exists_map_residue_eq (v : GL (Fin 2) (kl l)) : ∃ u : GL (Fin 2) (Ol l), map (residue (Ol l)) u = v := by
  choose m hm using fun a b => residue_surjective (R := Ol l) (v.val a b)
  have e : (residue (Ol l)).mapMatrix (Matrix.of m) = v.val := by ext a b; exact hm a b
  have h : IsUnit (Matrix.of m).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, e]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 v.isUnit).ne_zero
  exact ⟨Matrix.GeneralLinearGroup.mk'' _ h, Units.ext e⟩

lemma dual_one {r : Rep 2 (ZMod l)} {g : G} (h : r g = 1) : dual r g = 1 := by
  apply Units.ext
  simp [dual, h]

lemma dual_det {r : Rep 2 (ZMod l)} (g : G) : (r g).val.det * (dual r g).val.det = 1 := by
  have : (dual r g).val.det = (r g)⁻¹.val.det := Matrix.det_transpose _
  rw [this, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]
  simp

lemma T_ex {F : Fld} (fF : FiniteDimensional ℚ F) (B₀ : Finset ℕ) : ∃ T : Finset (Ideal Zb), PolarisedDeformation.GreenbergWilesCohomology.Reps F T ∧ T.Nonempty ∧
    (∀ P ∈ T, (l : Zb) ∈ P ∨ ¬ Off B₀ P) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ ¬ Off B₀ P) → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P := by
  obtain ⟨T, h1, h2, h3⟩ := AutomorphyLiftingStatement.reps fF (fun P => P.IsMaximal ∧ ((l : Zb) ∈ P ∨ ¬ Off B₀ P)) (insert l B₀) fun P ⟨m, h⟩ =>
    ⟨m, fun o => h.elim (fun a => o l (Finset.mem_insert_self _ _) Fact.out a)
      fun a => a fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp⟩
  have cov : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ ¬ Off B₀ P) → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m h o => by
    obtain ⟨P', a, b⟩ := h3 P ⟨m, h⟩
    exact o P' a b
  refine ⟨T, ⟨fun P h => (h1 P h).1, h2⟩, ?_, fun P h => (h1 P h).2, cov⟩
  let j : Qb →ₐ[ℚ] Ql l := IsAlgClosed.lift
  obtain ⟨P, m, lP, -⟩ := EllipticTateModule.DihedralCaseInduction.exists_P (l := l) j
  obtain ⟨P', a, -⟩ := h3 P ⟨m, .inl lP⟩
  exact ⟨P', a⟩

lemma E_ex {F : Fld} (fF : FiniteDimensional ℚ F) (E₁ : Cf l) (f₁ : FiniteDimensional ℚ_[l] E₁) (T : Finset (Ideal Zb)) :
    ∃ E : Cf l, E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ ∀ P ∈ T, Large E F P := by
  induction T using Finset.induction_on with
  | empty => exact ⟨E₁, le_rfl, f₁, by simp⟩
  | insert P T _ ih =>
    obtain ⟨E, a, b, c⟩ := ih
    obtain ⟨E', b', c'⟩ := LocalLiftingRing.largeEx l F P fF
    refine ⟨E ⊔ E', a.trans le_sup_left, IntermediateField.finiteDimensional_sup E E', fun Q hQ => ?_⟩
    rcases Finset.mem_insert.1 hQ with rfl | h
    · exact fun j hj x hx => (le_sup_right : E' ≤ E ⊔ E') (c' j hj x hx)
    · exact fun j hj x hx => (le_sup_left : E ≤ E ⊔ E') (c Q h j hj x hx)

lemma residue_cyclotomic_eq_map (i : ZMod l →+* kl l) (g : G) : rs E (PolarisedDeformation.integralCyclotomicChar E g) = i (eb l g) := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  obtain ⟨e, h1, h2⟩ := eps_res (l := l) g
  have h3 : rs E (PolarisedDeformation.integralCyclotomicChar E g) = residue (Ol l) e := by
    refine congrArg (residue (Ol l)) (Subtype.ext ?_)
    exact h1.symm
  rw [h3, h2, (RingHom.ext_zmod i (ZMod.castHom (dvd_refl l) (kl l)))]
  rfl

lemma sum_e (T : Finset (Ideal Zb)) : ∑ P : T, (if (l : Zb) ∈ P.1 then 4 else 3) =
    3 * T.card + (T.filter fun P => (l : Zb) ∈ P).card := by
  rw [Finset.sum_coe_sort T fun P => if (l : Zb) ∈ P then 4 else 3]
  have : ∀ P ∈ T, (if (l : Zb) ∈ P then 4 else 3) = 3 + if (l : Zb) ∈ P then 1 else 0 := fun P _ => by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.card_filter]
  simp [mul_comm]


end TotallyRealModularity.DecompositionGroupFamilies
end
end

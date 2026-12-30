import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalProperty
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalRing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.SolutionMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

structure IsExt {L : Type} [CommRing L] {U D B : Type} [CommRing U] [CommRing D] [CommRing B] [Algebra L U] [Algebra L B]
    {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U) (φ : U →+* D) (t : MvPowerSeries (Fin m) L → D) (u : D)
    (q : B →ₐ[L] U) (ψ : MvPowerSeries (Fin m) L →ₐ[L] B) (ι : D →+ B) : Prop where
  onto : Function.Surjective q
  comp : ∀ r, q (ψ r) = π r
  ker : ∀ b, q b = 0 ↔ ∃ a, b = ι a
  inj : Function.Injective ι
  smul : ∀ r a, ψ r * ι a = ι (φ (π r) * a)
  onK : ∀ x, π x = 0 → ψ x = ι (u * t x)
  sq : ∀ a b, ι a * ι b = 0

theorem exists_ext (L : Dom E) {U : Type} [CommRing U] [Algebra L U] [ArtinSoluble.CA.IsCNL U] [IsLocalHom (algebraMap L U)]
    {𝔓 : Ideal U} [𝔓.IsPrime] {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U) (hπ : Function.Surjective π)
    (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L U a) {t : MvPowerSeries (Fin m) L → U ⧸ 𝔓}
    (ht : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π) (RingHom.ker π) t) (u : U ⧸ 𝔓) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra L B) (_ : ArtinSoluble.CA.IsCNL B) (_ : IsLocalHom (algebraMap L B))
      (q : B →ₐ[L] U) (ψ : MvPowerSeries (Fin m) L →ₐ[L] B) (ι : (U ⧸ 𝔓) →+ B),
      IsExt π (Ideal.Quotient.mk 𝔓) t u q ψ ι := by
  classical
  have cR : ArtinSoluble.CA.IsCNL (Smo.PS m L) := Smo.isCNL_ps₂
  have cR₂ : ArtinSoluble.CA.IsCNL (Smo.PS (m + 1) L) := Smo.isCNL_ps₂
  have hUn : Nontrivial U := inferInstance
  obtain ⟨incl, hiC, hiX⟩ := Smo.ev (n := m) (MvPowerSeries.C (σ := Fin (m + 1)) (R := L))
    (maximalIdeal (Smo.PS (m + 1) L)) (fun i => MvPowerSeries.X (Fin.castSucc i))
    (fun i => Smo.X_mem (π := RingHom.id (Smo.PS (m + 1) L)) Function.surjective_id _)
  obtain ⟨e₀, heC, heX⟩ := Smo.ev (n := m + 1) (MvPowerSeries.C (σ := Fin m) (R := L))
    (maximalIdeal (Smo.PS m L)) (Fin.lastCases (0 : Smo.PS m L) fun i => MvPowerSeries.X i)
    (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.lastCases_last]; exact zero_mem _
      · simp only [Fin.lastCases_castSucc]; exact Smo.X_mem (π := RingHom.id (Smo.PS m L)) Function.surjective_id _)
  have hei : ∀ r, e₀ (incl r) = r := fun r => by
    have := Smo.ps_ext (e₀.comp incl) (RingHom.id _) (fun i => by
      simp only [RingHom.comp_apply, hiX, heX, Fin.lastCases_castSucc]
      exact Smo.X_mem (π := RingHom.id (Smo.PS m L)) Function.surjective_id _)
      (fun a => by simp only [RingHom.comp_apply, hiC, heC, RingHom.id_apply])
      (fun i => by simp only [RingHom.comp_apply, hiX, heX, Fin.lastCases_castSucc, RingHom.id_apply]) r
    simpa using this
  set Z : Smo.PS (m + 1) L := MvPowerSeries.X (Fin.last m) with hZ
  have heZ : e₀ Z = 0 := by rw [hZ, heX, Fin.lastCases_last]
  set δ := CompatibilityTheory.MvPowerSeries.pderiv L (Fin.last m) with hδ
  have δZ : δ Z = 1 := by rw [hδ, hZ, MvPowerSeries.pderiv_X]; simp
  have δmul : ∀ a b, δ (a * b) = a * δ b + b * δ a := fun a b => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have δi : ∀ r, δ (incl r) = 0 := fun r => by
    have := Smo.Der.ext (φ := incl) (fun i => by rw [hiX]; exact Smo.X_mem (π := RingHom.id (Smo.PS (m + 1) L)) Function.surjective_id _)
      (d := fun r => δ (incl r)) (d' := fun _ => 0)
      ⟨fun x y => by rw [map_add, map_add], fun x y => by rw [map_mul, δmul, mul_comm (incl x), mul_comm (incl y)]⟩
      ⟨fun x y => by simp, fun x y => by simp⟩
      (fun a => by simp only [hiC, hδ, MvPowerSeries.pderiv_C])
      (fun i => by
        simp only [hiX, hδ, MvPowerSeries.pderiv_X]
        simp [Fin.castSucc_ne_last]) r
    simpa using this
  set φ₀ : Smo.PS m L →+* U ⧸ 𝔓 := (Ideal.Quotient.mk 𝔓).comp π with hφ₀
  have t0 : t 0 = 0 := by
    have := ht.mul 0 0 (zero_mem _)
    rwa [mul_zero, map_zero, zero_mul] at this
  set π₂ : Smo.PS (m + 1) L →+* U := π.comp e₀ with hπ₂
  set t₂ : Smo.PS (m + 1) L → U ⧸ 𝔓 := fun g => u * t (e₀ g) + φ₀ (e₀ (δ g)) with ht₂
  have K₂e : ∀ g, g ∈ RingHom.ker π₂ ↔ e₀ g ∈ RingHom.ker π := fun g => Iff.rfl
  have ht₂F : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π₂) (RingHom.ker π₂) t₂ := by
    refine ⟨fun x hx y hy => ?_, fun x y hy => ?_, fun x hx => ?_⟩
    · simp only [ht₂, map_add, ht.add _ hx _ hy, mul_add]; ring
    · have hy' : π (e₀ y) = 0 := hy
      have hey : e₀ y ∈ RingHom.ker π := hy'
      have h0 : φ₀ (e₀ y) = 0 := by rw [hφ₀, RingHom.comp_apply, hy', map_zero]
      show u * t (e₀ (x * y)) + φ₀ (e₀ (δ (x * y))) =
        ((Ideal.Quotient.mk 𝔓).comp π₂) x * (u * t (e₀ y) + φ₀ (e₀ (δ y)))
      rw [map_mul, ht.mul _ _ hey, δmul, map_add, map_mul, map_mul, map_add, map_mul, map_mul, h0]
      have hx : ((Ideal.Quotient.mk 𝔓).comp π₂) x = φ₀ (e₀ x) := rfl
      rw [hx]
      ring
    · show Ideal.Quotient.mk 𝔓 (π₂ x) = 0
      rw [hx, map_zero]
  set J := ht₂F.ker with hJ
  have hJK : ∀ g ∈ J, π₂ g = 0 := fun g hg => hg.1
  have hJne : J ≠ ⊤ := fun h => by
    have := hJK 1 (h ▸ Submodule.mem_top)
    rw [map_one] at this; exact one_ne_zero this
  have memJ : ∀ g, π₂ g = 0 → t₂ g = 0 → g ∈ J := fun g h1 h2 => ⟨h1, h2⟩
  have : Nontrivial (Smo.PS (m + 1) L ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJne
  have cB : ArtinSoluble.CA.IsCNL (Smo.PS (m + 1) L ⧸ J) :=
    ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (R := Smo.PS (m + 1) L) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hCl : IsLocalHom (MvPowerSeries.C (σ := Fin (m + 1)) (R := L)) :=
    ⟨fun a h => by simpa using h.map MvPowerSeries.constantCoeff⟩
  have : IsLocalHom (Ideal.Quotient.mk J) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have hBl : IsLocalHom (algebraMap L (Smo.PS (m + 1) L ⧸ J)) := by
    have e : algebraMap L (Smo.PS (m + 1) L ⧸ J) = (Ideal.Quotient.mk J).comp MvPowerSeries.C := rfl
    rw [e]; infer_instance
  let e₀ₐ : Smo.PS (m + 1) L →ₐ[L] Smo.PS m L := { e₀ with commutes' := fun a => heC a }
  let πₐ : Smo.PS m L →ₐ[L] U := { π with commutes' := hπC }
  let inclₐ : Smo.PS m L →ₐ[L] Smo.PS (m + 1) L := { incl with commutes' := fun a => hiC a }
  let q : (Smo.PS (m + 1) L ⧸ J) →ₐ[L] U := Ideal.Quotient.liftₐ J (πₐ.comp e₀ₐ) fun g hg => hJK g hg
  have hq : ∀ g, q (Ideal.Quotient.mk J g) = π (e₀ g) := fun g => rfl
  let ψ : Smo.PS m L →ₐ[L] (Smo.PS (m + 1) L ⧸ J) := (Ideal.Quotient.mkₐ L J).comp inclₐ
  have hψ : ∀ r, ψ r = Ideal.Quotient.mk J (incl r) := fun r => rfl
  have hφ₀s : Function.Surjective φ₀ := fun a => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨r, rfl⟩ := hπ b
    exact ⟨r, rfl⟩
  choose σ hσ using hφ₀s
  have tZ : ∀ r, π₂ (Z * incl r) = 0 ∧ t₂ (Z * incl r) = φ₀ r := fun r => by
    have e1 : e₀ (Z * incl r) = 0 := by rw [map_mul, heZ, zero_mul]
    refine ⟨by rw [hπ₂, RingHom.comp_apply, e1, map_zero], ?_⟩
    simp only [ht₂, e1, t0, mul_zero, zero_add, δmul, δZ, δi, mul_zero, zero_add, mul_one, hei]
  let ιf : U ⧸ 𝔓 → (Smo.PS (m + 1) L ⧸ J) := fun a => Ideal.Quotient.mk J (Z * incl (σ a))
  have ιadd : ∀ a b, ιf (a + b) = ιf a + ιf b := fun a b => by
    show Ideal.Quotient.mk J (Z * incl (σ (a + b))) =
      Ideal.Quotient.mk J (Z * incl (σ a)) + Ideal.Quotient.mk J (Z * incl (σ b))
    rw [← map_add, Ideal.Quotient.eq]
    have e : Z * incl (σ (a + b)) - (Z * incl (σ a) + Z * incl (σ b)) = Z * incl (σ (a + b) - (σ a + σ b)) := by
      rw [map_sub, map_add]; ring
    rw [e]
    obtain ⟨h1, h2⟩ := tZ (σ (a + b) - (σ a + σ b))
    refine memJ _ h1 ?_
    rw [h2, map_sub, map_add, hσ, hσ, hσ, sub_self]
  have ι0 : ιf 0 = 0 := by
    show Ideal.Quotient.mk J (Z * incl (σ 0)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨h1, h2⟩ := tZ (σ 0)
    exact memJ _ h1 (by rw [h2, hσ])
  let ι : (U ⧸ 𝔓) →+ (Smo.PS (m + 1) L ⧸ J) := { toFun := ιf, map_zero' := ι0, map_add' := ιadd }
  have hι : ∀ a, ι a = Ideal.Quotient.mk J (Z * incl (σ a)) := fun a => rfl
  have tsub : ∀ g h, π₂ g = 0 → π₂ h = 0 → t₂ (g - h) = t₂ g - t₂ h := fun g h hg hh => by
    have hgh : g - h ∈ RingHom.ker π₂ := by rw [RingHom.mem_ker, map_sub, hg, hh, sub_zero]
    have := ht₂F.add _ hgh h hh
    rw [sub_add_cancel] at this
    rw [this]; ring
  refine ⟨Smo.PS (m + 1) L ⧸ J, inferInstance, inferInstance, cB, hBl, q, ψ, ι, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    obtain ⟨r, rfl⟩ := hπ v
    exact ⟨Ideal.Quotient.mk J (incl r), by rw [hq, hei]⟩
  · intro r; rw [hψ, hq, hei]
  · intro b
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    constructor
    · intro hg
      rw [hq] at hg
      have hg2 : π₂ g = 0 := hg
      refine ⟨t₂ g, ?_⟩
      rw [hι, Ideal.Quotient.eq]
      obtain ⟨h1, h2⟩ := tZ (σ (t₂ g))
      refine memJ _ (by rw [map_sub, hg2, h1, sub_zero]) ?_
      rw [tsub _ _ hg2 h1, h2, hσ, sub_self]
    · rintro ⟨a, ha⟩
      rw [ha, hι, hq, map_mul, heZ, zero_mul, map_zero]
  · intro a b hab
    have h : ∀ a, t₂ (Z * incl (σ a)) = a := fun a => by rw [(tZ _).2, hσ]
    have hab' : Ideal.Quotient.mk J (Z * incl (σ a)) = Ideal.Quotient.mk J (Z * incl (σ b)) := hab
    rw [Ideal.Quotient.eq] at hab'
    have := hab'.2
    rw [tsub _ _ (tZ _).1 (tZ _).1, h, h, sub_eq_zero] at this
    exact this
  · intro r a
    rw [hψ, hι, hι, ← map_mul, Ideal.Quotient.eq]
    have e : incl r * (Z * incl (σ a)) - Z * incl (σ ((Ideal.Quotient.mk 𝔓) (π r) * a)) =
        Z * incl (r * σ a - σ ((Ideal.Quotient.mk 𝔓) (π r) * a)) := by
      rw [map_sub, map_mul]; ring
    rw [e]
    obtain ⟨h1, h2⟩ := tZ (r * σ a - σ ((Ideal.Quotient.mk 𝔓) (π r) * a))
    refine memJ _ h1 ?_
    rw [h2, map_sub, map_mul, hσ, hσ]
    exact sub_eq_zero.2 rfl
  · intro x hx
    rw [hψ, hι, Ideal.Quotient.eq]
    have hx2 : π₂ (incl x) = 0 := by rw [hπ₂, RingHom.comp_apply, hei, hx]
    obtain ⟨h1, h2⟩ := tZ (σ (u * t x))
    refine memJ _ (by rw [map_sub, hx2, h1, sub_zero]) ?_
    rw [tsub _ _ hx2 h1, h2, hσ]
    simp only [ht₂, hei, δi, map_zero, add_zero, sub_self]
  · intro a b
    rw [hι, hι, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have e : Z * incl (σ a) * (Z * incl (σ b)) = Z * (Z * incl (σ a * σ b)) := by rw [map_mul]; ring
    rw [e]
    have e1 : e₀ (Z * (Z * incl (σ a * σ b))) = 0 := by rw [map_mul, heZ, zero_mul]
    refine memJ _ (by rw [hπ₂, RingHom.comp_apply, e1, map_zero]) ?_
    simp only [ht₂, e1, t0, mul_zero, zero_add, δmul, δZ, δi, map_add, map_mul, heZ, hei, zero_mul, mul_zero, add_zero,
      map_zero]

theorem der_of_lift {F₁ : ImagQuad p} {F : Fld F₁} (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev)
    [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓} (ht : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π) (RingHom.ker π) t) (u : U c S ⧸ 𝔓)
    {B : Type} [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] [IsLocalHom (algebraMap L B)]
    {q : B →ₐ[L] U c S} {ψ : MvPowerSeries (Fin m) L →ₐ[L] B} {ι : (U c S ⧸ 𝔓) →+ B}
    (hB : IsExt π (Ideal.Quotient.mk 𝔓) t u q ψ ι)
    (P : Sol F n B) (hP : IsSol S P) (hPc : P.c = cmpMap (algebraMap L B) c) (hPq : P.map q = uSol c S) :
    ∃ d : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓,
      Smo.Der ((Ideal.Quotient.mk 𝔓).comp π) d ∧ (∀ a, d (MvPowerSeries.C a) = 0) ∧ ∀ x, π x = 0 → d x = u * t x := by
  classical
  have hUl : IsLocalHom (algebraMap L (U c S)) := isLocalHom_algebraMap L c S
  obtain ⟨φB, hφBl, hφB, -⟩ := lift L c S P hP hPc
  have mm : ∀ {R₁ R₂ R₃ : Type} (Q : Sol F n R₁) (g₁ : R₁ → R₂) (g₂ : R₂ → R₃), (Q.map g₁).map g₂ = Q.map (g₂ ∘ g₁) := by
    intro R₁ R₂ R₃ Q g₁ g₂
    cases Q
    simp only [Sol.map, Matrix.map_map]
    rfl
  have sec : ∀ v, q (φB v) = v := by
    have : Nontrivial (U c S ⧸ (⊥ : Ideal (U c S))) := Ideal.Quotient.nontrivial_iff.2 bot_ne_top
    have : ArtinSoluble.CA.IsCNL (U c S ⧸ (⊥ : Ideal (U c S))) :=
      ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hmk : IsLocalHom (Ideal.Quotient.mk (⊥ : Ideal (U c S))) :=
      Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (algebraMap L (U c S ⧸ (⊥ : Ideal (U c S)))) := by
      have e : algebraMap L (U c S ⧸ (⊥ : Ideal (U c S))) = (Ideal.Quotient.mk ⊥).comp (algebraMap L (U c S)) := rfl
      rw [e]; infer_instance
    have hc0 : ((uSol c S).map (Ideal.Quotient.mk (⊥ : Ideal (U c S)))).c =
        cmpMap (algebraMap L (U c S ⧸ (⊥ : Ideal (U c S)))) c := by
      funext v g
      simp only [Sol.map_c]
      exact cmpMap_map c (algebraMap L (U c S)) (Ideal.Quotient.mk ⊥) v g
    have hne : solIdeal c S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
    have hsolq : IsSol S ((uSol c S).map (Ideal.Quotient.mk (⊥ : Ideal (U c S)))) := (univ L c hc S hne).2.2 ⊥ bot_ne_top
    obtain ⟨ψ₀, -, -, huniq⟩ := lift L c S (B := U c S ⧸ (⊥ : Ideal (U c S)))
      ((uSol c S).map (Ideal.Quotient.mk (⊥ : Ideal (U c S)))) hsolq hc0
    let e₁ : U c S →ₐ[L] U c S ⧸ (⊥ : Ideal (U c S)) := (Ideal.Quotient.mkₐ L ⊥).comp (q.comp φB)
    have hql : IsLocalHom q.toRingHom := Function.Surjective.isLocalHom _ hB.onto
    have l₁ : IsLocalHom e₁ := by
      refine ⟨fun a h => ?_⟩
      exact hφBl.map_nonunit a (hql.map_nonunit _ (hmk.map_nonunit _ h))
    have l₂ : IsLocalHom (Ideal.Quotient.mkₐ L (⊥ : Ideal (U c S))) := ⟨fun a h => hmk.map_nonunit a h⟩
    have s₁ : (uSol c S).map e₁ = (uSol c S).map (Ideal.Quotient.mk (⊥ : Ideal (U c S))) := by
      have : (⇑e₁ : U c S → _) = Ideal.Quotient.mk ⊥ ∘ ⇑q ∘ ⇑φB := rfl
      rw [this, ← mm, ← mm, hφB, hPq]
    have s₂ : (uSol c S).map (Ideal.Quotient.mkₐ L (⊥ : Ideal (U c S))) =
        (uSol c S).map (Ideal.Quotient.mk (⊥ : Ideal (U c S))) := rfl
    have E := (huniq e₁ l₁ s₁).trans (huniq _ l₂ s₂).symm
    intro v
    have hv := congrArg (fun g : U c S →ₐ[L] U c S ⧸ (⊥ : Ideal (U c S)) => g v) E
    simp only [e₁, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hv
    have := Ideal.Quotient.eq.1 hv
    rwa [Submodule.mem_bot, sub_eq_zero] at this
  have hk : ∀ r, ∃ a, ψ r - φB (π r) = ι a := fun r =>
    (hB.ker _).1 (by rw [map_sub, hB.comp, sec, sub_self])
  choose d hd using hk
  have dI : ∀ r a, ψ r - φB (π r) = ι a → d r = a := fun r a h => hB.inj ((hd r).symm.trans h)
  have hφψ : ∀ r, φB (π r) = ψ r - ι (d r) := fun r => by rw [← hd]; abel
  refine ⟨d, ⟨fun x y => dI _ _ ?_, fun x y => dI _ _ ?_⟩, fun a => dI _ _ ?_, fun x hx => dI _ _ ?_⟩
  · rw [map_add, map_add, map_add, map_add, hφψ x, hφψ y]; abel
  · rw [map_mul, map_mul, map_mul, hφψ x, hφψ y]
    have e : ψ x * ψ y - (ψ x - ι (d x)) * (ψ y - ι (d y)) =
        ψ x * ι (d y) + ψ y * ι (d x) - ι (d x) * ι (d y) := by ring
    rw [e, hB.sq, sub_zero, hB.smul, hB.smul, ← map_add]
    rfl
  · have e1 : ψ (MvPowerSeries.C a) = algebraMap L B a := by
      rw [← ψ.commutes a]; rfl
    rw [e1, hπC, φB.commutes, sub_self, map_zero]
  · rw [hx, map_zero, sub_zero, hB.onK x hx]

end ArtinAllFieldsProofs.SquareZeroLiftDefects

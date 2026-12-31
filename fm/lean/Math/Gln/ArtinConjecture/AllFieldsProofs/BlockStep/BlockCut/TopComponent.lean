import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.CycleComponents
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ChainLevelVanishing
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialRealisation
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.TopComponentLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

set_option maxHeartbeats 1000000 in
theorem top_comp (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    [Fact p.Prime] (odd : 2 < p) (chk : (p : k) = 0) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) [IsDomain O] (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) {a : Fin r} (ha : dZ a.succ = (op t.Za).E) (hσ : dZ 0 = (op t.Zσ).E) :
    ∀ i, ∀ x₀ ∈ cyc Y.E (.span {ϖ}) (i + deg (((List.finRange (r + 1)).filter (· ≠ a.succ)).map some : List (Cap r)) + g),
      app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) _ x₀ - x₀ ∈ boundary₂ Y.E (.span {ϖ}) _ → app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) _ x₀ ∈ boundary₂ Y.E (.span {ϖ}) _ →
      ∃ y ∈ Y.dead (.span {ϖ}) i, (∃ k : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i) ∧
        (Φ.aug ∘[deg (((List.finRange (r + 1)).filter (· ≠ a.succ)).map some : List (Cap r))] word Φ.capB (((List.finRange (r + 1)).filter (· ≠ a.succ)).map some)) i (i + deg (((List.finRange (r + 1)).filter (· ≠ a.succ)).map some : List (Cap r)) + g) y - x₀
          ∈ boundary₂ Y.E (.span {ϖ}) _ := by
  classical
  set ω : List (Cap r) := ((List.finRange (r + 1)).filter (· ≠ a.succ)).map some with hωdef
  have hω : deg ω = r := top_deg_omega a
  rw [hω]
  intro i x₀ hx₀ he₀ hz₀
  have capCh : ∀ c, IsChainMapMod (Ideal.span {ϖ}) (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  obtain ⟨ε, hεε, halt⟩ := top_alt a
  have hεA : (ε : A) * (ε : A) = 1 := by rw [← Int.cast_mul, hεε, Int.cast_one]
  obtain ⟨k₀, hvan⟩ := top_vanish_at t odd su ker sec laws po hu faith h.Z
  obtain ⟨bmi, hbm⟩ := hvan i
  have hZc := top_comp_sub_mem_boundary laws.toCore hω halt i (i + r + g) rfl bmi hbm
  rw [ha] at hZc
  obtain ⟨Q, hQ⟩ := q_real t su h ne
  obtain ⟨M, hGeneratedGradedModule⟩ := gen_one_pow t odd su sec laws po hu faith
  obtain ⟨mu, hmu⟩ := unip_E t (opE := fun ν => (op ν).E) sec faith hu
  have hσϖ : Commute σ (DegreewiseAddEnd.of (ϖ • (1 : End Y.E))) :=
    (const _ (Set.mem_union_right _ (Set.mem_image_of_mem (· • (1 : End Y.E)) (Set.mem_insert ϖ _)))).1
  set eE : End Y.E := evalWords f (fun ν => (op (t.lift ν)).E) t.e with heE
  set e0E : End Y.E := evalWords f (fun ν => (op (t.lift ν)).E) t.e₀ with he0E
  set ZE : End Y.E := (op t.Z).E with hZE
  set ZaE : End Y.E := (op t.Za).E with hZaE
  set QE : End Y.E := evalWords id (fun ν => (op ν).E) Q with hQE
  set zE : End Y.E := u • t.z f (fun ν => (op ν).E) with hzE
  set zB : End Y.B := u • t.z f (fun ν => (op ν).B) with hzB
  set eM := evalWords id (t.v ∘ t.lift) t.e with heM
  set e0M := evalWords id (t.v ∘ t.lift) t.e₀ with he0M
  set QM := evalWords π t.v Q with hQM
  have hidem : eM * eM = eM := idem_mat t
  have rE : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) eM eE := IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e
  have r0 : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) e0M e0E := IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e₀
  have rZ : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) (t.v t.Z) ZE := IsPolynomiallyRealised.gen _
  have rZa : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) (t.v t.Za) ZaE := IsPolynomiallyRealised.gen _
  have rQ : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) QM QE := ⟨Q, rfl, rfl⟩
  obtain ⟨n, aa, bb, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  have hT : t.𝒯₀ ⊆ t.𝒯 := fun ν hν => (t.le hν).1
  set aa' := aa.map (algebraMap k O) with haa'
  set bb' := bb.map (algebraMap k O) with hbb'
  have hab' : aa' * bb' = eM := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : bb' * aa' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  set U := bb' * t.v t.Z * aa' with hU
  have key := tensorSpan_key hv hθ htri (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 hT _ t.Z.2)
  have hdet : U.det = algebraMap k O (∏ i, ζ i) * π s ^ n := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have := key i j (le_of_lt hij)
      rwa [if_neg (ne_of_lt hij : j ≠ i)] at this)]
    simp only [U]
    rw [Finset.prod_congr rfl fun i _ => (by simpa using key i i le_rfl), map_prod, ← h.Z, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hζi : ∀ i, ζ i ≠ 0 := by
    intro i h0
    have h1 : ζ i ^ (p - 1) = 1 := congrFun hζ i
    rw [h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hζ0 : (∏ i, ζ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hζi i
  obtain ⟨q, hq⟩ := cayleyHamilton_mul_aeval_eq_det U
  have hcomm : Commute U (Polynomial.aeval U q) := by
    simpa using (Commute.all Polynomial.X q).map (Polynomial.aeval U)
  have hq' : Polynomial.aeval U q * U = U.det • (1 : Matrix (Fin n) (Fin n) O) := by rw [← hcomm.eq, hq]
  obtain ⟨adj0, rAdj0⟩ := corner_poly su hba' (x := eE) (by rw [hab']; exact rE) (M := t.v t.Z) (y := eE * ZE * eE)
    (by rw [hab']; exact (rE.mul rZ).mul rE) q
  obtain ⟨c1, c2, c3, c4⟩ := top_corner hba' (t.v t.Z) (Polynomial.aeval U q) hq hq'
  rw [hab'] at c1 c2 c3 c4
  have hcan : algebraMap k O (∏ i, ζ i)⁻¹ * U.det = π s ^ n := by
    rw [hdet, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ0, map_one, one_mul]
  set AdjM := algebraMap k O (∏ i, ζ i)⁻¹ • (aa' * Polynomial.aeval U q * bb') with hAdjM
  set adjE : End Y.E := f (∏ i, ζ i)⁻¹ • adj0 with hadjE
  have rA : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) AdjM adjE := by
    have h1 := IsPolynomiallyRealised.smul (f (∏ i, ζ i)⁻¹) rAdj0
    rwa [sec] at h1
  have hDA : eM * t.v t.Z * eM * AdjM = π s ^ n • eM := by rw [hAdjM, Matrix.mul_smul, c1, smul_smul, hcan]
  have hAD : AdjM * (eM * t.v t.Z * eM) = π s ^ n • eM := by rw [hAdjM, Matrix.smul_mul, c2, smul_smul, hcan]
  have hEA : eM * AdjM = AdjM := by rw [hAdjM, Matrix.mul_smul, c3]
  have hAE : AdjM * eM = AdjM := by rw [hAdjM, Matrix.smul_mul, c4]
  have hU' : IsUnit (bb' * (t.v t.Za * e0M) * aa') := by
    have hx := tensorSpan_mul (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 hT _ t.Za.2)
      (tensorSpan_evp (v := t.v ∘ t.lift) (θ := t.θ ∘ t.lift) (𝒯 := t.𝒯) hζ (e := t.e₀)
        fun w hw => ⟨(t.idem₀.even w hw).1, fun ν hν => hT ((t.idem₀.even w hw).2 ν hν)⟩)
    have hu2 : IsUnit ((t.v t.Za, t.θ t.Za) * (evalWords id (t.v ∘ t.lift) t.e₀, evalWords id (t.θ ∘ t.lift) t.e₀)).2 := by
      rw [Prod.snd_mul, wordPolyEval_eq_algebraMap hθ, t.idem₀.one, map_one, mul_one]
      exact h.Za
    exact tensorSpan_tri hv hθ htri hx hu2 fun i => pow_ne_zero _ (hζi i)
  obtain ⟨Yc, yc, rYc, hYr, hYl⟩ := IsPolynomiallyRealised.corner su hba' (x := eE) (by rw [hab']; exact rE) (M := t.v t.Za * e0M)
    (y := eE * (ZaE * e0E) * eE) (by rw [hab']; exact (rE.mul (rZa.mul r0)).mul rE) hU'
  rw [hab'] at hYr hYl
  set yE : End Y.E := eE * yc * eE with hyE
  have rY : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) (eM * Yc * eM) yE := (rE.mul rYc).mul rE
  set G : End Y.E := eE * ZaE * e0E with hG
  have rG : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) (eM * t.v t.Za * e0M) G := (rE.mul rZa).mul r0
  set D : End Y.E := eE * ZE * eE with hD
  have rD : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) (eM * t.v t.Z * eM) D := (rE.mul rZ).mul rE
  have hGY : eM * t.v t.Za * e0M * (eM * Yc * eM) = eM := by
    calc eM * t.v t.Za * e0M * (eM * Yc * eM) = (eM * (t.v t.Za * e0M) * eM * Yc) * eM := by
          simp only [Matrix.mul_assoc]
      _ = eM := by rw [hYl, hidem]
  have fr : ∀ {M₁ M₂ : Matrix (Fin t.h) (Fin t.h) O} {x y : End Y.E}, IsPolynomiallyRealised π t.v (fun ν => (op ν).E) M₁ x →
      IsPolynomiallyRealised π t.v (fun ν => (op ν).E) M₂ y → M₁ = M₂ → ∀ v ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g),
      app x (i + r + g) v - app y (i + r + g) v ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro M₁ M₂ x y hx hy hM v hv
    rw [hM] at hx
    exact faith_rel t faith hx hy hv
  have rS : IsPolynomiallyRealised π t.v (fun ν => (op ν).E) (π s ^ n • eM) (s ^ n • eE) := by
    have h1 := IsPolynomiallyRealised.smul (s ^ n) rE
    rwa [map_pow] at h1
  have F1 := fr ((rD.mul rE).mul rQ) (rE.mul rZ) (by
    calc eM * t.v t.Z * eM * eM * QM = eM * t.v t.Z * (eM * eM) * QM := by simp only [Matrix.mul_assoc]
      _ = eM * t.v t.Z := by rw [hidem, ← hQ])
  have F2 := fr (rD.mul rA) rS hDA
  have F3 := fr (rA.mul rD) rS hAD
  have F4 := fr (rE.mul rA) rA hEA
  have F5 := fr (rE.mul rG) rG (by simp only [← Matrix.mul_assoc, hidem])
  have F6 := fr (((rA.mul rG).mul rY).mul rD) rS (by
    calc AdjM * (eM * t.v t.Za * e0M) * (eM * Yc * eM) * (eM * t.v t.Z * eM)
        = AdjM * ((eM * t.v t.Za * e0M) * (eM * Yc * eM)) * (eM * t.v t.Z * eM) := by rw [Matrix.mul_assoc AdjM]
      _ = π s ^ n • eM := by rw [hGY, hAE, hAD])
  let Fl : Y.E.X (i + r + g) →ₗ[A] Y.E.X (i + r + g) :=
    (Φ.aug (i + r) (i + r + g)).comp ((word Φ.capB ω i (i + r)).comp bmi)
  have hFc : ∀ x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g), Fl x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) := fun x hx =>
    (preserves_of_isChainMap laws.augmentation_compatibility (i + r) (i + r + g) rfl).1 _ ((pres_word capCh ω i (i + r) (by rw [hω])).1 _ (hbm x hx).1)
  let Rl : Y.E.X (i + r + g) →ₗ[A] Y.E.X (i + r + g) :=
    (app (eE * QE) (i + r + g)).comp (s ^ n • Fl) - (ε : A) • ((app (adjE * G) (i + r + g)).comp (s ^ k₀ • LinearMap.id))
  have hRl : ∀ x, Rl x = app (eE * QE) (i + r + g) (s ^ n • Fl x) - (ε : A) • app (adjE * G) (i + r + g) (s ^ k₀ • x) :=
    fun x => rfl
  have hRc : ∀ x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g), Rl x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro x hx
    rw [hRl]
    exact sub_mem (app_cyc _ (Submodule.smul_mem _ _ (hFc x hx)))
      (Submodule.smul_mem _ _ (app_cyc _ (Submodule.smul_mem _ _ hx)))
  have hZc' : ∀ x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g),
      app ZE (i + r + g) (Fl x) - ((ε : A) * s ^ k₀) • app (ZaE * e0E) (i + r + g) x ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro x hx
    rw [mul_smul, Int.cast_smul_eq_zsmul]
    exact hZc x hx
  have hA : ∀ x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g), app D (i + r + g) (Rl x) ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro x hx
    have hsx : s ^ k₀ • x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) := Submodule.smul_mem _ _ hx
    have a1 : app D (i + r + g) (app (eE * QE) (i + r + g) (s ^ n • Fl x)) - s ^ n • app eE (i + r + g) (app ZE (i + r + g) (Fl x))
        ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have h1 := F1 (s ^ n • Fl x) (Submodule.smul_mem _ _ (hFc x hx))
      rw [app_mul eE ZE, map_smul (app ZE (i + r + g)), map_smul (app eE (i + r + g))] at h1
      exact h1
    have a2 : s ^ n • app eE (i + r + g) (app ZE (i + r + g) (Fl x)) - ((ε : A) * s ^ k₀ * s ^ n) • app G (i + r + g) x
        ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have h1 := Submodule.smul_mem (boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g)) (s ^ n) (app_mem_boundaries eE (hZc' x hx))
      rw [map_sub, map_smul (app eE (i + r + g)), smul_sub, smul_smul, mul_comm (s ^ n)] at h1
      exact h1
    have a3 : app D (i + r + g) (app (adjE * G) (i + r + g) (s ^ k₀ • x)) - s ^ n • app eE (i + r + g) (app G (i + r + g) (s ^ k₀ • x))
        ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have h1 := F2 _ (app_cyc G hsx)
      rw [app_smul] at h1
      exact h1
    have a4 : s ^ n • app eE (i + r + g) (app G (i + r + g) (s ^ k₀ • x)) - (s ^ k₀ * s ^ n) • app G (i + r + g) x
        ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have h1 := Submodule.smul_mem (boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g)) (s ^ n) (F5 _ hsx)
      rw [smul_sub, map_smul (app G (i + r + g)), smul_smul, mul_comm (s ^ n)] at h1
      exact h1
    have hfin := sub_mem (add_mem a1 a2) (Submodule.smul_mem _ (ε : A) (add_mem a3 a4))
    rw [smul_add, smul_sub, smul_sub, smul_smul (ε : A) (s ^ k₀ * s ^ n), ← mul_assoc (ε : A)] at hfin
    rw [hRl, map_sub, map_smul (app D (i + r + g))]
    convert hfin using 1
    abel
  have hB : ∀ x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g), s ^ n • Rl x ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro x hx
    have hRx := hRc x hx
    have b1 : app adjE (i + r + g) (app D (i + r + g) (Rl x)) - s ^ n • app eE (i + r + g) (Rl x)
        ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have h1 := F3 _ hRx
      rw [app_smul] at h1
      exact h1
    have b2 := app_mem_boundaries adjE (hA x hx)
    have b3 : app eE (i + r + g) (Rl x) - Rl x ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have d1 : app eE (i + r + g) (app (eE * QE) (i + r + g) (s ^ n • Fl x)) - app (eE * QE) (i + r + g) (s ^ n • Fl x)
          ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) :=
        idem_E t (opE := fun ν => (op ν).E) sec faith (app_cyc QE (Submodule.smul_mem _ (s ^ n) (hFc x hx)))
      have d2 : app eE (i + r + g) (app (adjE * G) (i + r + g) (s ^ k₀ • x)) - app (adjE * G) (i + r + g) (s ^ k₀ • x)
          ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) :=
        F4 _ (app_cyc G (Submodule.smul_mem _ (s ^ k₀) hx))
      have h3 := sub_mem d1 (Submodule.smul_mem _ (ε : A) d2)
      rw [smul_sub] at h3
      rw [hRl, map_sub, map_smul (app eE (i + r + g))]
      convert h3 using 1
      abel
    have hfin := sub_mem (sub_mem b2 b1) (Submodule.smul_mem _ (s ^ n) b3)
    rw [smul_sub] at hfin
    convert hfin using 1
    abel
  have hC : ∀ x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g), Rl x ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro x hx
    have e : x = s ^ n • (σ ^ n) (i + r + g) x := (sigma_pow_right right n x).symm
    rw [e, map_smul]
    exact hB _ (sigma_pow_cyc ch.1 hσϖ n hx)
  have cons : ∀ t' ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g), app eE (i + r + g) t' - t' ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) →
      app (eE * ZE) (i + r + g) t' ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) →
      ∃ y ∈ Y.dead (Ideal.span {ϖ}) i, (∃ K : ℕ, (((zB - 1) ^ K : End Y.B).f i).hom y ∈ boundary₂ Y.B (Ideal.span {ϖ}) i) ∧
        Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) y) - app (zE ^ (M + 1)) (i + r + g) t'
          ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro t' ht'c ht'e ht'z
    have hDt : app D (i + r + g) t' ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have h1 := app_mem_boundaries (eE * ZE) ht'e
      rw [map_sub] at h1
      have h2 := add_mem h1 ht'z
      rw [sub_add_cancel] at h2
      exact h2
    have hσt := sigma_pow_cyc ch.1 hσϖ n ht'c
    set w := (ε : A) • app yE (i + r + g) (app D (i + r + g) ((σ ^ n) (i + r + g) t')) with hw
    have hwc : w ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) := Submodule.smul_mem _ _ (app_cyc _ (app_cyc _ hσt))
    set x := (σ ^ k₀) (i + r + g) w with hx
    have hxc : x ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) := sigma_pow_cyc ch.1 hσϖ k₀ hwc
    have hsx : s ^ k₀ • x = w := sigma_pow_right right k₀ w
    have hsw : s ^ n • w ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have e : s ^ n • w = (ε : A) • app yE (i + r + g) (app D (i + r + g) t') := by
        rw [hw, smul_comm (s ^ n) (ε : A), ← map_smul (app yE (i + r + g)) (s ^ n), ← map_smul (app D (i + r + g)) (s ^ n),
          sigma_pow_right right n t']
      rw [e]
      exact Submodule.smul_mem _ _ (app_mem_boundaries _ hDt)
    have hbx := hbm x hxc
    have hy₁ : s ^ n • bmi x ∈ Y.dead (Ideal.span {ϖ}) i := by
      refine ⟨Submodule.smul_mem _ _ hbx.1, ?_⟩
      show (Y.incl.f i).hom (s ^ n • bmi x) ∈ boundary₂ Y.W (Ideal.span {ϖ}) i
      have h1 := Submodule.smul_mem (boundary₂ Y.W (Ideal.span {ϖ}) i) (s ^ n) hbx.2
      have h2 : s ^ n • s ^ k₀ • Φ.m (i + r + g) i (app e0E (i + r + g) x) ∈ boundary₂ Y.W (Ideal.span {ϖ}) i := by
        have e : s ^ n • s ^ k₀ • Φ.m (i + r + g) i (app e0E (i + r + g) x) =
            Φ.m (i + r + g) i (app e0E (i + r + g) (s ^ n • w)) := by
          rw [← hsx]
          simp only [map_smul]
        rw [e]
        exact (preserves_of_isChainMap laws.m_isChainMap (i + r + g) i (by omega)).2 _ (app_mem_boundaries _ hsw)
      have h3 := add_mem h1 h2
      rw [smul_sub, sub_add_cancel, ← map_smul] at h3
      exact h3
    have hRx := hC x hxc
    have heQ : app eE (i + r + g) (app QE (i + r + g) (s ^ n • Fl x)) - t' ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have f6 := F6 _ hσt
      rw [app_smul, ← map_smul, sigma_pow_right right n t'] at f6
      have e3 : (ε : A) • app (adjE * G) (i + r + g) (s ^ k₀ • x) =
          app (adjE * G * yE * D) (i + r + g) ((σ ^ n) (i + r + g) t') := by
        rw [hsx, hw, map_smul, smul_smul, hεA, one_smul]
        rfl
      have e2 : app eE (i + r + g) (app QE (i + r + g) (s ^ n • Fl x)) =
          Rl x + (ε : A) • app (adjE * G) (i + r + g) (s ^ k₀ • x) := by
        rw [hRl, sub_add_cancel]
        rfl
      rw [e2, e3]
      have h4 := add_mem (add_mem hRx f6) ht'e
      convert h4 using 1
      abel
    set QB : End Y.B := evalWords id (fun ν => Φ.c false ^ (p - 2) • (op ν).B) Q with hQB
    have hQL : TopLifts Y.incl QB (evalWords id (fun ν => Φ.c false ^ (p - 2) • (op ν).W) Q) :=
      TopLifts.evalWordPoly_topLifts (fun ν => (top_lifts_op (op ν)).smul _) Q
    have hw₂ : app QB i (s ^ n • bmi x) ∈ Y.dead (Ideal.span {ϖ}) i := app_mem_dead_of_topLifts hQL hy₁
    have cAugL : ∀ ν, IntertwinesModBoundaries (Ideal.span {ϖ}) g Φ.aug (Φ.c false ^ (p - 2) • (op ν).B) (op ν).E := by
      intro ν
      have h1 := (intertwinesModBoundaries_of_inter (laws.op_aug ν)).smul (Φ.c false ^ (p - 2))
      refine IntertwinesModBoundaries.scal (c := 1) (c' := Φ.c false ^ (p - 1)) ?_ (by simp) (laws.root false)
      rw [one_smul]
      convert h1 using 1
      rw [smul_smul, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    have cCapL : ∀ cc ν, IntertwinesModBoundaries (Ideal.span {ϖ}) (capDeg cc) (Φ.capB cc) (Φ.c false ^ (p - 2) • (op ν).B)
        (Φ.c false ^ (p - 2) • (op ν).B) := fun cc ν => (intertwinesModBoundaries_of_inter (laws.op_capB ν cc)).smul _
    have comQ : IntertwinesModBoundaries (Ideal.span {ϖ}) g Φ.aug QB QE := com_evp_of_forall_com cAugL Q
    have comQc : ∀ cc, IntertwinesModBoundaries (Ideal.span {ϖ}) (capDeg cc) (Φ.capB cc) QB QB := fun cc => com_evp_of_forall_com (cCapL cc) Q
    have hcQ : Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) (app QB i (s ^ n • bmi x))) -
        app QE (i + r + g) (s ^ n • Fl x) ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      have hwy := (pres_word capCh ω i (i + r) (by rw [hω])).1 _ hy₁.1
      have h1 := (preserves_of_isChainMap laws.augmentation_compatibility (i + r) (i + r + g) rfl).2 _ (intertwinesModBoundaries_word capCh comQc ω i (i + r) (by rw [hω]) _ hy₁.1)
      rw [map_sub] at h1
      have h2 := comQ (i + r) (i + r + g) rfl _ hwy
      have h3 := add_mem h1 h2
      rw [sub_add_sub_cancel] at h3
      have e : Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) (s ^ n • bmi x)) = s ^ n • Fl x := by
        show _ = s ^ n • Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) (bmi x))
        simp only [map_smul]
      rw [e] at h3
      exact h3
    have hzL : TopLifts Y.incl zB (u • t.z f fun ν => (op ν).W) := by
      rw [hzB]
      exact ((((TopLifts.evalWordPoly_topLifts (fun ν => top_lifts_op (op (t.lift ν))) t.e).mul
        (TopLifts.evalWordPoly_topLifts (fun ν => top_lifts_op (op (t.lift ν))) t.e₀)).mul
        ((TopLifts.evalLinear_topLifts (fun ν => top_lifts_op (op ν)) t.ℓ).pow (p - 1))).mul
        (TopLifts.evalWordPoly_topLifts (fun ν => top_lifts_op (op (t.lift ν))) t.e)).smul u
    set y := app (zB ^ (M + 1)) i (app QB i (s ^ n • bmi x)) with hy
    have hyd : y ∈ Y.dead (Ideal.span {ϖ}) i := app_mem_dead_of_topLifts (hzL.pow (M + 1)) hw₂
    refine ⟨y, hyd, ⟨M, ?_⟩, ?_⟩
    · have h1 := hGeneratedGradedModule i _ (app_cyc zB hw₂.1)
      rw [hy, pow_succ, app_mul]
      exact h1
    · have hz : ∀ l : ℕ, ∀ v ∈ cyc Y.B (Ideal.span {ϖ}) i,
          Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) (app (zB ^ l) i v)) -
            app (zE ^ l) (i + r + g) (Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) v)) ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
        intro l
        induction l with
        | zero =>
          intro v _
          rw [pow_zero, pow_zero, app_one, app_one, sub_self]
          exact zero_mem _
        | succ l ih =>
          intro v hv
          rw [pow_succ, pow_succ, app_mul, app_mul]
          have h1 := ih _ (app_cyc zB hv)
          have h2 : app (zE ^ l) (i + r + g) (Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) (app zB i v))) -
              app (zE ^ l) (i + r + g) (app zE (i + r + g) (Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) v)))
              ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
            have h0 := app_mem_boundaries (zE ^ l) (comp_z t (f := f) u laws ω (by rw [hω]) rfl hv)
            rw [map_sub] at h0
            exact h0
          have h3 := add_mem h1 h2
          rw [sub_add_sub_cancel] at h3
          exact h3
      have hze : ∀ v ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g),
          app zE (i + r + g) (app eE (i + r + g) v) - app zE (i + r + g) v ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
        intro v hv
        have h1 := app_mem_boundaries (u • (eE * e0E * evalLetters f (fun ν => (op ν).E) t.ℓ ^ (p - 1)))
          (idem_E t (opE := fun ν => (op ν).E) sec faith hv)
        rw [map_sub] at h1
        exact h1
      have e5 : ∀ v, app (zE ^ (M + 1)) (i + r + g) v = app (zE ^ M) (i + r + g) (app zE (i + r + g) v) := fun v => by
        rw [pow_succ, app_mul]
      have s1 := hz (M + 1) _ hw₂.1
      have s2 := app_mem_boundaries (zE ^ (M + 1)) hcQ
      rw [map_sub] at s2
      have hQc : app QE (i + r + g) (s ^ n • Fl x) ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) :=
        app_cyc _ (Submodule.smul_mem _ _ (hFc x hxc))
      have s3 := app_mem_boundaries (zE ^ M) (hze _ hQc)
      rw [map_sub, ← e5, ← e5] at s3
      have s4 := app_mem_boundaries (zE ^ (M + 1)) heQ
      rw [map_sub] at s4
      have h5 := add_mem (sub_mem (add_mem s1 s2) s3) s4
      rw [hy]
      convert h5 using 1
      abel
  let K : Y.E.X (i + r + g) → Prop := fun v => v ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) ∧
    app eE (i + r + g) v - v ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) ∧
    app (eE * ZE) (i + r + g) v ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g)
  have hKapp : ∀ v w, v ∈ cyc Y.E (Ideal.span {ϖ}) (i + r + g) → K w → v - w ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) → K v := by
    intro v w hv hw hvw
    refine ⟨hv, ?_, ?_⟩
    · have h1 := app_mem_boundaries eE hvw
      rw [map_sub] at h1
      have h2 := sub_mem (add_mem h1 hw.2.1) hvw
      convert h2 using 1
      abel
    · have h1 := app_mem_boundaries (eE * ZE) hvw
      rw [map_sub] at h1
      have h2 := add_mem h1 hw.2.2
      rw [sub_add_cancel] at h2
      exact h2
  have hKcomp : ∀ y ∈ Y.dead (Ideal.span {ϖ}) i, (∃ K : ℕ, (((zB - 1) ^ K : End Y.B).f i).hom y ∈ boundary₂ Y.B (Ideal.span {ϖ}) i) →
      K (Φ.aug (i + r) (i + r + g) (word Φ.capB ω i (i + r) y)) := by
    intro y hy hgen
    refine ⟨(preserves_of_isChainMap laws.augmentation_compatibility (i + r) (i + r + g) rfl).1 _ ((pres_word capCh ω i (i + r) (by rw [hω])).1 _ hy.1), ?_, ?_⟩
    · exact comp_inR t u sec laws faith hy.1 hgen ω (by rw [hω]) rfl
    · have h1 := app_Z_aug_word_mem_boundaries t odd su ker sec laws po hu faith i y hy ω
      rw [hω] at h1
      exact app_mem_boundaries eE h1
  have hadd : ∀ v w, K v → K w → K (v + w) := fun v w hv hw => by
    refine ⟨add_mem hv.1 hw.1, ?_, ?_⟩
    · rw [map_add]
      have h1 := add_mem hv.2.1 hw.2.1
      convert h1 using 1
      abel
    · rw [map_add]
      exact add_mem hv.2.2 hw.2.2
  have hsmul : ∀ (c : A) v, K v → K (c • v) := fun c v hv => by
    refine ⟨Submodule.smul_mem _ _ hv.1, ?_, ?_⟩
    · rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hv.2.1
    · rw [map_smul]
      exact Submodule.smul_mem _ _ hv.2.2
  have hzero : K 0 := ⟨zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  have hNK : ∀ v, K v → K (app (zE ^ (M + 1) - 1) (i + r + g) v) := by
    intro v hv
    obtain ⟨y, hy, hgen, hc⟩ := cons v hv.1 hv.2.1 hv.2.2
    have hK2 : K (app (zE ^ (M + 1)) (i + r + g) v) := by
      refine hKapp _ _ (app_cyc _ hv.1) (hKcomp y hy hgen) ?_
      have h1 := neg_mem hc
      rwa [neg_sub] at h1
    rw [app_sub, app_one]
    refine ⟨sub_mem hK2.1 hv.1, ?_, ?_⟩
    · rw [map_sub]
      have h1 := sub_mem hK2.2.1 hv.2.1
      convert h1 using 1
      abel
    · rw [map_sub]
      exact sub_mem hK2.2.2 hv.2.2
  have hnil : ∀ v, K v → app ((zE ^ (M + 1) - 1) ^ mu) (i + r + g) v ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
    intro v hv
    have hKp : ∀ l : ℕ, K (app ((zE ^ (M + 1) - 1) ^ l) (i + r + g) v) := by
      intro l
      induction l with
      | zero => rw [pow_zero, app_one]; exact hv
      | succ l ih => rw [pow_succ', app_mul]; exact hNK _ ih
    have hTz : zE ^ (M + 1) - 1 = (∑ l ∈ Finset.range (M + 1), zE ^ l) * (zE - 1) := (geom_sum_mul zE (M + 1)).symm
    have hc : Commute (∑ l ∈ Finset.range (M + 1), zE ^ l) (zE - 1) :=
      Commute.sum_left _ _ _ fun l _ => ((Commute.refl zE).sub_right (Commute.one_right zE)).pow_left l
    have e : (zE ^ (M + 1) - 1) ^ mu = (zE - 1) ^ mu * (∑ l ∈ Finset.range (M + 1), zE ^ l) ^ mu := by
      rw [hTz, hc.mul_pow, (hc.pow_pow mu mu).eq]
    have h1 := hmu (i + r + g) _ (app_cyc ((∑ l ∈ Finset.range (M + 1), zE ^ l) ^ mu) hv.1)
    have h2 : app eE (i + r + g) (app ((zE ^ (M + 1) - 1) ^ mu) (i + r + g) v) ∈ boundary₂ Y.E (Ideal.span {ϖ}) (i + r + g) := by
      rw [e, app_mul]
      exact h1
    have h3 := sub_mem h2 (hKp mu).2.1
    rwa [sub_sub_cancel] at h3
  obtain ⟨t', hKt', ht'⟩ := top_solve (zE ^ (M + 1)) K hadd hsmul hzero hNK mu hnil (x₀ := x₀) ⟨hx₀, he₀, hz₀⟩
  obtain ⟨y, hy, hgen, hc⟩ := cons t' hKt'.1 hKt'.2.1 hKt'.2.2
  refine ⟨y, hy, hgen, ?_⟩
  have h1 := add_mem hc ht'
  rw [sub_add_sub_cancel] at h1
  exact h1

end ArtinAllFieldsProofs.PolynomialRealisedMatrices

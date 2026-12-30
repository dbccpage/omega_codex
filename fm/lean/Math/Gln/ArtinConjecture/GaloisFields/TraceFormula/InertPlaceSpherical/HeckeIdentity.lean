import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.TwistedAction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOutsideComparison
open DworkFamily.St ArtinGalois.PW ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {k : Fld} [NumberField k] [IsCMField k]

theorem above_eq (v : (places k).V) (hcv : conjOf v.1 = v.1) : ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v = {v.1} := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.above; rw [hcv]; exact Finset.insert_eq_of_mem (Finset.mem_singleton_self _)

theorem congO_of_valued_sub_one_le {G : Glob (maximalRealSubfield k) k} (Q : QL G) {N : ℕ} (x : GL (Fin N) (Q.w.adicCompletion k))
    (hx : x ∈ RamanujanSelberg.KO Q.w N) (a : ℕ)
    (h : ∀ i j, Valued.v ((x.val - 1) i j) ≤ Valued.v (((Ideal.absNorm Q.w.asIdeal ^ a : ℕ)) : Q.w.adicCompletion k)) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := Q.x) x.val a := by
  obtain ⟨h1, h2⟩ := norm_entry_le_one_and_norm_det_of_mem_KO Q.w hx
  exact ⟨h1, h2, fun i j => (Valued.toNormedField.norm_le_iff.mpr (h i j)).trans (norm_absNorm_pow_le_zpow_neg Q.w a)⟩

section glob
variable (g : GlobalChoices k) (Q : QL g.G) (hinv : ∀ x, g.c (g.c x) = x)
    (hn : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (hi : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) (hw : conjOf Q.w = Q.w)
include hinv hn hi hw

theorem cl1 (v : (places k).V) (hQv : Q.w = v.1) (n : ℕ) :
    ∀ t₁ : GL (Fin (2 * n + 1)) Q.x.K, t₁.val.IsDiag → (∀ i j, Q.σ (t₁.val i j) = t₁.val i j) →
    ∃ tv : RamanujanSelberg.G k (2 * n + 1), (∀ w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w tv = 1) ∧
      (∀ a b, (tv.val a b).1 = if a = b then 1 else 0) ∧
      cpt Q.w tv = t₁ ∧ tv.val.IsDiag ∧ g.bar tv = tv ∧ (t₁ = 1 → ∀ w, cpt w tv = 1) := by
  intro t₁ hdiag hfix
  refine ⟨RamanujanSelberg.finitePlaceEmbedding Q.w t₁, fun w' hw' => cpt_jFin_ne ?_ t₁, jFin_fst Q.w t₁, cpt_jFin_same Q.w t₁, ?_, ?_, ?_⟩
  · intro he; apply hw'; rw [he, above_eq v (hQv ▸ hw)]; exact Finset.mem_singleton.mpr hQv
  · intro a b hab
    show (RamanujanSelberg.finitePlaceEmbedding Q.w t₁).val a b = 0
    rw [jFin_val, Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.map_apply, Matrix.sub_apply, hdiag hab,
      Matrix.one_apply_ne hab, sub_zero, localEmbedding_zero, zero_add]
  · refine Units.ext (Matrix.ext fun a b => ?_)
    change g.c ((RamanujanSelberg.finitePlaceEmbedding Q.w t₁).val a b) = (RamanujanSelberg.finitePlaceEmbedding Q.w t₁).val a b
    rw [jFin_val, Matrix.add_apply, map_add, Matrix.map_apply, conj_localEmbedding₂ g Q hinv hn hi hw, Matrix.sub_apply, map_sub,
      hfix]
    congr 1
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · congr 1; congr 1; rw [Matrix.one_apply]; split_ifs <;> simp
  · rintro rfl w'; rw [map_one, map_one]

theorem cl2 (v : (places k).V) (hQv : Q.w = v.1) (n : ℕ) :
    ∀ (t : RamanujanSelberg.G k (2 * n + 1)) (t₁ : GL (Fin (2 * n + 1)) Q.x.K) (c : ℂ)
      (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ), cpt Q.w t = t₁ →
      (∀ s, Q.InLocalSymmetricSpace s → Φ0 s = c * if ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (Q.act s t₁.val) 0 then 1 else 0) →
      ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φ0 (cpt Q.w (g.act s t⁻¹)).val = c) ∧
        (Φ0 (cpt Q.w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
          cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
          cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _) := by
  obtain ⟨w0, hch⟩ := v
  dsimp only at hQv ⊢
  subst hQv
  intro t t₁ c Φ0 ht hΦ s hs
  have hS := inS_localComponent g Q hinv hn hi hw _ (inS_act g hinv s t⁻¹ hs)
  have hval : (cpt Q.w (g.act s t⁻¹)).val = Q.act (cpt Q.w s).val (t₁⁻¹).val := by
    rw [cpt_act g Q hinv hn hi hw, map_inv, ht]
  have hact : Q.act (cpt Q.w (g.act s t⁻¹)).val t₁.val = (cpt Q.w s).val := by
    rw [hval, act_act, inv_mul_cancel, Units.val_one, act_one']
  rw [hΦ _ hS, hact]
  refine ⟨fun hK => by rw [if_pos (congO_of_mem_KO_inert Q hK), mul_one], fun hne => ?_⟩
  have hC : ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := Q.x) (cpt Q.w s).val 0 := by
    by_contra hC; rw [if_neg hC, mul_zero] at hne; exact hne rfl
  obtain ⟨x, hx, hxv⟩ := exists_mem_KO_of_norm_le_one_of_norm_det_eq_one Q.w (cpt Q.w s).val hC.1 hC.2.1
  have hK : cpt Q.w s ∈ RamanujanSelberg.KO Q.w _ := by rwa [show cpt Q.w s = x from Units.ext hxv.symm]
  refine ⟨1, by rw [Units.val_one, map_one, mul_one], ?_, ?_⟩
  · rw [scalarGL_one₄, one_mul]; exact hK
  · rw [scalarGL_one₄, one_mul, hw]; exact hK

theorem adelicBounds_of_inertLocalBounds (v : (places k).V) (hQv : Q.w = v.1) (n : ℕ)
    (Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ) :
    ∀ B a y, ArtinGalois.AutomorphicHeckeAnalysis.Sx.InertLocalBounds Q Φν B a y → ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalFactorBounds n g (fun s => Φν (cpt Q.w s).val) v B a y := by
  have hab := above_eq v (hQv ▸ hw)
  obtain ⟨w0, hch⟩ := v
  dsimp only at hQv hab
  subst hQv
  intro B a y ⟨hsup, hinvar, hsupp, hmin⟩
  have hq : (0 : ℝ) < ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm (v := Q.w)))
  refine ⟨fun s _ => hsup _, fun s u hs hu => ?_, fun s hs hne => ?_, fun s hs hne r hr h1 h2 _ => ?_⟩
  · obtain ⟨hK, hcg⟩ := hu Q.w (by rw [hab]; exact Finset.mem_singleton_self _)
    show Φν (cpt Q.w (g.act s u)).val = Φν (cpt Q.w s).val
    rw [cpt_act g Q hinv hn hi hw]
    exact hinvar _ _ (congO_of_valued_sub_one_le Q _ hK a hcg)
  · obtain ⟨-, hent⟩ := hsupp _ hne
    refine ⟨1, by rw [Units.val_one, map_one, mul_one], fun _ _ => rfl, rfl, fun w' hw' i j => ?_⟩
    rw [hab, Finset.mem_singleton] at hw'
    subst hw'
    rw [scalarGL_one₄, one_mul, ← norm_le_one_iff', norm_mul]
    have e1 : ‖((((places k).q ⟨Q.w, hch⟩ ^ a : ℕ)) : Q.w.adicCompletion k)‖ ≤
        ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) ^ (-(a : ℤ)) := norm_absNorm_pow_le_zpow_neg Q.w a
    have e2 : ‖(cpt Q.w s).val i j‖ ≤ ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) ^ a := hent i j
    calc _ ≤ ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) ^ (-(a : ℤ)) * ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) ^ a :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = 1 := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hq.ne')]
  · rw [hab, Finset.prod_singleton]
    refine ⟨hmin _ hne r hr h1 h2, fun ha => ?_⟩
    subst ha
    have hent := (hsupp _ hne).2
    unfold ArtinGalois.KA.lowMinor
    refine det_int Q.w _ fun i j => ?_
    simp only [Matrix.of_apply]
    have := hent ⟨2 * n + 1 - r + i.val, by omega⟩ ⟨j.val, by omega⟩
    simpa using this

theorem cornerInv_of_local_invariant (v : (places k).V) (hQv : Q.w = v.1) (n : ℕ)
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ) :
    ∀ r b, (∀ s (u : Matrix (Fin r) (Fin r) Q.x.K), ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent u b → Φ0 (Q.act s (upperLeftBlockEmbed _ u)) = Φ0 s) →
      ArtinGalois.AutomorphicHeckeAnalysis.Sx.CornerInv n g (fun s => Φ0 (cpt Q.w s).val) v r b := by
  have hab := above_eq v (hQv ▸ hw)
  obtain ⟨w0, hch⟩ := v
  dsimp only at hQv hab
  subst hQv
  intro r b hloc s u hs hu
  obtain ⟨hK, hcg⟩ := hu Q.w (by rw [hab]; exact Finset.mem_singleton_self _)
  show Φ0 (cpt Q.w (g.act s _)).val = Φ0 (cpt Q.w s).val
  rw [cpt_act g Q hinv hn hi hw]
  unfold GlobalChoices.un
  split_ifs with hM
  · have e : (cpt Q.w hM.unit).val = upperLeftBlockEmbed (x := Q.x) (2 * n + 1) (cpt Q.w u).val := by
      refine Matrix.ext fun a c => ?_
      show ((hM.unit : Matrix _ _ (RamanujanSelberg.Ad k)) a c).2 Q.w = _
      rw [IsUnit.unit_spec]
      unfold upperLeftBlockEmbed
      simp only [Matrix.of_apply]
      split_ifs <;> rfl
    rw [e]
    exact hloc _ _ (congO_of_valued_sub_one_le Q _ hK b hcg)
  · rw [map_one, Units.val_one, act_one']

theorem apply_localComponent_eq_one_of_mem_KO (v : (places k).V) (hQv : Q.w = v.1) (n : ℕ)
    (Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ) :
    (∀ s, Q.InLocalSymmetricSpace s → ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent s 0 → Φν s = 1) → ∀ s, g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 (2 * n + 1) →
      Φν (cpt Q.w s).val = 1 := by
  obtain ⟨w0, hch⟩ := v
  dsimp only at hQv ⊢
  subst hQv
  intro hyp s hs hK
  exact hyp _ (inS_localComponent g Q hinv hn hi hw s hs) (congO_of_mem_KO_inert Q hK)

theorem apply_localComponent_act_conj_jFin (v : (places k).V) (hQv : Q.w = v.1) (n : ℕ) (t : RamanujanSelberg.G k (2 * n + 1))
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ) :
    (∀ s (x : GL (Fin (2 * n + 1)) Q.x.K), x ∈ RamanujanSelberg.KO Q.w _ →
        Φ0 (Q.act s (cpt Q.w t * x * (cpt Q.w t)⁻¹).val) = Φ0 s) →
      ∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ∀ x ∈ RamanujanSelberg.KO w _,
        Φ0 (cpt Q.w (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ0 (cpt Q.w s).val := by
  have hab := above_eq v (hQv ▸ hw)
  obtain ⟨w0, hch⟩ := v
  dsimp only at hQv hab
  subst hQv
  intro hyp s hs w' hw' x hx
  rw [hab, Finset.mem_singleton] at hw'
  subst hw'
  rw [cpt_act g Q hinv hn hi hw, map_mul, map_mul, map_inv, cpt_jFin_same]
  exact hyp _ x hx

theorem inert_hecke_identity_foldr (n : ℕ) (t : RamanujanSelberg.G k (2 * n + 1))
    (Φ0 Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K → ℂ) :
    ∀ (J : ℕ) (c : Fin J → ℂ) (l : Fin J → List (GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
      (∀ s, Φν s = ∑ j, c j * (l j).foldr (fun x F => ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc Q.w x F)
        (fun x => Φ0 (Q.act s (x * (cpt Q.w t)⁻¹).val)) (cpt Q.w t)) →
      ∀ s, g.InAdelicSymmetricSpace s → Φν (cpt Q.w s).val = ∑ j, c j * ((l j).map fun x =>
        (⟨Q.w, x⟩ : Σ w' : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w'.adicCompletion k))).foldr
        (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φ0 (cpt Q.w (g.act s (x * t⁻¹))).val) t := by
  intro J c l hyp s hs
  rw [hyp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hF : (fun x => Φ0 (cpt Q.w (g.act s (x * t⁻¹))).val) =
      fun x => (fun y => Φ0 (Q.act (cpt Q.w s).val (y * (cpt Q.w t)⁻¹).val)) (cpt Q.w x) := by
    funext x; rw [cpt_act g Q hinv hn hi hw, map_mul, map_inv]
  rw [hF]
  have := congrFun (hecke_cpt Q.w (l j) (fun y => Φ0 (Q.act (cpt Q.w s).val (y * (cpt Q.w t)⁻¹).val))) t
  exact congrArg (fun z => c j * z) this.symm

end glob
end ArtinGaloisProofs.InertOutsideComparison

import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem reduce_pow_sub_one {X : Cx A} {𝔟 : Ideal A} {i : ℤ} (a : End X) (y : X.X i)
    (hy : app a i y ∈ boundary₂ X 𝔟 i) :
    ∀ n : ℕ, app ((a - 1) ^ n) i y - ((-1 : A) ^ n) • y ∈ boundary₂ X 𝔟 i := by
  intro n
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, app_one, sub_self]; exact zero_mem _
  | succ n ih =>
    rw [pow_succ', app_mul, app_sub, app_one]
    have h1 : app a i (app ((a - 1) ^ n) i y) ∈ boundary₂ X 𝔟 i := by
      have e : app ((a - 1) ^ n) i y = (app ((a - 1) ^ n) i y - ((-1 : A) ^ n) • y) + ((-1 : A) ^ n) • y := by abel
      rw [e, map_add, map_smul]
      exact add_mem (app_mem_boundaries _ ih) (Submodule.smul_mem _ _ hy)
    have h2 := sub_mem h1 ih
    convert h2 using 1
    rw [pow_succ, mul_neg_one, neg_smul]
    abel

theorem comps_zero (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∀ i, ∀ y ∈ cyc Y.B (.span {ϖ}) i, (∃ k : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i) →
      (∀ η : List (Cap r), app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) (i + deg η + g) ((Φ.aug ∘[deg η] word Φ.capB η) i (i + deg η + g) y) ∈ boundary₂ Y.E (.span {ϖ}) (i + deg η + g)) →
      y ∈ boundary₂ Y.B (.span {ϖ}) i := by
  intro i y hyc ⟨m, hm⟩ hcomp
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ (Ideal.span {ϖ} : Ideal A) := fun n => by simp
  have cAug : ∀ ν, IntertwinesModBoundaries (.span {ϖ}) g Φ.aug ((1 : A) • (op ν).B) (Φ.c false • (op ν).E) := fun ν => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_aug ν)
  have cCapB : ∀ ν c, IntertwinesModBoundaries (.span {ϖ}) (capDeg c) (Φ.capB c) ((1 : A) • (op ν).B) ((1 : A) • (op ν).B) := fun ν c => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_capB ν c)
  have aAug : IntertwinesModBoundaries (.span {ϖ}) g Φ.aug (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) (evalWords f ((fun ν => (op ν).E) ∘ t.lift) t.e) :=
    intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩
  have aCap : ∀ c, IntertwinesModBoundaries (.span {ϖ}) (capDeg c) (Φ.capB c) (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e)
      (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) := fun c =>
    intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩
  have capCh : ∀ c, IsChainMapMod (.span {ϖ}) (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  have key : ∀ η : List (Cap r), Φ.aug (i + deg η) (i + deg η + g) (word Φ.capB η i (i + deg η)
      (app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) i y)) ∈ boundary₂ Y.E (.span {ϖ}) (i + deg η + g) := by
    intro η
    have hA := intertwinesModBoundaries_word capCh aCap η i (i + deg η) rfl y hyc
    have hw := (pres_word capCh η i (i + deg η) rfl).1 y hyc
    have hB := aAug (i + deg η) (i + deg η + g) rfl _ hw
    have hC : app (evalWords f ((fun ν => (op ν).E) ∘ t.lift) t.e) (i + deg η + g)
        (Φ.aug (i + deg η) (i + deg η + g) (word Φ.capB η i (i + deg η) y)) ∈ boundary₂ Y.E (.span {ϖ}) (i + deg η + g) :=
      hcomp η
    have hD := (preserves_of_isChainMap laws.augmentation_compatibility (i + deg η) (i + deg η + g) rfl).2 _ hA
    rw [map_sub] at hD
    have h4 := add_mem (add_mem hD hB) hC
    simpa using h4
  have hx : app (evalLetters f (fun ν => (op ν).B) t.ℓ) i
      (app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) i y) ∈ boundary₂ Y.B (.span {ϖ}) i := by
    have hxc := app_cyc (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) hyc
    generalize app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) i y = x at hxc key ⊢
    simp only [evalLetters, Finsupp.sum, app_sum, app_smul]
    refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_
    obtain ⟨kk, hk, hn⟩ := laws.ends ν (po hν)
    have h1 := null_app hn (add_zero i) hxc
    have h2 : (∑ η ∈ words r (b i), (kk η ∘[g] Φ.aug ∘[deg η] word Φ.capB η) i i) x ∈ boundary₂ Y.B (.span {ϖ}) i := by
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun η _ => ?_
      show kk η (i + deg η + g) i (Φ.aug (i + deg η) (i + deg η + g) (word Φ.capB η i (i + deg η) x)) ∈ _
      exact ((preserves_of_isChainMap (hk η)) (i + deg η + g) i (by omega)).2 _ (key η)
    have h3 := add_mem h1 h2
    simp only [Pi.sub_apply, Finset.sum_apply, LinearMap.sub_apply, mat_same, sub_add_cancel] at h3
    exact h3
  have hl : ∀ v, app (evalLetters f (fun ν => (op ν).B) t.ℓ) i v ∈ boundary₂ Y.B (.span {ϖ}) i →
      app (evalLetters f (fun ν => (op ν).B) t.ℓ ^ (p - 1)) i v ∈ boundary₂ Y.B (.span {ϖ}) i := by
    intro v hv
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ, app_mul]
    exact app_mem_boundaries _ hv
  have hz : app (u • t.z f (fun ν => (op ν).B)) i y ∈ boundary₂ Y.B (.span {ϖ}) i := by
    rw [app_smul]
    refine Submodule.smul_mem _ _ ?_
    show app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e₀ *
      evalLetters f (fun ν => (op ν).B) t.ℓ ^ (p - 1) * evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) i y ∈ boundary₂ Y.B (.span {ϖ}) i
    rw [app_mul, app_mul, app_mul]
    exact app_mem_boundaries _ (app_mem_boundaries _ (hl _ hx))
  have hred := reduce_pow_sub_one (u • t.z f (fun ν => (op ν).B)) y hz m
  have hm' : app ((u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y ∈ boundary₂ Y.B (.span {ϖ}) i := hm
  have h5 : ((-1 : A) ^ m) • y ∈ boundary₂ Y.B (.span {ϖ}) i := by
    have := sub_mem hm' hred
    simpa using this
  have h6 := Submodule.smul_mem _ ((-1 : A) ^ m) h5
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h6

end ArtinAllFieldsProofs.PolynomialRealisedMatrices

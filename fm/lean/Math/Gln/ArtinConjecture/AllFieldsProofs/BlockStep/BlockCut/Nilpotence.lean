import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem com_sub_of_com {X Y : Cx A} {𝔟 : Ideal A} {n : ℤ} {φ : Mat X Y} {a a' : End X} {b b' : End Y}
    (h : IntertwinesModBoundaries 𝔟 n φ a b) (h' : IntertwinesModBoundaries 𝔟 n φ a' b') : IntertwinesModBoundaries 𝔟 n φ (a - a') (b - b') := by
  intro i j hij v hv
  have h1 := sub_mem (h i j hij v hv) (h' i j hij v hv)
  simp only [app_sub, map_sub]
  convert h1 using 1
  abel

theorem com_mul_smul_sub_one_pow {X Y : Cx A} {𝔟 : Ideal A} {n : ℤ} {φ : Mat X Y} {e e0 l : End X} {e' e0' l' : End Y}
    (he : IntertwinesModBoundaries 𝔟 n φ e e') (he0 : IntertwinesModBoundaries 𝔟 n φ e0 e0') (hl : IntertwinesModBoundaries 𝔟 n φ (l ^ (p - 1)) (l' ^ (p - 1))) (u : A) (m : ℕ) :
    IntertwinesModBoundaries 𝔟 n φ (e * (u • (e * e0 * l ^ (p - 1) * e) - 1) ^ m) (e' * (u • (e' * e0' * l' ^ (p - 1) * e') - 1) ^ m) :=
  he.mul ((com_sub_of_com ((((he.mul he0).mul hl).mul he).smul u) IntertwinesModBoundaries.one).pow m)

theorem cut_nil (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar)
    (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∀ i, ∀ y ∈ Y.dead 𝔟 i, ∃ k : ℕ, (((u • t.z f fun ν => (op ν).B) * ((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i := by
  intro i y hy
  have hyc : y ∈ cyc Y.B 𝔟 i := hy.1
  obtain ⟨m, hm⟩ := unip_E t (opE := fun ν => (op ν).E) sec faith hu
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have cAug : ∀ ν, IntertwinesModBoundaries 𝔟 g Φ.aug ((1 : A) • (op ν).B) (Φ.c false • (op ν).E) := fun ν => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_aug ν)
  have cCapB : ∀ ν c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) ((1 : A) • (op ν).B) ((1 : A) • (op ν).B) := fun ν c => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_capB ν c)
  have aAug : IntertwinesModBoundaries 𝔟 g Φ.aug
      (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m)
      (evalWords f ((fun ν => (op ν).E) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).E) - 1) ^ m) :=
    com_mul_smul_sub_one_pow (p := p)
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩)
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cAug (t.lift ν)⟩)
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cAug ν) (p - 1)).scal (hone _) (laws.root false)) u m
  have aCap : ∀ c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c)
      (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m)
      (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) := fun c =>
    com_mul_smul_sub_one_pow (p := p)
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cCapB ν c) (p - 1)).scal (hone _) (hone _)) u m
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  have key : ∀ η : List (Cap r), Φ.aug (i + deg η) (i + deg η + g) (word Φ.capB η i (i + deg η)
      (app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y)) ∈
      boundary₂ Y.E 𝔟 (i + deg η + g) := by
    intro η
    have hA := intertwinesModBoundaries_word capCh aCap η i (i + deg η) rfl y hyc
    have hw := (pres_word capCh η i (i + deg η) rfl).1 y hyc
    have hB := aAug (i + deg η) (i + deg η + g) rfl _ hw
    have hC := hm (i + deg η + g) _ ((preserves_of_isChainMap laws.augmentation_compatibility (i + deg η) (i + deg η + g) rfl).1 _ hw)
    have hD := (preserves_of_isChainMap laws.augmentation_compatibility (i + deg η) (i + deg η + g) rfl).2 _ hA
    rw [map_sub] at hD
    have h4 := add_mem (add_mem hD hB) hC
    simpa using h4
  have hx : app (evalLetters f (fun ν => (op ν).B) t.ℓ) i
      (app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y) ∈ boundary₂ Y.B 𝔟 i := by
    have hxc := app_cyc (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) hyc
    generalize app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y = x at hxc key ⊢
    simp only [evalLetters, Finsupp.sum, app_sum, app_smul]
    refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_
    obtain ⟨kk, hk, hn⟩ := laws.ends ν (po hν)
    have h1 := null_app hn (add_zero i) hxc
    have h2 : (∑ η ∈ words r (b i), (kk η ∘[g] Φ.aug ∘[deg η] word Φ.capB η) i i) x ∈ boundary₂ Y.B 𝔟 i := by
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun η _ => ?_
      show kk η (i + deg η + g) i (Φ.aug (i + deg η) (i + deg η + g) (word Φ.capB η i (i + deg η) x)) ∈ _
      exact ((preserves_of_isChainMap (hk η)) (i + deg η + g) i (by omega)).2 _ (key η)
    have h3 := add_mem h1 h2
    simp only [Pi.sub_apply, Finset.sum_apply, LinearMap.sub_apply, mat_same, sub_add_cancel] at h3
    exact h3
  have hl : ∀ v, app (evalLetters f (fun ν => (op ν).B) t.ℓ) i v ∈ boundary₂ Y.B 𝔟 i →
      app (evalLetters f (fun ν => (op ν).B) t.ℓ ^ (p - 1)) i v ∈ boundary₂ Y.B 𝔟 i := by
    intro v hv
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ, app_mul]
    exact app_mem_boundaries _ hv
  refine ⟨m, ?_⟩
  show app (u • t.z f (fun ν => (op ν).B) * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y ∈ boundary₂ Y.B 𝔟 i
  rw [app_mul, app_smul]
  refine Submodule.smul_mem _ _ ?_
  show app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e₀ *
    evalLetters f (fun ν => (op ν).B) t.ℓ ^ (p - 1) * evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) i
    (app ((u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y) ∈ boundary₂ Y.B 𝔟 i
  rw [app_mul, app_mul, app_mul]
  exact app_mem_boundaries _ (app_mem_boundaries _ (hl _ hx))

end ArtinAllFieldsProofs.PolynomialRealisedMatrices

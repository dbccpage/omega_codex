import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Injectivity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Nilpotence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

section
variable {Y : BoundarySequence A} {Φ : Maps r Y} {𝔟 : Ideal A} {g : ℤ}

theorem comp_perm (capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c))
    (hcomm : ∀ c c', Null 𝔟 (capDeg c + capDeg c')
      (Φ.capB c ∘[capDeg c'] Φ.capB c' - (capDeg c * capDeg c').negOnePow • Φ.capB c' ∘[capDeg c] Φ.capB c))
    (augCh : IsChainMapMod 𝔟 g Φ.aug) {η η' : List (Cap r)} (hp : η.Perm η') :
    ∃ ε : ℤˣ, ∀ i (y : Y.B.X i), y ∈ cyc Y.B 𝔟 i → ∀ k j, i + deg η = k → k + g = j →
      Φ.aug k j (word Φ.capB η i k y) - ε • Φ.aug k j (word Φ.capB η' i k y) ∈ boundary₂ Y.E 𝔟 j := by
  obtain ⟨ε, hε⟩ := inj_perm capCh hcomm hp
  refine ⟨ε, fun i y hy k j hk hj => ?_⟩
  have h1 := hε [] (i := i) (j := k) (by simpa using hk) hy
  simp only [List.nil_append] at h1
  have h2 := (preserves_of_isChainMap augCh k j hj).2 _ h1
  rwa [map_sub, LinearMap.map_smul_of_tower] at h2

theorem aug_word_capB_mem_boundaries_of_duplicate (capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c))
    (hcomm : ∀ c c', Null 𝔟 (capDeg c + capDeg c')
      (Φ.capB c ∘[capDeg c'] Φ.capB c' - (capDeg c * capDeg c').negOnePow • Φ.capB c' ∘[capDeg c] Φ.capB c))
    (augCh : IsChainMapMod 𝔟 g Φ.aug) (two : ∃ d : A, 2 * d - 1 ∈ 𝔟) {η : List (Cap r)} {b : Fin (r + 1)} (hb : 2 ≤ η.count (some b))
    {i : ℤ} {y : Y.B.X i} (hy : y ∈ cyc Y.B 𝔟 i) {k j : ℤ} (hk : i + deg η = k) (hj : k + g = j) :
    Φ.aug k j (word Φ.capB η i k y) ∈ boundary₂ Y.E 𝔟 j :=
  (preserves_of_isChainMap augCh k j hj).2 _ (word_mem_boundaries_of_two_le_count capCh hcomm two (inj_capDeg_some b) hb hk hy)

end

theorem comp_z (t : Table p ι₀ ι k O) {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E}
    (u : A) (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (η : List (Cap r)) {i k j : ℤ}
    (hk : i + deg η = k) (hj : k + g = j) {w : Y.B.X i} (hw : w ∈ cyc Y.B 𝔟 i) :
    Φ.aug k j (word Φ.capB η i k (app (u • t.z f fun ν => (op ν).B) i w)) -
      app (u • t.z f fun ν => (op ν).E) j (Φ.aug k j (word Φ.capB η i k w)) ∈ boundary₂ Y.E 𝔟 j := by
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  have cAug : ∀ ν, IntertwinesModBoundaries 𝔟 g Φ.aug ((1 : A) • (op ν).B) (Φ.c false • (op ν).E) := fun ν => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_aug ν)
  have cCapB : ∀ ν c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) ((1 : A) • (op ν).B) ((1 : A) • (op ν).B) := fun ν c => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_capB ν c)
  have zAug : IntertwinesModBoundaries 𝔟 g Φ.aug (u • t.z f fun ν => (op ν).B) (u • t.z f fun ν => (op ν).E) :=
    ((((intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cAug (t.lift ν)⟩)).mul
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cAug ν) (p - 1)).scal (hone _) (laws.root false))).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩)).smul u
  have zCap : ∀ c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) (u • t.z f fun ν => (op ν).B) (u • t.z f fun ν => (op ν).B) := fun c =>
    ((((intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)).mul
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cCapB ν c) (p - 1)).scal (hone _) (hone _))).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)).smul u
  have h1 := (preserves_of_isChainMap laws.augmentation_compatibility k j hj).2 _ (intertwinesModBoundaries_word capCh zCap η i k hk w hw)
  have h2 := zAug k j hj _ ((pres_word capCh η i k hk).1 w hw)
  rw [map_sub] at h1
  have h3 := add_mem h1 h2
  simpa using h3

theorem comp_inR (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E}
    (u : A) (sec : ∀ c, π (f c) = algebraMap k O c) (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ)
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {i : ℤ} {y : Y.B.X i} (hyc : y ∈ cyc Y.B 𝔟 i)
    (hgen : ∃ K : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ K : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i)
    (η : List (Cap r)) {k j : ℤ} (hk : i + deg η = k) (hj : k + g = j) :
    app (evalWords f ((fun ν => (op ν).E) ∘ t.lift) t.e) j (Φ.aug k j (word Φ.capB η i k y)) - Φ.aug k j (word Φ.capB η i k y)
      ∈ boundary₂ Y.E 𝔟 j := by
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  set zB : End Y.B := u • t.z f fun ν => (op ν).B
  set zE : End Y.E := u • t.z f fun ν => (op ν).E
  set eE : End Y.E := evalWords f ((fun ν => (op ν).E) ∘ t.lift) t.e
  have ezE : ∀ x ∈ cyc Y.E 𝔟 j, app eE j (app zE j x) - app zE j x ∈ boundary₂ Y.E 𝔟 j := by
    intro x hx
    have hX : app (evalWords f ((fun ν => (op ν).E) ∘ t.lift) t.e₀ * evalLetters f (fun ν => (op ν).E) t.ℓ ^ (p - 1) * eE) j x ∈ cyc Y.E 𝔟 j :=
      app_cyc _ hx
    have h1 := idem_E t (opE := fun ν => (op ν).E) sec faith hX
    have h2 := Submodule.smul_mem _ u h1
    rw [smul_sub] at h2
    convert h2 using 2
    · show app eE j (u • app (t.z f fun ν => (op ν).E) j x) = _
      rw [map_smul]
      simp only [Table.z, app_mul]
      rfl
    · show u • app (t.z f fun ν => (op ν).E) j x = _
      simp only [Table.z, app_mul]
      rfl
  obtain ⟨K, hK⟩ := hgen
  have yz : y - app zB i (app (∑ l ∈ Finset.range K, (1 - zB) ^ l) i y) ∈ boundary₂ Y.B 𝔟 i := by
    have e1 : zB * (∑ l ∈ Finset.range K, (1 - zB) ^ l) = 1 - (1 - zB) ^ K := by
      have := mul_geom_sum (1 - zB) K
      rw [sub_sub_cancel_left, neg_mul] at this
      rw [← neg_neg (zB * _), this, neg_sub]
    have e2 : (1 - zB) ^ K = (-1) ^ K * (zB - 1) ^ K := by rw [← neg_pow, neg_sub]
    have h1 : app ((1 - zB) ^ K) i y ∈ boundary₂ Y.B 𝔟 i := by rw [e2, app_mul]; exact app_mem_boundaries _ hK
    rw [← app_mul, e1, app_sub, app_one, sub_sub_cancel]
    exact h1
  set w := app (∑ l ∈ Finset.range K, (1 - zB) ^ l) i y
  have hw : w ∈ cyc Y.B 𝔟 i := app_cyc _ hyc
  have a1 : Φ.aug k j (word Φ.capB η i k y) - Φ.aug k j (word Φ.capB η i k (app zB i w)) ∈ boundary₂ Y.E 𝔟 j := by
    have := (preserves_of_isChainMap laws.augmentation_compatibility k j hj).2 _ ((pres_word capCh η i k hk).2 _ yz)
    simpa [map_sub] using this
  have a2 := comp_z t (f := f) u laws η hk hj hw
  have a12 := add_mem a1 a2
  rw [sub_add_sub_cancel] at a12
  have a3 := ezE _ ((preserves_of_isChainMap laws.augmentation_compatibility k j hj).1 _ ((pres_word capCh η i k hk).1 w hw))
  have a4 := app_mem_boundaries eE a12
  rw [map_sub] at a4
  have := sub_mem (add_mem a4 a3) a12
  convert this using 1
  abel

theorem comp_kos {Y : BoundarySequence A} {Φ : Maps r Y} {𝔟 : Ideal A} {g : ℤ} {φ : Finset (Fin r) → Mat Y.B Y.E}
    (kos : ∀ J : Finset (Fin r), ∃ u : Aˣ, Null 𝔟 (g + J.card) (φ J - u • Φ.aug ∘[J.card] word Φ.capB (J.sort.map fun a => some a.succ)))
    (J : Finset (Fin r)) : ∃ v : Aˣ, ∀ i (y : Y.B.X i), y ∈ cyc Y.B 𝔟 i →
      φ J i (i + (g + J.card)) y - (v : A) • Φ.aug (i + J.card) (i + (g + J.card)) (word Φ.capB (J.sort.map fun a => some a.succ) i (i + J.card) y)
        ∈ boundary₂ Y.E 𝔟 (i + (g + J.card)) := by
  obtain ⟨v, hv⟩ := kos J
  refine ⟨v, fun i y hy => ?_⟩
  have h1 := null_app hv (show i + (g + J.card) = i + (g + J.card) from rfl) hy
  simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, Units.smul_def, LinearMap.smul_apply] at h1
  rwa [comp_app _ _ (show i + J.card = i + J.card from rfl)] at h1

theorem nil_cyc (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar)
    (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∃ m : ℕ, ∀ i, ∀ y ∈ cyc Y.B 𝔟 i, (((u • t.z f fun ν => (op ν).B) * ((u • t.z f fun ν => (op ν).B) - 1) ^ m : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i := by
  obtain ⟨m, hm⟩ := unip_E t (opE := fun ν => (op ν).E) sec faith hu
  refine ⟨m, fun i y hyc => ?_⟩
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
  show app (u • t.z f (fun ν => (op ν).B) * (u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y ∈ boundary₂ Y.B 𝔟 i
  rw [app_mul, app_smul]
  refine Submodule.smul_mem _ _ ?_
  show app (evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e * evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e₀ *
    evalLetters f (fun ν => (op ν).B) t.ℓ ^ (p - 1) * evalWords f ((fun ν => (op ν).B) ∘ t.lift) t.e) i
    (app ((u • t.z f (fun ν => (op ν).B) - 1) ^ m) i y) ∈ boundary₂ Y.B 𝔟 i
  rw [app_mul, app_mul, app_mul]
  exact app_mem_boundaries _ (app_mem_boundaries _ (hl _ hx))


theorem gen_one_pow (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p 𝔟 g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar)
    (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E))) :
    ∃ m : ℕ, ∀ i, ∀ y ∈ cyc Y.B 𝔟 i,
      ((((u • t.z f fun ν => (op ν).B) - 1) ^ m * (u • t.z f fun ν => (op ν).B) ^ m : End Y.B).f i).hom y ∈ boundary₂ Y.B 𝔟 i := by
  obtain ⟨m, hm⟩ := nil_cyc t odd su sec laws po hu faith
  refine ⟨m + 1, fun i y hy => ?_⟩
  set x : End Y.B := u • t.z f fun ν => (op ν).B
  have hc : Commute ((x - 1) ^ m) x := ((Commute.refl x).sub_left (Commute.one_left x)).pow_left m
  have hc2 : Commute ((x - 1) ^ m) (x ^ m) := hc.pow_right m
  have e : (x - 1) ^ (m + 1) * x ^ (m + 1) = ((x - 1) * x ^ m) * (x * (x - 1) ^ m) := by
    rw [pow_succ', pow_succ, mul_assoc (x - 1), ← mul_assoc ((x - 1) ^ m), hc2.eq, mul_assoc (x ^ m), ← hc.eq]
    simp only [mul_assoc]
  show app ((x - 1) ^ (m + 1) * x ^ (m + 1)) i y ∈ _
  rw [e, app_mul]
  exact app_mem_boundaries _ (hm i y hy)

end ArtinAllFieldsProofs.PolynomialRealisedMatrices

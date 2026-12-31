import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.CycleComponents
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ChainLevelVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

section Words
variable {r : ℕ}

theorem top_deg_some (L : List (Fin (r + 1))) : deg (L.map some : List (Cap r)) = L.length := by
  induction L with
  | nil => simp [deg]
  | cons c L ih =>
    rw [List.map_cons, deg_cons, ih]
    simp [capDeg, add_comm]

theorem top_len_filter (c : Fin (r + 1)) : ((List.finRange (r + 1)).filter (· ≠ c)).length = r := by
  have h1 : (List.finRange (r + 1)).filter (· ≠ c) = (List.finRange (r + 1)).erase c := by
    rw [(List.nodup_finRange (r + 1)).erase_eq_filter c]
    exact List.filter_congr fun x _ => by by_cases h : x = c <;> simp [h]
  rw [h1, List.length_erase_of_mem (List.mem_finRange c), List.length_finRange]
  simp

theorem top_deg_omega (a : Fin r) :
    deg (((List.finRange (r + 1)).filter (· ≠ a.succ)).map some : List (Cap r)) = r := by
  rw [top_deg_some, top_len_filter]

theorem top_alt_get (L : List (Fin (r + 1))) (hL : L.length = r + 1) :
    alt (L.map some : List (Cap r)) =
      ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).submatrix (fun i => L.get (Fin.cast hL.symm i)) id).det := by
  rw [alt]
  congr 1
  ext i c
  have hi : i.1 < L.length := by omega
  simp [Matrix.one_apply, List.getElem?_map, List.getElem?_eq_getElem hi]

theorem top_alt (a : Fin r) : ∃ ε : ℤ, ε * ε = 1 ∧ ∀ b : Fin (r + 1),
    alt (some b :: ((List.finRange (r + 1)).filter (· ≠ a.succ)).map some : List (Cap r)) = if b = a.succ then ε else 0 := by
  classical
  set F := (List.finRange (r + 1)).filter (· ≠ a.succ) with hF
  have hlen : ∀ b : Fin (r + 1), (b :: F).length = r + 1 := fun b => by rw [List.length_cons, hF, top_len_filter]
  have hmap : ∀ b : Fin (r + 1), (some b :: F.map some : List (Cap r)) = (b :: F).map some := fun b => rfl
  have hnd : (a.succ :: F).Nodup := by
    refine List.Nodup.cons ?_ ((List.nodup_finRange (r + 1)).filter _)
    simp [hF]
  set ρ : Fin (r + 1) → Fin (r + 1) := fun i => (a.succ :: F).get (Fin.cast (hlen a.succ).symm i) with hρ
  have hinj : Function.Injective ρ := by
    intro i j hij
    have := (List.nodup_iff_injective_get.1 hnd) hij
    simpa [Fin.ext_iff] using this
  set τ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨(Equiv.Perm.sign τ : ℤ), ?_, fun b => ?_⟩
  · rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  all_goals try simp only [Int.cast_id]
  rw [hmap, top_alt_get _ (hlen b)]
  split_ifs with hb
  · subst hb
    have e : (fun i => (a.succ :: F).get (Fin.cast (hlen a.succ).symm i)) = τ := rfl
    rw [e, Matrix.det_permute, Matrix.det_one, mul_one, Int.cast_id]
  · have hmem : b ∈ F := by simp [hF, hb]
    obtain ⟨n, hn, hnb⟩ := List.getElem_of_mem hmem
    refine Matrix.det_zero_of_row_eq (i := 0) (j := ⟨n + 1, by have := hlen b; simp at this; omega⟩) ?_ ?_
    · simp [Fin.ext_iff]
    · ext c
      have e1 : ∀ (i j : ℕ) (hi : i < (b :: F).length) (hj : j < (b :: F).length), i = 0 → j = n + 1 →
          (b :: F)[i] = (b :: F)[j] := by
        rintro i j hi hj rfl rfl; simp [hnb]
      simp only [Matrix.submatrix_apply, List.get_eq_getElem]
      rw [e1 _ (n + 1) _ (by simp; omega) (by simp) rfl]
      rfl
end Words

variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

section Incl
variable {Y : BoundarySequence A} {Φ : Maps r Y} {𝔟 : Ideal A} {g : ℤ} {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)}
  {op : ι → Y.SequenceOperator} {own : Set ι}

theorem top_word_incl (core : Φ.Core p 𝔟 g Z dZ op own) : ∀ (η : List (Cap r)) {i j : ℤ}, i + deg η = j →
    ∀ y ∈ cyc Y.B 𝔟 i, word Φ.capW η i j ((Y.incl.f i).hom y) - (Y.incl.f j).hom (word Φ.capB η i j y) ∈ boundary₂ Y.W 𝔟 j
  | [], i, j, h, y, hy => by
    obtain rfl : i = j := by simp [deg] at h; omega
    simp [word]
  | c :: η, i, j, h, y, hy => by
    rw [deg_cons] at h
    simp only [word]
    rw [comp_app _ _ (rfl : i + deg η = _), comp_app _ _ (rfl : i + deg η = _)]
    have ih := top_word_incl core η rfl y hy
    have h1 := (preserves_of_isChainMap (core.cap_isChainMap c).2.1 (i + deg η) j (by omega)).2 _ ih
    rw [map_sub] at h1
    have hw := (pres_word (fun c => (core.cap_isChainMap c).1) η i (i + deg η) rfl).1 y hy
    have h2 := null_app (core.cap_incl c) (show i + deg η + capDeg c = j by omega) hw
    simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app (Φ.capW c) (mat Y.incl) (add_zero _),
      comp_app (mat Y.incl) (Φ.capB c) (show i + deg η + capDeg c = j by omega), mat_same] at h2
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

end Incl

section Lifts
variable {B W : Cx A} {ic : B ⟶ W}

def TopLifts (ic : B ⟶ W) (a : End B) (b : End W) : Prop := a ≫ ic = ic ≫ b

theorem TopLifts.one : TopLifts ic 1 1 := by
  simp [TopLifts, End.one_def]

theorem TopLifts.mul {a a' : End B} {b b' : End W} (h : TopLifts ic a b) (h' : TopLifts ic a' b') :
    TopLifts ic (a * a') (b * b') := by
  unfold TopLifts at *
  rw [End.mul_def, End.mul_def, Category.assoc, h, ← Category.assoc, h', Category.assoc]

theorem TopLifts.add {a a' : End B} {b b' : End W} (h : TopLifts ic a b) (h' : TopLifts ic a' b') :
    TopLifts ic (a + a') (b + b') := by
  unfold TopLifts at *
  rw [Preadditive.add_comp, Preadditive.comp_add, h, h']

theorem TopLifts.smul {a : End B} {b : End W} (h : TopLifts ic a b) (c : A) : TopLifts ic (c • a) (c • b) := by
  unfold TopLifts at *
  rw [Linear.smul_comp, Linear.comp_smul, h]

theorem TopLifts.sub {a a' : End B} {b b' : End W} (h : TopLifts ic a b) (h' : TopLifts ic a' b') :
    TopLifts ic (a - a') (b - b') := by
  unfold TopLifts at *
  rw [Preadditive.sub_comp, Preadditive.comp_sub, h, h']

theorem TopLifts.pow {a : End B} {b : End W} (h : TopLifts ic a b) : ∀ n : ℕ, TopLifts ic (a ^ n) (b ^ n)
  | 0 => by simpa using TopLifts.one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

theorem TopLifts.sum {τ : Type*} (s : Finset τ) {a : τ → End B} {b : τ → End W} (h : ∀ x ∈ s, TopLifts ic (a x) (b x)) :
    TopLifts ic (∑ x ∈ s, a x) (∑ x ∈ s, b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TopLifts]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem TopLifts.prod {κ : Type*} {a : κ → End B} {b : κ → End W} (h : ∀ ν, TopLifts ic (a ν) (b ν)) :
    ∀ w : List κ, TopLifts ic (w.map a).prod (w.map b).prod
  | [] => by simpa using TopLifts.one
  | ν :: w => by simpa using (h ν).mul (TopLifts.prod h w)

theorem TopLifts.evalWordPoly_topLifts {κ C : Type*} [Zero C] {f : C → A} {a : κ → End B} {b : κ → End W} (h : ∀ ν, TopLifts ic (a ν) (b ν))
    (P : List κ →₀ C) : TopLifts ic (evalWords f a P) (evalWords f b P) := by
  unfold ArtinAllFields.EF.BlockStep₂.evalWords Finsupp.sum
  exact TopLifts.sum _ fun w _ => (TopLifts.prod h w).smul _

theorem TopLifts.evalLinear_topLifts {κ C : Type*} [Zero C] {f : C → A} {a : κ → End B} {b : κ → End W} (h : ∀ ν, TopLifts ic (a ν) (b ν))
    (ℓ : κ →₀ C) : TopLifts ic (evalLetters f a ℓ) (evalLetters f b ℓ) := by
  unfold ArtinAllFields.EF.BlockStep₂.evalLetters Finsupp.sum
  exact TopLifts.sum _ fun w _ => (h w).smul _

theorem TopLifts.apply {a : End B} {b : End W} (h : TopLifts ic a b) (i : ℤ) (y : B.X i) :
    (ic.f i).hom (app a i y) = app b i ((ic.f i).hom y) := by
  have := congrArg (fun φ : B ⟶ W => (φ.f i).hom y) h
  simpa [app, HomologicalComplex.comp_f] using this

end Lifts

theorem app_mem_dead_of_topLifts {Y : BoundarySequence A} {𝔟 : Ideal A} {a : End Y.B} {b : End Y.W} (h : TopLifts Y.incl a b) {i : ℤ} {y : Y.B.X i}
    (hy : y ∈ Y.dead 𝔟 i) : app a i y ∈ Y.dead 𝔟 i := by
  refine ⟨app_cyc a hy.1, ?_⟩
  show (Y.incl.f i).hom (app a i y) ∈ boundary₂ Y.W 𝔟 i
  rw [h.apply]
  exact app_mem_boundaries b hy.2

theorem top_lifts_op {Y : BoundarySequence A} (o : Y.SequenceOperator) : TopLifts Y.incl o.B o.W := o.incl

theorem com_evp_of_forall_com {X Y : Cx A} {𝔟 : Ideal A} {n : ℤ} {φ : Mat X Y} {κ : Type} {a : κ → End X} {b : κ → End Y}
    (h : ∀ ν, IntertwinesModBoundaries 𝔟 n φ (a ν) (b ν)) (P : List κ →₀ A) : IntertwinesModBoundaries 𝔟 n φ (evalWords id a P) (evalWords id b P) := by
  unfold ArtinAllFields.EF.BlockStep₂.evalWords Finsupp.sum
  refine IntertwinesModBoundaries.sum fun w _ => IntertwinesModBoundaries.smul ?_ _
  have := intertwinesModBoundaries_prod (a := a) (b := b) (φ := φ) (𝔟 := 𝔟) (n := n) 1 1 w (fun ν _ => by simpa using h ν)
  simpa using this

theorem top_vanish_at (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s : A} (hZ : t.θ t.Z = π s) :
    ∃ k : ℕ, ∀ i : ℤ, ∃ bmi : Y.E.X (i + r + g) →ₗ[A] Y.B.X i, ∀ x ∈ cyc Y.E (.span {ϖ}) (i + r + g),
      bmi x ∈ cyc Y.B (.span {ϖ}) i ∧
      (Y.incl.f i).hom (bmi x) - s ^ k • Φ.m (i + r + g) i (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e₀) (i + r + g) x)
        ∈ boundary₂ Y.W (.span {ϖ}) i := by
  obtain ⟨k, bm, hbm⟩ := vanish_chain t odd su ker sec laws po hu faith hZ
  refine ⟨k, fun i => ?_⟩
  have key : ∀ I : ℤ, I = i → ∀ F : Y.E.X (i + r + g) →ₗ[A] Y.B.X I, (∀ x ∈ cyc Y.E (.span {ϖ}) (i + r + g),
      F x ∈ cyc Y.B (.span {ϖ}) I ∧
      (Y.incl.f I).hom (F x) - s ^ k • Φ.m (i + r + g) I (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e₀) (i + r + g) x)
        ∈ boundary₂ Y.W (.span {ϖ}) I) →
      ∃ bmi : Y.E.X (i + r + g) →ₗ[A] Y.B.X i, ∀ x ∈ cyc Y.E (.span {ϖ}) (i + r + g),
      bmi x ∈ cyc Y.B (.span {ϖ}) i ∧
      (Y.incl.f i).hom (bmi x) - s ^ k • Φ.m (i + r + g) i (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e₀) (i + r + g) x)
        ∈ boundary₂ Y.W (.span {ϖ}) i := by
    rintro I rfl F hF
    exact ⟨F, hF⟩
  exact key _ (by omega) (bm (i + r + g)) (hbm (i + r + g))

theorem top_comp_sub_mem_boundary {Y : BoundarySequence A} {Φ : Maps r Y} {𝔟 : Ideal A} {g : ℤ} {Z : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)}
    {op : ι → Y.SequenceOperator} {own : Set ι} (core : Φ.Core p 𝔟 g Z dZ op own) {ω : List (Cap r)} (hω : deg ω = r) {c : Fin (r + 1)}
    {ε : ℤ} (halt : ∀ b : Fin (r + 1), alt (some b :: ω) = if b = c then ε else 0) {s : A} {k : ℕ} {e0 : End Y.E}
    (i j : ℤ) (hij : i + r + g = j) (bmi : Y.E.X j →ₗ[A] Y.B.X i)
    (hbm : ∀ x ∈ cyc Y.E 𝔟 j, bmi x ∈ cyc Y.B 𝔟 i ∧ (Y.incl.f i).hom (bmi x) - s ^ k • Φ.m j i (app e0 j x) ∈ boundary₂ Y.W 𝔟 i) :
    ∀ x ∈ cyc Y.E 𝔟 j, app Z j (Φ.aug (i + r) j (word Φ.capB ω i (i + r) (bmi x))) - ε • s ^ k • app (dZ c) j (app e0 j x)
      ∈ boundary₂ Y.E 𝔟 j := by
  obtain rfl : i = j + (-g - r) := by omega
  intro x hx
  obtain ⟨hyc, hinc⟩ := hbm x hx
  have hwc := (pres_word (fun c => (core.cap_isChainMap c).1) ω (j + (-g - r)) (j + (-g - r) + r) (by rw [hω])).1 _ hyc
  have h1 := null_app core.Θ_incl (show j + (-g - r) + r + g = j by omega) hwc
  simp only [Pi.sub_apply, LinearMap.sub_apply, comp_app Φ.Θ (mat Y.incl) (add_zero _),
    comp_app (mat Z) Φ.aug (show j + (-g - r) + r + g = j by omega), mat_same] at h1
  have h2 := top_word_incl core ω (show j + (-g - r) + deg ω = j + (-g - r) + r by rw [hω]) _ hyc
  have Θp := (preserves_of_isChainMap core.Theta_isChainMap (j + (-g - r) + r) j (by omega)).2
  have h2' := Θp _ h2
  rw [map_sub] at h2'
  have h3 := (pres_word (fun c => (core.cap_isChainMap c).2.1) ω (j + (-g - r)) (j + (-g - r) + r) (by rw [hω])).2 _ hinc
  rw [map_sub, map_smul] at h3
  have h3' := Θp _ h3
  rw [map_sub, map_smul] at h3'
  have h4 := null_app (core.mirror ω hω) (add_zero j) (app_cyc e0 hx)
  simp only [Pi.sub_apply, LinearMap.sub_apply, ArtinAllFields.CyclicPatchedModules.comp, LinearMap.comp_apply, Finset.sum_apply,
    LinearMap.sum_apply, Pi.smul_apply, LinearMap.smul_apply, mat_same] at h4
  have hsum : ∀ v : Y.E.X j, ∑ b : Fin (r + 1), alt (some b :: ω) • ((dZ b).f j).hom v = ε • ((dZ c).f j).hom v := by
    intro v
    rw [Finset.sum_eq_single c (fun b _ hb => by rw [halt b, if_neg hb, zero_smul]) (by simp), halt c, if_pos rfl]
  rw [hsum] at h4
  have hfin := add_mem (add_mem (sub_mem (neg_mem h1) h2') h3') (Submodule.smul_mem _ (s ^ k) h4)
  convert hfin using 1
  simp only [app, smul_sub]
  rw [smul_comm (s ^ k) ε]
  abel

theorem top_solve {E : Cx A} {𝔟 : Ideal A} {j : ℤ} (Zm : End E) (K : E.X j → Prop)
    (hadd : ∀ v w, K v → K w → K (v + w)) (hsmul : ∀ (c : A) v, K v → K (c • v)) (hzero : K 0)
    (hN : ∀ v, K v → K (app (Zm - 1) j v)) (m' : ℕ) (hnil : ∀ v, K v → app ((Zm - 1) ^ m') j v ∈ boundary₂ E 𝔟 j)
    {x₀ : E.X j} (hx₀ : K x₀) : ∃ t', K t' ∧ app Zm j t' - x₀ ∈ boundary₂ E 𝔟 j := by
  set N := Zm - 1 with hNdef
  have hpow : ∀ l : ℕ, K (app (N ^ l) j x₀) := by
    intro l
    induction l with
    | zero => rw [pow_zero, app_one]; exact hx₀
    | succ l ih => rw [pow_succ', app_mul]; exact hN _ ih
  refine ⟨app (∑ l ∈ Finset.range m', ((-1 : A) ^ l) • N ^ l) j x₀, ?_, ?_⟩
  · rw [app_sum]
    exact Finset.sum_induction _ K hadd hzero fun l _ => by rw [app_smul]; exact hsmul _ _ (hpow l)
  · have hp : ∀ l : ℕ, (-N) ^ l = ((-1 : A) ^ l) • N ^ l := fun l => by rw [← neg_one_smul A N, smul_pow]
    have e : Zm * (∑ l ∈ Finset.range m', ((-1 : A) ^ l) • N ^ l) = 1 - ((-1 : A) ^ m') • N ^ m' := by
      have h1 := mul_neg_geom_sum (-N) m'
      have hZ : Zm = 1 - -N := by rw [hNdef]; abel
      simp only [hp] at h1
      rw [hZ]
      exact h1
    rw [← app_mul, e, app_sub, app_one, app_smul, sub_sub_cancel_left]
    exact neg_mem (Submodule.smul_mem _ _ (hnil _ hx₀))

theorem top_corner {R : Type*} [CommRing R] {h m : ℕ} {aa : Matrix (Fin h) (Fin m) R} {bb : Matrix (Fin m) (Fin h) R}
    (hba : bb * aa = 1) (M : Matrix (Fin h) (Fin h) R) (P : Matrix (Fin m) (Fin m) R) {d : R}
    (h1 : (bb * M * aa) * P = d • 1) (h2 : P * (bb * M * aa) = d • 1) :
    (aa * bb * M * (aa * bb)) * (aa * P * bb) = d • (aa * bb) ∧ (aa * P * bb) * (aa * bb * M * (aa * bb)) = d • (aa * bb) ∧
      (aa * bb) * (aa * P * bb) = aa * P * bb ∧ (aa * P * bb) * (aa * bb) = aa * P * bb := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (aa * bb * M * (aa * bb)) * (aa * P * bb) = aa * ((bb * M * aa) * (bb * aa) * P) * bb := by
          simp only [Matrix.mul_assoc]
      _ = d • (aa * bb) := by rw [hba, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  · calc (aa * P * bb) * (aa * bb * M * (aa * bb)) = aa * (P * (bb * aa) * (bb * M * aa)) * bb := by
          simp only [Matrix.mul_assoc]
      _ = d • (aa * bb) := by rw [hba, Matrix.mul_one, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  · calc (aa * bb) * (aa * P * bb) = aa * ((bb * aa) * P) * bb := by simp only [Matrix.mul_assoc]
      _ = aa * P * bb := by rw [hba, Matrix.one_mul]
  · calc (aa * P * bb) * (aa * bb) = aa * (P * (bb * aa)) * bb := by simp only [Matrix.mul_assoc]
      _ = aa * P * bb := by rw [hba, Matrix.mul_one]

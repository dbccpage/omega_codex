import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.EigenspaceReduction
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ResidueInjectivity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ComponentRelations
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Vanishing
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Idempotents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

section Words
variable {X : Cx A} {𝔟 : Ideal A} {κ : Cap r → Mat X X}

theorem inj_deg_append (μ ν : List (Cap r)) : deg (μ ++ ν) = deg μ + deg ν := by
  simp [deg, List.map_append, List.sum_append]

theorem inj_deg_nil : deg ([] : List (Cap r)) = 0 := by simp [deg]

theorem inj_word_append (μ ν : List (Cap r)) {i k j : ℤ} (hk : i + deg ν = k) (hj : k + deg μ = j) (y : X.X i) :
    word κ (μ ++ ν) i j y = word κ μ k j (word κ ν i k y) := by
  induction μ generalizing j with
  | nil =>
    obtain rfl : j = k := by rw [inj_deg_nil] at hj; omega
    simp [word, mat_same]
  | cons c μ ih =>
    show (κ c ∘[deg (μ ++ ν)] word κ (μ ++ ν)) i j y = (κ c ∘[deg μ] word κ μ) k j (word κ ν i k y)
    rw [comp_app _ _ (show i + deg (μ ++ ν) = k + deg μ by rw [inj_deg_append]; omega), comp_app _ _ rfl, ih rfl]

theorem inj_swap (hκ : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c)) (c c' : Cap r)
    (hc : Null 𝔟 (capDeg c + capDeg c') (κ c ∘[capDeg c'] κ c' - (capDeg c * capDeg c').negOnePow • κ c' ∘[capDeg c] κ c))
    (μ ν : List (Cap r)) {i j : ℤ} (hj : i + deg (μ ++ c :: c' :: ν) = j) {y : X.X i} (hy : y ∈ cyc X 𝔟 i) :
    word κ (μ ++ c :: c' :: ν) i j y - (capDeg c * capDeg c').negOnePow • word κ (μ ++ c' :: c :: ν) i j y ∈ boundary₂ X 𝔟 j := by
  set k := i + deg ν
  set l := k + (capDeg c + capDeg c')
  have hw : word κ ν i k y ∈ cyc X 𝔟 k := (pres_word hκ ν i k rfl).1 y hy
  have hl : l + deg μ = j := by
    rw [← hj, inj_deg_append]; simp only [deg_cons]; omega
  have e1 : word κ (μ ++ c :: c' :: ν) i j y = word κ μ l j (κ c (k + capDeg c') l (κ c' k (k + capDeg c') (word κ ν i k y))) := by
    rw [inj_word_append μ (c :: c' :: ν) (show i + deg (c :: c' :: ν) = l by simp only [deg_cons]; omega) hl]
    congr 1
    show (κ c ∘[deg (c' :: ν)] (κ c' ∘[deg ν] word κ ν)) i l y = _
    rw [comp_app _ _ (show i + deg (c' :: ν) = k + capDeg c' by simp only [deg_cons]; omega),
      comp_app _ _ rfl]
  have e2 : word κ (μ ++ c' :: c :: ν) i j y = word κ μ l j (κ c' (k + capDeg c) l (κ c k (k + capDeg c) (word κ ν i k y))) := by
    rw [inj_word_append μ (c' :: c :: ν) (show i + deg (c' :: c :: ν) = l by simp only [deg_cons]; omega) hl]
    congr 1
    show (κ c' ∘[deg (c :: ν)] (κ c ∘[deg ν] word κ ν)) i l y = _
    rw [comp_app _ _ (show i + deg (c :: ν) = k + capDeg c by simp only [deg_cons]; omega),
      comp_app _ _ rfl]
  have h1 := null_app hc (rfl : k + (capDeg c + capDeg c') = l) hw
  simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at h1
  rw [comp_app _ _ rfl, comp_app _ _ rfl] at h1
  have h2 := (pres_word hκ μ l j hl).2 _ h1
  rw [map_sub, LinearMap.map_smul_of_tower] at h2
  rw [e1, e2]
  exact h2

theorem inj_deg_perm {l₁ l₂ : List (Cap r)} (hp : l₁.Perm l₂) : deg l₁ = deg l₂ := (hp.map capDeg).sum_eq

theorem inj_units_mem {M : Type} [AddCommGroup M] [Module A M] (S : Submodule A M) (ε : ℤˣ) {x : M} (hx : x ∈ S) :
    ε • x ∈ S := by
  rw [Units.smul_def]; exact zsmul_mem hx _

theorem inj_perm (hκ : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c))
    (hcomm : ∀ c c', Null 𝔟 (capDeg c + capDeg c') (κ c ∘[capDeg c'] κ c' - (capDeg c * capDeg c').negOnePow • κ c' ∘[capDeg c] κ c))
    {l₁ l₂ : List (Cap r)} (hp : l₁.Perm l₂) :
    ∃ ε : ℤˣ, ∀ (μ : List (Cap r)) {i j : ℤ}, i + deg (μ ++ l₁) = j → ∀ {y : X.X i}, y ∈ cyc X 𝔟 i →
      word κ (μ ++ l₁) i j y - ε • word κ (μ ++ l₂) i j y ∈ boundary₂ X 𝔟 j := by
  induction hp with
  | nil => exact ⟨1, fun μ i j hj y hy => by simp⟩
  | cons x _ ih =>
    obtain ⟨ε, hε⟩ := ih
    refine ⟨ε, fun μ i j hj y hy => ?_⟩
    have := hε (μ ++ [x]) (i := i) (j := j) (by simpa using hj) hy
    simpa using this
  | swap x x' l =>
    exact ⟨(capDeg x' * capDeg x).negOnePow, fun μ i j hj y hy => inj_swap hκ x' x (hcomm x' x) μ l hj hy⟩
  | @trans m₁ m₂ m₃ p₁ _ ih₁ ih₂ =>
    obtain ⟨ε₁, h₁⟩ := ih₁
    obtain ⟨ε₂, h₂⟩ := ih₂
    refine ⟨ε₁ * ε₂, fun μ i j hj y hy => ?_⟩
    have a1 := h₁ μ hj hy
    have hj2 : i + deg (μ ++ m₂) = j := by rw [inj_deg_append, ← inj_deg_perm p₁, ← inj_deg_append]; exact hj
    have a2 := h₂ μ hj2 hy
    have a3 := add_mem a1 (inj_units_mem _ ε₁ a2)
    rw [smul_sub, ← mul_smul, sub_add_sub_cancel] at a3
    exact a3

theorem inj_two {M : Type} [AddCommGroup M] [Module A M] (S : Submodule A M) (hS : 𝔟 • (⊤ : Submodule A M) ≤ S)
    (h2 : ∃ d : A, 2 * d - 1 ∈ 𝔟) {x : M} (hx : x - (-1 : ℤˣ) • x ∈ S) : x ∈ S := by
  obtain ⟨d, hd⟩ := h2
  have e1 : x - (-1 : ℤˣ) • x = (2 : A) • x := by rw [Units.smul_def]; simp; module
  rw [e1] at hx
  have h3 : (2 * d - 1) • x ∈ S := hS (Submodule.smul_mem_smul hd Submodule.mem_top)
  have h4 : (2 * d) • x ∈ S := by rw [mul_comm, mul_smul]; exact S.smul_mem d hx
  rw [sub_smul, one_smul] at h3
  exact (Submodule.sub_mem_iff_right _ h4).1 h3

theorem word_mem_boundaries_of_two_le_count (hκ : ∀ c, IsChainMapMod 𝔟 (capDeg c) (κ c))
    (hcomm : ∀ c c', Null 𝔟 (capDeg c + capDeg c') (κ c ∘[capDeg c'] κ c' - (capDeg c * capDeg c').negOnePow • κ c' ∘[capDeg c] κ c))
    (h2 : ∃ d : A, 2 * d - 1 ∈ 𝔟) {c : Cap r} (hc : capDeg c = 1) {l : List (Cap r)} (hl : 2 ≤ l.count c)
    {i j : ℤ} (hj : i + deg l = j) {y : X.X i} (hy : y ∈ cyc X 𝔟 i) : word κ l i j y ∈ boundary₂ X 𝔟 j := by
  have m1 : c ∈ l := List.count_pos_iff.1 (by omega)
  have m2 : c ∈ l.erase c := List.count_pos_iff.1 (by rw [List.count_erase_self]; omega)
  have hp : l.Perm (c :: c :: (l.erase c).erase c) := (List.perm_cons_erase m1).trans ((List.perm_cons_erase m2).cons c)
  obtain ⟨ε, hε⟩ := inj_perm hκ hcomm hp
  have a1 := hε [] (by simpa using hj) hy
  have hj' : i + deg ([] ++ c :: c :: (l.erase c).erase c) = j := by
    simp only [List.nil_append]; rw [← inj_deg_perm hp]; exact hj
  have a2 := inj_swap hκ c c (hcomm c c) [] ((l.erase c).erase c) hj' hy
  rw [hc, one_mul, Int.negOnePow_one] at a2
  have a3 := inj_two (boundary₂ X 𝔟 j) le_sup_right h2 a2
  simp only [List.nil_append] at a1 a3
  exact (Submodule.sub_mem_iff_left _ (inj_units_mem _ ε a3)).1 a1

end Words

section Ops
variable {E : Cx A} {ϖ : A}

theorem aEnd_map_boundaries_of_isCh_commute {ρ : DegreewiseAddEnd E} (ch : ρ.IsChainEndomorphism) (hϖ : Commute ρ (DegreewiseAddEnd.of (ϖ • 1))) {i : ℤ} {v : E.X i}
    (hv : v ∈ boundary₂ E (.span {ϖ}) i) : ρ i v ∈ boundary₂ E (.span {ϖ}) i := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · obtain ⟨w, rfl⟩ := hx
    exact ⟨ρ (i - 1) w, (ch (i - 1) i w).symm⟩
  · obtain ⟨y, rfl⟩ := mem_span_smul_top.1 hz
    have h2 : ρ i (ϖ • y) = ϖ • ρ i y := DFunLike.congr_fun (congrFun hϖ.eq i) y
    rw [h2]
    exact mem_span_smul_top.2 ⟨_, rfl⟩

theorem additiveEnd_mem_cycles_of_commute {ρ : DegreewiseAddEnd E} (ch : ρ.IsChainEndomorphism) (hϖ : Commute ρ (DegreewiseAddEnd.of (ϖ • 1))) {i : ℤ} {v : E.X i}
    (hv : v ∈ cyc E (.span {ϖ}) i) : ρ i v ∈ cyc E (.span {ϖ}) i := by
  have hv' : dif E i (i + 1) v ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (i + 1))) := hv
  show dif E i (i + 1) (ρ i v) ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (i + 1)))
  obtain ⟨y, hy⟩ := mem_span_smul_top.1 hv'
  rw [← ch i (i + 1) v, ← hy]
  have h2 : ρ (i + 1) (ϖ • y) = ϖ • ρ (i + 1) y := DFunLike.congr_fun (congrFun hϖ.eq (i + 1)) y
  rw [h2]
  exact mem_span_smul_top.2 ⟨_, rfl⟩

end Ops

section Corner
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem inj_corner (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {E : Cx A} {opE : ι → End E}
    (odd : 2 < p) (su : Function.Surjective π) (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id opE P : End E))) (ν : t.own) (hν : IsUnit (t.θ ν))
    {i : ℤ} {x : E.X i} (hx : x ∈ cyc E 𝔟 i) (hR : app (evalWords f (opE ∘ t.lift) t.e) i x - x ∈ boundary₂ E 𝔟 i)
    (h0 : app (evalWords f (opE ∘ t.lift) t.e * opE ν * evalLetters f opE t.ℓ) i x ∈ boundary₂ E 𝔟 i) : x ∈ boundary₂ E 𝔟 i := by
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  set a' := a.map (algebraMap k O)
  set b' := b.map (algebraMap k O)
  have hab' : a' * b' = evalWords id (t.v ∘ t.lift) t.e := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hl : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1 := by
    have h1 : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) = ∑ ν ∈ t.ℓ.support, algebraMap k O (t.ℓ ν) • (t.v ν, t.θ ν) := by
      ext <;> simp [evalLetters, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, algebraMap_smul, Matrix.sum_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) ν (t.support_subset₂ hν))
  have hx2 := tensorSpan_mul (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) ν ν.2) hl
  have hU := tensorSpan_tri hv hθ htri hx2 (hν.mul t.unit) fun i h => by
    have h1 : ζ i ^ (p - 1) = 1 := congrFun hζ i
    have : ζ i = 0 := pow_eq_zero_iff (by omega) |>.1 h
    rw [this, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have rE : IsPolynomiallyRealised π t.v opE (evalWords id (t.v ∘ t.lift) t.e) (evalWords f (opE ∘ t.lift) t.e) := IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e
  have rN : IsPolynomiallyRealised π t.v opE (t.v ν * evalLetters id t.v t.ℓ) (opE ν * evalLetters f opE t.ℓ) := (IsPolynomiallyRealised.gen _).mul (IsPolynomiallyRealised.evalLinear_realised sec t.ℓ)
  rw [← hab'] at rE
  obtain ⟨Y, y, hy, hY, -⟩ := IsPolynomiallyRealised.corner su hba' rE (by rw [hab'] at rE ⊢; exact (rE.mul rN).mul rE) hU
  simp only [Prod.fst_mul] at hY
  have r1 := hy.mul ((rE.mul rN).mul rE)
  rw [hY] at r1
  have k1 := faith_rel t faith r1 rE hx
  simp only [app_mul] at k1
  have k2 : app y i (app (evalWords f (opE ∘ t.lift) t.e) i (app (opE ν) i (app (evalLetters f opE t.ℓ) i (app (evalWords f (opE ∘ t.lift) t.e) i x))))
      ∈ boundary₂ E 𝔟 i := by
    refine app_mem_boundaries _ ?_
    have k3 := app_mem_boundaries (evalWords f (opE ∘ t.lift) t.e * opE ν * evalLetters f opE t.ℓ) hR
    rw [map_sub] at k3
    simp only [app_mul] at k3 h0
    exact (Submodule.sub_mem_iff_left _ h0).1 k3
  have k4 := (Submodule.sub_mem_iff_right _ k2).1 k1
  exact (Submodule.sub_mem_iff_right _ k4).1 hR

end Corner

theorem inj_unit_cancel {M : Type} [AddCommGroup M] [Module A M] (S : Submodule A M) {𝔟 : Ideal A}
    (hS : 𝔟 • (⊤ : Submodule A M) ≤ S) {c : A} {n : ℕ} (hc : c ^ (n + 1) - 1 ∈ 𝔟) {x : M} (hx : c • x ∈ S) : x ∈ S := by
  have h1 : (c ^ (n + 1) - 1) • x ∈ S := hS (Submodule.smul_mem_smul hc Submodule.mem_top)
  have h2 : c ^ (n + 1) • x ∈ S := by rw [pow_succ, mul_smul]; exact S.smul_mem _ hx
  rw [sub_smul, one_smul] at h1
  exact (Submodule.sub_mem_iff_right _ h2).1 h1

theorem inj_two_unit {p : ℕ} [Fact p.Prime] {k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]
    {π : A →+* O} {ϖ : A} {f : k → A} (odd : 2 < p) (ch : (p : k) = 0) (ker : RingHom.ker π = .span {ϖ})
    (sec : ∀ c, π (f c) = algebraMap k O c) : ∃ d : A, 2 * d - 1 ∈ (Ideal.span {ϖ} : Ideal A) := by
  have two_ne : (2 : k) ≠ 0 := by
    intro h2
    have d1 : ringChar k ∣ p := ringChar.dvd ch
    have d2 : ringChar k ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
    have cop : Nat.Coprime p 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.2 fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega
    have : ringChar k = 1 := Nat.dvd_one.1 (cop ▸ Nat.dvd_gcd d1 d2)
    exact CharP.ringChar_ne_one this
  refine ⟨f (2 : k)⁻¹, ?_⟩
  have h0 : 2 * f (2 : k)⁻¹ - 1 ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, sec, map_ofNat, map_one,
      ← map_ofNat (algebraMap k O) 2, ← map_mul, mul_inv_cancel₀ two_ne, map_one, sub_self]
  rwa [ker] at h0

theorem inj_capDeg_some {r : ℕ} (b : Fin (r + 1)) : capDeg (some b : Cap r) = 1 := by simp [capDeg]

theorem inj_deg_some {r : ℕ} (b : Fin (r + 1)) (η : List (Cap r)) : deg (some b :: η) = deg η + 1 := by
  rw [deg_cons, inj_capDeg_some]; ring

theorem inj_deg_none {r : ℕ} (η : List (Cap r)) : deg (none :: η) = deg η + 2 := by
  rw [deg_cons]; simp [capDeg]; ring

theorem inj_deg_w {r : ℕ} (J : Finset (Fin r)) : deg (J.sort.map fun a => (some a.succ : Cap r)) = J.card := by
  have h : ∀ l : List (Fin r), deg (l.map fun a => (some a.succ : Cap r)) = l.length := by
    intro l
    induction l with
    | nil => simp [deg]
    | cons x l ih => rw [List.map_cons, inj_deg_some, ih, List.length_cons]; push_cast; ring
  rw [h, Finset.length_sort]

theorem inj_idx_perm {r : ℕ} {η : List (Cap r)} (hn : η.Nodup) (h1 : none ∉ η) (h2 : some 0 ∉ η) :
    η.Perm ((Finset.univ.filter fun j : Fin r => some j.succ ∈ η).sort.map fun a => some a.succ) := by
  rw [List.perm_ext_iff_of_nodup hn ((Finset.sort_nodup _ _).map fun a b h => Fin.succ_injective _ (Option.some_injective _ h))]
  intro x
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    rcases x with _ | b
    · exact absurd hx h1
    · have hb : b ≠ 0 := by rintro rfl; exact h2 hx
      exact ⟨b.pred hb, by rwa [Fin.succ_pred], by rw [Fin.succ_pred]⟩
  · rintro ⟨j, hj, rfl⟩; exact hj

theorem cut_inj (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    [Fact p.Prime] (odd : 2 < p) (chk : (p : k) = 0) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) [IsDomain O] (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) {a : Fin r} (ha : dZ a.succ = (op t.Za).E) (hσ : dZ 0 = (op t.Zσ).E)
    (ε : Finset (Fin r) → DegreewiseAddEnd Y.E)
    (hε : ε = fun J => DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1) * (1 - σ * DegreewiseAddEnd.of (s • 1))) :
    ∀ i, ∀ y ∈ Y.dead (.span {ϖ}) i, (∃ k : ℕ, ((((u • t.z f fun ν => (op ν).B) - 1) ^ k : End Y.B).f i).hom y ∈ boundary₂ Y.B (.span {ϖ}) i) →
      (∀ J, ε J _ (φ J i (i + (g + J.card)) y) ∈ boundary₂ Y.E (.span {ϖ}) _) → y ∈ boundary₂ Y.B (.span {ϖ}) i := by
  subst hε
  intro i y hy hgen hdata
  set 𝔟 : Ideal A := .span {ϖ} with h𝔟
  have hyc : y ∈ cyc Y.B 𝔟 i := hy.1
  have capCh : ∀ c, IsChainMapMod 𝔟 (capDeg c) (Φ.capB c) := fun c => (laws.cap_isChainMap c).1
  have two := inj_two_unit (k := k) (O := O) (π := π) (f := f) odd chk ker sec
  let opE : ι → End Y.E := fun ν => (op ν).E
  let opB : ι → End Y.B := fun ν => (op ν).B
  let eE : End Y.E := evalWords f (opE ∘ t.lift) t.e
  let lE : End Y.E := evalLetters f opE t.ℓ
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have cRoot : Φ.c false ^ (p - 2 + 1) - 1 ∈ 𝔟 := by rw [show p - 2 + 1 = p - 1 by omega]; exact laws.root false
  have σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1)) := (const _ (Or.inr ⟨ϖ, Set.mem_insert _ _, rfl⟩)).1
  have τϖ : Commute τ (DegreewiseAddEnd.of (ϖ • 1)) := (const _ (Or.inr ⟨ϖ, Set.mem_insert _ _, rfl⟩)).2
  have σe : Commute σ (DegreewiseAddEnd.of eE) := commute_additiveEnd_wordPolyEval (fun ν => (const _ (Or.inl ⟨ν, rfl⟩)).1)
    (fun c => (const _ (Or.inr ⟨f c, Set.mem_insert_of_mem _ ⟨c, rfl⟩, rfl⟩)).1) t.e
  have ρdef : ∀ j (v : Y.E.X j), ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j v = v - σ j (s • v) := fun j v => rfl
  have γτdef : ∀ j (v : Y.E.X j), ((DegreewiseAddEnd.of (γ • 1) * τ : DegreewiseAddEnd Y.E)) j v = γ • τ j v := fun j v => rfl
  have eofdef : ∀ j (v : Y.E.X j), DegreewiseAddEnd.of eE j v = app eE j v := fun j v => rfl
  have ρbdy : ∀ {j} {v : Y.E.X j}, v ∈ boundary₂ Y.E 𝔟 j → ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j v ∈ boundary₂ Y.E 𝔟 j := by
    intro j v hv
    rw [ρdef]
    exact sub_mem hv (aEnd_map_boundaries_of_isCh_commute ch.1 σϖ (Submodule.smul_mem _ s hv))
  have γτbdy : ∀ {j} {v : Y.E.X j}, v ∈ boundary₂ Y.E 𝔟 j → ((DegreewiseAddEnd.of (γ • 1) * τ : DegreewiseAddEnd Y.E)) j v ∈ boundary₂ Y.E 𝔟 j := by
    intro j v hv
    rw [γτdef]
    exact Submodule.smul_mem _ γ (aEnd_map_boundaries_of_isCh_commute ch.2 τϖ hv)
  have ρe : ∀ j (v : Y.E.X j), ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j (app eE j v) =
      app eE j (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j v) := by
    intro j v
    rw [ρdef, ρdef, map_sub, ← LinearMap.map_smul]
    congr 1
    exact DFunLike.congr_fun (congrFun σe.eq j) (s • v)

  let CW : List (Cap r) → ∀ k j : ℤ, Y.B.X i → Y.E.X j := fun η k j w => Φ.aug k j (word Φ.capB η i k w)
  let Cat : List (Cap r) → ∀ k j : ℤ, Y.E.X j := fun η k j => CW η k j y
  have Wcyc : ∀ η k, i + deg η = k → word Φ.capB η i k y ∈ cyc Y.B 𝔟 k := fun η k hk => (pres_word capCh η i k hk).1 y hyc
  have Ccyc : ∀ η k j, i + deg η = k → k + g = j → Cat η k j ∈ cyc Y.E 𝔟 j := fun η k j hk hj =>
    (preserves_of_isChainMap laws.augmentation_compatibility k j hj).1 _ (Wcyc η k hk)
  have Cperm : ∀ η η', η.Perm η' → ∃ ε : ℤˣ, ∀ k j, i + deg η = k → k + g = j → Cat η k j - ε • Cat η' k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η η' hp
    obtain ⟨ε, hε⟩ := inj_perm capCh laws.cap_comm hp
    refine ⟨ε, fun k j hk hj => ?_⟩
    have h1 := hε [] (i := i) (j := k) (by simpa using hk) hyc
    simp only [List.nil_append] at h1
    have h2 := (preserves_of_isChainMap laws.augmentation_compatibility k j hj).2 _ h1
    rwa [map_sub, LinearMap.map_smul_of_tower] at h2
  have Zperm : ∀ η η', η.Perm η' → (∀ k j, i + deg η' = k → k + g = j → Cat η' k j ∈ boundary₂ Y.E 𝔟 j) →
      ∀ k j, i + deg η = k → k + g = j → Cat η k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η η' hp h k j hk hj
    obtain ⟨ε, hε⟩ := Cperm η η' hp
    exact (Submodule.sub_mem_iff_left _ (inj_units_mem _ ε (h k j (by rw [← inj_deg_perm hp]; exact hk) hj))).1 (hε k j hk hj)

  have cAug : ∀ ν, IntertwinesModBoundaries 𝔟 g Φ.aug ((1 : A) • opB ν) (Φ.c false • opE ν) := fun ν => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_aug ν)
  have cCapB : ∀ ν c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) ((1 : A) • opB ν) ((1 : A) • opB ν) := fun ν c => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_capB ν c)
  have zAug : IntertwinesModBoundaries 𝔟 g Φ.aug (u • t.z f opB) (u • t.z f opE) :=
    ((((intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cAug (t.lift ν)⟩)).mul
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cAug ν) (p - 1)).scal (hone _) (laws.root false))).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (laws.root false) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cAug (t.lift ν)⟩)).smul u
  have zCap : ∀ c, IntertwinesModBoundaries 𝔟 (capDeg c) (Φ.capB c) (u • t.z f opB) (u • t.z f opB) := fun c =>
    ((((intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem₀.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)).mul
      ((intertwinesModBoundaries_linearEval_pow (fun ν _ => cCapB ν c) (p - 1)).scal (hone _) (hone _))).mul
      (intertwinesModBoundaries_wordPolyEval (d := p - 1) (hone _) (hone _) fun w hw => ⟨(t.idem.even w hw).1, fun ν _ => cCapB (t.lift ν) c⟩)).smul u
  have CWbdy : ∀ η k j, i + deg η = k → k + g = j → ∀ w ∈ boundary₂ Y.B 𝔟 i, CW η k j w ∈ boundary₂ Y.E 𝔟 j := fun η k j hk hj w hw =>
    (preserves_of_isChainMap laws.augmentation_compatibility k j hj).2 _ ((pres_word capCh η i k hk).2 w hw)
  have CWcyc : ∀ η k j, i + deg η = k → k + g = j → ∀ w ∈ cyc Y.B 𝔟 i, CW η k j w ∈ cyc Y.E 𝔟 j := fun η k j hk hj w hw =>
    (preserves_of_isChainMap laws.augmentation_compatibility k j hj).1 _ ((pres_word capCh η i k hk).1 w hw)
  have CWz : ∀ η k j, i + deg η = k → k + g = j → ∀ w ∈ cyc Y.B 𝔟 i,
      CW η k j (app (u • t.z f opB) i w) - app (u • t.z f opE) j (CW η k j w) ∈ boundary₂ Y.E 𝔟 j := by
    intro η k j hk hj w hw
    have h1 := (preserves_of_isChainMap laws.augmentation_compatibility k j hj).2 _ (intertwinesModBoundaries_word capCh zCap η i k hk w hw)
    have h2 := zAug k j hj _ ((pres_word capCh η i k hk).1 w hw)
    rw [map_sub] at h1
    have h3 := add_mem h1 h2
    simpa [CW] using h3
  have ezE : ∀ j, ∀ x ∈ cyc Y.E 𝔟 j, app eE j (app (u • t.z f opE) j x) - app (u • t.z f opE) j x ∈ boundary₂ Y.E 𝔟 j := by
    intro j x hx
    have hX : app (evalWords f (opE ∘ t.lift) t.e₀ * lE ^ (p - 1) * eE) j x ∈ cyc Y.E 𝔟 j := app_cyc _ hx
    have h1 := idem_E t (opE := opE) sec faith hX
    have h2 := Submodule.smul_mem _ u h1
    rw [smul_sub] at h2
    convert h2 using 2
    · show app eE j (u • app (t.z f opE) j x) = _
      rw [map_smul]
      simp only [Table.z, app_mul]
      rfl
    · show u • app (t.z f opE) j x = _
      simp only [Table.z, app_mul]
      rfl
  obtain ⟨K, hK⟩ := hgen
  have yz : y - app (u • t.z f opB) i (app (∑ l ∈ Finset.range K, (1 - u • t.z f opB) ^ l) i y) ∈ boundary₂ Y.B 𝔟 i := by
    have e1 : (u • t.z f opB) * (∑ l ∈ Finset.range K, (1 - u • t.z f opB) ^ l) = 1 - (1 - u • t.z f opB) ^ K := by
      have := mul_geom_sum (1 - u • t.z f opB) K
      rw [sub_sub_cancel_left, neg_mul] at this
      rw [← neg_neg ((u • t.z f opB) * _), this, neg_sub]
    have e2 : (1 - u • t.z f opB) ^ K = (-1) ^ K * (u • t.z f opB - 1) ^ K := by
      rw [← neg_pow, neg_sub]
    have h1 : app ((1 - u • t.z f opB) ^ K) i y ∈ boundary₂ Y.B 𝔟 i := by
      rw [e2, app_mul]; exact app_mem_boundaries _ hK
    rw [← app_mul, e1, app_sub, app_one, sub_sub_cancel]
    exact h1
  have inR : ∀ η k j, i + deg η = k → k + g = j → app eE j (Cat η k j) - Cat η k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η k j hk hj
    set w := app (∑ l ∈ Finset.range K, (1 - u • t.z f opB) ^ l) i y
    have hw : w ∈ cyc Y.B 𝔟 i := app_cyc _ hyc
    have a1 : Cat η k j - CW η k j (app (u • t.z f opB) i w) ∈ boundary₂ Y.E 𝔟 j := by
      have := CWbdy η k j hk hj _ yz
      simpa [Cat, CW, map_sub] using this
    have a2 := CWz η k j hk hj w hw
    have a12 := add_mem a1 a2
    rw [sub_add_sub_cancel] at a12
    have a3 := ezE j _ (CWcyc η k j hk hj w hw)
    have a4 := app_mem_boundaries eE a12
    rw [map_sub] at a4
    have := sub_mem (add_mem a4 a3) a12
    convert this using 1
    abel

  have ZK : ∀ η k j, i + deg η = k → k + g = j → app (opE t.Z) j (Cat η k j) ∈ boundary₂ Y.E 𝔟 j := by
    intro η k j hk hj
    subst hk hj
    have h1 := app_Z_aug_word_mem_boundaries t odd su ker sec laws po hu faith i y hy η
    rwa [comp_app _ _ rfl] at h1
  have unitC : ∀ {j} {x : Y.E.X j} (v : Aˣ), (v : A) • x ∈ boundary₂ Y.E 𝔟 j → x ∈ boundary₂ Y.E 𝔟 j := by
    intro j x v hx
    have := Submodule.smul_mem _ ((v⁻¹ : Aˣ) : A) hx
    rwa [smul_smul, Units.inv_mul, one_smul] at this
  let EJ : Finset (Fin r) → DegreewiseAddEnd Y.E := fun J => DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) *
    (if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1) * (1 - σ * DegreewiseAddEnd.of (s • 1))
  have EJbdy : ∀ J j (v : Y.E.X j), v ∈ boundary₂ Y.E 𝔟 j → EJ J j v ∈ boundary₂ Y.E 𝔟 j := by
    intro J j v hv
    by_cases haJ : a ∈ J
    · show app eE j (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) j (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j v)) ∈ _
      rw [if_pos haJ]
      exact app_mem_boundaries _ (γτbdy (ρbdy hv))
    · show app eE j (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) j (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j v)) ∈ _
      rw [if_neg haJ]
      exact app_mem_boundaries _ (ρbdy hv)
  have datJ : ∀ J : Finset (Fin r), ∃ v : Aˣ,
      EJ J (i + (g + J.card)) ((v : A) • Cat (J.sort.map fun a => some a.succ) (i + J.card) (i + (g + J.card))) ∈ boundary₂ Y.E 𝔟 (i + (g + J.card)) := by
    intro J
    obtain ⟨v, hv⟩ := laws.kos J
    refine ⟨v, ?_⟩
    have h1 := null_app hv (show i + (g + J.card) = i + (g + J.card) from rfl) hyc
    simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, Units.smul_def, LinearMap.smul_apply] at h1
    rw [comp_app _ _ (show i + J.card = i + J.card from rfl)] at h1
    have h2 := EJbdy J _ _ h1
    rw [map_sub] at h2
    exact (Submodule.sub_mem_iff_right _ (hdata J)).1 h2

  have CcEq : ∀ η K J, i + deg η = K → (Φ.aug ∘[deg η] word Φ.capB η) i J y = Cat η K J := fun η K J hK => comp_app _ _ hK y
  have Rsc : ∀ η k j, i + deg η = k → k + g = j → ∀ v : A, app eE j (v • Cat η k j) - v • Cat η k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η k j hk hj v
    rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ v (inR η k j hk hj)
  have Zsc : ∀ η k j, i + deg η = k → k + g = j → ∀ v : A, app (opE t.Z) j (v • Cat η k j) ∈ boundary₂ Y.E 𝔟 j := by
    intro η k j hk hj v
    rw [map_smul]; exact Submodule.smul_mem _ v (ZK η k j hk hj)
  have Csc : ∀ η k j, i + deg η = k → k + g = j → ∀ v : A, v • Cat η k j ∈ cyc Y.E 𝔟 j := fun η k j hk hj v =>
    Submodule.smul_mem _ v (Ccyc η k j hk hj)
  have Dup : ∀ η (b : Fin (r + 1)), 2 ≤ η.count (some b) → ∀ k j, i + deg η = k → k + g = j → Cat η k j ∈ boundary₂ Y.E 𝔟 j :=
    fun η b hb k j hk hj => (preserves_of_isChainMap laws.augmentation_compatibility k j hj).2 _ (word_mem_boundaries_of_two_le_count capCh laws.cap_comm two (inj_capDeg_some b) hb hk hyc)
  have C1 : ∀ η : List (Cap r), η.Nodup → none ∉ η → some 0 ∉ η → some a.succ ∉ η →
      ∀ k j, i + deg η = k → k + g = j → Cat η k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η hn h1 h2 h3
    have hp := inj_idx_perm hn h1 h2
    set J := Finset.univ.filter fun j : Fin r => some j.succ ∈ η with hJ
    have haJ : a ∉ J := by simp [hJ, h3]
    refine Zperm η _ hp ?_
    intro k j hk hj
    have hk' : k = i + J.card := by rw [← hk, inj_deg_w]
    have hj' : j = i + (g + J.card) := by omega
    subst hk' hj'
    obtain ⟨v, hv⟩ := datJ J
    have hdk : i + deg (J.sort.map fun a => (some a.succ : Cap r)) = i + J.card := by rw [inj_deg_w]
    have hdj : i + J.card + g = i + (g + J.card) := by ring
    set x := (v : A) • Cat (J.sort.map fun a => some a.succ) (i + J.card) (i + (g + J.card))
    have hv' : app eE _ (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) _ x) ∈ boundary₂ Y.E 𝔟 (i + (g + J.card)) := by
      have : EJ J (i + (g + J.card)) x = app eE _ (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) _ x) := by
        show app eE _ (((if a ∈ J then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) _ _) = _
        rw [if_neg haJ]; rfl
      rw [← this]; exact hv
    have hR := Rsc _ _ _ hdk hdj (v : A)
    have hρ : ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) _ x ∈ boundary₂ Y.E 𝔟 (i + (g + J.card)) := by
      have e1 := ρbdy hR
      rw [map_sub, ρe] at e1
      exact (Submodule.sub_mem_iff_right _ hv').1 e1
    have hx := res_inj t odd su ker sec laws po hu faith ch right left comm lin const h _ x (Csc _ _ _ hdk hdj _)
      hR (Zsc _ _ _ hdk hdj _) hρ
    exact unitC v hx

  obtain ⟨N1, hN1, hrel1⟩ := rel_one t odd su ker sec laws po hu faith
  obtain ⟨N2, hN2, hrel2⟩ := rel_two t odd su ker sec laws po hu faith
  have relSum : ∀ η' : List (Cap r), (∀ k j, i + deg η' = k → k + g = j → Cat η' k j ∈ boundary₂ Y.E 𝔟 j) →
      ∑ b : Fin (r + 1), app (show End Y.E from dZ b) (i + deg η' + 1 + g) (app lE (i + deg η' + 1 + g)
        (Cat (some b :: η') (i + deg η' + 1) (i + deg η' + 1 + g))) ∈ boundary₂ Y.E 𝔟 (i + deg η' + 1 + g) := by
    intro η' hη'
    have S := hrel1 i y hy η'
    have hN : N1 (i + deg η' + g) (i + deg η' + 1 + g) ((Φ.aug ∘[deg η'] word Φ.capB η') i (i + deg η' + g) y) ∈
        boundary₂ Y.E 𝔟 (i + deg η' + 1 + g) := by
      rw [CcEq η' (i + deg η') _ rfl]
      exact (preserves_of_isChainMap hN1 (i + deg η' + g) (i + deg η' + 1 + g) (by ring)).2 _ (hη' _ _ rfl rfl)
    have S2 := (Submodule.sub_mem_iff_left _ hN).1 S
    have S3 := inj_unit_cancel _ le_sup_right cRoot S2
    convert S3 using 2 with b
    rw [CcEq (some b :: η') (i + deg η' + 1) _ (by rw [inj_deg_some]; ring)]
  have U : ∀ η' : List (Cap r), (∀ k j, i + deg η' = k → k + g = j → Cat η' k j ∈ boundary₂ Y.E 𝔟 j) →
      ∀ k j, i + deg (none :: η') = k → k + g = j → Cat (none :: η') k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η' hη' k j hk hj
    have hk' : k = i + deg η' + 2 := by rw [← hk, inj_deg_none]; ring
    subst hk' hj
    have S := hrel2 i y hy η'
    have hN : N2 (i + deg η' + g) (i + deg η' + 2 + g) ((Φ.aug ∘[deg η'] word Φ.capB η') i (i + deg η' + g) y) ∈
        boundary₂ Y.E 𝔟 (i + deg η' + 2 + g) := by
      rw [CcEq η' (i + deg η') _ rfl]
      exact (preserves_of_isChainMap hN2 (i + deg η' + g) (i + deg η' + 2 + g) (by ring)).2 _ (hη' _ _ rfl rfl)
    have S2 := inj_unit_cancel _ le_sup_right cRoot ((Submodule.sub_mem_iff_left _ hN).1 S)
    rw [CcEq (none :: η') (i + deg η' + 2) _ (by rw [inj_deg_none]; ring), hσ] at S2
    have hdk : i + deg (none :: η') = i + deg η' + 2 := by rw [inj_deg_none]; ring
    have hx := res_inj_pair t odd su ker sec laws po hu faith ch right left comm lin const h _ _
      (Ccyc _ _ _ hdk (show i + deg η' + 2 + g = i + deg η' + 2 + g from rfl)) 0 (zero_mem _)
      (inR _ _ _ hdk rfl) (ZK _ _ _ hdk rfl) (by simp) (by simp)
      (by simp only [map_zero, zero_add, app_mul]; exact app_mem_boundaries _ S2) (by simp)
    exact hx

  have Pair : ∀ η' : List (Cap r), η'.Nodup → none ∉ η' → some 0 ∉ η' → some a.succ ∉ η' →
      (∀ k j, i + deg η' = k → k + g = j → Cat η' k j ∈ boundary₂ Y.E 𝔟 j) →
      (∀ k j, i + deg (some 0 :: η') = k → k + g = j → Cat (some 0 :: η') k j ∈ boundary₂ Y.E 𝔟 j) ∧
      (∀ k j, i + deg (some a.succ :: η') = k → k + g = j → Cat (some a.succ :: η') k j ∈ boundary₂ Y.E 𝔟 j) := by
    intro η' hn h1 h2 h3 hη'
    set K := i + deg η' + 1
    set J := K + g
    have hK0 : i + deg (some 0 :: η') = K := by rw [inj_deg_some]; ring
    have hKa : i + deg (some a.succ :: η') = K := by rw [inj_deg_some]; ring
    set x := Cat (some 0 :: η') K J
    set x' := Cat (some a.succ :: η') K J
    have S := relSum η' hη'
    have others : ∀ b ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase a.succ,
        app (show End Y.E from dZ b) J (app lE J (Cat (some b :: η') K J)) ∈ boundary₂ Y.E 𝔟 J := by
      intro b hb
      have hb1 : b ≠ a.succ := Finset.ne_of_mem_erase hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
      have hKb : i + deg (some b :: η') = K := by rw [inj_deg_some]; ring
      refine app_mem_boundaries _ (app_mem_boundaries _ ?_)
      by_cases hbm : some b ∈ η'
      · exact Dup _ b (by rw [List.count_cons_self]; have := List.count_pos_iff.2 hbm; omega) K J hKb rfl
      · exact C1 _ (List.nodup_cons.2 ⟨hbm, hn⟩) (by simp [h1]) (by simp [h2, Ne.symm hb0]) (by simp [h3, Ne.symm hb1]) K J hKb rfl
    have hmem : a.succ ∈ Finset.univ.erase (0 : Fin (r + 1)) := Finset.mem_erase.2 ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (r + 1))), ← Finset.sum_erase_add _ _ hmem] at S
    let T : Fin (r + 1) → Y.E.X J := fun b => app (show End Y.E from dZ b) J (app lE J (Cat (some b :: η') K J))
    have S' : (∑ b ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase a.succ, T b + T a.succ) + T 0 ∈ boundary₂ Y.E 𝔟 J := S
    have S1 : T a.succ + T 0 ∈ boundary₂ Y.E 𝔟 J := by
      have := sub_mem S' (Submodule.sum_mem _ others)
      rwa [add_assoc, add_sub_cancel_left] at this
    simp only [T] at S1
    rw [ha, hσ] at S1
    have rel : app (eE * (op t.Za).E * lE) J x' + app (eE * (op t.Zσ).E * lE) J x ∈ boundary₂ Y.E 𝔟 J := by
      have := app_mem_boundaries eE S1
      rw [map_add] at this
      simpa only [app_mul] using this
    have hnd' : (some a.succ :: η').Nodup := List.nodup_cons.2 ⟨h3, hn⟩
    have hp := inj_idx_perm hnd' (by simp [h1]) (by simp [h2, (Fin.succ_ne_zero a).symm])
    set J₀ := Finset.univ.filter fun j : Fin r => some j.succ ∈ (some a.succ :: η') with hJ₀
    have haJ : a ∈ J₀ := by simp [hJ₀]
    obtain ⟨ε, hε⟩ := Cperm _ _ hp
    have hcard : (J₀.card : ℤ) = deg η' + 1 := by rw [← inj_deg_w J₀, ← inj_deg_perm hp, inj_deg_some]
    obtain ⟨v, hv⟩ := datJ J₀
    have eK : i + J₀.card = K := by rw [hcard]; ring
    have eJ : i + (g + J₀.card) = J := by rw [hcard]; ring
    rw [eK, eJ] at hv
    have hεx := hε K J hKa rfl
    have d1 : EJ J₀ J ((v : A) • x') - EJ J₀ J ((v : A) • ε • Cat (J₀.sort.map fun a => some a.succ) K J) ∈ boundary₂ Y.E 𝔟 J := by
      rw [← map_sub, ← smul_sub]; exact EJbdy _ _ _ (Submodule.smul_mem _ _ hεx)
    have hv2 : EJ J₀ J ((v : A) • ε • Cat (J₀.sort.map fun a => some a.succ) K J) ∈ boundary₂ Y.E 𝔟 J := by
      rw [smul_comm, Units.smul_def, map_zsmul]; exact zsmul_mem hv _
    have dat : EJ J₀ J ((v : A) • x') ∈ boundary₂ Y.E 𝔟 J := (Submodule.sub_mem_iff_left _ hv2).1 d1
    have dat' : ((DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd Y.E))
        J ((v : A) • x') ∈ boundary₂ Y.E 𝔟 J := by
      have : EJ J₀ J ((v : A) • x') = ((DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (DegreewiseAddEnd.of (γ • 1) * τ) *
          (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd Y.E)) J ((v : A) • x') := by
        show app eE J (((if a ∈ J₀ then DegreewiseAddEnd.of (γ • 1) * τ else 1 : DegreewiseAddEnd Y.E)) J _) = _
        rw [if_pos haJ]; rfl
      rw [← this]; exact dat
    have hx := res_inj_pair t odd su ker sec laws po hu faith ch right left comm lin const h J ((v : A) • x)
      (Csc _ _ _ hK0 rfl _) ((v : A) • x') (Csc _ _ _ hKa rfl _) (Rsc _ _ _ hK0 rfl _) (Zsc _ _ _ hK0 rfl _)
      (Rsc _ _ _ hKa rfl _) (Zsc _ _ _ hKa rfl _)
      (by rw [map_smul, map_smul, ← smul_add]; exact Submodule.smul_mem _ _ rel) dat'
    have hx0 : x ∈ boundary₂ Y.E 𝔟 J := unitC v hx
    have hx1 : app (eE * (op t.Za).E * lE) J x' ∈ boundary₂ Y.E 𝔟 J :=
      (Submodule.add_mem_iff_left _ (app_mem_boundaries _ hx0)).1 rel
    have hx0' : x' ∈ boundary₂ Y.E 𝔟 J :=
      inj_corner t (opE := opE) odd su sec faith t.Za h.Za (Ccyc _ _ _ hKa rfl) (inR _ _ _ hKa rfl) hx1
    refine ⟨fun k j hk hj => ?_, fun k j hk hj => ?_⟩
    · obtain rfl : k = K := by rw [← hk, hK0]
      subst hj; exact hx0
    · obtain rfl : k = K := by rw [← hk, hKa]
      subst hj; exact hx0'

  have C4 : ∀ η' : List (Cap r), some 0 ∉ η' → some a.succ ∉ η' →
      (∀ k j, i + deg (some 0 :: η') = k → k + g = j → Cat (some 0 :: η') k j ∈ boundary₂ Y.E 𝔟 j) →
      (∀ b : Fin (r + 1), b ≠ 0 → b ≠ a.succ → some b ∉ η' →
        ∀ k j, i + deg (some b :: some 0 :: η') = k → k + g = j → Cat (some b :: some 0 :: η') k j ∈ boundary₂ Y.E 𝔟 j) →
      ∀ k j, i + deg (some a.succ :: some 0 :: η') = k → k + g = j → Cat (some a.succ :: some 0 :: η') k j ∈ boundary₂ Y.E 𝔟 j := by
    intro η' h2 h3 h0 hOth
    set K := i + deg (some 0 :: η') + 1
    set J := K + g
    have S := relSum (some 0 :: η') h0
    let T : Fin (r + 1) → Y.E.X J := fun b => app (show End Y.E from dZ b) J (app lE J (Cat (some b :: some 0 :: η') K J))
    have others : ∀ b ∈ Finset.univ.erase a.succ, T b ∈ boundary₂ Y.E 𝔟 J := by
      intro b hb
      have hb1 : b ≠ a.succ := Finset.ne_of_mem_erase hb
      have hKb : i + deg (some b :: some 0 :: η') = K := by rw [inj_deg_some]; ring
      refine app_mem_boundaries _ (app_mem_boundaries _ ?_)
      by_cases hb0 : b = 0
      · subst hb0
        exact Dup _ 0 (by simp) K J hKb rfl
      by_cases hbm : some b ∈ η'
      · have hne : (some 0 : Cap r) ≠ some b := by simpa using Ne.symm hb0
        have hc : 2 ≤ List.count (some b) (some b :: some 0 :: η') := by
          rw [List.count_cons_self, List.count_cons_of_ne hne]
          have := List.count_pos_iff.2 hbm
          omega
        exact Dup _ b hc K J hKb rfl
      · exact hOth b hb0 hb1 hbm K J hKb rfl
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.succ)] at S
    have S' : (∑ b ∈ Finset.univ.erase a.succ, T b) + T a.succ ∈ boundary₂ Y.E 𝔟 J := S
    have S1 : T a.succ ∈ boundary₂ Y.E 𝔟 J := (Submodule.add_mem_iff_right _ (Submodule.sum_mem _ others)).1 S'
    simp only [T] at S1
    rw [ha] at S1
    have hKa : i + deg (some a.succ :: some 0 :: η') = K := by rw [inj_deg_some]; ring
    have h1 : app (eE * (op t.Za).E * lE) J (Cat (some a.succ :: some 0 :: η') K J) ∈ boundary₂ Y.E 𝔟 J := by
      simp only [app_mul]; exact app_mem_boundaries _ S1
    have hx := inj_corner t (opE := opE) odd su sec faith t.Za h.Za (Ccyc _ _ _ hKa rfl) (inR _ _ _ hKa rfl) h1
    intro k j hk hj
    obtain rfl : k = K := by rw [← hk, hKa]
    subst hj; exact hx
  have main : ∀ n : ℕ, ∀ η : List (Cap r), η.length = n → ∀ k j, i + deg η = k → k + g = j → Cat η k j ∈ boundary₂ Y.E 𝔟 j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
    intro η hlen
    by_cases hnone : none ∈ η
    · refine Zperm η _ (List.perm_cons_erase hnone) ?_
      have hpos := List.length_pos_of_mem hnone
      exact U _ (IH _ (by rw [List.length_erase_of_mem hnone]; omega) _ rfl)
    by_cases hdup : ∃ b : Fin (r + 1), 2 ≤ η.count (some b)
    · obtain ⟨b, hb⟩ := hdup; exact Dup η b hb
    push Not at hdup
    have hnd : η.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro x; rcases x with _ | b
      · rw [List.count_eq_zero_of_not_mem hnone]; omega
      · have := hdup b; omega
    by_cases h0 : some 0 ∈ η
    · by_cases ha0 : some a.succ ∈ η
      ·
        set η₁ := η.erase (some a.succ)
        have m0 : some 0 ∈ η₁ := (List.mem_erase_of_ne (by intro h; exact Fin.succ_ne_zero a (Option.some_injective _ h).symm)).2 h0
        set η' := η₁.erase (some 0)
        have hp : η.Perm (some a.succ :: some 0 :: η') := (List.perm_cons_erase ha0).trans ((List.perm_cons_erase m0).cons _)
        have hnd' : (some a.succ :: some 0 :: η').Nodup := hp.nodup_iff.1 hnd
        have hl' : η'.length + 2 = n := by rw [← hlen, hp.length_eq]; simp
        have n0 : some 0 ∉ η' := by intro h; exact (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1 h
        have na : some a.succ ∉ η' := by intro h; exact (List.nodup_cons.1 hnd').1 (List.mem_cons_of_mem _ h)
        have nn : none ∉ η' := by intro h; exact hnone (hp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        have ndη' : η'.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
        refine Zperm η _ hp ?_
        have Zη' := IH η'.length (by omega) η' rfl
        refine C4 η' n0 na (Pair η' ndη' nn n0 na Zη').1 ?_
        intro b hb0 hb1 hbm
        have ndb : (some b :: η').Nodup := List.nodup_cons.2 ⟨hbm, ndη'⟩
        have Zb := IH (η'.length + 1) (by omega) (some b :: η') (by simp)
        have := (Pair (some b :: η') ndb (by simp [nn]) (by simp [n0, Ne.symm hb0]) (by simp [na, Ne.symm hb1]) Zb).1
        exact Zperm _ _ (List.Perm.swap _ _ _) this
      ·
        have hp := List.perm_cons_erase h0
        set η' := η.erase (some 0)
        have hnd' : (some 0 :: η').Nodup := hp.nodup_iff.1 hnd
        have ndη' : η'.Nodup := (List.nodup_cons.1 hnd').2
        have n0 : some 0 ∉ η' := (List.nodup_cons.1 hnd').1
        have na : some a.succ ∉ η' := fun h => ha0 (hp.symm.subset (List.mem_cons_of_mem _ h))
        have nn : none ∉ η' := fun h => hnone (hp.symm.subset (List.mem_cons_of_mem _ h))
        refine Zperm η _ hp ?_
        exact (Pair η' ndη' nn n0 na (IH η'.length (by have := List.length_pos_of_mem h0; rw [List.length_erase_of_mem h0]; omega) η' rfl)).1
    · by_cases ha0 : some a.succ ∈ η
      ·
        have hp := List.perm_cons_erase ha0
        set η' := η.erase (some a.succ)
        have hnd' : (some a.succ :: η').Nodup := hp.nodup_iff.1 hnd
        have ndη' : η'.Nodup := (List.nodup_cons.1 hnd').2
        have na : some a.succ ∉ η' := (List.nodup_cons.1 hnd').1
        have n0 : some 0 ∉ η' := fun h => h0 (hp.symm.subset (List.mem_cons_of_mem _ h))
        have nn : none ∉ η' := fun h => hnone (hp.symm.subset (List.mem_cons_of_mem _ h))
        refine Zperm η _ hp ?_
        exact (Pair η' ndη' nn n0 na (IH η'.length (by have := List.length_pos_of_mem ha0; rw [List.length_erase_of_mem ha0]; omega) η' rfl)).2
      · exact C1 η hnd hnone h0 ha0
  refine comps_zero t odd su ker sec laws po hu faith i y hyc ⟨K, hK⟩ fun η => ?_
  rw [CcEq η (i + deg η) _ rfl]
  exact app_mem_boundaries _ (main η.length η rfl _ _ rfl rfl)

end ArtinAllFieldsProofs.PolynomialRealisedMatrices

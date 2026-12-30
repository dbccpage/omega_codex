import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.ReductionToSideTerms
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2
open ArtinGaloisProofs.EilenbergZilberSlant

section shlin
variable {V V' : Type}

theorem sh_mul (z : ℂ) (X : List V) : ∀ (Y : List V') (c : List (V × V') → ℂ),
    sh X Y (fun l => z * c l) = z * sh X Y c := by
  induction X with
  | nil => intro Y c; simp [sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c
      simp only [sh_cons, ihx, ihy, mul_add, mul_smul_comm]
      split_ifs <;> simp

theorem sh_add (X : List V) : ∀ (Y : List V') (c d : List (V × V') → ℂ),
    sh X Y (fun l => c l + d l) = sh X Y c + sh X Y d := by
  induction X with
  | nil => intro Y c d; simp [sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c d; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c d
      simp only [sh_cons, ihx, ihy, smul_add]
      split_ifs <;> abel

theorem sh_sum {ι : Type} (s : Finset ι) (z : ι → ℂ) (X : List V) (Y : List V') (c : ι → List (V × V') → ℂ) :
    sh X Y (fun l => ∑ k ∈ s, z k * c k l) = ∑ k ∈ s, z k * sh X Y (c k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := sh_mul (0 : ℂ) X Y (fun _ => (0 : ℂ))
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sh_add, sh_mul, ih]

theorem sh_map {W : Type} (f : V → W) (X : List V) : ∀ (Y : List V') (c : List (W × V') → ℂ),
    sh (X.map f) Y c = sh X Y (fun l => c (l.map (Prod.map f id))) := by
  induction X with
  | nil => intro Y c; simp [sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c
      rw [List.map_cons, sh_cons, sh_cons, List.length_map,
        show f x :: List.map f xs = List.map f (x :: xs) from rfl, ihy, ihx]
      simp [List.map_cons, Prod.map]

theorem sh_map' {W : Type} (f : V' → W) (X : List V) : ∀ (Y : List V') (c : List (V × W) → ℂ),
    sh X (Y.map f) c = sh X Y (fun l => c (l.map (Prod.map id f))) := by
  induction X with
  | nil => intro Y c; simp [sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c
      rw [List.map_cons, sh_cons, sh_cons, List.length_map, ← List.map_cons, ihx, ihy]
      simp [List.map_cons, Prod.map]

end shlin


variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def PrismLinear : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b P φ,
  X.IsPol P → X.IsTest φ → ∀ (h : 0 < X.q + X.q') (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l : List (X.H × X.H)),
  l.length = X.q + X.q' → (∀ p ∈ l, p.1 ∈ X.cone ∧ p.2 ∈ X.cone) →
  prR X b (X.frac P φ a a' v' v) h l = ∑ k, v' k * prR X b (X.frac P φ a a' (Pi.single k 1) v) h l ∧
  prR X b (X.frac P φ a a' v' v) h l = ∑ k, v k * prR X b (X.frac P φ a a' v' (Pi.single k 1)) h l

def PrismEquivariant : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b P φ,
  X.IsPol P → X.IsTest φ → ∀ (h : 0 < X.q + X.q') (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ (a' : FiniteAdelicGeneralLinear₂ K N)
  (v' v : X.δ → ℂ) (l : List (X.H × X.H)), l.length = X.q + X.q' → (∀ p ∈ l, p.1 ∈ X.cone ∧ p.2 ∈ X.cone) →
  prR X b (X.frac P φ (iK K N g * a * u) a' v' v) h (l.map (Prod.map (X.act g) id)) =
    prR X b (X.frac P φ a a' ((X.ρ false g)ᵀ *ᵥ v') v) h l ∧
  prR X b (X.frac P φ a' (iK K N g * a * u) v' v) h (l.map (Prod.map id (X.act g))) =
    prR X b (X.frac P φ a' a v' ((X.ρ true g)ᵀ *ᵥ v)) h l

theorem hermitianMatrix_realCoords (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) : hm (un M) = M := by
  ext a c
  have e : star (M c a) = M a c := by
    have := congrFun (congrFun hM a) c
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : (M c a).re = (M a c).re := by rw [← e]; simp
  have e2 : (M c a).im = -(M a c).im := by rw [← e]; simp
  apply Complex.ext <;> simp [hm, un, e1, e2] <;> ring

theorem act_mem (X : Setup K N) (g : GL (Fin N) K) (x : X.H) (hx : x ∈ X.cone) : X.act g x ∈ X.cone := by
  intro σ
  have hU : IsUnit (g.val.map σ.1) := g.isUnit.map (RingHom.mapMatrix (σ.1 : K →+* ℂ))
  have hp : (g.val.map σ.1 * hm (x σ) * star (g.val.map σ.1)).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).2 (hx σ)
  show (hm (un (g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ))).PosDef
  rw [hermitianMatrix_realCoords _ (Matrix.isHermitian_mul_mul_conjTranspose _ (hx σ).isHermitian)]
  simpa [Matrix.star_eq_conjTranspose] using hp


theorem sideLin_of (hp : PrismLinear) : SideLin := by
  intro h1 h2 h3 h4 K _ _ N X b P φ hP hφ
  have hmem : ∀ (y : List X.H) (z : List X.H), (∀ i ∈ y, i ∈ X.cone) → (∀ i ∈ z, i ∈ X.cone) →
      ∀ x ∈ y, ∀ w ∈ z, (fun p : X.H × X.H => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) (x, w) :=
    fun y z hy hz x hx w hw => ⟨hy x hx, hz w hw⟩
  refine ⟨fun h c v a y v' hc hy => ?_, fun h c' v' a y v hc' hy => ?_⟩
  · rw [sh_congr' (fun p : X.H × X.H => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) _ _ _
      (fun l => ∑ k, v' k * prR X b (X.frac P φ a c.1 (Pi.single k 1) v) h l)
      (hmem _ _ (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hy i)
        (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hc i))
      (fun l hl hm => (hp h1 h2 h3 h4 K N X b P φ hP hφ h a c.1 v' v l (by simp at hl; omega) hm).1), sh_sum]
    unfold TlR
    rw [dif_pos h]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rw [sh_congr' (fun p : X.H × X.H => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) _ _ _
      (fun l => ∑ k, v k * prR X b (X.frac P φ c'.1 a v' (Pi.single k 1)) h l)
      (hmem _ _ (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hc' i)
        (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hy i))
      (fun l hl hm => (hp h1 h2 h3 h4 K N X b P φ hP hφ h c'.1 a v' v l (by simp at hl; omega) hm).2), sh_sum]
    unfold TrR
    rw [dif_pos h]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _


theorem sideEqv_of (hp : PrismLinear) (he : PrismEquivariant) : SideEqv := by
  intro h1 h2 h3 h4 K _ _ N X b P φ hP hφ
  have hl := sideLin_of hp h1 h2 h3 h4 K N X b P φ hP hφ
  have hE := he h1 h2 h3 h4 K N X b P φ hP hφ
  have hmem : ∀ (y : List X.H) (z : List X.H), (∀ i ∈ y, i ∈ X.cone) → (∀ i ∈ z, i ∈ X.cone) →
      ∀ x ∈ y, ∀ w ∈ z, (fun p : X.H × X.H => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) (x, w) :=
    fun y z hy hz x hx w hw => ⟨hy x hx, hz w hw⟩
  refine ⟨fun c v hc g a u hu y hy => ?_, fun c' v' hc' g a u hu y hy => ?_⟩
  · by_cases h : 0 < X.q + X.q'
    · funext k
      have hgy : ∀ i, X.act g (y i) ∈ X.cone := fun i => act_mem X g _ (hy i)
      have e1 := hl.1 h c v (iK K N g * a * u) (fun i => X.act g (y i)) (Pi.single k 1) hc hgy
      have e2 := hl.1 h c v a y ((X.ρ false g)ᵀ *ᵥ Pi.single k 1) hc hy
      rw [dotProduct_single, mul_one] at e1
      rw [e1, show (List.ofFn fun i => X.act g (y i)) = (List.ofFn y).map (X.act g) by rw [List.map_ofFn]; rfl,
        sh_map]
      rw [sh_congr' (fun p : X.H × X.H => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) _ _ _
        (prR X b (X.frac P φ a c.1 ((X.ρ false g)ᵀ *ᵥ Pi.single k 1) v) h)
        (hmem _ _ (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hy i)
          (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hc i))
        (fun l hl' hm => (hE h g a u hu c.1 (Pi.single k 1) v l (by simp at hl'; omega) hm).1), ← e2,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_single, mul_one]
    · unfold TlR
      simp [h]
  · by_cases h : 0 < X.q + X.q'
    · funext k
      have hgy : ∀ i, X.act g (y i) ∈ X.cone := fun i => act_mem X g _ (hy i)
      have e1 := hl.2 h c' v' (iK K N g * a * u) (fun i => X.act g (y i)) (Pi.single k 1) hc' hgy
      have e2 := hl.2 h c' v' a y ((X.ρ true g)ᵀ *ᵥ Pi.single k 1) hc' hy
      rw [dotProduct_single, mul_one] at e1
      rw [e1, show (List.ofFn fun i => X.act g (y i)) = (List.ofFn y).map (X.act g) by rw [List.map_ofFn]; rfl,
        sh_map']
      rw [sh_congr' (fun p : X.H × X.H => p.1 ∈ X.cone ∧ p.2 ∈ X.cone) _ _ _
        (prR X b (X.frac P φ c'.1 a v' ((X.ρ true g)ᵀ *ᵥ Pi.single k 1)) h)
        (hmem _ _ (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hc' i)
          (by simp only [List.mem_ofFn, Set.mem_range]; rintro _ ⟨i, rfl⟩; exact hy i))
        (fun l hl' hm => (hE h g a u hu c'.1 v' (Pi.single k 1) l (by simp at hl'; omega) hm).2), ← e2,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_single, mul_one]
    · unfold TrR
      simp [h]


theorem cyc2P_of5 (hB : SmoothClosedRayForm) (hG : GaussRay) (hp : PrismLinear) (he : PrismEquivariant) : ArtinGalois.Z.LinearConeReplacementOfFormLemmas :=
  cyc2P_of4 hB hG (sideLin_of hp) (sideEqv_of hp he)

end ArtinGaloisProofs.z6cyc2

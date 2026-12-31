import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.ClosedZeroForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamAugmentation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma exp_sq_zero (N : Matrix (Fin D.N) (Fin D.N) ℂ) (h : N * N = 0) : NormedSpace.exp N = 1 + N := by
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro b hb
    simp only [Finset.mem_range, not_lt] at hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, sq, h, zero_mul, smul_zero]

def E0 : Set (GL (Fin D.N) ℂ) := Set.range (eU D)

lemma gen (M : GL (Fin D.N) ℂ) : M ∈ Subgroup.closure (E0 D) := by
  set S := Subgroup.closure (E0 D)
  let T : Set (Matrix (Fin D.N) (Fin D.N) ℂ) := {X | ∃ u ∈ S, (u : Matrix (Fin D.N) (Fin D.N) ℂ) = X}
  have hmul : ∀ X Y, X ∈ T → Y ∈ T → X * Y ∈ T := by
    rintro X Y ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨u * w, S.mul_mem hu hw, Units.val_mul _ _⟩
  have hexp : ∀ A, NormedSpace.exp A ∈ T := fun A => ⟨eU D A, Subgroup.subset_closure ⟨A, rfl⟩, coe_eU_eq_exp D A⟩
  have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin D.N) ℂ),
      (L.map Matrix.TransvectionStruct.toMatrix).prod ∈ T := by
    intro L
    induction L with
    | nil => exact ⟨1, S.one_mem, rfl⟩
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons]
      refine hmul _ _ ?_ ih
      have : t.toMatrix = NormedSpace.exp (Matrix.single t.i t.j t.c) := by
        rw [exp_sq_zero D _ (by apply Matrix.single_mul_single_of_ne; exact t.hij.symm)]
        rfl
      rw [this]; exact hexp _
  obtain ⟨L, L', d, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (M : Matrix (Fin D.N) (Fin D.N) ℂ)
  have hM0 : (M : Matrix (Fin D.N) (Fin D.N) ℂ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
  rw [hM, Matrix.det_mul, Matrix.det_mul] at hM0
  have hdet := right_ne_zero_of_mul (left_ne_zero_of_mul hM0)
  rw [Matrix.det_diagonal] at hdet
  have hd : ∀ k, d k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mp hdet k (Finset.mem_univ k)
  have hdiag : Matrix.diagonal d = NormedSpace.exp (Matrix.diagonal fun k => Complex.log (d k)) := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_log (hd k)]
  have hMT : (M : Matrix (Fin D.N) (Fin D.N) ℂ) ∈ T := by
    rw [hM, hdiag]
    exact hmul _ _ (hmul _ _ (hlist L) (hexp _)) (hlist L')
  obtain ⟨u, hu, hu'⟩ := hMT
  rw [show M = u from Units.ext hu'.symm]
  exact hu

def G0 : Set (EmbeddingsInPhi D j → GL (Fin D.N) ℂ) := Set.range (fun Y : RealLieAlgebraCoordinates D j => fun p => eU D (Matrix.of (Y p)))

lemma gen_single (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) (p : EmbeddingsInPhi D j) :
    Pi.mulSingle p (M p) ∈ Subgroup.closure (G0 D j) := by
  have h1 : (MonoidHom.mulSingle (fun _ : EmbeddingsInPhi D j => GL (Fin D.N) ℂ) p) (M p) ∈
      (Subgroup.closure (E0 D)).map (MonoidHom.mulSingle (fun _ : EmbeddingsInPhi D j => GL (Fin D.N) ℂ) p) :=
    Subgroup.mem_map_of_mem _ (gen D (M p))
  rw [MonoidHom.map_closure] at h1
  refine Subgroup.closure_mono ?_ h1
  rintro _ ⟨u, ⟨A, rfl⟩, rfl⟩
  refine ⟨fun p' => if p' = p then Matrix.of.symm A else 0, ?_⟩
  funext p'
  by_cases hp : p' = p
  · subst hp; simp
  · simp [hp, expUnit_zero₄]

lemma gen_pi (M : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) : M ∈ Subgroup.closure (G0 D j) := by
  have key : ∀ s : Finset (EmbeddingsInPhi D j), (fun p => if p ∈ s then M p else 1) ∈ Subgroup.closure (G0 D j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun p => if p ∈ (∅ : Finset (EmbeddingsInPhi D j)) then M p else 1) = 1 := by funext p; simp
      rw [e]; exact (Subgroup.closure (G0 D j)).one_mem
    | insert a s ha ih =>
      have e : (fun p => if p ∈ insert a s then M p else 1) =
          (fun p => if p ∈ s then M p else 1) * Pi.mulSingle a (M a) := by
        funext p
        by_cases hp : p = a
        · subst hp; simp [ha]
        · simp [hp, Finset.mem_insert]
      rw [e]
      exact (Subgroup.closure (G0 D j)).mul_mem ih (gen_single D j M a)
  simpa using key Finset.univ

lemma Fw_mul_eq_of_finP_eq_one {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} [FiniteDimensional ℂ V] (hE : IsArchimedeanExtension D j σ ρi)
    {U : Subgroup (FiniteAdelicGL₁₁ D)} (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hd : IsChevalleyEilenbergOnForms D j ρi U d)
    (v : Om D j ρi U 0) (h0 : d 0 v = 0) (h : RamanujanSelberg.G D.K D.N) (hf : adelicFinitePart D h = 1) (x : RamanujanSelberg.G D.K D.N) :
    ClosedZeroFormFunction D j v (x * h) = ClosedZeroFormFunction D j v x := by
  have key : ∀ M ∈ Subgroup.closure (G0 D j), ∀ h : RamanujanSelberg.G D.K D.N, adelicFinitePart D h = 1 →
      (∀ p : EmbeddingsInPhi D j, twistedCoordHom D j p.1 h = M p) → ∀ x, ClosedZeroFormFunction D j v (x * h) = ClosedZeroFormFunction D j v x := by
    intro M hM
    induction hM using Subgroup.closure_induction with
    | mem M hM =>
      obtain ⟨Y, rfl⟩ := hM
      intro h hf ht x
      have : h = ex D j Y := eq_of_finitePart_twistedCoordHom D j _ _ (by rw [hf, finitePart_archExp])
        (fun ι hι => by rw [ht ⟨ι, hι⟩, twistedCoordHom_ex, lieComponent_of_mem D j Y ι hι])
      rw [this]
      exact Fw_mul_ex_eq_of_d_eq_zero D j hE d hd v h0 x Y
    | one =>
      intro h hf ht x
      have : h = 1 := eq_of_finitePart_twistedCoordHom D j _ _ (by rw [hf, map_one]) (fun ι hι => by rw [ht ⟨ι, hι⟩, map_one]; rfl)
      rw [this, mul_one]
    | mul M1 M2 _ _ ih1 ih2 =>
      intro h hf ht x
      have e : h = hOf D j M1 * ((hOf D j M1)⁻¹ * h) := by group
      rw [e, ← mul_assoc]
      rw [ih2 ((hOf D j M1)⁻¹ * h) ?_ ?_ (x * hOf D j M1), ih1 (hOf D j M1) (finitePart_archElement D j M1) (twistedCoordHom_hOf D j M1) x]
      · rw [map_mul, map_inv, finitePart_archElement, hf, inv_one, one_mul]
      · intro p
        rw [map_mul, map_inv, twistedCoordHom_hOf, ht p, Pi.mul_apply, inv_mul_cancel_left]
    | inv M _ ih =>
      intro h hf ht x
      have := ih h⁻¹ (by rw [map_inv, hf, inv_one]) (fun p => by rw [map_inv, ht p, Pi.inv_apply, inv_inv]) (x * h)
      rw [mul_assoc, mul_inv_cancel, mul_one] at this
      exact this.symm
  exact key _ (gen_pi D j _) h hf (fun p => rfl) x

def p1 (g : FiniteAdelicGL₁₁ D) : RamanujanSelberg.G D.K D.N := pr (1 : GL (Fin D.N) (InfiniteAdeleRing D.K)) g

lemma finitePart_finiteInclusion (g : FiniteAdelicGL₁₁ D) : adelicFinitePart D (p1 D g) = g := finitePart_prod D _ _

lemma p1_fst (g : FiniteAdelicGL₁₁ D) (a b : Fin D.N) :
    ((p1 D g : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).1 = if a = b then 1 else 0 := by
  show (1 : GL (Fin D.N) (InfiniteAdeleRing D.K)).val a b = _
  by_cases hab : a = b <;> simp [hab]

lemma twistedCoord_finiteInclusion (ι : D.K →+* ℂ) (g : FiniteAdelicGL₁₁ D) : twistedInfiniteCoordinate D j ι (p1 D g) = 1 := by
  rw [twistedCoord_eq_twistedCoordHom]; exact twistedCoordHom_of_fst D j ι _ (p1_fst D g)

lemma p1_mul (g u : FiniteAdelicGL₁₁ D) : p1 D (g * u) = p1 D g * p1 D u := by
  have := prodGL_mul_mul (1 : GL (Fin D.N) (InfiniteAdeleRing D.K)) 1 g u
  rw [mul_one] at this
  exact this

lemma p1_part (u : FiniteAdelicGL₁₁ D) : IsFinPartA D u (p1 D u) := fun a b => ⟨p1_fst D u a b, rfl⟩

end ArtinGaloisProofs.DeRhamAugmentation₂

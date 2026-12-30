import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem ad_fst_add (a b : RamanujanSelberg.Ad k) : (a + b).1 = a.1 + b.1 := rfl
theorem ad_snd_add (a b : RamanujanSelberg.Ad k) : (a + b).2 = a.2 + b.2 := rfl
theorem ad_fst_sub (a b : RamanujanSelberg.Ad k) : (a - b).1 = a.1 - b.1 := rfl
theorem ad_snd_sub (a b : RamanujanSelberg.Ad k) : (a - b).2 = a.2 - b.2 := rfl
theorem ad_fst_mul (a b : RamanujanSelberg.Ad k) : (a * b).1 = a.1 * b.1 := rfl
theorem ad_snd_mul (a b : RamanujanSelberg.Ad k) : (a * b).2 = a.2 * b.2 := rfl
theorem ad_fst_sum (s : Finset (Fin r)) (f : Fin r → RamanujanSelberg.Ad k) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) f s
theorem ad_snd_sum (s : Finset (Fin r)) (f : Fin r → RamanujanSelberg.Ad k) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (RingHom.snd (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) f s
theorem one_fst (i j : Fin r) : ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 = if i = j then 1 else 0 := by
  rw [Matrix.one_apply]; split_ifs <;> rfl
theorem one_snd (i j : Fin r) : ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 = if i = j then 1 else 0 := by
  rw [Matrix.one_apply]; split_ifs <;> rfl

theorem comm_of (A B : RamanujanSelberg.G k r) (hA : ∀ i j, (A.val i j).2 = if i = j then 1 else 0)
    (hB : ∀ i j, (B.val i j).1 = if i = j then 1 else 0) : A * B = B * A := by
  ext i j : 2
  simp only [Units.val_mul, Matrix.mul_apply]
  refine Prod.ext ?_ ?_
  · rw [ad_fst_sum, ad_fst_sum]
    simp only [ad_fst_mul, hB]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [ad_snd_sum, ad_snd_sum]
    simp only [ad_snd_mul, hA]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem emb_fst {A : Type} [CommRing A] (ι : A →ₙ+* RamanujanSelberg.Ad k) (hι : ∀ a, (ι a).1 = 0) (g : GL (Fin r) A) (i j : Fin r) :
    ((RamanujanSelberg.emb ι g : RamanujanSelberg.G k r).val i j).1 = if i = j then 1 else 0 := by
  show (((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (g.val - 1).map ι) i j).1 = _
  rw [Matrix.add_apply, ad_fst_add, Matrix.map_apply, hι, add_zero, one_fst]
theorem emb_snd {A : Type} [CommRing A] (ι : A →ₙ+* RamanujanSelberg.Ad k) (hι : ∀ a, (ι a).2 = 0) (g : GL (Fin r) A) (i j : Fin r) :
    ((RamanujanSelberg.emb ι g : RamanujanSelberg.G k r).val i j).2 = if i = j then 1 else 0 := by
  show (((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (g.val - 1).map ι) i j).2 = _
  rw [Matrix.add_apply, ad_snd_add, Matrix.map_apply, hι, add_zero, one_snd]
theorem emb_fst_id (ι : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k) (hι : ∀ a, (ι a).1 = a.1) (g : RamanujanSelberg.G k r) (i j : Fin r) :
    ((RamanujanSelberg.emb ι g : RamanujanSelberg.G k r).val i j).1 = (g.val i j).1 := by
  show (((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (g.val - 1).map ι) i j).1 = _
  rw [Matrix.add_apply, ad_fst_add, Matrix.map_apply, hι, Matrix.sub_apply, ad_fst_sub, add_sub_cancel]
theorem emb_snd_id (ι : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k) (hι : ∀ a, (ι a).2 = a.2) (g : RamanujanSelberg.G k r) (i j : Fin r) :
    ((RamanujanSelberg.emb ι g : RamanujanSelberg.G k r).val i j).2 = (g.val i j).2 := by
  show (((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) + (g.val - 1).map ι) i j).2 = _
  rw [Matrix.add_apply, ad_snd_add, Matrix.map_apply, hι, Matrix.sub_apply, ad_snd_sub, add_sub_cancel]

theorem jFin_fst (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (i j : Fin r) :
    ((RamanujanSelberg.finitePlaceEmbedding v y : RamanujanSelberg.G k r).val i j).1 = if i = j then 1 else 0 :=
  emb_fst _ (fun _ => rfl) y i j

theorem complexPlaceEmbedding_finite_entry [IsTotallyComplex k] (w : InfinitePlace k) (y : GL (Fin r) ℂ) (i j : Fin r) :
    ((complexPlaceInclusion₂ w y : RamanujanSelberg.G k r).val i j).2 = if i = j then 1 else 0 :=
  emb_snd _ (fun _ => rfl) y i j

variable (k) in
def pI : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k where
  toFun a := (a.1, 0)
  map_mul' a b := Prod.ext rfl (mul_zero _).symm
  map_zero' := Prod.ext rfl rfl
  map_add' a b := Prod.ext rfl (add_zero _).symm
variable (k) in
def pF : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k where
  toFun a := (0, a.2)
  map_mul' a b := Prod.ext (mul_zero _).symm rfl
  map_zero' := Prod.ext rfl rfl
  map_add' a b := Prod.ext (add_zero _).symm rfl

theorem split (g : RamanujanSelberg.G k r) : g = RamanujanSelberg.emb (pF k) g * RamanujanSelberg.emb (pI k) g := by
  ext i j : 2
  simp only [Units.val_mul, Matrix.mul_apply]
  refine Prod.ext ?_ ?_
  · rw [ad_fst_sum]
    simp only [ad_fst_mul, emb_fst (pF k) (fun _ => rfl)]
    simp [Finset.sum_ite_eq, emb_fst_id (pI k) (fun _ => rfl)]
  · rw [ad_snd_sum]
    simp only [ad_snd_mul, emb_snd (pI k) (fun _ => rfl)]
    simp [Finset.sum_ite_eq', emb_snd_id (pF k) (fun _ => rfl)]

theorem der_cons [IsTotallyComplex k] (a : LieAlgebraBasisIndex k r) (l : List (LieAlgebraBasisIndex k r)) (w : RamanujanSelberg.G k r → ℂ) :
    der (a :: l) w = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l w) := rfl

theorem der_tr [IsTotallyComplex k] (c : RamanujanSelberg.G k r) (hc : ∀ i j, (c.val i j).1 = if i = j then 1 else 0)
    (F : RamanujanSelberg.G k r → ℂ) (l : List (LieAlgebraBasisIndex k r)) : der l (fun a => F (a * c)) = fun a => der l F (a * c) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [der_cons, der_cons, ih]
    funext g
    simp only [RamanujanSelberg.lie]
    congr 1
    funext t
    rw [mul_assoc, comm_of _ c (complexPlaceEmbedding_finite_entry _ _) hc, ← mul_assoc]

theorem moDerTr : ArtinGalois.AutomorphicHeckeAnalysis.Mo.DerivativesAndRightTranslation := by
  intro k _ _ _ r Z hr g
  refine ⟨RamanujanSelberg.emb (pI k) g, RamanujanSelberg.emb (pF k) g, split g, fun φ l => ?_, fun Sg x φ hX => ?_⟩
  · have hg : (fun a => φ (a * g)) = fun a => (fun a' => φ (a' * RamanujanSelberg.emb (pI k) g)) (a * RamanujanSelberg.emb (pF k) g) := by
      funext a
      show φ (a * g) = φ (a * RamanujanSelberg.emb (pF k) g * RamanujanSelberg.emb (pI k) g)
      rw [mul_assoc, ← split g]
    rw [hg]; exact der_tr _ (emb_fst (pF k) (fun _ => rfl) g) (fun a' => φ (a' * RamanujanSelberg.emb (pI k) g)) l
  · have hb : ∀ i j, ((RamanujanSelberg.emb (pI k) g).val i j).2 = if i = j then 1 else 0 := emb_snd (pI k) (fun _ => rfl) g
    have key : ∀ (v : RamanujanSelberg.Pl k) (y : GL (Fin r) (v.adicCompletion k)) (a : RamanujanSelberg.G k r),
        a * RamanujanSelberg.finitePlaceEmbedding v y * RamanujanSelberg.emb (pI k) g = a * RamanujanSelberg.emb (pI k) g * RamanujanSelberg.finitePlaceEmbedding v y := by
      intro v y a
      rw [mul_assoc, mul_assoc, comm_of (RamanujanSelberg.emb (pI k) g) (RamanujanSelberg.finitePlaceEmbedding v y) hb (jFin_fst v y)]
    refine ⟨hX.1, fun v hv => ⟨(hX.2 v hv).1, fun y hy a => ?_, fun y a => ?_⟩⟩
    · show φ (a * RamanujanSelberg.finitePlaceEmbedding v y * RamanujanSelberg.emb (pI k) g) = φ (a * RamanujanSelberg.emb (pI k) g)
      rw [key]; exact (hX.2 v hv).2.1 y hy _
    · have h3 := (hX.2 v hv).2.2 y (a * RamanujanSelberg.emb (pI k) g)
      simp only [RamanujanSelberg.hecke] at h3 ⊢
      simp only [key]; exact h3

end ArtinGaloisProofs.EigenfunctionModule₂

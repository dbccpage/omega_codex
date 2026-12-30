import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
set_option linter.unusedSimpArgs false

namespace ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreTotalComplex

variable {R : Type} [CommRing R]
  (D : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))


def pr (a b n : ℕ) (_h : a + b = n) : (D.total (ComplexShape.down ℕ)).X n ⟶ (D.X a).X b :=
  D.totalDesc (fun a' b' _ => if h' : a' = a ∧ b' = b then eqToHom (by rw [h'.1, h'.2]) else 0)

abbrev ιT (a b n : ℕ) (h : a + b = n) : (D.X a).X b ⟶ (D.total (ComplexShape.down ℕ)).X n :=
  D.ιTotal (ComplexShape.down ℕ) a b n h

@[reassoc]
lemma ι_pr (a b n : ℕ) (h : a + b = n) : D.ιTotal (ComplexShape.down ℕ) a b n h ≫ pr D a b n h = 𝟙 _ := by
  simp [pr]

@[reassoc]
lemma inclTotal_comp_proj_of_ne (a b a' b' n : ℕ) (h : a + b = n) (h' : a' + b' = n) (hne : a' ≠ a) :
    D.ιTotal (ComplexShape.down ℕ) a' b' n h' ≫ pr D a b n h = 0 := by
  simp [pr, hne]

lemma decomp (n : ℕ) : 𝟙 ((D.total (ComplexShape.down ℕ)).X n) =
    ∑ a ∈ (Finset.range (n+1)).attach, pr D a.1 (n - a.1) n (by have := Finset.mem_range.1 a.2; omega) ≫
      D.ιTotal (ComplexShape.down ℕ) a.1 (n - a.1) n (by have := Finset.mem_range.1 a.2; change a.1 + (n - a.1) = n; omega) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b h
  change a + b = n at h
  simp only [Category.comp_id, Preadditive.comp_sum]
  rw [Finset.sum_eq_single ⟨a, Finset.mem_range.2 (by omega)⟩]
  · have hb : b = n - a := by omega
    subst hb
    rw [ι_pr_assoc]
  · intro x _ hx
    have : a ≠ x.1 := fun e => hx (Subtype.ext e.symm)
    rw [inclTotal_comp_proj_of_ne_assoc D x.1 (n - x.1) a b n _ h this, zero_comp]
  · simp

lemma total_eq_zero_of_proj_eq_zero (n : ℕ) (x : (D.total (ComplexShape.down ℕ)).X n)
    (hx : ∀ a b (h : a + b = n), (pr D a b n h).hom x = 0) : x = 0 := by
  have e := congrArg (fun f => f.hom x) (decomp D n)
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_sum, ModuleCat.hom_comp] at e
  rw [e, LinearMap.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => by rw [LinearMap.comp_apply, hx]; simp)

def e1 (a b : ℕ) : ℤ := (ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (a, b) : ℤ)
def e2 (a b : ℕ) : ℤ := (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (a, b) : ℤ)

lemma e1_mul_self (a b : ℕ) : e1 a b * e1 a b = 1 := by
  simp only [e1, ← Units.val_mul, Int.units_mul_self, Units.val_one]
lemma e2_mul_self (a b : ℕ) : e2 a b * e2 a b = 1 := by
  simp only [e2, ← Units.val_mul, Int.units_mul_self, Units.val_one]

lemma d1_succ (a b m : ℕ) (h : a + b = m) :
    D.d₁ (ComplexShape.down ℕ) (a+1) b m = e1 (a+1) b • ((D.d (a+1) a).f b ≫ D.ιTotal (ComplexShape.down ℕ) a b m h) := by
  rw [HomologicalComplex₂.d₁_eq D (ComplexShape.down ℕ) (i₁' := a) (by simp) b m h, Units.smul_def]
  rfl

lemma d1_zero (b m : ℕ) : D.d₁ (ComplexShape.down ℕ) 0 b m = 0 :=
  HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp)

lemma d2_succ (a b m : ℕ) (h : a + b = m) :
    D.d₂ (ComplexShape.down ℕ) a (b+1) m = e2 a (b+1) • ((D.X a).d (b+1) b ≫ D.ιTotal (ComplexShape.down ℕ) a b m h) := by
  rw [HomologicalComplex₂.d₂_eq D (ComplexShape.down ℕ) a (i₂' := b) (by simp) m h, Units.smul_def]
  rfl

lemma d2_zero (a m : ℕ) : D.d₂ (ComplexShape.down ℕ) a 0 m = 0 :=
  HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp)

lemma total_d_comp_proj (a b m : ℕ) (h : a + b = m) :
    (D.total (ComplexShape.down ℕ)).d (m+1) m ≫ pr D a b m h =
      e1 (a+1) b • (pr D (a+1) b (m+1) (by omega) ≫ (D.d (a+1) a).f b) +
      e2 a (b+1) • (pr D a (b+1) (m+1) (by omega) ≫ (D.X a).d (b+1) b) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a' b' h'
  change a' + b' = m + 1 at h'
  simp only [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc, Preadditive.comp_zsmul]
  rcases a' with _ | a'' <;> rcases b' with _ | b''
  · omega
  · rw [d1_zero, d2_succ D 0 b'' m (by omega)]
    by_cases ha : a = 0
    · subst ha
      obtain rfl : b'' = b := by omega
      simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, ι_pr, inclTotal_comp_proj_of_ne, ι_pr_assoc,
        inclTotal_comp_proj_of_ne_assoc, comp_zero, zero_comp, smul_zero, add_zero, zero_add, Category.comp_id]
    · simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, inclTotal_comp_proj_of_ne, inclTotal_comp_proj_of_ne_assoc,
        comp_zero, zero_comp, smul_zero, add_zero, zero_add]
  · rw [d1_succ D a'' 0 m (by omega), d2_zero]
    by_cases ha : a'' = a
    · subst ha
      obtain rfl : b = 0 := by omega
      simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, ι_pr, inclTotal_comp_proj_of_ne, ι_pr_assoc,
        inclTotal_comp_proj_of_ne_assoc, comp_zero, zero_comp, smul_zero, add_zero, zero_add, Category.comp_id]
    · simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, inclTotal_comp_proj_of_ne, inclTotal_comp_proj_of_ne_assoc,
        comp_zero, zero_comp, smul_zero, add_zero, zero_add]
  · rw [d1_succ D a'' (b''+1) m (by omega), d2_succ D (a''+1) b'' m (by omega)]
    by_cases h1 : a'' = a
    · subst h1
      obtain rfl : b = b'' + 1 := by omega
      simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, ι_pr, inclTotal_comp_proj_of_ne, ι_pr_assoc,
        inclTotal_comp_proj_of_ne_assoc, comp_zero, zero_comp, smul_zero, add_zero, zero_add, Category.comp_id]
    · by_cases h2 : a'' + 1 = a
      · subst h2
        obtain rfl : b'' = b := by omega
        simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, ι_pr, inclTotal_comp_proj_of_ne, ι_pr_assoc,
          inclTotal_comp_proj_of_ne_assoc, comp_zero, zero_comp, smul_zero, add_zero, zero_add, Category.comp_id]
      · simp (disch := omega) only [Preadditive.zsmul_comp, Category.assoc, inclTotal_comp_proj_of_ne, inclTotal_comp_proj_of_ne_assoc,
          comp_zero, zero_comp, smul_zero, add_zero, zero_add]

lemma pr_iotaTotal_apply_self (a b n : ℕ) (h : a + b = n) (y : (D.X a).X b) :
    (pr D a b n h).hom ((D.ιTotal (ComplexShape.down ℕ) a b n h).hom y) = y := by
  have := congrArg (fun f => f.hom y) (ι_pr D a b n h)
  simpa using this

lemma pr_iotaTotal_apply_of_ne (a b a' b' n : ℕ) (h : a + b = n) (h' : a' + b' = n) (hne : a' ≠ a) (y : (D.X a').X b') :
    (pr D a b n h).hom ((D.ιTotal (ComplexShape.down ℕ) a' b' n h').hom y) = 0 := by
  have := congrArg (fun f => f.hom y) (inclTotal_comp_proj_of_ne D a b a' b' n h h' hne)
  simpa using this

lemma pr_total_differential_apply (a b m : ℕ) (h : a + b = m) (y : (D.total (ComplexShape.down ℕ)).X (m+1)) :
    (pr D a b m h).hom (((D.total (ComplexShape.down ℕ)).d (m+1) m).hom y) =
      e1 (a+1) b • ((D.d (a+1) a).f b).hom ((pr D (a+1) b (m+1) (by omega)).hom y) +
      e2 a (b+1) • ((D.X a).d (b+1) b).hom ((pr D a (b+1) (m+1) (by omega)).hom y) := by
  have := congrArg (fun f => f.hom y) (total_d_comp_proj D a b m h)
  simpa using this

def TotalComplexCycles (n : ℕ) : Submodule R ((D.total (ComplexShape.down ℕ)).X n) :=
  LinearMap.ker ((D.total (ComplexShape.down ℕ)).d n (n-1)).hom

def TotalColumnFiltration (n j : ℕ) : Submodule R ((D.total (ComplexShape.down ℕ)).X n) where
  carrier := {x | ∀ a b (h : a + b = n), j ≤ a → (pr D a b n h).hom x = 0}
  add_mem' {x y} hx hy a b h ha := by simp [hx a b h ha, hy a b h ha]
  zero_mem' a b h ha := by simp
  smul_mem' r x hx a b h ha := by simp [hx a b h ha]

lemma cyc_v' (k b m : ℕ) (hm : k + b = m) (z : (D.total (ComplexShape.down ℕ)).X (m+1))
    (hz1 : ((D.total (ComplexShape.down ℕ)).d (m+1) m).hom z = 0)
    (hz2 : (pr D (k+1) b (m+1) (by omega)).hom z = 0) :
    ((D.X k).d (b+1) b).hom ((pr D k (b+1) (m+1) (by omega)).hom z) = 0 := by
  have h0 := pr_total_differential_apply D k b m hm z
  rw [hz1, map_zero, hz2, map_zero, smul_zero, zero_add] at h0
  have := congrArg (fun y => e2 k (b+1) • y) h0.symm
  simpa [smul_smul, e2_mul_self] using this

lemma cyc_h' (k b m : ℕ) (hm : k + b = m) (z : (D.total (ComplexShape.down ℕ)).X (m+1))
    (hz1 : ((D.total (ComplexShape.down ℕ)).d (m+1) m).hom z = 0) :
    ((D.d (k+1) k).f b).hom ((pr D (k+1) b (m+1) (by omega)).hom z) =
      (-(e1 (k+1) b * e2 k (b+1))) • ((D.X k).d (b+1) b).hom ((pr D k (b+1) (m+1) (by omega)).hom z) := by
  have h0 := pr_total_differential_apply D k b m hm z
  rw [hz1, map_zero] at h0
  have h0' := eq_neg_of_add_eq_zero_left h0.symm
  calc _ = e1 (k+1) b • (e1 (k+1) b • ((D.d (k+1) k).f b).hom ((pr D (k+1) b (m+1) (by omega)).hom z)) := by
          rw [smul_smul, e1_mul_self, one_smul]
    _ = _ := by rw [h0', smul_neg, smul_smul, neg_smul]

lemma cyc_v (k b n : ℕ) (hkb : k + b = n) (z : (D.total (ComplexShape.down ℕ)).X n)
    (hz : z ∈ TotalComplexCycles D n ⊓ TotalColumnFiltration D n (k+1)) :
    ((D.X k).d b ((ComplexShape.down ℕ).next b)).hom ((pr D k b n hkb).hom z) = 0 := by
  obtain ⟨hz1, hz2⟩ := hz
  rcases b with _ | b'
  · rw [(D.X k).shape 0 _ (by simp)]
    simp
  · have e : (ComplexShape.down ℕ).next (b'+1) = b' := by simp
    rw [e]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨k + b', by omega⟩
    exact cyc_v' D k b' m (by omega) z hz1 (hz2 (k+1) b' (by omega) le_rfl)

abbrev Sk (n j : ℕ) : Submodule R ((D.total (ComplexShape.down ℕ)).X n) := TotalComplexCycles D n ⊓ TotalColumnFiltration D n j

section theta
variable (n k b : ℕ) (hkb : k + b = n)

def α : ModuleCat.of R (Sk D n (k+1)) ⟶ (D.X k).X b :=
  ModuleCat.ofHom (Sk D n (k+1)).subtype ≫ pr D k b n hkb

lemma α_d : α D n k b hkb ≫ (D.X k).d b ((ComplexShape.down ℕ).next b) = 0 := by
  ext s
  simpa [α] using cyc_v D k b n hkb s.1 s.2

lemma α_bdry : ∃ β : ModuleCat.of R (Sk D n (k+1)) ⟶ (D.X ((ComplexShape.down ℕ).next k)).X (b+1),
    α D n k b hkb ≫ (D.d k ((ComplexShape.down ℕ).next k)).f b =
      β ≫ (D.X ((ComplexShape.down ℕ).next k)).d (b+1) b := by
  rcases k with _ | k'
  · refine ⟨0, ?_⟩
    rw [D.shape 0 _ (by simp)]
    simp
  · have e : (ComplexShape.down ℕ).next (k'+1) = k' := by simp
    rw [e]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨k' + b, by omega⟩
    refine ⟨(-(e1 (k'+1) b * e2 k' (b+1))) • (ModuleCat.ofHom (Sk D (m+1) (k'+1+1)).subtype ≫
      pr D k' (b+1) (m+1) (by omega)), ?_⟩
    ext s
    simpa [α] using cyc_h' D k' b m (by omega) s.1 s.2.1

abbrev InnerHomologyComplex : HomologicalComplex (ModuleCat.{0} R) (ComplexShape.down ℕ) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) b).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj D

def yk : ModuleCat.of R (Sk D n (k+1)) ⟶ (InnerHomologyComplex D b).X k :=
  (D.X k).liftCycles (α D n k b hkb) _ rfl (α_d D n k b hkb) ≫ (D.X k).homologyπ b

lemma yk_comp_d_eq_zero : yk D n k b hkb ≫ (InnerHomologyComplex D b).d k ((ComplexShape.down ℕ).next k) = 0 := by
  obtain ⟨β, hβ⟩ := α_bdry D n k b hkb
  change ((D.X k).liftCycles (α D n k b hkb) _ rfl (α_d D n k b hkb) ≫ (D.X k).homologyπ b) ≫
    HomologicalComplex.homologyMap (D.d k ((ComplexShape.down ℕ).next k)) b = 0
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  exact (D.X _).liftCycles_homologyπ_eq_zero_of_boundary _ _ rfl β hβ

def θ : ModuleCat.of R (Sk D n (k+1)) ⟶ E2 D k b :=
  (InnerHomologyComplex D b).liftCycles (yk D n k b hkb) _ rfl (yk_comp_d_eq_zero D n k b hkb) ≫ (InnerHomologyComplex D b).homologyπ k

end theta

lemma L0S (S : ShortComplex (ModuleCat.{0} R)) (u : S.cycles) (hu : S.homologyπ.hom u = 0) :
    ∃ w : S.X₁, S.iCycles.hom u = S.f.hom w := by
  have e := congrArg (fun f => f.hom u) S.π_moduleCatCyclesIso_hom
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, hu, map_zero,
    ShortComplex.moduleCatLeftHomologyData_π_hom, ModuleCat.hom_ofHom, Submodule.mkQ_apply] at e
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e.symm
  refine ⟨w, ?_⟩
  have e2 := congrArg (fun f => f.hom u) S.moduleCatCyclesIso_hom_i
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ShortComplex.moduleCatLeftHomologyData_i_hom, ModuleCat.hom_ofHom, Submodule.coe_subtype] at e2
  rw [← e2, ← hw]
  rfl

lemma L0 {c' : ComplexShape ℕ} (K : HomologicalComplex (ModuleCat.{0} R) c') (i j : ℕ) (hj : c'.prev i = j)
    (u : K.cycles i) (hu : (K.homologyπ i).hom u = 0) :
    ∃ w : K.X j, (K.iCycles i).hom u = (K.d j i).hom w := by
  subst hj
  exact L0S (K.sc i) u hu

lemma θ_zero (n k b : ℕ) (hkb : k + b = n) (s : Sk D n (k+1)) (hs : (θ D n k b hkb).hom s = 0) :
    ∃ (w : (D.X k).X (b+1)) (z' : (D.X (k+1)).X b),
      ((D.X (k+1)).d b ((ComplexShape.down ℕ).next b)).hom z' = 0 ∧
      (pr D k b n hkb).hom s.1 = ((D.X k).d (b+1) b).hom w + ((D.d (k+1) k).f b).hom z' := by
  have hs' : ((InnerHomologyComplex D b).homologyπ k).hom
      (((InnerHomologyComplex D b).liftCycles (yk D n k b hkb) _ rfl (yk_comp_d_eq_zero D n k b hkb)).hom s) = 0 := hs
  obtain ⟨t, ht⟩ := L0 (InnerHomologyComplex D b) k (k+1) (by simp) _ hs'
  have e1' : ((InnerHomologyComplex D b).iCycles k).hom (((InnerHomologyComplex D b).liftCycles (yk D n k b hkb) _ rfl (yk_comp_d_eq_zero D n k b hkb)).hom s) =
      (yk D n k b hkb).hom s := by
    change ((InnerHomologyComplex D b).liftCycles (yk D n k b hkb) _ rfl (yk_comp_d_eq_zero D n k b hkb) ≫ (InnerHomologyComplex D b).iCycles k).hom s = _
    rw [HomologicalComplex.liftCycles_i]
  rw [e1'] at ht
  obtain ⟨c3, hc3⟩ := (ModuleCat.epi_iff_surjective ((D.X (k+1)).homologyπ b)).1 inferInstance t
  have hc3' : (((D.X (k+1)).homologyπ b).hom c3 : (InnerHomologyComplex D b).X (k+1)) = t := hc3
  subst hc3'
  have e2' : ((InnerHomologyComplex D b).d (k+1) k).hom (((D.X (k+1)).homologyπ b).hom c3) =
      ((D.X k).homologyπ b).hom ((HomologicalComplex.cyclesMap (D.d (k+1) k) b).hom c3) := by
    change ((D.X (k+1)).homologyπ b ≫ HomologicalComplex.homologyMap (D.d (k+1) k) b).hom c3 =
      (HomologicalComplex.cyclesMap (D.d (k+1) k) b ≫ (D.X k).homologyπ b).hom c3
    rw [HomologicalComplex.homologyπ_naturality]
  have hy : (yk D n k b hkb).hom s =
      ((D.X k).homologyπ b).hom (((D.X k).liftCycles (α D n k b hkb) _ rfl (α_d D n k b hkb)).hom s) := rfl
  have hdiff : ((D.X k).homologyπ b).hom (((D.X k).liftCycles (α D n k b hkb) _ rfl (α_d D n k b hkb)).hom s -
      (HomologicalComplex.cyclesMap (D.d (k+1) k) b).hom c3) = 0 := by
    rw [map_sub, ← hy, ← e2', ht]
    exact sub_self _
  obtain ⟨w, hw⟩ := L0 (D.X k) b (b+1) (by simp) _ hdiff
  refine ⟨w, ((D.X (k+1)).iCycles b).hom c3, ?_, ?_⟩
  · change ((D.X (k+1)).iCycles b ≫ (D.X (k+1)).d b ((ComplexShape.down ℕ).next b)).hom c3 = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  · have h1 : ((D.X k).iCycles b).hom (((D.X k).liftCycles (α D n k b hkb) _ rfl (α_d D n k b hkb)).hom s) =
        (pr D k b n hkb).hom s.1 := by
      change ((D.X k).liftCycles (α D n k b hkb) _ rfl (α_d D n k b hkb) ≫ (D.X k).iCycles b).hom s = _
      rw [HomologicalComplex.liftCycles_i]
      rfl
    have h2 : ((D.X k).iCycles b).hom ((HomologicalComplex.cyclesMap (D.d (k+1) k) b).hom c3) =
        ((D.d (k+1) k).f b).hom (((D.X (k+1)).iCycles b).hom c3) := by
      change (HomologicalComplex.cyclesMap (D.d (k+1) k) b ≫ (D.X k).iCycles b).hom c3 =
        ((D.X (k+1)).iCycles b ≫ (D.d (k+1) k).f b).hom c3
      rw [HomologicalComplex.cyclesMap_i]
    rw [map_sub, h1, h2] at hw
    rw [← hw, sub_add_cancel]

abbrev Sc (n : ℕ) : ShortComplex (ModuleCat.{0} R) := (D.total (ComplexShape.down ℕ)).sc' (n+1) n (n-1)

def toCyc (n : ℕ) : (D.total (ComplexShape.down ℕ)).X (n+1) →ₗ[R] TotalComplexCycles D n :=
  LinearMap.codRestrict (TotalComplexCycles D n) ((D.total (ComplexShape.down ℕ)).d (n+1) n).hom (fun x => by
    change ((D.total (ComplexShape.down ℕ)).d (n+1) n ≫ (D.total (ComplexShape.down ℕ)).d n (n-1)).hom x = 0
    rw [HomologicalComplex.d_comp_d]
    rfl)

def ColumnFiltrationOnHomology (n j : ℕ) : Submodule R (TotalComplexCycles D n ⧸ LinearMap.range (toCyc D n)) :=
  LinearMap.range ((LinearMap.range (toCyc D n)).mkQ ∘ₗ Submodule.inclusion (inf_le_left : Sk D n j ≤ TotalComplexCycles D n))

lemma kill (n k b : ℕ) (hkb : k + b = n) (s : Sk D n (k+1)) (hs : (θ D n k b hkb).hom s = 0) :
    (LinearMap.range (toCyc D n)).mkQ
      (Submodule.inclusion (inf_le_left : Sk D n (k+1) ≤ TotalComplexCycles D n) s) ∈ ColumnFiltrationOnHomology D n k := by
  obtain ⟨w, z', hz', hx⟩ := θ_zero D n k b hkb s hs
  set corr : (D.total (ComplexShape.down ℕ)).X (n+1) :=
    e2 k (b+1) • (D.ιTotal (ComplexShape.down ℕ) k (b+1) (n+1) (show k + (b+1) = n+1 by omega)).hom w +
    e1 (k+1) b • (D.ιTotal (ComplexShape.down ℕ) (k+1) b (n+1) (show k+1+b = n+1 by omega)).hom z' with hcorr
  have c1 : (pr D (k+1) b (n+1) (by omega)).hom corr = e1 (k+1) b • z' := by
    simp (disch := omega) [hcorr, pr_iotaTotal_apply_self, pr_iotaTotal_apply_of_ne]
  have c2 : (pr D k (b+1) (n+1) (by omega)).hom corr = e2 k (b+1) • w := by
    simp (disch := omega) [hcorr, pr_iotaTotal_apply_self, pr_iotaTotal_apply_of_ne]
  have c3 : ∀ a b' (h : a + b' = n+1), a ≠ k → a ≠ k+1 → (pr D a b' (n+1) h).hom corr = 0 := by
    intro a b' h h1 h2
    simp (disch := omega) [hcorr, pr_iotaTotal_apply_of_ne]
  set t := s.1 - ((D.total (ComplexShape.down ℕ)).d (n+1) n).hom corr with ht
  have ht1 : t ∈ TotalComplexCycles D n := by
    have hdd : ((D.total (ComplexShape.down ℕ)).d n (n-1)).hom
        (((D.total (ComplexShape.down ℕ)).d (n+1) n).hom corr) = 0 := by
      change ((D.total (ComplexShape.down ℕ)).d (n+1) n ≫ (D.total (ComplexShape.down ℕ)).d n (n-1)).hom corr = 0
      rw [HomologicalComplex.d_comp_d]
      rfl
    have hs1 : ((D.total (ComplexShape.down ℕ)).d n (n-1)).hom s.1 = 0 := s.2.1
    show ((D.total (ComplexShape.down ℕ)).d n (n-1)).hom (s.1 - _) = 0
    rw [map_sub, hs1, hdd, sub_zero]
  have ht2 : t ∈ TotalColumnFiltration D n k := by
    intro a b2 h ha
    show (pr D a b2 n h).hom (s.1 - _) = 0
    rw [map_sub, pr_total_differential_apply D a b2 n h corr]
    rcases Nat.lt_or_ge a (k+1) with ha' | ha'
    · obtain rfl : a = k := by omega
      obtain rfl : b2 = b := by omega
      rw [c1, c2, hx]
      simp only [map_zsmul, smul_smul, e1_mul_self, e2_mul_self, one_smul]
      abel
    · have hs0 : (pr D a b2 n h).hom s.1 = 0 := s.2.2 a b2 h ha'
      rw [hs0, c3 (a+1) b2 (by omega) (by omega) (by omega), map_zero, smul_zero, zero_add]
      rcases Nat.lt_or_ge a (k+2) with hb' | hb'
      · obtain rfl : a = k+1 := by omega
        obtain rfl : b = b2 + 1 := by omega
        rw [c1]
        have e : (ComplexShape.down ℕ).next (b2+1) = b2 := by simp
        rw [e] at hz'
        rw [map_zsmul, hz', smul_zero, smul_zero, sub_zero]
      · rw [c3 a (b2+1) (by omega) (by omega) (by omega), map_zero, smul_zero, sub_zero]
  refine LinearMap.mem_range.2 ⟨⟨t, ht1, ht2⟩, ?_⟩
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  refine ⟨-corr, ?_⟩
  apply Subtype.ext
  simp [ht, toCyc]

lemma fg_range_of_ker_le [IsNoetherianRing R] {M N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module.Finite R N]
    (θ' : M →ₗ[R] N) (Φ : M →ₗ[R] P) (h : LinearMap.ker θ' ≤ LinearMap.ker Φ) : (LinearMap.range Φ).FG := by
  have : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
  have : Module.Finite R (M ⧸ LinearMap.ker θ') := Module.Finite.equiv θ'.quotKerEquivRange.symm
  rw [← Submodule.range_liftQ _ Φ h, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

theorem finite_total [IsNoetherianRing R] (fin : ∀ a b : ℕ, Module.Finite R (E2 D a b)) (n : ℕ) :
    Module.Finite R ((D.total (ComplexShape.down ℕ)).homology n) := by
  have step : ∀ j, j ≤ n → (ColumnFiltrationOnHomology D n j).FG → (ColumnFiltrationOnHomology D n (j+1)).FG := by
    intro j hj hfg
    have hkb : j + (n - j) = n := by omega
    let θ' := (θ D n j (n - j) hkb).hom
    let Φ := (ColumnFiltrationOnHomology D n j).mkQ ∘ₗ ((LinearMap.range (toCyc D n)).mkQ ∘ₗ
      Submodule.inclusion (inf_le_left : Sk D n (j+1) ≤ TotalComplexCycles D n))
    have key : LinearMap.ker θ' ≤ LinearMap.ker Φ := by
      intro s hs
      rw [LinearMap.mem_ker] at hs ⊢
      simp only [Φ, LinearMap.comp_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 (kill D n j (n-j) hkb s hs)
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (ColumnFiltrationOnHomology D n j).mkQ
    · have hmap : Submodule.map (ColumnFiltrationOnHomology D n j).mkQ (ColumnFiltrationOnHomology D n (j+1)) = LinearMap.range Φ :=
        (LinearMap.range_comp _ _).symm
      rw [hmap]
      have := fin j (n - j)
      exact fg_range_of_ker_le θ' Φ key
    · have hle : ColumnFiltrationOnHomology D n (j+1) ⊓ LinearMap.ker (ColumnFiltrationOnHomology D n j).mkQ ≤ ColumnFiltrationOnHomology D n j := by
        rw [Submodule.ker_mkQ]
        exact inf_le_right
      exact hfg.of_le hle
  have base : (ColumnFiltrationOnHomology D n 0).FG := by
    apply Submodule.fg_bot.of_le
    intro q hq
    obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hq
    have h0 : s.1 = 0 := total_eq_zero_of_proj_eq_zero D n s.1 (fun a b h => s.2.2 a b h (Nat.zero_le _))
    rw [Submodule.mem_bot, LinearMap.comp_apply]
    have hs0 : (Submodule.inclusion (inf_le_left : Sk D n 0 ≤ TotalComplexCycles D n)) s = 0 :=
      Subtype.ext h0
    rw [hs0, map_zero]
  have all : ∀ j, j ≤ n + 1 → (ColumnFiltrationOnHomology D n j).FG := by
    intro j
    induction j with
    | zero => intro _; exact base
    | succ j ih => intro hj; exact step j (by omega) (ih (by omega))
  have top : ColumnFiltrationOnHomology D n (n+1) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    exact LinearMap.mem_range.2 ⟨⟨z.1, z.2, fun a b h ha => by omega⟩, rfl⟩
  have hfin : Module.Finite R (TotalComplexCycles D n ⧸ LinearMap.range (toCyc D n)) :=
    ⟨top ▸ all (n+1) le_rfl⟩
  have hfin' : Module.Finite R (Sc D n).moduleCatLeftHomologyData.H := hfin
  let e := (D.total (ComplexShape.down ℕ)).homologyIsoSc' (n+1) n (n-1) (by simp)
    (by rcases n with _ | n <;> simp) ≪≫ (Sc D n).moduleCatHomologyIso
  exact Module.Finite.equiv e.toLinearEquiv.symm

end ArtinAllFieldsProofs.NeatLevelResolution.HochschildSerreTotalComplex

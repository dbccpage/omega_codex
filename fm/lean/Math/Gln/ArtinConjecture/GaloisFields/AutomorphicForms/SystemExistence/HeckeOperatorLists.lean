import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.FiniteSupport
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def hop (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (F : RamanujanSelberg.G k N → ℂ) : RamanujanSelberg.G k N → ℂ :=
  l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) F

theorem finsum_mem_mul_left {ι : Type} (P : ι → Prop) (f : ι → ℂ) (c : ℂ) :
    ∑ᶠ (i : ι) (_ : P i), c * f i = c * ∑ᶠ (i : ι) (_ : P i), f i := by
  have e : ∀ i, ∑ᶠ (_ : P i), c * f i = c * ∑ᶠ (_ : P i), f i := by
    intro i
    by_cases h : P i
    · simp [h]
    · simp [h]
  simp only [e]
  exact (mul_finsum _ _).symm

theorem hecke_pull (w : RamanujanSelberg.Pl k) (h : GL (Fin N) (w.adicCompletion k)) (G F : RamanujanSelberg.G k N → ℂ)
    (hG : ∀ y z, G (y * RamanujanSelberg.finitePlaceEmbedding w z) = G y) (x : RamanujanSelberg.G k N) :
    RamanujanSelberg.hecke w h (fun y => G y * F y) x = G x * RamanujanSelberg.hecke w h F x := by
  unfold RamanujanSelberg.hecke
  simp only [hG]
  exact finsum_mem_mul_left _ _ _

theorem hop_mul_of_invariant (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (G F : RamanujanSelberg.G k N → ℂ)
    (hG : ∀ p ∈ l, ∀ y z, G (y * RamanujanSelberg.finitePlaceEmbedding p.1 z) = G y) (x : RamanujanSelberg.G k N) :
    hop l (fun y => G y * F y) x = G x * hop l F x := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    have ih' : hop l (fun y => G y * F y) = fun y => G y * hop l F y :=
      funext fun y => ih (fun q hq => hG q (List.mem_cons_of_mem _ hq)) y
    show RamanujanSelberg.hecke p.1 p.2 (hop l (fun y => G y * F y)) x = G x * RamanujanSelberg.hecke p.1 p.2 (hop l F) x
    rw [ih']
    exact hecke_pull p.1 p.2 G (hop l F) (hG p (List.mem_cons_self ..)) x

theorem hop_append_eq_hop_hop (l₁ l₂ : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) (F : RamanujanSelberg.G k N → ℂ) :
    hop (l₁ ++ l₂) F = hop l₁ (hop l₂ F) := by
  unfold hop; rw [List.foldr_append]

def DependsOnPlacesAbove (A : List (places k).V) (F : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∀ x y : RamanujanSelberg.G k N, (∀ v ∈ A, ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w x = cpt w y) → F x = F y

theorem dependsOnPlacesAbove_hecke {A : List (places k).V} {F : RamanujanSelberg.G k N → ℂ} (hF : DependsOnPlacesAbove A F) (w : RamanujanSelberg.Pl k)
    (h : GL (Fin N) (w.adicCompletion k)) : DependsOnPlacesAbove A (RamanujanSelberg.hecke w h F) := by
  intro x y hxy
  unfold RamanujanSelberg.hecke
  refine finsum_congr fun h' => finsum_congr fun _ => hF _ _ fun v hv w' hw' => ?_
  rw [map_mul, map_mul, hxy v hv w' hw']

theorem DepA_hop_of_DepA {A : List (places k).V} {F : RamanujanSelberg.G k N → ℂ} (hF : DependsOnPlacesAbove A F)
    (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) : DependsOnPlacesAbove A (hop l F) := by
  induction l with
  | nil => exact hF
  | cons p l ih => exact dependsOnPlacesAbove_hecke ih p.1 p.2

theorem dependsOnPlacesAbove_mul_finiteInclusion {A : List (places k).V} {F : RamanujanSelberg.G k N → ℂ} (hF : DependsOnPlacesAbove A F) (w : RamanujanSelberg.Pl k)
    (hw : ∀ v ∈ A, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) (y : RamanujanSelberg.G k N) (z : GL (Fin N) (w.adicCompletion k)) :
    F (y * RamanujanSelberg.finitePlaceEmbedding w z) = F y := by
  refine hF _ _ fun v hv w' hw' => ?_
  have hne : w' ≠ w := fun e => hw v hv (e ▸ hw')
  rw [map_mul, cpt_jFin_ne hne, mul_one]

structure HeckeCombinationData (k : Fld) [NumberField k] (N : ℕ) where
  J : ℕ
  c : Fin J → ℂ
  l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))

def HeckeCombinationData.one : HeckeCombinationData k N := ⟨1, fun _ => 1, fun _ => []⟩

def HeckeCombinationData.comb (D₁ D₂ : HeckeCombinationData k N) : HeckeCombinationData k N :=
  ⟨D₁.J * D₂.J, fun j => D₁.c (finProdFinEquiv.symm j).1 * D₂.c (finProdFinEquiv.symm j).2,
    fun j => D₁.l (finProdFinEquiv.symm j).1 ++ D₂.l (finProdFinEquiv.symm j).2⟩

def heckeCombinationOfList (D : (places k).V → HeckeCombinationData k N) : List (places k).V → HeckeCombinationData k N
  | [] => HeckeCombinationData.one
  | v :: A => HeckeCombinationData.comb (D v) (heckeCombinationOfList D A)

theorem sum_comb (D₁ D₂ : HeckeCombinationData k N) (F : Fin D₁.J → Fin D₂.J → ℂ) :
    ∑ j : Fin (HeckeCombinationData.comb D₁ D₂).J, F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 =
      ∑ j₁, ∑ j₂, F j₁ j₂ := by
  show ∑ j : Fin (D₁.J * D₂.J), F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 = _
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

theorem sum_fin_one' {n : ℕ} (hn : n = 1) (F : Fin n → ℂ) : ∑ j, F j = F ⟨0, by omega⟩ := by
  subst hn; simp

theorem heckeCombinationOfList_places (D : (places k).V → HeckeCombinationData k N) (A : List (places k).V)
    (hD : ∀ v ∈ A, ∀ j, ∀ p ∈ (D v).l j, p.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v) :
    ∀ j, ∀ p ∈ (heckeCombinationOfList D A).l j, ∃ v ∈ A, p.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v := by
  induction A with
  | nil => intro j p hp; simp [heckeCombinationOfList, HeckeCombinationData.one] at hp
  | cons v A ih =>
    intro j p hp
    have hp' : p ∈ (D v).l (finProdFinEquiv.symm j).1 ++ (heckeCombinationOfList D A).l (finProdFinEquiv.symm j).2 := hp
    rcases List.mem_append.mp hp' with h | h
    · exact ⟨v, List.mem_cons_self .., hD v (List.mem_cons_self ..) _ p h⟩
    · obtain ⟨v', hv', hw⟩ := ih (fun v'' hv'' => hD v'' (List.mem_cons_of_mem _ hv'')) _ p h
      exact ⟨v', List.mem_cons_of_mem _ hv', hw⟩

theorem dependsOnPlacesAbove_prod (A : List (places k).V) (f : (places k).V → RamanujanSelberg.G k N → ℂ) (hf : ∀ v ∈ A, DependsOnPlacesAbove [v] (f v)) :
    DependsOnPlacesAbove A (fun y => (A.map fun v => f v y).prod) := by
  intro x y hxy
  show (A.map fun v => f v x).prod = (A.map fun v => f v y).prod
  congr 1
  refine List.map_congr_left (fun v hv => hf v hv x y ?_)
  intro v' hv' w hw
  rw [List.mem_singleton] at hv'
  rw [hv'] at hw
  exact hxy v hv w hw

theorem claim (A : List (places k).V) (hA : A.Nodup) (D : (places k).V → HeckeCombinationData k N)
    (hD : ∀ v ∈ A, ∀ j, ∀ p ∈ (D v).l j, p.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v)
    (f : (places k).V → RamanujanSelberg.G k N → ℂ) (hf : ∀ v ∈ A, DependsOnPlacesAbove [v] (f v)) (G : RamanujanSelberg.G k N → ℂ)
    (hG : ∀ v ∈ A, ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ∀ y z, G (y * RamanujanSelberg.finitePlaceEmbedding w z) = G y) (x : RamanujanSelberg.G k N) :
    ∑ j : Fin (heckeCombinationOfList D A).J, (heckeCombinationOfList D A).c j * hop ((heckeCombinationOfList D A).l j) (fun y => G y * (A.map fun v => f v y).prod) x =
      G x * (A.map fun v => ∑ j : Fin (D v).J, (D v).c j * hop ((D v).l j) (f v) x).prod := by
  induction A generalizing G with
  | nil =>
    rw [sum_fin_one' (n := (heckeCombinationOfList D []).J) rfl]
    simp [heckeCombinationOfList, HeckeCombinationData.one, hop]
  | cons v A ih =>
    rw [List.nodup_cons] at hA
    have hfA : ∀ v' ∈ A, DependsOnPlacesAbove [v'] (f v') := fun v' hv' => hf v' (List.mem_cons_of_mem _ hv')
    have hDA : ∀ v' ∈ A, ∀ j, ∀ p ∈ (D v').l j, p.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v' :=
      fun v' hv' => hD v' (List.mem_cons_of_mem _ hv')
    have hdisj : ∀ v' ∈ A, ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v', w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v := by
      intro v' hv' w hw hw'
      exact hA.1 ((above_unique hw' hw) ▸ hv')
    set P : RamanujanSelberg.G k N → ℂ := fun y => (A.map fun v' => f v' y).prod with hP
    have hPdep : DependsOnPlacesAbove A P := dependsOnPlacesAbove_prod A f hfA
    have inner : ∀ j₂ : Fin (heckeCombinationOfList D A).J, hop ((heckeCombinationOfList D A).l j₂) (fun y => G y * (f v y * P y)) =
        fun y => (G y * f v y) * hop ((heckeCombinationOfList D A).l j₂) P y := by
      intro j₂
      funext y
      have e : (fun y => G y * (f v y * P y)) = fun y => (G y * f v y) * P y := funext fun y => by ring
      rw [e]
      refine hop_mul_of_invariant _ (fun y => G y * f v y) P (fun p hp y' z => ?_) y
      obtain ⟨v', hv', hw⟩ := heckeCombinationOfList_places D A hDA j₂ p hp
      have h1 := hG v' (List.mem_cons_of_mem _ hv') p.1 hw y' z
      have h2 := dependsOnPlacesAbove_mul_finiteInclusion (hf v (List.mem_cons_self ..)) p.1
        (fun v'' hv'' => by rw [List.mem_singleton] at hv''; subst hv''; exact hdisj v' hv' p.1 hw) y' z
      simp only [h1, h2]
    have outer : ∀ (j₁ : Fin (D v).J) (j₂ : Fin (heckeCombinationOfList D A).J),
        hop ((D v).l j₁) (fun y => (G y * f v y) * hop ((heckeCombinationOfList D A).l j₂) P y) x =
          (G x * hop ((heckeCombinationOfList D A).l j₂) P x) * hop ((D v).l j₁) (f v) x := by
      intro j₁ j₂
      have e : (fun y => (G y * f v y) * hop ((heckeCombinationOfList D A).l j₂) P y) =
          fun y => (G y * hop ((heckeCombinationOfList D A).l j₂) P y) * f v y := funext fun y => by ring
      rw [e]
      refine hop_mul_of_invariant _ (fun y => G y * hop ((heckeCombinationOfList D A).l j₂) P y) (f v) (fun p hp y' z => ?_) x
      have hw := hD v (List.mem_cons_self ..) j₁ p hp
      have h1 := hG v (List.mem_cons_self ..) p.1 hw y' z
      have h2 := dependsOnPlacesAbove_mul_finiteInclusion (DepA_hop_of_DepA hPdep ((heckeCombinationOfList D A).l j₂)) p.1
        (fun v' hv' hw' => hdisj v' hv' p.1 hw' hw) y' z
      simp only [h1, h2]
    have hih := ih hA.2 hDA hfA (fun _ => 1) (fun _ _ _ _ _ _ => rfl)
    simp only [one_mul] at hih
    have eL : ∑ j : Fin (heckeCombinationOfList D (v :: A)).J, (heckeCombinationOfList D (v :: A)).c j *
        hop ((heckeCombinationOfList D (v :: A)).l j) (fun y => G y * ((v :: A).map fun v' => f v' y).prod) x =
        ∑ j : Fin (HeckeCombinationData.comb (D v) (heckeCombinationOfList D A)).J,
          (fun j₁ j₂ => (D v).c j₁ * (heckeCombinationOfList D A).c j₂ * hop ((D v).l j₁ ++ (heckeCombinationOfList D A).l j₂)
            (fun y => G y * (f v y * P y)) x) (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 := rfl
    rw [eL]
    refine (sum_comb (D v) (heckeCombinationOfList D A) (fun j₁ j₂ => (D v).c j₁ * (heckeCombinationOfList D A).c j₂ *
      hop ((D v).l j₁ ++ (heckeCombinationOfList D A).l j₂) (fun y => G y * (f v y * P y)) x)).trans ?_
    simp only [hop_append_eq_hop_hop, inner, outer]
    rw [List.map_cons, List.prod_cons, ← hih, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j₂ _ => ?_)
    ring

theorem claimSym (A : List (places k).V) (D : (places k).V → HeckeCombinationData k N) (a : RamanujanSelberg.Pl k → Fin N → ℂ) :
    ∑ j : Fin (heckeCombinationOfList D A).J, (heckeCombinationOfList D A).c j * (((heckeCombinationOfList D A).l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
      (A.map fun v => ∑ j : Fin (D v).J, (D v).c j * (((D v).l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod).prod := by
  induction A with
  | nil =>
    rw [sum_fin_one' (n := (heckeCombinationOfList D []).J) rfl]
    simp [heckeCombinationOfList, HeckeCombinationData.one]
  | cons v A ih =>
    have eL : ∑ j : Fin (heckeCombinationOfList D (v :: A)).J, (heckeCombinationOfList D (v :: A)).c j *
        (((heckeCombinationOfList D (v :: A)).l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
        ∑ j : Fin (HeckeCombinationData.comb (D v) (heckeCombinationOfList D A)).J,
          (fun j₁ j₂ => (D v).c j₁ * (heckeCombinationOfList D A).c j₂ * ((((D v).l j₁ ++ (heckeCombinationOfList D A).l j₂)).map
            fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod) (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 := rfl
    rw [eL]
    refine (sum_comb (D v) (heckeCombinationOfList D A) (fun j₁ j₂ => (D v).c j₁ * (heckeCombinationOfList D A).c j₂ * ((((D v).l j₁ ++
      (heckeCombinationOfList D A).l j₂)).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod)).trans ?_
    rw [List.map_cons, List.prod_cons, ← ih, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j₁ _ => Finset.sum_congr rfl (fun j₂ _ => ?_))
    rw [List.map_append, List.prod_append]
    ring

theorem finprod_split {F : (places k).V → ℂ} (A : List (places k).V) (hA : A.Nodup)
    (hfin : (Function.mulSupport F).Finite) :
    ∏ᶠ v, F v = (A.map F).prod * ∏ᶠ v, (if v ∈ A then 1 else F v) := by
  have e : ∀ v, F v = (if v ∈ A then F v else 1) * (if v ∈ A then 1 else F v) := by
    intro v; split_ifs <;> simp
  have h1 : (Function.mulSupport fun v => if v ∈ A then F v else 1).Finite :=
    A.finite_toSet.subset (fun v hv => by
      by_contra h
      apply hv
      show (if v ∈ A then F v else 1) = 1
      exact if_neg h)
  have h2 : (Function.mulSupport fun v => if v ∈ A then 1 else F v).Finite :=
    hfin.subset (fun v hv => by
      by_contra h
      apply hv
      have : F v = 1 := by simpa using h
      simp [this])
  rw [finprod_congr e, finprod_mul_distrib h1 h2]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := A.toFinset) (fun v hv => by
    by_contra h
    apply hv
    show (if v ∈ A then F v else 1) = 1
    rw [if_neg (fun h' => h (List.mem_toFinset.mpr h'))])]
  rw [List.prod_toFinset _ hA]
  congr 1
  exact List.map_congr_left (fun v hv => if_pos hv)

end ArtinGaloisProofs.TestSystemExistence

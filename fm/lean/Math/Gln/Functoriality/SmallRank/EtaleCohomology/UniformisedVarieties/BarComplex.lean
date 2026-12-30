import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.ShortComplexDuality
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
namespace PointwiseBarDifferential
open InhomogeneousChains₂
variable (Λ : Type) [CommRing Λ] {T G D S W : Type} [TopologicalSpace T] [Group G] [TopologicalSpace D]
  [MulAction G D] [MulAction G S] [MulAction G W]

variable (G W) in
def chainEq (k : ℕ) : Chain Λ G W k ≃ₗ[Λ] ((Fin k → G) × W) →₀ Λ :=
  (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv Λ)).trans (Finsupp.curryLinearEquiv Λ).symm

lemma chainEq_single (k : ℕ) (g : Fin k → G) (w : W) (x : Λ) :
    chainEq Λ G W k (Finsupp.single g (MonoidAlgebra.single w x)) = Finsupp.single (g, w) x := by
  simp [chainEq, Finsupp.curryLinearEquiv]

def pt (w : W → S × D) (k : ℕ) (p : (Fin k → G) × W) : Σ _ : (Fin k → G) × S, D :=
  ⟨(p.1, (w p.2).1), (w p.2).2⟩

def Th (w : W → S × D) (k : ℕ) : Chain Λ G W k →ₗ[Λ] (Σ _ : (Fin k → G) × S, D) →₀ Λ :=
  Finsupp.lmapDomain Λ Λ (pt w k) ∘ₗ (chainEq Λ G W k).toLinearMap

lemma Th_single (w : W → S × D) (k : ℕ) (g : Fin k → G) (a : W) (x : Λ) :
    Th Λ w k (Finsupp.single g (MonoidAlgebra.single a x)) = Finsupp.single ⟨(g, (w a).1), (w a).2⟩ x := by
  simp [Th, chainEq_single, Finsupp.mapDomain_single, pt]

def BarPointwiseDifferential (B : BarDat T G D S) (k : ℕ) :
    ((Σ _ : (Fin (k + 1) → G) × S, D) →₀ Λ) →ₗ[Λ] ((Σ _ : (Fin k → G) × S, D) →₀ Λ) :=
  ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.lmapDomain Λ Λ (B.face k j)

lemma zpow_smul {M : Type*} [AddCommGroup M] [Module Λ M] (m : ℕ) (c : M) :
    ((-1 : ℤ) ^ m) • c = ((-1 : Λ) ^ m) • c := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

lemma Dk_single_eq_alternating_sum (B : BarDat T G D S) (k : ℕ) (g : Fin (k + 1) → G) (s : S) (x : D) (r : Λ) :
    BarPointwiseDifferential Λ B k (Finsupp.single ⟨(g, s), x⟩ r) =
      Finsupp.single ⟨(fun l => g l.succ, (g 0)⁻¹ • s), (g 0)⁻¹ • x⟩ r +
      Finset.univ.sum fun j : Fin (k + 1) =>
        (-1 : Λ) ^ ((j : ℕ) + 1) • Finsupp.single ⟨(Fin.contractNth j (· * ·) g, s), x⟩ r := by
  simp only [BarPointwiseDifferential, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Fin.sum_univ_succ]
  simp [BarDat.face, zpow_smul Λ]

lemma Dk_Th_eq_Th_dChain (B : BarDat T G D S) (w : W → S × D) (hw : ∀ (g : G) a, w (g • a) = (g • (w a).1, g • (w a).2)) (k : ℕ)
    (c : Chain Λ G W (k + 1)) : BarPointwiseDifferential Λ B k (Th Λ w (k + 1) c) = Th Λ w k (dChain Λ G W k c) := by
  refine chain_induction (P := fun c => BarPointwiseDifferential Λ B k (Th Λ w (k + 1) c) = Th Λ w k (dChain Λ G W k c)) Λ c
    (by simp) (fun a b ha hb => by simp only [map_add, ha, hb]) fun g a x => ?_
  rw [d_single, Th_single, Dk_single_eq_alternating_sum, map_add, Th_single, map_sum, hw]
  simp only [map_smul, Th_single]

end PointwiseBarDifferential
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
namespace BarFibreExactness
open InhomogeneousChains₂ PointwiseBarDifferential
variable (Λ : Type) [CommRing Λ] {T G D S : Type} [TopologicalSpace T] [Group G] [TopologicalSpace D]
  [MulAction G D] [MulAction G S] (B : BarDat T G D S) (t : T)

def BarPointsOver : Type := {w : S × D // B.u w.2 w.1 = t}

instance : MulAction G (BarPointsOver B t) where
  smul g w := ⟨g • w.1, (B.inv g w.1.2 w.1.1).trans w.2⟩
  one_smul w := Subtype.ext (one_smul G w.1)
  mul_smul g h w := Subtype.ext (mul_smul g h w.1)

def wv : BarPointsOver B t → S × D := Subtype.val

lemma barPointVal_smul (g : G) (a : BarPointsOver B t) : wv B t (g • a) = (g • (wv B t a).1, g • (wv B t a).2) := rfl

def BarFibre (k : ℕ) : Set (Σ _ : (Fin k → G) × S, D) := {p | B.u p.2 p.1.2 = t}

abbrev BarFibreCoefficients (k : ℕ) : Submodule Λ ((Σ _ : (Fin k → G) × S, D) →₀ Λ) := Finsupp.supported Λ Λ (BarFibre B t k)

lemma pre_eq (k : ℕ) : BarFibre B t k = pt (G := G) (wv B t) k '' Set.univ := by
  ext ⟨⟨g, s⟩, x⟩
  constructor
  · intro h
    exact ⟨(g, ⟨(s, x), h⟩), trivial, rfl⟩
  · rintro ⟨⟨g', ⟨⟨s', x'⟩, h⟩⟩, -, e⟩
    cases e
    exact h

lemma mem_fib (k : ℕ) (y : (Σ _ : (Fin k → G) × S, D) →₀ Λ) (h : y ∈ BarFibreCoefficients Λ B t k) :
    ∃ c, Th Λ (wv B t) k c = y := by
  have h1 : y ∈ Finsupp.supported Λ Λ (pt (G := G) (wv B t) k '' Set.univ) := by
    rw [← pre_eq]; exact h
  rw [← Finsupp.lmapDomain_supported, Finsupp.supported_univ] at h1
  obtain ⟨z, -, hz⟩ := h1
  exact ⟨(chainEq Λ G (BarPointsOver B t) k).symm z, by simpa [Th] using hz⟩

lemma th_mem (k : ℕ) (c : Chain Λ G (BarPointsOver B t) k) : Th Λ (wv B t) k c ∈ BarFibreCoefficients Λ B t k := by
  show _ ∈ Finsupp.supported Λ Λ (BarFibre B t k)
  rw [pre_eq, ← Finsupp.lmapDomain_supported, Finsupp.supported_univ]
  exact ⟨_, trivial, rfl⟩

lemma pt_inj (k : ℕ) : Function.Injective (pt (G := G) (wv B t) k) := by
  rintro ⟨g, ⟨⟨s, x⟩, h⟩⟩ ⟨g', ⟨⟨s', x'⟩, h'⟩⟩ e
  cases e
  rfl

lemma th_inj (k : ℕ) : Function.Injective (Th (G := G) Λ (wv B t) k) := by
  intro a b e
  exact (chainEq Λ G (BarPointsOver B t) k).injective (Finsupp.mapDomain_injective (pt_inj B t k) e)

variable {B t}
lemma chain_zero (h : IsEmpty (BarPointsOver B t)) {k : ℕ} (c : Chain Λ G (BarPointsOver B t) k) : c = 0 := by
  refine chain_induction (P := fun c => c = 0) Λ c rfl (fun a b ha hb => by rw [ha, hb, add_zero]) fun g s x => ?_
  exact h.elim s

variable (hfree : ∀ (g : G) (x : D) (s : S), g • x = x → g • s = s → g = 1)
  (htr : ∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s')
include htr

lemma isPretransitive_fibre : MulAction.IsPretransitive G (BarPointsOver B t) := ⟨by
  rintro ⟨⟨s, x⟩, h⟩ ⟨⟨s', x'⟩, h'⟩
  obtain ⟨g, e1, e2⟩ := htr x s x' s' (h.trans h'.symm)
  exact ⟨g, Subtype.ext (Prod.ext e2 e1)⟩⟩

include hfree
theorem exact_succ (k : ℕ) (y : (Σ _ : (Fin (k + 1) → G) × S, D) →₀ Λ) (hy : y ∈ BarFibreCoefficients Λ B t (k + 1))
    (hd : BarPointwiseDifferential Λ B k y = 0) : ∃ x ∈ BarFibreCoefficients Λ B t (k + 2), BarPointwiseDifferential Λ B (k + 1) x = y := by
  obtain ⟨c, rfl⟩ := mem_fib Λ B t _ y hy
  rcases isEmpty_or_nonempty (BarPointsOver B t) with he | hn
  · exact ⟨0, Submodule.zero_mem _, by rw [chain_zero Λ he c]; simp⟩
  have := isPretransitive_fibre (t := t) htr
  have hc : dChain Λ G (BarPointsOver B t) k c = 0 := th_inj Λ B t k (by
    rw [← Dk_Th_eq_Th_dChain Λ B _ (barPointVal_smul B t), hd, map_zero])
  obtain ⟨b, rfl⟩ := chains_exact_succ (fun g a h => hfree g a.1.2 a.1.1
    (congrArg (fun w => w.1.2) h) (congrArg (fun w => w.1.1) h)) k c hc
  exact ⟨Th Λ (wv B t) (k + 2) b, th_mem Λ B t _ b, Dk_Th_eq_Th_dChain Λ B _ (barPointVal_smul B t) _ b⟩
omit hfree htr

variable (B) in
def Im : Set T := {t | ∃ x s, B.u x s = t}

variable (B) in
def ek (x : Σ _ : (Fin 0 → G) × S, D) : Im B := ⟨B.u x.2 x.1.2, x.2, x.1.2, rfl⟩

variable (B) in
def PointwiseAugmentation : ((Σ _ : (Fin 0 → G) × S, D) →₀ Λ) →ₗ[Λ] (Im B →₀ Λ) :=
  Finsupp.lmapDomain Λ Λ (ek B)

lemma Ek_Th_eq_single_augChain (a : BarPointsOver B t) (c : Chain Λ G (BarPointsOver B t) 0) :
    PointwiseAugmentation Λ B (Th Λ (wv B t) 0 c) = Finsupp.single ⟨t, a.1.2, a.1.1, a.2⟩ (augChain Λ G (BarPointsOver B t) c) := by
  refine chain_induction (P := fun c => PointwiseAugmentation Λ B (Th Λ (wv B t) 0 c) =
    Finsupp.single ⟨t, a.1.2, a.1.1, a.2⟩ (augChain Λ G (BarPointsOver B t) c)) Λ c (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb, Finsupp.single_add]) fun g s x => ?_
  rw [Th_single, aug_single]
  simp only [PointwiseAugmentation, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  exact Subtype.ext s.2

include htr
theorem exact_zero (y : (Σ _ : (Fin 0 → G) × S, D) →₀ Λ) (hy : y ∈ BarFibreCoefficients Λ B t 0)
    (hd : PointwiseAugmentation Λ B y = 0) : ∃ x ∈ BarFibreCoefficients Λ B t 1, BarPointwiseDifferential Λ B 0 x = y := by
  obtain ⟨c, rfl⟩ := mem_fib Λ B t _ y hy
  rcases isEmpty_or_nonempty (BarPointsOver B t) with he | ⟨⟨a⟩⟩
  · exact ⟨0, Submodule.zero_mem _, by rw [chain_zero Λ he c]; simp⟩
  have := isPretransitive_fibre (t := t) htr
  have : Nonempty (BarPointsOver B t) := ⟨a⟩
  have hc : augChain Λ G (BarPointsOver B t) c = 0 := by
    rw [Ek_Th_eq_single_augChain Λ a] at hd
    exact Finsupp.single_eq_zero.1 hd
  obtain ⟨b, rfl⟩ := chains_exact_zero c hc
  exact ⟨Th Λ (wv B t) 1 b, th_mem Λ B t _ b, Dk_Th_eq_Th_dChain Λ B _ (barPointVal_smul B t) _ b⟩
omit htr

theorem exact_aug (y : Im B →₀ Λ) (hy : y ∈ Finsupp.supported Λ Λ (Subtype.val ⁻¹' {t} : Set (Im B))) :
    ∃ x ∈ BarFibreCoefficients Λ B t 0, PointwiseAugmentation Λ B x = y := by
  have e : (Subtype.val ⁻¹' {t} : Set (Im B)) = ek B '' BarFibre B t 0 := by
    ext ⟨t', x, s, rfl⟩
    constructor
    · intro h
      exact ⟨⟨(Fin.elim0, s), x⟩, h, rfl⟩
    · rintro ⟨a, h, e⟩
      have : (ek B a).1 = B.u x s := congrArg Subtype.val e
      exact this.symm.trans h
  rw [e, ← Finsupp.lmapDomain_supported] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, rfl⟩

end BarFibreExactness
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
namespace BarSheafDifferential
open InhomogeneousChains₂ PointwiseBarDifferential BarFibreExactness
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

variable (Λ) in
def GoodCoefficientMaps (q q' : LocalHomeoOver T) : Submodule Λ ((q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) where
  carrier := {F | ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f)}
  zero_mem' V f _ := (goodSub Λ q' V).zero_mem
  add_mem' {F F'} h h' V f hf := (goodSub Λ q' V).add_mem (h V f hf) (h' V f hf)
  smul_mem' r F h V f hf := (goodSub Λ q' V).smul_mem r (h V f hf)

lemma pHom_add {q q' : LocalHomeoOver T} (F F' : GoodCoefficientMaps Λ q q') :
    pHom (F + F').1 (F + F').2 = pHom F.1 F.2 + pHom F'.1 F'.2 := rfl

def goodCoefficientMapsToHom (q q' : LocalHomeoOver T) : GoodCoefficientMaps Λ q q' →+ (P Λ q ⟶ P Λ q') :=
  AddMonoidHom.mk' (fun F => pHom F.1 F.2) pHom_add

lemma pHom_comp {q q' q'' : LocalHomeoOver T} (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) (F' : (q'.E →₀ Λ) →ₗ[Λ] (q''.E →₀ Λ))
    (hF hF' h) : pHom F hF ≫ pHom F' hF' = pHom (F' ∘ₗ F) h := rfl

lemma pHom_zero {q q' : LocalHomeoOver T} (h) : pHom (0 : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) h = 0 :=
  (goodCoefficientMapsToHom q q').map_zero

lemma pHom_congr {q q' : LocalHomeoOver T} {F F' : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)} (e : F = F') (hF hF') :
    pHom F hF = pHom F' hF' := by subst e; rfl

lemma pHom_neg {q q' : LocalHomeoOver T} {F F' : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)} (e : F' = -F) (hF hF') :
    pHom F' hF' = -pHom F hF := by subst e; rfl

lemma pHom_sign {q q' : LocalHomeoOver T} (m : ℕ) (F : GoodCoefficientMaps Λ q q') :
    ((-1 : ℤ) ^ m) • goodCoefficientMapsToHom q q' F = goodCoefficientMapsToHom q q' (((-1 : Λ) ^ m) • F) := by
  rcases Nat.even_or_odd m with h | h
  · simp only [h.neg_one_pow, one_smul]
  · simp only [h.neg_one_pow, neg_smul, one_smul]
    exact (pHom_neg (neg_one_smul Λ F.1) F.2 ((-1 : Λ) • F).2).symm

variable {G D S : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] (B : BarDat T G D S)

lemma dd0 {W : Type} [MulAction G W] (k : ℕ) (c : Chain Λ G W (k + 2)) :
    dChain Λ G W k (dChain Λ G W (k + 1) c) = 0 := by
  have h := (chainsOf Λ G W).d_comp_d (k + 2) (k + 1) k
  have h2 := congr(($h).hom c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  have e1 := AugmentedChainBoundaries.d_chainsOf Λ G W (k + 1) c
  have e2 := AugmentedChainBoundaries.d_chainsOf Λ G W k (dChain Λ G W (k + 1) c)
  exact e2.symm.trans ((congrArg _ e1.symm).trans h2)

variable (Λ) in
def BarPointwiseFace (k : ℕ) (j : Fin (k + 2)) : ((B.bar (k + 1)).E →₀ Λ) →ₗ[Λ] ((B.bar k).E →₀ Λ) :=
  Finsupp.lmapDomain Λ Λ (B.face k j)

variable (Λ) in
def BarComplexDifferential (k : ℕ) : ((B.bar (k + 1)).E →₀ Λ) →ₗ[Λ] ((B.bar k).E →₀ Λ) := BarPointwiseDifferential Λ B k

lemma face_mem (k : ℕ) (j : Fin (k + 2)) : BarPointwiseFace Λ B k j ∈ GoodCoefficientMaps Λ (B.bar (k + 1)) (B.bar k) :=
  good_mapDomain (q := B.bar k) (q' := B.bar (k + 1)) (B.face k j) (B.face_cont k j) (B.face_q k j)

lemma barComplexDifferential_eq_sum (k : ℕ) : BarComplexDifferential Λ B k = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • BarPointwiseFace Λ B k j := rfl

lemma Dl_mem_GM (k : ℕ) : BarComplexDifferential Λ B k ∈ GoodCoefficientMaps Λ (B.bar (k + 1)) (B.bar k) := by
  rw [barComplexDifferential_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [zpow_smul Λ]
  exact Submodule.smul_mem _ _ (face_mem B k j)

theorem d_eq (k : ℕ) : B.d Λ k = pHom (BarComplexDifferential Λ B k) (Dl_mem_GM B k) := by
  let F : GoodCoefficientMaps Λ (B.bar (k + 1)) (B.bar k) :=
    ∑ j : Fin (k + 2), ((-1 : Λ) ^ (j : ℕ)) • (⟨_, face_mem B k j⟩ : GoodCoefficientMaps Λ (B.bar (k + 1)) (B.bar k))
  have e : B.d Λ k = goodCoefficientMapsToHom (B.bar (k + 1)) (B.bar k) F := by
    have e0 : B.d Λ k = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • goodCoefficientMapsToHom (B.bar (k + 1)) (B.bar k) ⟨BarPointwiseFace Λ B k j, face_mem B k j⟩ := rfl
    rw [map_sum, e0]
    exact Finset.sum_congr rfl fun j _ => pHom_sign (j : ℕ) ⟨BarPointwiseFace Λ B k j, face_mem B k j⟩
  have key : F.1 = BarComplexDifferential Λ B k := by
    rw [barComplexDifferential_eq_sum]
    refine (map_sum (GoodCoefficientMaps Λ (B.bar (k + 1)) (B.bar k)).subtype _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (zpow_smul Λ (j : ℕ) (BarPointwiseFace Λ B k j)).symm
  exact e.trans (pHom_congr key F.2 _)

lemma bar_differential_comp_self (k : ℕ) : BarPointwiseDifferential Λ B k ∘ₗ BarPointwiseDifferential Λ B (k + 1) = 0 := by
  refine Finsupp.lhom_ext fun ⟨⟨g, s⟩, x⟩ r => ?_
  have e : Finsupp.single ⟨(g, s), x⟩ r =
      Th Λ (id : S × D → S × D) (k + 2) (Finsupp.single g (MonoidAlgebra.single (s, x) r)) := by
    rw [Th_single]; rfl
  rw [LinearMap.comp_apply, e, Dk_Th_eq_Th_dChain Λ B _ (fun _ _ => rfl), Dk_Th_eq_Th_dChain Λ B _ (fun _ _ => rfl), dd0, map_zero]
  rfl

lemma Ek_comp_Dk_eq_zero : PointwiseAugmentation Λ B ∘ₗ BarPointwiseDifferential Λ B 0 = 0 := by
  refine Finsupp.lhom_ext fun ⟨⟨g, s⟩, x⟩ r => ?_
  have e : ∀ (a : Σ _ : (Fin 0 → G) × S, D) (r : Λ), PointwiseAugmentation Λ B (Finsupp.single a r) = Finsupp.single (ek B a) r :=
    fun a r => Finsupp.mapDomain_single
  rw [LinearMap.comp_apply, Dk_single_eq_alternating_sum, map_add, map_sum, Fin.sum_univ_one]
  simp only [map_smul, e]
  have e2 : ek B ⟨(fun l => g l.succ, (g 0)⁻¹ • s), (g 0)⁻¹ • x⟩ = ek B ⟨(Fin.contractNth 0 (· * ·) g, s), x⟩ :=
    Subtype.ext (B.inv _ _ _)
  rw [e2]
  simp

end BarSheafDifferential
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
namespace BarSheafExactness
open InhomogeneousChains₂ PointwiseBarDifferential BarFibreExactness BarSheafDifferential
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

lemma pHom_eq_zero {q q' : LocalHomeoOver T} {F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)} (e : F = 0) (hF) : pHom F hF = 0 := by
  subst e; exact pHom_zero hF

lemma ex_congr {X Y : SmallScheme₂} (Fn : Sh Λ X ⥤ Sh Λ Y) [Fn.PreservesZeroMorphisms] {A A' A'' : Sh Λ X}
    {a a' : A ⟶ A'} {b b' : A' ⟶ A''} (ha : a = a') (hb : b = b') (w w')
    (h : ((ShortComplex.mk a' b' w').map Fn).Exact) : ((ShortComplex.mk a b w).map Fn).Exact := by
  subst ha hb; exact h

variable {G D S : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] (B : BarDat T G D S)

theorem dd (k : ℕ) : B.d Λ (k + 1) ≫ B.d Λ k = 0 := by
  rw [d_eq, d_eq]
  exact (pHom_comp (BarComplexDifferential Λ B (k + 1)) (BarComplexDifferential Λ B k) _ _ fun V f hf => Dl_mem_GM B k V _ (Dl_mem_GM B (k + 1) V f hf)).trans
    (pHom_eq_zero (bar_differential_comp_self B k) _)

variable (Λ) in
def BarComplexAugmentation : ((B.bar 0).E →₀ Λ) →ₗ[Λ] (B.im.E →₀ Λ) := PointwiseAugmentation Λ B

lemma El_mem_GM : BarComplexAugmentation Λ B ∈ GoodCoefficientMaps Λ (B.bar 0) B.im :=
  good_mapDomain (q := B.im) (q' := B.bar 0) (ek B)
    (continuous_sigma fun i => Continuous.subtype_mk (B.loc i.2).continuous _) fun _ => rfl

lemma eps_eq : B.ε Λ = pHom (BarComplexAugmentation Λ B) (El_mem_GM B) := rfl

theorem dε : B.d Λ 0 ≫ B.ε Λ = 0 := by
  rw [d_eq, eps_eq]
  exact (pHom_comp (BarComplexDifferential Λ B 0) (BarComplexAugmentation Λ B) _ _ fun V f hf => El_mem_GM B V _ (Dl_mem_GM B 0 V f hf)).trans
    (pHom_eq_zero (Ek_comp_Dk_eq_zero B) _)

variable (hG : StGermEx Λ) (hfree : ∀ (g : G) (x : D) (s : S), g • x = x → g • s = s → g = 1)
  (htr : ∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s')
include hG hfree htr

theorem ex (t : T) (k : ℕ) :
    ((ShortComplex.mk _ _ (dd (Λ := Λ) B k)).map (pb Λ (evalPoint t))).Exact := by
  have w : pHom (BarComplexDifferential Λ B (k + 1)) (Dl_mem_GM B (k + 1)) ≫ pHom (BarComplexDifferential Λ B k) (Dl_mem_GM B k) = 0 := by
    rw [← d_eq, ← d_eq]; exact dd B k
  have h := hG T (B.bar (k + 2)) (B.bar (k + 1)) (B.bar k) (BarComplexDifferential Λ B (k + 1)) (BarComplexDifferential Λ B k) (Dl_mem_GM B (k + 1))
    (Dl_mem_GM B k) w (fun t y hy hd => exact_succ Λ hfree htr k y hy hd) t
  exact ex_congr _ (d_eq B (k + 1)) (d_eq B k) _ _ h
omit hfree

theorem ex0 (t : T) : ((ShortComplex.mk _ _ (dε (Λ := Λ) B)).map (pb Λ (evalPoint t))).Exact ∧
    Epi ((pb Λ (evalPoint t)).map (B.ε Λ)) := by
  constructor
  · have w : pHom (BarComplexDifferential Λ B 0) (Dl_mem_GM B 0) ≫ pHom (BarComplexAugmentation Λ B) (El_mem_GM B) = 0 := by
      rw [← d_eq, ← eps_eq]; exact dε B
    have h := hG T (B.bar 1) (B.bar 0) B.im (BarComplexDifferential Λ B 0) (BarComplexAugmentation Λ B) (Dl_mem_GM B 0) (El_mem_GM B) w
      (fun t y hy hd => exact_zero Λ htr y hy hd) t
    exact ex_congr _ (d_eq B 0) (eps_eq B) _ _ h
  · have h0 : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (B.im.E →₀ Λ)), Good Λ B.im f →
        Good Λ B.im ((0 : (B.im.E →₀ Λ) →ₗ[Λ] (B.im.E →₀ Λ)) ∘ f) := (GoodCoefficientMaps Λ B.im B.im).zero_mem
    have w : pHom (BarComplexAugmentation Λ B) (El_mem_GM B) ≫ pHom (0 : (B.im.E →₀ Λ) →ₗ[Λ] (B.im.E →₀ Λ)) h0 = 0 := by
      rw [pHom_zero h0, comp_zero]
    have h := hG T (B.bar 0) B.im B.im (BarComplexAugmentation Λ B) 0 (El_mem_GM B) h0 w
      (fun t y hy _ => exact_aug Λ y hy) t
    refine h.epi_f ?_
    show (pb Λ (evalPoint t)).map (pHom 0 h0) = 0
    rw [pHom_zero h0, Functor.map_zero]

end BarSheafExactness
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
namespace BarTermCohomology
open BarSheafDifferential
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

def ac {X : SmallScheme₂} {F F' : Sh Λ X} (a : F ⟶ F') (n : ℤ) :
    EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ X).obj F') n :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).actLinearMap n n

lemma ofDerivedHom_comp {X : SmallScheme₂} {K L M : D Λ X} (a : L ⟶ K) (b : M ⟶ L) :
    (DerivedArrowOver.ofD₀ a).comp (DerivedArrowOver.ofD₀ b) (𝟙 X) 0 = DerivedArrowOver.ofD₀ (b ≫ a) := by
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀]

lemma ac_comp {X : SmallScheme₂} {F F' F'' : Sh Λ X} (a : F ⟶ F') (b : F' ⟶ F'') (n : ℤ) (c) :
    ac (a ≫ b) n c = ac b n (ac a n c) := by
  show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (a ≫ b))).act c n =
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map b)).act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).act c n) n
  rw [DerivedArrowOver.act_act _ _ c (Category.comp_id _) (by omega) (by omega) (add_zero (0 : ℤ)), ofDerivedHom_comp, Functor.map_comp]

lemma ac_add {X : SmallScheme₂} {F F' : Sh Λ X} (a b : F ⟶ F') (n : ℤ) (c) : ac (a + b) n c = ac a n c + ac b n c := by
  show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (a + b))).act c n = _
  rw [DerivedArrowOver.ofD_degreeZero_single_map, Preadditive.comp_add, DerivedArrowOver.ofSh_add, ← DerivedArrowOver.ofD_degreeZero_single_map, ← DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.add_act]
  rfl

def acH {X : SmallScheme₂} {F F' : Sh Λ X} (n : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n) : (F ⟶ F') →+ EtaleHypercohomology ((singleTerm₂ Λ X).obj F') n :=
  AddMonoidHom.mk' (fun a => ac a n c) fun a b => ac_add a b n c

section sum
variable {ι : Type} (q : ι → LocalHomeoOver T)

def inc (i : ι) : P Λ (q i) ⟶ P Λ (LocalHomeoOver.sigma q) :=
  freeSheafPushforward (fun x : (q i).E => (⟨i, x⟩ : Σ i, (q i).E)) (continuous_sigmaMk (σ := fun i => (q i).E)) fun _ => rfl

variable (hS : StSum Λ)
include hS

theorem van_sum (m : ℤ) (h : ∀ i, Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m)) : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m) := by
  classical
  have : Subsingleton (DirectSum ι fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m) :=
    inferInstanceAs (Subsingleton (Π₀ i, EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m))
  exact (hS T ι q m).2.subsingleton

theorem lc_bij (m : ℤ) (o : ∀ i, EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m) (hb : ∀ i c, ∃! r : Λ, c = r • o i) :
    Function.Bijective (Finsupp.linearCombination Λ fun i => ac (inc q i) m (o i)) := by
  classical
  let e : ∀ i, Λ ≃ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m := fun i => LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Λ _ (o i)) ⟨fun r r' h => by
      have h' : r • o i = r' • o i := by simpa using h
      exact (hb i (r • o i)).unique rfl h', fun c => by
      obtain ⟨r, hr, -⟩ := hb i c
      exact ⟨r, by simpa using hr.symm⟩⟩
  let E : (ι →₀ Λ) ≃ₗ[Λ] DirectSum ι fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m :=
    (finsuppLequivDFinsupp Λ).trans (DFinsupp.mapRange.linearEquiv e)
  have key : (Finsupp.linearCombination Λ fun i => ac (inc q i) m (o i)) =
      DirectSum.toModule Λ ι (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m) (fun i => ac (inc q i) m) ∘ₗ E.toLinearMap := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    have e1 : E (Finsupp.single i 1) = DirectSum.lof Λ ι (fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m) i (o i) := by
      have h1 : (Finsupp.single i (1 : Λ)).toDFinsupp = DFinsupp.single i 1 := Finsupp.toDFinsupp_single i 1
      show DFinsupp.mapRange (fun j => e j) (fun j => map_zero _) ((Finsupp.single i (1 : Λ)).toDFinsupp) =
        DFinsupp.single i (o i)
      rw [h1, DFinsupp.mapRange_single]
      congr 1
      exact one_smul Λ (o i)
    simp [e1]
  rw [key]
  exact (hS T ι q m).comp E.bijective
end sum

end BarTermCohomology
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
namespace BarPushforwardSquares
open InhomogeneousChains₂ PointwiseBarDifferential BarSheafDifferential BarTermCohomology
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

lemma push_tri {q₀ q₁ q₃ : LocalHomeoOver T} (c₁ : q₀.E → q₁.E) (c₂ : q₁.E → q₃.E) (c₃ : q₀.E → q₃.E) (h₁ h₁' h₂ h₂' h₃ h₃')
    (e : ∀ x, c₂ (c₁ x) = c₃ x) :
    freeSheafPushforward (Λ := Λ) c₁ h₁ h₁' ≫ freeSheafPushforward c₂ h₂ h₂' = freeSheafPushforward c₃ h₃ h₃' :=
  (pHom_comp _ _ _ _ fun V f hf => good_mapDomain c₂ h₂ h₂' V _ (good_mapDomain c₁ h₁ h₁' V f hf)).trans
    (pHom_congr (Finsupp.lhom_ext fun a b => by simp [Finsupp.mapDomain_single, e]) _ _)

lemma push_sq {q₀ q₁ q₂ q₃ : LocalHomeoOver T} (c₁ : q₀.E → q₁.E) (c₂ : q₁.E → q₃.E) (c₃ : q₀.E → q₂.E) (c₄ : q₂.E → q₃.E)
    (h₁ h₁' h₂ h₂' h₃ h₃' h₄ h₄') (e : ∀ x, c₂ (c₁ x) = c₄ (c₃ x)) :
    freeSheafPushforward (Λ := Λ) c₁ h₁ h₁' ≫ freeSheafPushforward c₂ h₂ h₂' = freeSheafPushforward c₃ h₃ h₃' ≫ freeSheafPushforward c₄ h₄ h₄' :=
  (push_tri c₁ c₂ (c₄ ∘ c₃) h₁ h₁' h₂ h₂' (h₄.comp h₃) (fun x => (h₄' _).trans (h₃' x)) e).trans
    (push_tri c₃ c₄ (c₄ ∘ c₃) h₃ h₃' h₄ h₄' (h₄.comp h₃) (fun x => (h₄' _).trans (h₃' x)) fun _ => rfl).symm

variable {G D S : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] (B : BarDat T G D S) (n : ℤ)

variable (Λ) in
def sheetAction (a : G) (s : S) : P Λ (B.sheet s) ⟶ P Λ (B.sheet (a • s)) :=
  freeSheafPushforward (q := B.sheet (a • s)) (q' := B.sheet s) (fun x : D => a • x) (B.cont a) fun x => B.inv a x s

variable (Λ) in
def fc (k : ℕ) (j : Fin (k + 2)) : P Λ (B.bar (k + 1)) ⟶ P Λ (B.bar k) :=
  freeSheafPushforward (B.face k j) (B.face_cont k j) (B.face_q k j)

variable (Λ) in
abbrev inS (k : ℕ) (i : (Fin k → G) × S) : P Λ (B.sheet i.2) ⟶ P Λ (B.bar k) :=
  inc (fun i : (Fin k → G) × S => B.sheet i.2) i

lemma in_succ (k : ℕ) (g : Fin (k + 1) → G) (s : S) (j : Fin (k + 1)) :
    inS Λ B (k + 1) (g, s) ≫ fc Λ B k j.succ = inS Λ B k (Fin.contractNth j (· * ·) g, s) :=
  push_tri _ _ _ _ _ _ _ _ _ fun x => by simp [BarDat.face]; rfl

lemma in_zero (k : ℕ) (g : Fin (k + 1) → G) (s : S) :
    inS Λ B (k + 1) (g, s) ≫ fc Λ B k 0 =
      sheetAction Λ B (g 0)⁻¹ s ≫ inS Λ B k (fun l => g l.succ, (g 0)⁻¹ • s) :=
  push_sq _ _ _ _ _ _ _ _ _ _ _ _ fun x => by simp [BarDat.face]; rfl

variable (o : ∀ s, EtaleHypercohomology (LocalHomeoSheafComplex Λ (B.sheet s)) n)

def vv (k : ℕ) (i : (Fin k → G) × S) : EtaleHypercohomology (LocalHomeoSheafComplex Λ (B.bar k)) n := ac (inS Λ B k i) n (o i.2)

def ChainToClass (k : ℕ) : Chain Λ G S k →ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (B.bar k)) n :=
  Finsupp.linearCombination Λ (vv B n o k) ∘ₗ (chainEq Λ G S k).toLinearMap

lemma chainToBarCohomology_single (k : ℕ) (g : Fin k → G) (s : S) (x : Λ) :
    ChainToClass B n o k (Finsupp.single g (MonoidAlgebra.single s x)) = x • vv B n o k (g, s) := by
  simp [ChainToClass, chainEq_single]

theorem chainToBarCohomology_bijective (hS : StSum Λ) (hb : ∀ s c, ∃! r : Λ, c = r • o s) (k : ℕ) : Function.Bijective (ChainToClass B n o k) :=
  (lc_bij (fun i : (Fin k → G) × S => B.sheet i.2) hS n (fun i => o i.2) fun i c => hb i.2 c).comp
    (chainEq Λ G S k).bijective

lemma ac_d (k : ℕ) (c) : ac (B.d Λ k) n c = ∑ j : Fin (k + 2), ((-1 : Λ) ^ (j : ℕ)) • ac (fc Λ B k j) n c := by
  have e : B.d Λ k = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • fc Λ B k j := rfl
  show acH n c (B.d Λ k) = _
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact zpow_smul Λ (j : ℕ) (ac (fc Λ B k j) n c)

lemma ac_zero (hinv : ∀ (a : G) s, ac (sheetAction Λ B a s) n (o s) = o (a • s)) (k : ℕ) (g : Fin (k + 1) → G) (s : S) :
    ac (fc Λ B k 0) n (vv B n o (k + 1) (g, s)) = vv B n o k (fun l => g l.succ, (g 0)⁻¹ • s) := by
  have e := congrArg (fun a => ac a n (o s)) (in_zero B k g s)
  simp only [ac_comp, hinv] at e
  exact e

lemma ac_succ (k : ℕ) (g : Fin (k + 1) → G) (s : S) (j : Fin (k + 1)) :
    ac (fc Λ B k j.succ) n (vv B n o (k + 1) (g, s)) = vv B n o k (Fin.contractNth j (· * ·) g, s) := by
  have e := congrArg (fun a => ac a n (o s)) (in_succ B k g s j)
  simp only [ac_comp] at e
  exact e

theorem d_chainToBarCohomology (hinv : ∀ (a : G) s, ac (sheetAction Λ B a s) n (o s) = o (a • s)) (k : ℕ) (c : Chain Λ G S (k + 1)) :
    ac (B.d Λ k) n (ChainToClass B n o (k + 1) c) = ChainToClass B n o k (dChain Λ G S k c) := by
  refine chain_induction (P := fun c => ac (B.d Λ k) n (ChainToClass B n o (k + 1) c) = ChainToClass B n o k (dChain Λ G S k c)) Λ c
    (by simp) (fun a b ha hb => by simp only [map_add, ha, hb]) fun g s x => ?_
  rw [chainToBarCohomology_single, map_smul, ac_d, d_single, map_add, map_sum, Fin.sum_univ_succ, ac_zero B n o hinv, chainToBarCohomology_single]
  simp only [ac_succ, map_smul, chainToBarCohomology_single, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end BarPushforwardSquares
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCohomology
open InhomogeneousChains₂ PointwiseBarDifferential BarFibreExactness BarSheafDifferential BarSheafExactness BarTermCohomology BarPushforwardSquares

theorem stBar2 (Λ : Type) [CommRing Λ] (hG : StGermEx Λ) (hS : StSum Λ) : StBar2 Λ := by
  intro T G D S _ _ _ _ _ _ n e B hfree htr H _ _ _ _ _ ρ hρ o hO
  obtain ⟨hvan, hb, hinv, -⟩ := hO
  let oS : ∀ s, EtaleHypercohomology (LocalHomeoSheafComplex Λ (B.sheet s)) (n : ℤ) := fun s => o T (fun x => B.u x s) (B.loc s)
  have hb' : ∀ s c, ∃! r : Λ, c = r • oS s := fun s c => hb T _ (B.loc s) c
  have gen : ∀ (f f' : D → T) (hf : IsLocalHomeomorph f) (hf' : IsLocalHomeomorph f') (h : H), Joined 1 h →
      ∀ (c : D → D) (hc : Continuous c) (hq : ∀ x, f (c x) = f' x), (∀ x, c x = h⁻¹ • x) →
      ac (freeSheafPushforward (Λ := Λ) (q := (⟨D, f, hf⟩ : LocalHomeoOver T)) (q' := (⟨D, f', hf'⟩ : LocalHomeoOver T)) c hc hq) n (o T f' hf') = o T f hf := by
    intro f f' hf hf' h J c hc hq hcx
    obtain rfl : c = fun x => h⁻¹ • x := funext hcx
    obtain rfl : f' = fun x => f (h⁻¹ • x) := funext fun x => (hq x).symm
    exact hinv T f hf h J hc hf'
  have hinv' : ∀ (a : G) s, ac (sheetAction Λ B a s) n (oS s) = oS (a • s) := fun a s =>
    gen _ _ (B.loc (a • s)) (B.loc s) (ρ a⁻¹) (hρ a⁻¹).2 (fun x => a • x) (B.cont a) (fun x => B.inv a x s)
      fun x => by rw [map_inv, inv_inv, (hρ a).1]
  have bij := chainToBarCohomology_bijective B n oS hS hb'
  refine ⟨{ P := fun k => P Λ (B.bar k), d := B.d Λ, A := P Λ B.im, ε := B.ε Λ, dd := dd B, dε := dε B,
            ex0 := ex0 B hG htr, ex := ex B hG hfree htr,
            van := fun k m hm => van_sum (fun i : (Fin k → G) × S => B.sheet i.2) hS m
              fun i => hvan T _ (B.loc i.2) m hm }, fun _ => rfl, rfl, fun _ => HEq.rfl, HEq.rfl,
            fun k => (LinearEquiv.ofBijective (ChainToClass B n oS k) (bij k)).symm, fun k c => ?_, fun k i _ => ?_⟩
  · obtain ⟨a, rfl⟩ := (bij (k + 1)).2 c
    have e1 := d_chainToBarCohomology B n oS hinv' k a
    have e2 := AugmentedChainBoundaries.d_chainsOf Λ G S k a
    have e3 : (LinearEquiv.ofBijective (ChainToClass B n oS (k + 1)) (bij (k + 1))).symm (ChainToClass B n oS (k + 1) a) = a :=
      LinearEquiv.ofBijective_symm_apply_apply _ _
    have e4 : (LinearEquiv.ofBijective (ChainToClass B n oS k) (bij k)).symm (ChainToClass B n oS k (dChain Λ G S k a)) = dChain Λ G S k a :=
      LinearEquiv.ofBijective_symm_apply_apply _ _
    exact ((congrArg _ e1).trans e4).trans (e2.symm.trans (congrArg _ e3.symm))
  · have e5 : ChainToClass B n oS k (Finsupp.single i.1 (MonoidAlgebra.single i.2 1)) = vv B n oS k (i.1, i.2) := by
      rw [chainToBarCohomology_single, one_smul]
    have e6 : (LinearEquiv.ofBijective (ChainToClass B n oS k) (bij k)).symm
        (ChainToClass B n oS k (Finsupp.single i.1 (MonoidAlgebra.single i.2 1))) =
        Finsupp.single i.1 (MonoidAlgebra.single i.2 1) :=
      LinearEquiv.ofBijective_symm_apply_apply _ _
    rw [e5] at e6
    exact e6

end UniformisedCohomology
end
end

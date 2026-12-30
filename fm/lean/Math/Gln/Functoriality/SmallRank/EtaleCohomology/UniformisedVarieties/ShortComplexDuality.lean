import Mathlib
section
open CategoryTheory
noncomputable section
namespace UniformisedCohomology
namespace ShortComplexDuality
section basics
variable {R : Type} [CommRing R] (T : ShortComplex (ModuleCat.{0} R))

lemma pi_surj : Function.Surjective T.homologyπ := (ModuleCat.epi_iff_surjective _).1 inferInstance

lemma i_inj : Function.Injective T.iCycles := (ModuleCat.mono_iff_injective _).1 inferInstance

lemma exists_cycle (x : T.X₂) (h : T.g x = 0) : ∃ z : T.cycles, T.iCycles z = x := by
  refine ⟨T.moduleCatCyclesIso.inv ⟨x, h⟩, ?_⟩
  exact congr(($(T.moduleCatCyclesIso_inv_iCycles)).hom (⟨x, h⟩ : LinearMap.ker T.g.hom))

lemma g_i (z : T.cycles) : T.g (T.iCycles z) = 0 := by
  exact congr(($(T.iCycles_g)).hom z)

lemma pi_to (y : T.X₁) : T.homologyπ (T.toCycles y) = 0 := by
  exact congr(($(T.toCycles_comp_homologyπ)).hom y)

lemma to_i (y : T.X₁) : T.iCycles (T.toCycles y) = T.f y := by
  exact congr(($(T.toCycles_i)).hom y)

lemma pi_eq_zero (z : T.cycles) : T.homologyπ z = 0 ↔ ∃ y, T.f y = T.iCycles z := by
  constructor
  · intro h
    have h2 : T.moduleCatHomologyIso.hom.hom (T.homologyπ z) =
        (LinearMap.range T.moduleCatToCycles).mkQ (T.moduleCatCyclesIso.hom.hom z) :=
      congr(($(T.π_moduleCatCyclesIso_hom)).hom z)
    rw [h, map_zero] at h2
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2.symm
    refine ⟨y, ?_⟩
    have h3 : T.moduleCatLeftHomologyData.i.hom (T.moduleCatCyclesIso.hom.hom z) = T.iCycles z :=
      congr(($(T.moduleCatCyclesIso_hom_i)).hom z)
    rw [← h3, ← hy]
    rfl
  · rintro ⟨y, hy⟩
    have : z = T.toCycles y := i_inj T (by rw [to_i, hy])
    rw [this, pi_to]

def homologyFunctional (φ : Module.Dual R T.cycles) (hφ : ∀ y, φ (T.toCycles y) = 0) : Module.Dual R T.homology :=
  (T.descHomology (A := ModuleCat.of R R) (ModuleCat.ofHom φ) (by ext y; exact hφ y)).hom

lemma homologyFunctional_homologyProj (φ : Module.Dual R T.cycles) (hφ : ∀ y, φ (T.toCycles y) = 0) (w : T.cycles) :
    homologyFunctional T φ hφ (T.homologyπ w) = φ w :=
  congr(($(T.π_descHomology (A := ModuleCat.of R R) (ModuleCat.ofHom φ) (by ext y; exact hφ y))).hom w)

end basics
section dual
variable {R : Type} [Field R] (T U : ShortComplex (ModuleCat.{0} R))
  (e : U.X₂ ≃ₗ[R] Module.Dual R T.X₂)
  (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0)
  (h2 : ∀ x, (∃ y, U.f y = x) ↔ ∀ b, T.g b = 0 → e x b = 0)

def pairCyc : U.cycles →ₗ[R] Module.Dual R T.cycles :=
  T.iCycles.hom.dualMap ∘ₗ e.toLinearMap ∘ₗ U.iCycles.hom

lemma pairCyc_apply (z : U.cycles) (w : T.cycles) : pairCyc T U e z w = e (U.iCycles z) (T.iCycles w) := rfl

include h1 in
lemma pair_to (z : U.cycles) (y : T.X₁) : pairCyc T U e z (T.toCycles y) = 0 := by
  rw [pairCyc_apply, to_i]
  exact (h1 _).1 (g_i U z) y

include h2 in
lemma pair_to' (y : U.X₁) (w : T.cycles) : pairCyc T U e (U.toCycles y) w = 0 := by
  rw [pairCyc_apply, to_i]
  exact (h2 _).1 ⟨y, rfl⟩ _ (g_i T w)

def pairLeft (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0) : U.cycles →ₗ[R] Module.Dual R T.homology where
  toFun z := homologyFunctional T (pairCyc T U e z) (pair_to T U e h1 z)
  map_add' a b := by
    ext h
    obtain ⟨w, rfl⟩ := pi_surj T h
    simp only [homologyFunctional_homologyProj, LinearMap.add_apply, map_add]
  map_smul' r a := by
    ext h
    obtain ⟨w, rfl⟩ := pi_surj T h
    simp only [homologyFunctional_homologyProj, LinearMap.smul_apply, map_smul, RingHom.id_apply]

lemma pairLeft_pi (z : U.cycles) (w : T.cycles) :
    pairLeft T U e h1 z (T.homologyπ w) = e (U.iCycles z) (T.iCycles w) := homologyFunctional_homologyProj T _ (pair_to T U e h1 z) w

include h2 in
lemma pairLeft_to (y : U.X₁) : pairLeft T U e h1 (U.toCycles y) = 0 := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨w, rfl⟩ := pi_surj T h
  exact (pairLeft_pi T U e h1 _ w).trans (pair_to' T U e h2 y w)

def homologyDualPairing (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0)
    (h2 : ∀ x, (∃ y, U.f y = x) ↔ ∀ b, T.g b = 0 → e x b = 0) : U.homology →ₗ[R] Module.Dual R T.homology :=
  (U.descHomology (A := ModuleCat.of R (Module.Dual R T.homology)) (ModuleCat.ofHom (pairLeft T U e h1))
    (ModuleCat.hom_ext (LinearMap.ext fun y => pairLeft_to T U e h1 h2 y))).hom

lemma homologyDualPairing_homologyProj (z : U.cycles) (w : T.cycles) :
    homologyDualPairing T U e h1 h2 (U.homologyπ z) (T.homologyπ w) = e (U.iCycles z) (T.iCycles w) := by
  have : homologyDualPairing T U e h1 h2 (U.homologyπ z) = pairLeft T U e h1 z :=
    congr(($(U.π_descHomology (A := ModuleCat.of R (Module.Dual R T.homology))
      (ModuleCat.ofHom (pairLeft T U e h1))
      (ModuleCat.hom_ext (LinearMap.ext fun y => pairLeft_to T U e h1 h2 y)))).hom z)
  rw [this, pairLeft_pi]

lemma homologyDualPairing_injective : Function.Injective (homologyDualPairing T U e h1 h2) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := pi_surj U x
  refine (pi_eq_zero U z).2 ((h2 _).2 fun b hb => ?_)
  obtain ⟨w, rfl⟩ := exists_cycle T b hb
  rw [← homologyDualPairing_homologyProj T U e h1 h2, hx]
  rfl

lemma homologyDualPairing_surjective : Function.Surjective (homologyDualPairing T U e h1 h2) := by
  intro χ
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective T.iCycles.hom
    (LinearMap.ker_eq_bot.2 (i_inj T))
  have key : ∀ w, ((χ ∘ₗ T.homologyπ.hom) ∘ₗ φ) (T.iCycles w) = χ (T.homologyπ w) := fun w => by
    have : φ (T.iCycles w) = w := congr($hφ w)
    simp only [LinearMap.comp_apply]
    rw [this]
  have hz : U.g (e.symm ((χ ∘ₗ T.homologyπ.hom) ∘ₗ φ)) = 0 := by
    refine (h1 _).2 fun y => ?_
    rw [LinearEquiv.apply_symm_apply, ← to_i, key, pi_to, map_zero]
  obtain ⟨z, hz'⟩ := exists_cycle U _ hz
  refine ⟨U.homologyπ z, LinearMap.ext fun h => ?_⟩
  obtain ⟨w, rfl⟩ := pi_surj T h
  rw [homologyDualPairing_homologyProj, hz', LinearEquiv.apply_symm_apply, key]

def dualSc (h1 : ∀ x, U.g x = 0 ↔ ∀ y, e x (T.f y) = 0)
    (h2 : ∀ x, (∃ y, U.f y = x) ↔ ∀ b, T.g b = 0 → e x b = 0) : U.homology ≃ₗ[R] Module.Dual R T.homology :=
  LinearEquiv.ofBijective (homologyDualPairing T U e h1 h2) ⟨homologyDualPairing_injective T U e h1 h2, homologyDualPairing_surjective T U e h1 h2⟩

end dual
section complexes
variable {R : Type} [Field R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (L : CochainComplex (ModuleCat.{0} R) ℕ)
  (e : ∀ n, L.X n ≃ₗ[R] Module.Dual R (K.X n))
  (adj : ∀ i j (x : L.X i) (y : K.X j), e j (L.d i j x) y = e i x (K.d j i y))

include adj in
lemma adj_one (n : ℕ) (x : L.X n) :
    L.d n ((ComplexShape.up ℕ).next n) x = 0 ↔ ∀ y, e n x (K.d ((ComplexShape.down ℕ).prev n) n y) = 0 := by
  have hab : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n :=
    (CochainComplex.next ℕ n).trans (ChainComplex.prev ℕ n).symm
  generalize (ComplexShape.up ℕ).next n = a at hab ⊢
  generalize (ComplexShape.down ℕ).prev n = b at hab ⊢
  subst hab
  constructor
  · intro h y
    rw [← adj, h, map_zero]
    rfl
  · intro h
    refine (e a).map_eq_zero_iff.1 (LinearMap.ext fun y => ?_)
    rw [adj]
    exact h y

include adj in
lemma adj_two (n : ℕ) (x : L.X n) :
    (∃ y, L.d ((ComplexShape.up ℕ).prev n) n y = x) ↔
      ∀ b, K.d n ((ComplexShape.down ℕ).next n) b = 0 → e n x b = 0 := by
  have hab : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by
    cases n <;> simp
  generalize (ComplexShape.up ℕ).prev n = a at hab ⊢
  generalize (ComplexShape.down ℕ).next n = c at hab ⊢
  subst hab
  constructor
  · rintro ⟨y, rfl⟩ b hb
    rw [adj, hb, map_zero]
  · intro h
    have : e n x ∈ (LinearMap.ker (K.d n a).hom).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).2 fun b hb => h b hb
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at this
    obtain ⟨ψ, hψ⟩ := this
    refine ⟨(e a).symm ψ, (e n).injective (LinearMap.ext fun b => ?_)⟩
    rw [adj, LinearEquiv.apply_symm_apply, ← hψ]
    rfl

def dualHomology (adj : ∀ i j (x : L.X i) (y : K.X j), e j (L.d i j x) y = e i x (K.d j i y)) (n : ℕ) :
    L.homology n ≃ₗ[R] Module.Dual R (K.homology n) :=
  dualSc (K.sc n) (L.sc n) (e n) (adj_one K L e adj n) (adj_two K L e adj n)

lemma dualHomology_pi (n : ℕ) (z : L.cycles n) (w : K.cycles n) :
    dualHomology K L e adj n (L.homologyπ n z) (K.homologyπ n w) = e n (L.iCycles n z) (K.iCycles n w) :=
  homologyDualPairing_homologyProj (K.sc n) (L.sc n) (e n) (adj_one K L e adj n) (adj_two K L e adj n) z w

variable {K L} {K' : ChainComplex (ModuleCat.{0} R) ℕ} {L' : CochainComplex (ModuleCat.{0} R) ℕ}
  {e} (e' : ∀ n, L'.X n ≃ₗ[R] Module.Dual R (K'.X n))
  (adj' : ∀ i j (x : L'.X i) (y : K'.X j), e' j (L'.d i j x) y = e' i x (K'.d j i y))

lemma dualHomology_nat (f : K ⟶ K') (f' : L' ⟶ L)
    (hf : ∀ n x y, e n (f'.f n x) y = e' n x (f.f n y)) (n : ℕ) (x : L'.homology n) :
    dualHomology K L e adj n (HomologicalComplex.homologyMap f' n x) =
      (dualHomology K' L' e' adj' n x) ∘ₗ (HomologicalComplex.homologyMap f n).hom := by
  obtain ⟨z, rfl⟩ : ∃ z : L'.cycles n, L'.homologyπ n z = x := pi_surj (L'.sc n) x
  refine LinearMap.ext fun h => ?_
  obtain ⟨w, rfl⟩ : ∃ w : K.cycles n, K.homologyπ n w = h := pi_surj (K.sc n) h
  have h1 : HomologicalComplex.homologyMap f' n (L'.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap f' n z) :=
    congr(($(HomologicalComplex.homologyπ_naturality f' n)).hom z)
  have h2 : HomologicalComplex.homologyMap f n (K.homologyπ n w) =
      K'.homologyπ n (HomologicalComplex.cyclesMap f n w) :=
    congr(($(HomologicalComplex.homologyπ_naturality f n)).hom w)
  have h3 : L.iCycles n (HomologicalComplex.cyclesMap f' n z) = f'.f n (L'.iCycles n z) :=
    congr(($(HomologicalComplex.cyclesMap_i f' n)).hom z)
  have h4 : K'.iCycles n (HomologicalComplex.cyclesMap f n w) = f.f n (K.iCycles n w) :=
    congr(($(HomologicalComplex.cyclesMap_i f n)).hom w)
  change dualHomology K L e adj n (HomologicalComplex.homologyMap f' n (L'.homologyπ n z)) (K.homologyπ n w) =
    dualHomology K' L' e' adj' n (L'.homologyπ n z) (HomologicalComplex.homologyMap f n (K.homologyπ n w))
  rw [h1, h2, dualHomology_pi, dualHomology_pi, h3, h4, hf]

end complexes
end ShortComplexDuality
end UniformisedCohomology
end
end
section
open CategoryTheory groupHomology
noncomputable section
namespace UniformisedCohomology
namespace InhomogeneousChains₂
section
variable (Λ : Type) [CommRing Λ] {G S : Type} [Group G] [MulAction G S]

lemma contract_zero (n : ℕ) (u : G) (g : Fin (n + 1) → G) :
    Fin.contractNth 0 (· * ·) (Fin.cons u g : Fin (n + 2) → G) =
      Fin.cons (u * g 0) (fun i => g i.succ) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.contractNth]

lemma contract_succ (n : ℕ) (u : G) (g : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons u g : Fin (n + 2) → G) =
      Fin.cons u (Fin.contractNth j (· * ·) g) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Fin.contractNth]
  · simp [Fin.contractNth]

abbrev Chain (Λ G S : Type) [CommRing Λ] (n : ℕ) := (Fin n → G) →₀ MonoidAlgebra Λ S

abbrev dChain (Λ G S : Type) [CommRing Λ] [Group G] [MulAction G S] (n : ℕ) :
    Chain Λ G S (n + 1) →ₗ[Λ] Chain Λ G S n :=
  (inhomogeneousChains.d (Rep.ofMulAction Λ G S) n).hom

omit [Group G] [MulAction G S] in
lemma chain_induction {n : ℕ} {P : Chain Λ G S n → Prop} (c : Chain Λ G S n) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ g s x, P (Finsupp.single g (MonoidAlgebra.single s x))) : P c := by
  refine Finsupp.induction_linear c h0 hadd fun g a => ?_
  refine MonoidAlgebra.induction_linear a (by simpa using h0) (fun a b ha hb => ?_) (hs g)
  rw [Finsupp.single_add]
  exact hadd _ _ ha hb

def contr (s0 : S) (τ : S → G) (n : ℕ) : Chain Λ G S n →ₗ[Λ] Chain Λ G S (n + 1) :=
  Finsupp.lsum Λ fun g => (Finsupp.lsum Λ fun s =>
    Finsupp.lsingle (Fin.cons (τ s)⁻¹ g) ∘ₗ MonoidAlgebra.lsingle s0) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap

omit [MulAction G S] in
lemma contr_single (s0 : S) (τ : S → G) (n : ℕ) (g : Fin n → G) (s : S) (x : Λ) :
    contr Λ s0 τ n (Finsupp.single g (MonoidAlgebra.single s x)) =
      Finsupp.single (Fin.cons (τ s)⁻¹ g) (MonoidAlgebra.single s0 x) := by
  simp [contr]

lemma d_single (n : ℕ) (g : Fin (n + 1) → G) (s : S) (x : Λ) :
    dChain Λ G S n (Finsupp.single g (MonoidAlgebra.single s x)) =
      Finsupp.single (fun i => g i.succ) (MonoidAlgebra.single ((g 0)⁻¹ • s) x) +
      Finset.univ.sum fun j : Fin (n + 1) =>
        (-1 : Λ) ^ ((j : ℕ) + 1) • Finsupp.single (Fin.contractNth j (· * ·) g) (MonoidAlgebra.single s x) := by
  have := inhomogeneousChains.d_single (A := Rep.ofMulAction Λ G S) n g (MonoidAlgebra.single s x)
  simpa using this

variable {Λ}
lemma homotopy_single {s0 : S} {τ : S → G} (h1 : ∀ s, τ s • s0 = s)
    (h2 : ∀ (g : G) s, τ (g • s) = g * τ s) (n : ℕ) (g : Fin (n + 1) → G) (s : S) (x : Λ) :
    dChain Λ G S (n + 1) (contr Λ s0 τ (n + 1) (Finsupp.single g (MonoidAlgebra.single s x))) +
      contr Λ s0 τ n (dChain Λ G S n (Finsupp.single g (MonoidAlgebra.single s x))) =
      Finsupp.single g (MonoidAlgebra.single s x) := by
  rw [contr_single, d_single, d_single, map_add, map_sum, contr_single, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, contract_zero, contract_succ, map_smul, contr_single, inv_inv, h1, h2,
    mul_inv_rev]
  have e0 : (-1 : Λ) ^ (((0 : Fin (n + 2)) : ℕ) + 1) = -1 := by simp
  rw [e0, neg_one_smul]
  have hc : ∀ X : Fin (n + 1) → Chain Λ G S (n + 1),
      (∑ j : Fin (n + 1), (-1 : Λ) ^ ((j.succ : ℕ) + 1) • X j) + ∑ j : Fin (n + 1), (-1 : Λ) ^ ((j : ℕ) + 1) • X j = 0 := by
    intro X
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Fin.val_succ, pow_succ (-1 : Λ) ((j : ℕ) + 1), mul_neg_one, neg_smul, neg_add_cancel]
  have hc' := hc fun j => Finsupp.single (Fin.cons (τ s)⁻¹ (j.contractNth (fun x1 x2 => x1 * x2) g) : Fin (n + 1) → G)
    (MonoidAlgebra.single s0 x)
  generalize (∑ j : Fin (n + 1), (-1 : Λ) ^ ((j.succ : ℕ) + 1) • Finsupp.single (Fin.cons (τ s)⁻¹
    (j.contractNth (fun x1 x2 => x1 * x2) g) : Fin (n + 1) → G) (MonoidAlgebra.single s0 x)) = S1 at hc' ⊢
  generalize (∑ j : Fin (n + 1), (-1 : Λ) ^ ((j : ℕ) + 1) • Finsupp.single (Fin.cons (τ s)⁻¹
    (j.contractNth (fun x1 x2 => x1 * x2) g) : Fin (n + 1) → G) (MonoidAlgebra.single s0 x)) = S2 at hc' ⊢
  rw [show ∀ a b : Chain Λ G S (n + 1), a + (-b + S1) + (b + S2) = a + (S1 + S2) from fun a b => by abel, hc', add_zero]

lemma homotopy {s0 : S} {τ : S → G} (h1 : ∀ s, τ s • s0 = s)
    (h2 : ∀ (g : G) s, τ (g • s) = g * τ s) (n : ℕ) (c : Chain Λ G S (n + 1)) :
    dChain Λ G S (n + 1) (contr Λ s0 τ (n + 1) c) + contr Λ s0 τ n (dChain Λ G S n c) = c := by
  refine chain_induction (P := fun c => dChain Λ G S (n + 1) (contr Λ s0 τ (n + 1) c) +
    contr Λ s0 τ n (dChain Λ G S n c) = c) Λ c ?_ (fun a b ha hb => ?_) fun g s x => homotopy_single h1 h2 n g s x
  · rw [map_zero, map_zero, map_zero, map_zero, add_zero]
  · rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb]

variable (Λ G S) in
def augChain : Chain Λ G S 0 →ₗ[Λ] Λ :=
  Finsupp.lsum Λ fun _ => Finsupp.linearCombination Λ (fun _ => (1 : Λ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap

omit [Group G] [MulAction G S] in
lemma augChain_apply [Group G] (c : Chain Λ G S 0) :
    augChain Λ G S c = c.sum fun _ a => a.coeff.sum fun _ x => x := by
  simp only [augChain, Finsupp.coe_lsum]
  refine Finsupp.sum_congr fun g _ => ?_
  simp [Finsupp.linearCombination_apply]

omit [Group G] [MulAction G S] in
lemma aug_single [Group G] (g : Fin 0 → G) (s : S) (x : Λ) :
    augChain Λ G S (Finsupp.single g (MonoidAlgebra.single s x)) = x := by
  simp [augChain]

lemma homotopy_zero_single {s0 : S} {τ : S → G} (h1 : ∀ s, τ s • s0 = s) (g : Fin 0 → G) (s : S) (x : Λ) :
    dChain Λ G S 0 (contr Λ s0 τ 0 (Finsupp.single g (MonoidAlgebra.single s x))) =
      Finsupp.single g (MonoidAlgebra.single s x) - Finsupp.single g (MonoidAlgebra.single s0 x) := by
  rw [contr_single, d_single, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, inv_inv, h1, Fin.sum_univ_zero, add_zero]
  rw [show (fun i => g i) = g from rfl, Subsingleton.elim (Fin.contractNth _ _ _) g]
  simp [sub_eq_add_neg]

lemma homotopy_zero {s0 : S} {τ : S → G} (h1 : ∀ s, τ s • s0 = s) (c : Chain Λ G S 0) :
    dChain Λ G S 0 (contr Λ s0 τ 0 c) =
      c - Finsupp.single (fun i => i.elim0) (MonoidAlgebra.single s0 (augChain Λ G S c)) := by
  refine chain_induction (P := fun c => dChain Λ G S 0 (contr Λ s0 τ 0 c) =
    c - Finsupp.single (fun i => i.elim0) (MonoidAlgebra.single s0 (augChain Λ G S c))) Λ c ?_
    (fun a b ha hb => ?_) fun g s x => ?_
  · simp
  · rw [map_add, map_add, ha, hb, map_add, MonoidAlgebra.single_add, Finsupp.single_add]
    abel
  · rw [homotopy_zero_single h1, aug_single, Subsingleton.elim g]

lemma aug_d (c : Chain Λ G S 1) : augChain Λ G S (dChain Λ G S 0 c) = 0 := by
  refine chain_induction (P := fun c => augChain Λ G S (dChain Λ G S 0 c) = 0) Λ c ?_
    (fun a b ha hb => ?_) fun g s x => ?_
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, ha, hb, add_zero]
  · rw [d_single, map_add, map_sum, Fin.sum_univ_succ]
    simp [aug_single]

variable (G) in
def tau [MulAction.IsPretransitive G S] (s0 s : S) : G := (MulAction.exists_smul_eq G s0 s).choose

lemma tau_smul [MulAction.IsPretransitive G S] (s0 s : S) : tau G s0 s • s0 = s :=
  (MulAction.exists_smul_eq G s0 s).choose_spec

lemma tau_mul [MulAction.IsPretransitive G S] (hfree : ∀ (g : G) (s : S), g • s = s → g = 1) (s0 : S) (g : G)
    (s : S) : tau G s0 (g • s) = g * tau G s0 s := by
  have : (tau G s0 (g • s))⁻¹ * (g * tau G s0 s) = 1 := hfree _ s0 (by
    rw [mul_smul, mul_smul, tau_smul, inv_smul_eq_iff, tau_smul])
  exact (inv_mul_eq_one.1 this)

variable [MulAction.IsPretransitive G S]

theorem chains_exact_succ [Nonempty S] (hfree : ∀ (g : G) (s : S), g • s = s → g = 1) (n : ℕ)
    (c : Chain Λ G S (n + 1)) (hc : dChain Λ G S n c = 0) : ∃ b, dChain Λ G S (n + 1) b = c := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  refine ⟨contr Λ s0 (tau G s0) (n + 1) c, ?_⟩
  have := homotopy (Λ := Λ) (tau_smul s0) (tau_mul hfree s0) n c
  rwa [hc, map_zero, add_zero] at this

theorem chains_exact_zero [Nonempty S] (c : Chain Λ G S 0) (hc : augChain Λ G S c = 0) :
    ∃ b, dChain Λ G S 0 b = c := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  refine ⟨contr Λ s0 (tau G s0) 0 c, ?_⟩
  rw [homotopy_zero (tau_smul s0), hc]
  simp
end
end InhomogeneousChains₂
end UniformisedCohomology
end
end
section
open CategoryTheory groupHomology
noncomputable section
namespace UniformisedCohomology
open InhomogeneousChains₂
section
variable (Λ : Type) [CommRing Λ] (G S : Type) [Group G] [MulAction G S]

abbrev chainsOf : ChainComplex (ModuleCat.{0} Λ) ℕ := inhomogeneousChains (Rep.ofMulAction Λ G S)

namespace AugmentedChainBoundaries
lemma d_chainsOf (n : ℕ) (c : Chain Λ G S (n + 1)) : (chainsOf Λ G S).d (n + 1) n c = dChain Λ G S n c := by
  rw [inhomogeneousChains.d_def]

lemma aug_boundary (a : ℕ) (ha : a = 1) (y : (chainsOf Λ G S).X a) :
    augChain Λ G S ((chainsOf Λ G S).d a 0 y) = 0 := by
  subst ha
  rw [show (chainsOf Λ G S).d 1 0 y = dChain Λ G S 0 y from d_chainsOf Λ G S 0 y]
  exact aug_d y

lemma boundary_of (a : ℕ) (ha : a = 1) (c : Chain Λ G S 1) :
    ∃ y : (chainsOf Λ G S).X a, (chainsOf Λ G S).d a 0 y = dChain Λ G S 0 c := by
  subst ha
  exact ⟨c, d_chainsOf Λ G S 0 c⟩

lemma prev_zero : (ComplexShape.down ℕ).prev 0 = 1 := ChainComplex.prev ℕ 0

lemma d_zero_out (a : ℕ) (c : (chainsOf Λ G S).X 0) : (chainsOf Λ G S).d 0 a c = 0 := by
  rw [(chainsOf Λ G S).shape 0 a (by simp)]
  rfl
end AugmentedChainBoundaries

def homAug : groupHomology (Rep.ofMulAction Λ G S) 0 →ₗ[Λ] Λ :=
  ShortComplexDuality.homologyFunctional ((chainsOf Λ G S).sc 0) (augChain Λ G S ∘ₗ ((chainsOf Λ G S).iCycles 0).hom) fun y => by
    exact (congrArg (augChain Λ G S) (ShortComplexDuality.to_i ((chainsOf Λ G S).sc 0) y)).trans
      (AugmentedChainBoundaries.aug_boundary Λ G S _ AugmentedChainBoundaries.prev_zero y)

lemma homAug_pi (z : (chainsOf Λ G S).cycles 0) :
    homAug Λ G S ((chainsOf Λ G S).homologyπ 0 z) = augChain Λ G S ((chainsOf Λ G S).iCycles 0 z) :=
  ShortComplexDuality.homologyFunctional_homologyProj ((chainsOf Λ G S).sc 0) _ _ z

variable {G S}
variable [MulAction.IsPretransitive G S] [Nonempty S]

omit [MulAction.IsPretransitive G S] in
theorem aug_surjective : Function.Surjective (augChain Λ G S) := fun r => by
  obtain ⟨s0⟩ := ‹Nonempty S›
  exact ⟨Finsupp.single (fun i => i.elim0) (MonoidAlgebra.single s0 r), aug_single _ _ _⟩

theorem chains_exactAt (hfree : ∀ (g : G) (s : S), g • s = s → g = 1) (n : ℕ) :
    (chainsOf Λ G S).ExactAt (n + 1) := by
  refine ((chainsOf Λ G S).exactAt_iff' (n + 2) (n + 1) n (ChainComplex.prev ℕ (n + 1))
    (ChainComplex.next_nat_succ n)).2 ((ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_)
  obtain ⟨b, hb⟩ := chains_exact_succ hfree n x ((AugmentedChainBoundaries.d_chainsOf Λ G S n x).symm.trans hx)
  exact ⟨b, (AugmentedChainBoundaries.d_chainsOf Λ G S (n + 1) b).trans hb⟩

theorem hom_free_pos (hfree : ∀ (g : G) (s : S), g • s = s → g = 1) (n : ℕ) :
    Limits.IsZero (groupHomology (Rep.ofMulAction Λ G S) (n + 1)) :=
  ((chainsOf Λ G S).exactAt_iff_isZero_homology (n + 1)).1 (chains_exactAt Λ hfree n)

theorem hom_free_zero : Function.Bijective (homAug Λ G S) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ : ∃ z : (chainsOf Λ G S).cycles 0, (chainsOf Λ G S).homologyπ 0 z = x :=
      ShortComplexDuality.pi_surj ((chainsOf Λ G S).sc 0) x
    rw [homAug_pi] at hx
    obtain ⟨b, hb⟩ := chains_exact_zero _ hx
    refine (ShortComplexDuality.pi_eq_zero ((chainsOf Λ G S).sc 0) z).2 ?_
    obtain ⟨y, hy⟩ := AugmentedChainBoundaries.boundary_of Λ G S _ AugmentedChainBoundaries.prev_zero b
    exact ⟨y, hy.trans hb⟩
  · intro r
    obtain ⟨s0⟩ := ‹Nonempty S›
    obtain ⟨z, hz⟩ : ∃ z : (chainsOf Λ G S).cycles 0, (chainsOf Λ G S).iCycles 0 z =
        (Finsupp.single (fun i => i.elim0) (MonoidAlgebra.single s0 r) : Chain Λ G S 0) :=
      ShortComplexDuality.exists_cycle ((chainsOf Λ G S).sc 0) _ (AugmentedChainBoundaries.d_zero_out Λ G S _ _)
    refine ⟨(chainsOf Λ G S).homologyπ 0 z, ?_⟩
    rw [homAug_pi]
    exact (congrArg _ hz).trans (aug_single _ _ _)
end
end UniformisedCohomology
end
end
section
open CategoryTheory groupHomology
noncomputable section
namespace UniformisedCohomology
namespace InhomogeneousChainModel
set_option linter.unusedSectionVars false
variable {Λ G : Type} [CommRing Λ] [Group G]

structure Cx (A : Rep Λ G) where
  V : ℕ → Type 1
  [ag : ∀ k, AddCommGroup (V k)]
  [md : ∀ k, Module Λ (V k)]
  δ : ∀ k, V (k + 1) →ₗ[Λ] V k
  ψ : ∀ k, V k ≃ₗ[Λ] (inhomogeneousChains A).X k
  hψ : ∀ k c, ψ k (δ k c) = (inhomogeneousChains A).d (k + 1) k (ψ (k + 1) c)
attribute [instance] Cx.ag Cx.md

variable {A : Rep Λ G}

abbrev Cx.H (X : Cx A) (k : ℕ) : Type 1 :=
  LinearMap.ker (X.δ k) ⧸ (LinearMap.range (X.δ (k + 1))).comap (LinearMap.ker (X.δ k)).subtype

theorem Cx.d_ψ (X : Cx A) (k : ℕ) (x : LinearMap.ker (X.δ k)) :
    (inhomogeneousChains A).d (k + 1) k (X.ψ (k + 1) x.1) = 0 := by
  rw [← X.hψ, x.2, map_zero]

abbrev Cx.cyc (X : Cx A) (k : ℕ) (x : LinearMap.ker (X.δ k)) : cycles A (k + 1) :=
  cyclesMk (k + 1) k (ChainComplex.next_nat_succ k) (X.ψ (k + 1) x.1) (X.d_ψ k x)

def Cx.toH (X : Cx A) (k : ℕ) : X.H k →ₗ[Λ] groupHomology A (k + 1) :=
  Submodule.liftQ _ ((π A (k + 1)).hom ∘ₗ
    { toFun := fun x => X.cyc k x
      map_add' := fun x y => by
        apply ShortComplexDuality.i_inj
        show iCycles A (k + 1) _ = iCycles A (k + 1) _
        rw [map_add, iCycles_mk, iCycles_mk, iCycles_mk]; simp
      map_smul' := fun r x => by
        apply ShortComplexDuality.i_inj
        show iCycles A (k + 1) _ = iCycles A (k + 1) _
        rw [map_smul, iCycles_mk, iCycles_mk]; simp }) (by
    rintro x ⟨y, hy⟩
    change (π A (k + 1)) (X.cyc k x) = 0
    have hr : (ComplexShape.down ℕ).Rel (k + 2) (k + 1) := by simp
    refine (ShortComplexDuality.pi_eq_zero ((inhomogeneousChains A).sc (k + 1)) _).2
      ⟨((inhomogeneousChains A).xPrevIso hr).inv (X.ψ (k + 2) y), ?_⟩
    change (inhomogeneousChains A).dTo (k + 1) _ = iCycles A (k + 1) (X.cyc k x)
    rw [iCycles_mk, (inhomogeneousChains A).dTo_eq hr]
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, Iso.inv_hom_id_apply]
    rw [← X.hψ, hy]; rfl)

theorem Cx.toGroupHomology_mk (X : Cx A) (k : ℕ) (x : LinearMap.ker (X.δ k)) :
    X.toH k (Submodule.Quotient.mk x) = π A (k + 1) (X.cyc k x) := rfl

theorem Cx.toGroupHomology_bijective (X : Cx A) (k : ℕ) : Function.Bijective (X.toH k) := by
  have hr : (ComplexShape.down ℕ).Rel (k + 2) (k + 1) := by simp
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
    rw [Cx.toGroupHomology_mk] at hq
    obtain ⟨y, hy⟩ := (ShortComplexDuality.pi_eq_zero ((inhomogeneousChains A).sc (k + 1)) _).1 hq
    change (inhomogeneousChains A).dTo (k + 1) y = iCycles A (k + 1) (X.cyc k x) at hy
    rw [iCycles_mk, (inhomogeneousChains A).dTo_eq hr] at hy
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hy
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(X.ψ (k + 2)).symm (((inhomogeneousChains A).xPrevIso hr).hom y), ?_⟩
    apply (X.ψ (k + 1)).injective
    rw [X.hψ, LinearEquiv.apply_symm_apply]; exact hy
  · intro h
    obtain ⟨z, rfl⟩ := ShortComplexDuality.pi_surj ((inhomogeneousChains A).sc (k + 1)) h
    have hz : X.δ k ((X.ψ (k + 1)).symm (iCycles A (k + 1) z)) = 0 := by
      apply (X.ψ k).injective
      rw [X.hψ, LinearEquiv.apply_symm_apply, map_zero]
      exact congr(($((inhomogeneousChains A).iCycles_d (k + 1) k)).hom z)
    refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
    rw [Cx.toGroupHomology_mk]
    congr 1
    apply ShortComplexDuality.i_inj
    change iCycles A (k + 1) (X.cyc k _) = _
    rw [iCycles_mk]; exact LinearEquiv.apply_symm_apply _ _

def Cx.hIso (X : Cx A) (k : ℕ) : X.H k ≃ₗ[Λ] groupHomology A (k + 1) :=
  LinearEquiv.ofBijective (X.toH k) (X.toGroupHomology_bijective k)

theorem Cx.hIso_mk (X : Cx A) (k : ℕ) (x : LinearMap.ker (X.δ k)) :
    X.hIso k (Submodule.Quotient.mk x) = π A (k + 1) (X.cyc k x) := rfl

theorem Cx.d00 (c : (inhomogeneousChains A).X 0) : (inhomogeneousChains A).d 0 0 c = 0 := by
  rw [(inhomogeneousChains A).shape 0 0 (by simp)]; rfl

abbrev Cx.cyc0 (X : Cx A) (x : X.V 0) : cycles A 0 :=
  cyclesMk 0 0 ChainComplex.next_nat_zero (X.ψ 0 x) (Cx.d00 _)

def Cx.cokerToHomologyZero (X : Cx A) : (X.V 0 ⧸ LinearMap.range (X.δ 0)) →ₗ[Λ] groupHomology A 0 :=
  Submodule.liftQ _ ((π A 0).hom ∘ₗ
    { toFun := fun x => X.cyc0 x
      map_add' := fun x y => by
        apply ShortComplexDuality.i_inj
        show iCycles A 0 _ = iCycles A 0 _
        rw [map_add, iCycles_mk, iCycles_mk, iCycles_mk]; simp
      map_smul' := fun r x => by
        apply ShortComplexDuality.i_inj
        show iCycles A 0 _ = iCycles A 0 _
        rw [map_smul, iCycles_mk, iCycles_mk]; simp }) (by
    rintro x ⟨y, rfl⟩
    change (π A 0) (X.cyc0 (X.δ 0 y)) = 0
    have hr : (ComplexShape.down ℕ).Rel 1 0 := by simp
    refine (ShortComplexDuality.pi_eq_zero ((inhomogeneousChains A).sc 0) _).2
      ⟨((inhomogeneousChains A).xPrevIso hr).inv (X.ψ 1 y), ?_⟩
    change (inhomogeneousChains A).dTo 0 _ = iCycles A 0 (X.cyc0 _)
    rw [iCycles_mk, (inhomogeneousChains A).dTo_eq hr]
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, Iso.inv_hom_id_apply]
    rw [X.hψ])

theorem Cx.cokerToHomologyZero_mk (X : Cx A) (x : X.V 0) : X.cokerToHomologyZero (Submodule.Quotient.mk x) = π A 0 (X.cyc0 x) := rfl

theorem Cx.cokerToHomologyZero_bijective (X : Cx A) : Function.Bijective X.cokerToHomologyZero := by
  have hr : (ComplexShape.down ℕ).Rel 1 0 := by simp
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
    rw [Cx.cokerToHomologyZero_mk] at hq
    obtain ⟨y, hy⟩ := (ShortComplexDuality.pi_eq_zero ((inhomogeneousChains A).sc 0) _).1 hq
    change (inhomogeneousChains A).dTo 0 y = iCycles A 0 (X.cyc0 x) at hy
    rw [iCycles_mk, (inhomogeneousChains A).dTo_eq hr] at hy
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hy
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(X.ψ 1).symm (((inhomogeneousChains A).xPrevIso hr).hom y), ?_⟩
    apply (X.ψ 0).injective
    rw [X.hψ, LinearEquiv.apply_symm_apply]; exact hy
  · intro h
    obtain ⟨z, rfl⟩ := ShortComplexDuality.pi_surj ((inhomogeneousChains A).sc 0) h
    refine ⟨Submodule.Quotient.mk ((X.ψ 0).symm (iCycles A 0 z)), ?_⟩
    rw [Cx.cokerToHomologyZero_mk]
    congr 1
    apply ShortComplexDuality.i_inj
    change iCycles A 0 (X.cyc0 _) = _
    rw [iCycles_mk]; exact LinearEquiv.apply_symm_apply _ _

def Cx.cokerEquivHomologyZero (X : Cx A) : (X.V 0 ⧸ LinearMap.range (X.δ 0)) ≃ₗ[Λ] groupHomology A 0 :=
  LinearEquiv.ofBijective X.cokerToHomologyZero X.cokerToHomologyZero_bijective

theorem Cx.cokerEquivHomologyZero_mk (X : Cx A) (x : X.V 0) : X.cokerEquivHomologyZero (Submodule.Quotient.mk x) = π A 0 (X.cyc0 x) := rfl

section nat
variable {A' : Rep Λ G} (X : Cx A) (Y : Cx A') (φ : A ⟶ A') (F : ∀ k, X.V k →ₗ[Λ] Y.V k)
  (hF : ∀ k v, Y.ψ k (F k v) = (chainsMap (MonoidHom.id G) φ).f k (X.ψ k v))
include hF

theorem Cx.map_pi (n : ℕ) (z : cycles A n) :
    map (MonoidHom.id G) φ n (π A n z) = π A' n (cyclesMap (MonoidHom.id G) φ n z) :=
  by
  have := congr(($(π_map (MonoidHom.id G) φ n)).hom z)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at this
  exact this

theorem Cx.hIso_nat (k : ℕ) (x : LinearMap.ker (X.δ k)) (hx : F (k + 1) x.1 ∈ LinearMap.ker (Y.δ k)) :
    Y.hIso k (Submodule.Quotient.mk ⟨_, hx⟩) = map (MonoidHom.id G) φ (k + 1) (X.hIso k (Submodule.Quotient.mk x)) := by
  rw [Cx.hIso_mk, Cx.hIso_mk, Cx.map_pi X Y φ F hF]
  congr 1
  apply ShortComplexDuality.i_inj
  change iCycles A' (k + 1) (Y.cyc k _) = iCycles A' (k + 1) (cyclesMap (MonoidHom.id G) φ (k + 1) (X.cyc k x))
  rw [iCycles_mk, hF]
  have := congr(($(HomologicalComplex.cyclesMap_i (chainsMap (MonoidHom.id G) φ) (k + 1))).hom (X.cyc k x))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at this
  simp only [LinearMap.coe_comp, Function.comp_apply] at this
  erw [this, iCycles_mk]

theorem Cx.cokerEquivHomologyZero_naturality (x : X.V 0) :
    Y.cokerEquivHomologyZero (Submodule.Quotient.mk (F 0 x)) = map (MonoidHom.id G) φ 0 (X.cokerEquivHomologyZero (Submodule.Quotient.mk x)) := by
  rw [Cx.cokerEquivHomologyZero_mk, Cx.cokerEquivHomologyZero_mk, Cx.map_pi X Y φ F hF]
  congr 1
  apply ShortComplexDuality.i_inj
  change iCycles A' 0 (Y.cyc0 _) = iCycles A' 0 (cyclesMap (MonoidHom.id G) φ 0 (X.cyc0 x))
  rw [iCycles_mk, hF]
  have := congr(($(HomologicalComplex.cyclesMap_i (chainsMap (MonoidHom.id G) φ) 0)).hom (X.cyc0 x))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at this
  simp only [LinearMap.coe_comp, Function.comp_apply] at this
  erw [this, iCycles_mk]
end nat

end InhomogeneousChainModel
end UniformisedCohomology
end
end

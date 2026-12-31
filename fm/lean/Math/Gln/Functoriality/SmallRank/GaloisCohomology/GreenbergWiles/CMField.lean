import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Main
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.SplittingField
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.QuadraticExtension
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Module GreenbergWilesCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.GreenbergWilesShapiro
variable {H K : Subgroup G} {s : G}

structure IndexTwoCosetRep (H K : Subgroup G) (s : G) : Prop where
  le : H ≤ K
  sK : s ∈ K
  sH : s ∉ H
  two : ∀ g ∈ K, ∀ h ∈ K, g ∉ H → h ∉ H → g * h ∈ H

def rp (s : G) (x : Bool) : G := cond x s 1
def pm (H : Subgroup G) (g : G) : Equiv.Perm Bool := if g ∈ H then 1 else Equiv.boolNot
def hh (H : Subgroup G) (s g : G) (x : Bool) : G := rp s x * g * (rp s (pm H g x))⁻¹

lemma pm_of_mem {g : G} (h : g ∈ H) (x : Bool) : pm H g x = x := by simp [pm, h]
lemma pm_of_not_mem {g : G} (h : g ∉ H) (x : Bool) : pm H g x = !x := by simp [pm, h]
lemma hh_eq_conj_of_mem {g : G} (h : g ∈ H) (x : Bool) : hh H s g x = rp s x * g * (rp s x)⁻¹ := by simp [hh, pm_of_mem h]
lemma hh_false_of_mem {g : G} (h : g ∈ H) : hh H s g false = g := by simp [hh_eq_conj_of_mem h, rp]
lemma hh_true_of_mem {g : G} (h : g ∈ H) : hh H s g true = s * g * s⁻¹ := by simp [hh_eq_conj_of_mem h, rp]

lemma IndexTwoCosetRep.mul_iff (I : IndexTwoCosetRep H K s) {g h : G} (hg : g ∈ K) (hh : h ∈ K) : g * h ∈ H ↔ (g ∈ H ↔ h ∈ H) := by
  by_cases a : g ∈ H
  · simp [a, mul_mem_cancel_left a]
  · by_cases b : h ∈ H
    · simp [a, b, mul_mem_cancel_right b]
    · simp [a, b, I.two g hg h hh a b]
lemma IndexTwoCosetRep.coset_permutation_mul (I : IndexTwoCosetRep H K s) {g h : G} (hg : g ∈ K) (hh : h ∈ K) (x : Bool) :
    pm H (g * h) x = pm H h (pm H g x) := by
  by_cases a : g ∈ H <;> by_cases b : h ∈ H <;>
    simp [pm_of_mem, pm_of_not_mem, a, b, I.mul_iff hg hh]
lemma IndexTwoCosetRep.coset_cocycle_mul (I : IndexTwoCosetRep H K s) {g h : G} (hg : g ∈ K) (hk : h ∈ K) (x : Bool) :
    hh H s (g * h) x = hh H s g x * hh H s h (pm H g x) := by
  simp [hh, I.coset_permutation_mul hg hk, mul_assoc]
lemma IndexTwoCosetRep.hh_mem (I : IndexTwoCosetRep H K s) {g : G} (hg : g ∈ K) (x : Bool) : hh H s g x ∈ H := by
  have hs := I.sK
  have hi : s⁻¹ ∉ H := fun h => I.sH (inv_mem_iff.1 h)
  by_cases a : g ∈ H
  · cases x
    · simpa [hh_false_of_mem a] using a
    · rw [hh_true_of_mem a]
      simpa [mul_assoc] using I.two _ hs _ (mul_mem hg (inv_mem hs)) I.sH fun h => hi ((mul_mem_cancel_left a).1 h)
  · cases x
    · simpa [hh, pm_of_not_mem a, rp] using I.two _ hg _ (inv_mem hs) a hi
    · simpa [hh, pm_of_not_mem a, rp] using I.two _ hs _ hg I.sH a

section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]
def bI (H : Subgroup G) (s : G) (a : G → M ≃ₗ[k] M) (g : G) : (Bool → M) ≃ₗ[k] (Bool → M) :=
  (LinearEquiv.funCongrLeft k M (pm H g)).trans (LinearEquiv.piCongrRight fun x => a (hh H s g x))
lemma bI_apply (a : G → M ≃ₗ[k] M) (g : G) (m : Bool → M) (x : Bool) :
    bI H s a g m x = a (hh H s g x) (m (pm H g x)) := rfl
lemma IndexTwoCosetRep.hom (I : IndexTwoCosetRep H K s) {a : G → M ≃ₗ[k] M} (h : IsHom H a) : IsHom K (bI H s a) := by
  intro g hg g' hg'
  ext m x
  have := h _ (I.hh_mem hg x) _ (I.hh_mem hg' (pm H g x))
  simp only [LinearEquiv.mul_apply, bI_apply, I.coset_cocycle_mul hg hg', I.coset_permutation_mul hg hg', this]
def ex (k : Type) {M : Type} [Field k] [AddCommGroup M] [Module k M] (I : IndexTwoCosetRep H K s) : (H → M) →ₗ[k] (K → Bool → M) where
  toFun c g x := c ⟨hh H s g x, I.hh_mem g.2 x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def re (k : Type) {M : Type} [Field k] [AddCommGroup M] [Module k M] (I : IndexTwoCosetRep H K s) : (K → Bool → M) →ₗ[k] (H → M) where
  toFun C g := C ⟨g, I.le g.2⟩ false
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma re_ex (I : IndexTwoCosetRep H K s) (c : H → M) : re k I (ex k I c) = c := by
  funext g
  exact congrArg c (Subtype.ext (hh_false_of_mem g.2))
end

section
variable {F₀ F : Fld} {k M : Type} [Field k] [AddCommGroup M] [Module k M] {a : G → M ≃ₗ[k] M}
lemma nice (_I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (hF : FiniteDimensional ℚ F) (N : Fld) (hN : FiniteDimensional ℚ N) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ g ∈ Gal F₀, g ∈ Gal N' → g ∈ Gal F ∧ ∀ x, hh (Gal F) s g x ∈ Gal N := by
  refine ⟨F ⊔ (N ⊔ N.map (s⁻¹ : G).toAlgHom), inferInstance, fun g _ hg => ?_⟩
  rw [Gal_sup, Gal_sup] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, fun x => ?_⟩
  cases x
  · rwa [hh_false_of_mem h1]
  · rw [hh_true_of_mem h1]
    refine mem_Gal.2 fun y hy => ?_
    have := mem_Gal.1 h3 ((s⁻¹ : G) y) ⟨y, hy, rfl⟩
    simp only [AlgEquiv.mul_apply, this]
    exact (AlgEquiv.apply_symm_apply s y)
lemma smooth_induced_action (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (hF : FiniteDimensional ℚ F) (h : Sm (Gal F) a) :
    Sm (Gal F₀) (bI (Gal F) s a) := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', f', h'⟩ := nice I hF N hN
  refine ⟨N', f', fun g hg hg' => ?_⟩
  obtain ⟨h1, h2⟩ := h' g hg hg'
  ext m x
  simp only [bI_apply, pm_of_mem h1, h _ (I.hh_mem hg x) (h2 x)]
  rfl
lemma shapiro_extend_mem_cocycles (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (hF : FiniteDimensional ℚ F) {c : Gal F → M} (hc : c ∈ Z1 F a) :
    ex k I c ∈ Z1 F₀ (bI (Gal F) s a) := by
  obtain ⟨h1, N, hN, h2⟩ := hc
  obtain ⟨N', f', h'⟩ := nice I hF N hN
  refine ⟨fun g h => ?_, N', f', fun g hg => ?_⟩
  · funext x
    have e : (⟨hh (Gal F) s (g * h : Gal F₀).1 x, I.hh_mem (g * h).2 x⟩ : Gal F) =
        ⟨_, I.hh_mem g.2 x⟩ * ⟨_, I.hh_mem h.2 (pm (Gal F) g x)⟩ := Subtype.ext (I.coset_cocycle_mul g.2 h.2 x)
    change c _ = c _ + a _ (c _)
    rw [e, h1]
  · funext x
    exact h2 _ ((h' g g.2 hg).2 x)
lemma shapiro_restrict_mem_cocycles (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) {C : Gal F₀ → Bool → M} (hc : C ∈ Z1 F₀ (bI (Gal F) s a)) :
    re k I C ∈ Z1 F a := by
  obtain ⟨h1, N, hN, h2⟩ := hc
  refine ⟨fun g h => ?_, N, hN, fun g hg => congrFun (h2 ⟨g, I.le g.2⟩ hg) false⟩
  have := congrFun (h1 ⟨g, I.le g.2⟩ ⟨h, I.le h.2⟩) false
  simp only [Pi.add_apply, bI_apply, hh_false_of_mem g.2, pm_of_mem g.2] at this
  exact this
def de (F₀ F : Fld) (s : G) (a : G → M ≃ₗ[k] M) : (Bool → M) →ₗ[k] (Gal F₀ → Bool → M) where
  toFun m g := bI (Gal F) s a g m - m
  map_add' m n := by funext g; simp only [map_add, Pi.add_apply]; abel
  map_smul' t m := by funext g; simp [smul_sub]
lemma de_mem_Z1 (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (hF : FiniteDimensional ℚ F) (hh' : IsHom (Gal F) a)
    (hs : Sm (Gal F) a) (m : Bool → M) : de F₀ F s a m ∈ Z1 F₀ (bI (Gal F) s a) := by
  obtain ⟨N, hN, h⟩ := smooth_induced_action I hF hs
  refine ⟨fun g g' => ?_, N, hN, fun g hg => ?_⟩
  · change bI _ s a (g * g' : Gal F₀).1 m - m = (bI _ s a g m - m) + bI _ s a g (bI _ s a g' m - m)
    rw [Subgroup.coe_mul, I.hom hh' _ g.2 _ g'.2, map_sub, LinearEquiv.mul_apply]
    abel
  · change bI _ s a g m - m = 0
    rw [h _ g.2 hg]
    simp
end
end DerivedPatching.GreenbergWilesShapiro
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Module GreenbergWilesCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.GreenbergWilesShapiro
variable {F₀ F : Fld} {s : G}

lemma exists_conj_indexTwoCosetRep (cm : CM F₀ F) : ∃ s, Conj s ∧ IndexTwoCosetRep (Gal F) (Gal F₀) s := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  have hcc : Conj c := ⟨φ, hc⟩
  refine ⟨c, hcc, Gal_anti cm.le, mem_Gal.2 fun x hx => φ.injective ?_, cm.cx c hcc, cm.two⟩
  have := cm.tr.2
  have := cm.tr.1
  rw [hc]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp F₀.val.toRingHom)) ⟨x, hx⟩

def ActsOnRootsOfUnityAsPow (l : ℕ) (σ : G) (n : ℕ) : Prop := ∀ ζ : Qb, ζ ^ l = 1 → σ ζ = ζ ^ n
lemma ActsOnRootsOfUnityAsPow.mul {l n m : ℕ} {σ τ : G} (h : ActsOnRootsOfUnityAsPow l σ n) (h' : ActsOnRootsOfUnityAsPow l τ m) : ActsOnRootsOfUnityAsPow l (σ * τ) (n * m) := fun ζ hζ => by
  rw [AlgEquiv.mul_apply, h' ζ hζ, map_pow, h ζ hζ, ← pow_mul]
lemma conj_ex {l : ℕ} (hl : 0 < l) (hs : Conj s) : ActsOnRootsOfUnityAsPow l s (l - 1) := fun ζ hζ => by
  obtain ⟨φ, hφ⟩ := hs
  have z0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hl.ne'] at hζ
  have hn : ‖φ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hl.ne'
  have e : s ζ * ζ = 1 := φ.injective (by rw [map_mul, hφ, map_one, Complex.conj_mul', hn]; simp)
  have e2 : ζ ^ (l - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hl, hζ]
  exact mul_right_cancel₀ z0 (e.trans e2.symm)
lemma conj_inv (hs : Conj s) : s⁻¹ = s := by
  refine inv_eq_of_mul_eq_one_left ?_
  obtain ⟨φ, hφ⟩ := hs
  ext x
  exact φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ, Complex.conj_conj]; rfl)

section
variable {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
def bP (B : M →ₗ[k] M' →ₗ[k] k) : (Bool → M) →ₗ[k] (Bool → M') →ₗ[k] k :=
  B.compl₁₂ (LinearMap.proj false) (LinearMap.proj false) - B.compl₁₂ (LinearMap.proj true) (LinearMap.proj true)
lemma induced_pairing_apply (B : M →ₗ[k] M' →ₗ[k] k) (m : Bool → M) (m' : Bool → M') :
    bP B m m' = B (m false) (m' false) - B (m true) (m' true) := rfl
lemma bP_separating_left {B : M →ₗ[k] M' →ₗ[k] k} (hl : ∀ m, (∀ m', B m m' = 0) → m = 0) (m : Bool → M)
    (h : ∀ m', bP B m m' = 0) : m = 0 := by
  funext x
  cases x
  · exact hl _ fun y => by simpa [induced_pairing_apply] using h fun b => cond b 0 y
  · exact hl _ fun y => by simpa [induced_pairing_apply] using h fun b => cond b y 0
lemma bP_separating_right {B : M →ₗ[k] M' →ₗ[k] k} (hl : ∀ m', (∀ m, B m m' = 0) → m' = 0) (m' : Bool → M')
    (h : ∀ m, bP B m m' = 0) : m' = 0 := by
  funext x
  cases x
  · exact hl _ fun y => by simpa [induced_pairing_apply] using h fun b => cond b 0 y
  · exact hl _ fun y => by simpa [induced_pairing_apply] using h fun b => cond b y 0
lemma rk_ge [Module.Finite k M] (a : G → M ≃ₗ[k] M) {c : G} (hc : c ∉ Gal F) :
    finrank k M ≤ rk (bI (Gal F) s a) c := by
  let L : (Bool → M) →ₗ[k] (Bool → M) := LinearMap.id + (bI (Gal F) s a c : (Bool → M) →ₗ[k] (Bool → M))
  refine LinearMap.finrank_le_finrank_of_injective (f := L.rangeRestrict ∘ₗ LinearMap.single k (fun _ => M) false) ?_
  intro m m' e
  have := congrFun (congrArg Subtype.val e) false
  simpa [L, bI_apply, pm_of_not_mem hc] using this
end

lemma max_smul {P : Ideal Zb} (hP : P.IsMaximal) (t : G) : (t • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb t)
lemma conj_mem_inertia_smul₁₂ {P : Ideal Zb} {g : G} (t : G) (hg : g ∈ Ine P) : t * g * t⁻¹ ∈ Ine (t • P) := by
  intro x
  have h2 := Ideal.smul_mem_pointwise_smul t _ P (hg (t⁻¹ • x))
  simpa [mul_smul, smul_sub] using h2
lemma dec_smul {P : Ideal Zb} {g : G} (t : G) (hg : g ∈ Dec P) : t * g * t⁻¹ ∈ Dec (t • P) := by
  change _ • _ = _
  rw [mul_smul, mul_smul, inv_smul_smul, show g • P = P from hg]
lemma same_anti (h : F₀ ≤ F) {P P' : Ideal Zb} (e : Same F P P') : Same F₀ P P' := by
  obtain ⟨g, hg, e⟩ := e
  exact ⟨g, Gal_anti h hg, e⟩
lemma same_symm' {P P' : Ideal Zb} (e : Same F P P') : Same F P' P := by
  obtain ⟨g, hg, rfl⟩ := e
  exact ⟨g⁻¹, inv_mem hg, by simp⟩
lemma same_tr {P P' P'' : Ideal Zb} (e : Same F P P') (e' : Same F P' P'') : Same F P P'' := by
  obtain ⟨g, hg, rfl⟩ := e
  obtain ⟨h, hh, rfl⟩ := e'
  exact ⟨h * g, mul_mem hh hg, by simp [mul_smul]⟩
lemma out_smul {S : Finset (Ideal Zb)} {P : Ideal Zb} (h : Out F S P) {g : G} (hg : g ∈ Gal F) : Out F S (g • P) :=
  fun P' m e => h P' m (same_tr e ⟨g⁻¹, inv_mem hg, by simp⟩)
lemma out_anti (h : F₀ ≤ F) {S : Finset (Ideal Zb)} {P : Ideal Zb} (o : Out F₀ S P) : Out F S P :=
  fun P' m e => o P' m (same_anti h e)

structure OneMemberOverEachPlace (F₀ : Fld) (T T₀ : Finset (Ideal Zb)) : Prop where
  sub : T₀ ⊆ T
  inj : ∀ P ∈ T₀, ∀ P' ∈ T₀, Same F₀ P P' → P = P'
  cov : ∀ P ∈ T, ∃ P₀ ∈ T₀, Same F₀ P₀ P
lemma exists_oneMemberOverEachPlace (F₀ : Fld) (T : Finset (Ideal Zb)) : ∃ T₀, OneMemberOverEachPlace F₀ T T₀ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert p T _ ih =>
    obtain ⟨T₀, h⟩ := ih
    by_cases c : ∃ P₀ ∈ T₀, Same F₀ P₀ p
    · refine ⟨T₀, h.sub.trans (Finset.subset_insert _ _), h.inj, fun P m => ?_⟩
      rcases Finset.mem_insert.1 m with rfl | m
      · exact c
      · exact h.cov P m
    · refine ⟨insert p T₀, Finset.insert_subset_insert _ h.sub, fun P m P' m' e => ?_, fun P m => ?_⟩
      · rcases Finset.mem_insert.1 m with rfl | m₁ <;> rcases Finset.mem_insert.1 m' with rfl | m₂
        · rfl
        · exact (c ⟨P', m₂, same_symm' e⟩).elim
        · exact (c ⟨P, m₁, e⟩).elim
        · exact h.inj P m₁ P' m₂ e
      · rcases Finset.mem_insert.1 m with rfl | m
        · exact ⟨P, Finset.mem_insert_self _ _, 1, one_mem _, by simp⟩
        · obtain ⟨P₀, n, e⟩ := h.cov P m
          exact ⟨P₀, Finset.mem_insert_of_mem n, e⟩

section
variable {l : ℕ} {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k} {T T₀ : Finset (Ideal Zb)}
lemma out_iff (h : GaloisCohomologySetupCM l F₀ F k M M' a a' B T) (hS : OneMemberOverEachPlace F₀ T T₀) (P : Ideal Zb) : Out F₀ T₀ P ↔ Out F T P := by
  refine ⟨fun o P' m e => ?_, fun o P' m e => ?_⟩
  · obtain ⟨P₀, n, e₀⟩ := hS.cov P' m
    exact o P₀ n (same_tr e₀ (same_anti h.cm.le e))
  · obtain ⟨g, hg, rfl⟩ := e
    exact h.inv P' (hS.sub m) g hg o
lemma hh_mem_inertia_smul (_ : IndexTwoCosetRep (Gal F) (Gal F₀) s) {P : Ideal Zb} {g : G} (hg : g ∈ Ine P) (m : g ∈ Gal F) (x : Bool) :
    hh (Gal F) s g x ∈ Ine (rp s x • P) := by
  rw [hh_eq_conj_of_mem m]
  exact conj_mem_inertia_smul₁₂ _ hg
lemma hh_mem_decomposition_smul (_ : IndexTwoCosetRep (Gal F) (Gal F₀) s) {P : Ideal Zb} {g : G} (hg : g ∈ Dec P) (m : g ∈ Gal F) (x : Bool) :
    hh (Gal F) s g x ∈ Dec (rp s x • P) := by
  rw [hh_eq_conj_of_mem m]
  exact dec_smul _ hg
lemma coset_rep_mem_gal (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (x : Bool) : rp s x ∈ Gal F₀ := by
  cases x
  · exact one_mem _
  · exact I.sK
lemma jk (hp : 0 < l) (hl : (l : k) = 0) : ((l - 1 : ℕ) : k) = -1 := by
  have : ((l - 1 + 1 : ℕ) : k) = 0 := by rw [Nat.sub_add_cancel hp]; exact hl
  push_cast at this
  linear_combination this
theorem setup (h : GaloisCohomologySetupCM l F₀ F k M M' a a' B T) (hS : OneMemberOverEachPlace F₀ T T₀) (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (hs : Conj s) :
    Setup l F₀ k (Bool → M) (Bool → M') (bI (Gal F) s a) (bI (Gal F) s a') (bP B) T₀ := by
  have := h.fd
  have := h.fd'
  have hp := h.prime.pos
  have ej := jk (k := k) hp h.char
  have ex := conj_ex hp hs
  have ex' : ActsOnRootsOfUnityAsPow l s⁻¹ (l - 1) := by rw [conj_inv hs]; exact ex
  refine ⟨h.prime, h.cm.tr, h.fin, h.char, inferInstance, inferInstance, I.hom h.hom, I.hom h.hom',
    smooth_induced_action I h.cm.fd h.sm, bP_separating_left h.left, bP_separating_right h.right, fun g hg n hn m m' => ?_,
    ⟨fun P m => h.reps.1 P (hS.sub m), hS.inj⟩, ?_, fun P hP o => h.ell P hP ((out_iff h hS P).1 o), ?_⟩
  · have hn' : ActsOnRootsOfUnityAsPow l g n := hn
    have t0 := h.tw _ (I.hh_mem hg false)
    have t1 := h.tw _ (I.hh_mem hg true)
    simp only [induced_pairing_apply, bI_apply]
    by_cases c : g ∈ Gal F
    · rw [hh_false_of_mem c] at t0 ⊢
      rw [hh_true_of_mem c] at t1 ⊢
      simp only [pm_of_mem c]
      rw [t0 n hn, t1 _ ((ex.mul hn').mul ex')]
      push_cast
      rw [ej]
      ring
    · have e0 : hh (Gal F) s g false = g * s⁻¹ := by simp [hh, pm_of_not_mem c, rp]
      have e1 : hh (Gal F) s g true = s * g := by simp [hh, pm_of_not_mem c, rp]
      rw [e0] at t0 ⊢
      rw [e1] at t1 ⊢
      simp only [pm_of_not_mem c, Bool.not_false, Bool.not_true]
      rw [t0 _ (hn'.mul ex'), t1 _ (ex.mul hn')]
      push_cast
      rw [ej]
      ring
  · obtain ⟨P, m⟩ := h.ne
    obtain ⟨P₀, n, -⟩ := hS.cov P m
    exact ⟨P₀, n⟩
  · intro P hP o g hg
    have mF := h.cm.unr P hP hg
    ext m x
    simp only [bI_apply, pm_of_mem mF]
    have o' := (out_iff h hS _).1 (out_smul o (coset_rep_mem_gal I x))
    rw [h.unr _ (max_smul hP _) o' _ ⟨hh_mem_inertia_smul I hg.1 mF x, I.hh_mem hg.2 x⟩]
    rfl
lemma dim_eq (h : GaloisCohomologySetupCM l F₀ F k M M' a a' B T) : finrank k M = finrank k M' := by
  have := h.fd
  have := h.fd'
  refine le_antisymm ?_ ?_
  · rw [← Subspace.dual_finrank_eq (K := k) (V := M')]
    exact LinearMap.finrank_le_finrank_of_injective (f := B)
      ((injective_iff_map_eq_zero _).2 fun m e => h.left m fun m' => by rw [e]; rfl)
  · rw [← Subspace.dual_finrank_eq (K := k) (V := M)]
    exact LinearMap.finrank_le_finrank_of_injective (f := B.flip)
      ((injective_iff_map_eq_zero _).2 fun m e => h.right m fun m' => by
        simpa using LinearMap.congr_fun e m')
end

lemma frob_iff (cm : CM F₀ F) (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : loc F₀ P ≤ Gal F) (g : G) : IsFrob F P g ↔ IsFrob F₀ P g := by
  have := cm.fd
  have := cm.tr.1
  have : NumberField F := {}
  have : NumberField F₀ := {}
  have := hP
  have cu : ModularityOverCMFields.UnramifiedQuadraticCMExtension.IsUnramifiedQuadraticExtension F₀ F := ⟨⟨cm.le, cm.fd, cm.two, s, I.sK, I.sH⟩, cm.unr⟩
  obtain ⟨φ, hφ⟩ := exists_frob F₀ P
  have e : GaloisComparison.qq F P = GaloisComparison.qq F₀ P := by
    simpa using (ModularityOverCMFields.UnramifiedQuadraticCMExtension.frob_spl cu hP hφ (hl ⟨frob_Dec hφ, hφ.1⟩)).1
  have e' : Nat.card (NumberField.RingOfIntegers F ⧸ Ideal.under (NumberField.RingOfIntegers F) P) =
    Nat.card (NumberField.RingOfIntegers F₀ ⧸ Ideal.under (NumberField.RingOfIntegers F₀) P) := e
  refine ⟨fun h => ⟨I.le h.1, fun x => e' ▸ h.2 x⟩, fun h => ⟨hl ⟨frob_Dec h, h.1⟩, fun x => e' ▸ h.2 x⟩⟩
end DerivedPatching.GreenbergWilesShapiro
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Module GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.U
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.GreenbergWilesShapiro

section
variable {k V W U : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
lemma fin_add (A : Submodule k V) (C : Submodule k W) [Module.Finite k C] [Module.Finite k U] (f : V →ₗ[k] W)
    (f' : U →ₗ[k] W) (h1 : ∀ v ∈ A, f v ∈ C) (h2 : ∀ u, f' u ∈ C)
    (inj : ∀ v ∈ A, ∀ u, f v + f' u = 0 → v = 0 ∧ u = 0) :
    Module.Finite k A ∧ finrank k A + finrank k U ≤ finrank k C := by
  let L : (A × U) →ₗ[k] C := LinearMap.codRestrict C
    (f ∘ₗ A.subtype ∘ₗ LinearMap.fst k A U + f' ∘ₗ LinearMap.snd k A U) fun z => C.add_mem (h1 _ z.1.2) (h2 _)
  have hi : Function.Injective L := (injective_iff_map_eq_zero _).2 fun z e => by
    obtain ⟨a, b⟩ := inj z.1 z.1.2 z.2 (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext a) b
  have : Module.Finite k (A × U) := Module.Finite.of_injective L hi
  have fA : Module.Finite k A := Module.Finite.of_injective (LinearMap.inl k A U) LinearMap.inl_injective
  refine ⟨fA, ?_⟩
  rw [← finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective hi
lemma fin_le (A : Submodule k V) (C : Submodule k W) [Module.Finite k C] [Module.Finite k U] (f : V →ₗ[k] W)
    (φ : V →ₗ[k] U) (h1 : ∀ v ∈ A, f v ∈ C) (inj : ∀ v ∈ A, f v = 0 → φ v = 0 → v = 0) :
    finrank k A ≤ finrank k C + finrank k U := by
  let L : A →ₗ[k] (C × U) := LinearMap.prod (LinearMap.codRestrict C (f ∘ₗ A.subtype) fun z => h1 _ z.2)
    (φ ∘ₗ A.subtype)
  have hi : Function.Injective L := (injective_iff_map_eq_zero _).2 fun z e =>
    Subtype.ext (inj z.1 z.2 (congrArg (fun w => (w.1 : W)) e) (congrArg Prod.snd e))
  rw [← finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective hi
end

variable {l : ℕ} {F₀ F : Fld} {k M M' : Type} {s : G} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k} {T T₀ Q : Finset (Ideal Zb)}

structure Cx (l : ℕ) (F₀ F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M') (B : M →ₗ[k] M' →ₗ[k] k)
    (T T₀ Q : Finset (Ideal Zb)) (s : G) : Prop where
  h : GaloisCohomologySetupCM l F₀ F k M M' a a' B T
  S : OneMemberOverEachPlace F₀ T T₀
  I : IndexTwoCosetRep (Gal F) (Gal F₀) s
  cj : Conj s
  rq : Reps F₀ Q
  q : ∀ P ∈ Q, Out F T P ∧ loc F₀ P ≤ Gal F

def e0 (e : Ideal Zb → M) (P : Ideal Zb) : Bool → M := fun b => cond b 0 (e P)
lemma ex_in (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (c : Gal F → M) (g : Gal F₀) (m : (g : G) ∈ Gal F) :
    ex k I c g false = c ⟨g, m⟩ := congrArg c (Subtype.ext (hh_false_of_mem m))
lemma ex_tr (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (c : Gal F → M) (g : Gal F₀) (m : (g : G) ∈ Gal F) :
    ex k I c g true = c ⟨s * g * s⁻¹, hh_true_of_mem m ▸ I.hh_mem g.2 true⟩ := congrArg c (Subtype.ext (hh_true_of_mem m))

lemma triv_conj (hom : IsHom (Gal F) a) {c : Gal F → M} (hc : ∀ g h : Gal F, c (g * h) = c g + a g (c h))
    {P' : Ideal Zb} {t : M} (ht : ∀ g : Gal F, (g : G) ∈ Dec P' → c g = a g t - t) (γ g : Gal F)
    (hg : (g : G) ∈ Dec ((γ : G) • P')) : c g = a g (a γ t - c γ) - (a γ t - c γ) := by
  have d : (γ⁻¹ * g * γ : Gal F).1 ∈ Dec P' := by
    simpa [mul_smul] using dec_smul (γ : G)⁻¹ hg
  have e : γ * (γ⁻¹ * g * γ) = g * γ := by group
  have h1 := hc γ (γ⁻¹ * g * γ)
  have h2 := hc g γ
  rw [e, h2, ht _ d, map_sub] at h1
  have h3 : a γ (a (γ⁻¹ * g * γ : Gal F).1 t) = a g (a γ t) := by
    have e' := congrArg Subtype.val e
    have := hom _ γ.2 _ (γ⁻¹ * g * γ : Gal F).2
    have h' := hom _ g.2 _ γ.2
    rw [← LinearEquiv.mul_apply, ← this, ← LinearEquiv.mul_apply, ← h']
    simp only [Subgroup.coe_mul] at e' ⊢
    rw [e']
  rw [h3] at h1
  rw [map_sub]
  calc c g = (c g + a g (c γ)) - a g (c γ) := by abel
    _ = _ := by rw [h1]; abel

def ph1 (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) (hs : T₀ ⊆ T) (p : T₀ → T) (γ : T₀ → Gal F) (a : G → M ≃ₗ[k] M) :
    ((Gal F → M) × (T → M)) →ₗ[k] ((Gal F₀ → Bool → M) × (T₀ → Bool → M)) where
  toFun x := (ex k I x.1, fun P b => cond b (a (γ P) (x.2 (p P)) - x.1 (γ P)) (x.2 ⟨P.1, hs P.2⟩))
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) ?_
    funext P b
    cases b
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, cond_true]; abel
  map_smul' t x := by
    refine Prod.ext (map_smul _ _ _) ?_
    funext P b
    cases b
    · rfl
    · simp [smul_sub]
def ph2 (F₀ F : Fld) (s : G) (T₀ : Finset (Ideal Zb)) (a : G → M ≃ₗ[k] M) :
    M →ₗ[k] ((Gal F₀ → Bool → M) × (T₀ → Bool → M)) :=
  LinearMap.prod (de F₀ F s a ∘ₗ LinearMap.single k (fun _ : Bool => M) true)
    (LinearMap.pi fun _ => LinearMap.single k (fun _ : Bool => M) true)

lemma out_conj (D : Cx l F₀ F k M M' a a' B T T₀ Q s) {P : Ideal Zb} (m : P ∈ Q) : Out F Q (s • P) := by
  rintro P' m' ⟨γ, hγ, e⟩
  have hk : γ⁻¹ * s ∈ Gal F₀ := mul_mem (inv_mem (Gal_anti D.h.cm.le hγ)) D.I.sK
  have hk' : s⁻¹ * γ ∈ Gal F₀ := mul_mem (inv_mem D.I.sK) (Gal_anti D.h.cm.le hγ)
  obtain rfl : P' = P := D.rq.2 _ m' _ m ⟨s⁻¹ * γ, hk', by rw [mul_smul, ← e, inv_smul_smul]⟩
  have d : γ⁻¹ * s ∈ loc F₀ P' := ⟨by
    change _ • _ = _
    rw [mul_smul, e, inv_smul_smul], hk⟩
  exact D.I.sH ((mul_mem_cancel_left (inv_mem hγ)).1 ((D.q _ m).2 d))

lemma framed_cocycle_induced_mem (D : Cx l F₀ F k M M' a a' B T T₀ Q s) {p : T₀ → T} {γ : T₀ → Gal F}
    (hp : ∀ P : T₀, s • P.1 = (γ P : G) • (p P).1) {e : Ideal Zb → M} {x} (hx : x ∈ FramedCocycles F a T Q e) :
    ph1 D.I D.S.sub p γ a x ∈ FramedCocycles F₀ (bI (Gal F) s a) T₀ Q (e0 e) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have U : ∀ {P : Ideal Zb}, P.IsMaximal → Out F₀ T₀ P → Out F Q P → ∀ (g : Gal F) , (g : G) ∈ Ine P → x.1 g = 0 := by
    intro P hP o o' g hg
    exact h3 P hP ((out_iff D.h D.S P).1 o) o' g hg
  refine ⟨shapiro_extend_mem_cocycles D.I D.h.cm.fd h1, fun P g hg => ?_, fun P hP o o' g hg => ?_, fun P hP g hg => ?_⟩
  · have mF : (g : G) ∈ Gal F := D.h.split P.1 (D.S.sub P.2) ⟨hg, g.2⟩
    funext b
    cases b
    · rw [Pi.sub_apply, bI_apply, pm_of_mem mF, hh_false_of_mem mF]
      exact (ex_in D.I x.1 g mF).trans (h2 ⟨P.1, D.S.sub P.2⟩ ⟨g, mF⟩ hg)
    · rw [Pi.sub_apply, bI_apply, pm_of_mem mF, hh_true_of_mem mF]
      refine (ex_tr D.I x.1 g mF).trans (triv_conj D.h.hom h1.1 (h2 (p P)) (γ P) _ ?_)
      rw [← hp P]
      exact dec_smul _ hg
  · have mF := D.h.cm.unr P hP ⟨hg, g.2⟩
    funext b
    exact U (max_smul hP _) (out_smul o (coset_rep_mem_gal D.I b)) (out_anti D.h.cm.le (out_smul o' (coset_rep_mem_gal D.I b))) _
      (hh_mem_inertia_smul D.I hg mF b)
  · have hPm := D.rq.1 P hP
    have mF := D.h.cm.unr P hPm ⟨hg, g.2⟩
    obtain ⟨t, ht⟩ := h4 P hP ⟨g, mF⟩ hg
    refine ⟨t, ?_⟩
    funext b
    cases b
    · exact (ex_in D.I x.1 g mF).trans ht
    · have o := (out_iff D.h D.S P).2 (D.q P hP).1
      refine (ex_tr D.I x.1 g mF).trans ?_
      refine (U (max_smul hPm s) (out_smul o D.I.sK) (out_conj D hP) _ (conj_mem_inertia_smul₁₂ _ hg)).trans ?_
      simp [e0]

lemma framed_cocycle_of_module_mem (D : Cx l F₀ F k M M' a a' B T T₀ Q s) (e : Ideal Zb → M) (m : M) :
    ph2 F₀ F s T₀ a m ∈ FramedCocycles F₀ (bI (Gal F) s a) T₀ Q (e0 e) := by
  have st := setup D.h D.S D.I D.cj
  have z : ∀ P : Ideal Zb, P.IsMaximal → Out F₀ T₀ P → ∀ g : Gal F₀, (g : G) ∈ Ine P →
      (ph2 F₀ F s T₀ a m).1 g = 0 := fun P hP o g hg => by
    change bI _ s a g _ - _ = 0
    rw [st.unr P hP o _ ⟨hg, g.2⟩]
    simp
  refine ⟨de_mem_Z1 D.I D.h.cm.fd D.h.hom D.h.sm _, fun P g _ => rfl, fun P hP o _ g hg => z P hP o g hg,
    fun P hP g hg => ⟨0, ?_⟩⟩
  rw [zero_smul]
  exact z P (D.rq.1 P hP) ((out_iff D.h D.S P).2 (D.q P hP).1) g hg

lemma framed_cocycle_maps_eq_zero_of_add_eq_zero (D : Cx l F₀ F k M M' a a' B T T₀ Q s) {p : T₀ → T} {γ : T₀ → Gal F}
    (hp : ∀ P : T₀, s • P.1 = (γ P : G) • (p P).1) (x : (Gal F → M) × (T → M)) (m : M)
    (h : ph1 D.I D.S.sub p γ a x + ph2 F₀ F s T₀ a m = 0) : x = 0 ∧ m = 0 := by
  have hA : ∀ (g : Gal F₀) b, ex k D.I x.1 g b + (bI (Gal F) s a g (Pi.single true m) - Pi.single true m : Bool → M) b = 0 :=
    fun g b => congrFun (congrFun (congrArg Prod.fst h) g) b
  have hB : ∀ (P : T₀) b, (ph1 D.I D.S.sub p γ a x).2 P b + (Pi.single true m : Bool → M) b = 0 :=
    fun P b => congrFun (congrFun (congrArg Prod.snd h) P) b
  have c0 : x.1 = 0 := by
    funext g
    have := hA ⟨g, D.I.le g.2⟩ false
    rw [ex_in D.I x.1 _ g.2, Pi.sub_apply, bI_apply, pm_of_mem g.2] at this
    simpa using this
  have m0 : m = 0 := by
    have := hA ⟨s, D.I.sK⟩ false
    rw [c0, Pi.sub_apply, bI_apply, pm_of_not_mem D.I.sH] at this
    simpa using this
  subst m0
  refine ⟨Prod.ext c0 ?_, rfl⟩
  funext P'
  obtain ⟨P₀, n, g, hg, e⟩ := D.S.cov P'.1 P'.2
  by_cases c : g ∈ Gal F
  · have : P₀ = P'.1 := D.h.reps.2 _ (D.S.sub n) _ P'.2 ⟨g, c, e⟩
    have b := hB ⟨P₀, n⟩ false
    simp only [Pi.single_zero, Pi.zero_apply, add_zero] at b
    exact (congrArg x.2 (Subtype.ext this.symm)).trans b
  · have mem : g * s⁻¹ ∈ Gal F := by
      simpa [hh, pm_of_not_mem c, rp] using D.I.hh_mem hg false
    have hs := hp ⟨P₀, n⟩
    have : (p ⟨P₀, n⟩).1 = P'.1 := D.h.reps.2 _ (p _).2 _ P'.2 ⟨g * s⁻¹ * γ ⟨P₀, n⟩, mul_mem mem (γ _).2, by
      rw [e, mul_smul, ← hs, mul_smul, inv_smul_smul]⟩
    have b := hB ⟨P₀, n⟩ true
    simp only [Pi.single_zero, Pi.zero_apply, add_zero] at b
    change a _ (x.2 _) - x.1 _ = 0 at b
    rw [c0, Pi.zero_apply, sub_zero, map_eq_zero_iff _ (a _).injective] at b
    exact (congrArg x.2 (Subtype.ext this.symm)).trans b

lemma shapiro_extend_mem_dual_selmer_cocycles (D : Cx l F₀ F k M M' a a' B T T₀ Q s) (e : Ideal Zb → M) {c} (hc : c ∈ DualSelmerCocycles₃ F a' T Q fun P => B (e P)) :
    ex k D.I c ∈ DualSelmerCocycles₃ F₀ (bI (Gal F) s a') T₀ Q fun P => bP B (e0 e P) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨shapiro_extend_mem_cocycles D.I D.h.cm.fd h1, fun P hP o g hg => ?_, fun P hP g hg => ?_⟩
  · funext b
    exact h2 _ (max_smul hP _) ((out_iff D.h D.S _).1 (out_smul o (coset_rep_mem_gal D.I b))) _
      (hh_mem_inertia_smul D.I hg (D.h.cm.unr P hP ⟨hg, g.2⟩) b)
  · have mF := (D.q P hP).2 (LocalLiftingRing.B.frob_loc D.h.cm.tr.1 (D.rq.1 P hP) hg)
    have := h3 P hP ⟨g, mF⟩ ((frob_iff D.h.cm D.I (D.rq.1 P hP) (D.q P hP).2 _).2 hg)
    simpa [induced_pairing_apply, e0, ex_in D.I c g mF] using this

lemma shapiro_restrict_mem_dual_selmer_cocycles (D : Cx l F₀ F k M M' a a' B T T₀ Q s) (e : Ideal Zb → M) {C}
    (hc : C ∈ DualSelmerCocycles₃ F₀ (bI (Gal F) s a') T₀ Q fun P => bP B (e0 e P)) : re k D.I C ∈ DualSelmerCocycles₃ F a' T Q fun P => B (e P) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨shapiro_restrict_mem_cocycles D.I h1, fun P hP o g hg => ?_, fun P hP g hg => ?_⟩
  · exact congrFun (h2 P hP ((out_iff D.h D.S P).2 o) ⟨g, D.I.le g.2⟩ hg) false
  · have := h3 P hP ⟨g, D.I.le g.2⟩ ((frob_iff D.h.cm D.I (D.rq.1 P hP) (D.q P hP).2 _).1 hg)
    change B (e P) (C ⟨g, D.I.le g.2⟩ false) = 0
    simpa [induced_pairing_apply, e0] using this

lemma re_inj (I : IndexTwoCosetRep (Gal F) (Gal F₀) s) {C : Gal F₀ → Bool → M'}
    (h1 : ∀ g h : Gal F₀, C (g * h) = C g + bI (Gal F) s a' g (C h)) (h0 : re k I C = 0)
    (hs : C ⟨s, I.sK⟩ false = 0) : C = 0 := by
  have z : ∀ g (m : g ∈ Gal F) hk, C ⟨g, hk⟩ false = 0 := fun g m hk => congrFun h0 ⟨g, m⟩
  have f : ∀ g : Gal F₀, C g false = 0 := fun g => by
    by_cases c : (g : G) ∈ Gal F
    · exact z _ c _
    · have mem : (g : G) * s⁻¹ ∈ Gal F := by
        simpa [hh, pm_of_not_mem c, rp] using I.hh_mem g.2 false
      have e : g = ⟨g * s⁻¹, I.le mem⟩ * ⟨s, I.sK⟩ := Subtype.ext (by simp)
      have := congrFun (h1 ⟨g * s⁻¹, I.le mem⟩ ⟨s, I.sK⟩) false
      rw [← e, Pi.add_apply, bI_apply, pm_of_mem mem, hs, z _ mem, map_zero, add_zero] at this
      exact this
  funext g b
  cases b
  · exact f g
  · have := congrFun (h1 ⟨s, I.sK⟩ g) false
    rw [f, Pi.add_apply, hs, bI_apply, pm_of_not_mem I.sH, zero_add] at this
    exact (map_eq_zero_iff _ (a' _).injective).1 this.symm
end DerivedPatching.GreenbergWilesShapiro
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Module GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.U
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.GreenbergWilesShapiro
variable {k M : Type} {s : G} [Field k] [AddCommGroup M] [Module k M]
lemma pow_bI {F : Fld} {a : G → M ≃ₗ[k] M} {g : G} (hg : g ∈ Gal F) (n : ℕ) (m : Bool → M) (x : Bool) :
    (bI (Gal F) s a g ^ n) m x = (a (hh (Gal F) s g x) ^ n) (m x) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, LinearEquiv.mul_apply, ih, LinearEquiv.mul_apply, bI_apply, pm_of_mem hg]
end DerivedPatching.GreenbergWilesShapiro

open DerivedPatching.GreenbergWilesShapiro in
theorem DerivedPatching.G.greenberg_wiles_cm_field : DerivedPatching.G.GWc := by
  intro l F₀ F k M M' _ _ _ _ _ a a' B T Q e h hQ hq hc he hn
  obtain ⟨s, cj, I⟩ := exists_conj_indexTwoCosetRep h.cm
  obtain ⟨T₀, S⟩ := exists_oneMemberOverEachPlace F₀ T
  have D : DerivedPatching.GreenbergWilesShapiro.Cx l F₀ F k M M' a a' B T T₀ Q s := ⟨h, S, I, cj, hQ, hq⟩
  have := h.fd
  have := h.fd'
  have mF : ∀ P ∈ Q, ∀ g ∈ loc F₀ P, g ∈ loc F P := fun P m g hg => ⟨hg.1, (hq P m).2 hg⟩
  obtain ⟨f1, f2, f3⟩ := PolarisedDeformation.GreenbergWilesCohomology.greenberg_wiles_inequality l F₀ k (Bool → M) (Bool → M') (bI (Gal F) s a) (bI (Gal F) s a') (bP B) T₀ Q
    (e0 e) (finrank k M) 0 (setup h S I cj) hQ (fun P m => (out_iff h S P).2 (hq P m).1)
    (fun P m g hg => hc P m (mF P m g hg))
    (fun P m g hg => by
      have m' := (mF P m g hg).2
      funext b
      rw [bI_apply, pm_of_mem m']
      cases b
      · rw [hh_false_of_mem m']
        exact he P m g (mF P m g hg)
      · exact map_zero _)
    (fun P m g hg => by
      have m' := mF P m g hg
      obtain ⟨n₁, a₁, b₁⟩ := hn P m 1 (one_mem _) g (by simpa using m')
      obtain ⟨n₂, a₂, b₂⟩ := hn P m s I.sK (s * g * s⁻¹) ⟨dec_smul _ m'.1, hh_true_of_mem m'.2 ▸ I.hh_mem hg.2 true⟩
      refine ⟨n₁ * n₂, fun d => (h.prime.dvd_mul.1 d).elim a₁ a₂, ?_⟩
      ext y b
      rw [pow_bI m'.2]
      cases b
      · rw [hh_false_of_mem m'.2, pow_mul, b₁, one_pow]
        rfl
      · rw [hh_true_of_mem m'.2, mul_comm n₁, pow_mul, b₂, one_pow]
        rfl)
    (fun c _ cc => rk_ge a (h.cm.cx c cc)) (Or.inl rfl)
  rw [span_framedCocycles] at f1 f3 ⊢
  rw [span_dualSelmerCocycles₂] at f2 f3
  rw [span_dualSelmerCocycles₂]
  have hp : ∀ P : T₀, ∃ P' : T, ∃ γ : Gal F, s • P.1 = (γ : G) • P'.1 := fun P => by
    have := h.inv P.1 (S.sub P.2) s I.sK
    simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨P', m, γ, hγ, e⟩ := this
    exact ⟨⟨P', m⟩, ⟨γ, hγ⟩, e⟩
  choose p γ hp using hp
  obtain ⟨c1, c2⟩ := fin_add (ZcS F a T Q e) (ZcS F₀ (bI (Gal F) s a) T₀ Q (e0 e)) (ph1 I S.sub p γ a)
    (ph2 F₀ F s T₀ a) (fun x hx => framed_cocycle_induced_mem D hp hx) (fun m => framed_cocycle_of_module_mem D e m)
    (fun x _ m z => framed_cocycle_maps_eq_zero_of_add_eq_zero D hp x m z)
  obtain ⟨d1, -⟩ := fin_add (U := PUnit) (ConstrainedCocycleSubmodule F a' T Q fun P => B (e P))
    (ConstrainedCocycleSubmodule F₀ (bI (Gal F) s a') T₀ Q fun P => bP B (e0 e P)) (ex k I) 0
    (fun c hc => shapiro_extend_mem_dual_selmer_cocycles D e hc) (fun _ => Submodule.zero_mem _)
    (fun c _ u z => ⟨by
      have := congrArg (re k I) z
      simpa [re_ex] using this, rfl⟩)
  have d2 := fin_le (ConstrainedCocycleSubmodule F₀ (bI (Gal F) s a') T₀ Q fun P => bP B (e0 e P)) (ConstrainedCocycleSubmodule F a' T Q fun P => B (e P))
    (re k I) (LinearMap.proj false ∘ₗ LinearMap.proj ⟨s, I.sK⟩) (fun C hC => shapiro_restrict_mem_dual_selmer_cocycles D e hC)
    (fun C hC z z' => re_inj I hC.1.1 z z')
  have := dim_eq h
  refine ⟨c1, d1, ?_⟩
  simp only [add_zero] at f3
  nlinarith
end
end

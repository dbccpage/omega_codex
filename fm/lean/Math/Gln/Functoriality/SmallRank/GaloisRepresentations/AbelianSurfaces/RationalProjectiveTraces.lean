import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.ProjectiveTraceFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.RationalProjectiveTraces
variable {l : ℕ} [Fact l.Prime]
lemma gb (g : G) : g ∈ Gal ⊥ := by
  rintro ⟨x, hx⟩
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q
lemma nrm {k : Fld} (hk : IsQuadraticExtensionFld ⊥ k) (s : G) {h : G} (hh : h ∈ Gal k) : s * h * s⁻¹ ∈ Gal k := by
  by_cases hs : s ∈ Gal k
  · exact mul_mem (mul_mem hs hh) (inv_mem hs)
  have a : s * h ∉ Gal k := fun c => hs (by simpa using mul_mem c (inv_mem hh))
  exact hk.two _ (gb _) _ (gb _) a (fun c => hs (by simpa using inv_mem c))
lemma hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)
lemma hom_pow {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {a : G} (ha : a ∈ H) (n : ℕ) :
    r (a ^ n) = r a ^ n := by
  induction n with
  | zero => simpa using hom_one h
  | succ n ih => rw [pow_succ, h _ (pow_mem ha n) _ ha, ih, pow_succ]
lemma hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {a : G} (ha : a ∈ H) : r a⁻¹ = (r a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h _ (inv_mem ha) _ ha, inv_mul_cancel, hom_one h])
lemma trace_induced_eq_add_conj {k : Fld} (hk : IsQuadraticExtensionFld ⊥ k) {c : G} (hc : c ∉ Gal k) {r : Rep 4 (Ql l)} {r' : Rep 2 (Ql l)} (hi : IsInd ⊥ k r' r)
    (ht : ∀ x ∈ Gal k, ∀ u ∈ Gal k, (r' (u⁻¹ * x * u)).val.trace = (r' x).val.trace) {h : G} (hh : h ∈ Gal k) :
    (r h).val.trace = (r' h).val.trace + (r' (c * h * c⁻¹)).val.trace := by
  obtain ⟨d, σ, -, h2, h3⟩ := hi
  obtain ⟨i0, a0, u0⟩ := h2 1 (gb _)
  obtain ⟨i1, a1, u1⟩ := h2 c⁻¹ (gb _)
  simp only [mul_one] at a0 u0
  have hci : c⁻¹ ∉ Gal k := fun e => hc (by simpa using inv_mem e)
  have ne : i0 ≠ i1 := by
    rintro rfl
    exact hc (by simpa using mul_mem (inv_mem a1) a0)
  have all : ∀ i, i = i0 ∨ i = i1 := fun i => by
    by_cases e : (σ i)⁻¹ ∈ Gal k
    · exact .inl (u0 i e)
    · exact .inr (u1 i (hk.two _ (gb _) _ (gb _) e hci))
  have uni : (Finset.univ : Finset (Fin d)) = {i0, i1} := by
    ext i
    simpa using all i
  have m : ∀ i, (σ i)⁻¹ * h * σ i ∈ Gal k := fun i => by simpa using nrm hk (σ i)⁻¹ hh
  rw [h3 h (gb _), uni, Finset.sum_pair ne, if_pos (m _), if_pos (m _), ht h hh _ (by simpa using inv_mem a0)]
  have e : (σ i1)⁻¹ * h * σ i1 = (c * σ i1)⁻¹ * (c * h * c⁻¹) * (c * σ i1) := by group
  rw [e, ht _ (nrm hk c hh) _ (by simpa using inv_mem a1)]
lemma two_roots {L : Type} [Field L] [IsAlgClosed L] (M : Matrix (Fin 2) (Fin 2) L) :
    ∃ a b : L, M.trace = a + b ∧ M.det = a * b ∧ ∀ n : ℕ, (M ^ n).trace = a ^ n + b ^ n := by
  have hM : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  have hc : Multiset.card M.charpoly.roots = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.1 hc
  refine ⟨a, b, ?_, ?_, fun n => ?_⟩
  · rw [Matrix.trace_eq_sum_roots_charpoly, e]; simp
  · rw [Matrix.det_eq_prod_roots_charpoly, e]; simp
  · rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C, e]
    simp
lemma eigenvalue_pow_eq_one_of_pow_eq_one {L : Type} [Field L] (M : Matrix (Fin 2) (Fin 2) L) {a : L} (h : a ^ 2 - M.trace * a + M.det = 0) {n : ℕ} (hn : M ^ n = 1) :
    a ^ n = 1 := by
  obtain ⟨v, hv, e⟩ := exists_vec M a (by rw [det_sub]; exact h)
  have p : ∀ k : ℕ, (M ^ k) *ᵥ v = a ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have := p n
  rw [hn, Matrix.one_mulVec] at this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have e2 := congrFun this j
  simp only [Pi.smul_apply, smul_eq_mul] at e2
  exact mul_right_cancel₀ hj (by rw [one_mul]; exact e2.symm)
lemma cp4 {k : Fld} {c : G} {r : Rep 4 (Ql l)} {r₀ r' : Rep 2 (Ql l)} {ψ : G → (Ql l)ˣ} (hk : IsQuadraticExtensionFld ⊥ k) (hr : IsHom (Gal ⊥) r)
    (ht : ∀ h ∈ Gal k, (r h).val.trace = (r' h).val.trace + (r' (c * h * c⁻¹)).val.trace)
    (hr' : ∀ g ∈ Gal k, (r' g).val = (ψ g : Ql l) • (r₀ g).val) (hψ : IsHom (Gal k) ψ) (hz : IsHom (Gal k) r₀)
    {h : G} (hh : h ∈ Gal k) {a b a' b' : Ql l} (a0 : a ≠ 0) (b0 : b ≠ 0) (a0' : a' ≠ 0) (b0' : b' ≠ 0)
    (hab : ∀ n : ℕ, ((r₀ h).val ^ n).trace = a ^ n + b ^ n)
    (hab' : ∀ n : ℕ, ((r₀ (c * h * c⁻¹)).val ^ n).trace = a' ^ n + b' ^ n) :
    (r h).val.charpoly = (X - C ((ψ h : Ql l) * a)) * (X - C ((ψ h : Ql l) * b)) * (X - C ((ψ (c * h * c⁻¹) : Ql l) * a')) *
      (X - C ((ψ (c * h * c⁻¹) : Ql l) * b')) := by
  have hh' := nrm hk c hh
  have key := (UnitarySimilitudeShimura.D.SchurDensity.charpoly_eq_prod_of_trace_pow (r h).val ((Matrix.isUnit_iff_isUnit_det _).mp (r h).isUnit).ne_zero
    ![(ψ h : Ql l) * a, (ψ h : Ql l) * b, (ψ (c * h * c⁻¹) : Ql l) * a', (ψ (c * h * c⁻¹) : Ql l) * b']
    (by
      intro i
      fin_cases i <;> simp [a0, b0, a0', b0']) 1 (fun n hn => by
      have e1 : (r h).val ^ n = (r (h ^ n)).val := by
        rw [hom_pow hr (gb h), Units.val_pow_eq_pow_val]
      have e2 : ∀ x ∈ Gal k, (r' (x ^ n)).val.trace = (ψ x : Ql l) ^ n * ((r₀ x).val ^ n).trace := fun x hx => by
        rw [hr' _ (pow_mem hx n), hom_pow hz hx, hom_pow hψ hx, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
          Matrix.trace_smul, smul_eq_mul]
      have e3 : c * h ^ n * c⁻¹ = (c * h * c⁻¹) ^ n := (conj_pow).symm
      rw [e1, ht _ (pow_mem hh n), e3, e2 _ hh, e2 _ hh', hab, hab', Fin.sum_univ_four]
      simp [mul_pow]
      ring)).2
  rw [key, Fin.prod_univ_four]
  simp
lemma isFrob_of_mem_gal {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} [P.IsMaximal] {φ : G} (h : IsFrob ⊥ P φ) (m : φ ∈ Gal k) :
    IsFrob k P φ ∧ normOfPlaceUnder k P = normOfPlaceUnder ⊥ P := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (k := ⊥) (k' := k) bot_le P
  have : f = 1 := by_contra fun c => one_ne_zero
    (WeilDeligneTheory.small_deg (r := 1) hf (by omega) (by simpa using WeilDeligneTheory.frob_iff.1 h) m)
  rw [this, pow_one] at hf
  have hf' : normOfPlaceUnder k P = normOfPlaceUnder ⊥ P := hf
  refine ⟨⟨m, fun x => ?_⟩, hf'⟩
  have e : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := hf'
  rw [e]
  exact h.2 x
end AbelianSurfaceModularity.RationalProjectiveTraces
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.RationalProjectiveTraces
variable {l : ℕ} [Fact l.Prime]
lemma r1v (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val = Matrix.diagonal fun _ => (χ g : Ql l) := rfl
lemma isHom_of_isHom_rankOne {H : Subgroup G} {ψ : G → (Ql l)ˣ} (h : IsHom H (WeilDeligneTheory.r1 ψ)) : IsHom H ψ := fun a ha b hb => Units.ext (by
  have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (h a ha b hb)
  simpa [r1v, Matrix.mul_apply] using this)
lemma continuousOn_of_continuousOn_rankOne {H : Set G} {ψ : G → (Ql l)ˣ} (h : ContinuousOn (fun g => (WeilDeligneTheory.r1 ψ g).val) H) : ContinuousOn (fun g => (ψ g : Ql l)) H := by
  have := (continuous_id.matrix_elem 0 0).comp_continuousOn h
  simpa [Function.comp_def, r1v] using this
lemma natCast_mem_smul_iff (c : G) (n : ℕ) (P : Ideal Zb) : (n : Zb) ∈ c • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : c⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb c⁻¹) n
  rw [this]
lemma eps_ne (x : G) : eps l x ≠ 0 := fun e => by
  have := GaloisComparison.eps_mul l x x⁻¹
  rw [mul_inv_cancel, GaloisComparison.eps_one, e, zero_mul] at this
  exact one_ne_zero this
lemma exF (hF : T.UnramifiedAtLFiniteOrder) (hW : T.CharacterTypesAndWeights) {k : Fld} [FiniteDimensional ℚ k] (hk : IsQuadraticExtensionFld ⊥ k) {c : G} (hC : IsComplexConjugation₄ c) {ψ : G → (Ql l)ˣ} {m : Ideal Zb → ℤ}
    (hψ : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 ψ)) (hT : HasInertiaType k ψ m) (hw : IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 ψ)) {g : G} (hg : g ∈ Gal k) {N : Fld} [FiniteDimensional ℚ N]
    (hN : Gal N ≤ Gal k) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) {M : ℕ} (hM : 0 < M) :
    ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ IsFrob ⊥ P φ ∧ g * φ⁻¹ ∈ Gal N ∧
      (ψ φ : Ql l) ^ M ≠ (ψ (c * φ * c⁻¹) : Ql l) ^ M := by
  by_contra hcon
  push Not at hcon
  have hh := isHom_of_isHom_rankOne hψ.hom
  have hcn := continuousOn_of_continuousOn_rankOne hψ.cont
  have hc1 : ContinuousOn (fun u => (ψ u : Ql l) ^ M) (Gal k) := hcn.pow M
  have hc2 : ContinuousOn (fun u => (ψ (c * u * c⁻¹) : Ql l) ^ M) (Gal k) :=
    (hcn.comp (by fun_prop : Continuous fun u : G => c * u * c⁻¹).continuousOn (fun u hu => nrm hk c hu)).pow M
  set D : Set G := {u | g * u ∈ Gal N} with hD
  have cm : Continuous fun u : G => g * u := by fun_prop
  have hDo : IsOpen D := (isOpen_Gal N).preimage cm
  have hDc : IsClosed D := (Subgroup.isClosed_of_isOpen (Gal N) (isOpen_Gal N)).preimage cm
  have hDk : D ⊆ Gal k := fun u hu => by simpa using mul_mem (inv_mem hg) (hN hu)
  set Z₀ : Set G := {u | u ∈ D → (ψ u : Ql l) ^ M = (ψ (c * u * c⁻¹) : Ql l) ^ M} with hZ
  have cl : IsClosed Z₀ := by
    have e : Z₀ = Dᶜ ∪ (D ∩ (fun u => (ψ u : Ql l) ^ M - (ψ (c * u * c⁻¹) : Ql l) ^ M) ⁻¹' {0}) := by
      ext u
      by_cases h : u ∈ D <;> simp [hZ, h, sub_eq_zero]
    rw [e]
    exact hDo.isClosed_compl.union (ContinuousOn.preimage_isClosed_of_isClosed ((hc1.sub hc2).mono hDk) hDc isClosed_singleton)
  have main := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := ⊥) B hB (Z := Subtype.val ⁻¹' Z₀)
    (cl.preimage continuous_subtype_val) (fun P hP hB' φ hφ => by
      intro hd
      have hφ' := hDk hd
      have hφk : (φ : G) ∈ Gal k := by simpa using inv_mem hφ'
      have h1 := hcon P φ hP hB' hφ hd
      have e : c * (φ : G)⁻¹ * c⁻¹ = (c * φ * c⁻¹)⁻¹ := by group
      show (ψ (φ : G)⁻¹ : Ql l) ^ M = (ψ (c * (φ : G)⁻¹ * c⁻¹) : Ql l) ^ M
      rw [e, hom_inv hh hφk, hom_inv hh (nrm hk c hφk), Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_pow, inv_pow, h1])
  have all : ∀ u ∈ D, (ψ u : Ql l) ^ M = (ψ (c * u * c⁻¹) : Ql l) ^ M := fun u hu => main ⟨u, gb u⟩ hu
  have eN : ∀ n ∈ Gal N, (ψ n : Ql l) ^ M = (ψ (c * n * c⁻¹) : Ql l) ^ M := fun n hn => by
    have e1 := all g⁻¹ (by simp [hD, one_mem])
    have e2 := all (g⁻¹ * n) (by simpa [hD] using hn)
    have e3 : c * (g⁻¹ * n) * c⁻¹ = (c * g⁻¹ * c⁻¹) * (c * n * c⁻¹) := by group
    rw [e3, hh _ (inv_mem hg) _ (hN hn), hh _ (nrm hk c (inv_mem hg)) _ (nrm hk c (hN hn)), Units.val_mul, Units.val_mul,
      mul_pow, mul_pow, e1] at e2
    exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) e2
  set χ : G → (Ql l)ˣ := fun u => (ψ u) ^ M * ((ψ (c * u * c⁻¹)) ^ M)⁻¹ with hχ
  have χv : ∀ u, (χ u : Ql l) = (ψ u : Ql l) ^ M * ((ψ (c * u * c⁻¹) : Ql l) ^ M)⁻¹ := fun u => by simp [hχ]
  obtain ⟨P, hP, hl⟩ := TotallyRealFunctoriality.V4.ex_P (Fact.out : l.Prime)
  have f := (hF l N χ inferInstance).2.1 0 (fun P => M * (m P - m (c • P))) (fun P' _ _ x hx => by
      rw [χv, eN x hx.2, mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))]
      simp) (fun P' hP' hl' x hx => by
      have a := hT P' hP' hl' x ⟨hx.1, hN hx.2⟩
      have hi : c * x * c⁻¹ ∈ Ine (c • P') := AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hx.1)
      have b := hT (c • P') (WeilDeligneTheory.max_smul c hP') ((natCast_mem_smul_iff c l P').2 hl') _ ⟨hi, nrm hk c (hN hx.2)⟩
      have e : eps l (c * x * c⁻¹) = eps l x := by
        rw [GaloisComparison.eps_mul, GaloisComparison.eps_mul, mul_comm (eps l c), mul_assoc, ← GaloisComparison.eps_mul, mul_inv_cancel, GaloisComparison.eps_one, mul_one]
      rw [χv, a, b, e]
      show _ = eps l x ^ ((M : ℤ) * (m P' - m (c • P')))
      rw [mul_sub, zpow_sub₀ (eps_ne x), mul_comm (M : ℤ), mul_comm (M : ℤ), zpow_mul, zpow_mul, zpow_natCast,
        zpow_natCast, div_eq_mul_inv]) P hP hl
  have wt := hW l k ψ m 1 inferInstance hψ hT hw c hC P hP hl
  simp only [Pi.zero_apply] at f
  have := (mul_eq_zero.1 f.symm).resolve_left (by exact_mod_cast hM.ne')
  push_cast at wt
  omega
end AbelianSurfaceModularity.RationalProjectiveTraces
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open RationalProjectiveTraces
theorem sol : T.RationalProjTraceSoluble := fun _ _ _ _ H hf ht => sol_aux H hf ht
theorem rational_projective_traces_of_weights (hF : T.UnramifiedAtLFiniteOrder) (hW : T.CharacterTypesAndWeights) : T.RationalProjectiveTraces₂ := by
  intro l _ k r r₀ r' ψ m hk hcm hr hz hψ hT hw hr' hind hint g hg
  have fd := hk.fd
  obtain ⟨F, hTF, -, hcF⟩ := hcm
  obtain ⟨⟨c, -, hC⟩, -⟩ := EllipticTateModule.InertPlaceTraceZero.exists_field_rootsOfUnity_sq_eq_one F hTF
  have hc := hcF c hC
  obtain ⟨hz1, N₀, fd₀, hz0⟩ := hz
  have fdN : FiniteDimensional ℚ (k ⊔ N₀ : Fld) := IntermediateField.finiteDimensional_sup _ _
  have hNk : Gal (k ⊔ N₀) ≤ Gal k := Gal_anti le_sup_left
  have hN0 : Gal (k ⊔ N₀) ≤ Gal N₀ := Gal_anti le_sup_right
  have fi : (Gal (k ⊔ N₀)).FiniteIndex := WeilDeligneTheory.gal_fi fdN
  set e := (Gal (k ⊔ N₀)).index.factorial with he
  have e0 : 0 < e := Nat.factorial_pos _
  have hpe : ∀ x : G, x ^ e ∈ Gal (k ⊔ N₀) := fun x => by
    obtain ⟨n, n0, n1, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero x
    obtain ⟨d, hd⟩ := Nat.dvd_factorial n0 n1
    rw [he, hd, pow_mul]
    exact pow_mem hn d
  have hre : ∀ x ∈ Gal k, (r₀ x).val ^ e = 1 := fun x hx => by
    rw [← Units.val_pow_eq_pow_val, ← hom_pow hz1 hx, hz0 _ ⟨pow_mem hx e, hN0 (hpe x)⟩]
    rfl
  set M := (32).factorial * e with hM
  have M0 : 0 < M := Nat.mul_pos (Nat.factorial_pos _) e0
  obtain ⟨B, hB⟩ := hint
  obtain ⟨B₁, hB₁⟩ := hw
  obtain ⟨P, φ, hP, off, fr, hn, hne⟩ := exF hF hW hk hC hψ hT ⟨B₁, hB₁⟩ hg hNk ((B ∪ B₁).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2) M0
  have oB : Off B P := fun p hp pp => off p (by simp [hp, pp])
  have oB₁ : Off B₁ P := fun p hp pp => off p (by simp [hp, pp])
  have oC : Off B₁ (c • P) := fun p hp pp h => oB₁ p hp pp ((natCast_mem_smul_iff c p P).1 h)
  have hφk : φ ∈ Gal k := by simpa using inv_mem (mul_mem (inv_mem hg) (hNk hn))
  have hh := isHom_of_isHom_rankOne hψ.hom
  have hφ' := nrm hk c hφk
  have fr' := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (gb c) fr
  have hP' : (c • P).IsMaximal := WeilDeligneTheory.max_smul c hP
  have : P.IsMaximal := hP
  obtain ⟨Fk, q1⟩ := isFrob_of_mem_gal fr hφk
  obtain ⟨Fk', q2⟩ := isFrob_of_mem_gal fr' hφ'
  have q3 : normOfPlaceUnder ⊥ (c • P) = normOfPlaceUnder ⊥ P := by
    show Nat.card (𝓞 (⊥ : Fld) ⧸ (c • P).under (𝓞 (⊥ : Fld))) = _
    rw [EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (gb c)]
    rfl
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have n1 : ∀ (Q : Ideal Zb) (x : G), Q.IsMaximal → Off B₁ Q → IsFrob k Q x → ‖ι (ψ x)‖ ^ 2 = normOfPlaceUnder k Q := fun Q x a b c' => by
    have := hB₁ Q a b x c' (ψ x) (by
      have e1 : (WeilDeligneTheory.r1 ψ x).val.charpoly = X - C (ψ x : Ql l) := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, r1v]; simp
      rw [e1, roots_X_sub_C]; simp) ι
    rw [this, pow_one, Real.sq_sqrt (Nat.cast_nonneg _)]
  set α : Ql l := ↑(ψ φ) with hα
  set α' : Ql l := ↑(ψ (c * φ * c⁻¹)) with hα'
  have na := n1 P φ hP oB₁ Fk
  have na' := n1 _ _ hP' oC Fk'
  rw [q1] at na
  rw [q2, q3] at na'
  obtain ⟨a, b, ta, da, pa⟩ := two_roots (r₀ φ).val
  obtain ⟨a', b', ta', da', pa'⟩ := two_roots (r₀ (c * φ * c⁻¹)).val
  have ae : a ^ e = 1 := eigenvalue_pow_eq_one_of_pow_eq_one _ (by rw [ta, da]; ring) (hre _ hφk)
  have be : b ^ e = 1 := eigenvalue_pow_eq_one_of_pow_eq_one _ (by rw [ta, da]; ring) (hre _ hφk)
  have ae' : a' ^ e = 1 := eigenvalue_pow_eq_one_of_pow_eq_one _ (by rw [ta', da']; ring) (hre _ hφ')
  have be' : b' ^ e = 1 := eigenvalue_pow_eq_one_of_pow_eq_one _ (by rw [ta', da']; ring) (hre _ hφ')
  have nz : ∀ {z : Ql l}, z ^ e = 1 → z ≠ 0 := fun {z} h c' => by
    rw [c', zero_pow e0.ne'] at h
    exact zero_ne_one h
  have nu : ∀ {z : Ql l}, z ^ e = 1 → ‖ι z‖ = 1 := fun {z} h =>
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) e0.ne'
  have cls : ∀ x ∈ Gal k, ∀ u ∈ Gal k, (r' (u⁻¹ * x * u)).val.trace = (r' x).val.trace := fun x hx u hu => by
    have hm : u⁻¹ * x ∈ Gal k := mul_mem (inv_mem hu) hx
    rw [hr' _ (mul_mem hm hu), hr' _ hx, Matrix.trace_smul, Matrix.trace_smul, hh _ hm _ hu, hh _ (inv_mem hu) _ hx,
      hz1 _ hm _ hu, hz1 _ (inv_mem hu) _ hx, hom_inv hh hu, hom_inv hz1 hu]
    have e1 : (ψ u)⁻¹ * ψ x * ψ u = ψ x := by rw [mul_comm (ψ u)⁻¹, inv_mul_cancel_right]
    have e2 : ((r₀ u)⁻¹ * r₀ x * r₀ u).val.trace = (r₀ x).val.trace := by
      simpa using Matrix.trace_units_conj' (r₀ u) (r₀ x).val
    rw [e1, e2]
  have cp := cp4 (a := a) (b := b) (a' := a') (b' := b') hk hr.hom (fun h hh' => trace_induced_eq_add_conj hk hc hind cls hh') hr' hh hz1 hφk (nz ae) (nz be)
    (nz ae') (nz be') pa pa'
  obtain ⟨f, hf⟩ := hB P hP oB φ fr
  rw [hf] at cp
  replace cp : f.map (Int.castRingHom (Ql l)) = (X - C (α * a)) * (X - C (α * b)) * (X - C (α' * a')) * (X - C (α' * b')) := cp
  have nn : ∀ z, (z = α * a ∨ z = α * b ∨ z = α' * a' ∨ z = α' * b') → ‖ι z‖ ^ 2 = normOfPlaceUnder ⊥ P := by
    have nm : ∀ {w z : Ql l}, ‖ι w‖ ^ 2 = (normOfPlaceUnder ⊥ P : ℝ) → z ^ e = 1 → ‖ι (w * z)‖ ^ 2 = (normOfPlaceUnder ⊥ P : ℝ) := fun hw hz => by
      rw [map_mul, norm_mul, mul_pow, hw, nu hz, one_pow, mul_one]
    rintro z (rfl | rfl | rfl | rfl)
    exacts [nm na ae, nm na be, nm na' ae', nm na' be']
  have q0 : 0 < normOfPlaceUnder ⊥ P := by
    have h0 : ‖ι α‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ((map_ne_zero ι).2 (Units.ne_zero _)))
    rw [na] at h0
    exact Nat.pos_of_ne_zero (by exact_mod_cast h0)
  have rfq : ∀ z, (z = α * a ∨ z = α * b ∨ z = α' * a' ∨ z = α' * b') → aeval z (f.map (Int.castRingHom ℚ)) = 0 := fun z hz => by
    rw [aeval_def, eval₂_map, show (algebraMap ℚ (Ql l)).comp (Int.castRingHom ℚ) = Int.castRingHom _ from Subsingleton.elim _ _,
      eval₂_eq_eval_map, cp]
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  have dg : (f.map (Int.castRingHom ℚ)).natDegree = 4 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), ← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom (Ql l))) f, ← hf,
      Matrix.charpoly_natDegree_eq_dim]
    simp
  have h3 : ¬ EqUpToRootOfUnity (α * a) (α' * a') := by
    rintro ⟨n, n0, hx⟩
    have x0 : α' * a' ≠ 0 := mul_ne_zero (Units.ne_zero _) (nz ae')
    have b1 := bound (x := α * a) (y := α' * a') (f := f.map (Int.castRingHom ℚ)) (fun c' => by rw [c'] at dg; simp at dg) dg.le
      (rfq _ (by simp)) (rfq _ (by simp)) n0 (by rw [div_pow, hx, div_self (pow_ne_zero _ x0)])
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ x0)] at b1
    apply hne
    have b2 := congrArg (· ^ e) b1
    simp only [← pow_mul, mul_pow] at b2
    have aM : ∀ {z : Ql l}, z ^ e = 1 → z ^ M = 1 := fun {z} h => by rw [hM, mul_comm, pow_mul, h, one_pow]
    rw [← hM, aM ae, aM ae', mul_one, mul_one] at b2
    exact b2
  obtain ⟨t, ht⟩ := rat_T ι f cp q0 nn ⟨e, e0, by rw [mul_pow, mul_pow, ae, be]⟩ ⟨e, e0, by rw [mul_pow, mul_pow, ae', be']⟩ h3
  have hgφ : r₀ g = r₀ φ := by
    have e1 : g = (g * φ⁻¹) * φ := by group
    have e2 := hz0 (g * φ⁻¹) ⟨hNk hn, hN0 hn⟩
    rw [e1, hz1 _ (hNk hn) _ hφk, e2, one_mul]
  refine ⟨t, ?_⟩
  rw [hgφ, ta, da]
  have a0 : α ^ 2 ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  exact mul_left_cancel₀ a0 (by linear_combination ht)
end AbelianSurfaceModularity
end
end

import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.SplitComponentUnique
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CuspidalIsomorphismTransfer
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def formStabilizerAtPlace (v : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := {x | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    have := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm

def eigenvectorSubgroupAtPlace (v : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) (h0 : φ ≠ 0) : Subgroup (GL (Fin n) (v.adicCompletion k)) where
  carrier := {x | ∃ c : ℂ, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * φ g}
  one_mem' := ⟨1, fun g => by simp⟩
  mul_mem' := fun {a b} ha hb => by
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, fun g => by rw [map_mul, ← mul_assoc, hd, hc]; ring⟩
  inv_mem' := fun {a} ha => by
    obtain ⟨c, hc⟩ := ha
    have key : ∀ g, φ g = c * φ (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹) := fun g => by
      have := hc (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    have hc0 : c ≠ 0 := by
      intro e; apply h0; funext g
      rw [key g, e, zero_mul]; rfl
    refine ⟨c⁻¹, fun g => ?_⟩
    rw [key g, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

def chiOf (v : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) (x : GL (Fin n) (v.adicCompletion k)) : ℂ :=
  if h : ∃ c : ℂ, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * φ g then Classical.choose h else 0

theorem chiOf_spec {v : RamanujanSelberg.Pl k} {φ : RamanujanSelberg.G k n → ℂ} {x : GL (Fin n) (v.adicCompletion k)}
    (h : ∃ c : ℂ, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * φ g) : ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = chiOf v φ x * φ g := by
  unfold chiOf; rw [dif_pos h]; exact Classical.choose_spec h

def PrincipalCongruenceSet₄ (v : RamanujanSelberg.Pl k) (c : v.adicCompletion k) : Set (GL (Fin n) (v.adicCompletion k)) :=
  {g | ∃ X : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k), g.val = 1 + c • X.map (fun y => (y : v.adicCompletion k))}

theorem congruenceNhd_eq_iInter (v : RamanujanSelberg.Pl k) {c : v.adicCompletion k} (hc : c ≠ 0) :
    (PrincipalCongruenceSet₄ v c : Set (GL (Fin n) (v.adicCompletion k))) =
      ⋂ i : Fin n, ⋂ j : Fin n, {g | (g.val - 1) i j * c⁻¹ ∈ v.adicCompletionIntegers k} := by
  ext g
  simp only [PrincipalCongruenceSet₄, Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨X, hX⟩ i j
    rw [hX]
    simp only [add_sub_cancel_left, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact (X i j).2
  · intro h
    refine ⟨fun i j => ⟨_, h i j⟩, Matrix.ext fun i j => ?_⟩
    show g.val i j = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) i j + c * ((g.val - 1) i j * c⁻¹)
    rw [mul_comm ((g.val - 1) i j), ← mul_assoc, mul_inv_cancel₀ hc, one_mul, Matrix.sub_apply]
    ring

theorem isOpen_Sm (v : RamanujanSelberg.Pl k) {c : v.adicCompletion k} (hc : c ≠ 0) :
    IsOpen (PrincipalCongruenceSet₄ v c : Set (GL (Fin n) (v.adicCompletion k))) := by
  rw [congruenceNhd_eq_iInter v hc]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine (AutomorphicRepresentationsGL.int_open v).preimage ?_
  have h1 : Continuous fun g : GL (Fin n) (v.adicCompletion k) => g.val i j :=
    Continuous.matrix_elem Units.continuous_val i j
  exact ((h1.sub continuous_const).mul continuous_const)

theorem one_mem_congruenceNhd (v : RamanujanSelberg.Pl k) (c : v.adicCompletion k) : (1 : GL (Fin n) (v.adicCompletion k)) ∈ PrincipalCongruenceSet₄ v c :=
  ⟨0, by simp⟩
theorem norm_int {v : RamanujanSelberg.Pl k} (y : v.adicCompletionIntegers k) : ‖(y : v.adicCompletion k)‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff).2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 y.2)

theorem unif_pow_lt {v : RamanujanSelberg.Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) {m : ℕ} (hm : 1 ≤ m) :
    Valued.v (ϖ.val ^ m) < 1 := by
  rw [map_pow, hϖ]
  refine pow_lt_one₀ zero_le ?_ (by omega)
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem mem_integralGL_of_mem_Sm {v : RamanujanSelberg.Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) {m : ℕ} (hm : 1 ≤ m)
    {g : GL (Fin n) (v.adicCompletion k)} (hg : g ∈ PrincipalCongruenceSet₄ v (ϖ.val ^ m)) : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  obtain ⟨X, hX⟩ := hg
  have hv := unif_pow_lt hϖ hm
  let c : v.adicCompletionIntegers k := ⟨ϖ.val ^ m, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv.le⟩
  let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k) := 1 + c • X
  have hM : g.val = M.map (fun y => (y : v.adicCompletion k)) := by
    rw [hX]
    refine Matrix.ext fun i j => ?_
    simp [M, c, Matrix.one_apply]
    split_ifs <;> simp
  have hcu : ¬ IsUnit c := by
    rintro ⟨u, hu⟩
    have h1 : ((u * u⁻¹ : (v.adicCompletionIntegers k)ˣ) : v.adicCompletionIntegers k) = 1 := by simp
    have h2 := congrArg (fun z : v.adicCompletionIntegers k => Valued.v (z : v.adicCompletion k)) h1
    simp only [Units.val_mul, hu, MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h2
    have h3 : Valued.v ((↑u⁻¹ : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (↑u⁻¹ : v.adicCompletionIntegers k).2
    have h4 : Valued.v ((c : v.adicCompletionIntegers k) : v.adicCompletion k) < 1 := hv
    have := mul_lt_one_of_lt_of_le h4 h3
    rw [h2] at this
    exact lt_irrefl _ this
  have hres : IsLocalRing.residue _ c = 0 := (IsLocalRing.residue_eq_zero_iff c).2 hcu
  have hdet : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    have : (IsLocalRing.residue (v.adicCompletionIntegers k)).mapMatrix M = 1 := by
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_add, map_mul, hres, zero_mul, add_zero, Matrix.one_apply]
      split_ifs <;> simp
    rw [this, Matrix.det_one]; exact one_ne_zero
  have hint : ∀ N : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers k),
      SymplecticTransfer.IsIntegralMatrix₃ v (N.map (fun y => (y : v.adicCompletion k))) := fun N i j => norm_int (N i j)
  apply Subgroup.subset_closure
  refine ⟨hM ▸ hint M, ?_⟩
  have hinv : ((g⁻¹ : GL (Fin n) (v.adicCompletion k)) : Matrix (Fin n) (Fin n) (v.adicCompletion k)) =
      (M⁻¹).map (fun y => (y : v.adicCompletion k)) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hM]
    have e1 : (M.map (fun y => (y : v.adicCompletion k))) * (M⁻¹.map (fun y => (y : v.adicCompletion k))) =
        (M * M⁻¹).map (fun y => (y : v.adicCompletion k)) := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply]
    rw [e1, Matrix.mul_nonsing_inv M hdet]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hinv]; exact hint _
theorem chiOf_eq {v : RamanujanSelberg.Pl k} {ψ : RamanujanSelberg.G k n → ℂ} (h0 : ψ ≠ 0) {x : GL (Fin n) (v.adicCompletion k)} {c : ℂ}
    (hc : ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * ψ g) : chiOf v ψ x = c := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have e := chiOf_spec ⟨c, hc⟩ g
  rw [hc g] at e
  exact (mul_right_cancel₀ hg e).symm

theorem span_eig (hSp : ArtinGalois.GL.SmoothEigenvectorAmongTranslates) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ} (hn : 0 < n)
    {φ ψ : RamanujanSelberg.G k n → ℂ} {v : RamanujanSelberg.Pl k} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ)
    (ho : IsOpen {x | ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = φ g}) (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (h0 : ψ ≠ 0)
    (hoψ : IsOpen {x | ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = ψ g}) (S : Set (GL (Fin n) (v.adicCompletion k)))
    (hSo : IsOpen S) (h1 : 1 ∈ S) (hSK : S ⊆ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (hSe : ∀ x ∈ S, ∃ c : ℂ, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * ψ g) :
    ∃ φ', ArtinGalois.FieldTowers.InSpan φ φ' ∧ φ' ≠ 0 ∧ ∀ x ∈ S, ∀ c : ℂ, (∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * ψ g) →
      ∀ g, φ' (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * φ' g := by
  let H := Subgroup.closure S
  have hHo : IsOpen (H : Set (GL (Fin n) (v.adicCompletion k))) :=
    Subgroup.isOpen_of_mem_nhds H (g := 1) (Filter.mem_of_superset (hSo.mem_nhds h1) Subgroup.subset_closure)
  have hHK : H ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (Subgroup.closure_le _).2 hSK
  have hHc : IsCompact (H : Set (GL (Fin n) (v.adicCompletion k))) :=
    IsCompact.of_isClosed_subset SymplecticTransfer.integralGLSubgroup_compact (Subgroup.isClosed_of_isOpen H hHo) hHK
  have hHe : H ≤ eigenvectorSubgroupAtPlace v ψ h0 := (Subgroup.closure_le _).2 hSe
  obtain ⟨φ', hin, h0', hφ'⟩ := hSp k n φ ψ v H (chiOf v ψ) hn hc hs ho hHo hHc hψ h0 hoψ
    (fun h hh g => chiOf_spec (hHe hh) g)
  refine ⟨φ', hin, h0', fun x hx c hcx g => ?_⟩
  rw [← chiOf_eq h0 hcx]
  exact hφ' x (Subgroup.subset_closure hx) g
theorem loc_vec {φ : RamanujanSelberg.G k n → ℂ} {v : RamanujanSelberg.Pl k} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) {a : σ.V}
    (ha : a ≠ 0) : ∃ ψ, ψ ∈ ArtinGalois.Aut.SatakeSpan φ ∧ ψ ≠ 0 ∧ IsOpen {x | ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = ψ g} ∧
      ∀ (x : (LocalCorrespondence.lf v).G n) (c : ℂ), σ.π x a = c • a → ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v x) = c * ψ g := by
  obtain ⟨hsph, T, T0, hT, hTc⟩ := h
  have hTa : T a ≠ 0 := by
    intro e
    rcases (irred_of σ.π σ.irr).2 (LinearMap.ker T) (fun g y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        funext x; rw [hT, hy]; rfl) with h | h
    · exact ha ((LinearMap.ker_eq_bot'.1 h) a e)
    · exact T0 (LinearMap.ker_eq_top.1 h)
  refine ⟨T a, Submodule.subset_span ⟨hsph, (hTc a hTa).1, (hTc a hTa).2⟩, hTa, ?_, fun x c hx g => ?_⟩
  · let St : Subgroup (GL (Fin n) (v.adicCompletion k)) :=
      { carrier := {g | σ.π g a = a}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_setOf_eq] at *
          rw [map_mul, Module.End.mul_apply, hy, hx]
        inv_mem' := fun {x} hx => by
          simp only [Set.mem_setOf_eq] at *
          conv_lhs => rw [← hx]
          rw [← Module.End.mul_apply, ← map_mul]; simp }
    exact Subgroup.isOpen_mono (H₁ := St) (H₂ := formStabilizerAtPlace v (T a)) (fun x hx g => by
      rw [← hT]; exact congrFun (congrArg T hx) g) (σ.smooth a)
  · rw [← hT, hx, map_smul]; rfl
theorem ell_of (hSp : ArtinGalois.GL.SmoothEigenvectorAmongTranslates) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) {v : RamanujanSelberg.Pl k}
    (hs : ArtinGalois.Aut.Sph f.φ) (ho : IsOpen {x | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v x) = f.φ g}) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n}
    (hL : ArtinGalois.Aut.Loc v f.φ σ) {e : ℕ} (he : 2 ≤ e) {ϖ : (LocalCorrespondence.lf v).Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf v)) ℂ}
    {β : Matrix (Fin f.n) (Fin f.n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf v))} (hϖ : RamanujanSelberg.Unif v ϖ) (hψ₀ : ψ₀ ≠ 1)
    (hβ : Irreducible β.charpoly) {a : σ.V} (ha : a ≠ 0) (hv : ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a) :
    ArtinGalois.FieldTowers.Elliptic e v f := by
  obtain ⟨ψ, hψ, h0, hoψ, heig⟩ := loc_vec hL ha
  have hc0 : (ϖ.val ^ (e - 1) : v.adicCompletion k) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  obtain ⟨φ', hin, h0', hφ'⟩ := span_eig hSp f.pos f.cusp hs ho hψ h0 hoψ (PrincipalCongruenceSet₄ v (ϖ.val ^ (e - 1)))
    (isOpen_Sm v hc0) (one_mem_congruenceNhd v _) (fun x hx => mem_integralGL_of_mem_Sm hϖ (by omega) hx) (fun x hx => by
      obtain ⟨X, hX⟩ := hx
      exact ⟨_, heig x _ (hv X x hX)⟩)
  refine ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ₀, hβ, hin, h0', fun X g hg h => ?_⟩
  exact hφ' g ⟨X, hg⟩ _ (heig g _ (hv X g hg)) h
theorem ex_of_finrank {V : Type} [AddCommGroup V] [Module ℂ V] {s : Set V}
    (h : Module.finrank ℂ (Submodule.span ℂ s) ≠ 0) : ∃ a ∈ s, a ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [(Submodule.span_eq_bot).2 hc]
  exact finrank_bot ℂ V

theorem multiplicity_eq_of_repIso {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : AdelicSymplecticBasics.Pl k} (m : ℕ) (θ : AutomorphicComparison.GLv (Fin N) w → ℂ)
    {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') :
    @ArtinGalois.UnitaryFormCount.mlt k _ N w m θ ρ = @ArtinGalois.UnitaryFormCount.mlt k _ N w m θ ρ' := by
  obtain ⟨e, he⟩ := h
  unfold ArtinGalois.UnitaryFormCount.mlt
  have hs : Submodule.span ℂ {y | ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, ρ'.π g y = θ g • y} =
      (Submodule.span ℂ {y | ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m, ρ.π g y = θ g • y}).map e.toLinearMap := by
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hy
      refine ⟨e.symm y, fun g hg => ?_, by simp⟩
      apply e.injective
      rw [he, LinearEquiv.apply_symm_apply, hy g hg, map_smul, LinearEquiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩ g hg
      show ρ'.π g (e x) = θ g • e x
      rw [← he, hx g hg, map_smul]
  rw [hs, LinearEquiv.finrank_map_eq]
end ArtinGaloisProofs.CuspidalIsomorphismTransfer

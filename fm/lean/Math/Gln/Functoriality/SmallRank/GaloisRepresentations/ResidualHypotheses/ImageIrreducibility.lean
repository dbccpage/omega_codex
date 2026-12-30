import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.PerfectQuotients
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.BigImagePersistence
noncomputable section
namespace ModularityOverCMFields.ResidualImageIrreducibility
variable {l : ℕ} [Fact l.Prime]

theorem zmodToResidueField_eq (a : ZMod l) : zk l a = zmodCastToCharField l a := by
  simp [zk, zmodCastToCharField, ZMod.natCast_val]

theorem psi_map (A : GL (Fin 2) (ZMod l)) : (psi l A).val = (dl A).val.map (zk l) := by
  ext i j
  rw [Matrix.map_apply, zmodToResidueField_eq]; rfl

theorem jz_units_inv (u : (ZMod l)ˣ) : zmodCastToCharField l (u : ZMod l)⁻¹ = (((Units.map (zmodCastToCharField l).toMonoidHom u)⁻¹ : (kl l)ˣ) : kl l) := by
  rw [Units.val_inv_eq_inv_val, map_inv₀]; rfl

theorem dual_dual_GL_zmod (A : GL (Fin 2) (ZMod l)) : dl (dl A) = A := by
  apply Units.ext
  have : (dl A)⁻¹.val = A.valᵀ := rfl
  show (((dl A)⁻¹).val)ᵀ = A.val
  rw [this, Matrix.transpose_transpose]

theorem det_dual_eq_one₂ (A : GL (Fin 2) (ZMod l)) (h : A.val.det = 1) : (dl A).val.det = 1 := by
  have h1 : (dl A).val.det * A.val.det = 1 := by
    have : (dl A)⁻¹.val = A.valᵀ := rfl
    rw [← Matrix.det_transpose A.val, ← this, ← Matrix.det_mul, ← Units.val_mul]; simp
  rwa [h, mul_one] at h1

theorem residualImage_of_full {F : Fld} {ρ : Rep 2 ℤ_[l]} (fu : Full F ρ) : ImA F (AutomorphyLiftingStatement.red (du ρ)) := by
  refine ⟨1, fun g _ => ⟨(dl (md ρ g)).val, ?_⟩, fun s hs => ?_⟩
  · rw [reduction_dualRep_eq, one_mul, inv_one, mul_one, psi_map]
  · have d : s.det ≠ 0 := by rw [hs]; exact one_ne_zero
    let S : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero s d
    obtain ⟨g, hg, e⟩ := fu (dl S) (det_dual_eq_one₂ S hs)
    refine ⟨g, hg, ?_⟩
    rw [reduction_dualRep_eq, e, one_mul, inv_one, mul_one, psi_map, dual_dual_GL_zmod]; rfl

theorem residualImage_of_monomial {F M : Fld} {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l]ˣ} (hQ : IsQuadraticExtensionFld F M) (hom : IsHom (Gal F) ρ)
    (nr : ∀ s ∈ Gal (PolarisedDeformation.kp F), ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M) (spl : SplC l M) (cm : IsCMTypeCharacter F M θ)
    (mon : Mon F M (fun g => um l (θ g)) (md ρ)) : ImB F (AutomorphyLiftingStatement.red (du ρ)) := by
  obtain ⟨X, s, sF, sM, hX⟩ := mon
  have hp : l.Prime := Fact.out
  have hm := isHom_modReduction₂ hom
  have hMF : ∀ {g}, g ∈ Gal M → g ∈ Gal F := fun hg => Gal_anti hQ.le hg
  have iM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal M := fun P hP lP g hg =>
    spl P hP lP (Ideal.inertia_le_stabilizer P hg)
  obtain ⟨P, hP, lP⟩ := exists_over hp
  have cor : ∃ t ∈ Gal F, t ∉ Gal M ∧ modCyclotomicCharacter l t = 1 := by
    obtain ⟨s₀, s₀F, s₀M⟩ := hQ.ne
    obtain ⟨u, hu⟩ := unitsToZMod_surjective (modCyclotomicCharacter l s₀)⁻¹
    obtain ⟨i, iI, iu⟩ := ine.2.1 l P hP lP u
    refine ⟨s₀ * i, mul_mem s₀F (hMF (iM P hP lP iI)), fun h => s₀M ?_, ?_⟩
    · have := mul_mem h (inv_mem (iM P hP lP iI)); simpa using this
    · rw [map_mul, ← um_ez_eq_modCyclotomicCharacter i, iu, hu]; simp
  obtain ⟨t, tF, tM, te⟩ := cor
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have oa : orderOf a = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  obtain ⟨u, hu⟩ := unitsToZMod_surjective a
  obtain ⟨h, hI, hu'⟩ := ine.2.1 l P hP lP u
  have eh : modCyclotomicCharacter l h = a := by rw [← um_ez_eq_modCyclotomicCharacter, hu', hu]
  have h'I : t * h⁻¹ * t⁻¹ ∈ Ine (t • P) := conj_mem_inertia_smul₉ t (inv_mem hI)
  have h'M := iM _ (max_smul hP t) (nat_smul lP t) h'I
  have hM := iM P hP lP hI
  have nr' := cm.nrm t tF tM h⁻¹ (inv_mem hM)
  have e1 : orderOf (um l (θ (h * (t * h⁻¹ * t⁻¹)))) = l - 1 := by
    rw [cm.cz.1 _ hM _ h'M]
    rcases cm.ell P hP lP with e | e
    · rw [e h⁻¹ (inv_mem hI)] at nr'
      have t1 : θ (t * h⁻¹ * t⁻¹) = 1 := by simpa using nr'
      rw [t1, mul_one, e h hI, um_ez_eq_modCyclotomicCharacter, eh, oa]
    · rw [e h⁻¹ (inv_mem hI), one_mul] at nr'
      rw [nr', e h hI, one_mul, um_ez_eq_modCyclotomicCharacter, map_inv, eh, orderOf_inv, oa]
  have hX' : ∀ g ∈ Gal F, (g ∈ Gal M → (X * md ρ g * X⁻¹).val =
      !![(um l (θ g) : ZMod l), 0; 0, (um l (θ (s * g * s⁻¹)) : ZMod l)]) ∧
      (g ∉ Gal M → (X * md ρ g * X⁻¹).val 0 0 = 0 ∧ (X * md ρ g * X⁻¹).val 1 1 = 0) := hX
  refine ⟨M, fun g => (Units.map (zmodCastToCharField l).toMonoidHom (um l (θ g)))⁻¹, hQ, nr,
    ⟨psi l X, s, sF, sM, fun g gF => ?_⟩, ⟨t, ⟨tF, mem_cyc.2 te⟩, tM⟩, h * (t * h⁻¹ * t⁻¹),
    ⟨mul_mem hM h'M, mem_cyc.2 (by simp [map_mul, te])⟩, ?_⟩
  · have Yc : psi l X * AutomorphyLiftingStatement.red (du ρ) g * (psi l X)⁻¹ = psi l (X * md ρ g * X⁻¹) := by
      simp only [reduction_dualRep_eq, map_mul, map_inv]
    rw [Yc]
    refine ⟨fun gM => ?_, fun gM => psi_anti _ ((hX' g gF).2 gM).1 ((hX' g gF).2 gM).2⟩
    rw [psi_diag _ ((hX' g gF).1 gM), jz_units_inv, jz_units_inv]
  · rw [orderOf_inv, orderOf_injective _ (Units.map_injective (zmodCastToCharField l).injective), e1]
    have := hp.pos
    omega

theorem imIrr_of {F : Fld} {ρb : Rep 2 (kl l)} (h5 : 5 < l)
    (det : ∀ g ∈ Gal F ⊓ Gal (cyc l), (ρb g).val.det = 1) (img : ImA F ρb ∨ ImB F ρb) :
    Irr (Gal F ⊓ Gal (cyc l)) ρb := by
  intro V hV
  rcases img with ⟨X, -, hA⟩ | ⟨M, θ, hQ, -, ⟨X, s, -, -, hX⟩, ⟨t, tT, tM⟩, g, gT, og⟩
  · have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n n0 nl h => by
      have := (ZMod.natCast_eq_zero_iff n l).1 h
      exact absurd (Nat.le_of_dvd n0 this) (by omega)
    have two0 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
    have three : (3 : ZMod l) ≠ 0 := by exact_mod_cast nz 3 (by omega) (by omega)
    obtain ⟨g₁, h₁, e₁⟩ := hA !![2, 0; 0, 2⁻¹] (by simp [Matrix.det_fin_two_of, two0])
    obtain ⟨g₂, h₂, e₂⟩ := hA !![0, 1; -1, 0] (by simp [Matrix.det_fin_two_of])
    refine eq_bot_or_top_of_conj_diagonal_antidiagonal_stable (ρb g₁) (ρb g₂) X (zmodCastToCharField l 2) (zmodCastToCharField l 2⁻¹) V (fun e => three ?_) ?_ ?_ ?_ (hV _ h₁) (hV _ h₂)
    · have e' := (zmodCastToCharField l).injective e
      have : (2 : ZMod l) * 2 = 1 := by nth_rw 2 [e']; exact mul_inv_cancel₀ two0
      linear_combination this
    · rw [e₁]; ext i j; fin_cases i <;> fin_cases j <;> simp [zmodToResidueField_eq]
    · rw [e₂]; simp [zmodToResidueField_eq]
    · rw [e₂]; simp [zmodToResidueField_eq]
  · have gF := Gal_anti hQ.le gT.1
    have tF := tT.1
    have hg := (hX g gF).1 gT.1
    have d1 : (θ g : kl l) * θ (s * g * s⁻¹) = 1 := by
      have e : (X * ρb g * X⁻¹).val.det = (ρb g).val.det := by
        rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj X _
      rw [hg, Matrix.det_fin_two_of, det g ⟨gF, gT.2⟩] at e
      simpa using e
    refine eq_bot_or_top_of_conj_diagonal_antidiagonal_stable (ρb g) (ρb t) X _ _ V (fun e => ?_) hg ((hX t tF).2 tM).1 ((hX t tF).2 tM).2
      (hV _ ⟨gF, gT.2⟩) (hV _ tT)
    have sq1 : θ g ^ 2 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, sq, Units.val_one]; nth_rw 2 [e]; exact d1)
    have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one sq1)
    omega

end ModularityOverCMFields.ResidualImageIrreducibility
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields
theorem imOf : ImOf := fun _ _ _ _ hom => ⟨ResidualImageIrreducibility.residualImage_of_full, fun _ _ _ hQ nr spl cm mon =>
  ResidualImageIrreducibility.residualImage_of_monomial hQ hom nr spl cm mon⟩
theorem imIrr : ImIrr := fun _ _ _ _ h5 _ det img => ResidualImageIrreducibility.imIrr_of h5 det img
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical MatrixGroups commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.BigImagePersistence
noncomputable section
namespace ModularityOverCMFields.ResidualHypothesesTransfer
variable {l : ℕ} [Fact l.Prime]
theorem cyc_conj (a : G) {g : G} (hg : g ∈ Gal (cyc l)) : a * g * a⁻¹ ∈ Gal (cyc l) := by
  refine CharactersWithLocalConditions.mem_Gal.2 ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := {z : Qb | z ^ l = 1}) (a * g * a⁻¹)).2 fun z hz => ?_)
  have h1 : (a⁻¹ z) ^ l = 1 := by rw [← map_pow, show z ^ l = 1 from hz, map_one]
  show a (g (a⁻¹ z)) = z
  rw [CharactersWithLocalConditions.mem_Gal.1 hg _ (IntermediateField.subset_adjoin _ _ h1)]
  exact a.apply_symm_apply z
theorem det_conj {k : Type} [Field k] (X A : GL (Fin 2) k) : ((X * A * X⁻¹).val - 1).det = (A.val - 1).det := by
  have : (X * A * X⁻¹).val - 1 = X.val * (A.val - 1) * (X⁻¹ : GL (Fin 2) k).val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [this]
  exact Matrix.det_units_conj X _
def iot (l : ℕ) [Fact l.Prime] : SL(2, ZMod l) →* GL (Fin 2) (kl l) :=
  (Matrix.GeneralLinearGroup.map (zmodCastToCharField l)).comp Matrix.SpecialLinearGroup.toGL
theorem slInclusion_val (S : SL(2, ZMod l)) : (iot l S).val = S.1.map (zk l) := by
  ext i j
  simp [iot, ModularityOverCMFields.ResidualImageIrreducibility.zmodToResidueField_eq]
theorem sl2Embedding_inj : Function.Injective (iot l) := fun a b e => by
  apply Subtype.ext
  ext i j
  have := congrArg (fun A : GL (Fin 2) (kl l) => (A.val : Matrix (Fin 2) (Fin 2) (kl l)) i j) e
  simp only [slInclusion_val, Matrix.map_apply, ModularityOverCMFields.ResidualImageIrreducibility.zmodToResidueField_eq] at this
  exact (zmodCastToCharField l).injective this
theorem big_A {H : Subgroup G} {ρ : Rep 2 (kl l)} (h5 : 5 < l) (hom : IsHom H ρ) (d1 : ∀ g ∈ H, (ρ g).val.det = 1)
    (X : GL (Fin 2) (kl l)) (h1 : ∀ g ∈ H, ∃ s : Matrix (Fin 2) (Fin 2) (ZMod l), (X * ρ g * X⁻¹).val = s.map (zk l))
    (h2 : ∀ s : Matrix (Fin 2) (Fin 2) (ZMod l), s.det = 1 → ∃ g ∈ H, (X * ρ g * X⁻¹).val = s.map (zk l))
    {s : G} (c1 : ∀ g ∈ H, s * g * s⁻¹ ∈ H) (c2 : ∀ g ∈ H, s⁻¹ * g * s ∈ H) :
    ∃ h ∈ ⁅H, H⁆, ((ρ h).val - 1).det ≠ 0 ∧ ((ρ (s * h * s⁻¹)).val - 1).det ≠ 0 := by
  have ex : ∀ g : H, ∃ S : SL(2, ZMod l), iot l S = X * ρ g * X⁻¹ := fun g => by
    obtain ⟨m, hm⟩ := h1 g g.2
    have dm : m.det = 1 := by
      have e : (X * ρ g * X⁻¹).val.det = (ρ g).val.det := by
        rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj X _
      rw [hm, d1 g g.2] at e
      have : (m.map (zmodCastToCharField l)).det = 1 := by
        rw [← e]; congr 1; ext i j; simp [ModularityOverCMFields.ResidualImageIrreducibility.zmodToResidueField_eq]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
      exact (zmodCastToCharField l).injective (by rw [this, map_one])
    exact ⟨⟨m, dm⟩, Units.ext ((slInclusion_val ⟨m, dm⟩).trans hm.symm)⟩
  choose t ht using ex
  have tm : ∀ a b : H, t (a * b) = t a * t b := fun a b => sl2Embedding_inj (by
    rw [map_mul, ht, ht, ht, Subgroup.coe_mul, hom a a.2 b b.2]; group)
  let ψ : H →* SL(2, ZMod l) := MonoidHom.mk' t tm
  have sψ : Function.Surjective ψ := fun S => by
    obtain ⟨g, hg, e⟩ := h2 S.1 S.2
    refine ⟨⟨g, hg⟩, sl2Embedding_inj ?_⟩
    show iot l (t _) = _
    rw [ht]
    exact Units.ext (by rw [slInclusion_val]; exact e)
  let c : H →* H :=
    { toFun := fun g => ⟨s * g * s⁻¹, c1 g g.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have sc : Function.Surjective c := fun g => ⟨⟨s⁻¹ * g * s, c2 g g.2⟩, Subtype.ext (by simp only [c]; simp; group)⟩
  obtain ⟨x, hx, a, b⟩ := avoid2 ψ (ψ.comp c) sψ (sψ.comp sc) (sl_perfect h5) (bad l) (bad_small h5)
  have br : ∀ g : H, ψ g ∉ bad l → ((ρ g).val - 1).det ≠ 0 := fun g hg e => by
    change t g ∉ bad l at hg
    refine hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, (zmodCastToCharField l).injective ?_⟩)
    rw [map_zero, ← e, ← det_conj X, ← ht g]
    show _ = (((iot l (t g)).val - 1)).det
    rw [RingHom.map_det, slInclusion_val]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularityOverCMFields.ResidualImageIrreducibility.zmodToResidueField_eq, Matrix.one_apply]
  refine ⟨x, ?_, br x a, br (c x) b⟩
  rw [← Subgroup.map_subtype_commutator]
  exact ⟨x, hx, rfl⟩
theorem comm_mat {k : Type} [Field k] (S D : GL (Fin 2) k) {x y : k} (a0 : S.val 0 0 = 0) (a1 : S.val 1 1 = 0)
    (hg : D.val = !![x, 0; 0, y]) (xy : x * y = 1) (x2 : x ^ 2 ≠ 1) : ((⁅S, D⁆ : GL (Fin 2) k).val - 1).det ≠ 0 := by
  have c1 : ⁅S, D⁆ * D * S = S * D := by rw [commutatorElement_def]; group
  generalize (⁅S, D⁆ : GL (Fin 2) k) = C at c1 ⊢
  have c2 := congrArg Units.val c1
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hg] at c2
  have c3 : S.val * !![x, 0; 0, y] = !![y, 0; 0, x] * S.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a0, a1] <;> ring
  rw [c3] at c2
  have c4 : C.val * !![x, 0; 0, y] = !![y, 0; 0, x] := by
    have := congrArg (· * (S⁻¹ : GL (Fin 2) k).val) c2
    simpa [Matrix.mul_assoc] using this
  have c5 : C.val = !![y ^ 2, 0; 0, x ^ 2] := by
    have := congrArg (· * !![y, 0; 0, x]) c4
    simp only [Matrix.mul_assoc] at this
    have e1 : (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) k) * !![y, 0; 0, x] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, xy, mul_comm y x]
    rw [e1, mul_one] at this
    rw [this]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have y2 : y ^ 2 ≠ 1 := fun e => x2 (by linear_combination (x ^ 2) * (-e) + (x * y + 1) * xy)
  rw [c5, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    Matrix.one_apply_ne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  refine fun h => mul_ne_zero (sub_ne_zero.2 y2) (sub_ne_zero.2 x2) ?_
  simpa using h
theorem comm_diag {k : Type} [Field k] {H : Subgroup G} {ρ : Rep 2 k} (hom : IsHom H ρ) (X : GL (Fin 2) k) {σ g : G}
    (σH : σ ∈ H) (gH : g ∈ H) {x y : k} (a0 : (X * ρ σ * X⁻¹).val 0 0 = 0) (a1 : (X * ρ σ * X⁻¹).val 1 1 = 0)
    (hg : (X * ρ g * X⁻¹).val = !![x, 0; 0, y]) (xy : x * y = 1) (x2 : x ^ 2 ≠ 1) : ((ρ ⁅σ, g⁆).val - 1).det ≠ 0 := by
  let φ : H →* GL (Fin 2) k := MonoidHom.mk' (fun a => X * ρ a * X⁻¹) fun a b => by
    simp only [Subgroup.coe_mul]; rw [hom a a.2 b b.2]; group
  have hφ : ∀ a : H, φ a = X * ρ a * X⁻¹ := fun _ => rfl
  have c : ((⁅(⟨σ, σH⟩ : H), (⟨g, gH⟩ : H)⁆ : H) : G) = ⁅σ, g⁆ := by simp [commutatorElement_def]
  have e : X * ρ ⁅σ, g⁆ * X⁻¹ = ⁅X * ρ σ * X⁻¹, X * ρ g * X⁻¹⁆ := by
    rw [← c, ← hφ, map_commutatorElement, hφ, hφ]
  rw [← det_conj X, e]
  exact comm_mat _ _ a0 a1 hg xy x2
theorem big_B {F M : Fld} {ρ : Rep 2 (kl l)} {θ : G → (kl l)ˣ} (h5 : 5 < l) (hom : IsHom (Gal F) ρ)
    (d1 : ∀ g ∈ Gal F ⊓ Gal (cyc l), (ρ g).val.det = 1) (le : Gal M ≤ Gal F) (mon : EllipticTateModule.Mon F M θ ρ)
    {s : G} (cF : ∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F) (cM : ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M)
    (cM' : ∀ g ∈ Gal M, s⁻¹ * g * s ∈ Gal M) {g₀ : G} (g₀M : g₀ ∈ Gal M ⊓ Gal (cyc l)) (og : l ≤ orderOf (θ g₀) + 1) :
    ∃ h ∈ ⁅Gal F, Gal F⁆, ((ρ h).val - 1).det ≠ 0 ∧ ((ρ (s * h * s⁻¹)).val - 1).det ≠ 0 := by
  obtain ⟨X, s₀, s₀F, s₀M, hX⟩ := mon
  have mul : ∀ a ∈ Gal M, ∀ b ∈ Gal M, θ (a * b) = θ a * θ b := fun a ha b hb => by
    have e : X * ρ (a * b) * X⁻¹ = (X * ρ a * X⁻¹) * (X * ρ b * X⁻¹) := by
      rw [hom a (le ha) b (le hb)]; group
    have := congrArg (fun A : GL (Fin 2) (kl l) => (A.val : Matrix (Fin 2) (Fin 2) (kl l)) 0 0) e
    simp only [Units.val_mul (X * ρ a * X⁻¹), (hX _ (le (mul_mem ha hb))).1 (mul_mem ha hb), (hX _ (le ha)).1 ha,
      (hX _ (le hb)).1 hb] at this
    apply Units.ext
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have pr : ∀ g ∈ Gal M ⊓ Gal (cyc l), (θ g : kl l) * θ (s₀ * g * s₀⁻¹) = 1 := fun g hg => by
    have e : (X * ρ g * X⁻¹).val.det = (ρ g).val.det := by
      rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj X _
    rw [(hX g (le hg.1)).1 hg.1, Matrix.det_fin_two_of, d1 g ⟨le hg.1, hg.2⟩] at e
    simpa using e
  have sK : ∀ g ∈ Gal M ⊓ Gal (cyc l), s * g * s⁻¹ ∈ Gal M ⊓ Gal (cyc l) := fun g hg => ⟨cM g hg.1, cyc_conj s hg.2⟩
  have n0 : θ g₀ ^ 2 ≠ 1 := fun e => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one e)
    omega
  have exK : ∃ x ∈ Gal M ⊓ Gal (cyc l), θ x ^ 2 ≠ 1 ∧ θ (s * x * s⁻¹) ^ 2 ≠ 1 := by
    obtain ⟨b, hb⟩ : ∃ b, b = s⁻¹ * g₀ * s := ⟨_, rfl⟩
    have aK := g₀M
    have bK : b ∈ Gal M ⊓ Gal (cyc l) := hb ▸ ⟨cM' _ g₀M.1, by
      have := cyc_conj s⁻¹ g₀M.2
      simpa using this⟩
    have sb : s * b * s⁻¹ = g₀ := by rw [hb]; group
    by_cases p : θ (s * g₀ * s⁻¹) ^ 2 = 1
    · by_cases q : θ b ^ 2 = 1
      · refine ⟨g₀ * b, mul_mem aK bK, ?_, ?_⟩
        · rw [mul g₀ aK.1 b bK.1, mul_pow, q, mul_one]; exact n0
        · have : s * (g₀ * b) * s⁻¹ = (s * g₀ * s⁻¹) * (s * b * s⁻¹) := by group
          rw [this, mul _ (cM g₀ aK.1) _ (cM b bK.1), mul_pow, p, one_mul, sb]; exact n0
      · exact ⟨b, bK, q, by rw [sb]; exact n0⟩
    · exact ⟨g₀, aK, n0, p⟩
  obtain ⟨x, xK, n1, n2⟩ := exK
  have cmt : s * ⁅s₀, x⁆ * s⁻¹ = ⁅s * s₀ * s⁻¹, s * x * s⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have dg : ∀ σ ∈ Gal F, σ ∉ Gal M → ∀ g ∈ Gal M ⊓ Gal (cyc l), θ g ^ 2 ≠ 1 → ((ρ ⁅σ, g⁆).val - 1).det ≠ 0 :=
    fun σ σF σM g gK n => comm_diag hom X σF (le gK.1) ((hX σ σF).2 σM).1 ((hX σ σF).2 σM).2 ((hX g (le gK.1)).1 gK.1) (pr g gK)
      fun e => n (Units.ext (by simpa using e))
  refine ⟨⁅s₀, x⁆, Subgroup.commutator_mem_commutator s₀F (le xK.1), dg s₀ s₀F s₀M x xK n1, ?_⟩
  rw [cmt]
  refine dg _ (cF _ s₀F) (fun e => s₀M ?_) _ (sK x xK) n2
  have := cM' _ e
  simpa [mul_assoc] using this
end ModularityOverCMFields.ResidualHypothesesTransfer
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.UnitProductCongruence
variable {l : ℕ} [Fact l.Prime] {k : Fld}

theorem ext_gal (τ : k →+* Qb) : ∃ s : G, ∀ a : k, s (a : Qb) = τ a := by
  let t : k →ₐ[ℚ] Qb := τ.toRatAlgHom
  refine ⟨AlgEquiv.ofBijective (t.liftNormal Qb) (AlgHom.normal_bijective ℚ Qb Qb _), fun a => ?_⟩
  exact t.liftNormal_commutes Qb a

theorem emb_of (hs : SplC l k) (j : Qb →+* Ql l) (t : k →+* Qb) :
    ∃ τ : k →+* ℚ_[l], ∀ a : k, j (t a) = algebraMap ℚ_[l] (Ql l) (τ a) := by
  obtain ⟨s, hs'⟩ := ext_gal t
  let j' : Qb →+* Ql l := j.comp (s : Qb →+* Qb)
  obtain ⟨P, hP, hl, hj⟩ := DihedralCaseInduction.exists_P j'
  let σ : k →+* Ql l := j'.comp (algebraMap k Qb)
  have hr : ∀ a, σ a ∈ (InertiaCyclotomicReciprocity.iq l).range := fun a => by
    have : σ a ∈ (⊥ : IntermediateField ℚ_[l] (Ql l)) := (InfiniteGalois.mem_bot_iff_fixed _).2 fun γ => by
      have h1 : PadicHodge.res j' γ ∈ Dec P := ((PadicHodge.trans l).range P j' hj) ▸ ⟨γ, rfl⟩
      have h2 : PadicHodge.res j' γ (a : Qb) = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hs P hP hl h1) _ a.2
      have := PadicHodge.res_spec j' γ (a : Qb)
      rw [h2] at this
      exact this.symm
    exact IntermediateField.mem_bot.1 this
  let E := RingEquiv.ofBijective (InertiaCyclotomicReciprocity.iq l).rangeRestrict
    ⟨fun a b h => (InertiaCyclotomicReciprocity.iq l).injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let τ : k →+* ℚ_[l] := (E.symm : _ →+* _).comp (σ.codRestrict (InertiaCyclotomicReciprocity.iq l).range hr)
  refine ⟨τ, fun a => ?_⟩
  have e : σ a = InertiaCyclotomicReciprocity.iq l (τ a) :=
    (congrArg Subtype.val (E.apply_symm_apply (σ.codRestrict (InertiaCyclotomicReciprocity.iq l).range hr a))).symm
  rw [← hs' a]
  exact e

theorem exists_embedding_algebraicClosure_compat (hk : FiniteDimensional ℚ k) (j : Qb →+* Ql l) (τ : k →+* ℚ_[l]) :
    ∃ t : k →+* Qb, ∀ a : k, j (t a) = algebraMap ℚ_[l] (Ql l) (τ a) := by
  let J : Qb →ₐ[ℚ] Ql l := j.toRatAlgHom
  let F : (k →ₐ[ℚ] Qb) → (k →ₐ[ℚ] Ql l) := fun t => J.comp t
  have hF : Function.Injective F := fun a b e => AlgHom.ext fun x => j.injective (AlgHom.congr_fun e x)
  have c : Nat.card (k →ₐ[ℚ] Qb) = Nat.card (k →ₐ[ℚ] Ql l) := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed ℚ k Qb, ← Field.finSepDegree_eq_of_isAlgClosed ℚ k (Ql l)]
  have := Finite.of_injective F hF
  have hb := (Function.Injective.bijective_of_nat_card_le hF c.ge).2
  obtain ⟨t, ht⟩ := hb (((InertiaCyclotomicReciprocity.iq l).comp τ).toRatAlgHom)
  exact ⟨t.toRingHom, fun a => AlgHom.congr_fun ht a⟩

theorem off_l (l : ℕ) [Fact l.Prime] : ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ (l : Zb) ∉ P₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P2, h2, h2l, -⟩ := DihedralCaseInduction.exists_P (l := 2) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql 2).toRingHom
  obtain ⟨P3, h3, h3l, -⟩ := DihedralCaseInduction.exists_P (l := 3) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql 3).toRingHom
  by_cases hl : l = 2
  · refine ⟨P3, h3, fun c => ?_⟩
    have := (int_mem Nat.prime_three h3 h3l l).1 (by exact_mod_cast c)
    omega
  · refine ⟨P2, h2, fun c => hl ?_⟩
    have := (int_mem Nat.prime_two h2 h2l l).1 (by exact_mod_cast c)
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 (by exact_mod_cast this)).symm
end ModularityOverCMFields.UnitProductCongruence
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
noncomputable section
namespace ModularityOverCMFields.UnitProductCongruence
variable {l : ℕ} [Fact l.Prime] {k : Fld}

theorem core (hk : FiniteDimensional ℚ k) (hs : SplC l k) {W : WeierstrassCurve Qb}
    {Φ : Finset (k →+* Qb)} {N₀ : ℕ} {j : Qb →+* Ql l} {χ : G → (ZMod l)ˣ}
    (ty : M.HasModLCharacterType k W Φ N₀ l j χ) (u : 𝓞 k) (hu : IsUnit u) :
    ∃ z : ℤ_[l], algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) = j ((∏ τ ∈ Φ, τ (u : k)) ^ (2 * N₀)) ∧
      PadicInt.toZMod z = 1 := by
  have hI := EllipticTateModule.ine
  choose t ht using fun τ : k →+* Qb => emb_of hs j τ
  let n : (k →+* ℚ_[l]) → ℤ := fun τ' =>
    if ∃ τ ∈ Φ, ∀ a : k, j (τ a) = algebraMap ℚ_[l] (Ql l) (τ' a) then 1 else 0
  have hin : ∀ (τ' : k →+* ℚ_[l]) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
      (∀ x : 𝓞 k, x ∈ P.under (𝓞 k) ↔ ‖τ' x‖ < 1) → ∀ g ∈ Ine P, χ g = um l (ez l g) ^ n τ' := by
    intro τ' P hP hl hx g hg
    obtain ⟨s, hs'⟩ := exists_embedding_algebraicClosure_compat hk j τ'
    have gk : g ∈ Gal k := hs P hP hl (Ine_le_Dec P hg)
    have e := ty.typ s P hP hl (fun x => by
      rw [hx x, hs' x, norm_algebraMap']) g ⟨hg, gk⟩
    by_cases hm : s ∈ Φ
    · have : n τ' = 1 := if_pos ⟨s, hm, hs'⟩
      rw [this, zpow_one, e, if_pos hm]
    · have : n τ' = 0 := if_neg (by
        rintro ⟨τ, hτ, h⟩
        have : τ = s := RingHom.ext fun a => j.injective ((h a).trans (hs' a).symm)
        exact hm (this ▸ hτ))
      rw [this, zpow_zero, e, if_neg hm]
  obtain ⟨P₀, hP₀, hl₀⟩ := off_l l
  obtain ⟨φ, hφ⟩ := hI.2.2.1 k P₀ hk hP₀
  have hπ : Ideal.span {u} = P₀.under (𝓞 k) ^ 0 := by
    rw [pow_zero, Ideal.one_eq_top, Ideal.span_singleton_eq_top]; exact hu
  obtain ⟨w, hw, e⟩ := EllipticTateModule.rec l k (ZMod l)ˣ (um l) χ n N₀ 0 u P₀ φ hk hs ty.fz hin
    (fun P hP hl g hg => ty.bad P hP hl g hg) hP₀ hl₀ hφ hπ
  have := EllipticTateModule.ResidualFullImage.fin_emb (l := l) k hk
  have := Fintype.ofFinite (k →+* ℚ_[l])
  let T : Finset (k →+* ℚ_[l]) := Finset.univ.filter fun τ => n τ = 1
  have hprod : (1 : (ZMod l)ˣ) = ∏ τ ∈ T, um l (w τ) ^ (2 * N₀) := by
    rw [mul_zero, pow_zero] at e
    rw [e, finprod_eq_prod_of_fintype, Finset.prod_filter]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases h1 : n τ = 1
    · rw [if_pos h1, h1, mul_one]; norm_cast
    · have h0 : n τ = 0 := by
        by_contra h2; simp only [n] at h1 h2; split_ifs at h1 h2 <;> simp_all
      rw [if_neg h1, h0]; simp
  refine ⟨∏ τ ∈ T, (w τ : ℤ_[l]) ^ (2 * N₀), ?_, ?_⟩
  · have c : ∀ y : ℤ_[l], (y : ℚ_[l]) = PadicInt.Coe.ringHom y := fun _ => rfl
    rw [c, map_prod, map_prod, map_pow j, map_prod]
    rw [← Finset.prod_pow]
    refine (Finset.prod_bij (fun τ _ => t τ) (fun τ h => ?_) (fun a _ b _ h => ?_) (fun τ' h => ?_)
      (fun τ _ => ?_)).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, if_pos ⟨τ, h, ht τ⟩⟩
    · exact RingHom.ext fun x => j.injective (by rw [ht a, ht b, h])
    · have h1 : n τ' = 1 := (Finset.mem_filter.1 h).2
      have h2 : ∃ τ ∈ Φ, ∀ a : k, j (τ a) = algebraMap ℚ_[l] (Ql l) (τ' a) := by
        by_contra h3
        have : n τ' = 0 := if_neg h3
        omega
      obtain ⟨τ, hτ, h3⟩ := h2
      exact ⟨τ, hτ, RingHom.ext fun x => (algebraMap ℚ_[l] (Ql l)).injective (by rw [← ht τ, h3])⟩
    · rw [map_pow PadicInt.Coe.ringHom, map_pow (algebraMap ℚ_[l] (Ql l)), ht τ, ← c, hw]
  · have := congrArg Units.val hprod
    rw [Units.val_one, Units.coe_prod] at this
    rw [this, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp [um]
end ModularityOverCMFields.UnitProductCongruence
namespace ModularityOverCMFields.M
theorem muUnit : MuUnit := by
  intro k _ W Φ N₀ _ h0 H
  have hk : FiniteDimensional ℚ k := inferInstance
  refine ⟨2 * N₀, by omega, fun u => ?_⟩
  by_contra hne
  let y : Qb := (∏ τ ∈ Φ, τ ((u : 𝓞 k) : k)) ^ (2 * N₀) - 1
  have hy : y ≠ 0 := sub_ne_zero.2 hne
  have hi : IsIntegral ℤ y := by
    refine (IsIntegral.pow (IsIntegral.prod _ fun τ _ => ?_) _).sub isIntegral_one
    exact (NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 k)).map τ.toIntAlgHom
  obtain ⟨f, f0, f1⟩ := hi.isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hy)
  obtain ⟨l, hl, j, χ, hb, hs, ty⟩ := H (f.coeff 0).natAbs
  obtain ⟨z, hz, hz1⟩ := UnitProductCongruence.core hk hs ty (u : 𝓞 k) u.isUnit
  let J : ℤ_[l] →+* Ql l := (algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom
  have Ji : Function.Injective J := fun a b e' =>
    Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective e')
  let Y : ℤ_[l] := z - 1
  have hY : J Y = j y := by
    simp only [Y, y, map_sub, map_one]
    congr 1
  have z0 : aeval Y f = 0 := Ji (by
    rw [map_zero]
    have a1 := Polynomial.aeval_algHom_apply J.toIntAlgHom Y f
    have a2 := Polynomial.aeval_algHom_apply j.toIntAlgHom y f
    refine a1.symm.trans ?_
    show aeval (J Y) f = 0
    rw [hY]
    have a3 : j.toIntAlgHom (aeval y f) = 0 := by rw [f1, map_zero]
    rw [← a3]; exact a2)
  have tY : PadicInt.toZMod Y = 0 := by simp [Y, hz1]
  have z2 := congrArg PadicInt.toZMod z0
  have a4 := Polynomial.aeval_algHom_apply (PadicInt.toZMod (p := l)).toIntAlgHom Y f
  have z3 : aeval (0 : ZMod l) f = 0 := by
    have t : (PadicInt.toZMod (p := l)).toIntAlgHom Y = 0 := tY
    rw [t] at a4; rw [a4]; simpa using z2
  rw [← Polynomial.coeff_zero_eq_aeval_zero'] at z3
  have z4 : (f.coeff 0 : ZMod l) = 0 := by simpa using z3
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 z4
  have le1 := Int.natAbs_dvd_natAbs.2 d
  have le2 := Nat.le_of_dvd (Int.natAbs_pos.2 f0) le1
  simp at le2
  omega
end ModularityOverCMFields.M
end
end
section
open scoped Matrix MatrixGroups
open Matrix AutomorphyLiftingStatement EllipticTateModule.BigImagePersistence
noncomputable section
namespace DerivedPatching.AdjointCohomologySL2
variable {l : ℕ} [Fact l.Prime]
abbrev M2 (l : ℕ) [Fact l.Prime] : Type := Matrix (Fin 2) (Fin 2) (kl l)
def iot (l : ℕ) [Fact l.Prime] : SL(2, ZMod l) →* GL (Fin 2) (kl l) :=
  (Matrix.GeneralLinearGroup.map (zmodCastToCharField l)).comp Matrix.SpecialLinearGroup.toGL
theorem slInclusion_val_eq_map (S : SL(2, ZMod l)) : (iot l S).val = S.1.map (zmodCastToCharField l) := by
  ext i j
  simp [iot]
theorem sl2Embedding_inj : Function.Injective (iot l) := fun a b e => by
  apply Subtype.ext
  ext i j
  have := congrArg (fun A : GL (Fin 2) (kl l) => (A.val : M2 l) i j) e
  simp only [slInclusion_val_eq_map, Matrix.map_apply] at this
  exact (zmodCastToCharField l).injective this
def conjAction₂ (S : SL(2, ZMod l)) (y : M2 l) : M2 l := (iot l S).val * y * (iot l S)⁻¹.val
theorem conjAction_conjAction (S S' : SL(2, ZMod l)) (y : M2 l) : conjAction₂ S (conjAction₂ S' y) = conjAction₂ (S * S') y := by
  simp only [conjAction₂, map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
theorem conjMatrix_one (y : M2 l) : conjAction₂ 1 y = y := by simp [conjAction₂]
def sl (a b c d : ZMod l) (h : a * d - b * c = 1) : SL(2, ZMod l) := ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩
theorem conjAction_sl_apply (a b c d : ZMod l) (h : a * d - b * c = 1) (y : M2 l) : conjAction₂ (sl a b c d h) y =
    !![zmodCastToCharField l a, zmodCastToCharField l b; zmodCastToCharField l c, zmodCastToCharField l d] * y * !![zmodCastToCharField l d, -zmodCastToCharField l b; -zmodCastToCharField l c, zmodCastToCharField l a] := by
  have e1 : (iot l (sl a b c d h)).val = !![zmodCastToCharField l a, zmodCastToCharField l b; zmodCastToCharField l c, zmodCastToCharField l d] := by
    rw [slInclusion_val_eq_map]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl]
  have e2 : (iot l (sl a b c d h))⁻¹.val = !![zmodCastToCharField l d, -zmodCastToCharField l b; -zmodCastToCharField l c, zmodCastToCharField l a] := by
    rw [← map_inv, slInclusion_val_eq_map, Matrix.SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl, adjugate_fin_two]
  rw [conjAction₂, e1, e2]
def ConjugateTraceOrthogonal (x : M2 l) : Submodule (kl l) (M2 l) where
  carrier := {y | ∀ S, (x * conjAction₂ S y).trace = 0}
  add_mem' := fun {a b} ha hb S => by
    have : conjAction₂ S (a + b) = conjAction₂ S a + conjAction₂ S b := by simp [conjAction₂, mul_add, add_mul]
    rw [this, mul_add, trace_add, ha S, hb S, add_zero]
  zero_mem' := fun S => by simp [conjAction₂]
  smul_mem' := fun t a ha S => by
    have : conjAction₂ S (t • a) = t • conjAction₂ S a := by simp [conjAction₂]
    rw [this, Matrix.mul_smul, trace_smul, ha S, smul_zero]
theorem cjm_mem_Pm {x y : M2 l} (h : y ∈ ConjugateTraceOrthogonal x) (S : SL(2, ZMod l)) : conjAction₂ S y ∈ ConjugateTraceOrthogonal x := fun S' => by
  rw [conjAction_conjAction]; exact h _
def eE (l : ℕ) [Fact l.Prime] : M2 l := !![0, 1; 0, 0]
def eF (l : ℕ) [Fact l.Prime] : M2 l := !![0, 0; 1, 0]
section
variable {x : M2 l} (h2 : (2 : kl l) ≠ 0)
include h2
theorem stE {y : M2 l} (h : y ∈ ConjugateTraceOrthogonal x) : y 1 0 • eE l ∈ ConjugateTraceOrthogonal x := by
  have e : y 1 0 • eE l = y - (2 : kl l)⁻¹ • (conjAction₂ (sl 1 1 0 1 (by ring)) y + conjAction₂ (sl 1 (-1) 0 1 (by ring)) y) := by
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two y⟩
    rw [conjAction_sl_apply, conjAction_sl_apply]
    simp only [map_one, map_zero, map_neg, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [eE] <;> field_simp <;> ring
  rw [e]
  exact sub_mem h (Submodule.smul_mem _ _ (add_mem (cjm_mem_Pm h _) (cjm_mem_Pm h _)))
theorem stF {y : M2 l} (h : y ∈ ConjugateTraceOrthogonal x) : y 0 1 • eF l ∈ ConjugateTraceOrthogonal x := by
  have e : y 0 1 • eF l = y - (2 : kl l)⁻¹ • (conjAction₂ (sl 1 0 1 1 (by ring)) y + conjAction₂ (sl 1 0 (-1) 1 (by ring)) y) := by
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two y⟩
    rw [conjAction_sl_apply, conjAction_sl_apply]
    simp only [map_one, map_zero, map_neg, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [eF] <;> field_simp <;> ring
  rw [e]
  exact sub_mem h (Submodule.smul_mem _ _ (add_mem (cjm_mem_Pm h _) (cjm_mem_Pm h _)))
theorem stC {y : M2 l} (h : y ∈ ConjugateTraceOrthogonal x) : !![y 1 0, y 1 1 - y 0 0; 0, -y 1 0] ∈ ConjugateTraceOrthogonal x := by
  have e : !![y 1 0, y 1 1 - y 0 0; 0, -y 1 0] = (2 : kl l)⁻¹ • (conjAction₂ (sl 1 1 0 1 (by ring)) y - conjAction₂ (sl 1 (-1) 0 1 (by ring)) y) := by
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two y⟩
    rw [conjAction_sl_apply, conjAction_sl_apply]
    simp only [map_one, map_zero, map_neg, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [] <;> field_simp <;> ring
  rw [e]
  exact Submodule.smul_mem _ _ (sub_mem (cjm_mem_Pm h _) (cjm_mem_Pm h _))
omit h2 in
theorem swF (h : eE l ∈ ConjugateTraceOrthogonal x) : eF l ∈ ConjugateTraceOrthogonal x := by
  have e : eF l = -conjAction₂ (sl 0 1 (-1) 0 (by ring)) (eE l) := by
    rw [conjAction_sl_apply]
    simp only [map_one, map_zero, map_neg, eE, eF, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e]
  exact neg_mem (cjm_mem_Pm h _)
omit h2 in
theorem swE (h : eF l ∈ ConjugateTraceOrthogonal x) : eE l ∈ ConjugateTraceOrthogonal x := by
  have e : eE l = -conjAction₂ (sl 0 1 (-1) 0 (by ring)) (eF l) := by
    rw [conjAction_sl_apply]
    simp only [map_one, map_zero, map_neg, eE, eF, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e]
  exact neg_mem (cjm_mem_Pm h _)
theorem eE_mem_Pm_of_trace_eq_zero {w : M2 l} (hw : w ∈ ConjugateTraceOrthogonal x) (t : w.trace = 0) (n : w ≠ 0) : eE l ∈ ConjugateTraceOrthogonal x := by
  rw [trace_fin_two] at t
  by_cases c : w 1 0 = 0
  · by_cases b : w 0 1 = 0
    · have a : w 0 0 ≠ 0 := fun a => n (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c]
        linear_combination t - a)
      have e := stC h2 hw
      have : !![w 1 0, w 1 1 - w 0 0; 0, -w 1 0] = (-2 * w 0 0) • eE l := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [eE, c]
        linear_combination t
      rw [this] at e
      exact (Submodule.smul_mem_iff _ (mul_ne_zero (neg_ne_zero.2 h2) a)).1 e
    · exact swE ((Submodule.smul_mem_iff _ b).1 (stF h2 hw))
  · exact (Submodule.smul_mem_iff _ c).1 (stE h2 hw)
theorem scal {w : M2 l} (hw : w ∈ ConjugateTraceOrthogonal x) (t : w.trace = 0) (n : w ≠ 0) : ∃ a : kl l, x = a • 1 := by
  have hE := eE_mem_Pm_of_trace_eq_zero h2 hw t n
  have hF := swF hE
  have hH := stC h2 hF
  have a1 := hE 1
  have a2 := hF 1
  have a3 := hH 1
  rw [conjMatrix_one] at a1 a2 a3
  simp [eE, eF, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  refine ⟨x 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [a1, a2]
  linear_combination -a3
end
end DerivedPatching.AdjointCohomologySL2
end
end
section
open scoped Matrix MatrixGroups
open Matrix AutomorphyLiftingStatement EllipticTateModule.BigImagePersistence
noncomputable section
namespace DerivedPatching.AdjointCohomologySL2
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ]
def Coc (φ : Γ →* SL(2, ZMod l)) (c : Γ → M2 l) : Prop := ∀ g h, c (g * h) = c g + conjAction₂ (φ g) (c h)
theorem conjAction_add₂ (S : SL(2, ZMod l)) (a b : M2 l) : conjAction₂ S (a + b) = conjAction₂ S a + conjAction₂ S b := by
  simp [conjAction₂, mul_add, add_mul]
theorem conjAction_zero (S : SL(2, ZMod l)) : conjAction₂ S (0 : M2 l) = 0 := by simp [conjAction₂]
theorem trace_conjAction (S : SL(2, ZMod l)) (a : M2 l) : (conjAction₂ S a).trace = a.trace := by
  rw [conjAction₂, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem tr_x (S : SL(2, ZMod l)) (y : M2 l) : ((iot l S).val * conjAction₂ S y).trace = ((iot l S).val * y).trace := by
  rw [conjAction₂, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
theorem trace_slInclusion (x : SL(2, ZMod l)) : (iot l x).val.trace = zmodCastToCharField l x.1.trace := by
  rw [slInclusion_val_eq_map, Matrix.trace_fin_two, Matrix.trace_fin_two]; simp
theorem det_slInclusion (x : SL(2, ZMod l)) : (iot l x).val.det = 1 := by
  rw [slInclusion_val_eq_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, x.2, map_one]
theorem two_ne (hl : 5 < l) : (2 : kl l) ≠ 0 := by
  simpa using EllipticTateModule.InertiaUnipotent.nz (k := kl l) hl (n := 2) (by omega) (by omega)
section
variable {φ : Γ →* SL(2, ZMod l)} {c : Γ → M2 l} (hc : Coc φ c)
include hc
theorem c_one : c 1 = 0 := by
  have := hc 1 1
  rw [mul_one, map_one, conjMatrix_one] at this
  exact left_eq_add.1 this
theorem c_conj {τ : Γ} (h : φ τ = 1) (g : Γ) : c (g * τ * g⁻¹) = conjAction₂ (φ g) (c τ) := by
  have a := hc g (τ * g⁻¹)
  have b := hc τ g⁻¹
  have d := hc g g⁻¹
  rw [mul_inv_cancel, c_one hc] at d
  rw [h, conjMatrix_one] at b
  rw [mul_assoc, a, b, conjAction_add₂, add_left_comm, ← d, add_zero]
theorem tr_step {τ : Γ} (h : φ τ = 1) (σ : Γ) : ((iot l (φ (σ * τ))).val * c (σ * τ)).trace =
    ((iot l (φ σ)).val * c σ).trace + ((iot l (φ σ)).val * c τ).trace := by
  rw [hc σ τ, map_mul, h, mul_one, Matrix.mul_add, Matrix.trace_add, tr_x]
theorem tr_pow {τ : Γ} (h : φ τ = 1) (σ : Γ) (j : ℕ) : ((iot l (φ (σ * τ ^ j))).val * c (σ * τ ^ j)).trace =
    ((iot l (φ σ)).val * c σ).trace + (j : kl l) * ((iot l (φ σ)).val * c τ).trace := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : φ (σ * τ ^ j) = φ σ := by rw [map_mul, map_pow, h, one_pow, mul_one]
    rw [pow_succ, ← mul_assoc, tr_step hc h, ih, e]
    push_cast; ring
theorem c_same {a b : Γ} (e : φ a = φ b) (h0 : ∀ τ, φ τ = 1 → c τ = 0) : c a = c b := by
  have := hc a (a⁻¹ * b)
  rw [mul_inv_cancel_left] at this
  rw [this, h0 (a⁻¹ * b) (by rw [map_mul, map_inv, e, inv_mul_cancel]), conjAction_zero, add_zero]
theorem exist_tau (h5 : 5 < l) (sφ : Function.Surjective φ) (ht : ∀ g, (c g).trace = 0) (h0 : ∃ τ, φ τ = 1 ∧ c τ ≠ 0)
    {x : SL(2, ZMod l)} (hx : x ∉ bd l) : ∃ τ, φ τ = 1 ∧ ((iot l x).val * c τ).trace ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨τ, a, b⟩ := h0
  have hw : c τ ∈ ConjugateTraceOrthogonal (iot l x).val := fun S => by
    obtain ⟨g, rfl⟩ := sφ S
    rw [← c_conj hc a]
    exact hn _ (by simp [a])
  obtain ⟨t, ht'⟩ := scal (two_ne h5) hw (ht τ) b
  refine bd_tr hx ((zmodCastToCharField l).injective ?_)
  have e1 : zmodCastToCharField l x.1.trace = 2 * t := by
    rw [← trace_slInclusion, ht']; simp; ring
  have e2 : t ^ 2 = 1 := by
    have := det_slInclusion x
    rw [ht', Matrix.det_fin_two] at this
    simpa [pow_two] using this
  rw [map_pow, e1, map_ofNat]
  linear_combination 4 * e2
end
theorem core_fin (hl : 11 < l) [Fintype Γ] {φ φ' : Γ →* SL(2, ZMod l)} {c : Γ → M2 l} (hc : Coc φ c)
    (sφ : Function.Surjective φ) (sφ' : Function.Surjective φ') (ht : ∀ g, (c g).trace = 0)
    (h0 : ∃ τ, φ τ = 1 ∧ c τ ≠ 0) :
    ∃ σ, φ σ ∉ bd l ∧ φ' σ ∉ bd l ∧ ((iot l (φ σ)).val * c σ).trace ≠ 0 := by
  classical
  have ex := fun x (hx : x ∉ bd l) => exist_tau hc (by omega) sφ ht h0 hx
  let τ : SL(2, ZMod l) → Γ := fun x => if hx : x ∉ bd l then (ex x hx).choose else 1
  have τ1 : ∀ x, φ (τ x) = 1 := fun x => by
    by_cases hx : x ∉ bd l
    · simp only [τ, dif_pos hx]; exact (ex x hx).choose_spec.1
    · simp only [τ, dif_neg hx, map_one]
  have τ2 : ∀ x, x ∉ bd l → ((iot l x).val * c (τ x)).trace ≠ 0 := fun x hx => by
    simp only [τ, dif_pos hx]; exact (ex x hx).choose_spec.2
  let C : Finset Γ := Finset.univ.filter fun σ => φ σ ∉ bd l ∧ ((iot l (φ σ)).val * c σ).trace = 0
  have hC : l * C.card ≤ Fintype.card Γ := by
    have inj : Function.Injective (fun p : C × Fin l => p.1.1 * τ (φ p.1.1) ^ p.2.val) := by
      rintro ⟨⟨σ, hσ⟩, j⟩ ⟨⟨σ', hσ'⟩, j'⟩ e
      simp only at e
      have a := (Finset.mem_filter.1 hσ).2
      have a' := (Finset.mem_filter.1 hσ').2
      have ep : φ σ = φ σ' := by simpa [τ1] using congrArg φ e
      rw [← ep] at e a'
      have f1 := tr_pow hc (τ1 (φ σ)) σ j.val
      have f2 := tr_pow hc (τ1 (φ σ)) σ' j'.val
      rw [e, f2, ← ep, a'.2, a.2, zero_add, zero_add] at f1
      have k := mul_right_cancel₀ (τ2 _ a.1) f1
      have jj : j'.val = j.val := Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast (kl l) l).1 k) j'.2 j.2
      obtain rfl : j = j' := Fin.ext jj.symm
      obtain rfl : σ = σ' := mul_right_cancel e
      rfl
    have := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this
    linarith
  obtain ⟨x, a, b, b'⟩ := avoid3 hl φ φ' sφ sφ' C hC
  exact ⟨x, b, b', fun e => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, e⟩)⟩
def JointCocycleKernel {φ : Γ →* SL(2, ZMod l)} (φ' : Γ →* SL(2, ZMod l)) {c : Γ → M2 l} (hc : Coc φ c) : Subgroup Γ where
  carrier := {g | φ g = 1 ∧ φ' g = 1 ∧ c g = 0}
  one_mem' := ⟨map_one _, map_one _, c_one hc⟩
  mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by
    rw [hc, ha.2.2, hb.2.2, conjAction_zero, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨by simp [ha.1], by simp [ha.2.1], by
    have := hc a a⁻¹
    rw [mul_inv_cancel, c_one hc, ha.1, ha.2.2, conjMatrix_one, zero_add] at this
    exact this.symm⟩
instance {φ φ' : Γ →* SL(2, ZMod l)} {c : Γ → M2 l} (hc : Coc φ c) : (JointCocycleKernel φ' hc).Normal :=
  ⟨fun n hn g => ⟨by simp [hn.1], by simp [hn.2.1], by rw [c_conj hc hn.1, hn.2.2, conjAction_zero]⟩⟩
theorem core (hl : 11 < l) {φ φ' : Γ →* SL(2, ZMod l)} {c : Γ → M2 l} (hc : Coc φ c)
    (sφ : Function.Surjective φ) (sφ' : Function.Surjective φ') (ht : ∀ g, (c g).trace = 0)
    (hf : Finite (Set.range c)) (h0 : ∃ τ, φ τ = 1 ∧ c τ ≠ 0) :
    ∃ σ, φ σ ∉ bd l ∧ φ' σ ∉ bd l ∧ ((iot l (φ σ)).val * c σ).trace ≠ 0 := by
  let K := JointCocycleKernel φ' hc
  let p₁ : Γ ⧸ K →* SL(2, ZMod l) := QuotientGroup.lift K φ fun x hx => hx.1
  let p₂ : Γ ⧸ K →* SL(2, ZMod l) := QuotientGroup.lift K φ' fun x hx => hx.2.1
  let c₁ : Γ ⧸ K → M2 l := fun q => c q.out
  have e₁ : ∀ g : Γ, p₁ (g : Γ ⧸ K) = φ g := fun g => rfl
  have e₂ : ∀ g : Γ, p₂ (g : Γ ⧸ K) = φ' g := fun g => rfl
  have ec : ∀ g : Γ, c₁ (g : Γ ⧸ K) = c g := fun g => by
    have m : ((g : Γ ⧸ K)).out⁻¹ * g ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have := hc (g : Γ ⧸ K).out ((g : Γ ⧸ K).out⁻¹ * g)
    rw [mul_inv_cancel_left, m.2.2, conjAction_zero, add_zero] at this
    exact this.symm
  have fin : Finite (Γ ⧸ K) := by
    refine Finite.of_injective (fun q => (p₁ q, p₂ q, (⟨c₁ q, _, rfl⟩ : Set.range c))) fun a b e => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    simp only [Prod.mk.injEq, Subtype.mk.injEq, e₁, e₂] at e
    obtain ⟨a1, a2, a3⟩ := e
    have a3 := congrArg Subtype.val a3
    simp only [ec] at a3
    refine QuotientGroup.eq.2 ⟨by simp [a1], by simp [a2], ?_⟩
    have d := hc g⁻¹ h
    have d' := hc g⁻¹ g
    rw [inv_mul_cancel, c_one hc] at d'
    rw [d, ← a3, ← d']
  have := Fintype.ofFinite (Γ ⧸ K)
  have hc₁ : Coc p₁ c₁ := fun a b => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ec, ec, ec, e₁, hc]
  obtain ⟨σ, a, b, d⟩ := core_fin hl hc₁ (φ' := p₂) (fun x => by
      obtain ⟨g, rfl⟩ := sφ x; exact ⟨g, rfl⟩) (fun x => by
      obtain ⟨g, rfl⟩ := sφ' x; exact ⟨g, rfl⟩) (fun a => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      rw [ec]; exact ht g) (by
    obtain ⟨τ, a, b⟩ := h0
    exact ⟨τ, a, by rw [ec]; exact b⟩)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  rw [ec] at d
  exact ⟨g, a, b, d⟩
theorem adequate₂ (h5 : 5 < l) : Adequate (Set.range (iot l)) := by
  have key : (ResidualImage.H0 false 2 (iterateFrobenius (kl l) l 1) : Set (GL (Fin 2) (kl l))) = Set.range (iot l) := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨d, e⟩ := ResidualImage.mem_specialLinear_iff.1 hy
      choose n hn using fun a b => EllipticTateModule.InertiaUnipotent.fq (e a b)
      let s : Matrix (Fin 2) (Fin 2) (ZMod l) := Matrix.of fun a b => n a b
      have hs : s.map (zmodCastToCharField l) = y.val := by ext a b; simp [s, hn]
      have ds : s.det = 1 := (zmodCastToCharField l).injective (by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hs, d, map_one])
      exact ⟨⟨s, ds⟩, Units.ext ((slInclusion_val_eq_map _).trans hs)⟩
    · rintro ⟨S, rfl⟩
      refine ResidualImage.mem_specialLinear_iff.2 ⟨det_slInclusion S, fun a b => ResidualImage.mem_frobeniusFixedSubfield₂.2 ?_⟩
      rw [slInclusion_val_eq_map, Matrix.map_apply, pow_one, ← map_pow, ZMod.pow_card]
  rw [← key]
  exact GaloisComparison.adequate_of _ (EllipticTateModule.InertiaUnipotent.sl2 (k := kl l) h5).1
theorem cob (h5 : 5 < l) {φ : Γ →* SL(2, ZMod l)} {c : Γ → M2 l} (hc : Coc φ c) (sφ : Function.Surjective φ)
    (ht : ∀ g, (c g).trace = 0) (h0 : ∀ τ, φ τ = 1 → c τ = 0) : ∃ M, ∀ g, c g = conjAction₂ (φ g) M - M := by
  classical
  let d : GL (Fin 2) (kl l) → M2 l := fun y => if h : ∃ g, iot l (φ g) = y then c h.choose else 0
  have hd : ∀ g, d (iot l (φ g)) = c g := fun g => by
    have h : ∃ g', iot l (φ g') = iot l (φ g) := ⟨g, rfl⟩
    simp only [d, dif_pos h]
    exact c_same hc (sl2Embedding_inj h.choose_spec) h0
  have hr : ∀ y ∈ Set.range (iot l), ∃ g, iot l (φ g) = y := fun y ⟨S, e⟩ => by
    obtain ⟨g, rfl⟩ := sφ S; exact ⟨g, e⟩
  obtain ⟨M, hM⟩ := (adequate₂ h5).2.1 d fun y hy z hz => by
    obtain ⟨g, rfl⟩ := hr y hy
    obtain ⟨h, rfl⟩ := hr z hz
    refine ⟨0, ?_⟩
    rw [← map_mul, ← map_mul, hd, hd, hd, hc, zero_smul, add_zero]; rfl
  refine ⟨M, fun g => ?_⟩
  obtain ⟨a, e⟩ := hM _ ⟨φ g, rfl⟩
  rw [hd] at e
  have : c g = conjAction₂ (φ g) M - M + a • 1 := e
  have t := ht g
  rw [this, Matrix.trace_add, Matrix.trace_sub, trace_conjAction, sub_self, zero_add, Matrix.trace_smul, Matrix.trace_one] at t
  have a0 : a = 0 := by
    simp only [Fintype.card_fin, smul_eq_mul] at t
    exact (mul_eq_zero.1 t).resolve_right (by simpa using two_ne h5)
  rw [this, a0, zero_smul, add_zero]
end DerivedPatching.AdjointCohomologySL2
end
end

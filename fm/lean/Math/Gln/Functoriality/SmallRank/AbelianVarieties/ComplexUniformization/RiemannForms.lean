import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticesComplexStructure
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationInvarianceFromTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.IffMumfordBundleTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianHomomorphismOfLatticeMap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianLatticeQuotient
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.RiemannForm Complex
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS Cl Lvc
variable {g g' : ℕ} {X : AbS ℂ g} {Y : AbS ℂ g'} {Γ : Submodule ℤ (Fin g → ℂ)} {Γ' : Submodule ℤ (Fin g' → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Γ.toAddSubgroup)}
  {e' : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g' → ℂ) ⧸ Γ'.toAddSubgroup)}
theorem ex_unif (X : AbS ℂ g) : ∃ Γ e, UnitarySimilitudeShimura.Unif X.f X.L g Γ e := by
  obtain ⟨Γ, e, h1, h2, h3, h4⟩ :=
    AbelianSchemePropertyBundle.exists_submodule_pointEquiv_quotient_differentiableOn_appLE X.L X.comm X.bundle X.dim
  exact ⟨Γ, e, X.comm, X.bundle, X.dim, h1, h2, h3, h4⟩
theorem id_comp_id_eq_specMap_algebraMap : 𝟙 (Sp ℂ) ≫ 𝟙 (Sp ℂ) = spm (algebraMap ℂ ℂ) := by rw [Category.id_comp]; exact (specMap_algebraMap_self).symm
def pt (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) : (Fin g → ℂ) →+ X.P ℂ :=
  (Pt.res X (𝟙 _) id_comp_id_eq_specMap_algebraMap).comp (AddMonoidHom.mk' (fun z => (e.symm (QuotientAddGroup.mk z) : X.Pt (𝟙 _))) fun a b => by
    apply e.injective
    refine Eq.trans ?_ (h.add _ _).symm
    simp)
variable (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) (h' : UnitarySimilitudeShimura.Unif Y.f Y.L g' Γ' e')
theorem pt_val (z) : (pt h z).1 = (e.symm (QuotientAddGroup.mk z)).1 := Category.id_comp _
theorem pt_eq (z) : pt h z = ofUnitPt X.f (e.symm (QuotientAddGroup.mk z)) := Subtype.ext (pt_val h z)
theorem pt_eq_iff {z w} : pt h z = pt h w ↔ z - w ∈ Γ := by
  refine Iff.trans Subtype.ext_iff ?_
  rw [pt_val, pt_val, ← Subtype.ext_iff, e.symm.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem]
  rfl
theorem pt_zero {z} : pt h z = 0 ↔ z ∈ Γ := by rw [← map_zero (pt h), pt_eq_iff, sub_zero]
theorem pt_surj (x : X.P ℂ) : ∃ z, pt h z = x := by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (e (toUnitPt X.f x))
  exact ⟨z, Subtype.ext (by rw [pt_val, hz, e.symm_apply_apply]; rfl)⟩
def Ind (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (φ : Hom X Y) : Prop := ∀ z, Hom.app φ _ (pt h z) = pt h' (T z)
theorem ind_of (un0 : DifferentialInducesHom) {d : X.Lie} {d' : Y.Lie} {ℓ ℓ'} (l : IsLieDifferentialOfUniformization d Γ e ℓ) (l' : IsLieDifferentialOfUniformization d' Γ' e' ℓ') {φ : Hom X Y}
    {D} (hD : Lie.IsDifferentialOf d d' φ D) : Ind h h' (ℓ'.toLinearMap ∘ₗ D ∘ₗ ℓ.symm.toLinearMap) φ := fun z => by
  apply Subtype.ext
  have := un0.2 g g' X Y d d' Γ e Γ' e' ℓ ℓ' φ D h h' l l' hD (ℓ.symm z)
  rw [Hom.app_val, pt_val, pt_val]
  simpa using this
theorem ex_ind (un0 : DifferentialInducesHom) (φ : Hom X Y) : ∃ T, Ind h h' T φ := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ g X
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds ℂ g' Y
  obtain ⟨ℓ, l⟩ := un0.1 g X d Γ e h
  obtain ⟨ℓ', l'⟩ := un0.1 g' Y d' Γ' e' h'
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ g g' X Y d d' φ
  exact ⟨_, ind_of h h' un0 l l' hD⟩
variable {h h'}
theorem Ind.uniq {T T' φ} (a : Ind h h' T φ) (b : Ind h h' T' φ) : T = T' := by
  rw [← sub_eq_zero]
  exact LinearMap.ext (add_zero h'.lat (T - T').toAddMonoidHom fun z => (pt_eq_iff h').1 ((a z).symm.trans (b z)))
theorem Ind.mem {T φ} (a : Ind h h' T φ) {z} (hz : z ∈ Γ) : T z ∈ Γ' := by
  rw [← pt_zero h', ← a, (pt_zero h).2 hz, map_zero]
variable (h h')
theorem ex_hom (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (hT : ∀ z ∈ Γ, T z ∈ Γ') : ∃ φ, Ind h h' T φ := by
  obtain ⟨u, hu, h1, h2⟩ := AbelianSchemePropertyBundle.exists_hom_mapPt_eq_pointEquiv_symm_quotientMap_of_le_comap
    X.L Y.L X.bundle Y.bundle X.dim Y.dim Γ Γ' e e' h.lat h'.lat h.add h'.add h.an h'.an h.cov h'.cov T hT
  refine ⟨⟨⟨u, hu⟩, fun t x y => h1 t x y⟩, fun z => Subtype.ext ?_⟩
  have := congrArg Subtype.val (h2 (e.symm (QuotientAddGroup.mk z)))
  rw [Hom.app_val, pt_val, pt_val]
  simpa using this
theorem tors_pt {n : ℕ} (hn : 0 < n) {x : X.P ℂ} (hx : n • x = 0) : ∃ a ∈ Γ, x = pt h ((n : ℂ)⁻¹ • a) := by
  obtain ⟨z, rfl⟩ := pt_surj h x
  refine ⟨n • z, (pt_zero h).1 (by rw [map_nsmul, hx]), ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
theorem pt_tors {n : ℕ} (hn : 0 < n) {a} (ha : a ∈ Γ) : n • pt h ((n : ℂ)⁻¹ • a) = 0 := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul,
    pt_zero]; exact ha
theorem pair_W {s : ℝ} {L : X.A.Modules} {E} (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e L E) {n : ℕ} (hn : 0 < n) {a b}
    (ha : a ∈ Γ) (hb : b ∈ Γ) :
    W X L n (pt h ((n : ℂ)⁻¹ • a)) (pt h ((n : ℂ)⁻¹ • b)) (exp (2 * Real.pi * I * (s * E a b / n : ℝ))) := by
  rw [pt_eq, pt_eq]; exact p n hn a ha b hb
theorem weilPairing_tensorPower₂ {s : ℝ} {L : X.A.Modules} {E} (hL : Inv L) (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e L E) {n c : ℕ} (hn : 0 < n)
    (hc : 0 < c) {a b} (ha : a ∈ Γ) (hb : b ∈ Γ) : W X (tp L c) n (pt h ((n : ℂ)⁻¹ • a)) (pt h ((n : ℂ)⁻¹ • b))
      (exp (2 * Real.pi * I * (s * (c * E a b) / n : ℝ))) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have := W.tp hL hn (pt_tors h hn ha) (pt_tors h hn hb) (pair_W h p hn ha hb) c
  rw [← Complex.exp_nat_mul] at this
  convert this using 2
  push_cast; ring
variable {h h'}
theorem pairing_pullback {s : ℝ} {L : Y.A.Modules} {E} (hL : Inv L) (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s Y.f Y.L Γ' e' L E) {T φ}
    (i : Ind h h' T φ) : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e (pb (Hom.m φ) L)
      (E.compl₁₂ (T.restrictScalars ℝ) (T.restrictScalars ℝ)) := fun n hn a ha b hb => by
  rw [← pt_eq h, ← pt_eq h]
  refine W.pb φ (pt_tors h hn ha) ?_
  rw [i, i, T.map_smul, T.map_smul]
  exact pair_W h' p hn (i.mem ha) (i.mem hb)
variable (h)
include h in
theorem form_of_cl {s : ℝ} (hs : s = 1 ∨ s = -1) {L L' : X.A.Modules} {E E'} (hL : Inv L) (hL' : Inv L')
    (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e L E) (p' : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e L' E') {c c' : ℕ} (hc : 0 < c) (hc' : 0 < c')
    (cl : SameCl X (tp L' c') (tp L c)) (z w) : c' * E' z w = c * E z w := by
  have : (c' : ℝ) • E' = (c : ℝ) • E := lat_ext₂ h.lat fun a ha b hb => by
    rw [← sub_eq_zero]
    refine real_zero fun n hn => ?_
    have a1 := LevelGroupActionPolarization.pairCl_holds ℂ g X _ _ n _ _ _ (invertible_tensorPower hL' c') (invertible_tensorPower hL c) cl hn (pt_tors h hn ha)
      (pt_tors h hn hb) (weilPairing_tensorPower₂ h hL' p' hn hc' ha hb)
    obtain ⟨m, hm⟩ := exp_eq ((W.existsUnique_weilPairing_value (invertible_tensorPower hL c) hn (pt_tors h hn ha) (pt_tors h hn hb)).unique a1
      (weilPairing_tensorPower₂ h hL p hn hc ha hb))
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rcases hs with rfl | rfl
    · exact ⟨m, by rw [← hm]; simp; field_simp⟩
    · exact ⟨-m, by push_cast; rw [← hm]; simp; field_simp; ring⟩
  simpa using LinearMap.congr_fun₂ this z w
theorem cl_of_W {M M' : X.A.Modules} (hM : Inv M) (hM' : Inv M')
    (H : ∀ (n : ℕ) (x y : X.P ℂ), 0 < n → n • x = 0 → n • y = 0 → ∃ c, c ≠ 0 ∧ W X M n x y c ∧ W X M' n x y c) :
    SameCl X M M' := by
  have hP : Inv (Scheme.Modules.dual M ⊗ M') := inv_tensor (inv_dual hM) hM'
  have hclP : cl _ hP = cl M' hM' - cl M hM := by
    rw [cl_tensor (inv_dual hM) hM', cl_dual hM]; abel
  have e : Nonempty (M' ≅ M ⊗ (Scheme.Modules.dual M ⊗ M')) :=
    (cl_eq (h := hM') (h' := inv_tensor hM hP)).1 (by rw [cl_tensor hM hP, hclP]; abel)
  have k : ∀ (n : ℕ) (y : X.P ℂ), 0 < n → n • y = 0 → MemPolarisationKernel X (Scheme.Modules.dual M ⊗ M') y := fun n y hn hy => by
    rw [mem_polarisationKernel_iff_weilPairing hP hn hy]
    intro x hx
    obtain ⟨c, c0, h1, h2⟩ := H n y x hn hy hx
    obtain ⟨d, hd, -⟩ := W.existsUnique_weilPairing_value hP hn hy hx
    have := isLevelPairingValue_mul_of_iso_tensor ℂ X.f X.L X.comm X.bundle M hM _ hP M' e n
      (Nat.cast_ne_zero.2 hn.ne') _ _ (tors hy) (tors hx) c d h1 hd
    have e1 : c * d = c := (W.existsUnique_weilPairing_value hM' hn hy hx).unique this h2
    rwa [(mul_eq_left₀ c0).1 e1] at hd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have all := forall_nonempty_pullback_translation_iso_of_forall_torsion ℂ X.f X.L X.comm X.bundle _ hP g X.dim 2
    (by norm_num) fun n Q hQ => (Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed ℂ X.f
      X.L X.comm _ hP Q).1 (k _ _ (by positivity) (tors' hQ))
  have pz := (Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit ℂ X.f X.L X.comm X.bundle _ hP).1
    ⟨hP, fun x => all (RelativeGroupLaw.AlgPoints.ofPoint (ofUnitPt X.f x))⟩
  have z := (cl_eq_zero (h := inv_mumford hP)).2 pz
  rw [cl_mumford hP, sub_eq_zero] at z
  have m := picPullback_from_base_mem_loc (pullback.fst X.f X.f ≫ X.f) (pbc (e0 X) (cl _ hP))
  rw [← z, locallyTrivial_iff_eq_zero (by rw [picPullback_pair_mum_eq_bil, bil_zero_left]), hclP, mumford_sub, sub_eq_zero] at m
  exact (sameCl_iff_mum_cl_eq hM hM').2 m.symm
include h in
theorem cl_of_form {s : ℝ} {L L' : X.A.Modules} {E E'} (hL : Inv L) (hL' : Inv L')
    (p : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e L E) (p' : UnitarySimilitudeShimura.HasWeilPairingOfForm s X.f X.L Γ e L' E') {c c' : ℕ} (hc : 0 < c) (hc' : 0 < c')
    (H : ∀ z w, c' * E' z w = c * E z w) : SameCl X (tp L' c') (tp L c) :=
  cl_of_W (invertible_tensorPower hL' c') (invertible_tensorPower hL c) fun n x y hn hx hy => by
    obtain ⟨a, ha, rfl⟩ := tors_pt h hn hx
    obtain ⟨b, hb, rfl⟩ := tors_pt h hn hy
    exact ⟨_, Complex.exp_ne_zero _, weilPairing_tensorPower₂ h hL' p' hn hc' ha hb, by rw [H]; exact weilPairing_tensorPower₂ h hL p hn hc ha hb⟩
end UnitaryShimuraModels.Un
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
def IsExp {g : ℕ} (X : AbS ℂ g) (d : X.Lie) (ex : d.V →+ X.P ℂ) : Prop :=
  ∃ Γ e ℓ, UnitarySimilitudeShimura.Unif X.f X.L g Γ e ∧ IsLieDifferentialOfUniformization d Γ e ℓ ∧ ∀ v, (ex v).1 = (e.symm (QuotientAddGroup.mk (ℓ v))).1
variable (c : UnitaryAlgebraSetting)
abbrev FiniteAdelicUnitGroupData : Type := UnitaryTraceComparison.FiniteAdelicUnits c.k c.B
def emb (x : FiniteAdelicUnitGroupData c) (y : c.B) : c.D.V := c.b.eV.symm ((x⁻¹).val * (1 ⊗ₜ[c.k] y))
def frm (β y y' : c.B) : ℚ := trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * β * y'))
structure Lat (β : c.B) (x : FiniteAdelicUnitGroupData c) (q : ℚ) : Prop where
  dens : ∀ w, ∃ y, w - emb c x y ∈ c.D.Λ
  ne : q ≠ 0
  int : ∀ y y', emb c x y ∈ c.D.Λ → emb c x y' ∈ c.D.Λ → ∃ n : ℤ, q * frm c β y y' = n
structure AbelianVarietyWithLevel₂ (i : Lev c.D) : Type 1 where
  X : AbS ℂ c.D.g
  ι : c.D.O →+* End X
  M : X.A.Modules
  inv : Inv M
  P : Fin (2 * c.D.g) → (Sp ℂ ⟶ X.A)
  Q : Fin i.r → (Sp ℂ ⟶ X.A)
variable {c} {i : Lev c.D}
abbrev ob (o : NaiveModuliObject₂ i ℂ) : AbelianVarietyWithLevel₂ c i :=
  ⟨o.X, o.ι, o.u.pol, o.u.pol_isInvertible, fun j => (o.u.P j).1, fun s => (o.Q s).1⟩
structure Pr0 (O : AbelianVarietyWithLevel₂ c i) (d : O.X.Lie) (ex : d.V →+ O.X.P ℂ) (β : c.B) (x : FiniteAdelicUnitGroupData c) (J : c.B →+ d.V) (q : ℚ) :
    Prop where
  exp : IsExp O.X d ex
  lat : Lat c β x q
  inj : Function.Injective J
  ker : ∀ y, ex (J y) = 0 ↔ emb c x y ∈ c.D.Λ
  onto : ∀ v, ex v = 0 → ∃ y, J y = v
  lin : ∀ (b : c.D.O) y, ex (J (y * (c.b.eO b).unop)) = orderActionOnPoints O.ι b (ex (J y))
  P : ∀ j y, emb c x y - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ → (ex (J y)).1 = O.P j
  Q : ∀ s y, emb c x y - i.x s ∈ c.D.Λ → (ex (J y)).1 = O.Q s
  weil : ∀ (m : ℕ) y y', 0 < m → m • emb c x y ∈ c.D.Λ → m • emb c x y' ∈ c.D.Λ →
    Lvc.W O.X O.M m (ex (J y)) (ex (J y')) (Complex.exp (2 * π * Complex.I * ((m * (q * frm c β y y') : ℚ) : ℂ)))
def uu (τ : c.Tri) : Fin c.D.N → ℂ := star τ.v ᵥ* c.I.ψ τ.β
abbrev aC (c : UnitaryAlgebraSetting) : ℂ := sC c.k c.I.φ (c.D.τ c.D.a)
abbrev aC' (c : UnitaryAlgebraSetting) : ℂ := sC c.k c.I.φ (c.D.τ c.D.a')
abbrev aB (c : UnitaryAlgebraSetting) : c.B := (c.b.eO c.D.a).unop
structure IsPeriodPresentation (O : AbelianVarietyWithLevel₂ c i) (d : O.X.Lie) (ex : d.V →+ O.X.P ℂ) (τ : c.Tri) (J : c.B →+ d.V) (q : ℚ)
    (κ : (Fin c.D.N → ℂ) →ₗ[ℂ] d.V) : Prop extends Pr0 O d ex τ.β τ.x J q where
  injectivePeriodPresentation : Function.Injective κ
  kap : ∀ y, J (y * aB c) - aC' c • J y = κ (uu τ ᵥ* c.I.ψ y)
def AbelianVarietyWithLevel₂.Iso (O O' : AbelianVarietyWithLevel₂ c i) (θ : Hom O.X O'.X) : Prop := IsIso (Hom.m θ) ∧ IsOrderLinearHom O.ι O'.ι θ ∧
  LocallyIsomorphicOnBase O.X (pb (Hom.m θ) O'.M) O.M ∧ (∀ j, O.P j ≫ Hom.m θ = O'.P j) ∧ ∀ s, O.Q s ≫ Hom.m θ = O'.Q s

def ExpCalc : Prop :=
  (∀ (g : ℕ) (X : AbS ℂ g) (d : X.Lie), ∃ ex, IsExp X d ex) ∧
  (∀ (g : ℕ) (X Y : AbS ℂ g) (d : X.Lie) (d' : Y.Lie) ex ex' (φ : Hom X Y) (D : d.V →ₗ[ℂ] d'.V),
    IsExp X d ex → IsExp Y d' ex' → Lie.IsDifferentialOf d d' φ D → ∀ v, ex' (D v) = Hom.app φ _ (ex v)) ∧
  ∀ (g : ℕ) (X : AbS ℂ g) (d : X.Lie) ex (v : d.V), IsExp X d ex →
    (∀ n : ℕ, 0 < n → ex ((n : ℂ)⁻¹ • v) = 0) → v = 0
def PresentationIsomorphism : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (O O' : AbelianVarietyWithLevel₂ c i) (θ : Hom O.X O'.X) (d : O.X.Lie) (d' : O'.X.Lie)
  ex ex' (D : d.V →ₗ[ℂ] d'.V) (τ : c.Tri) J q κ, O.Iso O' θ → Lie.IsDifferentialOf d d' θ D → IsExp O'.X d' ex' →
  IsPeriodPresentation O d ex τ J q κ → IsPeriodPresentation O' d' ex' τ (D.toAddMonoidHom.comp J) q (D.comp κ)
def PresentationOfUniformisation : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (p : c.ComplexInfiniteLevelPoint) (τ : c.Tri) (o : NaiveModuliObject₂ i ℂ) (d : o.X.Lie) ex,
  c.Un p τ → IsImageAtLevel₂ i p o → IsExp o.X d ex → ∃ J q κ, IsPeriodPresentation (ob o) d ex τ J q κ

def IsEquivalentThrough (i : Lev c.D) (β : c.B) (x : FiniteAdelicUnitGroupData c) (β' : c.B) (x' : FiniteAdelicUnitGroupData c) (γ : c.Bˣ) (r : ℚ) : Prop :=
  0 < r ∧ β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ) ∧ ∃ δ ∈ c.b.K i, UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x' * δ.1
def Cmp : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (O : AbelianVarietyWithLevel₂ c i) (d : O.X.Lie) ex (τ₀ τ' : c.Tri) J J' q q' κ',
  Pr0 O d ex τ₀.β τ₀.x J q → IsPeriodPresentation O d ex τ' J' q' κ' →
  ∃ (γ : c.Bˣ) (r : ℚ), IsEquivalentThrough i τ₀.β τ₀.x τ'.β τ'.x γ r ∧ ∀ y, J' (γ * y) = J y
def Cnt : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D), (∀ τ : c.Tri, ∃ q, Lat c τ.β τ.x q) →
  ∃ (A : Type) (_ : Countable A) (F : c.Tri → A), ∀ τ τ', F τ = F τ' → ∃ γ r, IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r
def One : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (β : c.Bˣ) x q γ r, Lat c β x q → IsEquivalentThrough i β x β x γ r → r = 1
def Disc : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (τ : c.Tri) q (R : ℝ), Lat c τ.β τ.x q →
  {γ : c.Bˣ | IsEquivalentThrough i τ.β τ.x τ.β τ.x γ 1 ∧ ∀ a b, ‖c.I.ψ γ a b‖ ≤ R}.Finite
def SpanPsi : Prop := ∀ c : UnitaryAlgebraSetting, Submodule.span ℂ (Set.range c.I.ψ) = ⊤
def PresentationTransport : Prop := ∀ (c : UnitaryAlgebraSetting) (i : Lev c.D) (O : AbelianVarietyWithLevel₂ c i) (d : O.X.Lie) ex (β β' : c.B) x x' J' q' γ r,
  IsEquivalentThrough i β x β' x' γ r → Pr0 O d ex β' x' J' q' → Pr0 O d ex β x (J'.comp (AddMonoidHom.mulLeft (γ : c.B))) (q' / r)

def val {A : SmallScheme₄} (s : Sp ℂ ⟶ A) (U : A.Opens) (φ : Γ(A, U)) : ℂ := if h : ⊤ ≤ s ⁻¹ᵁ U then evalAt s U h φ else 0
def CF {Z : Type} [TopologicalSpace Z] {A : SmallScheme₄} (s : Z → (Sp ℂ ⟶ A)) : Prop :=
  ∀ (z₀ : Z) (U : A.Opens), ⊤ ≤ s z₀ ⁻¹ᵁ U →
    (∀ᶠ z in 𝓝 z₀, ⊤ ≤ s z ⁻¹ᵁ U) ∧ ∀ φ, ContinuousAt (fun z => val (s z) U φ) z₀
def ContinuousFamilyCalculus : Prop := ∀ (Z : Type) [TopologicalSpace Z],
  (∀ (A A' : SmallScheme₄) (h : A ⟶ A') (s : Z → (Sp ℂ ⟶ A)), CF s → CF fun z => s z ≫ h) ∧
  ∀ (T : Type) [CommRing T] (σ : Z → (T →+* ℂ)), (∀ t, Continuous fun z => σ z t) → CF fun z => spm (σ z)
def TorsionFamilyRigidity : Prop := ∀ (Z : Type) [TopologicalSpace Z] [PreconnectedSpace Z] (T : Type) [CommRing T] [Algebra ℂ T]
  (g : ℕ) (X : AbS T g) (σ : Z → (T →+* ℂ)) (s s' : ∀ z, X.Pt (spm (σ z))) (m : ℕ), 0 < m →
  (∀ z, m • s z = 0) → (∀ z, m • s' z = 0) → CF (fun z => (s z).1) → CF (fun z => (s' z).1) →
  ∀ z₀, s z₀ = s' z₀ → ∀ z, s z = s' z
def WeilPairingConstantInFamilies : Prop := ∀ (Z : Type) [TopologicalSpace Z] [PreconnectedSpace Z] (T : Type) [CommRing T] [Algebra ℂ T]
  [IsNoetherianRing T] (g : ℕ) (X : AbS T g) (M : X.A.Modules) (σ : Z → (T →ₐ[ℂ] ℂ)) (Y : Z → AbS ℂ g)
  (gA : ∀ z, (Y z).A ⟶ X.A) (M' : ∀ z, (Y z).A.Modules) (x y : ∀ z, (Y z).P ℂ) (m : ℕ), 0 < m → Inv M →
  (∀ z, IsBC (σ z).toRingHom X (Y z) (gA z)) → (∀ z, Nonempty (pb (gA z) M ≅ M' z)) →
  (∀ z, m • x z = 0) → (∀ z, m • y z = 0) → CF (fun z => (x z).1 ≫ gA z) → CF (fun z => (y z).1 ≫ gA z) →
  ∀ z₀ w, Lvc.W (Y z₀) (M' z₀) m (x z₀) (y z₀) w → ∀ z, Lvc.W (Y z) (M' z) m (x z) (y z) w

def ChartLoc : Prop := ∀ (T T' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Algebra T T']
  [IsScalarTower ℂ T T'] (f : T) [IsLocalization.Away f T'] (n : ℕ) (σ₀ : T →ₐ[ℂ] ℂ) (σ₀' : T' →ₐ[ℂ] ℂ),
  (∀ t, σ₀' (algebraMap T T' t) = σ₀ t) → Chart T n σ₀ → ∀ c' : Chart T' n σ₀',
  ∃ (c₁ : Chart T n σ₀) (w : (Fin n → ℂ) → Fin n → ℂ), DifferentiableOn ℂ w (Metric.ball 0 c₁.r) ∧
    ∀ z ∈ Metric.ball 0 c₁.r, w z ∈ Metric.ball 0 c'.r ∧ ∀ t, c'.σ (w z) (algebraMap T T' t) = c₁.σ z t
def Shrink : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] (n : ℕ) (σ₀ : T →ₐ[ℂ] ℂ) (c₀ : Chart T n σ₀) (r : ℝ),
  0 < r → r ≤ c₀.r → ∃ c₁ : Chart T n σ₀, c₁.r = r ∧ c₁.σ = c₀.σ
def Norm : Prop := ∀ (n N : ℕ) (I : Type) [Fintype I] (S : Set (Matrix (Fin N) (Fin N) ℂ)) (r : ℝ)
  (u : (Fin n → ℂ) → Fin N → ℂ) (M : (Fin n → ℂ) → Matrix (Fin N) I ℂ), 0 < r → Submodule.span ℂ S = ⊤ →
  u 0 ≠ 0 → M 0 ≠ 0 → (∀ Y ∈ S, DifferentiableOn ℂ (fun z => (u z ᵥ* Y) ᵥ* M z) (Metric.ball 0 r)) →
  ∃ (r' : ℝ) (s : (Fin n → ℂ) → ℂ), 0 < r' ∧ r' ≤ r ∧ (∀ z ∈ Metric.ball 0 r', s z ≠ 0) ∧
    DifferentiableOn ℂ (fun z => s z • u z) (Metric.ball 0 r') ∧
    ∀ a b, DifferentiableOn ℂ (fun z => (s z)⁻¹ * M z a b) (Metric.ball 0 r')
def NormDet : Prop := ∀ (n N : ℕ) (S : Set (Matrix (Fin N) (Fin N) ℂ)) (r : ℝ)
  (u : (Fin n → ℂ) → Fin N → ℂ) (M : (Fin n → ℂ) → Matrix (Fin N) (Fin N) ℂ), 0 < N → 0 < r →
  Submodule.span ℂ S = ⊤ → u 0 ≠ 0 → (M 0).det ≠ 0 →
  (∀ Y ∈ S, DifferentiableOn ℂ (fun z => (u z ᵥ* Y) ᵥ* M z) (Metric.ball 0 r)) →
  ∃ (r' : ℝ) (s : (Fin n → ℂ) → ℂ), 0 < r' ∧ r' ≤ r ∧ (∀ z ∈ Metric.ball 0 r', s z ≠ 0 ∧ s z ^ N = (M z).det) ∧
    DifferentiableOn ℂ (fun z => s z • u z) (Metric.ball 0 r')
def FreeLoc : Prop := ∀ (T : Type) [CommRing T] (V : Type) [AddCommGroup V] [Module T V] [Module.Finite T V]
  [Module.Projective T V] (g : ℕ) (σ : T →+* ℂ), (∀ 𝔭 : PrimeSpectrum T, Module.rankAtStalk V 𝔭 = g) →
  ∃ f : T, σ f ≠ 0 ∧ Nonempty (Module.Basis (Fin g) (Localization.Away f) (Localization.Away f ⊗[T] V))
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
section
variable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
theorem h_conj (hH : Hᴴ = H) (x y : Fin N → ℂ) : star (star x ⬝ᵥ (H *ᵥ y)) = star y ⬝ᵥ (H *ᵥ x) := by
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH, ← Matrix.dotProduct_mulVec]
theorem lor_perp (hH : Hᴴ = H) {v₀ v y : Fin N → ℂ}
    (hp : ∀ y : Fin N → ℂ, y ≠ 0 → star v₀ ⬝ᵥ (H *ᵥ y) = 0 → (star y ⬝ᵥ (H *ᵥ y)).re < 0)
    (hv : 0 < (star v ⬝ᵥ (H *ᵥ v)).re) (hy : y ≠ 0) (ho : star v ⬝ᵥ (H *ᵥ y) = 0) :
    (star y ⬝ᵥ (H *ᵥ y)).re < 0 := by
  by_contra hn
  push Not at hn
  set a := star v₀ ⬝ᵥ (H *ᵥ v) with ha
  set b := star v₀ ⬝ᵥ (H *ᵥ y) with hb
  have ho' : star y ⬝ᵥ (H *ᵥ v) = 0 := by rw [← h_conj hH, ho, star_zero]
  have h0 : star v₀ ⬝ᵥ (H *ᵥ (b • v - a • y)) = 0 := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, ← ha, ← hb, smul_eq_mul]
    ring
  by_cases hw : b • v - a • y = 0
  · have h1 : star v ⬝ᵥ (H *ᵥ (b • v - a • y)) = 0 := by rw [hw]; simp
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, ho, smul_eq_mul,
      mul_zero, sub_zero] at h1
    have hv0 : star v ⬝ᵥ (H *ᵥ v) ≠ 0 := fun h => by rw [h] at hv; simp at hv
    have hb0 : b = 0 := (mul_eq_zero.1 h1).resolve_right hv0
    rw [hb0, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at hw
    have := hp v (fun h => hv0 (by rw [h]; simp)) (hw.resolve_right hy)
    linarith
  · have h2 := hp _ hw h0
    have e : star (b • v - a • y) ⬝ᵥ (H *ᵥ (b • v - a • y)) =
        (Complex.normSq b : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) + (Complex.normSq a : ℂ) * (star y ⬝ᵥ (H *ᵥ y)) := by
      simp only [star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
        sub_dotProduct, smul_dotProduct, ho, ho', smul_eq_mul, ← Complex.mul_conj, Complex.star_def]
      ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h2
    have := mul_nonneg (Complex.normSq_nonneg b) hv.le
    have := mul_nonneg (Complex.normSq_nonneg a) hn
    linarith
end
variable {c : UnitaryAlgebraSetting}
theorem psi_mul_inv (γ : c.Bˣ) : c.I.ψ γ * c.I.ψ (γ⁻¹ : c.Bˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
theorem psi_inv_mul (γ : c.Bˣ) : c.I.ψ (γ⁻¹ : c.Bˣ) * c.I.ψ γ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
theorem psi_star (y : c.B) : c.I.ψ (star y) = (c.I.ψ y)ᴴ := c.I.arch.2 y
theorem psi_rat (r : ℚ) : c.I.ψ (algebraMap c.k c.B r) = Matrix.scalar _ (r : ℂ) := by
  rw [c.I.arch.1, map_ratCast]
theorem herm (τ : c.Tri) : (c.I.ψ τ.β)ᴴ = c.I.ψ τ.β := by rw [← psi_star, τ.herm]
theorem herm_inv (τ : c.Tri) : (c.I.ψ (τ.β⁻¹ : c.Bˣ))ᴴ = c.I.ψ (τ.β⁻¹ : c.Bˣ) := by
  rw [← psi_star, Units.val_inv_eq_inv_val, star_inv₀, τ.herm]
def NegTransposeInverseForm (τ : c.Tri) : Matrix (Fin c.D.N) (Fin c.D.N) ℂ := -(c.I.ψ (τ.β⁻¹ : c.Bˣ))ᵀ
def vv (τ : c.Tri) (u : Fin c.D.N → ℂ) : Fin c.D.N → ℂ := star (u ᵥ* c.I.ψ (τ.β⁻¹ : c.Bˣ))
theorem star_vv_vecMul (τ : c.Tri) (u) : star (vv τ u) ᵥ* c.I.ψ τ.β = u := by
  rw [vv, star_star, Matrix.vecMul_vecMul, psi_inv_mul, Matrix.vecMul_one]
theorem triple_vector_apply_eq (τ : c.Tri) : vv τ (uu τ) = τ.v := by
  rw [vv, uu, Matrix.vecMul_vecMul, psi_mul_inv, Matrix.vecMul_one, star_star]
theorem dotProduct_negTransposeInverseForm (τ : c.Tri) (u y) : star y ⬝ᵥ (NegTransposeInverseForm τ *ᵥ u) = -(star (vv τ u) ⬝ᵥ (c.I.ψ τ.β *ᵥ vv τ y)) := by
  rw [Matrix.dotProduct_mulVec (star (vv τ u)), star_vv_vecMul, NegTransposeInverseForm, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_transpose,
    vv, Matrix.star_vecMul, herm_inv, Matrix.dotProduct_mulVec, dotProduct_comm]
theorem neg_iff (τ : c.Tri) (u) : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm τ) ↔ 0 < (star (vv τ u) ⬝ᵥ (c.I.ψ τ.β *ᵥ vv τ u)).re := by
  show (star u ⬝ᵥ (NegTransposeInverseForm τ *ᵥ u)).re < 0 ↔ _
  rw [dotProduct_negTransposeInverseForm, Complex.neg_re, neg_lt_zero]
theorem uu_mem_neg (τ : c.Tri) : uu τ ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm τ) := by rw [neg_iff, triple_vector_apply_eq]; exact τ.line
theorem neg_ne {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} {u} (h : u ∈ UnitarySimilitudeShimura.Neg Q) : u ≠ 0 := by
  rintro rfl; simp [UnitarySimilitudeShimura.Neg] at h
theorem uu_ne_zero (τ : c.Tri) : uu τ ≠ 0 := neg_ne (uu_mem_neg τ)
theorem neg_smul' {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} {u} (h : u ∈ UnitarySimilitudeShimura.Neg Q) {s : ℂ} (hs : s ≠ 0) :
    s • u ∈ UnitarySimilitudeShimura.Neg Q := by
  have e : star (s • u) ⬝ᵥ (Q *ᵥ (s • u)) = (Complex.normSq s : ℂ) * (star u ⬝ᵥ (Q *ᵥ u)) := by
    simp only [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Complex.mul_conj,
      Complex.star_def]; ring
  show (_ : ℂ).re < 0
  rw [e, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.2 hs) h
theorem lor (τ : c.Tri) : UnitarySimilitudeShimura.Lor (NegTransposeInverseForm τ) := by
  refine ⟨?_, uu τ, uu_mem_neg τ, fun y hy h => ?_⟩
  · have := herm_inv τ
    rw [NegTransposeInverseForm]; refine Matrix.IsHermitian.neg (Matrix.IsHermitian.transpose this)
  · rw [dotProduct_negTransposeInverseForm, triple_vector_apply_eq, neg_eq_zero] at h
    have h2 : star τ.v ⬝ᵥ (c.I.ψ τ.β *ᵥ vv τ y) = 0 := by rw [← h_conj (herm τ), h, star_zero]
    have := τ.perp _ (fun e => hy (by rw [← star_vv_vecMul τ y, e]; simp)) h2
    rw [dotProduct_negTransposeInverseForm, Complex.neg_re]; linarith
def mkT (τ : c.Tri) (u : Fin c.D.N → ℂ) (h : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm τ)) : c.Tri where
  β := τ.β
  v := vv τ u
  x := τ.x
  herm := τ.herm
  line := (neg_iff τ u).1 h
  perp := fun _ hy ho => lor_perp (herm τ) τ.perp ((neg_iff τ u).1 h) hy ho
  defn := τ.defn
  sim := τ.sim
theorem uu_mkT (τ : c.Tri) (u h) : uu (mkT τ u h) = u := star_vv_vecMul τ u
theorem psi_rel {β β' : c.B} {γ : c.Bˣ} {r : ℚ} (h : β = algebraMap c.k c.B r * (star (γ : c.B) * β' * γ)) :
    c.I.ψ β = (r : ℂ) • ((c.I.ψ γ)ᴴ * c.I.ψ β' * c.I.ψ γ) := by
  rw [h, map_mul, psi_rat, map_mul, map_mul, psi_star, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
theorem uu_eq_smul_of_conj {τ τ' : c.Tri} {γ : c.Bˣ} {r : ℚ}
    (h : (τ.β : c.B) = algebraMap c.k c.B r * (star (γ : c.B) * τ'.β * γ)) :
    uu τ = (r : ℂ) • (star (c.I.ψ γ *ᵥ τ.v) ᵥ* c.I.ψ τ'.β ᵥ* c.I.ψ γ) := by
  rw [uu, psi_rel h, Matrix.star_mulVec, Matrix.vecMul_smul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]
theorem vecMul_cancel (γ : c.Bˣ) {u u' : Fin c.D.N → ℂ} (h : u ᵥ* c.I.ψ γ = u' ᵥ* c.I.ψ γ) : u = u' := by
  have := congrArg (· ᵥ* c.I.ψ (γ⁻¹ : c.Bˣ)) h
  simpa only [Matrix.vecMul_vecMul, psi_mul_inv, Matrix.vecMul_one] using this
variable (i : Lev c.D)
def IsSameLevelPoint (τ τ' : c.Tri) : Prop :=
  ∃ γ r, IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r ∧ ∃ s : ℂ, uu τ = s • (uu τ' ᵥ* c.I.ψ γ)
theorem hom_of {τ τ' : c.Tri} {γ r} (h : IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r) {s : ℂ}
    (hs : uu τ = s • (uu τ' ᵥ* c.I.ψ γ)) : ∃ δ ∈ i.K, ∃ lam, τ.Hom τ' γ lam (c.b.eG δ).1 := by
  obtain ⟨h0, h1, δ, ⟨δ', hδ, rfl⟩, h2⟩ := h
  refine ⟨δ', hδ, star (s / r), ⟨r, h0, h1⟩, ?_, h2⟩
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [uu_eq_smul_of_conj h1, uu] at hs
  simp only [← Matrix.smul_vecMul] at hs
  have h3 := vecMul_cancel γ hs
  have h4 := congrArg (fun w => star ((r : ℂ)⁻¹ • w)) (vecMul_cancel τ'.β h3)
  simp only [smul_smul, inv_mul_cancel₀ hr, one_smul, star_star, star_smul] at h4
  rw [h4, div_eq_inv_mul]
theorem isSameLevelPoint_iff {τ τ' : c.Tri} : IsSameLevelPoint i τ τ' ↔ ∃ δ ∈ i.K, ∃ γ lam, τ.Hom τ' γ lam (c.b.eG δ).1 := by
  constructor
  · rintro ⟨γ, r, h, s, hs⟩
    obtain ⟨δ, h1, lam, h2⟩ := hom_of i h hs
    exact ⟨δ, h1, γ, lam, h2⟩
  · rintro ⟨δ, hδ, γ, lam, ⟨r, h0, h1⟩, h2, h3⟩
    refine ⟨γ, r, ⟨h0, h1, _, ⟨δ, hδ, rfl⟩, h3⟩, r * star lam, ?_⟩
    rw [uu_eq_smul_of_conj h1, h2, star_smul, Matrix.smul_vecMul, Matrix.smul_vecMul, smul_smul, uu]
theorem neg_rel {τ τ' : c.Tri} {γ r} (h : IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r) : uu τ' ᵥ* c.I.ψ γ ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm τ) := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hv : vv τ (uu τ' ᵥ* c.I.ψ γ) = (r : ℂ)⁻¹ • (c.I.ψ (γ⁻¹ : c.Bˣ) *ᵥ τ'.v) := by
    apply star_injective
    apply vecMul_cancel τ.β
    rw [star_vv_vecMul, psi_rel h.2.1, star_smul, Matrix.star_mulVec, Matrix.smul_vecMul, Matrix.vecMul_smul, smul_smul,
      Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, psi_mul_inv,
      uu, Matrix.vecMul_vecMul]
    simp [hr]
  rw [neg_iff, Matrix.dotProduct_mulVec, star_vv_vecMul, hv, dotProduct_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, psi_mul_inv, Matrix.vecMul_one, uu, ← Matrix.dotProduct_mulVec, smul_eq_mul,
    show ((r : ℂ))⁻¹ = ((r⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  exact mul_pos (inv_pos.2 (by exact_mod_cast h.1)) τ'.line
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical Real
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
structure Hy : Prop where
  ec : ExpCalc
  pi : PresentationIsomorphism
  po : PresentationOfUniformisation
  cmp : Cmp
  cnt : Cnt
  one : One
  disc : Disc
  span : SpanPsi
  ph : PresentationTransport
  cf : ContinuousFamilyCalculus
  tors : TorsionFamilyRigidity
  weil : WeilPairingConstantInFamilies
  cl : ChartLoc
  shrinkHypothesis : Shrink
  nrm : Norm
  nd : NormDet
  fl : FreeLoc
  per : UniformisationInFamilies
  uniformisationExists₄ : UniformisationExists₂
  unsurj : UniformisationSurjective₃
  uniff : UnIff
  ent : Entry
  lv : LevelStructureCalculus
  rc : RelCalc
  ob : ModuliObjectBaseChange
variable {c : UnitaryAlgebraSetting} {i : Lev c.D}
theorem rat_comm (r : ℚ) (y : c.B) : algebraMap c.k c.B r * y = y * algebraMap c.k c.B r := Algebra.commutes _ _
theorem IsEquivalentThrough.refl (β : c.B) (x : FiniteAdelicUnitGroupData c) : IsEquivalentThrough i β x β x 1 1 :=
  ⟨one_pos, by simp, 1, one_mem _, by simp⟩
theorem IsEquivalentThrough.symm {β β' : c.B} {x x' γ r} (h : IsEquivalentThrough i β x β' x' γ r) : IsEquivalentThrough i β' x' β x γ⁻¹ r⁻¹ := by
  obtain ⟨h0, h1, δ, hδ, h2⟩ := h
  refine ⟨inv_pos.2 h0, ?_, δ⁻¹, inv_mem hδ, ?_⟩
  · have hr : (r : c.k) ≠ 0 := by exact_mod_cast h0.ne'
    have h3 : star ((γ⁻¹ : c.Bˣ) : c.B) * star (γ : c.B) = 1 := by rw [← star_mul, Units.mul_inv, star_one]
    rw [h1, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul, Rat.cast_inv,
      inv_mul_cancel₀ hr, one_smul, ← mul_assoc, ← mul_assoc, h3, one_mul, Units.mul_inv_cancel_right]
  · rw [map_inv, InvMemClass.coe_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_inv_cancel_right]
theorem IsEquivalentThrough.trans {β β' β'' : c.B} {x x' x'' γ r γ' r'} (h : IsEquivalentThrough i β x β' x' γ r) (h' : IsEquivalentThrough i β' x' β'' x'' γ' r') :
    IsEquivalentThrough i β x β'' x'' (γ' * γ) (r * r') := by
  obtain ⟨h0, h1, δ, hδ, h2⟩ := h
  obtain ⟨h0', h1', δ', hδ', h2'⟩ := h'
  refine ⟨mul_pos h0 h0', ?_, δ' * δ, mul_mem hδ' hδ, ?_⟩
  · rw [h1, h1']
    simp only [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul, Rat.cast_mul, Units.val_mul, star_mul,
      mul_assoc, mul_comm (r' : c.k)]
  · rw [map_mul, mul_assoc, h2, ← mul_assoc, h2', MulMemClass.coe_mul, mul_assoc]
variable (i) in
def cls : Setoid c.Tri where
  r τ τ' := ∃ γ r, IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r
  iseqv := ⟨fun _ => ⟨_, _, IsEquivalentThrough.refl _ _⟩, fun ⟨_, _, h⟩ => ⟨_, _, h.symm⟩,
    fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.trans h'⟩⟩
variable (i) in
abbrev TripleClasses₂ : Type := Quotient (cls i)
variable (i) in
def GG (τ : c.Tri) : Subgroup c.Bˣ where
  carrier := {γ | IsEquivalentThrough i τ.β τ.x τ.β τ.x γ 1}
  one_mem' := IsEquivalentThrough.refl _ _
  mul_mem' := fun ha hb => by simpa using IsEquivalentThrough.trans hb ha
  inv_mem' := fun ha => by simpa using IsEquivalentThrough.symm ha
variable (c) in
def tr : c.Bˣ →* GL (Fin c.D.N) ℂ where
  toFun γ := ⟨(c.I.ψ (γ⁻¹ : c.Bˣ))ᵀ, (c.I.ψ γ)ᵀ, by rw [← Matrix.transpose_mul, psi_mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, psi_inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [Matrix.transpose_mul])
theorem tr_mulVec (γ : c.Bˣ) (u) : (tr c γ).val *ᵥ u = u ᵥ* c.I.ψ (γ⁻¹ : c.Bˣ) := Matrix.mulVec_transpose _ _
theorem tr_fix {τ : c.Tri} {γ} (h : γ ∈ GG i τ) : (tr c γ).valᴴ * NegTransposeInverseForm τ * (tr c γ).val = NegTransposeInverseForm τ := by
  have h1 : (τ.β : c.B) = star (γ : c.B) * τ.β * γ := by simpa using h.2.1
  have h2 : ((τ.β⁻¹ : c.Bˣ) : c.B) = (γ⁻¹ : c.Bˣ) * (τ.β⁻¹ : c.Bˣ) * star ((γ⁻¹ : c.Bˣ) : c.B) := by
    simp only [Units.val_inv_eq_inv_val]
    conv_lhs => rw [h1]
    simp [mul_assoc]
  show ((c.I.ψ (γ⁻¹ : c.Bˣ))ᵀ)ᴴ * NegTransposeInverseForm τ * (c.I.ψ (γ⁻¹ : c.Bˣ))ᵀ = NegTransposeInverseForm τ
  rw [NegTransposeInverseForm]
  conv_rhs => rw [h2, map_mul, map_mul, psi_star]
  simp only [Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rfl
theorem eq_one_of_rationalUnit_eq_one {γ : c.Bˣ} (h : (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : FiniteAdelicUnitGroupData c) = 1) : γ = 1 := by
  have h1 : (Algebra.TensorProduct.includeRight (R := c.k) (A := Ad c.k) (B := c.B)) γ = 1 := congrArg Units.val h
  have hn : Function.Injective (algebraMap c.k (Ad c.k)) := by
    obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_maximal (𝓞 c.k)
    have : Nontrivial (Ad c.k) := (ev (⟨𝔭, h𝔭.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h𝔭
      (RingOfIntegers.not_isField c.k)⟩ : Pl c.k)).toRingHom.domain_nontrivial
    exact (algebraMap c.k (Ad c.k)).injective
  exact Units.ext (Algebra.TensorProduct.includeRight_injective hn (h1.trans (map_one _).symm))
variable (c i) in
structure PeriodMapSetting₂ : Type 1 where
  R : Type
  [cr : CommRing R]
  s₀ : 𝓞 c.k →+* R
  S : Sh i s₀
  ρ : R →+* ℂ
  Y : SmallScheme₄
  f : Y ⟶ Sp ℂ
  a : Y ⟶ S.X
  inj : Function.Injective ρ
  hs : ρ.comp s₀ = sC c.k c.I.φ
  ok : i.Ok s₀
  pb : IsPullback a f S.f (spm ρ)
attribute [instance] PeriodMapSetting₂.cr
namespace PeriodMapSetting₂
variable (E : PeriodMapSetting₂ c i)
include E in
theorem dis : IsUnit (sC c.k c.I.φ c.D.dis) := by rw [← E.hs]; exact E.ok.2.2.map E.ρ
def Rep (τ : c.Tri) (y : Sp ℂ ⟶ E.Y) : Prop := y ≫ E.f = 𝟙 _ ∧
  ∃ (p : c.ComplexInfiniteLevelPoint) (o : NaiveModuliObject₂ i ℂ), c.Un p τ ∧ IsImageAtLevel₂ i p o ∧ y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o
theorem ext {T : SmallScheme₄} {y y' : T ⟶ E.Y} (h : y ≫ E.f = y' ≫ E.f) (h' : y ≫ E.a ≫ E.S.c = y' ≫ E.a ≫ E.S.c) :
    y = y' := by
  have := E.S.cl
  exact E.pb.hom_ext ((cancel_mono E.S.c).1 (by simpa using h')) h
theorem rep_ex (hy : Hy) (τ : c.Tri) : ∃ y, E.Rep τ y := by
  obtain ⟨p, hp⟩ := hy.unsurj c τ
  obtain ⟨o, ho⟩ := hy.ent _ _ ℂ _ i p
  have h1 : o.Adm (E.ρ.comp E.s₀) := by rw [E.hs]; exact ((hy.lv _ _ ℂ _ i E.dis).1 o).2 ⟨p, ho⟩
  obtain ⟨x, hx⟩ := (E.S.adm E.ρ o E.inj).2 h1
  have h2 : x ≫ E.S.f = 𝟙 _ ≫ spm E.ρ := by rw [← Category.assoc, hx, E.S.pt_over, Category.id_comp]
  exact ⟨E.pb.lift x _ h2, E.pb.lift_snd _ _ _, p, o, hp, ho, by rw [E.pb.lift_fst_assoc, hx]⟩
theorem adm (hy : Hy) {x : Sp ℂ ⟶ E.S.X} {o : NaiveModuliObject₂ i ℂ} (h : x ≫ E.S.c = E.S.pt E.ρ o) :
    ∃ (p : c.ComplexInfiniteLevelPoint) (τ : c.Tri), c.Un p τ ∧ IsImageAtLevel₂ i p o := by
  have h1 := (E.S.adm E.ρ o E.inj).1 ⟨x, h⟩
  rw [E.hs] at h1
  obtain ⟨p, hp⟩ := ((hy.lv _ _ ℂ _ i E.dis).1 o).1 h1
  obtain ⟨τ, hτ⟩ := hy.uniformisationExists₄ c p
  exact ⟨p, τ, hτ, hp⟩
theorem rep_of (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h : y ≫ E.f = 𝟙 _) {o : NaiveModuliObject₂ i ℂ}
    (ho : y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o) : ∃ τ, E.Rep τ y := by
  obtain ⟨p, τ, h1, h2⟩ := E.adm hy (x := y ≫ E.a) ((Category.assoc _ _ _).trans ho)
  exact ⟨τ, h, p, o, h1, h2, ho⟩
theorem rep_surj (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h : y ≫ E.f = 𝟙 _) : ∃ τ, E.Rep τ y := by
  obtain ⟨o, ho⟩ := E.S.pt_surj E.ρ (y ≫ E.a ≫ E.S.c) (by
    rw [Category.assoc, Category.assoc, E.pb.w, ← Category.assoc, h, Category.id_comp])
  exact E.rep_of hy h ho.symm
theorem rep_iff (hy : Hy) {τ τ' : c.Tri} {y y'} (h : E.Rep τ y) (h' : E.Rep τ' y') : y = y' ↔ IsSameLevelPoint i τ τ' := by
  obtain ⟨h0, p, o, h1, h2, h3⟩ := h
  obtain ⟨h0', p', o', h1', h2', h3'⟩ := h'
  have e : y = y' ↔ o'.Iso o := by
    rw [← E.S.pt_iff E.ρ, ← h3, ← h3']
    exact ⟨fun h => by rw [h], fun h => E.ext (h0.trans h0'.symm) h.symm⟩
  rw [e, (hy.lv _ _ ℂ _ i E.dis).2.2 p' p o' o h2' h2, isSameLevelPoint_iff]
  exact exists_congr fun δ => and_congr_right fun _ => (hy.uniff c).1 p p' τ τ' δ h1 h1'
theorem rep_of_isSameLevelPoint (hy : Hy) {τ τ' : c.Tri} {y} (h : E.Rep τ' y) (hk : IsSameLevelPoint i τ τ') : E.Rep τ y := by
  obtain ⟨y', h'⟩ := E.rep_ex hy τ
  rwa [← (E.rep_iff hy h' h).2 hk]
theorem exists_lat_of_rep (hy : Hy) {τ : c.Tri} {y} (h : E.Rep τ y) : ∃ q, Lat c τ.β τ.x q := by
  obtain ⟨-, p, o, h1, h2, -⟩ := h
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ _ o.X
  obtain ⟨ex, he⟩ := hy.ec.1 _ _ d
  obtain ⟨J, q, κ, h⟩ := hy.po c i p τ o d ex h1 h2 he
  exact ⟨q, h.lat⟩
include E in
theorem lat (hy : Hy) (τ : c.Tri) : ∃ q, Lat c τ.β τ.x q := (E.rep_ex hy τ).elim fun _ h => E.exists_lat_of_rep hy h
include E in
theorem free (hy : Hy) {τ : c.Tri} {γ r} (h : IsEquivalentThrough i τ.β τ.x τ.β τ.x γ r) {s : ℂ}
    (hs : uu τ = s • (uu τ ᵥ* c.I.ψ γ)) : γ = 1 := by
  obtain ⟨δ, hδ, lam, h1⟩ := hom_of i h hs
  obtain ⟨p, hp⟩ := hy.unsurj c τ
  have h2 := ((hy.uniff c).1 p p τ τ δ hp hp).2 ⟨γ, lam, h1⟩
  have h3 := (hy.rc _ _ ℂ _).2.2.2.2.2 i δ p hδ h2
  have h4 := h1.2.2
  rw [h3, map_one, OneMemClass.coe_one, mul_one, mul_eq_right] at h4
  exact eq_one_of_rationalUnit_eq_one h4
end PeriodMapSetting₂
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting} {i : Lev c.D}
theorem prop_of {N : ℕ} [NeZero N] {W : Type} [AddCommGroup W] [Module ℂ W] {S : Set (Matrix (Fin N) (Fin N) ℂ)}
    (hS : Submodule.span ℂ S = ⊤) {κ κ' : (Fin N → ℂ) →ₗ[ℂ] W} (hκ : Function.Injective κ) {u u' : Fin N → ℂ}
    (hu : u ≠ 0) (h : ∀ Y ∈ S, κ (u ᵥ* Y) = κ' (u' ᵥ* Y)) : ∃ s : ℂ, u = s • u' ∧ κ' = s • κ := by
  have h1 : ∀ Y, κ (u ᵥ* Y) = κ' (u' ᵥ* Y) := fun Y => by
    have hY : Y ∈ Submodule.span ℂ S := hS ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem Y hY => exact h Y hY
    | zero => simp
    | add a b _ _ ha hb => simp only [Matrix.vecMul_add, map_add, ha, hb]
    | smul s a _ ha => simp only [Matrix.vecMul_smul, map_smul, ha]
  have e : ∀ (w : Fin N → ℂ) a (t : Fin N → ℂ), w ᵥ* (Matrix.of fun a' b => if a' = a then t b else 0) = w a • t :=
    fun w a t => by ext b; simp [Matrix.vecMul, dotProduct]
  have h2 : ∀ a t, u a • κ t = u' a • κ' t := fun a t => by
    have := h1 (Matrix.of fun a' b => if a' = a then t b else 0)
    rwa [e, e, map_smul, map_smul] at this
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 hu
  have h1ne : κ 1 ≠ 0 := fun h => one_ne_zero (hκ (h.trans (map_zero κ).symm))
  have ha' : u' a₀ ≠ 0 := fun h => by
    have := h2 a₀ 1
    rw [h, zero_smul, smul_eq_zero] at this
    exact this.elim ha h1ne
  have h3 : κ' = (u a₀ / u' a₀) • κ := LinearMap.ext fun t => by
    rw [LinearMap.smul_apply, div_eq_inv_mul, mul_smul, h2, smul_smul, inv_mul_cancel₀ ha', one_smul]
  refine ⟨_, funext fun a => ?_, h3⟩
  have := h2 a 1
  rw [h3, LinearMap.smul_apply, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at this
  rw [this.resolve_right h1ne, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem addHom_inv_natCast_mul {W : Type} [AddCommGroup W] [Module ℂ W] (J : c.B →+ W) (n : ℕ) (hn : 0 < n) (y : c.B) :
    J (algebraMap c.k c.B (n : c.k)⁻¹ * y) = (n : ℂ)⁻¹ • J y := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : c.k) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_inv_smul_iff₀ h1, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Algebra.smul_def, ← Nat.cast_smul_eq_nsmul c.k,
    smul_smul, mul_inv_cancel₀ h2, one_smul]
variable {O : AbelianVarietyWithLevel₂ c i} {d : O.X.Lie} {ex : d.V →+ O.X.P ℂ} {J J' : c.B →+ d.V} {q q' : ℚ} {τ τ' : c.Tri}
  {κ κ' : (Fin c.D.N → ℂ) →ₗ[ℂ] d.V}
theorem Pr0.da (hy : Hy) {β x} (h : Pr0 O d ex β x J q) {Da} (hD : Lie.IsDifferentialOf d d (End.h (O.ι c.D.a)) Da) (y) :
    J (y * aB c) = Da (J y) := by
  rw [← sub_eq_zero]
  refine hy.ec.2.2 _ _ d ex _ h.exp fun n hn => ?_
  rw [smul_sub, ← map_smul Da, ← addHom_inv_natCast_mul J n hn, ← addHom_inv_natCast_mul J n hn, map_sub, ← mul_assoc, h.lin,
    hy.ec.2.1 _ _ _ d d ex ex _ Da h.exp h.exp hD, sub_self]
theorem IsPeriodPresentation.hom (hy : Hy) (h : IsPeriodPresentation O d ex τ' J' q' κ') {γ r} (e : IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r)
    (hu : uu τ = uu τ' ᵥ* c.I.ψ γ) : IsPeriodPresentation O d ex τ (J'.comp (AddMonoidHom.mulLeft (γ : c.B))) (q' / r) κ' where
  toPr0 := hy.ph c i O d ex _ _ _ _ _ _ γ r e h.toPr0
  injectivePeriodPresentation := h.injectivePeriodPresentation
  kap y := by
    show J' (γ * (y * aB c)) - aC' c • J' (γ * y) = _
    rw [← mul_assoc, h.kap, hu, map_mul, Matrix.vecMul_vecMul]
theorem IsPeriodPresentation.smul {u hu} (h : IsPeriodPresentation O d ex (mkT τ u hu) J q κ) {s : ℂ} (hs : s ≠ 0) :
    IsPeriodPresentation O d ex (mkT τ (s • u) (neg_smul' hu hs)) J q (s⁻¹ • κ) where
  toPr0 := h.toPr0
  injectivePeriodPresentation := fun a b e => h.injectivePeriodPresentation (smul_right_injective _ (inv_ne_zero hs) e)
  kap y := by
    rw [h.kap, uu_mkT, uu_mkT, Matrix.smul_vecMul, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hs,
      one_smul]
theorem Pr0.ext (hy : Hy) (h : Pr0 O d ex τ.β τ.x J q) (h' : IsPeriodPresentation O d ex τ' J' q' κ') :
    ∃ u hu, IsPeriodPresentation O d ex (mkT τ u hu) J q κ' := by
  obtain ⟨γ, r, e, hJ⟩ := hy.cmp c i O d ex τ τ' J J' q q' κ' h h'
  refine ⟨_, neg_rel i e, h, h'.injectivePeriodPresentation, fun y => ?_⟩
  rw [← hJ, ← hJ, ← mul_assoc, h'.kap, uu_mkT, map_mul, Matrix.vecMul_vecMul]
theorem IsPeriodPresentation.cmp (hy : Hy) (h : IsPeriodPresentation O d ex τ J q κ) (h' : IsPeriodPresentation O d ex τ' J' q' κ') :
    ∃ γ r, IsEquivalentThrough i τ.β τ.x τ'.β τ'.x γ r ∧ ∃ s : ℂ, uu τ = s • (uu τ' ᵥ* c.I.ψ γ) ∧ κ' = s • κ := by
  obtain ⟨γ, r, e, hJ⟩ := hy.cmp c i O d ex τ τ' J J' q q' κ' h.toPr0 h'
  refine ⟨γ, r, e, prop_of (hy.span c) h.injectivePeriodPresentation (uu_ne_zero τ) ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [← h.kap, ← hJ, ← hJ, ← mul_assoc, h'.kap, map_mul, Matrix.vecMul_vecMul]
namespace PeriodMapSetting₂
variable (E : PeriodMapSetting₂ c i)
include E in
theorem uniq (hy : Hy) (h : IsPeriodPresentation O d ex τ J q κ) (h' : IsPeriodPresentation O d ex τ J' q' κ') : κ' = κ := by
  obtain ⟨γ, r, e, s, h1, h2⟩ := h.cmp hy h'
  have h3 := E.free hy e h1
  rw [h3, Units.val_one, map_one, Matrix.vecMul_one, ← sub_eq_zero] at h1
  nth_rw 1 [← one_smul ℂ (uu τ)] at h1
  rw [← sub_smul, smul_eq_zero, sub_eq_zero] at h1
  rw [h2, ← h1.resolve_right (uu_ne_zero τ), one_smul]
theorem exists_isPeriodPresentation_of_rep (hy : Hy) {y} (h : E.Rep τ y) {o : NaiveModuliObject₂ i ℂ} (ho : y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o) (d : o.X.Lie)
    {ex} (he : IsExp o.X d ex) : ∃ J q κ, IsPeriodPresentation (ob o) d ex τ J q κ := by
  obtain ⟨-, p, o₁, h1, h2, h3⟩ := h
  obtain ⟨θ, hθ⟩ := (E.S.pt_iff _ _ _).1 (h3.symm.trans ho)
  obtain ⟨⟨d₁⟩, -⟩ := lieEx_holds ℂ _ o₁.X
  obtain ⟨ex₁, he₁⟩ := hy.ec.1 _ _ d₁
  obtain ⟨J, q, κ, h⟩ := hy.po c i p τ o₁ d₁ ex₁ h1 h2 he₁
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ _ _ _ _ d₁ d θ
  exact ⟨_, _, _, hy.pi c i (ob o₁) (ob o) θ d₁ d ex₁ ex D τ J q κ hθ hD he h⟩
theorem rep_of_isPeriodPresentation (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _) {o : NaiveModuliObject₂ i ℂ}
    (ho : y ≫ E.a ≫ E.S.c = E.S.pt E.ρ o) {d : o.X.Lie} {ex J q κ} (h : IsPeriodPresentation (ob o) d ex τ J q κ) : E.Rep τ y := by
  obtain ⟨τ', h1⟩ := E.rep_of hy h0 ho
  obtain ⟨J', q', κ', h2⟩ := E.exists_isPeriodPresentation_of_rep hy h1 ho d h.exp
  obtain ⟨γ, r, e, s, h3, -⟩ := h.cmp hy h2
  exact E.rep_of_isSameLevelPoint hy h1 ⟨γ, r, e, s, h3⟩
theorem rep_out (hy : Hy) {y} (h : E.Rep τ y) : ∃ (j : TripleClasses₂ i) (u : _) (hu : _), E.Rep (mkT j.out u hu) y := by
  obtain ⟨γ, r, e⟩ : (cls i).r (Quotient.mk (cls i) τ).out τ := Quotient.mk_out τ
  exact ⟨_, _, neg_rel i e, E.rep_of_isSameLevelPoint hy h ⟨γ, r, e, 1, by rw [uu_mkT, one_smul]⟩⟩
def π (hy : Hy) (j : TripleClasses₂ i) (u : Fin c.D.N → ℂ) : Sp ℂ ⟶ E.Y :=
  (E.rep_ex hy (if h : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out) then mkT j.out u h else j.out)).choose
theorem π_rep (hy : Hy) (j : TripleClasses₂ i) {u} (hu : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out)) : E.Rep (mkT j.out u hu) (E.π hy j u) := by
  have : E.Rep (if h : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out) then mkT j.out u h else j.out) (E.π hy j u) :=
    (E.rep_ex hy _).choose_spec
  rwa [dif_pos hu] at this
theorem π_eq (hy : Hy) {j : TripleClasses₂ i} {u hu y} (h : E.Rep (mkT j.out u hu) y) : E.π hy j u = y :=
  (E.rep_iff hy (E.π_rep hy j hu) h).2 ⟨1, 1, IsEquivalentThrough.refl _ _, 1, by simp⟩
def Hol : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (a : Sp T ⟶ E.Y) (σ₀ : T →ₐ[ℂ] ℂ),
  a ≫ E.f = spm (algebraMap ℂ T) → ∃ (ch : Chart T n σ₀) (j : TripleClasses₂ i) (v : (Fin n → ℂ) → Fin c.D.N → ℂ),
    DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
    ∀ z ∈ Metric.ball 0 ch.r, ∃ hu, E.Rep (mkT j.out (v z) hu) (spm (ch.σ z).toRingHom ≫ a)
def per (hy : Hy) (hol : E.Hol) : Per E.f c.D.N where
  J := TripleClasses₂ i
  cnt := by
    obtain ⟨A, _, F, hF⟩ := hy.cnt c i (E.lat hy)
    exact Function.Injective.countable (f := fun j : TripleClasses₂ i => F j.out) fun j j' h =>
      Quotient.out_equiv_out.1 (hF _ _ h)
  Q j := NegTransposeInverseForm j.out
  Γ j := (GG i j.out).map (tr c)
  lor j := lor _
  fix := by rintro j _ ⟨γ, h, rfl⟩; exact tr_fix h
  disc j R := by
    obtain ⟨q, hq⟩ := E.lat hy j.out
    refine ((hy.disc c i j.out q R hq).image fun γ => tr c γ⁻¹).subset ?_
    rintro _ ⟨⟨γ, h, rfl⟩, h2⟩
    exact ⟨γ⁻¹, ⟨inv_mem h, fun a b => h2 b a⟩, by simp⟩
  free := by
    rintro j _ ⟨γ, h, rfl⟩ v hv s hs
    rw [tr_mulVec] at hs
    have : γ = 1 := E.free hy (τ := mkT j.out v hv) h (s := s) (by
      rw [uu_mkT, ← Matrix.smul_vecMul, ← hs, Matrix.vecMul_vecMul, psi_inv_mul, Matrix.vecMul_one])
    rw [this, map_one]
  π := E.π hy
  ovr j v hv := (E.π_rep hy j hv).1
  surj x hx := by
    obtain ⟨τ, h⟩ := E.rep_surj hy hx
    obtain ⟨j, u, hu, h1⟩ := E.rep_out hy h
    exact ⟨j, u, hu, E.π_eq hy h1⟩
  eq_iff j j' v hv v' hv' := by
    rw [E.rep_iff hy (E.π_rep hy j hv) (E.π_rep hy j' hv')]
    constructor
    · rintro ⟨γ, r, e, s, hs⟩
      obtain rfl : j = j' := Quotient.out_equiv_out.1 ⟨γ, r, e⟩
      obtain ⟨q, hq⟩ := E.lat hy j.out
      obtain rfl := hy.one c i _ _ q γ r hq e
      rw [uu_mkT, uu_mkT] at hs
      have h0 : s ≠ 0 := fun h => neg_ne hv (by rw [hs, h, zero_smul])
      refine ⟨rfl, _, ⟨γ, e, rfl⟩, s⁻¹, ?_⟩
      rw [tr_mulVec, hs, Matrix.smul_vecMul, smul_smul, inv_mul_cancel₀ h0, one_smul, Matrix.vecMul_vecMul,
        psi_mul_inv, Matrix.vecMul_one]
    · rintro ⟨rfl, _, ⟨γ, e, rfl⟩, s, hs⟩
      have h0 : s ≠ 0 := fun h => neg_ne hv' (by rw [hs, h, zero_smul])
      refine ⟨γ, 1, e, s⁻¹, ?_⟩
      rw [uu_mkT, uu_mkT, hs, tr_mulVec, Matrix.smul_vecMul, smul_smul, inv_mul_cancel₀ h0, one_smul,
        Matrix.vecMul_vecMul, psi_inv_mul, Matrix.vecMul_one]
  hol T _ _ _ n _ a σ₀ ha := by
    obtain ⟨ch, j, v, h1, h2⟩ := hol T n a σ₀ ha
    exact ⟨ch, j, v, h1, fun z hz => (h2 z hz).elim fun hu h => ⟨hu, E.π_eq hy h⟩⟩
end PeriodMapSetting₂
end UnitaryShimuraModels.PeriodMap₃
end
end

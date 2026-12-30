import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LeviProjection
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.Exponents.JacquetModules
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.G1
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
def JD.comap {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (D : JD v ι G)
    (e : H →* G) (he : IsClosedEmbedding e) (hs : Function.Surjective e) : JD v ι H where
  φ := D.φ.comp e
  emb := D.emb.comp he
  Λ := D.Λ
  r := D.r
  sym := D.sym
  tor μ h := let ⟨x, a⟩ := D.tor μ h; let ⟨y, b⟩ := hs x; ⟨y, by simp [a, b]⟩
  blk g := D.blk (e g)
  cell μ h u hu p hp := fun ⟨g, a⟩ =>
    let ⟨x, a⟩ := D.cell μ h u hu p hp ⟨e g, a⟩; let ⟨y, b⟩ := hs x; ⟨y, by simp [a, b]⟩
  iwa μ h g := by
    obtain ⟨p, k, a, b, c⟩ := D.iwa μ h (e g)
    obtain ⟨p, rfl⟩ := hs p; obtain ⟨k, rfl⟩ := hs k
    exact ⟨p, k, a, b, he.injective (by rw [map_mul, c])⟩
  piv a := let ⟨μ, h, h1, h2⟩ := D.piv a; ⟨μ, h, h1, fun u => h2 (e u)⟩
  diag g := D.diag (e g)
theorem iwasawa_parabolicGL (μ : ι → ℤ) (g : GL ι (Fv F v)) : ∃ p k, p ∈ weightParabolicGL v μ ∧ k ∈ IntegralGLSubgroup v ι ∧ g = p * k := by
  let e0 := (Fintype.equivFin ι).symm
  let e := (Tuple.sort (fun i => -μ (e0 i))).trans e0
  have hm : Monotone fun i => -μ (e i) := Tuple.monotone_sort (fun i => -μ (e0 i))
  let ρ := Units.mapEquiv (reindexAlgEquiv (Fv F v) (Fv F v) e).toMulEquiv
  have hv : ∀ x a b, (ρ x).val a b = x.val (e.symm a) (e.symm b) := fun _ _ _ => rfl
  obtain ⟨u, ν, k, hk, hu, h⟩ := iwasawa_GL (ρ.symm g)
  refine ⟨ρ (u * tμ _ v ν), ρ k, fun a b hab => ?_, mem_integralGLSubgroup.2 ⟨fun a b => (mem_integralGLSubgroup.1 hk).1 _ _, fun a b => ?_⟩, ?_⟩
  · have : e.symm b < e.symm a := lt_of_not_ge fun h => by have := hm h; simp at this; omega
    rw [hv, Units.val_mul, tμ, diagonalGL_val, mul_diagonal, hu _ _ this.le, one_apply_ne this.ne', zero_mul]
  · rw [← map_inv]; exact (mem_integralGLSubgroup.1 hk).2 _ _
  · rw [← map_mul, ← h]; simp
theorem diag_val {g : GL ι (Fv F v)} (h : ∀ a b, a ≠ b → g.val a b = 0) : ∃ μ : ι → ℤ,
    (∀ a, ‖g.val a a‖ = qv v ^ (-μ a)) ∧ (tG v μ)⁻¹ * g ∈ IntegralGLSubgroup v ι := by
  have e : g.val = diagonal fun a => g.val a a := Matrix.ext fun a b => by
    by_cases e : a = b
    · simp [e]
    · rw [h a b e, diagonal_apply_ne _ e]
  have h0 : ∀ a, g.val a a ≠ 0 := fun a h0 => g.det_ne_zero (by
    rw [e, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ a) h0)
  choose k hk using fun a => exists_norm_zpow (h0 a)
  have e2 : ((tG v fun a => -k a)⁻¹ * g).val = diagonal fun a => (unif v ^ k a).val * g.val a a := by
    rw [← tG_map_neg, Units.val_mul, uniformizerTorus_val, e, diagonal_mul_diagonal]; simp
  have e3 : ∀ a, ‖(unif v ^ k a).val * g.val a a‖ = 1 := fun a => by
    rw [norm_mul, norm_unif_zpow, hk, ← zpow_add₀ (residueCard_ne_zero₄ v)]; simp
  refine ⟨fun a => -k a, fun a => by rw [hk, neg_neg], mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩⟩
  · rw [e2, diagonal_apply]; split_ifs
    · exact (e3 a).le
    · simp
  · rw [e2, det_diagonal, norm_prod]; exact Finset.prod_eq_one fun a _ => e3 a
variable (v ι) in
def glD : JD v ι (GL ι (Fv F v)) where
  φ := MonoidHom.id _
  emb := IsClosedEmbedding.id
  Λ := ⊤
  r := ⊤
  sym := .inl rfl
  tor _ _ := ⟨_, rfl⟩
  blk _ _ _ h := absurd trivial h
  cell _ _ u _ _ _ _ := ⟨u, rfl⟩
  iwa μ _ := iwasawa_parabolicGL μ
  piv a := ⟨fun b => if b = a then -1 else 0, trivial, fun b h => by simp [h], fun u hu h =>
    mem_integralGL_iff_norm_det.2 ⟨fun b c => by
      by_cases e : c = a
      · exact e ▸ h b
      · rw [mem_unipotentRadicalGL.1 hu b c (by simp only [if_neg e]; split_ifs <;> simp)]; exact IsIntegralMatrix₃.one b c,
      by rw [(mem_unipotentRadicalGL.1 hu).det, norm_one]⟩⟩
  diag g h := let ⟨μ, _, b⟩ := diag_val h; ⟨μ, trivial, b⟩
def sJ (x : GL (Fin n ⊕ Fin n) (Fv F v)) : GL (Fin n ⊕ Fin n) (Fv F v) :=
  ⟨-(J _ _ * x.valᵀ * J _ _), -(J _ _ * (x⁻¹).valᵀ * J _ _), by
    simp only [neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (J _ _) (J _ _), J_squared]; simp [← Matrix.mul_assoc, ← transpose_mul, J_squared], by
    simp only [neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (J _ _) (J _ _), J_squared]; simp [← Matrix.mul_assoc, ← transpose_mul, J_squared]⟩
theorem sJ_val_apply (x : GL (Fin n ⊕ Fin n) (Fv F v)) (a b) :
    (sJ x).val a b = sg _ a * sg _ b * x.val b.swap a.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [sJ, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]
theorem mem_range_symplecticToGL_iff {x : GL (Fin n ⊕ Fin n) (Fv F v)} : x ∈ (symplecticToGL (n := n)).range ↔ x * sJ x = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine mul_eq_one_iff_inv_eq.2 (Units.ext (Matrix.ext fun a b => ?_))
    rw [sJ_val_apply, ← map_inv]; exact symplectic_inv_apply g a b
  · intro h
    refine ⟨⟨x.val, SymplecticGroup.mem_iff.2 ?_⟩, Units.ext rfl⟩
    have := congrArg (fun y => y.val * J (Fin n) (Fv F v)) h
    simpa [sJ, Matrix.mul_assoc, J_squared] using this
theorem sJ_mul_rev (x y : GL (Fin n ⊕ Fin n) (Fv F v)) : sJ (x * y) = sJ y * sJ x := Units.ext (by
  simp only [sJ, Units.val_mul, neg_mul_neg, Matrix.mul_assoc, transpose_mul]
  rw [← Matrix.mul_assoc (J _ _) (J _ _), J_squared]; simp)
theorem norm_symplecticSign (a : Fin n ⊕ Fin n) : ‖sg (Fv F v) a‖ = 1 := by cases a <;> simp [sg]
theorem symplecticToGL_K {g : Sp n (Fv F v)} : symplecticToGL g ∈ IntegralGLSubgroup v _ ↔ g ∈ Kv n v :=
  ⟨fun h => mem_integralSp_iff.2 (mem_integralGLSubgroup.1 h).1, fun h => by
    have h1 : IsIntegralMatrix₃ v (symplecticToGL g⁻¹).val := (mem_integralSp_iff (g := g⁻¹)).1 ((Kv n v).inv_mem h)
    rw [map_inv] at h1
    exact mem_integralGLSubgroup.2 ⟨mem_integralSp_iff.1 h, h1⟩⟩
theorem symplecticWeight_eq_of_swap {μ : Fin n ⊕ Fin n → ℤ} (h : ∀ a, μ a.swap = -μ a) : wtL (fun i => μ (.inl i)) = μ :=
  funext fun a => by cases a with
    | inl a => rfl
    | inr a => exact (h (.inl a)).symm
theorem symplecticToGL_t (μ : Fin n → ℤ) : symplecticToGL (mS (tμ n v μ)) = tG v (wtL μ) := Units.ext (torusElement_val_eq_diagonal_unif_zpow μ)
variable (v n) in
def spD : JD v (Fin n ⊕ Fin n) (Sp n (Fv F v)) where
  φ := symplecticToGL
  emb := by
    refine ⟨IsEmbedding.of_comp symplecticToGL_cont Units.continuous_val isClosedEmbedding_symplectic_val.isEmbedding, ?_⟩
    convert (isClosedEmbedding_symplectic_val (n := n) (A := Fv F v)).isClosed_range.preimage Units.continuous_val using 1
    ext x; exact ⟨fun ⟨g, e⟩ => ⟨g, congrArg Units.val e⟩, fun ⟨g, e⟩ => ⟨g, Units.ext e⟩⟩
  Λ := ⟨⟨⟨{μ | ∀ a, μ a.swap = -μ a}, fun a b c => by simp [a c, b c, add_comm]⟩, by simp⟩, fun a c => by simp [a c]⟩
  r := ⊤
  sym := .inr ⟨Equiv.sumComm _ _, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  tor μ h := ⟨_, (symplecticToGL_t _).trans (by rw [symplecticWeight_eq_of_swap h])⟩
  blk _ _ _ h := absurd trivial h
  cell μ h u hu p hp hg := by
    have h : ∀ a, μ a.swap = -μ a := h
    rw [mem_range_symplecticToGL_iff, sJ_mul_rev] at hg
    have h1 : sJ u⁻¹ ∈ unipotentRadicalGL μ (Fv F v) := mem_unipotentRadicalGL.2 fun a b e => by
      rw [sJ_val_apply, mem_unipotentRadicalGL.1 (inv_mem hu) _ _ (by rw [h, h]; omega)]
      rcases a with a | a <;> rcases b with b | b <;> simp [sg, one_apply, eq_comm]
    have h2 : sJ p ∈ weightParabolicGL v (-μ) := fun a b e => by
      rw [sJ_val_apply, hp _ _ (by simp only [Pi.neg_apply, h] at e ⊢; omega), mul_zero]
    have h3 : sJ u * sJ u⁻¹ = 1 := by rw [← sJ_mul_rev, inv_mul_cancel]; exact Units.ext (by simp [sJ, J_squared])
    have h4 : u⁻¹ * sJ u⁻¹ = p * sJ p := by
      rw [← one_mul (sJ u⁻¹), ← hg]; simp only [mul_assoc, h3]; simp
    simpa using inv_mem (mem_range_symplecticToGL_iff.2 (rad_opp (mul_mem (inv_mem hu) h1) (h4 ▸ mul_mem hp h2)))
  iwa μ h g := let ⟨p, a, k, b, c⟩ := G4.iwasawa_decomposition_parabolicSp₂ (fun i => μ (.inl i)) g
    ⟨p, k, by have := mem_parabolicSp.1 a; rwa [symplecticWeight_eq_of_swap h] at this, symplecticToGL_K.2 b, c⟩
  piv a := by
    have ne : ∀ c : Fin n ⊕ Fin n, c.swap ≠ c := fun c => by cases c <;> simp
    have sw : ∀ c d : Fin n ⊕ Fin n, c.swap = d ↔ c = d.swap := fun c d => by cases c <;> cases d <;> simp
    refine ⟨fun b => (if b = a.swap then 1 else 0) - if b = a then 1 else 0, fun b => by simp [sw],
      fun b h => by simp only [h, (ne a).symm]; split_ifs <;> simp_all, fun u hu h => symplecticToGL_K.2 (mem_integralSp_iff.2 fun b c => ?_)⟩
    have hu' := mem_unipotentRadicalGL.1 hu
    by_cases e : c = a
    · exact e ▸ h b
    by_cases e' : b = a.swap ∧ c ≠ a.swap
    · obtain ⟨rfl, e'⟩ := e'
      have h1 := symplectic_inv_apply u⁻¹ a.swap c
      rw [inv_inv, Sum.swap_swap] at h1
      have h2 : ((symplecticToGL u)⁻¹ * symplecticToGL u).val c.swap a = 0 := by
        rw [inv_mul_cancel]; exact one_apply_ne fun h => e' ((sw _ _).1 h)
      have hi := mem_unipotentRadicalGL.1 (inv_mem hu)
      rw [Units.val_mul, mul_apply, Finset.sum_eq_add a c.swap (fun h => e' ((sw _ _).1 h.symm))
        (fun d _ hd => by
          rw [hi _ _ (by simp only [sw, Sum.swap_swap, if_neg e, if_neg e', if_neg hd.1]; split_ifs <;> simp), one_apply_ne hd.2.symm, zero_mul])
        (by simp) (by simp), hu' a a le_rfl, hi _ _ le_rfl, one_apply_eq, one_apply_eq, mul_one, one_mul,
        ← map_inv] at h2
      rw [h1, norm_mul, norm_mul, norm_symplecticSign, norm_symplecticSign, one_mul, one_mul,
        show (u⁻¹).val c.swap a = _ from eq_neg_of_add_eq_zero_left h2, norm_neg]
      exact h _
    · rw [show u.val b c = _ from hu' b c (by
        rw [not_and_or, not_not] at e'
        simp only [if_neg e]; rcases e' with e' | e' <;> simp only [e', if_true, if_false] <;> split_ifs <;> omega)]
      skip; exact IsIntegralMatrix₃.one b c
  diag g h := by
    obtain ⟨μ, a, b⟩ := diag_val h
    refine ⟨μ, fun c => ?_, b⟩
    have h2 : (symplecticToGL g * (symplecticToGL g)⁻¹).val c c = 1 := by simp
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single c (fun d _ e => by rw [h c d e.symm, zero_mul]) (by simp),
      ← map_inv] at h2
    have h3 := congrArg norm h2
    rw [norm_mul, a, show (symplecticToGL g⁻¹).val c c = _ from symplectic_inv_apply g c c, norm_mul, norm_mul, norm_symplecticSign, one_mul, one_mul,
      show ‖g.val c.swap c.swap‖ = _ from a c.swap, ← zpow_add₀ (residueCard_ne_zero₄ v), norm_one] at h3
    have := zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' (h3.trans (zpow_zero _).symm)
    omega
theorem symplecticWeight_mem_cocharacters (lam : Fin n → ℤ) : wtL lam ∈ (spD v n).Λ := fun a => doubledWeight_swap lam a
theorem leviSp_eq (lam : Fin n → ℤ) : leviSp v lam = (spD v n).L (wtL lam) :=
  Subgroup.ext fun g => mem_leviSp.trans (mem_weightLeviGL (g := symplecticToGL g)).symm
theorem incl_emb {G : Type} [Group G] [TopologicalSpace G] {A B : Subgroup G} (h : A = B) :
    IsClosedEmbedding (Subgroup.inclusion h.le) := by subst h; exact IsClosedEmbedding.id
variable (v) in
def symplecticLeviJacquetData (lam : Fin n → ℤ) : JD v (Fin n ⊕ Fin n) (leviSp v lam) :=
  ((spD v n).levi _ (symplecticWeight_mem_cocharacters (v := v) lam)).comap (Subgroup.inclusion (leviSp_eq (v := v) lam).le)
    (incl_emb (leviSp_eq (v := v) lam))
    fun g => ⟨⟨g.1, (leviSp_eq (v := v) lam).ge g.2⟩, rfl⟩
end LocalHarmonicAnalysis.Jac
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics Jac
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem admissible_of_smooth_irreducible_GL {ι : Type} [Fintype ι] [DecidableEq ι] (π : Representation ℂ (GL ι (Fv F v)) V)
    (hs : Smooth π) (hi : Irred π) : Admis π := (glD v ι).irr_adm hs hi
theorem admissible_of_irreducible_symplectic (π : Representation ℂ (Sp n (Fv F v)) V) (hs : Smooth π) (hi : Irred π) : Admis π :=
  (spD v n).irr_adm hs hi
theorem admLev (lam : Fin n → ℤ) (π : Representation ℂ (leviSp v lam) V) (hs : Smooth π) (hi : Irred π) :
    Admis π := (symplecticLeviJacquetData v lam).irr_adm hs hi
section
variable {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup X] [Module ℂ X]
  {𝒱 : Submodule ℂ (H → X)}
theorem Jac.rep_smooth (h : IsRightInvariantSpace 𝒱) (hs : ∀ f ∈ 𝒱, FSmooth f) : Smooth h.rep :=
  smooth_iff.2 fun f => (show ∀ᶠ g in 𝓝 (1 : H), rt g f.1 = f.1 from (hs _ f.2).mem_nhds (by ext; simp)).mono
    fun _ h => Subtype.ext h
theorem Jac.rep_irr (h : IsRightInvariantSpace 𝒱) (h0 : 𝒱 ≠ ⊥) (hi : ∀ 𝒱' ≤ 𝒱, IsRightInvariantSpace 𝒱' → 𝒱' = ⊥ ∨ 𝒱' = 𝒱) : Irred h.rep :=
  ⟨Submodule.nontrivial_iff_ne_bot.2 h0, fun W hW => (hi (W.map 𝒱.subtype) (Submodule.map_subtype_le _ _) (by
    rintro g _ ⟨f, hf, rfl⟩; exact ⟨_, hW g f hf, rfl⟩)).imp
    (fun e => Submodule.map_injective_of_injective 𝒱.subtype_injective (by simpa using e))
    fun e => Submodule.map_injective_of_injective 𝒱.subtype_injective (by simpa using e)⟩
theorem Jac.rep_adm (h : IsRightInvariantSpace 𝒱) (ha : Admis h.rep) (J : Subgroup H) (hJ : IsOpen (J : Set H)) :
    ∃ W : Submodule ℂ (H → X), FiniteDimensional ℂ W ∧ ∀ f ∈ 𝒱, (∀ j ∈ J, rt j f = f) → f ∈ W :=
  let ⟨W, a, b⟩ := ha.2 J hJ
  ⟨W.map 𝒱.subtype, inferInstance, fun f hf e => ⟨⟨f, hf⟩, b _ fun j hj => Subtype.ext (e j hj), rfl⟩⟩
end
theorem inIrrAdm : WhittakerFunctionals.InIrrAdm v := fun ι _ _ 𝒱 h hs hi J hJ => by
  by_cases h0 : 𝒱 = ⊥
  · exact ⟨⊥, inferInstance, fun f hf _ => h0 ▸ hf⟩
  · exact rep_adm h (admissible_of_smooth_irreducible_GL v _ (rep_smooth h hs) (rep_irr h h0 hi)) J hJ
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {X : Type} [AddCommGroup X] [Module ℂ X]
def Rp (v : Pl F) : Finset (Fv F v) := (exists_reps v).choose
theorem Rp_residue_representatives : ((Rp v).card : ℝ) = qv v ∧ (∀ r ∈ Rp v, ‖r‖ ≤ 1) ∧
    (∀ r ∈ Rp v, ∀ r' ∈ Rp v, ‖r - r'‖ < 1 → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ Rp v, ‖x - r‖ < 1 :=
  (exists_reps v).choose_spec
def ResidueFieldSum (f : Fv F v → X) : X := ∑ r ∈ Rp v, f r
def Cl (f : Fv F v → X) : Prop := ∀ u u', ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 → ‖u - u'‖ < 1 → f u = f u'
def qc (v : Pl F) : ℂ := (qv v : ℂ)
theorem qc_ne : qc v ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
theorem residueSum_congr {f g : Fv F v → X} (h : ∀ u, ‖u‖ ≤ 1 → f u = g u) : ResidueFieldSum f = ResidueFieldSum g :=
  Finset.sum_congr rfl fun r hr => h r (Rp_residue_representatives.2.1 r hr)
theorem Sm_const_eq_smul (A : X) : ResidueFieldSum (fun _ : Fv F v => A) = qc v • A := by
  rw [ResidueFieldSum, Finset.sum_const, qc, ← Rp_residue_representatives.1, ← Nat.cast_smul_eq_nsmul ℂ]; simp
theorem map_residueSum {Y : Type} [AddCommGroup Y] [Module ℂ Y] (L : X →ₗ[ℂ] Y) (f : Fv F v → X) :
    L (ResidueFieldSum f) = ResidueFieldSum fun u => L (f u) := map_sum _ _ _
theorem residueSum_comp_perm {f : Fv F v → X} (hf : Cl f) (φ : Fv F v → Fv F v) (h1 : ∀ u, ‖u‖ ≤ 1 → ‖φ u‖ ≤ 1)
    (h2 : ∀ u u', ‖u‖ ≤ 1 → ‖u'‖ ≤ 1 → ‖φ u - φ u'‖ < 1 → ‖u - u'‖ < 1) : ResidueFieldSum (fun u => f (φ u)) = ResidueFieldSum f := by
  obtain ⟨-, a, b, c⟩ := Rp_residue_representatives (v := v)
  choose g g1 g2 using fun r : Rp v => c _ (h1 r.1 (a _ r.2))
  have inj : Function.Injective fun r : Rp v => (⟨g r, g1 r⟩ : Rp v) := fun r r' e => Subtype.ext
    (b _ r.2 _ r'.2 (h2 _ _ (a _ r.2) (a _ r'.2) (by
      have e : g r = g r' := congrArg Subtype.val e
      have := norm_add_lt_of_lt_local (g2 r) (show ‖-(φ r' - g r')‖ < 1 by rw [norm_neg]; exact g2 r')
      rwa [e, show φ r - g r' + -(φ r' - g r') = φ r - φ r' by ring] at this)))
  rw [ResidueFieldSum, ResidueFieldSum, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort (Rp v) f]
  exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 inj) _ _ fun r =>
    hf _ _ (h1 _ (a _ r.2)) (a _ (g1 r)) (g2 r)
theorem Sm_add_left_invariant {f : Fv F v → X} (hf : Cl f) {c} (hc : ‖c‖ ≤ 1) : ResidueFieldSum (fun u => f (c + u)) = ResidueFieldSum f :=
  residueSum_comp_perm hf _ (fun u h => norm_add_le_of_le_local hc h) fun u u' _ _ h => by simpa using h
theorem Sm_eq_sub_add_of_eq_on_units {f g : Fv F v → X} {A B : X} (h1 : ∀ u, ‖u‖ < 1 → f u = A) (h2 : ∀ u, ‖u‖ < 1 → g u = B)
    (h : ∀ u, ‖u‖ = 1 → f u = g u) : ResidueFieldSum f = A - B + ResidueFieldSum g := by
  classical
  obtain ⟨-, a, b, c⟩ := Rp_residue_representatives (v := v)
  obtain ⟨r, hr, h0⟩ := c 0 (by simp)
  rw [zero_sub, norm_neg] at h0
  rw [ResidueFieldSum, ResidueFieldSum, ← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ g hr, h1 r h0, h2 r h0,
    Finset.sum_congr rfl fun x hx => h x ((a x (Finset.mem_of_mem_erase hx)).eq_or_lt.resolve_right fun l =>
      Finset.ne_of_mem_erase hx (b _ (Finset.mem_of_mem_erase hx) _ hr
        (by rw [sub_eq_add_neg]; exact norm_add_lt_of_lt_local l (by simpa using h0))))]
  abel
open Classical in
def negInvOnUnits (u : Fv F v) : Fv F v := if ‖u‖ = 1 then -u⁻¹ else u
theorem Sm_comp_ninv {f : Fv F v → X} (hf : Cl f) : ResidueFieldSum (fun u => f (negInvOnUnits u)) = ResidueFieldSum f := by
  have n : ∀ u : Fv F v, ‖negInvOnUnits u‖ = ‖u‖ := fun u => by unfold negInvOnUnits; split_ifs with h <;> simp [h]
  refine residueSum_comp_perm hf _ (fun u h => (n u).trans_le h) fun u u' a b h => ?_
  have k : ∀ x y : Fv F v, ‖x‖ = 1 → ‖y‖ < 1 → ¬ ‖x - y‖ < 1 := fun x y p q r => by
    have := norm_add_lt_of_lt_local r q; rw [sub_add_cancel] at this; exact this.ne p
  by_cases e : ‖u‖ = 1 <;> by_cases e' : ‖u'‖ = 1
  · have u0 : u ≠ 0 := fun z => by simp [z] at e
    have u1 : u' ≠ 0 := fun z => by simp [z] at e'
    rw [negInvOnUnits, negInvOnUnits, if_pos e, if_pos e', show -u⁻¹ - -u'⁻¹ = (u - u') * u⁻¹ * u'⁻¹ by field_simp; ring] at h
    simpa [e, e'] using h
  · exact absurd h (k _ _ ((n u).trans e) ((n u').trans_lt (lt_of_le_of_ne b e')))
  · rw [norm_sub_rev] at h
    exact absurd h (k _ _ ((n u').trans e') ((n u).trans_lt (lt_of_le_of_ne a e)))
  · rwa [negInvOnUnits, negInvOnUnits, if_neg e, if_neg e'] at h
theorem gauss {ψ : AddChar (Fv F v) Circle} (h : Unram v ψ) {c : Fv F v} (hc : ‖c‖ = qv v) :
    Cl (fun u => (ψ (c * u) : ℂ)⁻¹) ∧ ResidueFieldSum (fun u => (ψ (c * u) : ℂ)⁻¹) = 0 := by
  have cl : Cl (fun u => (ψ (c * u) : ℂ)⁻¹) := fun u u' _ _ l => by
    have : ψ (c * (u - u')) = 1 := h.1 _ (by
      rw [norm_mul, hc, ← le_div_iff₀' (residueCard_pos₃ v), one_div]; exact (norm_lt_one_iff _).1 l)
    simp only; rw [show c * u = c * (u - u') + c * u' by ring, AddChar.map_add_eq_mul, this, one_mul]
  refine ⟨cl, ?_⟩
  obtain ⟨x, hx, h1⟩ := h.2
  have c0 : c ≠ 0 := fun z => by rw [z, norm_zero] at hc; exact residueCard_ne_zero₄ v hc.symm
  have := Sm_add_left_invariant cl (c := x / c) (by rw [norm_div, hc]; exact div_le_one_of_le₀ hx (residueCard_pos₃ v).le)
  simp only [mul_add, mul_div_cancel₀ _ c0, AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv] at this
  rw [ResidueFieldSum, ← Finset.mul_sum] at this
  exact by_contra fun z => h1 (Circle.ext (inv_eq_one.1 ((mul_eq_right₀ z).1 this)))
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {I : Subgroup G} (hs : Smooth π) (hI : IsCompact (I : Set G))
theorem master (L : V →ₗ[ℂ] X) (y : V) (h : ∀ j ∈ I, L (π j y) = L y) : L (ej hs hI y) = L y := by
  by_contra ne
  let A : Submodule ℂ V := ⨅ j : I, LinearMap.ker (L ∘ₗ π j - L)
  have mA : ∀ z, z ∈ A ↔ ∀ j ∈ I, L (π j z) = L z := fun z => by simp [A, sub_eq_zero]
  let π' : Representation ℂ I V := π.comp I.subtype
  have hA : Inv π' A := fun j z hz => (mA _).2 fun i hi => by
    show L (π i (π j z)) = L (π j z)
    rw [← pi_mul, (mA z).1 hz _ (mul_mem hi j.2), (mA z).1 hz _ j.2]
  have := isCompact_iff_compactSpace.1 hI
  obtain ⟨e, h1, h2⟩ := mean (smooth_sub (smooth_comp hs I.subtype continuous_subtype_val) hA)
    (J := ⊤) (A := ⊤) (by simpa using isCompact_univ) ⟨y, (mA y).2 h⟩ fun j _ => ⟨j, trivial, rfl⟩
  rw [ej_eq_of_mem_fx_of_sub_mem_cv hs hI (e := e.1) (fun j hj => congrArg Subtype.val (h1 ⟨j, hj⟩ trivial))
    (coinvariantsKer_le₂ (π := π') (S := cv π I) (fun a _ ξ => action_sub_mem_coinvariantsKer a.2 ξ) ((eqOn_val hA).cv _ h2))] at ne
  exact ne (sub_eq_zero.1 (by
    simpa using coinvariantsKer_le₂ (S := LinearMap.ker (L ∘ₗ A.subtype)) (fun a _ ξ => by
      simpa [sub_eq_zero] using (mA _).1 ξ.2 a.1 a.2) h2))
theorem orb (x : Fv F v → G) (add : ∀ a b, x (a + b) = x a * x b) (ct : Continuous x) (xI : ∀ u, ‖u‖ ≤ 1 → x u ∈ I)
    (w : V) (sm : ∀ u, ‖u‖ < 1 → π (x u) w = w) (h : ∀ j ∈ I, ∃ u, ‖u‖ ≤ 1 ∧ π j w = π (x u) w) :
    qc v • ej hs hI w = ResidueFieldSum fun r => π (x r) w := by
  have x0 : x 0 = 1 := by simpa using add 0 0
  let B : Subgroup G := ⟨⟨⟨x '' {u | ‖u‖ ≤ 1}, by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨_, norm_add_le_of_le_local ha hb, add a b⟩⟩, ⟨0, by simp, x0⟩⟩, by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, by simpa using ha, eq_inv_of_mul_eq_one_left (by rw [← add]; simp [x0])⟩⟩
  have hB : B ≤ I := by rintro _ ⟨a, ha, rfl⟩; exact xI a ha
  have cl : Cl fun r => π (x r) w := fun u u' _ _ l => by
    simp only; rw [show u = u' + (u - u') by ring, add, pi_mul, sm _ l]
  refine sub_eq_zero.1 (eq_zero_of_fixed_of_mem_coinvariantsKer hs (J := B) ((isCompact_int v).image ct) (sub_mem (Submodule.smul_mem _ _
    fun j hj => ej_mem_fx hs hI w j (hB hj)) ?_) ?_)
  · rintro _ ⟨a, ha, rfl⟩
    rw [map_residueSum, ← Sm_add_left_invariant cl ha]; simp only [add, pi_mul]
  · have h1 := ej_sub_mem_cv_of_orbit_subset hs hI hB w fun j hj => let ⟨u, a, b⟩ := h j hj; ⟨_, ⟨u, a, rfl⟩, b⟩
    have h2 : (ResidueFieldSum fun r => π (x r) w) - qc v • w ∈ cv π B := by
      rw [← Sm_const_eq_smul, ResidueFieldSum, ResidueFieldSum, ← Finset.sum_sub_distrib]
      exact sum_mem fun r hr => action_sub_mem_coinvariantsKer (A := B) ⟨r, Rp_residue_representatives.2.1 r hr, rfl⟩ w
    simpa [smul_sub] using sub_mem (Submodule.smul_mem _ (qc v) h1) h2
structure R1 (v : Pl F) (I : Subgroup G) where
  x : Fv F v → G
  s : G
  add : ∀ a b, x (a + b) = x a * x b
  ct : Continuous x
  xI : ∀ u, ‖u‖ ≤ 1 → x u ∈ I
  sm : ∀ u, ‖u‖ < 1 → s * x u * s⁻¹ ∈ I
  dec : ∀ j ∈ I, ∃ h u, ‖u‖ ≤ 1 ∧ s * h * s⁻¹ ∈ I ∧ j = h * x u
  ss : s * s ∈ I
  un : ∀ u, ‖u‖ = 1 → ∃ h ∈ I, s * h * s⁻¹ ∈ I ∧ s * x u = x (-u⁻¹) * h * (s * x (-u⁻¹) * s⁻¹)
namespace R1
variable (R : R1 v I)
theorem es {h} (hh : R.s * h * R.s⁻¹ ∈ I) (w : V) : ej hs hI (π R.s (π h w)) = ej hs hI (π R.s w) := by
  rw [← ej_apply_translate hs hI hh (π R.s w), ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem star (w : V) : qc v • ej hs hI (π R.s (ej hs hI w)) = ResidueFieldSum fun r => ej hs hI (π R.s (π (R.x r) w)) := by
  have cl : Cl fun r => ej hs hI (π R.s (π (R.x r) w)) := fun u u' _ _ l => by
    simp only; rw [show u = (u - u') + u' by ring, R.add, pi_mul, R.es hs hI (R.sm _ l)]
  have := master hs hI (ej hs hI ∘ₗ π R.s) (ResidueFieldSum fun r => π (R.x r) w) fun j hj => by
    obtain ⟨h, u, a, b, rfl⟩ := R.dec j hj
    simp only [LinearMap.comp_apply, pi_mul, R.es hs hI b, map_residueSum]
    rw [← Sm_add_left_invariant cl a]; simp only [R.add, pi_mul]
  simp only [LinearMap.comp_apply, map_residueSum] at this
  rw [← this, ← Sm_const_eq_smul]
  exact residueSum_congr fun u h => by rw [ej_apply_translate hs hI (R.xI u h)]
theorem iwahoriProjection_reflection_relation (w : V) (h : ∀ u, ‖u‖ = 1 → π (R.s * R.x u * R.s⁻¹) w = w) :
    qc v • ej hs hI (π R.s (ej hs hI w)) = ej hs hI (π R.s w) + (qc v - 1) • ej hs hI w := by
  rw [R.star, Sm_eq_sub_add_of_eq_on_units (g := fun _ => ej hs hI w) (fun u l => R.es hs hI (R.sm u l) w) (fun _ _ => rfl) fun u e => by
    obtain ⟨k, a, -, b⟩ := R.un u e
    rw [← pi_mul, b, pi_mul, h _ (by simp [e]), ej_apply_translate hs hI (mul_mem (R.xI _ (by simp [e])) a)], Sm_const_eq_smul]
  module
theorem step (w : V) (h : ∀ u, ‖u‖ ≤ 1 → π (R.x u) w = w) : ej hs hI (π R.s (ej hs hI w)) = ej hs hI (π R.s w) :=
  smul_right_injective _ (qc_ne (v := v)) (by
    simp only; rw [R.star, ← Sm_const_eq_smul]; exact residueSum_congr fun u l => by rw [h u l])
theorem inj {y : V} (hy : y ∈ fx π I) (h : ej hs hI (π R.s y) = 0) : y = 0 := by
  have := R.iwahoriProjection_reflection_relation hs hI (π R.s y) fun u e => by rw [← pi_mul, inv_mul_cancel_right, pi_mul, hy _ (R.xI u e.le)]
  rwa [h, ← pi_mul, hy _ R.ss, ej_eq_self_of_mem_fx hs hI hy, map_zero, map_zero, smul_zero, smul_zero, add_zero, eq_comm] at this
theorem cj {h} (hh : R.s * h * R.s⁻¹ ∈ I) : R.s⁻¹ * h * R.s ∈ I := by
  have := mul_mem (mul_mem (inv_mem R.ss) hh) R.ss
  rwa [show (R.s * R.s)⁻¹ * (R.s * h * R.s⁻¹) * (R.s * R.s) = R.s⁻¹ * h * R.s by group] at this
theorem reflection_fixes_iwahori_symmetrization {y : V} (hy : y ∈ fx π I) :
    π R.s (y + qc v • ej hs hI (π R.s y)) = y + qc v • ej hs hI (π R.s y) := by
  have k : ∀ h, R.s * h * R.s⁻¹ ∈ I → π h (π R.s y) = π R.s y := fun h hh => by
    rw [← pi_mul, show h * R.s = R.s * (R.s⁻¹ * h * R.s) by group, pi_mul, hy _ (R.cj hh)]
  have sm := fun u l => k _ (R.sm u l)
  have cl : Cl fun r => π (R.x r) (π R.s y) := fun u u' _ _ l => by
    simp only; rw [show u = u' + (u - u') by ring, R.add, pi_mul, sm _ l]
  rw [orb hs hI R.x R.add R.ct R.xI _ sm fun j hj => by
    obtain ⟨h, u, a, b, c⟩ := R.dec _ (inv_mem hj)
    refine ⟨-u, by simpa using a, ?_⟩
    have x0 : R.x 0 = 1 := by simpa using R.add 0 0
    rw [show j = R.x (-u) * h⁻¹ by
      rw [← inv_inv j, c, _root_.mul_inv_rev, eq_inv_of_mul_eq_one_left (show R.x (-u) * R.x u = 1 by rw [← R.add]; simp [x0])],
      pi_mul, k _ (by simpa [mul_assoc] using inv_mem b)]]
  rw [map_add, map_residueSum, Sm_eq_sub_add_of_eq_on_units (A := y) (B := π R.s y) (g := fun u => π (R.x (negInvOnUnits u)) (π R.s y))
    (fun u l => by rw [sm u l, ← pi_mul, hy _ R.ss]) (fun u l => by rw [negInvOnUnits, if_neg l.ne, sm u l]) fun u e => by
      obtain ⟨h, a, b, c⟩ := R.un u e
      rw [negInvOnUnits, if_pos e, ← pi_mul, c, pi_mul, pi_mul, ← pi_mul _ R.s, inv_mul_cancel_right, pi_mul,
        hy _ (R.xI _ (by simp [e])), k _ b], Sm_comp_ninv cl]
  abel
end R1
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Jac.JD
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W}
theorem ej_sub_mem_cv_of_fixed_opposite (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) {y} (hy : y ∈ fx π (D.P (-μ) ⊓ D.J m)) :
    ej hs (D.J_cpt m) y - y ∈ cv π (D.U μ ⊓ D.J m) := ej_sub_mem_cv_of_orbit_subset hs _ inf_le_right _ fun j hj =>
  let ⟨u, hu, p, hp, e⟩ := D.iwahori hm h hj; ⟨u, hu, by rw [e, pi_mul, hy p hp]⟩
theorem torus_apply_mem_fixed_inf (hm : 0 < m) (hν : ν ∈ D.Λ) (hl : D.P (-μ) ≤ D.P (-ν)) {x} (hx : x ∈ fx π (D.J m)) :
    π (D.t ν) x ∈ fx π (D.P (-μ) ⊓ D.J m) := fun p hp => by
  have := hx _ (D.conj_P hm (neg_mem hν) (hl hp.1) hp.2)
  rw [D.t_neg hν, inv_inv, pi_mul, pi_mul] at this
  rw [← pi_inv' (π := π) (D.t ν) (π p _), this]
theorem P_nsmul (k : ℕ) : D.P (-μ) ≤ D.P (-(k • μ)) := fun p hp a b e => hp a b (by
  rw [Pi.neg_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at e
  simp only [Pi.neg_apply]
  by_contra h; push Not at h; nlinarith [mul_nonneg (Int.natCast_nonneg k) (sub_nonneg.2 h)])
def Uop (hs : Smooth π) (m : ℕ) (μ : ι → ℤ) : Module.End ℂ (fx π (D.J m)) :=
  (ej hs (D.J_cpt m) ∘ₗ π (D.t μ) ∘ₗ (fx π (D.J m)).subtype).codRestrict _ fun _ => ej_mem_fx hs (D.J_cpt m) _
theorem Uop_val (hs : Smooth π) (x : fx π (D.J m)) : (D.Uop hs m μ x).1 = ej hs (D.J_cpt m) (π (D.t μ) x) := rfl
theorem Uop_sub (hs : Smooth π) (hm : 0 < m) (hν : ν ∈ D.Λ) (h : μ ∈ D.Λ) (hl : D.P (-μ) ≤ D.P (-ν))
    (x : fx π (D.J m)) : (D.Uop hs m ν x).1 - π (D.t ν) x ∈ cv π (D.U μ ⊓ D.J m) :=
  D.ej_sub_mem_cv_of_fixed_opposite hs hm h (D.torus_apply_mem_fixed_inf hm hν hl x.2)
theorem Uop_add (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) (hν : ν ∈ D.Λ) {κ} (hκ : κ ∈ D.Λ)
    (hl : D.P (-κ) ≤ D.P (-ν)) (hl' : D.U κ ≤ D.P μ) : D.Uop hs m (μ + ν) = D.Uop hs m μ * D.Uop hs m ν :=
  LinearMap.ext fun x => Subtype.ext (by
    rw [Module.End.mul_apply, Uop_val, Uop_val, D.t_add h hν, pi_mul, eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact ej_eq_zero_of_mem_cv _ _ (action_mem_coinvariantsKer_of_conj (A := D.U κ ⊓ D.J m) (fun a ha => D.conj_P hm h (hl' ha.1) ha.2) (D.Uop_sub hs hm hν hκ hl x)))
theorem Uop_zero (hs : Smooth π) : D.Uop hs m 0 = 1 := LinearMap.ext fun x => Subtype.ext (by
  rw [Uop_val, t_zero, map_one]; exact ej_eq_self_of_mem_fx _ _ x.2)
theorem Uop_pow (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) (k : ℕ) : D.Uop hs m (k • μ) = D.Uop hs m μ ^ k := by
  induction k with
  | zero => simp [Uop_zero]
  | succ k ih => rw [succ_nsmul', D.Uop_add hs hm h (nsmul_mem h k) h (D.P_nsmul k) (D.U_le μ), ih, pow_succ']
theorem torus_apply_mem_jacquetKernel (hν : ν ∈ D.Λ) {y} (hy : y ∈ cv π (D.U μ)) : π (D.t ν) y ∈ cv π (D.U μ) :=
  action_mem_coinvariantsKer_of_conj (D.conj_mem_unipotentRadical₂ μ _ (D.L_le μ (D.t_L hν μ))) hy
theorem lift (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) {y} (hy : y ∈ fx π (D.L μ ⊓ D.J m)) :
    ∀ᶠ k : ℕ in atTop, ej hs (D.J_cpt m) (π (D.t μ ^ k) y) - π (D.t μ ^ k) y ∈ cv π (D.U μ) := by
  obtain ⟨m', hm', h1⟩ := D.exists_mem_fixedVectors_congruence hs y
  obtain ⟨N, hN⟩ := D.shrink ((D.J_cpt m).inter_left (D.U_closed (-μ))) Set.inter_subset_left hm'
  filter_upwards [eventually_ge_atTop N] with k hk
  refine cv_mono inf_le_left (D.ej_sub_mem_cv_of_fixed_opposite hs hm h fun p hp => ?_)
  obtain ⟨u, hu, l, hl, e, -, hj⟩ := D.dec (neg_mem h) hp.1
  have hl' := hj m hp.2
  rw [L_neg] at hl
  have hu' : u ∈ D.J m := by have := (D.J m).mul_mem hp.2 ((D.J m).inv_mem hl'); rwa [e, mul_inv_cancel_right] at this
  have := h1 _ (hN _ (nsmul_mem (neg_mem h) k)
    (fun a b r e => le_trans (by exact_mod_cast hk) (D.gap_nsmul (-μ) k a b r e)) u ⟨hu, hu'⟩)
  rw [D.t_nsmul (neg_mem h), D.t_neg h, inv_pow, inv_inv, pi_mul, pi_mul] at this
  rw [e, pi_mul, ← pi_mul l, ← (Commute.pow_left (D.t_comm h hl) k).eq, pi_mul, hy l ⟨hl, hl'⟩,
    ← pi_inv' (π := π) (D.t μ ^ k) (π u _), this]
theorem lift_L (hs : Smooth π) (h : μ ∈ D.Λ) {y} (hy : y ∈ fx (D.jac π μ) ((D.levi μ h).J m)) :
    ∃ x ∈ fx π (D.L μ ⊓ D.J m), Submodule.Quotient.mk x = y := by
  obtain ⟨x, -, a, b⟩ := EqOn.fx (π := π.comp (D.L μ).subtype) (T := (cv π (D.U μ)).mkQ) (A := ⊤)
    (smooth_comp hs _ continuous_subtype_val) ((D.levi μ h).J_cpt m) (fun _ _ _ => rfl) inv_top (D.jac_smooth hs) hy (by simp)
  exact ⟨x, fun l hl => a ⟨l, hl.1⟩ hl.2, b⟩
theorem fixedVectors_ne_bot_of_jacquet (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) (h0 : fx (D.jac π μ) ((D.levi μ h).J m) ≠ ⊥) :
    fx π (D.J m) ≠ ⊥ := fun e => h0 (eq_bot_iff.2 fun y hy => by
  obtain ⟨x, hx, rfl⟩ := D.lift_L hs h hy
  obtain ⟨k, hk⟩ := (D.lift hs hm h hx).exists
  rw [show ej hs _ _ = 0 from e.le (ej_mem_fx _ _ _), zero_sub, neg_mem_iff, ← D.t_nsmul h] at hk
  have := D.torus_apply_mem_jacquetKernel (neg_mem (nsmul_mem h k)) hk
  rw [D.t_neg (nsmul_mem h k), pi_inv] at this
  exact (Submodule.Quotient.mk_eq_zero _).2 this)
theorem fixedVectors_map_le_jacquet (h : μ ∈ D.Λ) : (fx π (D.J m)).map (cv π (D.U μ)).mkQ ≤ fx (D.jac π μ) ((D.levi μ h).J m) := by
  rintro _ ⟨x, hx, rfl⟩ l hl; exact congrArg _ (hx l.1 hl)
theorem jacquet (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) [FiniteDimensional ℂ (fx π (D.J m))] :
    (fx π (D.J m)).map (cv π (D.U μ)).mkQ = fx (D.jac π μ) ((D.levi μ h).J m) := by
  refine le_antisymm (D.fixedVectors_map_le_jacquet h) fun y hy => ?_
  set I := (fx π (D.J m)).map (cv π (D.U μ)).mkQ
  let t := D.jac π μ ⟨D.t μ, D.t_L h μ⟩
  have hI : ∀ z ∈ I, t z ∈ I := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (D.Uop hs m μ ⟨x, hx⟩).2, (Submodule.Quotient.eq _).2
      (cv_mono inf_le_left (D.Uop_sub hs hm h h le_rfl ⟨x, hx⟩))⟩
  have inj : Function.Injective t := (injective_iff_map_eq_zero _).2 fun _ => pi_eq_zero.1
  have sur : Function.Surjective (t.restrict hI) :=
    LinearMap.surjective_of_injective fun a b e => Subtype.ext (inj (congrArg Subtype.val e))
  have key : ∀ (k : ℕ) z, (t ^ k) z ∈ I → z ∈ I := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro z hz
      obtain ⟨w, e⟩ := sur ⟨_, ih _ (by rwa [pow_succ] at hz)⟩
      exact inj (congrArg Subtype.val e) ▸ w.2
  obtain ⟨x, hx, rfl⟩ := D.lift_L hs h hy
  obtain ⟨k, hk⟩ := (D.lift hs hm h hx).exists
  refine key k _ ⟨_, ej_mem_fx hs (D.J_cpt m) _, ((Submodule.Quotient.eq _).2 hk).trans ?_⟩
  rw [← map_pow]; rfl
theorem jac_adm (ha : Admis π) (h : μ ∈ D.Λ) : Admis (D.jac π μ) :=
  (D.levi μ h).adm_iff.2 ⟨D.jac_smooth ha.1, fun m hm => by
    have := fd_adm ha (D.J_open m)
    rw [← D.jacquet ha.1 hm h]; infer_instance⟩
variable [MeasurableSpace G] [BorelSpace G]
theorem vol_bd (μ0 : Measure G) [μ0.IsHaarMeasure] (hm : 0 < m) (h : μ ∈ D.Λ) {c : NNReal}
    (hc : IsMod (D.U μ) (D.t μ) c) (k : ℕ) {g : G} (hg : ∀ x, g⁻¹ * x * g = (D.t μ ^ k)⁻¹ * x * D.t μ ^ k) :
    μ0 (D.J m) ≤ c ^ k * μ0 ((D.J m : Set G) * {g} * (D.J m : Set G)) := by
  obtain ⟨ν, hν, e⟩ := hc
  have e' : ∀ k : ℕ, ∀ s : Set G, MeasurableSet s →
      ν {x | (D.t μ ^ k)⁻¹ * x.1 * D.t μ ^ k ∈ s} = c ^ k * ν {x | x.1 ∈ s} := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro s hs
      have := e {y | (D.t μ ^ k)⁻¹ * y * D.t μ ^ k ∈ s} (Continuous.measurable (by fun_prop) hs)
      simp only [Set.mem_setOf_eq, ih s hs] at this
      rw [pow_succ' (c : ENNReal), mul_assoc, ← this]; congr 2; ext x; rw [pow_succ']; simp [mul_assoc]
  let B : Subgroup (D.U μ) := ((D.J m).comap (MulAut.conj g⁻¹).toMonoidHom).comap (D.U μ).subtype
  have hB : ∀ x, x ∈ B ↔ g⁻¹ * x.1 * g ∈ D.J m := fun x => by simp [B, Subgroup.mem_subgroupOf]
  have ho : IsOpen (B : Set (D.U μ)) := by
    rw [show (B : Set (D.U μ)) = (fun x => g⁻¹ * x.1 * g) ⁻¹' D.J m from Set.ext hB]
    exact (D.J_open m).preimage (by fun_prop)
  have le : ∀ k : ℕ, ∀ x ∈ D.U μ, (D.t μ ^ k)⁻¹ * x * D.t μ ^ k ∈ D.J m → x ∈ D.J m := fun k x hx hj => by
    have := D.conj_P hm (nsmul_mem h k) (p := (D.t μ ^ k)⁻¹ * x * D.t μ ^ k) ?_ hj
    · rw [D.t_nsmul h] at this; simpa [mul_assoc] using this
    · have h1 := D.P_nsmul (μ := -μ) k
      rw [neg_neg, smul_neg, neg_neg] at h1
      have h2 := pow_mem (D.L_le μ (D.t_L h μ)) k
      exact h1 (mul_mem (mul_mem (inv_mem h2) (D.U_le μ hx)) h2)
  have cp : IsCompact {x : D.U μ | x.1 ∈ D.J m} := (D.U_closed μ).isClosedEmbedding_subtypeVal.isCompact_preimage (D.J_cpt m)
  obtain ⟨T, h1, h2, h3⟩ := exists_coset_reps ho cp fun b hb j hj =>
    mul_mem hb (le k _ j.2 (hg _ ▸ (hB j).1 hj))
  have a1 : ν {x | x.1 ∈ D.J m} ≤ T.card * (c ^ k * ν {x | x.1 ∈ D.J m}) := by
    refine (measure_mono (t := ⋃ s ∈ T, (fun x => s⁻¹ * x) ⁻¹' B) fun b hb =>
      let ⟨s, a, b⟩ := h2 b hb; Set.mem_iUnion₂.2 ⟨s, a, b⟩).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
    have := e' k _ (D.J_open m).measurableSet
    simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul]
    rw [show (B : Set (D.U μ)) = {x | (D.t μ ^ k)⁻¹ * x.1 * D.t μ ^ k ∈ (D.J m : Set G)} from
      Set.ext fun x => (hB x).trans (by rw [hg]; rfl), this]; rfl
  have a2 : T.card * μ0 (D.J m) ≤ μ0 ((D.J m : Set G) * {g} * (D.J m : Set G)) := by
    refine le_trans (le_of_eq ?_) (measure_mono (s := ⋃ s ∈ T, (fun x => (s.1 * g)⁻¹ * x) ⁻¹' D.J m) fun x hx => ?_)
    · rw [measure_biUnion_finset]
      · simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul]
      · intro s hs s' hs' ne
        refine Set.disjoint_left.2 fun x a b => ne (h3 s hs s' hs' ((hB _).2 ?_))
        simpa [mul_assoc] using (D.J m).mul_mem a ((D.J m).inv_mem b)
      · exact fun _ _ => ((D.J_open m).preimage (by fun_prop)).measurableSet
    · obtain ⟨s, a, b⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨_, ⟨s.1, h1 s a, g, rfl, rfl⟩, _, b, by simp [mul_assoc]⟩
  have n0 : ν {x | x.1 ∈ D.J m} ≠ 0 :=
    (((D.J_open m).preimage continuous_subtype_val).measure_pos ν ⟨1, (D.J m).one_mem⟩).ne'
  have a3 : (1 : ENNReal) ≤ T.card * c ^ k := by
    rw [← mul_assoc] at a1
    exact (ENNReal.mul_le_mul_iff_left n0 cp.measure_lt_top.ne).1 (by rwa [one_mul])
  calc μ0 (D.J m) = 1 * μ0 (D.J m) := (one_mul _).symm
    _ ≤ T.card * c ^ k * μ0 (D.J m) := by gcongr
    _ = c ^ k * (T.card * μ0 (D.J m)) := by ring
    _ ≤ _ := by gcongr
theorem casselman_exponent_bound_of_squareIntegrable (μ0 : Measure G) [μ0.IsHaarMeasure] (hs : Smooth π) (hi : Irred π) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (pos : ∀ x, x ≠ 0 → 0 < (ip x x).re) (inv : ∀ g x y, ip (π g x) (π g y) = ip x y) {S : Set G}
    (hS : (D.G0 : Set G) ⊆ S) (sq : ∀ x, ∫⁻ g in S, ‖ip x (π g x)‖ₑ ^ 2 ∂μ0 < ⊤) (h : μ ∈ D.Λ) {c : NNReal}
    (hc : IsMod (D.U μ) (D.t μ) c) : AnnBd π (D.U μ) (D.t μ) (Real.sqrt c) := by
  have := hi.1
  obtain ⟨x0, hx0⟩ := exists_ne (0 : V)
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence hs x0
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  set A := D.Uop hs m μ
  obtain ⟨q, hq, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ A.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hq nd
  refine ⟨q, (monic_X_pow _).of_mul_monic_left (hq ▸ A.charpoly_monic), fun lam hl => ⟨fun e => nd ?_, ?_⟩, fun y => ?_⟩
  · rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact e ▸ hl
  · obtain ⟨x, ex⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly A lam).2 (by rw [hq]; simp [hl])).exists_hasEigenvector
    have xn : ip x.1 x.1 ≠ 0 := fun e => by simpa [e] using pos x.1 fun e => ex.2 (Subtype.ext e)
    have orth : ∀ y, ip x.1 (ej hs (D.J_cpt m) y) = ip x.1 y := fun y => by
      rw [← sub_eq_zero, ← map_sub]
      exact coinvariantsKer_le₂ (S := LinearMap.ker (ip x.1)) (fun a ha ξ => by
        rw [LinearMap.mem_ker, map_sub, ← inv a x ξ, x.2 a ha, sub_self]) (ej_sub_mem_cv _ _ y)
    have ha := D.avg_mem h
    obtain ⟨d, hd⟩ := D.cen_scalar hs hi _ ha (D.avg_cen μ)
    have d1 : ‖d‖ = 1 := by
      have := congrArg norm (inv (D.t (D.avg μ)) x.1 x.1)
      simp only [hd, LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, smul_eq_mul, norm_mul, RingHom.id_apply,
        Complex.norm_conj, ← mul_assoc] at this
      have := mul_right_cancel₀ (norm_ne_zero_iff.2 xn) (this.trans (one_mul _).symm)
      nlinarith [norm_nonneg d]
    obtain ⟨C, hC⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (sq x.1)
    have key : ∀ k : ℕ, (‖lam‖ₑ ^ 2) ^ (NN ι * k) * (‖ip x.1 x.1‖ₑ ^ 2 * μ0 (D.J m)) ≤ c ^ (NN ι * k) * C := fun k => by
      let g := D.t μ ^ (NN ι * k) * (D.t (D.avg μ) ^ k)⁻¹
      have cm : ∀ y, Commute (D.t (D.avg μ) ^ k) y := fun y => Commute.pow_left (D.t_cen ha (D.avg_cen μ) y) k
      have g0 : g ∈ D.G0 := by
        have : ∀ (a : G) (k : ℕ), D.hc (a ^ k) = k • D.hc a := fun a k => by
          induction k with
          | zero => simpa using D.hc_K (one_mem _)
          | succ k ih => rw [pow_succ, hc_mul, ih, succ_nsmul]
        rw [mem_G0, hc_mul, hc_inv, this, this, D.hc_t h, D.hc_t ha, D.avg_of_cen (D.avg_cen μ), smul_smul, mul_comm,
          add_neg_cancel]
      have v1 := D.vol_bd μ0 hm h hc (NN ι * k) (g := g) fun y => by
        simp only [g, _root_.mul_inv_rev, inv_inv]; rw [(cm _).eq, mul_assoc _ _ y, (cm y).eq, ((cm _).inv_left.eq).symm]; group
      have c1 : ‖ip x.1 (π g x.1)‖ₑ = ‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ := by
        have e1 : ip x.1 (π (D.t μ ^ (NN ι * k)) x.1) = lam ^ (NN ι * k) * ip x.1 x.1 := by
          rw [← orth, ← D.t_nsmul h, ← Uop_val, D.Uop_pow hs hm h, ex.pow_apply]; simp
        have e2 : π (D.t μ ^ (NN ι * k)) x.1 = d ^ k • π g x.1 := by
          rw [← inv_mul_cancel_right (D.t μ ^ (NN ι * k)) (D.t (D.avg μ) ^ k), pi_mul, map_pow π (D.t (D.avg μ)), hd]
          simp [g, _root_.smul_pow]
        rw [e2, map_smul, smul_eq_mul] at e1
        have := congrArg enorm e1
        rwa [enorm_mul, enorm_mul, enorm_pow, enorm_pow, ← ofReal_norm_eq_enorm d, d1, ENNReal.ofReal_one, one_pow,
          one_mul] at this
      set Ω := (D.J m : Set G) * {g} * (D.J m : Set G)
      have c2 : ∀ y ∈ Ω, y ∈ S ∧ ‖ip x.1 (π y x.1)‖ₑ ^ 2 = (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ 2 := by
        rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
        refine ⟨hS (mul_mem (mul_mem (D.K_le_G0 (D.J_le m ha)) g0) (D.K_le_G0 (D.J_le m hb))), ?_⟩
        rw [← c1]; simp only [pi_mul _ b, pi_mul a, x.2 b hb]
        rw [← inv a x.1 (π g x.1), x.2 a ha]
      have c3 : (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ 2 * μ0 Ω ≤ C := by
        rw [← setLIntegral_const, ← setLIntegral_congr_fun (D.J_open m).mul_left.measurableSet fun y hy => (c2 y hy).2]
        exact (lintegral_mono_set fun y hy => (c2 y hy).1).trans hC.1.le
      calc _ = (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ 2 * μ0 (D.J m) := by ring
        _ ≤ (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ 2 * (c ^ (NN ι * k) * μ0 Ω) := by gcongr
        _ = c ^ (NN ι * k) * ((‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ 2 * μ0 Ω) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨w, hw⟩ : ∃ w : NNReal, μ0 (D.J m) = w := ⟨_, (ENNReal.coe_toNNReal (D.J_cpt m).measure_lt_top.ne).symm⟩
    have w0 : 0 < w := by exact_mod_cast hw ▸ (D.J_open m).measure_pos μ0 ⟨1, one_mem _⟩
    refine Real.le_sqrt_of_sq_le (not_lt.1 fun lt => ?_)
    have k2 : ∀ k : ℕ, (‖lam‖ ^ 2) ^ (NN ι * k) * (‖ip x.1 x.1‖ ^ 2 * w) ≤ (c : ℝ) ^ (NN ι * k) * C := fun k => by
      have := key k
      rw [hw, enorm_eq_nnnorm, enorm_eq_nnnorm] at this
      exact_mod_cast this
    have l0 : 0 < ‖lam‖ ^ 2 := c.2.trans_lt lt
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((c : ℝ) / ‖lam‖ ^ 2) ^ NN ι) (by positivity)
      (pow_lt_one₀ (by positivity) ((div_lt_one l0).2 lt) NN_pos.ne')).mul_const (C : ℝ)
    rw [zero_mul] at this
    refine absurd (ge_of_tendsto' this fun k => (?_ : ‖ip x.1 x.1‖ ^ 2 * w ≤ _)) (not_le.2 (by positivity))
    rw [← pow_mul, div_pow, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; exact k2 k
  · have st : ∀ z ∈ cv π (D.U μ), π (D.t μ) z ∈ cv π (D.U μ) := fun _ => D.torus_apply_mem_jacquetKernel h
    have cong : ∀ (r : ℂ[X]) (x : fx π (D.J m)), aeval (π (D.t μ)) r x.1 - (aeval A r x).1 ∈ cv π (D.U μ) := fun r => by
      induction r using Polynomial.induction_on with
      | C a => simp
      | add p q hp hq => intro x; convert add_mem (hp x) (hq x) using 1; simp only [map_add, LinearMap.add_apply, Submodule.coe_add]; abel
      | monomial k a ih =>
        intro x
        rw [pow_succ', mul_left_comm, map_mul, map_mul (aeval A), aeval_X, aeval_X]
        convert sub_mem (st _ (ih x)) (cv_mono inf_le_left (D.Uop_sub hs hm h h le_rfl (aeval A (C a * X ^ k) x))) using 1
        simp only [map_sub, Module.End.mul_apply]; abel
    have base : ∀ x ∈ fx π (D.J m), aeval (π (D.t μ)) q x ∈ cv π (D.U μ) := fun x hx => by
      have := cong A.charpoly ⟨x, hx⟩
      rw [A.aeval_self_charpoly, hq, map_mul, map_pow, aeval_X, ← map_pow, ← D.t_nsmul h] at this
      simp only [Module.End.mul_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, sub_zero] at this
      generalize rootMultiplicity 0 A.charpoly = N at this
      have := D.torus_apply_mem_jacquetKernel (neg_mem (nsmul_mem h N)) this
      rw [D.t_neg (nsmul_mem h _)] at this
      simpa [pi_inv] using this
    refine gen_le' (π := π) (S := {x0}) (A := (cv π (D.U μ)).comap (aeval (π (D.t μ)) q)) ?_ (show y ∈ _ by simp [irr_gen hi hx0])
    rintro g x rfl
    obtain ⟨p, k, hp, hk, rfl⟩ := D.iwa μ h g
    obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec h hp
    have e1 := G2.aeval_mem st q _ (action_sub_mem_coinvariantsKer (π := π) hu (π l (π k x)))
    have e2 : Commute (aeval (π (D.t μ)) q) (π l) := by
      have c : Commute (π (D.t μ)) (π l) := by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, D.t_comm h hl]
      rw [aeval_eq_sum_range]
      exact Commute.sum_left _ _ _ fun i _ => (c.pow_left i).smul_left _
    have e3 := action_mem_coinvariantsKer_of_conj (D.conj_mem_unipotentRadical₂ μ l (D.L_le μ hl)) (base _ (D.compact_apply_mem_fixed hk hx))
    rw [← Module.End.mul_apply, ← e2.eq] at e3
    simpa [pi_mul] using add_mem e1 e3
end LocalHarmonicAnalysis.Jac.JD
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics Jac
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem casselmanCriterionGL_holds : CasselmanCriterionGL v := fun ι _ _ δ μ t c ht hc => by
  obtain rfl : t = (glD v ι).t μ := ((glD v ι).φ_t trivial).trans (Units.ext ht.symm) |>.symm
  refine (glD v ι).casselman_exponent_bound_of_squareIntegrable (normalizedHaar _ (IntegralGLSubgroup v ι)) δ.smooth δ.irr δ.ip δ.ip_pos δ.ip_inv (fun g hg => ?_)
    (fun x => δ.sq x x) trivial hc
  have := (glD v ι).blockNorm_eq_one_of_mem (p := fun _ => True) (fun _ _ _ => Iff.rfl) hg
  rwa [JD.bn, show (glD v ι).bm (fun _ => True) g = g.val.submatrix (Equiv.subtypeUnivEquiv fun _ => trivial)
    (Equiv.subtypeUnivEquiv fun _ => trivial) from rfl,
    det_submatrix_equiv_self] at this
theorem inCassL (n : ℕ) : CasselmanCriterionLevi v n := fun lam μ τ t c ht hc => by
  have h : wtL μ ∈ (symplecticLeviJacquetData v lam).Λ := symplecticWeight_mem_cocharacters (v := v) μ
  obtain rfl : t = (symplecticLeviJacquetData v lam).t (wtL μ) := (symplecticLeviJacquetData v lam).emb.injective (by
    rw [(symplecticLeviJacquetData v lam).φ_t h, ← symplecticToGL_t, ← ht]; rfl)
  have e : (localUnipotentRadicalSp v μ).subgroupOf (leviSp v lam) = (symplecticLeviJacquetData v lam).U (wtL μ) :=
    Subgroup.ext fun g => mem_unipotentRadicalSp.trans (mem_unipotentRadicalGL (g := symplecticToGL g.1)).symm
  rw [e] at hc ⊢
  have := locallyCompactSpace_closed_subgroup (G1.leviSp_closed (v := v) lam)
  have := (normalizedHaar_spec_of_isCompact_isOpen (B := {g : leviSp v lam | g.1 ∈ Kv n v})
    ((G1.leviSp_closed lam).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv n v)⟩).1
  exact (symplecticLeviJacquetData v lam).casselman_exponent_bound_of_squareIntegrable _ τ.smooth τ.irr τ.ip τ.ip_pos τ.ip_inv
    (fun g hg c => (symplecticLeviJacquetData v lam).blockNorm_eq_one_of_mem (p := fun a => wtL lam a = c) (fun a b r => by simp only [show wtL lam a = wtL lam b from r.2]) hg)
    (fun x => τ.sq x x) h hc
end LocalHarmonicAnalysis
end
end

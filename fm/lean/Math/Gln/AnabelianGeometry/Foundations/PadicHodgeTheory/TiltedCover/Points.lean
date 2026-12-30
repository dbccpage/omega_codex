import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def TiltPointsClassInjection : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∃ (Q : ∀ j, B → HPlace B (L (X.w j).1))
    (io : AddSubgroup.closure {x : ∀ i, Pic B (L i) | ∃ j z, ‖z‖ < 1 ∧ x = Pi.single (X.w j).1 (df (Q j z) (Q j 0))} →+ C.toCe.Q),
    Function.Injective io ∧
    (∀ j z (hz : ‖z‖ < 1), io ⟨Pi.single (X.w j).1 (df (Q j z) (Q j 0)), AddSubgroup.subset_closure ⟨j, z, hz, rfl⟩⟩ = C.toCe.cl (C.pt j z)) ∧
    ∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)

section PtA
variable {K : Type} [NormedCommRing K]

theorem cl_one_eq_zero (hN : N1) (Cc : Ce K) : Cc.cl (1 : K) = 0 := by
  have h := ((hN K Cc).2.1 1 1 isUnit_one isUnit_one).1
  rw [mul_one] at h
  exact (left_eq_add.1 h)

theorem cl_prod_eq_sum (hN : N1) (Cc : Ce K) {ι : Type} (s : Finset ι) (g : ι → K) (hg : ∀ i, IsUnit (g i)) :
    Cc.cl (∏ i ∈ s, g i) = ∑ i ∈ s, Cc.cl (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using cl_one_eq_zero hN Cc
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    exact ((hN K Cc).2.1 _ _ (hg a) (Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one (fun i _ => hg i))).1
end PtA

section PtB
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O}

theorem principalUnit_pt (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) {y : S} (hy : ‖y‖ < 1) : U1 (C.pt j y) := by
  set g : LaurentCoefficientFamily r S := Pi.single j (Pi.single (-1) y) with hg
  have hb : ∀ j' i, ‖g j' i‖ ≤ ‖y‖ := by
    intro j' i
    by_cases hj : j' = j
    · subst hj
      simp only [g, Pi.single_eq_same]
      by_cases hi : i = -1
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · simp [g, Pi.single_eq_of_ne hj]
  have hex : ∃ x, C.co x = g := by
    refine (C.rg g).2 ⟨⟨‖y‖, hb⟩, fun j' => ?_⟩
    refine (tendsto_const_nhds (x := (0 : S))).congr' ?_
    filter_upwards [eventually_lt_atBot (-1 : ℤ)] with i hi
    by_cases hj : j' = j
    · subst hj; simp [g, Pi.single_eq_of_ne hi.ne]
    · simp [g, Pi.single_eq_of_ne hj]
  have hco : C.co (C.toLr.of g) = g := Classical.epsilon_spec hex
  show ‖(1 - C.toLr.of g) - 1‖ < 1
  rw [sub_sub_cancel_left, norm_neg]
  exact lt_of_le_of_lt ((C.nr _ ‖y‖ (norm_nonneg _)).2 (fun j' i => by rw [hco]; exact hb j' i)) hy
end PtB

theorem discPointsClassMap_of_tiltPointsClassInjection (hW1 : W1) (hN : N1) (hIo : TiltPointsClassInjection) : DiscPointsClassMap := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2
  obtain ⟨Q, io, hinj, hio, hval⟩ := hIo l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2
  obtain ⟨hN1, hN2, hN3⟩ := hN K C.toCe
  have hunit : ∀ v : K, U1 v → IsUnit v := fun v hv => by
    obtain ⟨v', -, hvv, -⟩ := hN1 v hv
    exact (Units.mkOfMulEqOne _ _ hvv).isUnit
  obtain ⟨N, hN0, hWN⟩ := hW1 r (IntegerSubring₃ k) S.D
  have hBac : IsAlgClosed B := Y.tt.1.ul.2.1
  have htop : IsAlgClosed (⊤ : Subfield B) := IsAlgClosed.of_ringEquiv B _ Subfield.topEquiv.symm
  have hle : C.toCe.G 1 ≤ io.range := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro g ⟨u, ⟨hu, -⟩, rfl⟩
    have hmem : C.toCe.cl u ∈ C.toCe.G 1 := AddSubgroup.subset_closure ⟨u, ⟨hu, hu.le⟩, rfl⟩
    obtain ⟨z, hzh, hz1, -, hzg⟩ := ((hN3 1 zero_le_one).1 _).1 hmem
    obtain ⟨y, hy, hprod⟩ := hWN B K C ⊤ z htop hzh hz1 (fun _ _ => Subfield.mem_top _)
    have hyl : ∀ j i, ‖y j i‖ < 1 := fun j i => by
      have h := lt_of_le_of_lt (hy j i).2 hz1
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 h
    rw [hzg, hprod, cl_prod_eq_sum hN C.toCe _ _ (fun j => Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2)
      isUnit_one (fun i _ => hunit _ (principalUnit_pt C j (hyl j i))))]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [cl_prod_eq_sum hN C.toCe _ _ (fun i => hunit _ (principalUnit_pt C j (hyl j i)))]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    exact ⟨_, hio j (y j i) (hyl j i)⟩
  let m : C.toCe.G 1 →+ ∀ i, Pic B (L i) :=
    (AddSubgroup.subtype _).comp ((AddMonoidHom.ofInjective hinj).symm.toAddMonoidHom.comp (AddSubgroup.inclusion hle))
  refine ⟨Q, m, fun j z hz => ⟨fun h => ?_, hval j z hz⟩⟩
  have key : (AddMonoidHom.ofInjective hinj).symm (AddSubgroup.inclusion hle ⟨C.toCe.cl (C.pt j z), h⟩) =
      ⟨Pi.single (X.w j).1 (df (Q j z) (Q j 0)), AddSubgroup.subset_closure ⟨j, z, hz, rfl⟩⟩ := by
    rw [AddEquiv.symm_apply_eq]
    exact Subtype.ext (hio j z hz).symm
  simp only [m, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, key, AddSubgroup.coe_subtype]
end PadicSections.G.LocalCurveModels

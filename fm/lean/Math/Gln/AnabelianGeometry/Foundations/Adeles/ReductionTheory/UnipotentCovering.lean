import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.Part02
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.RowVectorAction
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem exists_finite_cover_of_relIndex_ne_zero {G : Type} [Group G] {J' J : Subgroup G} (h : J'.relIndex J ≠ 0) :
    ∃ S : Set G, S.Finite ∧ ∀ g ∈ J, ∃ s ∈ S, s⁻¹ * g ∈ J' := by
  haveI : Finite (J ⧸ J'.subgroupOf J) := Nat.finite_of_card_ne_zero h
  refine ⟨Set.range fun c : J ⧸ J'.subgroupOf J => (c.out : G), Set.finite_range _, fun g hg => ⟨_, ⟨((⟨g, hg⟩ : J) : J ⧸ J'.subgroupOf J), rfl⟩, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨g, hg⟩ : J) : J ⧸ J'.subgroupOf J)))

theorem exists_divisor_adeles_eq_field_add {gen K0 om} {ψ : AddChar ka Om} (h : IsGlobalCharacterFrame ka K Om gen K0 om ψ) :
    ∃ E : B.HDiv ka K, 0 ≤ E ∧ ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ f : K, ξ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA E := by
  obtain ⟨R, hR⟩ := exists_isRep_of_isGlobalCharacterFrame h 0
  choose! D hD using exists_mem_repartitionSpace h.2.2.2.2.1.2.2.2.1
  obtain ⟨E, hE⟩ := (insert 0 (R.image D)).bddAbove
  have h0 : 0 ≤ E := hE (by simp)
  refine ⟨E, h0, fun ξ hξ => ?_⟩
  obtain ⟨ρ, ⟨h1, f, h2⟩, -⟩ := hR.2 ξ hξ
  refine ⟨f, ?_⟩
  have h3 : D ρ ≤ E := hE (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D h1)))
  convert add_mem (boundedAdeles_mono h0 h2) (boundedAdeles_mono h3 (hD ρ (hR.1 ρ h1))) using 1
  abel

theorem exists_unipotent_row_vecMul_mem_adeleLattice {E : B.HDiv ka K} (hE : ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ f : K, ξ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA E)
    {n : Fam ka K k} (hn : Up n) (a : Fin k) (m : ℕ) : ∃ y : Fin k → K, (∀ b, b ≤ a → y b = if a = b then 1 else 0) ∧
      ∀ b : Fin k, a < b → (b : ℕ) < m → (fun V => ∑ j, y j * (n V).val j b) ∈ PadicSections.K.RrA E := by
  induction m with
  | zero => exact ⟨fun b => if a = b then 1 else 0, fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨y, h1, h2⟩ := ih
    by_cases q : (a : ℕ) < m ∧ m < k
    · let c : Fin k := ⟨m, q.2⟩
      have hac : a < c := q.1
      obtain ⟨f, hf⟩ := hE _ (Submodule.sum_mem _ (t := Finset.univ) fun j _ => Submodule.smul_mem _ (y j) (entry_mem_adeles_of_isAdelicFamily hn.1 j c))
      refine ⟨fun j => y j - if j = c then f else 0, fun b hb => ?_, fun b hb hm => ?_⟩
      · simp [(hb.trans_lt hac).ne, h1 b hb]
      · have hbc : b ≤ c := Nat.lt_succ_iff.1 hm
        have e : ∀ V, (n V).val c b = if c = b then 1 else 0 := fun V => hn.2 V c b hbc
        rcases hbc.eq_or_lt with r | r
        · subst r
          convert hf using 1
          funext V
          simp [sub_mul, e, PadicSections.K.PrincipalRepartition]
        · convert h2 b hb r using 1
          funext V
          simp [sub_mul, e, r.ne']
    · refine ⟨y, h1, fun b hb hm => h2 b hb ?_⟩
      have : (a : ℕ) < b := hb
      have := b.2
      omega

theorem upperUnipotent_mul₃ {x y : GL (Fin k) K} (hx : Lo.Up x) (hy : Lo.Up y) : Lo.Up (x * y) := fun a b h => by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a, hx a a le_rfl, hy a b h]
  · simp
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with r | r
    · simp [hx a j r.le, r.ne']
    · simp [hy j b (h.trans r.le), (h.trans_lt r).ne']
  · simp

theorem const_mem_borel_of_upperTriangular {γ : GL (Fin k) K} (h : ∀ a b, b < a → γ.val a b = 0) : cst γ ∈ cG ka (⨅ j, MaximalParabolicSubgroup₂ k j K) :=
  Subgroup.subset_closure ⟨γ, Subgroup.mem_iInf.2 fun _ => Subgroup.subset_closure fun a b p q => h a b (p.trans_le q), rfl⟩

theorem exists_unipotent_mul_mem_conj_maximalCompact {E : B.HDiv ka K} (h0 : 0 ≤ E) (hE : ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∃ f : K, ξ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA E)
    {pi : P ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {n : Fam ka K k} (hn : Up n) :
    ∃ γ ∈ cG ka (⨅ j, MaximalParabolicSubgroup₂ k j K), IsInPrincipalCongruenceLevel 0 ((tp pi fun i : Fin k => ((i : ℕ) : ℤ) • E)⁻¹ * (γ * n) * tp pi fun i : Fin k => ((i : ℕ) : ℤ) • E) := by
  choose y h1 h2 using fun a => exists_unipotent_row_vecMul_mem_adeleLattice hE hn a k
  have hd : (Matrix.of y).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular, Finset.prod_eq_one]
    · exact one_ne_zero
    · intro a _
      simpa using h1 a a le_rfl
    · intro a b q
      simpa [(show b < a from q).ne'] using h1 a b (le_of_lt q)
  let γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  have hγ : Lo.Up γ := h1
  refine ⟨cst γ, const_mem_borel_of_upperTriangular fun a b q => by simpa [q.ne'] using hγ a b q.le, kn_zero_iff_forall_mem_kx.2 fun V => ?_⟩
  refine (mem_kx_iff_of_up ((local_unipotent_conj_pow_iff (pi V) _).2 (upperUnipotent_mul₃ hγ (hn.2 V)))).2 fun a b q => ?_
  have e := pw_inv_mul_mul_pw_sub_one_apply (pi V) (fun i : Fin k => (((i : ℕ) : ℤ) • E) V) (γ * n V) a b
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne q.ne, sub_zero, sub_zero] at e
  rw [e, ← V.1.valuation_le_one_iff, map_mul, map_zpow₀]
  have h3 : V.1.valuation ((γ * n V).val a b) ≤ _ := h2 a b q b.2 V _ (hpi V)
  have h4 := B.Voc_unif_ne_zero V (hpi V)
  refine (mul_le_mul_left h3 _).trans ?_
  rw [← zpow_add₀ h4]
  refine zpow_le_one₀ (zero_lt_iff.2 h4) (hpi V).1.le ?_
  have h5 : (0 : ℤ) ≤ E V := h0 V
  have h6 : ((a : ℕ) : ℤ) + 1 ≤ (b : ℕ) := by exact_mod_cast (show (a : ℕ) < b from q)
  simp only [Finsupp.smul_apply, smul_eq_mul]
  nlinarith

theorem exists_borel_triangular_of_sub_principal (hc : ∀ γ, IsAdelicFamily (cst γ : Fam ka K k)) {g : Fam ka K k} {D D' : Fin k → B.HDiv ka K} (h : Tri g D)
    (hp : ∀ i, D i - D' i ∈ B.Prin ka K) : ∃ γ ∈ cG ka (⨅ j, MaximalParabolicSubgroup₂ k j K), Tri (γ * g) D' := by
  choose f h1 h2 using fun i => neg_mem (hp i)
  have hd : (Matrix.diagonal f).det ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using h1
  let γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  have hγ : γ.val = Matrix.diagonal f := rfl
  refine ⟨cst γ, const_mem_borel_of_upperTriangular fun a b q => by simp [hγ, q.ne'], isAdelicFamily_mul (hc γ) h.1, fun V => ?_⟩
  obtain ⟨b, b1, b2, b3⟩ := h.2 V
  refine ⟨γ * b, by simpa [cst, mul_assoc] using b1, fun i j q => by simp [hγ, b2 i j q], fun i t ht => ?_⟩
  rw [Units.val_mul, hγ, Matrix.diagonal_mul, map_mul, b3 i t ht, h2 i V t ht, ← zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  simp

theorem reduction_finiteness_holds (g0 : G0) (t0 : T0) : T3 := by
  intro ka K Om _ _ _ _ gen K0 om ψ k hF N e hN
  obtain ⟨-, gc, gN⟩ := g0 ka K Om gen K0 om ψ k hF
  have tt := t0 ka K Om gen K0 om ψ k hF
  obtain ⟨E, h0, hE⟩ := exists_divisor_adeles_eq_field_add hF
  haveI := hF.1
  choose S hS using (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF.2.1).2.1
  choose t ht using hF.2.2.2.2.1.2.2.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun q => B.Voc_unif_ne_zero V (ht V) (by simp [q])
  have hpi : ∀ V, B.IsUnif V (pi V : K) := ht
  obtain ⟨d, hd⟩ : ∃ d, d = tp pi fun i : Fin k => ((i : ℕ) : ℤ) • E := ⟨_, rfl⟩
  have J0 := (gN 0 le_rfl).1
  obtain ⟨T, T1, T2⟩ := exists_finite_cover_of_relIndex_ne_zero (gN N hN).2.1
  have key : ∀ D' : Fin k → B.HDiv ka K, ∃ Y : Set (Fam ka K k), Y.Finite ∧ ∀ g, Tri g D' →
      ∃ y ∈ Y, ∃ γ ∈ cG ka (⨅ j, MaximalParabolicSubgroup₂ k j K), ∃ h ∈ AdelicCongruenceSubgroup k N, y = γ * g * h := by
    intro D'
    obtain ⟨-, N', n1, -, n2⟩ := (gN 0 le_rfl).2.2.1 (d⁻¹ * tp pi D') (isAdelicFamily_mul (isAdelicFamily_inv (hd ▸ adelic_torus_power pi _)) (adelic_torus_power pi _))
    obtain ⟨R, R1, R2⟩ := exists_finite_cover_of_relIndex_ne_zero (gN N' n1).2.1
    refine ⟨Set.image2 (fun r s => d * r * d⁻¹ * tp pi D' * s) R T, R1.image2 _ T1, fun g hg => ?_⟩
    obtain ⟨n, h, hn, hh, rfl⟩ := ((tt g hg.1).2 D' pi hpi).1.1 hg
    obtain ⟨γ, c1, c2⟩ := exists_unipotent_mul_mem_conj_maximalCompact h0 hE hpi hn
    rw [← hd] at c2
    obtain ⟨r, r1, r2⟩ := R2 _ ((J0 _).2 c2)
    obtain ⟨s, s1, s2⟩ := T2 _ (mul_mem ((J0 _).2 (n2 _ (((gN N' n1).1 _).1 r2))) ((J0 _).2 hh))
    refine ⟨_, ⟨r, r1, s, s1, rfl⟩, γ, c1, _, inv_mem s2, ?_⟩
    group
  choose Y Y1 Y2 using key
  refine (((Set.Finite.pi' fun i => (S (e i)).finite_toSet).biUnion fun D' _ => Y1 D').image (Quot.mk _)).subset ?_
  rintro c ⟨D, hD, he⟩
  choose D' d1 d2 using fun i => hS _ _ (he i)
  obtain ⟨γ, c1, c2⟩ := exists_borel_triangular_of_sub_principal (fun γ => (gc γ).1) hD d2
  obtain ⟨y, y1, γ', c3, h, hh, rfl⟩ := Y2 D' _ c2
  refine ⟨_, Set.mem_biUnion d1 y1, ?_⟩
  refine Eq.trans (Quot.sound ⟨γ' * γ, mul_mem c3 c1, h, hh, ?_⟩).symm (Quot.out_eq c)
  group
end PadicSections.G.FunctionFieldLanglands.B2

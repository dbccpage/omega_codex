import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.BaseVector
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.ContractingCells
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap Topology
open ArtinAllFields.Loc.IwahoriSchwartzHecke (Contr)
open _root_.ArtinAllFields.Top.PrincipalSeries₂ (MaximalCompactSubgroup mem_maximalCompactSubgroup_iff isCompact_maximalCompactSubgroup cong_le)

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem cont_loc (v : Pl K) : Continuous (ArithmeticGroupCohomology.localToAdelicGL (ι := Fin N) v) := Continuous.units_map _ (continuous_matrix fun i j =>
  (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) fun u => by rw [Matrix.one_apply]; split_ifs <;> simp).comp
    (continuous_id.matrix_elem i j))

theorem localMatrix_locGL_of_ne (v w : Pl K) (x : GL (Fin N) (v.adicCompletion K)) (e : w ≠ v) : evG w (ArithmeticGroupCohomology.localToAdelicGL v x) = 1 :=
  ArtinAllFields.Top.PrincipalSeries₂.cmp_loc_ne e x

theorem localMatrix_locGL_self (v : Pl K) (x : GL (Fin N) (v.adicCompletion K)) : evG v (ArithmeticGroupCohomology.localToAdelicGL v x) = x :=
  ArtinAllFields.Top.PrincipalSeries₂.cmp_loc_self x

theorem glue_ind (inj : Function.Injective fun j => (g j).w) (h : ∀ j, GL (Fin N) ((g j).w.adicCompletion K))
    (P : GA K N → Prop) (p1 : P 1) (pm : ∀ j x, P x → P (ArithmeticGroupCohomology.localToAdelicGL (g j).w (h j) * x)) :
    ∃ x, P x ∧ (∀ j, evG (g j).w x = h j) ∧ ∀ v, v ∉ pQ g → evG v x = 1 := by
  suffices ∀ s : Finset ι, ∃ x, P x ∧ (∀ j, evG (g j).w x = if j ∈ s then h j else 1) ∧ ∀ v, v ∉ pQ g → evG v x = 1 by
    obtain ⟨x, a, b, c⟩ := this Finset.univ
    exact ⟨x, a, fun j => by simpa using b j, c⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, p1, fun j => by simp, fun v _ => map_one _⟩
  | insert k s hk ih =>
    obtain ⟨x, a, b, c⟩ := ih
    refine ⟨_, pm k x a, fun j => ?_, fun v hv => ?_⟩
    · rw [map_mul, b]
      by_cases e : j = k
      · subst e; rw [localMatrix_locGL_self, if_neg hk, mul_one, if_pos (Finset.mem_insert_self _ _)]
      · rw [localMatrix_locGL_of_ne _ _ _ (fun e' => e (inj e')), one_mul]
        simp [Finset.mem_insert, e]
    · rw [map_mul, c v hv, localMatrix_locGL_of_ne _ _ _ (fun e' => hv ⟨k, e'.symm⟩), one_mul]

def Gam (g : ι → Gen K) (a : ∀ j, Fin N → ((g j).w.adicCompletion K)ˣ) : Submonoid (GA K N) :=
  Submonoid.closure {x | x ∈ MaximalCompactSubgroup N K ∧ ∀ j, Cell (a j) (evG (g j).w x)}

variable (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I)
include hc

theorem mem_Gam {a : ∀ j, Fin N → ((g j).w.adicCompletion K)ˣ} (ha : ∀ j, Contr 1 (a j)) {x : GA K N} :
    x ∈ Gam g a ↔ x ∈ MaximalCompactSubgroup N K ∧ ∀ j, Cell (a j) (evG (g j).w x) := by
  refine ⟨fun h => ?_, fun h => Submonoid.subset_closure h⟩
  induction h using Submonoid.closure_induction with
  | mem x h => exact h
  | one => exact ⟨one_mem _, fun j => by rw [map_one]; exact upper_mem (tame hc j) Matrix.blockTriangular_one (one_mem _)⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, fun j => by rw [map_mul]; exact (hx.2 j).mul (tame hc j) (ha j) (hy.2 j)⟩

theorem exists_group {a : ∀ j, Fin N → ((g j).w.adicCompletion K)ˣ} (ha : ∀ j, Contr 1 (a j)) :
    ∃ Γ : Subgroup (GA K N), IsOpen (Γ : Set (GA K N)) ∧ ∀ x, x ∈ Γ ↔ x ∈ MaximalCompactSubgroup N K ∧ ∀ j, Cell (a j) (evG (g j).w x) := by
  set V : Subgroup (GA K N) := MaximalCompactSubgroup N K ⊓ ⨅ j, (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (ArtinAllFields.Loc.units _) ⊓
    (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)).comap (MulAut.conj (ArtinAllFields.Loc.diag (a j))⁻¹).toMonoidHom).comap (evG (g j).w) with hV
  have oK : IsOpen (MaximalCompactSubgroup N K : Set (GA K N)) := Subgroup.isOpen_mono (cong_le 1) isOpen_cong
  have oV : IsOpen (V : Set (GA K N)) := by
    rw [hV, Subgroup.coe_inf, Subgroup.coe_iInf]
    refine oK.inter (isOpen_iInter_of_finite fun j => ?_)
    refine IsOpen.preimage (continuous_evalGL _) ((ArtinAllFields.Loc.isOpen_iwahori₈ (tame_units (tame hc j))).inter ?_)
    exact (ArtinAllFields.Loc.isOpen_iwahori₈ (tame hc j)).preimage (f := fun x => (ArtinAllFields.Loc.diag (a j))⁻¹ * x * ((ArtinAllFields.Loc.diag (a j))⁻¹)⁻¹)
      ((continuous_const.mul continuous_id).mul continuous_const)
  have le : ∀ x ∈ V, x ∈ MaximalCompactSubgroup N K ∧ ∀ j, Cell (a j) (evG (g j).w x) := fun x hx => by
    simp only [hV, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap] at hx
    refine ⟨hx.1, fun j => ⟨(hx.2 j).1, fun i k hik => ?_⟩⟩
    obtain ⟨q, hq, e⟩ : ∃ q ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j), evG (g j).w x = ArtinAllFields.Loc.diag (a j) * q * (ArtinAllFields.Loc.diag (a j))⁻¹ :=
      ⟨_, (hx.2 j).2, by simp [mul_assoc]⟩
    rw [e, ArtinAllFields.Loc.IwahoriSchwartzHecke.conj_apply, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 (by simp)) (((ArtinAllFields.Loc.mem_iwahori_iff₇ (tame hc j)).1 hq).2.1 i k hik)
  suffices inv : ∀ x ∈ Gam g a, x⁻¹ ∈ Gam g a by
    refine ⟨⟨Gam g a, fun {x} hx => inv x hx⟩, ?_, fun x => mem_Gam hc ha⟩
    exact Subgroup.isOpen_mono (H₁ := V) (fun x hx => (mem_Gam hc ha).2 (le x hx)) oV
  · intro x hxG
    have hx := (mem_Gam hc ha).1 hxG
    have fin : ((QuotientGroup.mk : GA K N → GA K N ⧸ V) '' (MaximalCompactSubgroup N K : Set (GA K N))).Finite := by
      have := QuotientGroup.discreteTopology oV
      exact (isCompact_maximalCompactSubgroup.image QuotientGroup.continuous_mk).finite_of_discrete
    have mt : Set.MapsTo (fun n : ℕ => ((x ^ n : GA K N) : GA K N ⧸ V)) Set.univ (QuotientGroup.mk '' (MaximalCompactSubgroup N K : Set (GA K N))) :=
      fun n _ => ⟨_, pow_mem hx.1 n, rfl⟩
    obtain ⟨m, -, n, -, ne, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo mt fin
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x ^ (k + 1) ∈ V := by
      rcases ne.lt_or_gt with l | l
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
        exact ⟨k, by simpa [show m + k + 1 = m + (k + 1) from rfl, pow_add] using QuotientGroup.eq.1 e⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
        exact ⟨k, by simpa [show n + k + 1 = n + (k + 1) from rfl, pow_add] using QuotientGroup.eq.1 e.symm⟩
    have : x⁻¹ = x ^ k * (x ^ (k + 1))⁻¹ := by rw [pow_succ', mul_inv_rev, mul_inv_cancel_left]
    rw [this]
    exact mul_mem (pow_mem hxG k) ((mem_Gam hc ha).2 (le _ (inv_mem hk)))

include hd

theorem Phi_surj (w : ps X (pQ g) δ) : ∃ c : GA K N ⧸ iwQ p N g →₀ R, ∀ y, Phi X g δ c y = w.1 y := by
  obtain ⟨off, eqv, sm⟩ := (Par.mem_ps finite_primeSet).1 w.2
  obtain ⟨f, ef⟩ : ∃ f : GA K N → R, f = w.1 := ⟨w.1, rfl⟩
  rw [← ef]
  replace off : ∀ a, f (part (pQ g) a) = f a := ef ▸ off
  replace sm : ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a := ef ▸ sm
  have eB {b : GA K N} (hb : Up g b) (x : GA K N) : f (x * b) = wtB X δ g b * f x := by
    obtain ⟨t, ht⟩ := exists_tri X hb
    rw [← off, map_mul, borelWeight_eq_of_isTriangular X ht, ← off x, ef]
    exact eqv ht _
  have smK : ∀ᶠ h in 𝓝 (1 : GA K N), ∀ k ∈ MaximalCompactSubgroup N K, ∀ a, f (k * h * a) = f (k * a) := by
    refine isCompact_maximalCompactSubgroup.eventually_forall_of_forall_eventually fun k _ => ?_
    have t : Filter.Tendsto (fun z : GA K N × GA K N => z.2 * z.1 * z.2⁻¹) (𝓝 (1, k)) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [t.eventually sm] with z hz a
    simpa [mul_assoc] using hz (z.2 * a)
  have loc (j : ι) : ∃ ε > (0 : ℝ), ∀ x : GL (Fin N) ((g j).w.adicCompletion K), (∀ i i', ‖x.val i i' - (1 : Matrix (Fin N) (Fin N) _) i i'‖ ≤ ε) →
      ∀ k ∈ MaximalCompactSubgroup N K, ∀ a, f (k * ArithmeticGroupCohomology.localToAdelicGL (g j).w x * a) = f (k * a) :=
    ArtinAllFields.Loc.IwahoriSchwartzHecke.exists_ball (((cont_loc (g j).w).tendsto' 1 1 (map_one _)).eventually smK)
  choose ε hε small using loc
  have con (j : ι) : ∃ a : Fin N → ((g j).w.adicCompletion K)ˣ, Contr (min (ε j) 1) a :=
    ArtinAllFields.Loc.IwahoriSchwartzHecke.exists_contr (tame hc j) (lt_min (hε j) one_pos)
  choose a ha using con
  have ha1 (j) : Contr 1 (a j) := (ha j).mono (min_le_right _ _)
  obtain ⟨t, -, ht, -⟩ := glue_ind (g := g) (N := N) hc.inj (fun j => ArtinAllFields.Loc.diag (a j)) (fun _ => True) trivial fun _ _ _ => trivial
  have tU : Up g t := fun j => by rw [ht, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _
  obtain ⟨Γ, oΓ, hΓ⟩ := exists_group hc ha1
  have split {γ : GA K N} (hγ : γ ∈ Γ) : ∃ e b, γ = e * b ∧ t⁻¹ * e * t ∈ iwQ p N g ∧ Up g b ∧ ∀ k ∈ MaximalCompactSubgroup N K, ∀ z, f (k * e * z) = f (k * z) := by
    have h (j : ι) := ((hΓ γ).1 hγ).2 j |>.split (tame hc j) (ha1 j) ((ha j).mono (min_le_left _ _)) (hε j).le
    choose e se ie ue using h
    obtain ⟨x, hx, cx, -⟩ := glue_ind hc.inj e (fun x => ∀ k ∈ MaximalCompactSubgroup N K, ∀ z, f (k * x * z) = f (k * z)) (by simp)
      fun j x ih k hk z => by
        rw [show k * (ArithmeticGroupCohomology.localToAdelicGL (g j).w (e j) * x) * z = k * ArithmeticGroupCohomology.localToAdelicGL (g j).w (e j) * (x * z) by group, small j _ (se j) k hk, ← mul_assoc, ih k hk]
    refine ⟨x, x⁻¹ * γ, (mul_inv_cancel_left x γ).symm, mem_iwahoriLevel_iff_localMatrix.2 fun j => ?_, fun j => ?_, hx⟩
    · rw [map_mul, map_mul, map_inv, cx, ht]; exact ie j
    · rw [map_mul, map_inv, cx]; exact ue j
  have back {q : GA K N} (hq : q ∈ iwQ p N g) : ∃ γ ∈ Γ, Up g (γ⁻¹ * (t * q * t⁻¹)) := by
    have h (j : ι) := cell_conj (tame hc j) (ha1 j) (mem_iwahoriLevel_iff_localMatrix.1 hq j)
    choose x hx ux using h
    obtain ⟨γ, hγ, cγ, -⟩ := glue_ind hc.inj x (fun z => z ∈ MaximalCompactSubgroup N K) (one_mem _) fun j z hz =>
      mul_mem (ArtinAllFields.Top.PrincipalSeries₂.loc_mem (ArtinAllFields.Loc.iwahori_le_maxCompact (tame_units (tame hc j)) (hx j).1)) hz
    refine ⟨γ, (hΓ γ).2 ⟨hγ, fun j => by rw [cγ]; exact hx j⟩, fun j => ?_⟩
    rw [map_mul, map_inv, cγ, map_mul, map_mul, map_inv, ht]; exact ux j
  have fin : ((QuotientGroup.mk : GA K N → GA K N ⧸ Γ) '' (MaximalCompactSubgroup N K : Set (GA K N))).Finite := by
    have := QuotientGroup.discreteTopology oΓ
    exact (isCompact_maximalCompactSubgroup.image QuotientGroup.continuous_mk).finite_of_discrete
  have outK {k : GA K N} (hk : k ∈ MaximalCompactSubgroup N K) : (k : GA K N ⧸ Γ).out ∈ MaximalCompactSubgroup N K := by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul Γ k
    rw [e]; exact mul_mem hk ((hΓ _).1 γ.2).1
  refine ⟨∑ x ∈ fin.toFinset, (f x.out * wtB X δ g t) • Finsupp.single ((x.out * t : GA K N) : GA K N ⧸ iwQ p N g) 1, fun y => ?_⟩
  obtain ⟨k, hk, b, hb, rfl⟩ : ∃ k ∈ MaximalCompactSubgroup N K, ∃ b, Up g b ∧ y = k * b := by
    obtain ⟨b, hb, h⟩ := BorelIwasawa.iwasawa y
    exact ⟨y * b, cong_le 1 h, b⁻¹, (up_of_mem_bor hb).inv, (mul_inv_cancel_right y b).symm⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : GA K N ⧸ Γ, x₀ = ↑k := ⟨_, rfl⟩
  have ox : x₀.out ∈ MaximalCompactSubgroup N K := hx₀ ▸ outK hk
  obtain ⟨γ, hγ, rfl⟩ : ∃ γ ∈ Γ, k = x₀.out * γ := by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul Γ k
    exact ⟨γ⁻¹, inv_mem γ.2, by rw [hx₀, e, mul_inv_cancel_right]⟩
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Phi_single X hc hd, smul_eq_mul]
  rw [Finset.sum_eq_single x₀]
  · obtain ⟨e, b₁, rfl, ei, hb₁, he⟩ := split hγ
    rw [show x₀.out * (e * b₁) * b = x₀.out * e * (b₁ * b) by group, show (x₀.out * t)⁻¹ * (x₀.out * e * (b₁ * b)) = t⁻¹ * e * t * (t⁻¹ * (b₁ * b)) by group,
      phi_eq X hc hd ei (tU.inv.mul (hb₁.mul hb)) rfl, he _ ox, eB (hb₁.mul hb), mul_assoc, ← borelWeight_mul X tU (tU.inv.mul (hb₁.mul hb)),
      mul_inv_cancel_left, mul_comm]
  · intro x hx ne
    obtain ⟨k', hk', rfl⟩ := fin.mem_toFinset.1 hx
    rw [phi_zero X, mul_zero]
    intro q hq b' hb' e
    refine ne ?_
    obtain ⟨γ', hγ', u⟩ := back hq
    set xo := (k' : GA K N ⧸ Γ).out with hxo
    have e' : γ'⁻¹ * xo⁻¹ * (x₀.out * γ) = γ'⁻¹ * (t * q * t⁻¹) * (t * b' * b⁻¹) := by
      rw [show q = (xo * t)⁻¹ * (x₀.out * γ * b) * b'⁻¹ by rw [e, mul_inv_cancel_right]]; group
    have mK : γ'⁻¹ * xo⁻¹ * (x₀.out * γ) ∈ MaximalCompactSubgroup N K :=
      mul_mem (mul_mem (inv_mem ((hΓ _).1 hγ').1) (inv_mem (outK hk'))) hk
    have mΓ : γ'⁻¹ * xo⁻¹ * (x₀.out * γ) ∈ Γ := (hΓ _).2 ⟨mK, fun j =>
      upper_mem (tame hc j) ((e' ▸ u.mul ((tU.mul hb').mul hb.inv)) j) (mem_maximalCompactSubgroup_iff.1 mK (g j).w)⟩
    have : xo⁻¹ * x₀.out ∈ Γ := by
      have := mul_mem (mul_mem hγ' mΓ) (inv_mem hγ)
      simpa [mul_assoc] using this
    rw [← QuotientGroup.out_eq' (k' : GA K N ⧸ Γ), ← QuotientGroup.out_eq' x₀]
    exact QuotientGroup.eq.2 this
  · exact fun h => absurd (fin.mem_toFinset.2 ⟨_, hk, hx₀.symm⟩) h

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity

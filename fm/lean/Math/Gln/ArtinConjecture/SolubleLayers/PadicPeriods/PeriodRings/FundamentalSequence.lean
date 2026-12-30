import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TensorShapiro
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} {s g : Γ p} {x y : BdRScalarExtension p}

variable (p) in
def ee : Subalgebra (Qp p) (BdRScalarExtension p) := (spn (BcrisFrobeniusInvariants p)).toSubalgebra (tmul_mem 1 (be p).one_mem) fun x y hx hy => by
  obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 hx
  obtain ⟨m, c, d, hd, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 hy
  rw [Finset.sum_mul_sum]
  exact sum_mem fun i _ => sum_mem fun j _ => by rw [Algebra.TensorProduct.tmul_mul_tmul]; exact tmul_mem _ ((be p).mul_mem (hb i) (hd j))

theorem mem_ee_iff_mem_span_frobeniusInvariants : x ∈ ee p ↔ x ∈ spn (BcrisFrobeniusInvariants p) := .rfl
theorem tmul_mem_ee (a : Qp p) {b} (h : b ∈ be p) : a ⊗ₜ b ∈ ee p := tmul_mem a h
theorem ga_mem_ee (g : Γ p) (h : x ∈ ee p) : ga g x ∈ ee p := by
  obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 h
  rw [map_sum]; exact sum_mem fun i _ => tmul_mem_ee _ (galois_mem_Be g (hb i))
theorem cob_mem_ee (h : x ∈ ee p) : cob χ g x ∈ ee p := sub_mem (Subalgebra.smul_mem _ (ga_mem_ee g h) _) h

theorem exists_mem_ee_component_sub_mem_fil (x : BdRScalarExtension p) : ∃ b ∈ ee p, ∀ s, cp s b - cp s x ∈ Fil p 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | tmul a x =>
    obtain ⟨b, h, f⟩ := exists_mem_Be_sub_mem_Fil_zero x
    exact ⟨_, tmul_mem_ee a h, fun s => by simpa [mul_sub] using fil_smul a (fil_σ s f)⟩
  | add x y a b =>
    obtain ⟨⟨a, ha, f⟩, b, hb, k⟩ := And.intro a b
    exact ⟨_, add_mem ha hb, fun s => by simpa only [map_add, add_sub_add_comm] using add_mem (f s) (k s)⟩

def co (φ : Qp p →ₗ[ℚ_[p]] ℚ_[p]) : BdRScalarExtension p →ₗ[ℤ_[p]] BdR p :=
  TensorProduct.lift (LinearMap.mul _ _ ∘ₗ qq.toLinearMap ∘ₗ φ.restrictScalars ℤ_[p])
@[simp] theorem co_tmul (φ) (a : Qp p) (b : BdR p) : co φ (a ⊗ₜ b) = qq (φ a) * b := rfl
@[simp] theorem galois_padic_fixed (q : ℚ_[p]) : σD g (qq q) = qq q := by rw [qq_eq_al_algebraMap, galois_al, g.commutes]
theorem al_padic_smul (q : ℚ_[p]) (a : Qp p) : al (q • a) = qq q * al a := by rw [Algebra.smul_def, map_mul, qq_eq_al_algebraMap]
theorem co_mem (φ) (h : x ∈ ee p) : co φ x ∈ be p := by
  obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 h
  simp only [map_sum, co_tmul]; exact sum_mem fun i _ => (be p).mul_mem (qq_mem_Be _) (hb i)

theorem expand {I : Type} (e : Module.Basis I ℚ_[p] (Qp p)) (x : BdRScalarExtension p) :
    ∃ T : Finset I, ∀ s, cp s x = ∑ i ∈ T, al (e i) * σD s (co (e.coord i) x) := by
  refine Eventually.exists (f := atTop) ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine (eventually_ge_atTop (e.repr a).support).mono fun T l s => ?_
    conv_lhs => rw [component_tmul, ← e.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ l _ (by simp), map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [al_padic_smul, co_tmul, map_mul, galois_padic_fixed, e.coord_apply]; ring
  | add x y a b => exact (a.and b).mono fun T h s => by simp only [map_add, h.1, h.2, mul_add, Finset.sum_add_distrib]

theorem const_of_co (h : x ∈ ee p) (f : ∀ φ, co φ x ∈ Fil p 0) : ∃ a : Qp p, x = a • 1 := by
  choose q hq using fun φ => exists_qq_eq_of_mem_Be_inter_Fil_zero (co_mem φ h) (f φ)
  have e := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
  obtain ⟨T, hT⟩ := expand e x
  exact ⟨∑ i ∈ T, q (e.coord i) • e i, component_ext fun s => by
    rw [component_smul, map_one, mul_one, hT, map_sum]; simp only [← hq, galois_padic_fixed, al_padic_smul, mul_comm]⟩

theorem exists_eq_smul_one_of_mem_ee (h : x ∈ ee p) (f : ∀ s, cp s x ∈ Fil p 0) : ∃ a : Qp p, x = a • 1 := const_of_co h fun φ => by
  obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 (mem_plus.2 f)
  simp only [map_sum, co_tmul, qq_eq_al_algebraMap]; exact sum_mem fun i _ => fil_smul _ (mem_Bplus.1 (hb i))

theorem Be_linearlyDisjoint {I : Type} {e : I → Qp p} (li : LinearIndependent ℚ_[p] e) (T : Finset I) (b : I → BdR p) (hb : ∀ i, b i ∈ be p)
    (h : ∑ i ∈ T, al (e i) * b i = 0) : ∀ i ∈ T, b i = 0 := by
  classical
  induction T using Finset.induction_on generalizing b with
  | empty => simp
  | insert j T nj ih =>
    have Z : ∀ b : I → BdR p, (∀ i, b i ∈ be p) → b j = 0 → ∑ i ∈ insert j T, al (e i) * b i = 0 → ∀ i ∈ insert j T, b i = 0 :=
      fun b hb z h => (Finset.forall_mem_insert ..).2 ⟨z, ih b hb (by rwa [Finset.sum_insert nj, z, mul_zero, zero_add] at h)⟩
    have m := T.mem_insert_self j
    generalize insert j T = S at *
    refine Z b hb (by_contra fun n => ?_) h
    have : ∀ i ∈ S, ∃ q, b i = qq q * b j := fun i hi => exists_eq_qq_mul_of_mem_Be (hb i) (hb j) n <|
      (S.eventually_all.2 fun i _ => ev_fix (e i)).mono fun g f => sub_eq_zero.1 <|
        Z (fun i => σD g (b i) * b j - b i * σD g (b j))
          (fun i => sub_mem (mul_mem (galois_mem_Be g (hb i)) (hb j)) (mul_mem (hb i) (galois_mem_Be g (hb j)))) (by ring) (by
          have k := congrArg (σD g) h
          simp +contextual only [map_sum, map_mul, galois_al, f, map_zero] at k
          simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, h, k, zero_mul, sub_self]) i hi
    choose! q hq using this
    refine n ((hq j m).trans ?_)
    rw [linearIndependent_iff'.1 li S q (al.injective (mul_right_cancel₀ n ?_)) j m, map_zero, zero_mul]
    rw [map_zero, zero_mul, ← h, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [al_padic_smul, hq i hi]; ring

theorem eq_zero_of_mem_ee_of_component_eq_zero (h : x ∈ ee p) (z : cp s x = 0) : x = 0 := by
  have e := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
  obtain ⟨T, hT⟩ := expand e x
  refine component_ext fun t => ?_
  rw [hT, map_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← inv_mul_cancel_right t s, PadicHodge.W.sD_mul,
    Be_linearlyDisjoint e.linearIndependent T _ (fun i => galois_mem_Be s (co_mem _ h)) ((hT s).symm.trans z) i hi, map_zero, mul_zero]

theorem exists_inv_mem_ee_of_cob_eq_zero (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (h : x ∈ ee p) (x0 : x ≠ 0) (e : ∀ g ∈ H, cob χ g x = 0) :
    ∃ y ∈ ee p, y * x = 1 := by
  classical
  have : ∀ δ : Γ p, ∃ y ∈ ee p, ∀ s, cp s y = σD δ (cp (δ⁻¹ * s) x) := fun δ => by
    obtain ⟨n, a, b, hb, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 h
    exact ⟨∑ i, δ (a i) ⊗ₜ b i, sum_mem fun i _ => tmul_mem_ee _ (hb i), by simp [PadicHodge.W.sD_mul]⟩
  choose y hy cy using this
  obtain ⟨U, o, hU⟩ := ex_open ((eventually_component_mul x).and (continuousOnInFiniteExtension_char ho hχ).2)
  obtain ⟨ι, _, δ, ⟨j, hj⟩, perm⟩ := PadicHodge.Z.cosets o
  have yj : y (δ j) = x := component_ext fun s => by rw [cy, ← (hU _ hj).1, mul_inv_cancel_left]
  have N : ∏ i, y (δ i) ∈ ee p := prod_mem fun i _ => hy _
  obtain ⟨a, ha⟩ := const_of_co N fun φ => mem_Fil_zero_of_stable_line_Be ho (isContinuousCharacterOn_prod .univ (fun i g => δ i (χ g : Qp p)⁻¹) fun i _ => (ch_of_isChar hχ).inv.gal _)
    (co_mem φ N) fun g hg => by
      obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (∏ i, δ i (χ g : Qp p)⁻¹)).2 fun t => by
        obtain ⟨π, h⟩ := perm t
        rw [map_prod]
        refine Fintype.prod_equiv π _ _ fun i => ?_
        obtain ⟨u, hu, e⟩ := h i
        rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply, map_inv₀ u, (hU u hu).2 g hg]
      refine ⟨q, by rw [← norm_algebraMap' (Qp p), hq]; simp only [norm_prod, norm_gal, norm_inv, norm_eq hχ ho hg]; simp, hq, ?_⟩
      have A : ∀ x, σD g (co φ x) = co φ (ga g x) ∧ co φ (algebraMap _ (Qp p) q • x) = qq q * co φ x := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero, smul_zero, mul_zero, and_self]
        | tmul a b => rw [TensorProduct.smul_tmul', algebraMap_smul]; simp [mul_assoc]
        | add x y a b => simp only [map_add, smul_add, a.1, a.2, b.1, b.2, mul_add, and_self]
      rw [(A _).1, ← (A _).2, hq]
      refine congrArg _ (component_ext fun s => ?_)
      rw [component_galoisAction, component_smul, map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrArg (cp ((δ i)⁻¹ * s)) (e g hg)
      rw [component_coboundary, map_zero, sub_eq_zero] at this
      rw [cy, cy, ← this, ← galois_al, ← map_mul, ← mul_assoc (al _), ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul, mul_assoc]
  have a0 : a ≠ 0 := by
    rintro rfl
    have := congrArg (cp 1) ha
    rw [component_smul, map_zero, zero_mul, map_prod] at this
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 this
    have := congrArg (σD (δ i)⁻¹) z
    rw [cy, ← PadicHodge.W.sD_mul, inv_mul_cancel, σD_one, map_zero] at this
    exact x0 (eq_zero_of_mem_ee_of_component_eq_zero h this)
  refine ⟨a⁻¹ • ∏ i ∈ Finset.univ.erase j, y (δ i), Subalgebra.smul_mem _ (prod_mem fun i _ => hy _) _, ?_⟩
  rw [smul_mul_assoc, ← yj, Finset.prod_erase_mul _ _ (Finset.mem_univ j), ha, inv_smul_smul₀ a0]

end ArtinSoluble.P.DeRhamPeriods₂

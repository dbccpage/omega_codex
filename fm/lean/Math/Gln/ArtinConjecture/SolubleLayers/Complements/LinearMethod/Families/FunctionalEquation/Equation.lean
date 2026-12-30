import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.Complex
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {K : IntermediateField ℚ Qb} [NumberField K] {π π' π₁ : Form} {v : QPlace} {χ ψ : GQ → ℂ_[p]} {S : Set QPlace} {per : ℤ → ℂ_[p]} {a u : ℂ_[p]}
open Complex Polynomial Pointwise

theorem Rel.insert (h : Rel B π S per a u) (le : π.G ≤ B.E) (b : π.IsBracket S ∅ (π.bracket S ∅)) (hS : Z.IsFinitePlaceSet π.G S) (hv : v ∉ S)
    {c : ℂ} {D : ℂ[X]} {m : ℤ} {r : ℝ} (g : ∀ s : ℂ, r < s.re → let y := ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)
      π.gamma (π.pl v) s * D.eval y = c * y ^ m * (π.euler (π.pl v)).eval y) :
    Rel B π (S ∪ Z.primeOf π.G v) per ((D.map B.ι).eval 1 * a) (B.ι c * u) := by
  obtain ⟨F, hF, e, he, rfl, rfl, h⟩ := h
  obtain ⟨_, _, _, -, -, -, z, -⟩ := Partner.locWell.1 _ (π.pl v) (Aut.tc le)
  have d := diff_q (LocalCorrespondence.lf (π.pl v))
  have q1 := Z.Form.FC.one_lt_q (LocalCorrespondence.lf (π.pl v))
  refine ⟨_, mul_mem (mem_hol (D.differentiable.comp d)) hF, _,
    mul_mem (mem_hol ((d.zpow (m := m) (.inl fun s => cpow_ne_zero_iff.2 (.inl (Z.Form.FC.q_ne _)))).const_mul c)) he,
    by simp [mul_left_comm], by simp, ?_⟩
  have l : Tendsto (fun s : ℂ => ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)) (comap re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_natCast_cpow_of_pos (zero_lt_one.trans q1)]
    exact (tendsto_rpow_atBot_of_base_gt_one _ (Nat.one_lt_cast.2 q1)).comp (tendsto_neg_atTop_atBot.comp tendsto_comap)
  filter_upwards [h, (eventually_gt_atTop r).comap re, l.eventually ((π.euler (π.pl v)).continuousAt.eventually_ne
    (ne_zero_of_eq_one ((coeff_zero_eq_eval_zero _).symm.trans z)))] with s h lt ne Y k
  rw [Z.PartialLFunctionIdentity.bracket_eq (Z.PartialLFunctionIdentity.isBracket_insert b hS hv z),
    show π.pl '' (S ∪ Z.primeOf π.G v) = Insert.insert (π.pl v) (π.pl '' S) from C.Zeta.FunctionalEquation₂.image_add (F := π.K),
    finprod_mem_insert _ (a := π.pl v) (s := π.pl '' S) (mt (C.Zeta.FunctionalEquation₂.mem_image (F := π.K) hS).1 hv) (finite_image_pl hS)] at k
  have g := g s lt
  dsimp only [Pi.mul_apply, Function.comp] at g k ⊢
  generalize (π.euler _).eval _ = H at *
  rw [h (π.gamma (π.pl v) s * Y / H) (by rw [← mul_div_assoc, eq_div_iff ne]; linear_combination k), ← (div_eq_iff ne).2 g]; ring

theorem Rel.fe (h : Rel B π S per a u) (eG : π.G = grp K) (le : π.G ≤ B.E) {Φ} (ty : ArtinGalois.Z.IsType π.G Φ) (c : π.Critical Φ) (d : ArtinGalois.Z.IsDual π π')
    (hS : IsLev p π.G S) (g : ∀ v : QPlace, v.char = p → π.gamma (π.pl v) = epsF π (π.pl v)) :
    ∃ r, HasRoot B K π {v ∈ S | v.char ≠ p} r ∧ a = Per π per * B.ι (ArtinGalois.Z.gamInf π Φ 0) * (u * r * B.ι (π'.bracket S ∅ 1)) := by
  classical
  obtain rfl := K_eq eG
  obtain ⟨F, hF, e, he, rfl, rfl, h⟩ := h
  obtain ⟨-, b, fin, Z, cnt, fe⟩ := Partner.functionalEquationInput_holds π π' Φ S ty c d hS.1
  have fin := eventually_cofinite.1 fin
  have mem {S} (h : ArtinSoluble.Z.IsFinitePlaceSet π.G S) (w) : w ∈ π.pl '' S ↔ lft w ∈ S := by rw [← C.Zeta.FunctionalEquation₂.mem_image (F := π.K) h, place_liftedPlace]; rfl
  have pr (A : Set _) (s) : ∏ᶠ w ∈ A, epsF π w s = ∏ w ∈ fin.toFinset, if w ∈ A then epsF π w s else 1 := by
    simp only [finprod_eq_if]
    exact finprod_eq_prod_of_mulSupport_subset _ fun w h => fin.mem_toFinset.2 fun e => h (by simp [e])
  have E : (fun s => ∏ w ∈ fin.toFinset, if lft w ∈ {v ∈ S | v.char ≠ p} then 1 else epsF π w s) ∈ hol := prod_hol fun w _ => by
    obtain ⟨_, _, _, -, -, -, -, -, -, -, c, m, -, e⟩ := Partner.locWell.1 _ w (Aut.tc le)
    simp only [e]
    split_ifs
    exacts [one_mem _, mem_hol (((diff_q _).comp (differentiable_id.const_mul _)).const_mul c)]
  refine ⟨_, (eventually_ge_atTop fin.toFinset).mono fun s h => (Finset.prod_subset h fun w _ h => ?_).symm, ?_⟩
  · rw [show π.pl (lft w) = w from place_liftedPlace w, not_not.1 (mt fin.mem_toFinset.2 h)]; simp
  rw [hol_eq hF (mul_mem (gamInf_hol ty c) (mul_mem (mul_mem he E) (mem_hol (b.1.comp (differentiable_id.const_sub 1))))) cnt (h.mono fun s h n => ?_)]
  · simp only [Pi.mul_apply, Function.comp, id, sub_zero, map_mul, map_prod, apply_ite B.ι, B.ι.map_one, mul_assoc, show ∀ w, π.pl (lft w) = w from place_liftedPlace]
  have : (∏ᶠ w ∈ π.pl '' {v | v.char = p}, π.gamma w s) * ∏ᶠ w ∈ (π.pl '' S)ᶜ, epsF π w s =
      ∏ w ∈ fin.toFinset, if lft w ∈ {v ∈ S | v.char ≠ p} then 1 else epsF π w s := by
    rw [finprod_mem_congr (g := (epsF π · s)) rfl (by rintro _ ⟨v, h, rfl⟩; rw [g v h]), pr, pr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [Set.mem_compl_iff, mem hS.1, mem (S := {v | v.char = p}) ⟨by simp, (Set.finite_singleton p).subset (Set.image_preimage_subset _ {p})⟩]
    by_cases h : (lft w).char = p <;> simp [h, hS.2]
  simp only [Pi.mul_apply, Function.comp, id]
  rw [h (ArtinGalois.Z.gamInf π Φ s * (∏ᶠ w ∈ (π.pl '' S)ᶜ, epsF π w s) * π'.bracket S ∅ (1 - s)) (by rw [fe s n]; ring), ← this]; ring

theorem bracket_shift (le : π.G ≤ B.E) (tw : π.IsTwist B.ι (C.cyc p) π') (hS : ∀ v : QPlace, v.char = p → v ∈ S) {F G}
    (a : π.IsBracket S ∅ F) (b : π'.IsBracket S ∅ G) : F 1 = G 0 := by
  obtain ⟨P, c, eP, hP⟩ := Z.PartialLFunctionIdentity.hasProd_euler (K := π.K) a rfl
  obtain ⟨Q, d, eQ, hQ⟩ := Z.PartialLFunctionIdentity.hasProd_euler (K := π.K) b tw.field
  rw [← add_zero 1]
  refine hol_eq (mem_hol (a.1.comp (differentiable_id.const_add 1))) (mem_hol b.1) Set.countable_empty ?_
  filter_upwards [(eventually_gt_atTop c).comap re, (eventually_gt_atTop d).comap re] with s x y _
  refine (hP (1 + s) (x.trans (lt_one_add _))).unique ((hQ s y).congr_fun fun ⟨w, hw⟩ => ?_)
  obtain ⟨v, rfl⟩ := C.Zeta.place_surjective_of_field π.K w
  have ne : v.char ≠ p := fun h => hw ⟨v, hS v h, rfl⟩
  obtain ⟨φ, f⟩ := Z.PartialLFunctionIdentity.exists_frob π v
  obtain ⟨_, _, -, -, h⟩ := Partner.cuspForm_hypothesis_holds Partner.locWell p B.toZ IsIso.out π v le ne
  dsimp only
  rw [eP, eQ, (h _ _ φ (LocalCorrespondence.lf (π.pl v)).q⁻¹ tw (fun i _ h => by simp [C.Mix.MixedFunctionalEquation.cyc_eq, Cheb.padicCyclotomicCharacter_inertia ne h]) f
    (by rw [cyc_frob ne f, Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg, map_inv₀, map_natCast])).1, neg_add, cpow_add _ _ (Z.Form.FC.q_ne _), cpow_neg_one, eval_comp, eval_C_mul, eval_X]
  rfl

theorem exists_twist_functional_equation (eG : π.G = grp K) (hπ : IsBasic B W π) {c : GQ} (pol : π.Polarised c) (hS : IsLev p π.G S) {T} (hT : IsLev p π.G T) (cS : c • T = S)
    (hk : Crit B W t k) (hl : Crit B W t l) (ne : ∀ k, per k ≠ 0) : ∃ κ, ∀ χ ψ a u, HasWt B π.G χ k → HasWt B π.G ψ l →
    (∀ g, ψ g = (χ (c * g * c⁻¹))⁻¹ * C.cyc p g) → Rel B (twist B π χ) S per a u →
    (∀ v : QPlace, v.char = p → (twist B π χ).gamma (Z.Form.pl _ v) = epsF (twist B π χ) (Z.Form.pl _ v)) →
    ∃ r, HasRoot B K (twist B π χ) {v ∈ S | v.char ≠ p} r ∧ a = κ * (u * r * NormalizedLValue B per (twist B π ψ) T) := by
  have le := hπ.le_E
  have cst (k) : ∃ x y, ∀ χ, HasWt B π.G χ k → Per (twist B π χ) per = x ∧ ArtinGalois.Z.gamInf (twist B π χ) (type B t) 0 = y :=
    ⟨_, _, fun χ h => by rw [Per, ArtinGalois.Z.gamInf, (Aut.isTwist h).field, funext (twist_wt le h)]; exact ⟨rfl, rfl⟩⟩
  choose x y cst using cst
  refine ⟨x k * B.ι (y k) / x l, fun χ ψ a u hχ hψ e h g => ?_⟩
  obtain ⟨π₁, cj⟩ := (Partner.twEx p B.toZ IsIso.out π le).2.2.1 c
  have G1 : π₁.G = π.G := Subgroup.ext ((MulAut.conj c).surjective.forall.2 fun g => (cj.field g).trans (pol.field g).symm)
  obtain ⟨wt, N, -⟩ := Partner.locWell.2.2.2 _ _ c (Aut.tc le) cj
  have b1 : IsBasic B W π₁ := ⟨G1 ▸ le, G1 ▸ hπ.le_E₀, N.trans hπ.rank, fun g => (wt g).trans (hπ.wt _)⟩
  have inv : HasWt B π₁.G χ⁻¹ (-k) := by simpa [G1] using hχ.zpow le (-1)
  have cy : HasWt B π₁.G _ _ := hasWt_cyc π₁.K.fixingSubgroup_isOpen
  have t0 := Aut.isTwist hχ
  have t1 := Aut.isTwist inv
  have d : ArtinGalois.Z.IsDual (twist B π χ) (twist B π₁ χ⁻¹) := by
    refine ⟨by rw [t0.field, t1.field, G1], ?_⟩
    filter_upwards [Z.PartialLFunctionIdentity.ae_val t0, Z.PartialLFunctionIdentity.ae_euler t0, Z.PartialLFunctionIdentity.ae_euler t1, Z.PartialLFunctionIdentity.ae_smul (cj.frob.and pol.dual)] with v ⟨φ, z, f, e⟩ a b h
    obtain ⟨e1, m, e2, e3⟩ := h c⁻¹
    rw [smul_inv_smul] at e1 e3
    rw [a φ z f e, b φ z⁻¹ (G1 ▸ f) (by simp [e]), e1, e2, e3, Z.PartialLFunctionIdentity.ofRoots_comp, Z.PartialLFunctionIdentity.ofRoots_comp]
    exact ⟨_, rfl, by simp [mul_comm]⟩
  have ty := Aut.isType (t := t) (t0.field.trans_le hπ.le_E₀)
  have cr := Aut.critical hπ hχ hk
  refine (h.fe (t0.field.trans eG) (t0.field.trans_le le) ty cr d (t0.field ▸ hS) g).imp fun r h => ⟨h.1, ?_⟩
  have := normalizedLValue_conj (per := fun _ => 1) (ψ := χ⁻¹ * C.cyc p) hπ hψ hl hT cj fun g _ => by
    simp only [e, Pi.mul_apply, Pi.inv_apply, C.Mix.MixedFunctionalEquation.cyc_eq, map_mul, map_inv, mul_inv_cancel_comm]
  simp only [NormalizedLValue, Finset.prod_const_one, finprod_one, one_mul, cS] at this
  have n : x l ≠ 0 := (cst l ψ hψ).1 ▸ finprod_ne_zero fun _ => Finset.prod_ne_zero_iff.2 fun _ _ => ne _
  rw [h.2, bracket_shift (t1.field.trans_le b1.le_E) (twist_twist b1.le_E inv cy) hS.2 (Partner.functionalEquationInput_holds _ _ _ S ty cr d (t0.field ▸ hS.1)).2.1
    (Aut.isBracket (t := !t) b1 (inv.mul b1.le_E cy) ⟨fun g m => ?_, fun g m => ?_⟩ (G1 ▸ hS)), this, NormalizedLValue, ← Per, (cst l ψ hψ).1, (cst k χ hχ).1, (cst k χ hχ).2]
  · field_simp
  · have := hk.2 g (Bool.eq_not_iff.1 m); simp only [Pi.add_apply, Pi.neg_apply, Pi.one_apply]; omega
  · have := hk.1 g (Bool.ne_not.1 m); simp only [Pi.add_apply, Pi.neg_apply, Pi.one_apply]; omega

end ArtinSoluble.L.Fam.FamilyFunctionalEquation

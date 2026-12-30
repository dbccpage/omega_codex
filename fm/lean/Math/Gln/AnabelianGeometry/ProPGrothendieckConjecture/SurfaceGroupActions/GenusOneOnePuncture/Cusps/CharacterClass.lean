import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Cusps.CompactGroupDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Unipotence

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {y t : Q} {n : ℕ} (κ : E →* MulAut Q)
def characterStabilizer₄ (ψ : Q →* ℂ_[p]) : Subgroup E := ⟨⟨⟨{e | ∀ z, ψ (κ e z) = ψ z}, fun u v z => by rw [map_mul, MulAut.mul_apply, u, v]⟩, by simp⟩, fun {e} u z => by rw [← u]; simp⟩
def isCharacterClass (u : Multiplicative ℤ_[p] →* Q) (χ : E → ℤ_[p]) (ψ : Q →* ℂ_[p]) (c : Q → ℂ_[p]) (k : E → ℂ_[p]) : Prop := (∀ l : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], Continuous fun e => l (k e)) ∧
  (∀ e ∈ characterStabilizer₄ κ ψ, ∀ z, c (κ e z) = algebraMap ℚ_[p] _ (χ e) * c z + k e * (ψ z - 1)) ∧ (∀ e ∈ characterStabilizer₄ κ ψ, ∀ d ∈ characterStabilizer₄ κ ψ, k (e * d) = k e + algebraMap ℚ_[p] _ (χ e) * k d) ∧
  ∀ e s, κ e = MulAut.conj (u s) → k e = -algebraMap ℚ_[p] _ s.toAdd
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem hom_surface_relation_eq_one (ψ : Q →* ℂ_[p]) (a b : Fin 1 → Q) : ψ (rel a b) = 1 := by
  simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]; rw [map_mul, commMonoidHom_map_conj, ← map_mul, mul_inv_cancel, map_one]
variable {κ} (g : closedPairSubgroup y t = ⊤) (cκ : Continuous fun z : E × Q => κ z.1 z.2) {ψ : Q →* ℂ_[p]} {c : Q → ℂ_[p]}
include g cκ
theorem isOpen_characterStabilizer₂ (h : Continuous ψ) (o : ∀ y, ψ y ^ p ^ n = 1) : IsOpen (characterStabilizer₄ κ ψ : Set E) := by
  have O z := isOpen_fibre_of_pow_prime_pow_eq_one (f := fun e => ψ (κ e z)) (h.comp (cκ.comp (.prodMk_left z))) (fun _ => o _) (ψ z)
  convert (O y).inter (O t) using 1
  exact Set.ext fun e => ⟨fun u => ⟨u y, u t⟩, fun u z => (cocycle_eq_on_closedPairSubgroup (ψ := ψ.comp (κ e).toMonoidHom) (isContinuousCocycle_zero (h.comp (cκ.comp (.prodMk_right e)))) (isContinuousCocycle_zero h) ⟨u.1, rfl⟩ ⟨u.2, rfl⟩ (g ▸ Subgroup.mem_top z)).1⟩
theorem exists_isCharacterClass {a b : Fin 1 → Q} {u : Multiplicative ℤ_[p] →* Q} (cu : Continuous u) (ux : u (ofAdd 1) = rel a b) {χ : E → ℤ_[p]} (kx : ∀ e, κ e (rel a b) = u (ofAdd (χ e)))
    (mχ : ∀ e d, χ (e * d) = χ e * χ d) (Z : IsLoopNormalizedCocycle a b n ψ c) {w} (nw : ψ w ≠ 1) : ∃ k, isCharacterClass κ u χ ψ c k := by
  have h : isContinuousCharacterCocycle ψ c := ⟨Z.1, Z.2.2.1, Z.2.2.2.2⟩
  have cx := Z.2.2.2.1
  have x1 := hom_surface_relation_eq_one ψ a b
  have U := cocycle_comp_padicInt_hom h cu (ux ▸ x1) (ux ▸ cx)
  have nz := sub_ne_zero.2 nw
  have T z : z ∈ closedPairSubgroup y t := g ▸ Subgroup.mem_top z
  let k e := c (κ e w) * (ψ w - 1)⁻¹ - c (κ e (rel a b)) * (c w * (ψ w - 1)⁻¹)
  have K e (m : e ∈ characterStabilizer₄ κ ψ) z : c (κ e z) = algebraMap ℚ_[p] _ (χ e) * c z + k e * (ψ z - 1) := by
    obtain ⟨β, q⟩ := cocycle_eq_add_coboundary_two_generators (c' := fun z => c (κ e z)) h ⟨h.1, h.2.1.comp (cκ.comp (.prodMk_right e)), fun y z => by simp only [map_mul, h.2.2, m y]⟩ rfl rfl (T _) x1 cx (T w) nw
    have : k e = β := by simp only [k, q w (T w)]; field_simp; ring
    rw [this, q z (T z), kx, (U _).2, toAdd_ofAdd]
  refine ⟨k, fun l => ?_, K, fun e u d v => mul_right_cancel₀ nz ?_, fun e s q => ?_⟩
  · simp only [k, map_sub]
    exact ((continuous_linear_cocycle_mul g h Z.2.1 l _).comp (cκ.comp (.prodMk_left _))).sub ((continuous_linear_cocycle_mul g h Z.2.1 l _).comp (cκ.comp (.prodMk_left _)))
  · have := K _ (mul_mem u v) w
    rw [map_mul, MulAut.mul_apply, K e u, K d v, v, mχ, PadicInt.coe_mul, map_mul] at this
    linear_combination -this
  · have r z : c (κ e z) = c z - algebraMap ℚ_[p] _ s.toAdd * (ψ z - 1) := by
      rw [q, MulAut.conj_apply, h.2.2, h.2.2, isContinuousCocycle_apply_inv h, map_mul, map_inv, (U s).1, (U s).2]; ring
    simp only [k, r, x1, cx]; field_simp; ring
end
theorem nodesAtAllPoints_of_nonSplitPoint : CuspLoopProperties → NonSplitPoint → NodesAtAllPoints := by
  intro cp ko p _ Q _ _ _ _ _ _ a b u h2 hP f cu ux K Ω _ _ _ _ _ _ F D O cv hO E _ _ _ _ π κ n cπ sj cκ kx nd
  obtain ⟨M, ur, -⟩ := cp p Q a b u h2 hP f cu ux
  have ko := ko p h2 K Ω F D O cv hO
  obtain ⟨V₀, v₀, -⟩ := ko ⊤ Empty (fun i => i.elim) fun i => i.elim
  obtain ⟨⟨y₀, t₀, g, -⟩, i₀⟩ := nd V₀ v₀
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := cv.2.2.2.1
  let χ e := ProPGrothendieck.ck p (π e)
  have mχ e d : χ (e * d) = χ e * χ d := by
    simp only [χ, ProPGrothendieck.ck, map_mul, ← Units.val_mul]; exact congrArg _ ((cyclotomicCharacter Ω p).map_mul _ _)
  let S := {ψ : Q →* ℂ_[p] | Continuous ψ ∧ ∀ y, ψ y ^ p ^ n = 1}
  have : Finite S := finite_continuous_torsion_characters g
  let H := ⨅ ψ : S, characterStabilizer₄ κ ψ.1
  have mH {e} (m : e ∈ H) (ψ : S) : e ∈ characterStabilizer₄ κ ψ.1 := Subgroup.mem_iInf.1 m ψ
  have k₀ e (m : π e = 1) := i₀ e fun y _ => by simp [m]
  obtain ⟨U, r, mU, πr, cr⟩ := exists_section_continuous_descent (p := p) cπ sj H (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun ψ => isOpen_characterStabilizer₂ g cκ ψ.2.1 ψ.2.2) fun e m =>
    Subgroup.mem_iInf.2 fun ψ z => by obtain ⟨s, q⟩ := k₀ e m; rw [q]; exact commMonoidHom_map_conj ..
  have rH (s : U) : r s ∈ H := (mU _).1 ((πr s).symm ▸ s.2)
  let I := {q : S × S // ∃ (c c' k k' e : _) (l : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), IsLoopNormalizedCocycle a b n q.1 c ∧ IsLoopNormalizedCocycle a b n q.2 c' ∧ isCharacterClass κ u χ q.1 c k ∧ isCharacterClass κ u χ q.2 c' k' ∧ e ∈ H ∧ π e ∈ Ge F ∧ l (k e - k' e) ≠ 0}
  choose c c' k k' e l Z Z' P P' eH eG ne using fun i : I => i.2
  let φ i e := l i (k i e - k' i e)
  have φm i e (m : e ∈ H) d (m' : d ∈ H) : φ i (e * d) = φ i e + χ e * φ i d := by
    simp only [φ]; rw [(P i).2.2.1 e (mH m _) d (mH m' _), (P' i).2.2.1 e (mH m _) d (mH m' _), ← smul_eq_mul (χ e : ℚ_[p]), ← map_smul, ← map_add, Algebra.smul_def]; congr 1; ring
  have φi i e (m : ∃ s, κ e = MulAut.conj (u s)) : φ i e = 0 := by obtain ⟨s, q⟩ := m; simp only [φ]; rw [(P i).2.2.2 e s q, (P' i).2.2.2 e s q, sub_self, map_zero]
  have φr i e (m : e ∈ H) : φ i (r (π e)) = φ i e := by
    have q : π (e⁻¹ * r (π e)) = 1 := by simp [πr]
    rw [← mul_inv_cancel_left e (r (π e)), φm i e m _ ((mU _).1 (q ▸ one_mem _)), φi i _ (k₀ _ q), mul_zero, add_zero]
  let ι := algebraMap ℚ_[p] (PadicAlgCl p)
  obtain ⟨V, v, ns⟩ := ko U I (fun i s => ι (φ i (r s))) fun i => ⟨(continuous_algebraMap _ _).comp (cr _ (by simp only [φ, map_sub]; exact ((P i).1 _).sub ((P' i).1 _)) (φr i)),
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (Algebra.linearMap ℚ_[p] _)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun s => ⟨_, rfl⟩)),
    fun s t => by
      have := φr i _ (mul_mem (rH s) (rH t))
      rw [map_mul, πr, πr, φm i _ (rH s) _ (rH t)] at this
      exact (congrArg ι this).trans (by simp only [χ, πr, map_add, map_mul, Algebra.smul_def, ι]),
    fun V v s m => by rw [φi i _ ((nd V v).2 _ ((πr s).symm ▸ m)), map_zero], ⟨π (e i), (mU _).2 (eH i)⟩, eG i, (map_ne_zero ι).2 ((φr i _ (eH i)).trans_ne (ne i))⟩
  obtain ⟨y, t, gy, dy⟩ := (nd V v).1
  obtain ⟨xD, dy⟩ := dy _ rfl
  obtain ⟨ly, cl, l1, -⟩ := exists_continuous_dual_character_of_pair M gy
  refine ⟨y, ly, cl, l1, ?_⟩
  rintro ψ ψ' d d' Y Y' q n1 _ ⟨w, wG, rfl⟩ T z z'
  obtain ⟨j, J⟩ := exists_isCharacterClass (χ := χ) g cκ cu ux kx mχ Y n1
  obtain ⟨j', J'⟩ := exists_isCharacterClass (χ := χ) g cκ cu ux kx mχ Y' (q ▸ n1)
  have wH : w ∈ H := Subgroup.mem_iInf.2 fun ψ => torsion_character_comp_eq M g ψ.2.1 ψ.2.2 T
  suffices h : j w - j' w = 0 by
    rw [J.2.1 w (mH wH ⟨ψ, Y.1, Y.2.1⟩), J'.2.1 w (mH wH ⟨ψ', Y'.1, Y'.2.1⟩), sub_eq_zero.1 h, show χ w = 1 from MarkedLine.cyclotomic_eq_one_of_mem_geometricGalois p wG]; simp only [PadicInt.coe_one, map_one]; ring
  refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun m => by_contra fun N => ?_
  let i : I := ⟨(⟨ψ, Y.1, Y.2.1⟩, ⟨ψ', Y'.1, Y'.2.1⟩), d, d', j, j', w, m, Y, Y', J, J', wH, wG, N⟩
  have yD : y ∈ closedPairSubgroup y (t * y * t⁻¹) := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl))
  obtain ⟨β, B⟩ := cocycle_eq_add_coboundary_two_generators (ψ := ψ) (ψ' := ψ') ⟨Y.1, (Z i).2.2.1, (Z i).2.2.2.2⟩ ⟨Y'.1, (Z' i).2.2.1, (Z' i).2.2.2.2⟩ q (by rw [commMonoidHom_map_conj, commMonoidHom_map_conj, q]) xD (hom_surface_relation_eq_one ..) (Z i).2.2.2.1 yD n1
  obtain ⟨s, sV, ns⟩ := ns i (ι (l i β))
  have A := B _ (dy _ ⟨r s, show ∀ y, π (r s) y ∈ V ↔ y ∈ V from (πr s).symm ▸ sV, rfl⟩ (by rw [kx, ← ur]; exact ⟨_, rfl⟩) y yD)
  rw [(P i).2.1 _ (mH (rH s) _), (P' i).2.1 _ (mH (rH s) _), B y yD, (Z' i).2.2.2.1, show ψ (κ (r s) y) = ψ y from mH (rH s) i.1.1 y, show i.1.2.1 y = ψ y from q.symm] at A
  have : k i (r s) - k' i (r s) = ((ProPGrothendieck.ck p s.1 : ℚ_[p]) - 1) • β := mul_right_cancel₀ (sub_ne_zero.2 n1) (by
    simp only [χ, πr] at A; rw [Algebra.smul_def, map_sub, map_one]; linear_combination -A)
  exact ns (show ι (l i (k i (r s) - k' i (r s))) = _ by rw [this, map_smul, smul_eq_mul, map_mul, Algebra.smul_def])
end ProPGrothendieck.SurfaceGroupOuterActions.K.E

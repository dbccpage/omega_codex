import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ColumnFourierSeries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
open scoped Classical
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {Z : Set (Adele E)} {U : Set (Fin n → Adele E)}

theorem natCast_mem_cube (k : ℕ) : (k : Adele E) ∈ cube E k := small_subset_cube (Bounded.natCast_mem_small k)

theorem exists_proper (c : IsCompact Z) (o : U ∈ 𝓝 0) : ∃ N : ℕ, N ≠ 0 ∧ ∃ ρ > 0, ∃ R, ∀ M : Matrix (Fin n) (Fin n) (Adele E), (∀ i j, M i j ∈ Z) →
    (∀ ξ, rat ξ ᵥ* M ∈ U → ξ = 0) → ∀ y, (∀ j, (y ᵥ* M) j ∈ cube E ρ) → ∀ i, N * y i ∈ cube E R := by
  rw [nhds_pi] at o
  obtain ⟨⟨I, N⟩, ⟨-, ne⟩, sub⟩ := (hasBasis_small (K := E)).pi_self.mem_iff.1 o
  replace ne : N ≠ 0 := ne
  obtain ⟨a, nz, R, pos, m⟩ := exists_cube (c.insert 1)
  have p : 0 < (N : ℝ)⁻¹ / N / 2 := by positivity
  obtain ⟨σ, pσ, lσ⟩ := exists_pos_mul_lt p (n * R)
  obtain ⟨K, -, near⟩ := Volume.dirichlet (E := E) (n := n) pσ
  obtain ⟨ρ, pρ, lρ⟩ := exists_pos_mul_lt p (R * K)
  refine ⟨_, K.factorial_ne_zero, ρ, pρ, K.factorial * σ, fun M z free y h i => ?_⟩
  obtain ⟨k, le, pk, x, e⟩ := near y
  obtain rfl : x = 0 := (smul_eq_zero_iff_right (mul_ne_zero (Nat.cast_ne_zero.2 ne) nz)).1 <| free _ <| sub fun j _ => by
    have := mul_mem_small (Bounded.natCast_mem_small (E := E) N) (sub_mem_cube
      (Volume.mul_mem_cube (Volume.mul_mem_cube (m 1 (.inl rfl)) (cube_mono (Nat.cast_le.2 le) (natCast_mem_cube k))) (h j))
      (Volume.dot_mem_cube e fun i => m _ (.inr (z i j))))
    refine small_mono dvd_rfl ((le_div_iff₀' (by positivity)).1 (by linarith)) (Set.mem_of_eq_of_mem ?_ this)
    simp only [vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  obtain ⟨d, q⟩ := Nat.dvd_factorial pk le
  refine cube_mono (r := d * σ) (by gcongr; exact q ▸ Nat.le_mul_of_pos_left d pk) ?_
  simpa [q, mul_assoc, mul_left_comm] using Volume.mul_mem_cube (natCast_mem_cube d) (e i)

theorem isUnit_of_proper {M : Matrix (Fin n) (Fin n) (Adele E)} (u : IsUnit (M.map arch)) {N : ℕ} (ne : N ≠ 0)
    (h : ∀ y, (∀ j, (y ᵥ* M) j ∈ cube E 0) → ∀ i, N * y i ∈ GaussianFoundations.Ideles.integral E) : IsUnit M := by
  have loc (v : Place E) (y) (l : ∀ j, ‖(y ᵥ* M.map (ev v)) j‖ ≤ 1) (i) : ‖N * y i‖ ≤ 1 := by
    have := h (fun i => adeleAt v (y i)) (fun j => ⟨by simp [vecMul, dotProduct], mem_integral.2 fun w => by
      obtain rfl | ne := eq_or_ne w v
      · simpa [vecMul, dotProduct] using l j
      · simp [vecMul, dotProduct, ne]⟩) i
    simpa using mem_integral.1 this v
  have det (v : Place E) : IsUnit (M.map (ev v)).det := Ne.isUnit fun z => by
    obtain ⟨y, nz, e⟩ := exists_vecMul_eq_zero_iff.2 z
    obtain ⟨i, nz⟩ := Function.ne_iff.1 nz
    obtain ⟨c, l⟩ : ∃ c : v.adicCompletion E, 1 < ‖c‖ := (Valued.toNontriviallyNormedField (v.adicCompletion E) _).non_trivial
    have := loc v ((c / (N * y i)) • y) (by simp [smul_vecMul, e]) i
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero (by simpa using (map_ne_zero (algebraMap E (v.adicCompletion E))).2 (Nat.cast_ne_zero.2 ne)) nz)] at this
    linarith
  have (i j : Fin n) : ∃ x : Adele E, arch x = N * (M.map arch)⁻¹ i j ∧ ∀ v, ev v x = N * (M.map (ev v))⁻¹ i j :=
    ⟨withArch _ (0, ⟨fun v => N * (M.map (ev v))⁻¹ i j, .of_forall fun v => Valued.toNormedField.norm_le_one_iff.1 <| loc v ((M.map (ev v))⁻¹ i) (fun k => by
      rw [← mul_apply_eq_vecMul, nonsing_inv_mul _ (det v), one_apply]; split_ifs <;> simp) j⟩), arch_withArch .., fun _ => rfl⟩
  choose X a f using this
  have e : of X * M = (N : Adele E) • 1 := Matrix.ext fun i j => by
    refine Adele.ext ?_ fun v => ?_
    all_goals simp only [mul_apply, of_apply, map_sum, map_mul, a, f, mul_assoc, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, map_natCast]
    · exact congrArg _ ((congrFun₂ (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)) i j).trans (by simp [one_apply]))
    · exact congrArg _ ((congrFun₂ (nonsing_inv_mul _ (det v)) i j).trans (by simp [one_apply]))
  refine .of_mul_eq_one_right (algebraMap E (Adele E) (N : E)⁻¹ • of X) ?_
  rw [smul_mul, e, smul_smul, ← map_natCast (algebraMap E (Adele E)), ← map_mul, inv_mul_cancel₀ (by simpa), map_one, one_smul]

theorem exists_detPos_le_of_no_short_combination (c : IsCompact Z) (o : U ∈ 𝓝 0) : ∃ r, ∀ M : Matrix (Fin n) (Fin n) (Adele E), (∀ i j, M i j ∈ Z) →
    (∀ ξ, rat ξ ᵥ* M ∈ U → ξ = 0) → IsUnit (M.map arch) → ∃ g : GA n E, |detPos g| ≤ r ∧ g.1 = M := by
  obtain ⟨N, ne, ρ, p, R, h⟩ := exists_proper c o
  obtain ⟨a, m⟩ := exists_idele (cube_mem_nhds (K := E) p)
  have k := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) (Adele E))).isCompact_preimage (c.matrix.prod
    (((Homeomorph.smul a).isCompact_preimage.2 (isCompact_nat_mul (F := E) ne R)).matrix.image MulOpposite.continuous_op))
  refine (k.exists_bound_of_continuousOn continuous_detPos.continuousOn).imp fun r b M z free u => ?_
  obtain ⟨g, rfl⟩ := isUnit_of_proper u ne fun y l i => (h M z free y (fun j => cube_mono p.le (l j)) i).2
  refine ⟨g, b g ⟨z, g⁻¹.1, fun i => h _ z free (a.1 • g⁻¹.1 i) fun j => ?_, rfl⟩, rfl⟩
  rw [smul_vecMul, ← mul_apply_eq_vecMul, Units.inv_mul, Pi.smul_apply, one_apply]
  split_ifs
  · simpa
  · simpa using mem_of_mem_nhds (cube_mem_nhds (K := E) p)

end FormsAsCovers.Boundary.Whittaker

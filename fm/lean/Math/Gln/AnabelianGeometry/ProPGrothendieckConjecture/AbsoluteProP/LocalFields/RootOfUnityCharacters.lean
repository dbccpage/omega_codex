import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime]
theorem f3_mu {n : ℕ} {g : G0 p} (h : g ∈ RootsOfUnityFixer p n) {z : (Qb p)ˣ} (e : z ^ n = 1) : g • z = z :=
  Units.ext ((mem_fixingSubgroup_iff _).1 h z.1 (by simpa using congrArg Units.val e))
theorem smul_eq_of_mem_cyclotomicCharacterKernel {n : ℕ} {g : G0 p} (h : g ∈ CyclotomicCharacterKernel p) {z : (Qb p)ˣ} (e : z ^ p ^ n = 1) : g • z = z := f3_mu (Subgroup.mem_iInf.1 h n) e
theorem f3_lc (z : (Qb p)ˣ) : IsLocallyConstant fun g : G0 p => g • z := by
  have o : IsOpen (MulAction.stabilizer (G0 p) z.1 : Set (G0 p)) := stabilizer_isOpen_of_isIntegral _
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(g⁻¹ * ·) ⁻¹' _, o.preimage (by fun_prop), by simp, fun h m => ?_⟩
  have : (g⁻¹ * h) • z = z := Units.ext m
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this
theorem exists_units_pow_eq (n : ℕ) (hn : n ≠ 0) (z : (Qb p)ˣ) : ∃ y : (Qb p)ˣ, y ^ n = z := by
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero hn)
  exact ⟨Units.mk0 y fun h => z.ne_zero (by rw [← e, h, zero_pow hn]), Units.ext e⟩
theorem character_eq_one_of_mem_characterKernelMod {E : Type} [Group E] [TopologicalSpace E] {H : Subgroup E} {n : ℕ} (hn : n ≠ 0) (f : H →* (Qb p)ˣ) (c : IsLocallyConstant f) (e : ∀ x, f x ^ n = 1) (u : H) (h : u.1 ∈ CharacterKernelMod n H) : f u = 1 := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨v, m, r⟩ := h
  obtain rfl : v = u := Subtype.ext r
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  let i : Multiplicative (ZMod n) ≃* rootsOfUnity n (Qb p) := mulEquivOfCyclicCardEq (by rw [hζ.card_rootsOfUnity]; simp)
  let g : H →* rootsOfUnity n (Qb p) := f.codRestrict _ e
  have cg : IsLocallyConstant g := IsLocallyConstant.desc _ Subtype.val c Subtype.val_injective
  have := Subgroup.mem_iInf.1 m ⟨i.symm.toMonoidHom.comp g, cg.comp i.symm⟩
  exact congrArg Subtype.val ((map_eq_one_iff i.symm i.symm.injective).1 this)
theorem f3_le {E : Type} [Group E] [TopologicalSpace E] (n : ℕ) (H : Subgroup E) : CharacterKernelMod n H ≤ H := Subgroup.map_subtype_le _
theorem f3_holds : F3 := by
  intro p hp P T f t u v hP cf tor eqv ht htp hc hu hv
  let d : P → T := fun g => ⟨_, hc g g.2⟩
  have fix : ∀ g ∈ CyclotomicCharacterKernel p, ∀ a, g • f a = f a := fun g h a => let ⟨_, e⟩ := tor a; smul_eq_of_mem_cyclotomicCharacterKernel h e
  have pw : ∀ (g : P) (n : ℕ), ∃ a : T, a.1 = g * t ^ n * g.1⁻¹ * (t ^ n)⁻¹ ∧ f a = f (d g) ^ n := fun g n => by
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨a, e, h⟩ := ih
      obtain ⟨b, e', h'⟩ := eqv t ht.1 a
      exact ⟨d g * b, by simp only [Subgroup.coe_mul, e', e, d, pow_succ']; group, by rw [map_mul, h', fix t ht.2, h, pow_succ']⟩
  obtain ⟨ζ, hζ⟩ := exists_units_pow_eq p hp.out.ne_zero (f ⟨_, htp⟩)
  have e1 : ∀ g : P, (f (d g) / (g.1 • ζ / ζ)) ^ p = 1 := fun g => by
    obtain ⟨a, e, h⟩ := pw g p
    obtain ⟨b, e', h'⟩ := eqv g g.2 ⟨_, htp⟩
    rw [div_pow, div_pow, ← smul_pow', hζ, ← h, ← h', ← map_div, div_eq_one]
    exact congrArg f (Subtype.ext (by rw [e, div_eq_mul_inv, Subgroup.coe_mul, e']; rfl))
  let φ : P →* (Qb p)ˣ := MonoidHom.mk' (fun g => f (d g) / (g.1 • ζ / ζ)) fun g h => by
    obtain ⟨b, e', h'⟩ := eqv g g.2 (d h)
    have : d (g * h) = b * d g := Subtype.ext (by simp only [Subgroup.coe_mul, e', d]; group)
    rw [← f3_mu (hP g.2) (e1 h), this, map_mul, h', smul_div', smul_div', Subgroup.coe_mul, mul_smul]
    apply Units.ext; simp only [Units.val_mul, Units.val_div_eq_div_val]; field_simp
  have cφ : IsLocallyConstant φ := (cf.comp_continuous (f := d) (by fun_prop)).div (((f3_lc ζ).comp_continuous continuous_subtype_val).div (.const _))
  have := character_eq_one_of_mem_characterKernelMod hp.out.ne_zero φ cφ e1 ⟨u, f3_le _ _ hu.1⟩ hu.1
  obtain ⟨n, e⟩ := tor ⟨_, htp⟩
  have z : u • ζ = ζ := smul_eq_of_mem_cyclotomicCharacterKernel (n := n + 1) hu.2 (by rw [pow_succ', pow_mul, hζ, e])
  obtain rfl : v = d ⟨u, f3_le _ _ hu.1⟩ := Subtype.ext hv
  simpa only [φ, MonoidHom.mk'_apply, z, div_self', div_one] using this
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

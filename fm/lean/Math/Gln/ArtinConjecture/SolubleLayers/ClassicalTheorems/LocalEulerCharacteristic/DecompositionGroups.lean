import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Multiplicativity
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Units
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function Pointwise
variable {p : ℕ} [hp : Fact p.Prime] (v : QPlace)

scoped instance : CompactSpace v.D := isCompact_iff_compactSpace.1 v.isClosed_D.isCompact
scoped instance : Fact v.char.Prime := ⟨v.char_prime⟩

theorem exists_global {H : Subgroup GQ} (N : OpenNormalSubgroup H) :
    ∃ W : OpenNormalSubgroup GQ, ∀ g : H, ↑g ∈ W.toSubgroup → g ∈ N.toSubgroup := by
  have h : ∀ᶠ g in 𝓝 1, g ∈ N.toSubgroup := N.mem_nhds_one
  rw [nhds_induced, eventually_comap] at h
  exact (exists_normal h).imp fun W k g hg => k g hg g rfl

theorem exists_ram : ∃ τ φ, Ram v.char (v.I.subgroupOf v.D) τ φ := by
  obtain ⟨τ, hτ⟩ := v.exists_isTameGen
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  lift τ to v.D using v.I_le_D hτ.1
  lift φ to v.D using hφ.mem_D
  refine ⟨τ, φ, v.char_prime, ⟨fun n hn g => v.conj_mem_I g.2 hn⟩, fun N g => ?_, fun N => ?_⟩
  all_goals obtain ⟨U, hU⟩ := exists_global N
  · obtain ⟨j, i, hi, e⟩ := hφ.generates (U := U.toSubgroup) U.isOpen g.2
    lift i to v.D using v.I_le_D hi
    exact ⟨j, Subgroup.mem_sup_of_normal_right.2 ⟨i, hi, (φ ^ j * i)⁻¹ * g, hU _ (QuotientGroup.eq.1 e.symm), by group⟩⟩
  obtain ⟨F, _, hF⟩ := GQ.exists_field U.isOpen
  obtain ⟨e, he, wild⟩ := FrobeniusInertiaGalois₂.wild v.isMaximal v.char_prime v.char_mem F
  have e0 := FrobeniusInertiaGalois₂.cop_pos v.char_prime he
  have := NeZero.of_pos e0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : Qb) e0
  have z0 := FrobeniusInertiaGalois₂.root_ne v.char_prime e0 hz
  obtain ⟨W, hW⟩ : ∃ W : Subgroup v.D, ∀ g, g ∈ W ↔ g.1 ∈ v.I ∧ g.1 z = z :=
    ⟨(v.I ⊓ MulAction.stabilizer GQ z).subgroupOf v.D, fun _ => Iff.rfl⟩
  refine ⟨W, ⟨fun n hn g => ?_⟩, fun w hw => ?_, ⟨e, v.char_prime.coprime_iff_not_dvd.1 he.symm, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [hW] at hn ⊢
    have := QPlace.apply_root_of_mem_I hn.1 he (FrobeniusInertiaGalois₂.ratio_pow (g := g.1⁻¹) v.char_prime hz)
    rw [map_div₀, hn.2, div_left_inj' z0] at this
    exact ⟨v.conj_mem_I g.2 hn.1, (congrArg g.1 this).trans (g.1.apply_symm_apply z)⟩
  · rw [hW] at hw
    exact (wild z hz w hw.1 hw.2).imp fun b h => hU _ (hF.le h)
  · refine (hW _).2 ⟨v.I.pow_mem hi e, ?_⟩
    rw [Subgroup.coe_pow, QPlace.pow_apply_of_mem_I (g := i.1) hi he hz, FrobeniusInertiaGalois₂.ratio_pow v.char_prime hz, one_mul]
  · obtain ⟨k, -, hk⟩ := (hτ.2 e he z hz).eq_pow_of_pow_eq_one (FrobeniusInertiaGalois₂.ratio_pow (g := i.1) v.char_prime hz)
    have := QPlace.pow_apply_of_mem_I hτ.1 he hz k
    rw [hk, div_mul_cancel₀ _ z0] at this
    exact ⟨k, (τ ^ k)⁻¹ * i, (hW _).2 ⟨v.I.mul_mem (v.I.inv_mem (v.I.pow_mem hτ.1 k)) hi,
      (τ.1 ^ k).symm_apply_eq.2 this.symm⟩, by group⟩

theorem exists_emb : ∃ j : Qb →+* PadicAlgCl v.char, (∀ g ∈ v.D, ∀ x, ‖j (g x)‖ = ‖j x‖) ∧
    ∀ x, (∀ g ∈ v.D, g x = x) → ∃ y : ℚ_[v.char], algebraMap _ _ y = j x := by
  have int (j : Qb →+* PadicAlgCl v.char) (x : AlgebraicIntegers₃) : ‖j x‖ ≤ 1 :=
    (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl v.char))).mem_of_integral
      (x.isIntegral_coe.map j.toIntAlgHom).tower_top
  obtain ⟨j, hj⟩ : ∃ j : Qb →+* PadicAlgCl v.char, ∀ x : AlgebraicIntegers₃, x ∈ v.ideal ↔ ‖j x‖ < 1 := by
    have j : Qb →+* PadicAlgCl v.char := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl v.char)
    let f := j.comp (algebraMap AlgebraicIntegers₃ Qb)
    let P : Ideal AlgebraicIntegers₃ :=
      { carrier := {x | ‖f x‖ < 1}
        zero_mem' := by simp
        add_mem' := fun {a b} h k => by
          simpa using (IsUltrametricDist.norm_add_le_max (f a) (f b)).trans_lt (max_lt h k)
        smul_mem' := fun a b h => by simpa using mul_lt_one_of_nonneg_of_lt_one_right (a := ‖f a‖) (int j a) (norm_nonneg _) h }
    have hP (x) : x ∈ P ↔ ‖f x‖ < 1 := Iff.rfl
    have hl : (v.char : AlgebraicIntegers₃) ∈ P := by
      rw [hP, map_natCast, ← map_natCast (algebraMap ℚ_[v.char] _), norm_algebraMap']; exact Padic.norm_p_lt_one
    have : P.IsPrime := ⟨by simp [Ideal.eq_top_iff_one, hP], fun {a b} => by
      simp only [hP, map_mul, norm_mul]; contrapose!; exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2⟩
    have _ : Ring.DimensionLEOne AlgebraicIntegers₃ := Ring.DimensionLEOne.integralClosure ℤ Qb
    obtain ⟨g, hg⟩ := QPlace.exists_smul_eq (w := v) (QPlace.char_eq_of_mem
      (v := ⟨P, this.isMaximal fun e => by simp [e, v.char_prime.ne_zero] at hl⟩) v.char_prime hl)
    refine ⟨j.comp (g⁻¹ : GQ), fun x => ?_⟩
    rw [← show g • P = v.ideal from congrArg QPlace.ideal hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  refine ⟨j, fun g hg x => ?_, fun x hx => ?_⟩
  · by_cases x0 : x = 0
    · simp [x0]
    have := FrobeniusInertiaGalois₂.fd_adjoin x
    obtain ⟨e, e0, h⟩ := FrobeniusInertiaGalois₂.unit_form v.isMaximal v.char_prime v.char_mem (.adjoin ℚ {x})
    obtain ⟨k, A, B, hA, hB, h⟩ := h x (IntermediateField.mem_adjoin_simple_self _ _) x0
    have key (g) (hg : g ∈ v.D) : ‖j (g x)‖ ^ e = ‖(v.char : PadicAlgCl v.char) ^ k‖ := by
      have u (A) (hA : A ∉ v.ideal) : ‖j (g A)‖ = 1 := (int j (g • A)).eq_of_not_lt <| by
        rwa [← hj, ← show g • v.ideal = v.ideal from congrArg QPlace.ideal hg, Ideal.smul_mem_pointwise_smul_iff]
      have := congr(‖j (g $h)‖)
      simp only [map_mul, map_div₀, map_pow, map_zpow₀, map_natCast, norm_mul, norm_div, norm_pow, u A hA, u B hB, mul_one] at this
      exact eq_of_div_eq_one this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) e0).1 ((key g hg).trans (key 1 (one_mem _)).symm)
  · refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[v.char]) (j x)).2 fun s => ?_
    obtain ⟨g, hg⟩ : ∃ g : GQ, ∀ x, j (g x) = s (j x) := by
      let _ := j.toAlgebra
      have : IsScalarTower ℚ Qb (PadicAlgCl v.char) := .of_algebraMap_eq' (Subsingleton.elim _ _)
      exact ⟨_, (s.restrictScalars ℚ).restrictNormal_commutes Qb⟩
    rw [← hg, hx g (inv_mem_iff.1 (QPlace.mem_D.2 (QPlace.ext (Ideal.ext fun y => ?_))))]
    rw [QPlace.smul_ideal, Ideal.mem_inv_pointwise_smul_iff, hj, hj,
      show ‖j (g • y : AlgebraicIntegers₃)‖ = ‖j y‖ from (congrArg norm (hg y)).trans (spectralNorm_eq_of_equiv s _).symm]

theorem exists_fixed {G F E : Type} [Group G] [Field F] [MulSemiringAction G F] [NormedField E] (j : F →+* E)
    (N : Subgroup G) [N.Normal] : ∃ (L : Type) (_ : NormedField L) (_ : MulSemiringAction (G ⧸ N) L) (e : L →+* F),
    (∀ x, ‖x‖ = ‖j (e x)‖) ∧ (∀ (g : G) x, e ((g : G ⧸ N) • x) = g • e x) ∧ ∀ y, (∀ n : N, n.1 • y = y) → ∃ x, e x = y :=
  ⟨FixedPoints.subfield N F, .induced _ E (j.comp (Subfield.subtype _)) (RingHom.injective _),
    (inferInstance : MulSemiringAction (G ⧸ N) (FixedPoints.subring F N)), Subfield.subtype _, fun _ => rfl, fun _ _ => rfl,
    fun y h => ⟨⟨y, h⟩, rfl⟩⟩

theorem exists_fixed_root {F E : Type} [Field F] [IsAlgClosed F] [NormedField E] [IsUltrametricDist E] (j : F →+* E) {a : ℝ}
    (a0 : 0 < a) (ha : a < ‖j p‖) {u : F} (hu : ‖j (u - 1)‖ ≤ a * ‖j p‖) :
    ∃ w, w ^ p = u ∧ ‖j (w - 1)‖ ≤ a ∧ ∀ g : F →+* F, (∀ x, ‖j (g x)‖ = ‖j x‖) → g u = u → g w = w := by
  let _ := NormedField.induced F E j j.injective
  have e (x : F) : ‖x‖ = ‖j x‖ := rfl
  have : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [e, map_add, IsUltrametricDist.norm_add_le_max]
  simp only [← e] at ha hu ⊢
  obtain ⟨w, w1, w2⟩ := exists_root hp.1.ne_zero u
  have w3 : ‖w - 1‖ ≤ a := le_of_mul_le_mul_left (by linarith) (a0.trans ha)
  have w4 : ‖w‖ = 1 := norm_eq_one (by linarith [IsUltrametricDist.norm_natCast_le_one F p])
  have w0 : w ≠ 0 := norm_ne_zero_iff.1 (by simp [w4])
  refine ⟨w, w1, w3, fun g iso h => eq_of_div_eq_one (eq_one_of_pow (p := p) ?_ ?_)⟩
  · have := iso (w - 1)
    rw [map_sub, map_one] at this
    rw [div_sub_one w0, norm_div, w4, div_one, ← sub_add_sub_cancel _ 1]
    exact (norm_add_le_of_le_of_le₄ (this.trans_le w3) ((norm_sub_rev _ _).trans_le w3)).trans_lt ha
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ w0), ← map_pow, w1, h]

theorem exists_units (N : OpenNormalSubgroup v.D) : ∃ (B : Type) (_ : AddCommGroup B) (β : Act v.D B) (U ϖ lg : _),
    UnitData p β (fun g : v.D => reg (ZMod (v.char ^ if v.char = p then 1 else 0)) (g : v.D ⧸ N.toSubgroup)) U ϖ lg ∧
    (∀ n ∈ N.toSubgroup, ∀ b, β n b = b) ∧
    ∃ j ∈ eqv β (gm.res v.D), Injective j ∧ ∀ x, (∀ n ∈ N.toSubgroup, gm.res v.D n x = x) → ∃ b, j b = x := by
  obtain ⟨j, iso, dense⟩ := exists_emb v
  obtain ⟨L, _, _, e, e1, e2 : ∀ (g : v.D) x, _ = g.1 (e x), e3⟩ := exists_fixed j N.toSubgroup
  have := Fintype.ofFinite (v.D ⧸ N.toSubgroup)
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [e1, map_add, IsUltrametricDist.norm_add_le_max]
  have hn (n : ℕ) : ‖(n : L)‖ = ‖(n : ℚ_[v.char])‖ := by
    rw [e1, ← norm_algebraMap' (PadicAlgCl v.char) (n : ℚ_[v.char])]; simp only [map_natCast]
  have : FaithfulSMul (v.D ⧸ N.toSubgroup) L := faithfulSMul_iff.2 <| QuotientGroup.mk_surjective.forall.2 fun g h => by
    let C : ClosedSubgroup GQ := ⟨N.toSubgroup.map v.D.subtype, (N.isClosed.isCompact.image continuous_subtype_val).isClosed⟩
    refine (QuotientGroup.eq_one_iff g).2 ((Subgroup.mem_map_iff_mem v.D.subtype_injective).1
      ((InfiniteGalois.fixingSubgroup_fixedField C).le fun y => ?_))
    obtain ⟨x, hx⟩ := e3 y fun n => y.2 ⟨_, n.1, n.2, rfl⟩
    rw [← hx]; exact (e2 g x).symm.trans (congrArg e (h x))
  obtain ⟨j₀, h₀⟩ : ∃ j₀ : FixedPoints.subfield (v.D ⧸ N.toSubgroup) L →+* ℚ_[v.char], ∀ x, algebraMap _ _ (j₀ x) = j (e x) := by
    choose f hf using fun x : FixedPoints.subfield (v.D ⧸ N.toSubgroup) L => dense (e x) fun g hg =>
      (e2 ⟨g, hg⟩ x).symm.trans (congrArg e (x.2 _))
    have i := (algebraMap ℚ_[v.char] (PadicAlgCl v.char)).injective
    exact ⟨.mk' ⟨⟨f, i (by rw [hf]; simp)⟩, fun _ _ => i (by simp only [map_mul, hf, Subfield.coe_mul])⟩
      fun a b => show f (a + b) = f a + f b from i (by simp only [map_add, hf, Subfield.coe_add]), hf⟩
  obtain ⟨_, _, _, c⟩ := exists_coord (QuotientGroup.mk_surjective.forall.2 fun g x => by rw [e1, e2, iso _ g.2, e1]) j₀
    fun x => by rw [e1, ← h₀, norm_algebraMap']
  have p0 : 0 < ‖(p : L)‖ := by rw [hn, norm_pos_iff]; exact_mod_cast hp.1.ne_zero
  have pe : ‖j p‖ = ‖(p : L)‖ := by simp only [e1, map_natCast]
  obtain ⟨Φ, a, b, c, ha, hb⟩ := c.small p0
  have hd : ‖(p : L)‖ = (v.char : ℝ) ^ (-(if v.char = p then 1 else 0 : ℕ) : ℤ) := by
    rw [hn]; split_ifs with h
    · subst h; simp
    · simpa using (Nat.coprime_primes v.char_prime hp.1).2 h
  obtain ⟨U, ϖ, lg, u⟩ := c.unitData hn ha hb hd fun u hu => by
    rw [e1 (u - 1), e.map_sub, e.map_one, ← pe] at hu
    obtain ⟨w, w1, w2, w3⟩ := exists_fixed_root j c.a_pos (ha.trans_eq pe.symm) hu
    obtain ⟨x, rfl⟩ := e3 w fun n => w3 n.1.1 (iso _ n.1.2) <| (e2 n u).symm.trans <| by
      rw [(QuotientGroup.eq_one_iff _).2 n.2, one_smul]
    exact ⟨x, e.injective (by rw [e.map_pow, w1]), by rw [e1, e.map_sub, e.map_one]; exact w2⟩
  let β := Act.units (v.D ⧸ N.toSubgroup) L
  refine ⟨_, _, ⟨fun g => β g, β.one, fun a b => β.mul a b⟩, U, ϖ, lg,
    ⟨fun g => u.stable g, fun g => u.equiv g, u.add, u.surj, u.ker, u.free, fun g => u.fixed g, u.indep, u.finite⟩,
    fun n hn b => by simp only [(QuotientGroup.eq_one_iff _).2 hn, β.one], (Units.map e.toMonoidHom).toAdditive,
    fun g x => units_ext.2 (e2 g _), fun a b h => units_ext.2 (e.injective (units_ext.1 h)), fun y h => ?_⟩
  obtain ⟨x, hx⟩ := e3 y.toMul fun n => units_ext.1 (h n n.2)
  exact ⟨.ofMul (.mk0 x ((map_ne_zero e).1 (hx ▸ Units.ne_zero _))), units_ext.2 hx⟩

end ArtinSoluble.LocEuler

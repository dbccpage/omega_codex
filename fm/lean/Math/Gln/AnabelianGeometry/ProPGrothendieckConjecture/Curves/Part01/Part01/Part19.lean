import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.OpenSurfaceSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.NormalFormOnCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.PermutationOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.TriangleThreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.TorsionFreeLayer

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
theorem transfer_eq_prod_of_section {G A : Type} [Group G] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] [Fintype (G ⧸ H)] (φ : H →* A) (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q) (g : G) (m : ∀ q, (r q)⁻¹ * (g * r (g⁻¹ • q)) ∈ H) :
    φ.transfer g = ∏ q, φ ⟨_, m q⟩ := by
  rw [φ.transfer_def ⟨_, Subgroup.isComplement_range_left hr⟩, Subgroup.leftTransversals.diff]
  refine Finset.prod_congr (by congr!) fun q _ => congrArg φ (Subtype.ext ?_)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply hr, smul_eq_mul]
theorem transfer_comp_subgroupComap₂ {G G' A : Type} [Group G] [Group G'] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] (f : G' ≃* G) [(H.comap f.toMonoidHom).FiniteIndex] (φ : H →* A) (g : G') :
    (φ.comp (f.toMonoidHom.subgroupComap H)).transfer g = φ.transfer (f g) := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let _ := (H.comap f.toMonoidHom).fintypeQuotientOfFiniteIndex
  let ε : G' ⧸ H.comap f.toMonoidHom ≃ G ⧸ H := Quotient.congr f.toEquiv fun a b => by simp [QuotientGroup.leftRel_apply]
  have e1 : ∀ x : G', ε x = (f x : G ⧸ H) := fun _ => rfl
  have e2 : ∀ q, (f g)⁻¹ • ε q = ε (g⁻¹ • q) := QuotientGroup.mk_surjective.forall.2 fun x => by
    rw [MulAction.Quotient.smul_mk, e1, e1, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul, map_inv]
  have k : ∀ {G : Type} [Group G] {H : Subgroup G} (r : G ⧸ H → G), (∀ q, (r q : G ⧸ H) = q) → ∀ g q, (r q)⁻¹ * (g * r (g⁻¹ • q)) ∈ H := fun r hr g q =>
    QuotientGroup.eq.1 (by rw [hr, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr, smul_inv_smul])
  have hr : ∀ q, (f (ε.symm q).out : G ⧸ H) = q := fun q => by rw [← e1, QuotientGroup.out_eq', ε.apply_symm_apply]
  rw [transfer_eq_prod_of_section _ _ QuotientGroup.out_eq' g (k _ QuotientGroup.out_eq' g), transfer_eq_prod_of_section _ _ hr _ (k _ hr _)]
  refine Fintype.prod_equiv ε _ _ fun q => congrArg φ (Subtype.ext ?_)
  change f (_ * (_ * _)) = (f (ε.symm (ε q)).out)⁻¹ * (_ * f (ε.symm ((f g)⁻¹ • ε q)).out)
  rw [e2, ε.symm_apply_apply, ε.symm_apply_apply, map_mul, map_mul, map_inv]
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P]
theorem sum_cusp_degrees_eq_index {k : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p g n P} {V : Subgroup P} {i : Fin k → Fin n} {q e} (cs : OrbifoldSurfaceGroup.IsOpenSubgroupCusps S V i q e) (c : Fin n) : ∑ b : {b // i b = c}, p ^ e b = V.index := by
  have h1 : ∀ b, i b = c → ∀ s t : ℤ_[p], q b * S.c c (ofAdd s) * (q b * S.c c (ofAdd t))⁻¹ ∈ V ↔ PadicInt.toZModPow (e b) s = PadicInt.toZModPow (e b) t := by
    rintro b rfl s t
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, ← cs.1, ofAdd_sub, map_div, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_assoc, mul_assoc]
  have := Nat.card_eq_of_bijective (fun z : Σ b : {b // i b = c}, ZMod (p ^ e b) => (((q z.1 * S.c c (ofAdd (z.2.val : ℤ_[p])))⁻¹ : P) : P ⧸ V)) ⟨by
    rintro ⟨⟨b, x⟩, m⟩ ⟨⟨b', x'⟩, m'⟩ h
    have h := QuotientGroup.eq.1 h
    rw [inv_inv] at h
    obtain rfl : b = b' := (cs.2 c (q b * S.c c (ofAdd (m.val : ℤ_[p])))).unique ⟨x, 1, one_mem _, _, by rw [one_mul]⟩ ⟨x', _, h, ofAdd (m'.val : ℤ_[p]), by group⟩
    have := (h1 b x _ _).1 h
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    exact congrArg (Sigma.mk _) this, QuotientGroup.mk_surjective.forall.2 fun y => by
    obtain ⟨b, ⟨x, v, m, t, h⟩, -⟩ := cs.2 c y⁻¹
    refine ⟨⟨⟨b, x⟩, PadicInt.toZModPow _ t.toAdd⟩, QuotientGroup.eq.2 ?_⟩
    convert mul_mem ((h1 b x (PadicInt.toZModPow (e b) t.toAdd).val t.toAdd).2 (by rw [map_natCast, ZMod.natCast_zmod_val])) (inv_mem m) using 1
    rw [← inv_inv y, h, ofAdd_toAdd]; group⟩
  simpa [Nat.card_sigma, Subgroup.index] using this
theorem isFreeProPOn_of_surfaceGroup_with_cusp {m N : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p g (m + 1) P) (σ : Fin (N + 2) ≃ Fin m ⊕ Fin g ⊕ Fin g) : IsFreeProPOn₂ p (Sum.elim (fun i => T.c i.castSucc (ofAdd 1)) (Sum.elim T.a T.b) ∘ σ) := by
  refine ⟨T.pro, fun G _ _ h α => ?_⟩
  have k : ∀ {G : Type} [Group G] (u v : Fin g → G) (w : Fin (m + 1) → G), CuspidalExtension.rel u v w = CuspidalExtension.rel u v (fun i => w (Fin.castSucc i)) * w (Fin.last m) := fun u v w => by
    simp only [CuspidalExtension.rel, List.ofFn_succ_last, List.prod_append, List.prod_singleton, mul_assoc]
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, u⟩ := T.univ G h (fun i => α (σ.symm (.inr (.inl i)))) (fun i => α (σ.symm (.inr (.inr i))))
    (Fin.snoc (α := fun _ => G) (fun i => α (σ.symm (.inl i))) (CuspidalExtension.rel (fun i => α (σ.symm (.inr (.inl i)))) (fun i => α (σ.symm (.inr (.inr i)))) fun i => α (σ.symm (.inl i)))⁻¹) (by rw [k]; simp)
  refine ⟨t, ⟨t1, funext (σ.symm.surjective.forall.2 ?_)⟩, ?_⟩
  · rintro (i | i | i) <;> simp [t2, t3, t4]
  rintro s ⟨s1, rfl⟩
  refine u s ⟨s1, by simp, by simp, Fin.lastCases ?_ (by simp)⟩
  have := T.one
  rw [k] at this
  rw [eq_inv_of_mul_eq_one_right this]
  simp [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def]
variable [Pf P]
theorem nonempty_genus_one_surface_of_free {N : ℕ} {y : Fin (N + 2) → P} (h : IsFreeProPOn₂ p y) : Nonempty (CuspidalExtension.ProPSurfaceGroup p 1 (N + 1) P) := by
  choose c hc using fun x => ((padicPowersInProPGroups_holds p).2.2 P h.1 x).exists
  have k : ∀ {G : Type} [Group G] (u v : Fin 1 → G) (w : Fin (N + 1) → G), CuspidalExtension.rel u v w = 1 ↔ w 0 = (u 0 * v 0 * (u 0)⁻¹ * (v 0)⁻¹)⁻¹ * (List.ofFn fun i => w (Fin.succ i)).prod⁻¹ := fun u v w => by
    simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [eq_mul_inv_iff_mul_eq, eq_inv_iff_mul_eq_one, mul_eq_one_iff_inv_eq, mul_eq_one_iff_eq_inv, eq_comm]
  refine ⟨⟨fun _ => y 0, fun _ => y 1, Fin.cons (c ((y 0 * y 1 * (y 0)⁻¹ * (y 1)⁻¹)⁻¹ * (List.ofFn fun i : Fin N => y i.succ.succ).prod⁻¹)) fun i => c (y i.succ.succ), h.1, (k ..).2 (by simp [hc]), fun G _ _ o u v w e => ?_⟩⟩
  obtain ⟨t, ⟨t1, t2⟩, s⟩ := h.2 G o (Fin.cons (u 0) (Fin.cons (v 0) fun i => w i.succ))
  have t0 : t (y 0) = u 0 := congrFun t2 0
  have t3 : t (y 1) = v 0 := congrFun t2 1
  have t4 : ∀ i : Fin N, t (y i.succ.succ) = w i.succ := fun i => congrFun t2 _
  refine ⟨t, ⟨t1, Fin.forall_fin_one.2 t0, Fin.forall_fin_one.2 t3, Fin.cases ?_ (by simp [hc, t4])⟩, fun x ⟨x1, x2, x3, x4⟩ => s x ⟨x1, funext (Fin.cases (x2 0) (Fin.cases (x3 0) fun i => ?_))⟩⟩
  · simp [(k ..).1 e, hc, t0, t3, t4, map_list_prod, List.map_ofFn, Function.comp_def]
  · simpa [hc] using x4 i.succ
variable [Group D] [TopologicalSpace D] [Pf D]
theorem openSubgroup_surfaceGroup_genus_formula {S : CuspidalExtension.ProPSurfaceGroup p g n P} {φ : P →ₜ* D} {a : Fin n → ℤ_[p]} (h : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ a) (hy : 2 < 2 * g + n) (hn : 0 < n) (U : Subgroup D) (hU : IsOpen (U : Set D)) :
    ∃ (V : Subgroup P) (_ : Pf V) (γ k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p γ k V) (ψ : V →ₜ* U) (a' : Fin k → ℤ_[p]) (i : Fin k → Fin n) (q : Fin k → D) (e : Fin k → ℤ_[p]),
      OrbifoldSurfaceGroup.IsCuspPowerQuotient T ψ a' ∧ (∀ b, e b * a' b = a (i b)) ∧ (∀ b, e b ≠ 0) ∧ (∀ b t, (ψ (T.c b (ofAdd t)) : D) = q b * φ (S.c (i b) (ofAdd (e b * t))) * (q b)⁻¹) ∧
      (∀ b t, q b * φ (S.c (i b) (ofAdd t)) * (q b)⁻¹ ∈ U → e b ∣ t) ∧ (∀ c x, ∃ b, i b = c ∧ ∃ v ∈ U, ∃ t, x = v * q b * φ (S.c c t)) ∧
      ∃ q₀ e₀, OrbifoldSurfaceGroup.IsOpenSubgroupCusps S (U.comap φ.toMonoidHom) i q₀ e₀ ∧ 2 * γ + k = (U.comap φ.toMonoidHom).index * (2 * g + n - 2) + 2 := by
  let V := U.comap φ.toMonoidHom
  have hV : IsOpen (V : Set P) := hU.preimage φ.continuous
  obtain ⟨⟨k, i, q, e, hc⟩, H⟩ := wt_SH p g n P S V hy hn hV
  obtain ⟨⟨γ, T, hγ, hT⟩, hN⟩ := H k i q e hc
  choose u v hT using hT
  have hd : ∀ b, (p : ℤ_[p]) ^ e b ∣ a (i b) := fun b => (hc.1 b _).1 (by
    change φ _ ∈ U
    simp only [map_mul, to_kill h, map_inv, mul_one, mul_inv_cancel, one_mem])
  have hd' := hd
  choose r hr using hd'
  have key : ∀ b t, (T.c b (ofAdd t) : P) = (v b)⁻¹ * q b * S.c (i b) (ofAdd (p ^ e b * (u b)⁻¹.1 * t)) * ((v b)⁻¹ * q b)⁻¹ := fun b t => by
    have := map_apply_ofAdd_eq_conj_of_one ((T.c b).comp (padicScalingHom (u b))) (S.c (i b)) V.subtype continuous_subtype_val (p ^ e b) ((v b)⁻¹ * q b) (by
      change (T.c b (ofAdd (u b * 1)) : P) = _
      have := hT b
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
      rw [mul_one, Subgroup.coe_inv, mul_inv_rev, ← mul_assoc, mul_assoc _ (q b), mul_assoc _ _ (q b)⁻¹, ← this]; group) ((u b)⁻¹.1 * t)
    rw [mul_assoc (_ ^ _), ← this]
    change _ = (T.c b (ofAdd (u b * ((u b)⁻¹.1 * t))) : P)
    simp
  have ea : ∀ b, (p : ℤ_[p]) ^ e b * (u b)⁻¹.1 * (u b * r b) = a (i b) := fun b => by rw [hr b, mul_assoc]; simp
  let ψ : V →ₜ* U := ⟨φ.toMonoidHom.subgroupComap U, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hψ : ∀ x, (ψ x : D) = φ x := fun _ => rfl
  refine ⟨V, profinite_of_isOpen_subgroup_torsion V hV, γ, k, T, ψ, fun b => u b * r b, i, fun b => φ ((v b)⁻¹ * q b), fun b => p ^ e b * (u b)⁻¹.1, ⟨?_, ?_⟩, ea,
    fun b => mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) (Units.ne_zero _), fun b t => ?_, fun b t k => ?_, fun c x => ?_, q, e, hc, hγ⟩
  · exact φ.toMonoidHom.subgroupComap_surjective_of_surjective U h.1
  · refine Set.Subset.antisymm (fun x hx => ?_) (closure_minimal (Subgroup.normalClosure_le_normal ?_) (isClosed_singleton.preimage ψ.continuous))
    · have : x.1 ∈ (φ.toMonoidHom.ker : Set P) := congrArg Subtype.val hx
      rw [h.2] at this
      rw [closure_subtype]
      refine closure_mono (fun y hy => ?_) this
      obtain ⟨z, hz, rfl⟩ := hN a hd y hy
      refine ⟨z, Subgroup.normalClosure_le_normal ?_ hz, rfl⟩
      rintro w ⟨b, hb⟩
      have : w = v b * T.c b (ofAdd (u b * r b)) * (v b)⁻¹ := Subtype.ext (by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hb, key, ea]; group)
      rw [this]
      exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self b)) _
    · rintro _ ⟨b, rfl⟩
      refine Subtype.ext (show φ _ = 1 from ?_)
      change φ (T.c b (ofAdd (u b * r b)) : P) = 1
      rw [key, ea, map_mul, map_mul, to_kill h, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [hψ, key, map_mul, map_mul φ _ (S.c _ _), map_inv]
  · refine (Units.mul_right_dvd).2 ((hc.1 b t).1 ?_)
    have := U.mul_mem (U.mul_mem (v b).2 k) (U.inv_mem (v b).2)
    change φ _ ∈ U
    simpa [mul_assoc] using this
  · obtain ⟨x, rfl⟩ := h.1 x
    obtain ⟨b, ⟨hb, w, hw, t, rfl⟩, -⟩ := hc.2 c x
    exact ⟨b, hb, φ (w * v b), V.mul_mem hw (v b).2, t, by simp [mul_assoc]⟩
theorem exists_layer_marks_totally_ramified₂ {r a : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) P} {φ : P →ₜ* D} (p2 : p ≠ 2) (h : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (Fin.cons 0 fun _ => p ^ a)) (U : Subgroup D) (hU : IsOpen (U : Set D))
    (mk : ∀ (i : Fin r) x t, φ (x * S.c i.succ (ofAdd t) * x⁻¹) ∈ U → (p : ℤ_[p]) ^ a ∣ t) (l : P →* Multiplicative (ZMod p)) (ls : Function.Surjective l) (lU : ∀ x, φ x ∈ U → l x = 1) (l0 : ∀ t, l (S.c 0 t) = 1)
    (n0 : φ (S.c 0 (ofAdd 1)) ∉ U) : ∃ (γ m : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (m + 3) U), (2 * γ + m + 5) * p ^ a = (p ^ a + (p ^ a - 1) * r) * U.index ∧ (∀ b, ∃ x t, (T.c b (ofAdd 1) : D) = φ (x * S.c 0 t * x⁻¹)) ∧
      ∀ x t (d : U), d = φ (x * S.c 0 (ofAdd t) * x⁻¹) → ∃ b v s, d = v * T.c b (ofAdd s) * v⁻¹ ∧ (t ≠ 0 → s ≠ 0) := by
  classical
  have := profinite_of_isOpen_subgroup_torsion U hU
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨V, _, γ, k, T, ψ, a', j, q, ε, hT, f0, f4, f1, f2, f3, q₀, e, cs, hγ⟩ := openSubgroup_surfaceGroup_genus_formula h (by omega) (by omega) U hU
  obtain ⟨m, s, hs⟩ := exists_fin_embedding_mem_range_iff fun b => j b = 0
  obtain ⟨T', -, -, hc⟩ := orbifoldQuotientLemma1_holds p γ k V U T ψ a' _ s hT (fun b => (mul_eq_zero.1 ((f0 _).trans (by rw [(hs _).1 ⟨b, rfl⟩]; rfl))).resolve_left (f4 _)) fun b hb => Subtype.ext (by
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (mt (hs b).2 hb)
    obtain ⟨x, hx⟩ := h.1 (q b)
    have := (ψ (T.c b (ofAdd 1))).2
    rw [f1, ← hi, ← hx] at this ⊢
    rw [to_one _ _ (to_kill h i.succ) (mk i x _ (by simpa using this))]; simp)
  have ix := U.index_comap_of_surjective (f := φ.toMonoidHom) h.1
  have c0 : m = Fintype.card {b // j b = 0} := by
    rw [← Fintype.card_congr (Equiv.subtypeEquivRight hs), Fintype.card_range, Fintype.card_fin]
  have c1 : ∀ i : Fin r, Fintype.card {b // j b = i.succ} * p ^ a = U.index := fun i => by
    rw [← ix, ← sum_cusp_degrees_eq_index cs i.succ, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b _ => congrArg _ (le_antisymm ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 (mk i (q₀ b) _ ((congrArg (fun c => φ (q₀ b * S.c c (ofAdd (p ^ e b)) * (q₀ b)⁻¹) ∈ U) b.2).mp ((cs.1 b _).2 dvd_rfl))))
      ((pow_dvd_pow_iff p0 PadicInt.prime_p.not_isUnit).1 ((cs.1 b _).1 (show φ _ ∈ U from ?_))))
    rw [b.2, map_mul, map_mul, show φ (S.c i.succ (ofAdd (p ^ a))) = 1 from to_kill h i.succ]; simp
  have c2 : k = m + ∑ i : Fin r, Fintype.card {b // j b = i.succ} := by
    rw [c0, ← Fin.sum_univ_succ fun c => Fintype.card {b // j b = c}, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv j), Fintype.card_fin]
  have c3 : m < U.index := by
    obtain ⟨b, ⟨x, v, o, t, y⟩, -⟩ := cs.2 0 1
    rw [← ix, ← sum_cusp_degrees_eq_index cs 0, c0, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun _ _ => Nat.one_le_pow _ _ hp.out.pos) ⟨⟨b, x⟩, Finset.mem_univ _, Nat.one_lt_pow (fun z => n0 ?_) hp.out.one_lt⟩
    have := mul_mem (mul_mem o ((cs.1 b 1).2 (by rw [show e b = 0 from z, pow_zero]))) (inv_mem o)
    rwa [x, show v * (q₀ b * S.c 0 (ofAdd 1) * (q₀ b)⁻¹) * v⁻¹ = v * q₀ b * S.c 0 (ofAdd 1) * (v * q₀ b)⁻¹ by group, ← conj_mul_padicHom_eq_conj _ _ t, ← y, one_mul, inv_one, mul_one] at this
  have c4 : p ≤ m := by
    have := Fintype.card_le_of_surjective (fun b : {b // j b = 0} => l (q₀ b)) (ls.forall.2 fun x => by
      obtain ⟨b, ⟨y, v, o, t, rfl⟩, -⟩ := cs.2 0 x
      exact ⟨⟨b, y⟩, by simp [lU v o, l0]⟩)
    simpa [c0] using this
  have c5 : (∑ i : Fin r, Fintype.card {b // j b = i.succ}) * p ^ a = r * U.index := by simp [Finset.sum_mul, c1]
  have := hp.out.two_le
  rw [ix, c2, show 2 * 1 + (r + 1) - 2 = r + 1 by omega, mul_add, mul_comm _ r] at hγ
  generalize ∑ i : Fin r, Fintype.card {b // j b = i.succ} = M at c5 hγ
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow a p hp.out.pos)
  have : M ≤ r * U.index := by rw [← c5, hn]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨γ, rfl⟩ : ∃ x, γ = x + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ x, m = x + 3 := ⟨m - 3, by omega⟩
  choose w hw using fun b => isConj_iff.1 (hc b)
  refine ⟨γ, m, T', ?_, fun b => ?_, fun x t d o => ?_⟩
  · rw [hn] at c5 ⊢
    rw [Nat.add_sub_cancel]
    zify at hγ c5 ⊢
    linear_combination (n + 1) * hγ - c5
  · obtain ⟨x, hx⟩ := h.1 ((w b : D)⁻¹ * q (s b))
    have := congrArg Subtype.val (hw b)
    rw [f1, (hs _).1 ⟨b, rfl⟩] at this
    exact ⟨x, ofAdd (ε (s b) * 1), by rw [map_mul, map_mul, map_inv, hx, mul_inv_rev, ← mul_assoc, mul_assoc _ (q _), mul_assoc _ _ (q _)⁻¹, ← this]; simp [mul_assoc]⟩
  obtain ⟨b, y, v, z, u, o'⟩ := f3 0 (φ x)
  have k1 : q b * φ (S.c (j b) (ofAdd t)) * (q b)⁻¹ = v⁻¹ * d * v := by
    rw [o, y, map_mul, map_mul, map_inv, o', show v * q b * φ (S.c 0 u) * φ (S.c 0 (ofAdd t)) * (v * q b * φ (S.c 0 u))⁻¹ = v * q b * φ (S.c 0 (ofAdd t)) * (v * q b)⁻¹ from conj_mul_padicHom_eq_conj (φ.comp (S.c 0)) _ _ _]; group
  obtain ⟨c, rfl⟩ := f2 b t (k1 ▸ mul_mem (mul_mem (inv_mem z) d.2) z)
  obtain ⟨b, rfl⟩ := (hs b).2 y
  have k2 := congrArg Subtype.val (map_apply_ofAdd_eq_conj_of_one (T.c (s b)) (T'.c b) ψ.toMonoidHom ψ.continuous 1 _ (hw b).symm c)
  refine ⟨b, ⟨v, z⟩ * w b, c, Subtype.ext ?_, right_ne_zero_of_mul⟩
  have k3 := k1.symm.trans ((f1 _ _).symm.trans k2)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, one_mul] at k3 ⊢
  rw [mul_inv_rev, ← mul_assoc, mul_assoc v, mul_assoc v, ← k3]; group
end ProPGrothendieck.CurveTowers.A.P

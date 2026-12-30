import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsNilpotent
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {E : Type} [Field E] [CharZero E] {n m : ℕ} {k : Fld} {P : Ideal Zb}

lemma comm_of_exp {e M : Mat n E} (he : e * e = e) (hM : IsNilpotent M) (h : e * exp M = exp M * e) :
    e * M = M * e := by
  have hs : (1 - 2 * e) * (1 - 2 * e) = 1 := by
    have : (1 - 2 * e) * (1 - 2 * e) = 1 - 4 * e + 4 * (e * e) := by noncomm_ring
    rw [this, he]; simp
  have h1 : (1 - 2 * e) * exp M = exp M * (1 - 2 * e) := by
    rw [sub_mul, mul_sub, mul_assoc, h, two_mul, two_mul, mul_add]; simp
  have h3 : ∀ s : Mat n E, s * s = 1 → s * exp M = exp M * s → s * M = M * s := fun s hs h1 => by
    have hn : IsNilpotent (s * M * s) := hM.imp fun j hj => by
      have := Units.conj_pow ⟨s, s, hs, hs⟩ M j
      simpa [hj] using this
    have h2 := exp_semi (g := s) (M := M) (M' := s * M * s) (by rw [mul_assoc _ s, hs, mul_one]) hM hn
    have h4 := congrArg (· * s) (h1.symm.trans h2)
    simp only [mul_assoc, hs, mul_one] at h4
    have := exp_inj hM (by simpa [mul_assoc] using hn) h4
    conv_rhs => rw [this, mul_assoc, mul_assoc, hs, mul_one]
  have := h3 _ hs h1
  rw [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, two_mul, add_mul, mul_add, ← two_smul E,
    ← two_smul E] at this
  exact smul_right_injective _ two_ne_zero this
lemma cmp_pow {M : Mat n E} {R : Matrix (Fin m) (Fin n) E} {I : Matrix (Fin n) (Fin m) E} (h1 : R * I = 1)
    (h : I * R * M = M * (I * R)) (j : ℕ) : (R * M * I) ^ j = R * M ^ j * I := by
  induction j with
  | zero => simp [h1]
  | succ j ih =>
    rw [_root_.pow_succ, ih, _root_.pow_succ]
    calc R * M ^ j * I * (R * M * I) = R * M ^ j * (I * R * M) * I := by simp only [Matrix.mul_assoc]
      _ = R * (M ^ j * M) * I * (R * I) := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one]
lemma cmp_exp {M : Mat n E} {R : Matrix (Fin m) (Fin n) E} {I : Matrix (Fin n) (Fin m) E} (h1 : R * I = 1)
    (h : I * R * M = M * (I * R)) (hM : IsNilpotent M) : exp (R * M * I) = R * exp M * I := by
  obtain ⟨j, hj⟩ := hM
  rw [exp_eq_sum hj, exp_eq_sum (k := j) (by rw [cmp_pow h1 h, hj]; simp), Matrix.mul_sum, Matrix.sum_mul]
  simp only [cmp_pow h1 h, Matrix.mul_smul, Matrix.smul_mul]
lemma exp_fix {M : Mat n E} (hM : IsNilpotent M) {v} (h : M *ᵥ v = 0) : exp M *ᵥ v = v := by
  obtain ⟨Y, h1, h2⟩ := exp_expand hM
  rw [h2, mul_assoc, ← (h1 M (Commute.refl M)).symm.eq, ← mul_assoc]
  simp [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h]
lemma trace_exp {A N : Mat n E} {ν : E} (h : A * N = ν • (N * A)) (hν : ν ≠ 1) (hN : IsNilpotent N) (c : E) :
    (A * exp (c • N)).trace = A.trace := by
  obtain ⟨Y, h1, h2⟩ := exp_expand (hN.smul c)
  have key : ∀ Z, Commute N Z → (A * (N * Z)).trace = 0 := fun Z hZ => by
    have : (A * (N * Z)).trace = ν * (A * (N * Z)).trace := by
      conv_lhs => rw [← mul_assoc, h, smul_mul_assoc, Matrix.trace_smul, mul_assoc, Matrix.trace_mul_comm,
        mul_assoc, ← hZ.eq, smul_eq_mul]
    exact (mul_left_eq_self₀.1 this.symm).resolve_left hν
  have h3 := key 1 (Commute.one_right _)
  have h4 := key (N * Y) ((Commute.refl N).mul_right (h1 N ((Commute.refl N).smul_right c)))
  rw [mul_one] at h3
  simp [h2, mul_add, h3, h4, mul_assoc]

structure AlgebraicWeilDeligne (r : G → Mat n E) (V : WeilDeligneRep₂ k P E n) : Prop where
  w : ∀ w : WW k P, ∃ c : E, r w = V.ρ w * exp (c • V.N)
  t : ∃ (t : G → E) (N₀ : Fld), FiniteDimensional ℚ N₀ ∧ (∀ σ ∈ LocalInertiaGroup k P, σ ∈ Gal N₀ → r σ = exp (t σ • V.N)) ∧
    ∀ N : Fld, FiniteDimensional ℚ N → ∃ σ ∈ LocalInertiaGroup k P, σ ∈ Gal N ∧ t σ ≠ 0
lemma AlgebraicWeilDeligne.map {E' : Type} [Field E'] [CharZero E'] (ι : E →+* E') {r : G → Mat n E} {V : WeilDeligneRep₂ k P E n}
    (h : AlgebraicWeilDeligne r V) : AlgebraicWeilDeligne (fun g => (r g).map ι) (V.map ι) := by
  have key : ∀ c : E, (exp (c • V.N)).map ι = exp (ι c • V.N.map ι) := fun c =>
    (map_exp (V.nil.smul c) ι.mapMatrix).trans (by congr 1; ext; simp)
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.w w
    exact ⟨ι c, by rw [hc, Matrix.map_mul, key]; rfl⟩
  · obtain ⟨t, N, a, b, c⟩ := h.t
    exact ⟨fun g => ι (t g), N, a, fun σ x y => by rw [b σ x y, key]; rfl,
      fun M hM => (c M hM).imp fun σ h => ⟨h.1, h.2.1, (map_ne_zero ι).2 h.2.2⟩⟩
variable {x y : Pt} {s : G}
lemma AlgebraicWeilDeligne.pr {r : G → Mat n E} {V : WeilDeligneRep₂ k P E n} (h : AlgebraicWeilDeligne r V) (j) (w : WW k P) :
    V.prim j w = WeilDeligneTheory.P.pr (WeilDeligneTheory.P.L (r w)) (WeilDeligneTheory.P.L V.N) j := by
  obtain ⟨c, hc⟩ := h.w w
  have : ∀ j, WeilDeligneTheory.P.tO (WeilDeligneTheory.P.L (V.ρ w)) (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) = WeilDeligneTheory.P.tO (WeilDeligneTheory.P.L (r w)) (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) := fun j =>
    WeilDeligneTheory.P.traceOn_congr₂ fun v hv => by
      have : V.N *ᵥ v = 0 := hv.1
      simp only [Matrix.mulVecLin_apply, hc, ← Matrix.mulVec_mulVec]
      rw [exp_fix (V.nil.smul c) (by rw [Matrix.smul_mulVec, this, smul_zero])]
  rw [WeilDeligneTheory.P.prim_eq, WeilDeligneTheory.P.pr, WeilDeligneTheory.P.pr, this, this]
omit [CharZero E] in
lemma kerInfRangePow_smul (N : Mat n E) {c : E} (hc : c ≠ 0) (j) : WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L (c • N)) j = WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L N) j := by
  rw [WeilDeligneTheory.P.KerInfRangePow₂, WeilDeligneTheory.P.KerInfRangePow₂, WeilDeligneTheory.P.L_smul, smul_pow, LinearMap.ker_smul _ _ hc, LinearMap.range_smul _ _ (pow_ne_zero _ hc)]
lemma AlgebraicWeilDeligne.res (hW : T.Weil) (h : Ov x y s) {r : G → Mat n E} (hr : IsHom (Gal x.k) r) (r1 : r 1 = 1)
    {V : WeilDeligneRep₂ x.k x.P E n} {V' : WeilDeligneRep₂ y.k y.P E n} (a : AlgebraicWeilDeligne r V) (a' : AlgebraicWeilDeligne r V') (j) {g} (hg : g ∈ y.W) :
    V'.prim j g = V.prim j (s⁻¹ * g * s) := by
  have i1 : r s * r s⁻¹ = 1 := hom_inv hr r1 h.mem
  have i2 : r s⁻¹ * r s = 1 := hom_inv' hr r1 h.mem
  have cj : ∀ g ∈ Gal x.k, r g = r s * r (s⁻¹ * g * s) * r s⁻¹ := fun g hg => by
    have m := mul_mem (mul_mem (inv_mem h.mem) hg) h.mem
    rw [← hr _ h.mem _ m, ← hr _ (mul_mem h.mem m) _ (inv_mem h.mem)]; simp [mul_assoc]
  have hn : IsNilpotent (r s * V.N * r s⁻¹) := V.nil.imp fun j hj => by
    simpa [hj] using Units.conj_pow ⟨r s, r s⁻¹, i1, i2⟩ V.N j
  obtain ⟨t, N, t1, t2, t3⟩ := a.t
  obtain ⟨t', N', t1', t2', t3'⟩ := a'.t
  obtain ⟨N₁, n1, -, n2, n3⟩ := exists_normal_gal_le_gal t1 t1'
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_normal_gal_le_gal n1 y.fd
  have key : ∀ σ ∈ LocalInertiaGroup y.k y.P, σ ∈ Gal M → t' σ • V'.N = t (s⁻¹ * σ * s) • (r s * V.N * r s⁻¹) :=
    fun σ u v => exp_inj (V'.nil.smul _) (hn.smul _) (by
      rw [← t2' σ u (n3 (m3 v)), cj σ (h.leI u).2, t2 _ (h.memI.1 (h.leI u))
        (n2 (m3 (by simpa using m2.conj_mem _ v s⁻¹))),
        exp_semi (M' := t (s⁻¹ * σ * s) • (r s * V.N * r s⁻¹)) (by simp [mul_assoc, i2]) (V.nil.smul _)
          (hn.smul _), mul_assoc, i1, mul_one])
  obtain ⟨c, c0, hc⟩ : ∃ c : E, c ≠ 0 ∧ V'.N = c • (r s * V.N * r s⁻¹) := by
    obtain ⟨σ, u, v, z⟩ := t3' M m1
    obtain ⟨τ, u', v', z'⟩ := t3 M m1
    have e1 := key σ u v
    have e2 := key (s * τ * s⁻¹) ⟨(h.memI.2 (by simpa [mul_assoc] using u')).1, m4 (m2.conj_mem _ v' s)⟩
      (m2.conj_mem _ v' s)
    by_cases e : t (s⁻¹ * σ * s) = 0
    · rw [e, zero_smul, smul_eq_zero_iff_right z] at e1
      rw [e1, smul_zero, eq_comm, smul_eq_zero_iff_right (by simpa [mul_assoc] using z')] at e2
      exact ⟨1, one_ne_zero, by rw [e1, e2, smul_zero]⟩
    · exact ⟨(t' σ)⁻¹ * _, mul_ne_zero (inv_ne_zero z) e, by rw [mul_smul, ← e1, inv_smul_smul₀ z]⟩
  have hg' := (h.memW hW).1 (h.leW hW hg)
  refine (a'.pr j ⟨g, hg⟩).trans (Eq.trans ?_ (WeilDeligneTheory.P.prim_eq V j ⟨_, hg'⟩).symm)
  let e : (Fin n → E) ≃ₗ[E] (Fin n → E) := Matrix.toLin'OfInv i1 i2 |>.symm
  have he : ∀ v, e v = r s *ᵥ v := fun _ => rfl
  rw [WeilDeligneTheory.P.primitiveTrace_eq_of_equiv e (A' := WeilDeligneTheory.P.L (r s * V.ρ ⟨_, hg'⟩ * r s⁻¹)) (N' := WeilDeligneTheory.P.L (r s * V.N * r s⁻¹)) (WeilDeligneTheory.P.rel V _)
    (WeilDeligneTheory.P.nu_ne E x _) (fun v => by simp [he, mul_assoc, i2]) (fun v => by simp [he, mul_assoc, i2]), hc,
    WeilDeligneTheory.P.pr, WeilDeligneTheory.P.pr, kerInfRangePow_smul _ c0, kerInfRangePow_smul _ c0]
  have : ∀ j, WeilDeligneTheory.P.tO (WeilDeligneTheory.P.L (r g)) (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L (r s * V.N * r s⁻¹)) j) =
      WeilDeligneTheory.P.tO (WeilDeligneTheory.P.L (r s * V.ρ ⟨_, hg'⟩ * r s⁻¹)) (WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L (r s * V.N * r s⁻¹)) j) := fun j =>
    WeilDeligneTheory.P.traceOn_congr₂ fun v hv => by
      have h0 : (r s * V.N * r s⁻¹) *ᵥ v = 0 := hv.1
      have h1 : V.N *ᵥ (r s⁻¹ *ᵥ v) = 0 := by
        have := congrArg (r s⁻¹ *ᵥ ·) h0
        simpa [← mul_assoc, i2] using this
      obtain ⟨d, hd⟩ := a.w ⟨_, hg'⟩
      rw [cj g (Gal_anti h.le ((hW.le y).2 hg).2), show r (s⁻¹ * g * s) = _ from hd]
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
      rw [exp_fix (V.nil.smul d) (by rw [Matrix.smul_mulVec, h1, smul_zero])]
  rw [this, this]
lemma AlgebraicWeilDeligne.par_res (hW : T.Weil) (h : Ov x y s) {r : G → Mat n ℂ} (hr : IsHom (Gal x.k) r) (r1 : r 1 = 1)
    {V : WeilDeligneRep₂ x.k x.P ℂ n} {V' : WeilDeligneRep₂ y.k y.P ℂ n} (a : AlgebraicWeilDeligne r V) (a' : AlgebraicWeilDeligne r V') :
    V'.par = restrictParameter₂ x y s V.par := Z_inj hW y (by
  funext t g
  rw [Z_res hW h]
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl]
    exact Finset.sum_congr rfl fun j _ => by rw [a.res hW h hr r1 a' j hg, h.nrm hW _ hg]
  · rw [restrictConjCharacter_of_not_mem hg, Z_not _ _ _ hg])
lemma par_N0 (hW : T.Weil) (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.N = 0) : V.par = parameterOfCharacter x (ch V.ρ) := Z_inj hW x (by
  funext t g
  rw [invariant_parameterOfCharacter hW x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩, WeilDeligneTheory.P.Z_par V (Nat.le_succ n),
    Finset.sum_range_succ']
  by_cases hg : g ∈ x.W
  · have := fun j => WeilDeligneTheory.P.prim_eq V j ⟨g, hg⟩
    simp only [h, WeilDeligneTheory.P.pr, WeilDeligneTheory.P.KerInfRangePow₂, WeilDeligneTheory.P.L, Matrix.mulVecLin_zero] at this
    simp [this, WeilDeligneTheory.P.traceOn_bot, WeilDeligneTheory.P.traceOn_top, WeilDeligneTheory.P.L_trace, ch, subgroupExtendByZero_of_mem₂ _ hg, Module.End.one_eq_id]
  · simp [WeilDeligneRep₂.prim, ch, subgroupExtendByZero_of_not_mem _ hg])
lemma irred_of_par (hW : T.Weil) {r : G → Mat n ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ n} (a : AlgebraicWeilDeligne r V) {c z}
    (h : V.par = {((c, 0), z)}) : Irred V.ρ ∧ ∀ w : x.W, r w = V.ρ w := by
  have h1 := WeilDeligneTheory.P.character_par V
  obtain ⟨m, ρ, -, i, -, e⟩ := c.2
  have h2 : ch V.ρ = ch (twR (weilNormHom hW x z) ρ) := by
    rw [← h1, character_twist_weilNormHom, ← e, h]; simp [chP, seg]
  have hi : Irred V.ρ := irred_of_trace_mem_irreducibleCharacters ⟨m, _, i.tw _, subgroupExtendByZero_inj h2⟩
  have : V.N = 0 := by
    rcases hi.2 (LinearMap.ker V.N.mulVecLin) fun g v hv => by
      have := congrArg (· *ᵥ v) (V.rel g)
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec] at *
      rw [hv, Matrix.mulVec_zero, eq_comm, smul_eq_zero_iff_right (WeilDeligneTheory.P.nu_ne ℂ x _)] at this
      exact this
      with e | e
    · have : Nonempty (Fin n) := ⟨⟨0, hi.1⟩⟩
      exact absurd (Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 e)) V.nil.not_isUnit
    · exact ext_mv fun v => by simpa using e.ge (Submodule.mem_top (x := v))
  exact ⟨hi, fun w => by obtain ⟨d, hd⟩ := a.w w; simpa [this] using hd⟩
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement IsNilpotent
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {E : Type} [Field E] [CharZero E] {n n' m : ℕ} {x : Pt}

lemma AlgebraicWeilDeligne.cmp (hW : T.Weil) {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V) {R : Matrix (Fin m) (Fin n) E}
    {I : Matrix (Fin n) (Fin m) E} (h1 : R * I = 1) (h : ∀ g ∈ Gal x.k, I * R * r g = r g * (I * R)) :
    ∃ V₁ : WeilDeligneRep₂ x.k x.P E m, (∀ (w : x.W) (c : E), r w = V.ρ w * exp (c • V.N) →
      R * r w * I = V₁.ρ w * exp (c • V₁.N)) ∧
      ∀ (g : G) (c : E), r g = exp (c • V.N) → R * r g * I = exp (c • V₁.N) := by
  have he : I * R * (I * R) = I * R := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h1, Matrix.one_mul]
  have hN : I * R * V.N = V.N * (I * R) := by
    obtain ⟨t, N, t1, t2, t3⟩ := a.t
    obtain ⟨σ, u, v, z⟩ := t3 N t1
    have := comm_of_exp he (V.nil.smul (t σ)) (t2 σ u v ▸ h σ u.2)
    rw [mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ z this
  have hc : ∀ c : E, I * R * (c • V.N) = c • V.N * (I * R) := fun c => by
    rw [mul_smul_comm, smul_mul_assoc, hN]
  have hρ : ∀ w, I * R * V.ρ w = V.ρ w * (I * R) := fun w => by
    obtain ⟨c, e⟩ := a.w w
    have e2 : V.ρ w = r w * exp (-(c • V.N)) := by
      rw [e, mul_assoc, exp_mul_exp_neg_self (V.nil.smul c), mul_one]
    have := exp_semi (neg_smul c V.N ▸ hc (-c)) (V.nil.smul c).neg (V.nil.smul c).neg
    rw [e2, ← mul_assoc, h _ ((hW.le x).2 w.2).2, mul_assoc, this, mul_assoc]
  have k : ∀ A B : Mat n E, I * R * B = B * (I * R) → R * A * I * (R * B * I) = R * (A * B) * I :=
    fun A B e => by
      calc _ = R * A * (I * R * B) * I := by simp only [Matrix.mul_assoc]
        _ = R * (A * B) * I * (R * I) := by rw [e]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_one]
  have ke : ∀ c : E, exp (c • (R * V.N * I)) = R * exp (c • V.N) * I := fun c => by
    rw [← cmp_exp h1 (hc c) (V.nil.smul c), Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨⟨WeilDeligneTheory.cmp V.ρ R I h1 fun g g' => ?_, R * V.N * I, V.smooth.imp fun N b => ⟨b.1, fun g u v => ?_⟩,
    V.nil.imp fun j hj => by rw [cmp_pow h1 hN, hj]; simp, fun w => ?_⟩, fun w c e => ?_, fun g c e => ?_⟩
  · have := k (V.ρ g) (V.ρ g') (hρ g')
    simpa only [Matrix.mul_assoc] using this
  · show R * V.ρ g * I = 1
    rw [b.2 g u v, Matrix.mul_one, h1]
  · show R * V.ρ w * I * _ = _ • (_ * (R * V.ρ w * I))
    rw [k _ _ hN, k _ _ (hρ w), V.rel, Matrix.mul_smul, Matrix.smul_mul]
  · show _ = R * V.ρ w * I * exp (c • (R * V.N * I))
    rw [ke, k _ _ (exp_semi (hc c) (V.nil.smul c) (V.nil.smul c)), e]
  · rw [ke, e]
lemma AlgebraicWeilDeligne.cmp' (hW : T.Weil) {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V) {R : Matrix (Fin m) (Fin n) E}
    {I : Matrix (Fin n) (Fin m) E} (h1 : R * I = 1) (h : ∀ g ∈ Gal x.k, I * R * r g = r g * (I * R)) :
    ∃ V₁ : WeilDeligneRep₂ x.k x.P E m, AlgebraicWeilDeligne (fun g => R * r g * I) V₁ := by
  obtain ⟨V₁, b, c⟩ := a.cmp hW h1 h
  obtain ⟨t, N, t1, t2, t3⟩ := a.t
  exact ⟨V₁, fun w => (a.w w).imp (b w), t, N, t1, fun σ u v => c σ _ (t2 σ u v), t3⟩

def kr (A : Mat n E) (B : Mat n' E) : Mat (n * n') E := Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)
omit [CharZero E] in
lemma kronecker_mul₂ (A A' : Mat n E) (B B' : Mat n' E) : kr (A * A') (B * B') = kr A B * kr A' B' := by
  simp only [kr, Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
omit [CharZero E] in
lemma kronecker_one₂ : kr (1 : Mat n E) (1 : Mat n' E) = 1 := by simp [kr]
def krL (n' : ℕ) : Mat n E →+* Mat (n * n') E where
  toFun A := kr A 1
  map_one' := kronecker_one₂
  map_mul' A B := by rw [← kronecker_mul₂, one_mul]
  map_zero' := by simp [kr]
  map_add' A B := by simp [kr, Matrix.add_kronecker, Matrix.submatrix_add]
def krR (n : ℕ) : Mat n' E →+* Mat (n * n') E where
  toFun A := kr 1 A
  map_one' := kronecker_one₂
  map_mul' A B := by rw [← kronecker_mul₂, one_mul]
  map_zero' := by simp [kr]
  map_add' A B := by simp [kr, Matrix.kronecker_add, Matrix.submatrix_add]
omit [CharZero E] in
lemma kronecker_smul₂ (c d : E) (A : Mat n E) (B : Mat n' E) : kr (c • A) (d • B) = (c * d) • kr A B := by
  ext i j; simp [kr]; ring
lemma exp_kroneckerSum_of_isNilpotent {A : Mat n E} {B : Mat n' E} (hA : IsNilpotent A) (hB : IsNilpotent B) (c : E) :
    exp (c • (kr A 1 + kr 1 B)) = kr (exp (c • A)) (exp (c • B)) := by
  have e1 : c • kr A (1 : Mat n' E) = krL n' (c • A) := by
    simpa [krL] using (kronecker_smul₂ c 1 A (1 : Mat n' E)).symm
  have e2 : c • kr (1 : Mat n E) B = krR n (c • B) := by
    simpa [krR] using (kronecker_smul₂ 1 c (1 : Mat n E) B).symm
  rw [smul_add, e1, e2, exp_add_of_commute _ ((hA.smul c).map _) ((hB.smul c).map _),
    ← map_exp (hA.smul c), ← map_exp (hB.smul c)]
  · exact (kronecker_mul₂ ..).symm.trans (by simp)
  · exact (kronecker_mul₂ ..).symm.trans (Eq.trans (by simp) (kronecker_mul₂ ..))
def WeilDeligneRep₂.tensor₃ (V : WeilDeligneRep₂ x.k x.P E n) (V' : WeilDeligneRep₂ x.k x.P E n') : WeilDeligneRep₂ x.k x.P E (n * n') where
  ρ := { toFun := fun w => kr (V.ρ w) (V'.ρ w)
         map_one' := by simp [kronecker_one₂]
         map_mul' := fun _ _ => by simp [kronecker_mul₂] }
  N := kr V.N 1 + kr 1 V'.N
  smooth := by
    obtain ⟨N, a, b⟩ := V.smooth
    obtain ⟨N', a', b'⟩ := V'.smooth
    obtain ⟨M, c, -, d, e⟩ := exists_normal_gal_le_gal a a'
    exact ⟨M, c, fun g u v => by simp [b g u (d v), b' g u (e v), kronecker_one₂]⟩
  nil := Commute.isNilpotent_add ((kronecker_mul₂ ..).symm.trans (Eq.trans (by simp) (kronecker_mul₂ ..)))
    (V.nil.map (krL n')) (V'.nil.map (krR n))
  rel w := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_add, add_mul, ← kronecker_mul₂, V.rel, V'.rel, smul_add,
      mul_one, one_mul]
    rw [← mul_one (_ ^ _), ← kronecker_smul₂, mul_comm _ (1 : E), ← kronecker_smul₂, one_smul, one_smul, one_mul]

lemma exists_blocks (E : Type) [Field E] (n n' : ℕ) : ∃ (R₁ : Matrix (Fin n) (Fin (n + n')) E)
    (I₁ : Matrix (Fin (n + n')) (Fin n) E) (R₂ : Matrix (Fin n') (Fin (n + n')) E)
    (I₂ : Matrix (Fin (n + n')) (Fin n') E), R₁ * I₁ = 1 ∧ R₂ * I₂ = 1 ∧ R₁ * I₂ = 0 ∧ R₂ * I₁ = 0 ∧
      I₁ * R₁ + I₂ * R₂ = 1 := by
  refine ⟨(Matrix.fromCols 1 0).submatrix id finSumFinEquiv.symm,
    (Matrix.fromRows 1 0).submatrix finSumFinEquiv.symm id,
    (Matrix.fromCols 0 1).submatrix id finSumFinEquiv.symm,
    (Matrix.fromRows 0 1).submatrix finSumFinEquiv.symm id, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 simp [Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows]
  rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.submatrix_mul _ _ _ id _
    Function.bijective_id, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols]
  refine (congrFun (congrFun (Matrix.submatrix_add _ _) _) _).symm.trans ?_
  simp [Matrix.fromBlocks_add]
lemma AlgebraicWeilDeligne.tensor₄ (hW : T.Weil) {r : G → Mat n E} {r' : G → Mat n' E} {R₁ : Matrix (Fin n) (Fin (n + n')) E}
    {I₁ : Matrix (Fin (n + n')) (Fin n) E} {R₂ : Matrix (Fin n') (Fin (n + n')) E}
    {I₂ : Matrix (Fin (n + n')) (Fin n') E} (h1 : R₁ * I₁ = 1)
    (h2 : R₂ * I₂ = 1) (h3 : R₁ * I₂ = 0) (h4 : R₂ * I₁ = 0) {V : WeilDeligneRep₂ x.k x.P E (n + n')}
    (a : AlgebraicWeilDeligne (fun g => I₁ * r g * R₁ + I₂ * r' g * R₂) V) :
    ∃ (V₁ : WeilDeligneRep₂ x.k x.P E n) (V₂ : WeilDeligneRep₂ x.k x.P E n'), AlgebraicWeilDeligne r V₁ ∧ AlgebraicWeilDeligne r' V₂ ∧ AlgebraicWeilDeligne (fun g => kr (r g) (r' g)) (V₁.tensor₃ V₂) := by
  have p1 : ∀ {q} (X : Matrix (Fin n) (Fin q) E), R₁ * (I₁ * X) = X := fun X => by simp [← Matrix.mul_assoc, h1]
  have p2 : ∀ {q} (X : Matrix (Fin n') (Fin q) E), R₂ * (I₂ * X) = X := fun X => by simp [← Matrix.mul_assoc, h2]
  have p3 : ∀ {q} (X : Matrix (Fin n') (Fin q) E), R₁ * (I₂ * X) = 0 := fun X => by simp [← Matrix.mul_assoc, h3]
  have p4 : ∀ {q} (X : Matrix (Fin n) (Fin q) E), R₂ * (I₁ * X) = 0 := fun X => by simp [← Matrix.mul_assoc, h4]
  obtain ⟨V₁, b, c⟩ := a.cmp hW h1 fun g _ => by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, p1, p3, p4]
  obtain ⟨V₂, b', c'⟩ := a.cmp hW h2 fun g _ => by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, p2, p3, p4]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, p1, p2, p3, p4, h1, h2, h3, h4,
    Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add] at b c b' c'
  obtain ⟨t, N, t1, t2, t3⟩ := a.t
  have aw := a.w
  simp only [Matrix.mul_assoc] at aw t2
  refine ⟨V₁, V₂, ⟨fun w => (aw w).imp (b w), t, N, t1, fun σ u v => c σ _ (t2 σ u v), t3⟩,
    ⟨fun w => (aw w).imp (b' w), t, N, t1, fun σ u v => c' σ _ (t2 σ u v), t3⟩,
    fun w => (aw w).imp fun d e => ?_, t, N, t1, fun σ u v => ?_, t3⟩
  · rw [b w d e, b' w d e, kronecker_mul₂, ← exp_kroneckerSum_of_isNilpotent V₁.nil V₂.nil]; rfl
  · rw [c σ _ (t2 σ u v), c' σ _ (t2 σ u v), ← exp_kroneckerSum_of_isNilpotent V₁.nil V₂.nil]; rfl
lemma par_tensor₂ (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') :
    (V.tensor₃ V').par = SymmetricPowerDeduction.Loc.tenP (l := locOf x) V.par V'.par :=
  WeilDeligneTheory.P.parTen x n n' V V' _ (fun _ => rfl) rfl

lemma AlgebraicWeilDeligne.tw (hW : T.Weil) {r : G → Mat n ℂ} {V : WeilDeligneRep₂ x.k x.P ℂ n} (a : AlgebraicWeilDeligne r V) (χ : x.W →* ℂ) {L : Fld}
    (hL : FiniteDimensional ℚ L) (h : ∀ g : x.W, (g : G) ∈ Gal L → χ g = 1) {r' : G → Mat n ℂ}
    (e : ∀ g : x.W, r' g = χ g • r g) : ∃ V' : WeilDeligneRep₂ x.k x.P ℂ n, AlgebraicWeilDeligne r' V' ∧
      ∀ t g, Z x V'.par t g = Z x V.par t g * subgroupExtendByZero₃ χ g := by
  refine ⟨⟨twR χ V.ρ, V.N, ?_, V.nil, fun w => ?_⟩, ⟨fun w => ?_, ?_⟩, fun t g => ?_⟩
  · obtain ⟨N, a, b⟩ := V.smooth
    obtain ⟨M, c, -, d, e⟩ := exists_normal_gal_le_gal a hL
    exact ⟨M, c, fun g u v => by simp [twistRep_apply₅, b g u (d v), h g (e v)]⟩
  · rw [twistRep_apply₅, smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]
  · exact (a.w w).imp fun c hc => by rw [e, hc, twistRep_apply₅, smul_mul_assoc]
  · obtain ⟨t, N, t1, t2, t3⟩ := a.t
    obtain ⟨M, c, -, d, d'⟩ := exists_normal_gal_le_gal t1 hL
    exact ⟨t, M, c, fun σ u v => (e ⟨σ, (hW.le x).1 u⟩).trans (by rw [h _ (d' v), one_smul, t2 σ u (d v)]), t3⟩
  · by_cases hg : g ∈ x.W
    · rw [WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl, Finset.sum_mul, subgroupExtendByZero_of_mem₂ _ hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      have st := WeilDeligneTheory.P.stable_kerInfRangePow (WeilDeligneTheory.P.rel V ⟨g, hg⟩) (WeilDeligneTheory.P.nu_ne ℂ x _)
      rw [show WeilDeligneRep₂.prim _ j g = _ from WeilDeligneTheory.P.prim_eq _ j ⟨g, hg⟩, show V.prim j g = _ from
        WeilDeligneTheory.P.prim_eq V j ⟨g, hg⟩]
      simp only [WeilDeligneTheory.P.pr, twistRep_apply₅, WeilDeligneTheory.P.L_smul, WeilDeligneTheory.P.traceOn_smul (st _)]; ring
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg, zero_mul]

lemma IsAttachedWeilDeligne.awd {l : ℕ} [Fact l.Prime] {r : G → Mat n (Ql l)} {V : WeilDeligneRep₂ x.k x.P (Ql l) n}
    (h : IsAttachedWeilDeligne x.k x.P r V) : AlgebraicWeilDeligne r V := by
  have := x.fd
  have := x.max
  obtain ⟨F, t, hF, ⟨t1, -, a, ha, t2⟩, h⟩ := h
  refine ⟨fun w => ⟨_, h (-deg x.k x.P w) _ (frob_dec hF w.2) w (by simp)⟩, t, ?_⟩
  obtain ⟨N, b, c⟩ := V.smooth
  refine ⟨N, b, fun σ u v => ?_, fun M hM => ?_⟩
  · simpa [c ⟨σ, localInertiaGroup_le_weilGroup u⟩ u v] using h 0 σ u ⟨σ, localInertiaGroup_le_weilGroup u⟩ (by simp)
  · obtain ⟨j, j0, hj⟩ := exists_pow_Gal M a
    have : ∀ j : ℕ, t (a ^ (j + 1)) = (j + 1 : ℕ) * t a := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [_root_.pow_succ, t1 _ (pow_mem ha _) _ ha, ih]; push_cast; ring
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0.ne'
    exact ⟨_, pow_mem ha _, hj, by rw [this]; exact mul_ne_zero (Nat.cast_ne_zero.2 j0.ne') t2⟩
lemma AlgebraicWeilDeligne.par_eq (hW : T.Weil) {r : G → Mat n ℂ} (hr : IsHom (Gal x.k) r) (r1 : r 1 = 1)
    {V V' : WeilDeligneRep₂ x.k x.P ℂ n} (a : AlgebraicWeilDeligne r V) (a' : AlgebraicWeilDeligne r V') : V'.par = V.par :=
  WeilDeligneTheory.P.par_ext fun j => funext fun g => by
    by_cases hg : g ∈ x.W
    · simpa using a.res hW ⟨le_rfl, one_mem _, by simp⟩ hr r1 a' j hg
    · exact (subgroupExtendByZero_of_not_mem _ hg).trans (subgroupExtendByZero_of_not_mem _ hg).symm
lemma AlgebraicWeilDeligne.congr (hW : T.Weil) {r r' : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V)
    (h : ∀ g ∈ Gal x.k, r' g = r g) : AlgebraicWeilDeligne r' V :=
  ⟨fun w => h w ((hW.le x).2 w.2).2 ▸ a.w w, let ⟨t, N, t1, t2, t3⟩ := a.t
    ⟨t, N, t1, fun σ u v => (h σ u.2).trans (t2 σ u v), t3⟩⟩
end WeilDeligneTheory
end
end

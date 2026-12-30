import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.FrobeniusElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
section
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison IntermediateField
namespace WeilDeligneTheory
variable {k : Fld} {P : Ideal Zb} [FiniteDimensional ℚ k] [hP : P.IsMaximal]

lemma exists_field_dvd_weil_degree (hq : (qq k P : Zb) ∈ P) {f : ℕ} (f0 : 0 < f) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ w ∈ WW k P, w ∈ Gal N → (f : ℤ) ∣ deg k P w := by
  have q1 := one_lt_residueCard₁₃ k P
  have h1 := Nat.one_lt_pow f0.ne' q1
  have r0 : qq k P ^ f - 1 ≠ 0 := by omega
  have : NeZero (qq k P ^ f - 1) := ⟨r0⟩
  have hr : ((qq k P ^ f - 1 : ℕ) : Zb) ∉ P := fun c => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [Nat.cast_sub h1.le, Nat.cast_pow] at c
    simpa using P.sub_mem (P.pow_mem_of_mem hq f f0) c))
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (qq k P ^ f - 1)
  obtain ⟨φ, hφ⟩ := ex_frob k P
  have h2 : ∀ j : ℕ, (φ ^ j) ζ = ζ ^ qq k P ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, frob_root hr hζ.pow_eq_one hφ, ← pow_mul,
        ← pow_succ']
  have h3 : φ ^ f ∈ Gal ℚ⟮ζ⟯ := mem_Gal_adjoin.2 (by
    rw [h2, ← Nat.sub_add_cancel h1.le, pow_succ, hζ.pow_eq_one, one_mul])
  refine ⟨ℚ⟮ζ⟯, fd_adjoin ζ, fun w hw h => ?_⟩
  have h4 : (φ ^ deg k P w)⁻¹ * w ∈ Gal ℚ⟮ζ⟯ :=
    mem_Gal_adjoin.2 (inertia_fixes_rootOfUnity₄ hr hζ.pow_eq_one (mem_inertia_of_mem_localInertiaGroup (frob_dec hφ hw)))
  have f0' : (0 : ℤ) < f := by exact_mod_cast f0
  set n := deg k P w
  obtain ⟨r, e⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n f0'.ne')
  have h5 : φ ^ r ∈ Gal ℚ⟮ζ⟯ := by
    have := mul_mem (mul_mem h (inv_mem h4)) (zpow_mem h3 (-(n / f)))
    convert this using 1
    rw [← zpow_natCast, ← e, Int.emod_def, ← zpow_natCast, ← zpow_mul]; group
  have h6 := mem_Gal_adjoin.1 h5
  rw [h2, ← pow_one ζ, ← pow_mul, one_mul, prim_pow_eq hζ r0, eq_comm, ZMod.natCast_eq_natCast_iff,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))] at h6
  have h7 : r < f := by have := Int.emod_lt_of_pos n f0'; omega
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra h0
  have := Nat.le_of_dvd (by have := Nat.one_lt_pow (n := r) (by omega) q1; omega) h6
  have := Nat.pow_lt_pow_right q1 h7
  have := Nat.one_lt_pow (n := r) (by omega) q1
  omega

lemma exists_ext (hq : (qq k P : Zb) ∈ P) {M : Type} [Group M] {φ : G} (hφ : IsFrob k P φ) {A : M}
    {f : G → M} (hf : IsHom (LocalInertiaGroup k P) f) (hA : ∀ σ ∈ LocalInertiaGroup k P, f (φ * σ * φ⁻¹) = A * f σ * A⁻¹)
    {a : ℕ} (a0 : 0 < a) (ha : A ^ a = 1) (N : Fld) [FiniteDimensional ℚ N]
    (hN : ∀ σ ∈ LocalInertiaGroup k P, σ ∈ Gal N → f σ = 1) : ∃ ρ : G → M, IsHom (AutomorphyLiftingStatement.loc k P) ρ ∧ ρ φ = A ∧
      (∀ σ ∈ LocalInertiaGroup k P, ρ σ = f σ) ∧ ∃ N' : Fld, FiniteDimensional ℚ N' ∧
        ∀ g ∈ AutomorphyLiftingStatement.loc k P, g ∈ Gal N' → ρ g = 1 := by
  have hl := frob_loc hφ
  have cj : ∀ n : ℤ, ∀ σ ∈ LocalInertiaGroup k P, f (φ ^ n * σ * (φ ^ n)⁻¹) = A ^ n * f σ * (A ^ n)⁻¹ := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro σ hσ
      rw [show φ ^ ((n : ℤ) + 1) * σ * (φ ^ ((n : ℤ) + 1))⁻¹ = φ ^ (n : ℤ) * (φ * σ * φ⁻¹) * (φ ^ (n : ℤ))⁻¹
        by group, ih _ (conj_II' hl hσ), hA σ hσ]; group
    | pred n ih =>
      intro σ hσ
      have := hA _ (conj_mem_localInertiaGroup hl hσ)
      rw [show φ * (φ⁻¹ * σ * φ) * φ⁻¹ = σ by group] at this
      rw [show φ ^ (-(n : ℤ) - 1) * σ * (φ ^ (-(n : ℤ) - 1))⁻¹ =
        φ ^ (-n : ℤ) * (φ⁻¹ * σ * φ) * (φ ^ (-n : ℤ))⁻¹ by group, ih _ (conj_mem_localInertiaGroup hl hσ), this]; group
  let r : G → M := fun w => A ^ deg k P w * f ((φ ^ deg k P w)⁻¹ * w)
  have hr : IsHom (WW k P) r := fun x hx y hy => by
    have e : (φ ^ deg k P (x * y))⁻¹ * (x * y) = φ ^ (-deg k P y) * ((φ ^ deg k P x)⁻¹ * x) *
        (φ ^ (-deg k P y))⁻¹ * ((φ ^ deg k P y)⁻¹ * y) := by rw [deg_mul hx hy]; group
    simp only [r]
    rw [e, hf _ (conj_II' (zpow_mem hl _) (frob_dec hφ hx)) _ (frob_dec hφ hy), cj _ _ (frob_dec hφ hx),
      deg_mul hx hy]; group
  obtain ⟨b, b0, hb⟩ := exists_pow_Gal N φ
  obtain ⟨N₂, _, h2⟩ := exists_field_dvd_weil_degree hq (Nat.mul_pos a0 b0)
  obtain ⟨N', _, le, hn⟩ := exists_normal (N ⊔ N₂)
  have r0 : ∀ w ∈ WW k P, w ∈ Gal N' → r w = 1 := fun w hw h => by
    obtain ⟨c, hc⟩ := h2 w hw (Gal_anti (le_sup_right.trans le) h)
    simp only [r]
    rw [hN _ (frob_dec hφ hw) (mul_mem (inv_mem (by
      rw [hc, Nat.cast_mul, mul_comm (a : ℤ), mul_assoc, zpow_mul, zpow_natCast]; exact zpow_mem hb _))
      (Gal_anti (le_sup_left.trans le) h)), hc, Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, ha]
    simp
  have : (Gal N').Normal := ⟨fun n h g => hn g n h⟩
  have key : ∀ w ∈ WW k P, ∀ w' ∈ WW k P, (w : G ⧸ Gal N') = w' → r w = r w' := fun w hw w' hw' e => by
    have := hr w hw _ (mul_mem (inv_mem hw) hw')
    rw [mul_inv_cancel_left, r0 _ (mul_mem (inv_mem hw) hw') (QuotientGroup.eq.1 e), mul_one] at this
    exact this.symm
  have : ∀ g : G, ∃ w ∈ WW k P, g ∈ AutomorphyLiftingStatement.loc k P → (w : G ⧸ Gal N') = g := fun g => by
    by_cases h : g ∈ AutomorphyLiftingStatement.loc k P
    · obtain ⟨w, a, b⟩ := exists_mem_weilGroup_inv_mul_mem_gal N' h
      exact ⟨w, a, fun _ => QuotientGroup.eq.2 b⟩
    · exact ⟨1, one_mem _, fun c => (h c).elim⟩
  choose c c1 c2 using this
  have onW : ∀ w ∈ WW k P, r (c w) = r w := fun w hw => key _ (c1 w) _ hw (c2 w (weilGroup_le_loc hw))
  have f1 := hom_one hf
  refine ⟨fun g => r (c g), fun x hx y hy => ?_, ?_, fun σ hσ => ?_, N', inferInstance, fun g hg h => ?_⟩
  · rw [← hr _ (c1 x) _ (c1 y)]
    exact key _ (c1 _) _ (mul_mem (c1 x) (c1 y)) (by
      rw [c2 _ (mul_mem hx hy), QuotientGroup.mk_mul, QuotientGroup.mk_mul, c2 _ hx, c2 _ hy])
  · simp only [onW _ (mem_weilGroup_of_isFrob hφ)]; simp [r, deg_frob hφ, f1]
  · simp only [onW _ (localInertiaGroup_le_weilGroup hσ)]; simp [r, deg_eq_zero_of_mem_localInertiaGroup hσ]
  · exact r0 _ (c1 g) ((QuotientGroup.eq_one_iff _).1 ((c2 g hg).trans ((QuotientGroup.eq_one_iff _).2 h)))

omit [FiniteDimensional ℚ k] in
lemma tame_rel {l : ℕ} [Fact l.Prime] (h : (l : Zb) ∉ P) {A : Type} [CommRing A] {θ : G → Aˣ}
    (hθ : Tame P l θ) {φ σ : G} (hd : φ ∈ Dec P) (hφ : IsFrob k P φ) (hσ : σ ∈ Ine P) :
    θ (φ * σ * φ⁻¹) = θ σ ^ qq k P := by
  obtain ⟨t, ht⟩ := exists_kummer_character₃ h
  obtain ⟨h1, h2, -, N, hN, h3⟩ := hθ
  have a : φ * σ * φ⁻¹ ∈ Ine P := by simpa using conj_Ine (inv_mem hd) hσ
  have b := pow_mem hσ (qq k P)
  have c := mul_mem (inv_mem b) a
  obtain ⟨m, hm, e⟩ := ht.ker _ c (ht.quot h a b (by
    rw [ht.conj h _ hσ, ht.pow h hσ, padicCyclotomicCharacter_frobenius₂ h hφ])) N hN
  have d := h3 _ ⟨pow_mem c m, e⟩
  rw [hom_pow h1 (hom_one h1) c] at d
  have := pow_gcd_eq_one.2 ⟨h2 _, d⟩
  rw [(Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm, pow_one] at this
  have e := h1 _ b _ c
  rwa [mul_inv_cancel_left, this, mul_one, hom_pow h1 (hom_one h1) hσ] at e

omit [FiniteDimensional ℚ k] hP in
lemma cyc_form {E : Type} [Field E] {m : ℕ} [NeZero m] {A : Mat m E} {β z : E} (hβ : β ≠ 0)
    (hz : orderOf z = m) (h : ∀ j : ℕ, A.charpoly.IsRoot (β * z ^ j)) : ∃ X : GL (Fin m) E,
      A * X.val = X.val * (β • Equiv.Perm.permMatrix E (Equiv.addRight (1 : Fin m))) := by
  let B := β⁻¹ • Matrix.toLin' A
  obtain ⟨w, v, h1, h2⟩ := ImprimitiveImage.reductionInducedFromUnramified_holds E (Fin m → E) m 1 z B (NeZero.pos m) (by simp) one_ne_zero hz
    fun j => by
      have := Module.End.hasEigenvalue_iff_mem_spectrum.2 ((Matrix.spectrum_toLin' A).symm ▸
        Matrix.mem_spectrum_iff_isRoot_charpoly.2 (h j))
      obtain ⟨y, hy⟩ := this.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := y)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, hy.2⟩
      simp only [B, LinearMap.smul_apply, hy.apply_eq_smul, smul_smul]
      rw [inv_mul_cancel_left₀ hβ, one_mul]
  rw [one_pow, map_one] at h2
  let Y : Mat m E := Matrix.of fun i j => v j.rev i
  have hY : IsUnit Y :=
    Matrix.linearIndependent_cols_iff_isUnit.1 (v.linearIndependent.comp _ Fin.rev_injective)
  refine ⟨hY.unit, ?_⟩
  rw [hY.unit_spec, Matrix.mul_smul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  obtain ⟨j, rfl⟩ := (Equiv.addRight (1 : Fin m)).surjective j
  rw [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have e : B (v (j + 1).rev) = v j.rev := by
    rw [h1, h1, ← Module.End.mul_apply, ← pow_succ', pow_eq_pow_mod _ h2, pow_eq_pow_mod j.rev.val h2]
    congr 2
    have := j.2
    rw [Fin.val_rev, Fin.val_rev, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rcases Nat.lt_or_ge (j + 1) m with c | c
    · rw [Nat.mod_eq_of_lt c]; congr 1; omega
    · rw [show j.val + 1 = m by omega, Nat.mod_self, Nat.sub_self, Nat.zero_mod,
        Nat.sub_add_cancel (by omega), Nat.mod_self]
  change (A.mulVec (v (j + 1).rev)) i = β * v j.rev i
  rw [← e]
  simp [B, mul_inv_cancel_left₀ hβ]
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
namespace WeilDeligneTheory

theorem indLift (m : ℕ) : AutomorphyLiftingStatement.IndLift m := by
  intro t _ P q k θ R φ β z hP hq hqP hD ho hθ hR hU hφ hβ hz hroot
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨R, hR, ⟨1, fun _ _ => by simp⟩, 1, fun _ _ => Subsingleton.elim _ _⟩
  have : NeZero m := ⟨hm.ne'⟩
  have ht : t.Prime := Fact.out
  have htP : (t : Zb) ∉ P := fun c => by
    rw [prime_unique hP.ne_top hq ht hqP c, ZMod.natCast_self, orderOf_zero] at ho
    omega
  have e1 : AutomorphyLiftingStatement.loc k P = AutomorphyLiftingStatement.loc ⊥ P := by
    rw [AutomorphyLiftingStatement.loc, AutomorphyLiftingStatement.loc, inf_eq_left.2 hD, inf_eq_left.2 fun g _ => Gal_bot g]
  have e2 : ∀ g, g ∈ LocalInertiaGroup ⊥ P ↔ g ∈ Ine P := fun g => ⟨fun h => h.1, fun h => ⟨h, Gal_bot g⟩⟩
  have e3 : qq ⊥ P = q := card_bot hq hP hqP
  rw [e1] at hR ⊢
  have hl := frob_loc hφ
  choose ψ hψ using fun g => root_unit (x := (θ g : Ql t)) ht.ne_zero
    (by rw [← Units.val_pow_eq_pow_val, hθ.2.1, Units.val_one])
  have inj : ∀ {a b : (Ol t)ˣ}, ((a : Ol t) : Ql t) = ((b : Ol t) : Ql t) → a = b :=
    fun e => Units.ext (Subtype.ext e)
  have ψt : ∀ g, ψ g ^ t = 1 := fun g => inj (by
    simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hψ]
    rw [← Units.val_pow_eq_pow_val, hθ.2.1]; rfl)
  have ψm : ∀ a ∈ Ine P, ∀ b ∈ Ine P, ψ (a * b) = ψ a * ψ b := fun a ha b hb => inj (by
    simp [hψ, hθ.1 a ha b hb])
  have ψq : ∀ σ ∈ Ine P, ψ (φ * σ * φ⁻¹) = ψ σ ^ q := fun σ hσ => inj (by
    simp [hψ, tame_rel htP hθ (loc_Dec hl) hφ hσ, e3])
  have per : ∀ g (j : ℕ), ψ g ^ q ^ (j % m) = ψ g ^ q ^ j := fun g j => by
    rw [pow_eq_pow_mod _ (ψt g), pow_eq_pow_mod (q ^ j) (ψt g)]
    congr 1
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, ← ho, pow_mod_orderOf]
  obtain ⟨ω, hω⟩ := TensorProductLifting.teich t
  obtain ⟨n, hn, hn'⟩ := GaloisComparison.fin_order_kl (Units.mk0 β hβ)
  have n0 : n ≠ 0 := by rintro rfl; exact ht.one_lt.ne' (by simpa using hn)
  let τ : Equiv.Perm (Fin m) := Equiv.addRight 1
  let γ : Ol t := ω (Units.mk0 β hβ)
  let C₀ : Mat m (Ol t) := γ • τ.permMatrix (Ol t)
  have a0 : n * orderOf τ⁻¹ ≠ 0 := mul_ne_zero n0 (orderOf_pos _).ne'
  have hC : C₀ ^ (n * orderOf τ⁻¹) = 1 := by
    have h1 : γ ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, hn', map_one]; rfl
    have h2 : τ.permMatrix (Ol t) = Matrix.permMatrixHom τ⁻¹ := rfl
    rw [smul_pow, pow_mul, h1, one_pow, one_smul, h2, mul_comm, pow_mul, ← map_pow, pow_orderOf_eq_one,
      map_one, one_pow]
  let C : GL (Fin m) (Ol t) := Units.ofPowEqOne C₀ _ hC a0
  let f : Rep m (Ol t) := TensorProductLifting.dg fun j g => ψ g ^ q ^ j.val
  have hf : ∀ g, (f g).val = Matrix.diagonal fun j => ((ψ g ^ q ^ j.val : (Ol t)ˣ) : Ol t) := fun _ => rfl
  obtain ⟨N, _, hN⟩ := hθ.2.2.2
  obtain ⟨ρ, h1, h2, h3, N', _, h4⟩ := exists_ext (e3 ▸ hqP) hφ (A := C) (f := f)
    (fun a ha b hb => Units.ext (by
      rw [Units.val_mul, hf, hf, hf, Matrix.diagonal_mul_diagonal, ψm a ha.1 b hb.1]
      simp only [mul_pow, Units.val_mul]))
    (fun σ hσ => by
      rw [eq_mul_inv_iff_mul_eq]
      refine Units.ext ?_
      change (f _).val * C₀ = C₀ * (f _).val
      rw [hf, hf, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
      by_cases c : j = i + 1
      · rw [c, ψq σ hσ.1, ← pow_mul, ← pow_succ', Fin.val_add, Fin.val_one', Nat.add_mod_mod, per]
      · simp [τ, PEquiv.toMatrix_apply, Ne.symm c])
    (Nat.pos_of_ne_zero a0) (Units.ext hC) N fun σ hσ h => Units.ext (by
      rw [hf, show ψ σ = 1 from inj (by rw [hψ, hN σ ⟨hσ.1, h⟩]; rfl)]; simp)
  refine ⟨ρ, ⟨h1, cont_of_lc N' fun a ha b hb e => ?_⟩, ?_, 1, fun g hg => ?_⟩
  · have := h1 a ha _ (mul_mem (inv_mem ha) hb)
    rw [mul_inv_cancel_left, h4 _ (mul_mem (inv_mem ha) hb) e, mul_one] at this
    simp only [gen, this]
  · obtain ⟨X, hX⟩ := cyc_form hβ hz hroot
    obtain ⟨N₁, _, -, -, h5⟩ := exists_normal_field_matrixNorm_sub_one_lt (gen_one hR.1) hR.2 one_pos ⊥
    have rh : ∀ {r : Rep m (Ol t)}, IsHom (AutomorphyLiftingStatement.loc ⊥ P) r → IsHom (AutomorphyLiftingStatement.loc ⊥ P) (red r) :=
      fun h a ha b hb => by simp only [red, h a ha b hb, map_mul]
    have r1 := rh h1
    have r2 := rh hR.1
    have x1 : red R φ = X * red ρ φ * X⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      refine Units.ext (hX.trans ?_)
      rw [Units.val_mul]
      congr 1
      ext i j
      rw [red, h2]
      change _ = IsLocalRing.residue (Ol t) (C₀ i j)
      simp only [C₀, γ, Matrix.smul_apply, smul_eq_mul, map_mul, hω, Units.val_mk0, PEquiv.toMatrix_apply]
      split_ifs <;> simp
    refine ⟨X, fun g hg => ?_⟩
    have := nf ⊥
    obtain ⟨j, i, hi, s, hs, rfl⟩ := CharactersWithLocalConditions.cyc (N' ⊔ N₁) bot_le hφ hg.2 hg.1
    have i1 : i ∈ AutomorphyLiftingStatement.loc ⊥ P := localInertiaGroup_le_loc hi
    have j1 := pow_mem hl j
    have s1 : s ∈ AutomorphyLiftingStatement.loc ⊥ P := by
      have := mul_mem (inv_mem (mul_mem j1 i1)) hg
      rwa [inv_mul_cancel_left] at this
    have y1 : red ρ i = 1 := Units.ext (by
      rw [red, h3 i hi]
      change (f i).val.map (IsLocalRing.residue (Ol t)) = 1
      have : IsLocalRing.residue (Ol t) (ψ i) = 1 := by
        have := congrArg (fun u : (Ol t)ˣ => IsLocalRing.residue (Ol t) u) (ψt i)
        simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] at this
        exact frobenius_inj (kl t) t (by simpa [frobenius_def] using this)
      rw [hf, Matrix.diagonal_map (map_zero _)]; simp [this])
    have y2 : red R s = 1 := Units.ext (Matrix.ext fun a b => by
      have := res_zero (x := ((R s).val - 1) a b)
        (lt_of_le_of_lt (le_of_eq_of_le ?_ (norm_entry_le_matrixNorm₃ _ a b)) (h5 s s1 (Gal_sup_le_right hs)))
      · rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
        refine this.trans ?_
        by_cases c : a = b <;> simp [Matrix.one_apply, c]
      · by_cases c : a = b <;> simp [c, gen])
    rw [r1 _ (mul_mem j1 i1) _ s1, r1 _ j1 _ i1, r2 _ (mul_mem j1 i1) _ s1, r2 _ j1 _ i1, y1, y2,
      hU i ⟨hi.1, hD (Ine_le_Dec P hi.1)⟩, show red ρ s = 1 by
        rw [red, h4 s s1 (Gal_sup_le_left hs), map_one],
      hom_pow r1 (hom_one r1) hl, hom_pow r2 (hom_one r2) hl, x1]
    simp
  · rw [one_mul, inv_one, mul_one, gen, h3 g ((e2 g).2 hg.1)]
    change (f g).val.map (algebraMap (Ol t) (Ql t)) = _
    rw [hf, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    simp only [Units.val_pow_eq_pow_val, map_pow, ← hψ]; rfl
end WeilDeligneTheory
end

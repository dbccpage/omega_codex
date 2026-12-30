import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.NormCriterion

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem lp_dual {Q : Type} [CommGroup Q] [Finite Q] (h : ∀ x : Q, x ^ p = 1) (B : Q → Q → ZMod p) (l : ∀ x y z, B (x * y) z = B x z + B y z) (r : ∀ x y z, B z (x * y) = B z x + B z y)
    (n : ∀ x, (∀ y, B x y = 0) → x = 1) (S : Subgroup Q) {β} (b : β ∉ S) : ∃ γ, (∀ s ∈ S, B γ s = 0) ∧ B γ β ≠ 0 := by
  obtain ⟨V, _, _, _, ⟨ε⟩⟩ := l1_mod Q h
  let L : V →+ Module.Dual (ZMod p) V := .mk' (fun x => (AddMonoidHom.mk' (fun y : V => B (ε.symm (ofAdd x)) (ε.symm (ofAdd y))) fun _ _ => by rw [ofAdd_add, map_mul, r]).toZModLinearMap p)
    fun _ _ => LinearMap.ext fun _ => (congrArg (B · _) (map_mul ε.symm _ _)).trans (l _ _ _)
  have La : ∀ x y, L x (ε y).toAdd = B (ε.symm (ofAdd x)) y := fun x y => congrArg _ (ε.symm_apply_apply y)
  have sj := (Finite.injective_iff_surjective_of_equiv (f := L) (Module.finBasis (ZMod p) V).toDualEquiv.toEquiv).1
    ((injective_iff_map_eq_zero L).2 fun x o => ε.symm.map_eq_one_iff.1 (n _ fun y => (La x y).symm.trans (LinearMap.congr_fun o _)))
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := AddSubgroup.toZModSubmodule p (S.comap ε.symm.toMonoidHom).toAddSubgroup') (x := (ε β).toAdd)
    (fun o => b (ε.symm_apply_apply β ▸ o)) inferInstance
  obtain ⟨γ, rfl⟩ := sj f
  exact ⟨_, fun s o => (La γ s).symm.trans (f2.le (Submodule.mem_map_of_mem (show ε.symm (ε s) ∈ S from (ε.symm_apply_apply s).symm ▸ o))), La γ β ▸ f1⟩
theorem exists_eq_pow_of_ker_le {G : Type} [Group G] {α γ : G →* Multiplicative (ZMod p)} (h : ∀ x ∈ α.ker, γ x = 1) : ∃ k : ℕ, γ = α ^ k := by
  by_cases o : ∃ x, α x ≠ 1
  · obtain ⟨x, o⟩ := o
    obtain ⟨k, e⟩ := (bijective_pow_fin_of_ne_one o).2 (γ x)
    refine ⟨k, MonoidHom.ext fun g => ?_⟩
    obtain ⟨j, f⟩ := (bijective_pow_fin_of_ne_one o).2 (α g)
    have := h (g * (x ^ j.1)⁻¹) (by simp [← f])
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at this
    rw [this, MonoidHom.pow_apply, ← e, ← f, pow_right_comm]
  · exact ⟨0, MonoidHom.ext fun g => by simpa using h g (not_not.1 (not_exists.1 o g))⟩
theorem transfer_mul₂ {G A : Type} [Group G] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] (φ ψ : H →* A) : (φ * ψ).transfer = φ.transfer * ψ.transfer := by
  have := Fintype.ofFinite (G ⧸ H)
  ext g
  rw [MonoidHom.mul_apply, cl_t0 _ _ Quotient.out_eq', cl_t0 _ _ Quotient.out_eq', cl_t0 _ _ Quotient.out_eq', ← Finset.prod_mul_distrib]; rfl
theorem lp_grp {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (fin : (ContinuousCharactersModN p D).Finite) {B : _ → _ → ZMod p}
    (l : ∀ α ∈ ContinuousCharactersModN p D, ∀ α' ∈ ContinuousCharactersModN p D, ∀ β ∈ ContinuousCharactersModN p D, B (α * α') β = B α β + B α' β) (r : ∀ α ∈ ContinuousCharactersModN p D, ∀ α' ∈ ContinuousCharactersModN p D, ∀ β ∈ ContinuousCharactersModN p D, B β (α * α') = B β α + B β α')
    (nd : ∀ α ∈ ContinuousCharactersModN p D, (∀ β ∈ ContinuousCharactersModN p D, B α β = 0) → α = 1) (key : ∀ α ∈ ContinuousCharactersModN p D, ∀ γ ∈ ContinuousCharactersModN p D, (∀ φ ∈ ContinuousCharactersModN p (MonoidHom.ker α), B γ φ.transfer = 0) ↔ ∀ x ∈ α.ker, γ x = 1) : lpQ B := by
  refine fun α o => ⟨fun h => by_contra fun j => h (nd α o fun β i => by_contra fun t => j ⟨β, i, t⟩), fun β i => ⟨⟨fun h => ?_, ?_⟩, fun α' o' => ⟨l α o α' o' β i, r α o α' o' β i⟩⟩⟩
  · have : Finite (continuousCharacterSubgroup p D) := fin
    by_contra j
    let T : continuousCharacterSubgroup p α.ker →* continuousCharacterSubgroup p D := .mk' (fun φ => ⟨φ.1.transfer, transfer_mem_continuousCharactersModN _ o φ.2⟩) fun _ _ => Subtype.ext (transfer_mul₂ _ _)
    obtain ⟨γ, g1, g2⟩ := lp_dual (Q := continuousCharacterSubgroup p D) (fun x => Subtype.ext (l1_exp _)) (B · ·) (fun x y z => l _ x.2 _ y.2 _ z.2) (fun x y z => r _ x.2 _ y.2 _ z.2)
      (fun x t => Subtype.ext (nd _ x.2 fun y u => t ⟨y, u⟩)) T.range (β := ⟨β, i⟩) fun ⟨φ, t⟩ => j ⟨φ, φ.2, congrArg Subtype.val t⟩
    obtain ⟨k, t⟩ := exists_eq_pow_of_ker_le ((key α o γ γ.2).1 fun φ u => g1 _ ⟨⟨φ, u⟩, rfl⟩)
    refine g2 (t ▸ ?_)
    clear t
    induction k with
    | zero => simpa using l α o 1 (continuousCharacterSubgroup p _).one_mem β i
    | succ k ih => rw [pow_succ, l _ ((continuousCharacterSubgroup p _).pow_mem o k) α o β i, ih, h, add_zero]
  · rintro ⟨φ, j, rfl⟩
    exact (key α o α o).2 (fun _ => id) φ j
theorem exists_continuous_surjective_conj_hom {K F N : Type} [Field K] [Field F] [Field N] [Algebra K N] [Algebra F N] [Algebra.IsAlgebraic F N] (σ : N ≃ₐ[K] N) (τ : F ≃+* F) (h1 : ∀ x, σ (algebraMap F N x) = algebraMap F N (τ x)) :
    ∃ c : (N ≃ₐ[F] N) →* (N ≃ₐ[F] N), Continuous c ∧ Function.Surjective c ∧ ∀ g z, c g (σ z) = σ (g z) := by
  let c : (N ≃ₐ[F] N) →* (N ≃ₐ[F] N) := .mk' (fun g => { σ.toRingEquiv.symm.trans (g.toRingEquiv.trans σ.toRingEquiv) with
    commutes' := τ.surjective.forall.2 fun x => by simp [← h1] }) fun _ _ => by ext; simp
  exact ⟨c, continuous_algEquiv_of_eventually_eq₂ c fun t z => (eventually_algEquiv_apply_eq₃ t (σ.symm z)).mono fun u v => congrArg σ v,
    fun x => ⟨{ σ.toRingEquiv.trans (x.toRingEquiv.trans σ.toRingEquiv.symm) with commutes' := fun y => by simp [h1, σ.symm_apply_eq] }, by ext; simp [c]⟩,
    fun g z => congrArg (fun y => σ (g y)) (σ.symm_apply_apply z)⟩
variable (lk : LocalPowersAndCharacters) (rm : ReciprocityAllExponents) (lj : LocalCompatibilityAllPowers) (lr : LR) (le : ExtensionAndNorm) {m : ℕ} {F N : Type} [Field F] [NumberField F] [Field N] [Algebra F N] [IsAlgClosure F N]
  (p2 : p ≠ 2) (pm : p ∣ m) (m0 : m ≠ 0) {ζ : F} (hz : IsPrimitiveRoot ζ p) {w : Ideal (𝓞 N)} (pw : IsPlaceOver₃ m w)
include lk rm lj lr p2 pm m0 hz pw
theorem lp_sym : ∃ (n : ℕ) (Ψ : _ → (N ≃ₐ[F] N) →* Multiplicative (ZMod p)) (d : _ → _) (R : _ → 𝓞 N → Multiplicative (ZMod p)), p ∣ n ∧ n ≠ 0 ∧ IsPlaceOver₃ n w ∧ (ContinuousCharactersModN p (stabilizer (N ≃ₐ[F] N) w)).Finite ∧
    ∀ α ∈ ContinuousCharactersModN p (stabilizer (N ≃ₐ[F] N) w), Ψ α ∈ ContinuousCharactersModN p _ ∧ (∀ g, α g = Ψ α g) ∧ Fd n (Ψ α) (d α) ∧ ((∀ a ∈ NonzeroDecompositionFixedIntegers F w, R α a = 1) → α = 1) ∧
      ∀ a ∈ NonzeroDecompositionFixedIntegers F w, Lo n (d α) w a (R α a) ∧ ∀ b ∈ NonzeroDecompositionFixedIntegers F w, R α (a * b) = R α a * R α b := by
  obtain ⟨e, he, -⟩ := lp_e (N := N) hz
  obtain ⟨-, l2, l3⟩ := lk p m F N p2 pm m0 ⟨_, hz⟩ w pw _ rfl
  have fin := Set.finite_of_encard_eq_coe (l2.trans (by norm_cast))
  choose! Ψ p1 p3 using l3
  choose! n n0 n1 using fun α o => lp_ram he (p1 α o)
  have M0 : m * ∏ α ∈ fin.toFinset, n α ≠ 0 := mul_ne_zero m0 (Finset.prod_ne_zero_iff.2 fun α o => n0 α (fin.mem_toFinset.1 o))
  have pw' : IsPlaceOver₃ (m * ∏ α ∈ fin.toFinset, n α) w := ⟨pw.1, by rw [Nat.cast_mul]; exact w.mul_mem_right _ pw.2⟩
  choose! d hd using fun α o => n1 α o _ ((Finset.dvd_prod_of_mem n (fin.mem_toFinset.2 o)).mul_left m)
  choose! R r1 r2 using fun α o => (lp_s0 rm lj lr p2 (pm.mul_right _) M0 ⟨_, hz⟩ pw' (p1 α o) (hd α o)).2
  exact ⟨_, Ψ, d, R, pm.mul_right _, M0, pw', fin, fun α o => ⟨p1 α o, p3 α o, hd α o, fun h => MonoidHom.ext fun g => (p3 α o g).trans ((r1 α o).1 h g.2),
    fun a i => ⟨((r2 α o a i).1 _).2 rfl, (r2 α o a i).2⟩⟩⟩
include le
theorem lp_loc : ∃ B, lpQ (p := p) (H := stabilizer (N ≃ₐ[F] N) w) B ∧ ∀ (K : Type) [Field K] [Algebra K N] (σ : N ≃ₐ[K] N) (τ : F ≃+* F) (k : ℕ), (∀ x, σ (algebraMap F N x) = algebraMap F N (τ x)) →
    σ • w = w → σ (algebraMap F N ζ) = algebraMap F N ζ ^ k → ∀ α ∈ ContinuousCharactersModN p _, ∀ β ∈ ContinuousCharactersModN p _, ∀ α' ∈ ContinuousCharactersModN p _, ∀ β' ∈ ContinuousCharactersModN p _,
      (∀ u u' : stabilizer (N ≃ₐ[F] N) w, (∀ z, u.1 (σ z) = σ (u'.1 z)) → α' u = α u' ∧ β' u = β u') → k * B α' β' = B α β := by
  obtain ⟨e, he, ev⟩ := lp_e (N := N) hz
  obtain ⟨n, Ψ, d, R, pn, n0, pw, fin, H⟩ := lp_sym lk rm lj lr p2 pm m0 hz pw
  have cD : CompactSpace (stabilizer (N ≃ₐ[F] N) w) := isCompact_iff_compactSpace.1 (isClosed_stabilizer_ideal F N w).isCompact
  choose! b b0 hb using fun β (o : β ∈ ContinuousCharactersModN p (stabilizer (N ≃ₐ[F] N) w)) => lp_k2 he (Subgroup.subtype _) .subtypeVal o
  have ep : ∀ t, e t ^ p = 1 := fun t => by rw [← map_pow, multiplicative_zmod_pow_self, map_one]
  have hn : ∀ {c : 𝓞 N} {β : stabilizer (N ≃ₐ[F] N) w →* _}, c ≠ 0 → (∀ x, x.1 • c = e (β x) * c) → c ^ p ∈ NonzeroDecompositionFixedIntegers F w := fun o h =>
    ⟨pow_ne_zero _ o, fun g i => by rw [smul_pow', h ⟨g, i⟩, mul_pow, ep, one_mul]⟩
  have hm : ∀ {a}, a ∈ NonzeroDecompositionFixedIntegers F w → ∀ j, a ^ j ∈ NonzeroDecompositionFixedIntegers F w := fun i j => ⟨pow_ne_zero _ i.1, fun g o => by rw [smul_pow', i.2 g o]⟩
  have rp : ∀ α ∈ ContinuousCharactersModN p _, ∀ a ∈ NonzeroDecompositionFixedIntegers F w, ∀ j, R α (a ^ j) = R α a ^ j := fun α o a i j => by
    induction j with
    | zero => simpa using ((H α o).2.2.2.2 _ (hm i 0)).2 _ (hm i 0)
    | succ j ih => rw [pow_succ, ((H α o).2.2.2.2 _ (hm i j)).2 _ i, ih, pow_succ]
  have sp : ∀ α ∈ ContinuousCharactersModN p _, ∀ {c c' : 𝓞 N} {β : stabilizer (N ≃ₐ[F] N) w →* _}, c ≠ 0 → c' ≠ 0 → (∀ x, x.1 • c = e (β x) * c) → (∀ x, x.1 • c' = e (β x) * c') → R α (c ^ p) = R α (c' ^ p) :=
    fun α o c c' β c0 c1 h h' => by
      have := rp α o (c * c' ^ (p - 1)) ⟨mul_ne_zero c0 (pow_ne_zero _ c1), fun g i => by
        rw [smul_mul', smul_pow', h ⟨g, i⟩, h' ⟨g, i⟩, mul_pow, mul_mul_mul_comm, mul_pow_sub_one hp.out.ne_zero, ep, one_mul]⟩ p
      rw [multiplicative_zmod_pow_self, mul_pow, pow_right_comm, ((H α o).2.2.2.2 _ (hn c0 h)).2 _ (hm (hn c1 h') _), rp α o _ (hn c1 h')] at this
      exact mul_right_cancel (this.trans (by rw [mul_pow_sub_one hp.out.ne_zero, multiplicative_zmod_pow_self]))
  let B := fun α β => (R α (b β ^ p)).toAdd
  have cm := fun {x y} => (continuousCharacterSubgroup p (stabilizer (N ≃ₐ[F] N) w)).mul_mem (x := x) (y := y)
  have l : ∀ α ∈ ContinuousCharactersModN p _, ∀ α' ∈ ContinuousCharactersModN p _, ∀ β ∈ ContinuousCharactersModN p _, B (α * α') β = B α β + B α' β := fun α o α' o' β i => congrArg toAdd <|
    have j := hn (b0 β i) (hb β i)
    lp_c2 rm lj lr p2 pn n0 ⟨_, hz⟩ pw (H _ (cm o o')).1 ((continuousCharacterSubgroup p _).mul_mem (H α o).1 (H α' o').1) (H _ (cm o o')).2.2.1 (d' := d α * d α')
      (fun g q x y j => congrArg₂ (· * ·) ((H α o).2.2.1 g q x y j) ((H α' o').2.2.1 g q x y j))
      (fun g x => ((H _ (cm o o')).2.1 ⟨g, x⟩).symm.trans (congrArg₂ (· * ·) ((H α o).2.1 ⟨g, x⟩) ((H α' o').2.1 ⟨g, x⟩))) j
      ((H _ (cm o o')).2.2.2.2 _ j).1 (lp_lm ((H α o).2.2.2.2 _ j).1 ((H α' o').2.2.2.2 _ j).1)
  have r : ∀ α ∈ ContinuousCharactersModN p _, ∀ α' ∈ ContinuousCharactersModN p _, ∀ β ∈ ContinuousCharactersModN p _, B β (α * α') = B β α + B β α' := fun α o α' o' β i => congrArg toAdd <| by
    rw [sp β i (b0 _ (cm o o')) (mul_ne_zero (b0 α o) (b0 α' o')) (hb _ (cm o o')) fun x => by
      rw [smul_mul', MonoidHom.mul_apply, map_mul, mul_mul_mul_comm]; exact congrArg₂ _ (hb α o x) (hb α' o' x), mul_pow]
    exact ((H β i).2.2.2.2 _ (hn (b0 α o) (hb α o))).2 _ (hn (b0 α' o') (hb α' o'))
  have nd : ∀ α ∈ ContinuousCharactersModN p _, (∀ β ∈ ContinuousCharactersModN p _, B α β = 0) → α = 1 := fun α o h => (H α o).2.2.2.1 fun a i => by
    obtain ⟨c, rfl, β, j, t⟩ := lp_k1 he (stabilizer (N ≃ₐ[F] N) w).subtype continuous_subtype_val i.1 fun x => i.2 x x.2
    exact (sp α o (ne_zero_pow hp.out.ne_zero i.1) (b0 β j) t (hb β j)).trans (h β j)
  have key : ∀ α ∈ ContinuousCharactersModN p _, ∀ γ ∈ ContinuousCharactersModN p _, (∀ φ ∈ ContinuousCharactersModN p (MonoidHom.ker α), B γ φ.transfer = 0) ↔ ∀ x ∈ α.ker, γ x = 1 := fun α o γ i => by
    have := Fintype.ofFinite (_ ⧸ α.ker)
    have t : ∀ φ ∈ ContinuousCharactersModN p α.ker, ∀ c : 𝓞 N, c ≠ 0 → (∀ x : α.ker, x.1 • c = e (φ x) * c) → (B γ φ.transfer = 0 ↔ R γ (∏ q : _ ⧸ α.ker, q.out • c ^ p) = 1) := fun φ j c c0 h => by
      have j' := transfer_mem_continuousCharactersModN φ o j
      simp only [smul_pow', Finset.prod_pow]
      rw [← sp γ i (b0 _ j') (Finset.prod_ne_zero_iff.2 fun q _ => (smul_ne_zero_iff_ne _).2 c0) (hb _ j') (smul_prod_out_smul_eq_transfer_mul e (fun g => he.2.2 g.1) φ h)]
      rfl
    simp only [(H γ i).2.1]
    rw [← norm_eq_one_iff_character_trivial rm lj lr p2 pn n0 ⟨_, hz⟩ pw le (H γ i).1 (H γ i).2.2.1 (H α o).1 (fun g => ((H α o).2.1 g).congr_left) (R γ) fun a j => ((H γ i).2.2.2.2 a j).1]
    refine ⟨fun h a a0 j => ?_, fun h φ j => ?_⟩
    · obtain ⟨c, rfl, φ, s, u⟩ := lp_k1 he ((Subgroup.subtype _).comp α.ker.subtype) (continuous_subtype_val.comp continuous_subtype_val) a0 j
      exact (t φ s c (ne_zero_pow hp.out.ne_zero a0) u).1 (h φ s)
    · obtain ⟨c, c0, u⟩ := lp_k2 he ((Subgroup.subtype _).comp α.ker.subtype) (Topology.IsEmbedding.subtypeVal.comp .subtypeVal) j
      exact (t φ j c c0 u).2 (h _ (pow_ne_zero _ c0) fun x => by rw [smul_pow', show x.1 • c = _ from u x, mul_pow, ep, one_mul])
  refine ⟨B, lp_grp fin l r nd key, fun K _ _ σ τ k h1 s h3 α o β i α' o' β' i' h => ?_⟩
  obtain ⟨c, cc, cs, ca⟩ := exists_continuous_surjective_conj_hom σ τ h1
  have h2 : ∀ g (z : 𝓞 N), c g • σ • z = σ • g • z := fun g z => RingOfIntegers.ext (ca g z)
  have h1' : ∀ x, σ • algebraMap _ (𝓞 N) x = algebraMap _ _ (RingOfIntegers.mapRingEquiv τ x) := fun x => RingOfIntegers.ext (h1 x)
  have sb : ∀ x : stabilizer (N ≃ₐ[F] N) w, x.1 • σ • b β = e ((β' ^ k) x) * σ • b β := fun ⟨x, u⟩ => by
    obtain ⟨x, rfl⟩ := cs x
    have v : x • w = w := MulAction.injective σ ((lp_ci σ c h2 x w).symm.trans (by rw [s]; exact Eq.trans u s.symm))
    rw [h2, show x • b β = _ from hb β i ⟨x, v⟩, smul_mul', MonoidHom.pow_apply, (h _ ⟨x, v⟩ (ca x)).2, map_pow]
    exact congrArg (· * _) (RingOfIntegers.ext (show σ (e _) = (e _ : N) ^ k by rw [ev, map_pow, h3, pow_right_comm]))
  have s0 := (smul_ne_zero_iff_ne σ).2 (b0 β i)
  have j := hn (b0 β i) (hb β i)
  have := lp_c2 rm lj lr p2 pn n0 ⟨_, hz⟩ pw (IsOpen.preimage cc (H α' o').1) (H α o).1 (frobenius_values_comp_map σ _ h1' c h2 (H α' o').2.2.1) (H α o).2.2.1
    (fun g x => ((H α' o').2.1 ⟨c g, show c g • w = w by rw [← s, lp_ci σ c h2, x]⟩).symm.trans ((h _ ⟨g, x⟩ (ca g)).1.trans ((H α o).2.1 _))) j
    (local_value_map_of_smul σ _ h1' c h2 s (smul_pow' σ (b β) p ▸ ((H α' o').2.2.2.2 _ (hn s0 sb)).1)) ((H α o).2.2.2.2 _ j).1
  rw [smul_pow', sp α' o' s0 (pow_ne_zero k (b0 β' i')) sb fun x => by rw [smul_pow', show x.1 • b β' = _ from hb β' i' x, mul_pow, MonoidHom.pow_apply, map_pow], pow_right_comm,
    rp α' o' _ (hn (b0 β' i') (hb β' i'))] at this
  rw [← nsmul_eq_mul]
  exact congrArg toAdd this
end ProPGrothendieck.RestrictedRamification.B

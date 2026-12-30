import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.ChartAnnihilator
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]
variable {J : Type} [Fintype J] {S₀ : Finset (Pl K)} {A₀ U U' : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {χ χ₀ : Chars K N Λ} {w : J ↪ Pl K}

theorem null_of_dvd {c : Chr K N Λ} {T T' : MvPolynomial (Pl K × Fin N) Λ} {k : ℕ} (h : Null (c.op Λ T) k) (d : T ∣ T') : Null (c.op Λ T') k := by
  obtain ⟨x, rfl⟩ := d
  rw [Chr.op_eq] at h ⊢
  rw [map_mul]
  exact h.comp_left _

theorem card_Dia_eq_prod_relIndex_pow : Nat.card (DiamondGroup₄ N S A U) = ∏ v ∈ S, (A v).relIndex (U v) ^ N := by
  rw [Nat.card_pi, Fintype.prod_prod_type, ← S.prod_coe_sort]
  simp only [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  exact Finset.prod_congr rfl fun v _ => Fin.prod_const N ((A v).relIndex (U v))

theorem exists_lattice {ϖ : ∀ v : Pl K, (Fv K v)ˣ} (hϖ : ∀ v, Loc.IsUniformizer (ϖ v)) (hA : ∀ v ∈ S, A v ≤ Loc.units (Fv K v))
    (hU : ∀ v, U v ⊔ U' v = Loc.units (Fv K v)) : ∃ l : Multiplicative (S × Fin N → ℤ) →* TorusQuotient₂ N S A, Injective (l.coprod (incl N S A U)) ∧
      (∀ z, ∃ n x y, z = l n * incl N S A U x * incl N S A U' y) ∧ ∀ a, ∃ n, l n = frob A ϖ a := by
  refine ⟨.mk' (fun n a => QuotientGroup.mk (ϖ a.1 ^ n.toAdd a)) fun _ _ => funext fun a => congrArg QuotientGroup.mk (zpow_add (ϖ a.1) _ _),
    (injective_iff_map_eq_one _).2 fun x h => ?_, fun z => ?_, fun a => ⟨.ofAdd fun b => if b = a then 1 else 0, funext fun b => ?_⟩⟩
  · have (a : S × Fin N) := zpow_mul_eq_one (hϖ a.1) (hA _ a.1.2) (le_sup_left.trans (hU a.1).le) (x.1.toAdd a) (x.2 a) (congrFun h a)
    exact Prod.ext (Multiplicative.toAdd.injective (funext fun a => (this a).1)) (funext fun a => (this a).2)
  · choose n x y e using fun a : S × Fin N => exists_decomp (hϖ a.1) (hU a.1) (z a)
    exact ⟨.ofAdd n, x, y, funext e⟩
  · simp only [MonoidHom.mk'_apply, toAdd_ofAdd, frob]
    split_ifs <;> simp

theorem exists_psi {Λ' : Type} [CommRing Λ'] (π : Λ →+* Λ') {χ' : Chars K N Λ'} (h : ∀ v ∈ S, ∀ i, ∀ u ∈ A v, χ' v i u = π (χ v i u)) :
    ∃ ψ : TorusQuotient₂ N S A →* Λ', (∀ t, psi S χ' t = ψ (tq S A t) * π (psi S χ t)) ∧
      (∀ ϖ a, ψ (frob A ϖ a) = χ' a.1 a.2 (ϖ a.1) * π (χ a.1 a.2 (ϖ a.1)⁻¹)) ∧
      ∀ t, ψ (tq S A t) = ∏ a : S × Fin N, χ' a.1 a.2 (t a.1 a.2) * π (χ a.1 a.2 (t a.1 a.2)⁻¹) := by
  have (a : S × Fin N) : ∃ l : (Fv K a.1)ˣ ⧸ A a.1 →* Λ', ∀ u, l (QuotientGroup.mk u) = χ' a.1 a.2 u * π (χ a.1 a.2 u⁻¹) :=
    ⟨QuotientGroup.lift _ (χ' a.1 a.2 * π.toMonoidHom.comp ((χ a.1 a.2).comp invMonoidHom)) fun u m => by
      simp [h _ a.1.2 _ u m, ← map_mul], fun _ => rfl⟩
  choose l hl using this
  obtain ⟨ψ, hψ⟩ : ∃ ψ : TorusQuotient₂ N S A →* Λ', ∀ x, ψ x = ∏ a, l a (x a) :=
    ⟨⟨⟨fun x => ∏ a, l a (x a), by simp⟩, fun _ _ => by simp [Finset.prod_mul_distrib]⟩, fun _ => rfl⟩
  refine ⟨ψ, fun t => ?_, fun ϖ a => ?_, fun t => by simp only [hψ, torusQuotient_apply, hl]⟩
  · simp only [hψ, torusQuotient_apply, hl, psi, MonoidHom.coe_mk, OneHom.coe_mk, ← S.prod_coe_sort, map_prod, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · rw [hψ, Fintype.prod_eq_single a fun b n => by rw [frob, if_neg n, map_one], frob, if_pos rfl, hl]

variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] [Finite Λ] [IsLocalRing Λ]

set_option maxHeartbeats 800000 in
theorem SchwartzModule₂.specialise (X : SchwartzModule₂ S A χ B V) {ϖ : ∀ v : Pl K, (Fv K v)ˣ} (hϖ : ∀ v, Loc.IsUniformizer (ϖ v))
    (op : ∀ v ∈ S, IsOpen (A v : Set (Fv K v)ˣ)) (le : ∀ v ∈ S, A v ≤ Loc.units (Fv K v)) (hU : ∀ v, U v ⊔ U' v = Loc.units (Fv K v))
    [Fintype (DiamondGroup₄ N S A U)] [Fintype (DiamondGroup₄ N S A U')] {I : Ideal Λ} (hI : I ≠ ⊤) {e : ∀ v, (U v).map (QuotientGroup.mk' (A v)) →* Polynomial Λ}
    (he : ∀ v u, e v u - 1 ∈ I.map Polynomial.C) {Λ' : Type} [CommRing Λ'] (π : Λ →+* Λ') {χ' : Chars K N Λ'}
    (h : ∀ v ∈ S, ∀ i, ∀ u ∈ A v, χ' v i u = π (χ v i u))
    (h' : ∀ v ∈ S, ∀ i (u : U v), χ' v i u * π (χ v i u.1⁻¹) =
      (e v ((QuotientGroup.mk' (A v)).subgroupMap (U v) u)).eval₂ π (χ' v i (ϖ v) * π (χ v i (ϖ v)⁻¹))) :
    ∃ σ : B →+* MvPolynomial (Pl K × Fin N) Λ', (∀ T, σ (X.hk T) = MvPolynomial.map π T) ∧
      (∀ a, σ (X.τ (frob A ϖ a)) = .C (χ' a.1 a.2 (ϖ a.1) * π (χ a.1 a.2 (ϖ a.1)⁻¹))) ∧
      ∀ b k, (∀ i ≤ N * S.card, Null (eqEnd Λ X.ρ (X.τ.comp (incl N S A U)) (X.eta ϖ e) b) (k + i)) →
        Null ((χ'.on S fun _ => ⊤).op Λ' (σ (Nat.card (DiamondGroup₄ N S A U') * b ^ 2 ^ (N * S.card)))) (k + N * S.card) := by
  obtain ⟨θ, hθ⟩ := exists_frame (N := N) op
  obtain ⟨gr, G, -⟩ := X.graded hθ
  obtain ⟨ψ, hψ, ψf, ψt⟩ := exists_psi π h
  obtain ⟨a, ha⟩ := X.exists_semilinear_eq_finsum_term hθ hψ
  have un := X.univ hθ hψ ha
  obtain ⟨l, inj, gen, fr⟩ := exists_lattice (N := N) hϖ le hU
  obtain ⟨σ, s1, s2⟩ : ∃ σ : B →+* MvPolynomial (Pl K × Fin N) Λ', (∀ T, σ (X.hk T) = MvPolynomial.map π T) ∧ ∀ x, σ (X.τ x) = .C (ψ x) :=
    X.ring.lift (MvPolynomial.map π) (MvPolynomial.C.toMonoidHom.comp ψ)
  have sm : ∀ (b : B) v, a (b • v) = act (σ b) (a v) := X.ring.ind _ (fun _ _ p q v => by rw [add_smul, a.map_add, σ.map_add, act_add, p, q])
    fun T x v => by rw [mul_smul, X.apply_hecke_smul_eq_act_map hθ ha, un.eqv, σ.map_mul, act_mul, s1, s2, act_C]
  have ev (x) (f : Polynomial Λ) : σ (Polynomial.aeval (X.τ x) f) = .C (f.eval₂ π (ψ x)) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, s2]
    refine congrArg (f.eval₂ · _) (RingHom.ext fun r => ?_)
    rw [RingHom.comp_apply, ← X.hk.commutes, s1]; exact MvPolynomial.map_C _ _
  have eq (x) : σ (X.τ (incl N S A U x)) = σ (X.eta ϖ e x) := by
    obtain ⟨t, m, q⟩ := exists_incl x
    rw [s2, ← q, ψt, map_prod]
    refine Eq.trans (Finset.prod_congr rfl fun b _ => ?_) (map_prod σ _ _).symm
    rw [ev, ψf, show x b = (QuotientGroup.mk' (A b.1)).subgroupMap (U b.1) ⟨_, m _ b.1.2 b.2⟩ from Subtype.ext (congrFun q b).symm, ← h' _ b.1.2]
  refine ⟨σ, s1, fun _ => by rw [s2, ψf], fun b k => ?_⟩
  have := X.flat
  have : Module.Free Λ V := HomotopyCayleyHamilton.free_of_flat
  rw [show N * S.card = Fintype.card (S × Fin N) by simp [mul_comm]]
  refine fun null => null_specialise G un inj gen (isNilpotent_of_ne_top hI) (X.eta_sub ϖ he) (fun x => Subalgebra.prod_mem _ fun b _ => ?_)
    (fun x v => by rw [sm, sm, eq]) (X.average_equivariant ha) null fun v => (sm _ v).symm.trans ?_
  · obtain ⟨n, hn⟩ := fr b
    have m : X.τ (frob A ϖ b) ∈ Set.range (X.τ ∘ l) := ⟨n, congrArg X.τ hn⟩
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 m) (Polynomial.aeval_mem_adjoin_singleton Λ (X.τ (frob A ϖ b)))
  · rw [mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, Nat.card_eq_fintype_card]

set_option maxHeartbeats 800000 in
theorem Deep.stage (H : Deep S A S₀ A₀ χ χ₀ w) (hA : CompactOpen S₀ A₀) (two : IsUnit (2 : Λ)) {I : Ideal Λ} (hI : I ≠ ⊤)
    {T : MvPolynomial (Pl K × Fin N) Λ} (hT : ∀ x ∈ T.vars, x.1 ∉ Set.range w) {ϖ : ∀ v : Pl K, (Fv K v)ˣ} (hϖ : ∀ v, Loc.IsUniformizer (ϖ v))
    {e : ∀ v : Pl K, Loc.units (Fv K v) →* Polynomial Λ} (he : ∀ v u, e v u - 1 ∈ I.map Polynomial.C) (triv : ∀ v (u : Loc.units (Fv K v)), u.1 ∈ A v → e v u = 1)
    {k g : ℕ} (small : ∀ i ≤ N * S.card, Small I _ ((χ₀.on S₀ A₀).op Λ T) (k + i) g) :
    ∃ f, Distinguished I (g * (N * S.card + 1)) f ∧ ∀ (Λ' : Type) [CommRing Λ'] (π : Λ →+* Λ') (χ' : Chars K N Λ'),
      (∀ v ∈ S₀, ∀ i, ∀ u ∈ A₀ v, χ' v i u = π (χ₀ v i u)) → (∀ j i (u : Loc.units (Fv K (w j))), χ' (w j) i u = (e _ u).eval₂ π (χ' (w j) i (ϖ _))) →
      Null ((χ'.on S fun _ => ⊤).op Λ' (((∏ v ∈ S₀, (A₀ v).relIndex (Loc.units (Fv K v)) ^ N : ℕ) : MvPolynomial (Pl K × Fin N) Λ') *
        (MvPolynomial.C (∏ j, disc fun i => χ' (w j) i (ϖ _)) * MvPolynomial.map π (Polynomial.aeval T f)) ^ 2 ^ (N * S.card))) (k + N * S.card) := by
  obtain ⟨B, V, _, _, _, _, _, _, ⟨X⟩⟩ := exists_schwartzModule S A χ
  have alt {v} (m : v ∈ S) : v ∈ S₀ ∨ ∃ j, w j = v := or_iff_not_imp_left.2 fun n => (H.new v m n).1
  have (v) (m : v ∈ S) : IsOpen (A v : Set (Fv K v)ˣ) ∧ A v ≤ Loc.units (Fv K v) := by
    obtain n | ⟨j, rfl⟩ := alt m
    · rw [(H.old v n).2.1]; exact ⟨(hA v n).2, le_units_of_compact (hA v n).1⟩
    · exact ⟨isOpen_of_tame (H.deep j).1, le_units (H.deep j).1⟩
  obtain ⟨op, le⟩ := forall₂_and.1 this
  obtain ⟨U, hU⟩ : ∃ U : ∀ v : Pl K, Subgroup (Fv K v)ˣ, ∀ v, U v = if v ∈ S₀ then ⊥ else Loc.units (Fv K v) := ⟨_, fun _ => rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U : ∀ v : Pl K, Subgroup (Fv K v)ˣ, ∀ v, U v = if v ∈ S₀ then Loc.units (Fv K v) else ⊥ := ⟨_, fun _ => rfl⟩
  have sup (v) : U v ⊔ U' v = Loc.units (Fv K v) := by rw [hU, hU']; split_ifs <;> simp
  have Ule (v) := le_sup_left.trans (sup v).le
  have fin {U : ∀ v : Pl K, Subgroup (Fv K v)ˣ} (h : ∀ v, U v ≤ Loc.units (Fv K v)) : Nat.card (DiamondGroup₄ N S A U) ≠ 0 := by
    rw [card_Dia_eq_prod_relIndex_pow]
    exact Finset.prod_ne_zero_iff.2 fun v m => pow_ne_zero _ (mt (Subgroup.relIndex_eq_zero_of_le_right (h v)) (relIndex_units (op v m)))
  have i1 := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (fin Ule))
  have i2 := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (fin (U := U') fun v => le_sup_right.trans (sup v).le))
  have card : Nat.card (DiamondGroup₄ N S A U') = ∏ v ∈ S₀, (A₀ v).relIndex (Loc.units (Fv K v)) ^ N := by
    rw [card_Dia_eq_prod_relIndex_pow, ← Finset.prod_subset H.sub fun v _ n => by simp [hU', n]]
    exact Finset.prod_congr rfl fun v n => by rw [hU', if_pos n, (H.old v n).2.1]
  choose e' q using fun v => exists_descend (Ule v) (e v) (triv v)
  have he' (v u) : e' v u - 1 ∈ I.map Polynomial.C := by
    obtain ⟨u, rfl⟩ := MonoidHom.subgroupMap_surjective _ _ u
    rw [q]; exact he _ _
  choose! f hf null using fun i m => X.exists_null H two hT hU op hI ϖ he' (small i m)
  refine ⟨_, distinguished_prod (N * S.card + 1) fun i m => hf i (Nat.le_of_lt_succ m), fun Λ' _ π χ' old new => ?_⟩
  obtain ⟨σ, s1, s2, s3⟩ := X.specialise hϖ op le sup hI he' π (χ' := χ') (fun v m i u hu => by
      obtain n | ⟨j, rfl⟩ := alt m
      · rw [old v n i u ((H.old v n).2.1.le hu), (H.old v n).2.2]
      · rw [new j i ⟨u, le _ m hu⟩, triv _ _ hu]; simp [H.triv]) fun v m i u => by
      obtain n | ⟨j, rfl⟩ := alt m
      · obtain rfl : u = 1 := Subtype.ext (Subgroup.mem_bot.1 (((hU v).trans (if_pos n)).le u.2))
        simp
      · simpa [q, H.triv] using new j i (Subgroup.inclusion (Ule _) u)
  have := s3 _ k fun i m => null_eqEnd_of_dvd (null i m)
    (mul_dvd_mul_left _ (map_dvd (Polynomial.aeval (X.hk T)) (Finset.dvd_prod_of_mem f (Finset.mem_range_succ_iff.2 m))))
  refine null_of_dvd this (dvd_of_eq ?_)
  rw [σ.map_mul, map_natCast, σ.map_pow, σ.map_mul, Polynomial.aeval_algHom_apply, s1, card]
  simp only [disc, map_prod, map_sub, s2, H.triv, Pi.one_apply, MonoidHom.one_apply, map_one, mul_one]
end ArtinAllFields.Top.StageAnnihilator

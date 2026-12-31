import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Arcs
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S W Q F : Set (Place p)} {g : 𝔾 p}
  {R : Subalgebra C.X.Λ C.O} {B T ι σ : Type} [CommRing B] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]
  {χ χ₀ ψ η : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {j : Iwasawa R T →+* C.O} {w : ι → Place p}
variable {anti : Prop} {Z : Set (Place p)}

theorem omitted (t : C.Through L χ v) (fi : C.IsFin L η) (u : C.Unr L η v) (n : ¬ C.Through L (χ * η) v) : EulerUnit L C.inc (χ * η) v := by
  intro hL b S f h hv φ hφ e
  have d := C.mark_isDeep hL.le_K t.line t.unram
  obtain ⟨α, hα, α0, sim⟩ := C.root_spec t.line
  obtain ⟨β, s, hβ, k, -, s1⟩ := Calc.poly h hL (Calc.line_notMem t.line) d.isFrob hα e
  have dv := Char.deg_dvd (C := C) hL.le_K t.line t.unram
  have r : v.resDeg L = v.resDeg D.K * deg D.K L v :=
    Place.Aux.resDeg_eq (C.isDeep t.line).isFrob hL.le_K (inf_le_left.trans t.unram) fun n => (dv n).symm
  simp only [s1 (d.deep.2 ⟨d.isFrob.mem_D, d.isFrob.1⟩), one_mul, r, Nat.mul_div_cancel_left _ (v.resDeg_pos D.K)] at k
  rw [(Calc.normRel h hL e).euler_eq hv d.isFrob (Place.mem_prime_self _ _) hφ, isUnit_iff_ne_zero, map_ne_zero_iff _ C.inc_injective,
    System.euler, Calc.apply_aeval, hβ, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i _ z
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, k, sub_eq_zero] at z
  obtain rfl : i = 0 := sim i (by
    obtain ⟨U, hU, le⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen L.isOpen hL.N_le
    obtain ⟨a, ha⟩ := hU.pow_mem
    obtain ⟨c, hc⟩ := fi.2
    have mem := ha _ (Fld.sq_mem (D.setting_le_conjugationFixedField (C.isDeep t.line).isFrob.1))
    rw [← sq, ← pow_mul] at mem
    obtain ⟨m, hm⟩ := (dv (2 * p ^ a)).2 (le mem)
    have t0 : α 0 ^ deg D.K L v * χ (C.mark L v).φ = 1 := by rw [α0]; exact congrArg Units.val t.eq
    have e0 : α 0 ^ deg D.K L v = α i ^ deg D.K L v * η (C.mark L v).φ :=
      (χ (C.mark L v).φ).isUnit.mul_right_cancel (t0.trans (z.trans (by simp; ring)))
    have k1 : (C.mark L v).φ ^ (m * p) ∈ D.K1 := by
      change (C.φ v ^ deg D.K L v) ^ _ ∈ _
      rw [← pow_mul, ← mul_assoc, ← hm, mul_right_comm, pow_mul]
      exact pow_mem (Char.pow_mem_K1 (C.isDeep t.line).isFrob.1) _
    have one := Char.wt_fin (χ := 1) fi (pow_mem d.isFrob.1 _) k1 0
    rw [Char.wt, Char.wt, ((Group.isUnit _).map (Char.θ C)).mul_left_inj, one_mul, Char.pow' fi.1 d.isFrob.1] at one
    simp only [Units.val_pow_eq_pow_val, map_pow, Pi.one_apply, Units.val_one, map_one] at one
    apply iterateFrobenius_inj C.κ p (a + 1)
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_mul, pow_succ p, ← mul_assoc, hm, mul_assoc]
    simpa only [map_pow, map_mul, mul_pow, one, mul_one, ← pow_mul] using congrArg (C.red · ^ (m * p)) e0.symm)
  exact n ⟨t.line, t.unram, fun g i l => by simp [t.unr g i l, u g i l], Units.ext (by rw [α0] at z; exact z.symm)⟩

variable (D L) in
structure Coords (anti : Prop) (Z : Set (Place p)) (γ : 𝔾 p → T) : Prop where
  fld : IsFld D L
  cSet : IsCStablePrimeSet D L Z
  line : ∀ z ∈ Z, Line D z ∧ z.I ≤ L ∧ ¬ Inert D L z
  mul : Mul L γ
  conj : anti → ∀ g ∈ L, γ (D.c * g * D.c⁻¹) = (γ g)⁻¹
  dual : ∀ v ∈ Z, ∀ f : ↥(v.D ⊓ L) →ₜ* Multiplicative ℤ_[p], ∃ a, Has L γ a ∧ (∀ g (hg : g ∈ v.D ⊓ L), a g = (f ⟨g, hg⟩).toAdd) ∧
    ∀ x ∈ Z, x ∉ v.prime L → (anti → D.c • x ∉ v.prime L) → ∀ g ∈ x.D ⊓ L, a g = 0

def gen (C : Ctx D) (L : LimitField p) (v : Place p) (b : Bool) : 𝔾 p := cond b (C.mark L v).φ (C.τ v)

theorem Coords.gen_mem (h : Coords D L anti Z γ) (C : Ctx D) (hv : v ∈ Z) (b) : gen C L v b ∈ v.D ⊓ L := by
  have d := Ctx.mark_isDeep (C := C) h.fld.reached.le_K (h.line v hv).1 (h.line v hv).2.1
  cases b; exacts [⟨v.I_le_D d.isTau.1.1, d.isTau.1.2⟩, ⟨d.isFrob.mem_D, d.isFrob.mem⟩]

theorem Coords.form (h : Coords D L anti Z γ) (C : Ctx D) (hv : v ∈ Z) (b : Bool) : ∃ l : T →* Multiplicative ℤ_[p], l (γ (gen C L v b)) = .ofAdd 1 ∧ l (γ (gen C L v !b)) = 1 ∧
    ∀ x ∈ Z, x ∉ v.prime L → (anti → D.c • x ∉ v.prime L) → ∀ b, l (γ (gen C L x b)) = 1 := by
  obtain ⟨f, f1, f0⟩ : ∃ f : ↥(v.D ⊓ L) →ₜ* Multiplicative ℤ_[p], f ⟨_, h.gen_mem C hv b⟩ = .ofAdd 1 ∧ f ⟨_, h.gen_mem C hv !b⟩ = 1 := by
    obtain ⟨f, a, c, -⟩ := (Ctx.mark_isDeep (C := C) h.fld.reached.le_K (h.line v hv).1 (h.line v hv).2.1).exists_coords
    cases b
    · exact ⟨.comp ⟨(AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative, continuous_fst⟩ f, congrArg Prod.fst (a _ rfl), congrArg Prod.fst (c _ rfl)⟩
    · exact ⟨.comp ⟨(AddMonoidHom.snd ℤ_[p] ℤ_[p]).toMultiplicative, continuous_snd⟩ f, congrArg Prod.snd (c _ rfl), congrArg Prod.snd (a _ rfl)⟩
  obtain ⟨a, ⟨l, hl⟩, e, z⟩ := h.dual v hv f
  exact ⟨l, (hl _ (h.gen_mem C hv _).2).trans ((e _ _).trans f1), (hl _ (h.gen_mem C hv _).2).trans ((e _ _).trans f0),
    fun x m n n' b => (hl _ (h.gen_mem C m _).2).trans (z x m n n' _ (h.gen_mem C m _))⟩

theorem Coords.half (h : Coords D L anti Z γ) : ∃ H ⊆ Z, IsStable L H ∧ (anti → ∀ z ∈ H, D.c • z ∉ H) ∧ ∀ z ∈ Z, z ∈ H ∨ anti ∧ D.c • z ∈ H := by
  have e : ∀ z : Place p, (D.c • D.c • z).prime L = z.prime L := fun z => Place.prime_eq_of_mem ⟨_, cc h.fld, mul_smul _ _ _⟩
  refine ⟨{z ∈ Z | anti → WellOrderingRel (z.prime L) ((D.c • z).prime L)}, fun _ m => m.1, fun g hg z m => ⟨h.cSet.stable g hg z m.1, ?_⟩,
    fun a z m m' => asymm (m.2 a) (e z ▸ m'.2 a), fun z m => ?_⟩
  · have k : g • z ∈ z.prime L := ⟨g, hg, rfl⟩
    rw [Place.prime_eq_of_mem k, Place.prime_eq_of_mem ((Fld.nm_c_of_isFld h.fld).prime k)]; exact m.2
  by_cases a : anti
  · rcases trichotomous_of WellOrderingRel (z.prime L) ((D.c • z).prime L) with k | k | k
    · exact .inl ⟨m, fun _ => k⟩
    · exact ((h.line z m).2.2 (k.symm.subset (Place.mem_prime_self _ _))).elim
    · exact .inr ⟨a, h.cSet.cStable z m, fun _ => by rwa [e]⟩
  · exact .inl ⟨m, fun x => (a x).elim⟩

theorem Coords.arc {A : Type} [CommRing A] [PComplete p A] (h : Coords D L anti Z γ) (C : Ctx D) (i : A →+* B)
    (nz : ∀ d ≠ 0, 1 - (1 + .X) ^ d ∈ nonZeroDivisors (PowerSeries B)) {t : Place p → B} (ht : Slopes D L anti Z t) {f : Place p → ℕ}
    (fL : ∀ g ∈ L, ∀ z, f (g • z) = f z) (fc : ∀ z, f (D.c • z) = f z) :
    ∃ F : Iwasawa A T →+* PowerSeries B, (∀ a, F (algebraMap A _ a) = .C (i a)) ∧ (∀ x, (F x).constantCoeff = i (aug A T x)) ∧
      ∀ z ∈ Z, (∀ d ≠ 0, 1 - F (of A (γ (gen C L z true))) ^ d ∈ nonZeroDivisors _) ∧
        ∃ x, F (of A (γ (gen C L z false))) - 1 = (1 - F (of A (γ (gen C L z true))) ^ f z) * x ∧ x.constantCoeff = t z := by
  have hK := h.fld.reached.le_K
  obtain ⟨H, sub, st, dj, cov⟩ := h.half
  obtain ⟨n, w, hw⟩ := IsPrimeSet.exists_reps ⟨st, bdd_subset h.cSet.finite sub⟩
  let u : Place p → Bool → PowerSeries B := fun z b => cond b (1 + .X) (1 + (1 - (1 + .X) ^ f z) * .C (t z))
  obtain ⟨F, FA, F0, Fu⟩ := exists_subst (g := fun x : Fin n × Bool => γ (gen C L (w x.1) x.2)) (by
    rintro ⟨a, b⟩
    obtain ⟨l, l1, l0, lz⟩ := h.form C (sub (hw.mem a)) b
    refine ⟨⟨l, IsFiniteZpModule.continuous l⟩, l1, fun ⟨a', b'⟩ ne => ?_⟩
    rcases eq_or_ne a a' with rfl | k
    · obtain rfl : b' = !b := Bool.eq_not.2 fun e => ne (e ▸ rfl)
      exact l0
    · exact lz _ (sub (hw.mem a')) (fun ⟨g, hg, e⟩ => k (hw.inj _ _ g hg e)) (fun an m => dj an _ (hw.mem a') (System.prime_subset st (hw.mem a) m)) _)
    i (fun x => u (w x.1) x.2) (by rintro ⟨a, _ | _⟩ <;> simp [u])
  have φ : ∀ z ∈ Z, ∀ g ∈ D.Kc, Fld.NormalisesLimitField L g → gen C L (g • z) true = g * gen C L z true * g⁻¹ := fun z m g hg n => by
    simp [gen, Ctx.mark, (Fld.nm_of_mem_Kc₂ hg).deg n, C.φ_smul (h.line z m).1 g hg]
  have val : ∀ z ∈ H, ∀ b, F (of A (γ (gen C L z b))) = u z b := fun z m b => by
    obtain ⟨a, g, hg, rfl⟩ := hw.surj z m
    have m := sub (hw.mem a)
    have : gen C L (g • w a) b = g * gen C L (w a) b * g⁻¹ := by
      cases b; exacts [C.τ_smul (h.line _ m).1 g (hK hg), φ _ m g (D.setting_le_conjugationFixedField (hK hg)) (Place.Aux.conj_iff hg)]
    rw [this, h.mul.conj hg (h.gen_mem C m b).2, Fu (a, b)]; simp only [u, fL g hg, ht.smul g hg]
  refine ⟨F, FA, F0, fun z m => ?_⟩
  rcases cov z m with k | ⟨an, k⟩
  · rw [val z k, val z k]; exact ⟨nz, .C (t z), by simp [u]⟩
  have e1 := val _ k true
  have e0 := val _ k false
  have τL : gen C L z false ∈ L := (h.gen_mem C m _).2
  rw [φ z m _ D.conjugation_mem_conjugationFixedField (Fld.nm_c_of_isFld h.fld), h.conj an _ (h.gen_mem C m _).2] at e1
  rw [show gen C L (D.c • z) false = D.c * (gen C L z false)⁻¹ * D.c⁻¹ from C.τ_c (h.line z m).1, h.conj an _ (inv_mem τL), h.mul.inv τL, inv_inv] at e0
  have e : ∀ d : ℕ, (1 - F (of A (γ (gen C L z true))) ^ d) * -(1 + .X) ^ d = 1 - (1 + .X) ^ d := fun d => by
    have : F (of A (γ (gen C L z true))) ^ d * u (D.c • z) true ^ d = 1 := by rw [← e1, ← mul_pow, ← map_mul, ← map_mul]; simp
    simp only [u, cond_true] at this; linear_combination this
  refine ⟨fun d n => (mul_mem_nonZeroDivisors.1 ((e d).symm ▸ nz d n)).1, (1 + .X) ^ f z * .C (t z), ?_, by simp⟩
  rw [e0]; simp only [u, cond_false, fc, ht.conj an, map_neg]; linear_combination PowerSeries.C (t z) * e (f z)

theorem deg_ne_zero (L L' : LimitField p) (v) : deg L L' v ≠ 0 :=
  have : L'.toSubgroup.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  Subgroup.FiniteIndex.index_ne_zero

theorem Coords.spec (h : Coords D L anti Z γ) (G : Gen L γ χ ψ) (c : C.IsChar L χ) (dm : C.Dominates L W ψ χ) (dj : Disjoint W Z) (tr : ∀ v ∈ W, Triv L γ v.D)
    (mv : ∀ v ∉ Z, Triv L γ v.I ∨ C.Moves L χ v) (i : C.O →+* B) (nz : ∀ d ≠ 0, 1 - (1 + .X) ^ d ∈ nonZeroDivisors (PowerSeries B))
    {t : Place p → B} (ht : Slopes D L anti Z t) (f : Place p → ℕ) (fL : ∀ g ∈ L, ∀ z, f (g • z) = f z) (fc : ∀ z, f (D.c • z) = f z)
    {L' : σ → LimitField p} {η : σ → C.UnitValuedFunctions} (e : σ → Bool) {ι : σ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {w : ∀ s, ι s → Place p} (J : ∀ s, Finset (ι s))
    (sl : ∀ s, C.SlopeHypotheses L (L' s) W Z χ (η s) (w s)) (hJ : ∀ s, ∀ a ∈ J s, w s a ∈ W) (t' : ∀ s, ι s → B)
    (ht' : ∀ s a, ∃ m : ℕ, IsUnit (m : B) ∧ deg L (L' s) (w s a) = f (w s a) * m ∧ t (w s a) = m * t' s a)
    (om : ∀ s, ∀ z ∈ Z, (∃ a, z ∈ (w s a).prime (L' s)) ∨ EulerUnit (L' s) i (χ * η s) z) (den : ∀ s, IsUnit (ev (C.P (L' s) i (χ * η s) (w s) (e s)) (t' s))) :
    Spec (fun o : Option σ => i (o.elim (C.ζ : C.O) fun s => C.A (L' s) (ψ * η s) (w s) (e s) (J s)))
      fun o => o.elim (i C.ζ) fun s => slope (C.P (L' s) i (χ * η s) (w s) (e s)) (t' s) (J s) := by
  classical
  obtain ⟨k, R, θ, G, m, up⟩ := G
  choose n hn using fun s => (sl s).fin.2
  refine spec_of_tends_coeff G i (fun o => o.elim 1 n) fun R₁ j le G => ?_
  have := pComplete G.base
  obtain ⟨F, FA, F0, arc⟩ := h.arc C (i.comp R₁.val.toRingHom) nz ht fL fc
  refine ⟨F, FA, ?_⟩
  rintro (_ | s) hz
  · exact ⟨algebraMap R₁ _ ⟨C.ζ, hz _ (by simp [pow_mul', C.ζ_prim.pow_eq_one])⟩, 1, .C (i C.ζ), by simp [G.alg, FA]⟩
  have l := (sl s).le
  have ab : Above L χ χ ψ γ 1 θ j := ⟨k, G, hasSmallValues_one, fun g l => le (m g l), up, by simp⟩
  refine (ab.ext l fun g m => hz _ (hn s g m)).item (sl s).reg (dm.reg _ l _ (sl s).fin (sl s).reg) (sl s).distinct (sl s).through {a | w s a ∈ Z}
    (fun a n g d m => tr _ (((sl s).mem a).resolve_right (by simpa using n)) g d (l m)) i (fun v _ => (em (v ∈ Z)).elim (fun m => .inr (om s v m)) fun n =>
      (mv v n).imp (fun t g d m => t g d (l m)) fun m => .inr (.of_moves ((Ctx.IsChar'.moves_iff (.inl c) l (sl s).fin).2 m)))
    (k := R₁.val.toRingHom.comp (aug R₁ T).toRingHom) ⟨by simp, by simp, R₁, G.base, fun _ => Subtype.prop _⟩ F FA F0 (fun a n => ?_) (fun a m => ?_) (den s)
    (Finset.disjoint_left.2 fun a m => by simpa using dj.notMem_of_mem_left (hJ s a m))
  all_goals obtain ⟨d, ud, dg, td⟩ := ht' s a
  · exact ud.mul_right_eq_zero.1 (td.symm.trans (ht.zero _ (by simpa using n)))
  replace m : w s a ∈ Z := by simpa using m
  obtain ⟨reg, x, hx, x0⟩ := arc _ m
  have eφ : (C.mark (L' s) (w s a)).φ = gen C L (w s a) true ^ deg L (L' s) (w s a) := by
    have := Subgroup.relIndex_inf_mul_relIndex (L' s).toSubgroup L ((w s a).D ⊓ D.K)
    rw [inf_left_comm, inf_of_le_left (a := L.toSubgroup) h.fld.reached.le_K, inf_of_le_left (a := (L' s).toSubgroup) l] at this
    simp only [gen, cond_true, Ctx.mark, ← pow_mul', deg, this]
  rw [eφ, h.mul.pow (h.gen_mem C m _).2, map_pow, map_pow]
  have u1 : (F (of R₁ (γ (gen C L (w s a) true)))).constantCoeff = 1 := by simp [F0]
  generalize F (of R₁ (γ (gen C L (w s a) true))) = u at *
  have s0 : (∑ k ∈ Finset.range d, (u ^ f (w s a)) ^ k).constantCoeff = d := by simp [u1]
  obtain ⟨y, rfl⟩ := (PowerSeries.isUnit_iff_constantCoeff.2 (s0 ▸ ud)).dvd (a := x)
  refine ⟨rfl, fun t => ?_, reg _ (deg_ne_zero _ _ _), y, hx.trans (by rw [← mul_assoc, mul_neg_geom_sum, dg, pow_mul]),
    ud.mul_left_cancel (by rw [← td, ← x0, map_mul, s0])⟩
  obtain ⟨l, l1, -⟩ := h.form C m false
  rw [t (gen C L (w s a) false) (C.isDeep (h.line _ m).1).isTau.1.1 (((sl s).unr _ m).1 (C.isDeep (h.line _ m).1).isTau.1.1), map_one] at l1
  exact zero_ne_one (α := ℤ_[p]) l1

theorem Coords.unfolds (h : Coords D L anti Z γ) (G : Gen L γ χ ψ) (c : C.IsChar L χ) (dm : C.Dominates L W ψ χ) (dj : Disjoint W Z) (tr : ∀ v ∈ W, Triv L γ v.D)
    (mv : ∀ v ∉ Z, Triv L γ v.I ∨ C.Moves L χ v) (th : ∀ z ∈ Z, C.Through L χ z) : C.Unfolds L anti W Z ψ χ := by
  refine (fun d' => ⟨dm, fun t ht σ L' η e ι _ _ w J sl hJ den => ?_, fun t ht L' ga fl ι _ _ w σ η e J sl cov hJ den f => ?_, d'⟩) ?_
  rotate_left
  · have n : ∀ s a, (deg L (L' s) (w s a) : C.Ω) ≠ 0 := fun _ _ => Nat.cast_ne_zero.2 (deg_ne_zero _ _ _)
    exact (h.spec G c dm dj tr mv C.inc (fun d n => mem_nonZeroDivisors_of_ne_zero (cyc_ne_zero n)) ht (fun _ => 1) (by simp) (by simp) e J sl hJ
      (fun s a => t (w s a) / deg L (L' s) (w s a)) (fun s a => ⟨_, (n s a).isUnit, (one_mul _).symm, (mul_div_cancel₀ _ (n s a)).symm⟩)
      (fun s z m => (em _).imp ((sl s).all z m) (omitted ((th z m).mono h.fld.reached.le_K (.inl c) (sl s).le ((sl s).unr z m).1) (sl s).fin ((sl s).unr z m).2))
      fun s => (den s).isUnit).comp some
  · have := d' t ht L' ga fl σ η e (fun _ => ι) (fun _ => w) J sl (fun _ => cov) hJ den (.rename some f)
    rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at this
  intro t ht L' ga fl σ η e ι _ _ w J sl cov hJ den
  refine dom_of_spec fun x => ?_
  have nz : ∀ d ≠ 0, 1 - (1 + .X) ^ d ∈ nonZeroDivisors (PowerSeries (C.O ⧸ Ideal.span {x})) := fun d n => by
    by_cases z : x = 0
    · have : (Ideal.span {x}).IsPrime := by rw [Ideal.span_singleton_eq_bot.2 z]; exact Ideal.isPrime_bot
      exact mem_nonZeroDivisors_of_ne_zero (cyc_ne_zero n)
    · exact cyc_regular (p := p) ((C.dvd_pow x z).imp fun k d => by simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d)) n
  generalize Ideal.Quotient.mk (Ideal.span {x}) = i
  refine (h.spec G c dm dj tr mv i nz (t := fun z => i (t z)) ⟨fun z n => by rw [ht.zero z n, map_zero], fun g l z => by rw [ht.smul g l], fun a z => by rw [ht.conj a, map_neg]⟩
    (deg L L') (fun g l z => Fld.NormalisesLimitField.deg (Place.Aux.conj_iff l) (Fld.nm ga l)) (fun z => (Fld.nm_c_of_isFld h.fld).deg (Fld.nm_c_of_isFld fl)) e J sl hJ (fun s a => i (t (w s a)))
    (fun s a => ⟨1, by simp⟩) (fun s z m => .inl (cov s z m)) fun s => by have := (den s).map i; rwa [map_ev] at this).congr (fun _ => rfl) ?_
  rintro (_ | s); exacts [rfl, (map_slope i (den s) _).symm]

end ArtinSoluble.G.CharacterDominance

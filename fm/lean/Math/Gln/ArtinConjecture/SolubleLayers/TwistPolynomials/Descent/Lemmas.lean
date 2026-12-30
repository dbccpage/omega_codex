import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Domination
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivativeDefs
namespace ArtinSoluble.G.PlaceDescent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}

theorem mem_prime_symm (h : v ∈ u.prime L) : u ∈ v.prime L := Place.prime_eq_of_mem h ▸ u.mem_prime_self _
theorem mem_prime_trans (h : x ∈ v.prime L) (h' : v ∈ u.prime L) : x ∈ u.prime L := Place.prime_eq_of_mem h' ▸ h
theorem mem_prime_of_le (le : L' ≤ L) (h : v ∈ u.prime L') : v ∈ u.prime L := let ⟨g, hg, e⟩ := h; ⟨g, le hg, e⟩
theorem smul_mem_prime (hg : g ∈ L) (v : Place p) : g • v ∈ v.prime L := ⟨g, hg, rfl⟩
theorem psmul (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h : v ∈ u.prime L) : g • v ∈ (g • u).prime L := by
  obtain ⟨x, hx, rfl⟩ := h; exact ⟨_, n x hx, by simp [mul_smul]⟩
theorem pchar (h : v ∈ u.prime L) : v.char = u.char := by obtain ⟨x, hx, rfl⟩ := h; simp
theorem mem_primesOf {i} (h : v ∈ (w i).prime L) : v ∈ primesOf L (Set.range w) := ⟨_, ⟨i, rfl⟩, h⟩
theorem self_conj (hg : g ∈ L) : ∀ x ∈ L, g * x * g⁻¹ ∈ L := fun _ hx => mul_mem (mul_mem hg hx) (inv_mem hg)
theorem gal_self (L : LimitField p) : IsGaloisExt L.toSubgroup L := ⟨le_rfl, fun _ => self_conj⟩
theorem gal_real (r : RealExt D L L') : IsGaloisExt L.toSubgroup L' :=
  ⟨r.le, fun g hg x hx => by simpa using mul_mem (r.comm g hg x (r.le hx)) hx⟩

theorem map_conj (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) : L.toSubgroup.map (MulAut.conj g).toMonoidHom = L := by
  have le : L.toSubgroup.map (MulAut.conj g).toMonoidHom ≤ L := by rintro _ ⟨x, hx, rfl⟩; exact n x hx
  have := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_map_of_bijective (MulAut.conj g).bijective] at this
  exact le.antisymm (Subgroup.relIndex_eq_one.1 ((Nat.mul_eq_right Subgroup.FiniteIndex.index_ne_zero).1 this))

theorem deg_smul (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (n' : ∀ x ∈ L', g * x * g⁻¹ ∈ L') : deg L L' (g • v) = deg L L' v := by
  have inj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  rw [deg, deg, ← Subgroup.relIndex_map_map_of_injective _ (v.D ⊓ L) inj, Subgroup.map_inf _ _ _ inj, map_conj n, map_conj n',
    Place.Aux.eq_map (L := (g • v).D) (K := v.D) (g := g) fun _ => Place.conj_mem_D_smul]

theorem deg_prime (G : IsGaloisExt L.toSubgroup L') (h : v ∈ u.prime L) : deg L L' v = deg L L' u := by
  obtain ⟨g, hg, rfl⟩ := h; exact deg_smul (self_conj hg) (G.conj_mem g hg)
theorem deg_eq_one : deg L L' v = 1 ↔ v.Split L L' := Subgroup.relIndex_eq_one
theorem split_prime (G : IsGaloisExt L.toSubgroup L') (h : v ∈ u.prime L) (s : u.Split L L') : v.Split L L' :=
  deg_eq_one.1 ((deg_prime G h).trans (deg_eq_one.2 s))
theorem I_le_smul (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h : v.I ≤ L) : (g • v).I ≤ L := fun x hx => by
  simpa [mul_assoc] using n _ (h (Place.mem_I_smul.1 hx))
theorem I_le_prime (G : IsGaloisExt L.toSubgroup L') (h : v ∈ u.prime L) (s : u.I ≤ L') : v.I ≤ L' := by
  obtain ⟨g, hg, rfl⟩ := h; exact I_le_smul (G.conj_mem g hg) s
theorem I_le_of_split (s : v.Split L L') (h : v.I ≤ L) : v.I ≤ L' := fun _ hx => s ⟨v.I_le_D hx, h hx⟩
theorem line_prime (hL : L ≤ D.K) (h : v ∈ u.prime L) (l : Line D u) : Line D v := by
  obtain ⟨g, hg, rfl⟩ := h; exact l.smul (D.setting_le_conjugationFixedField (hL hg))
theorem inert_prime (hL : IsFld D L) (h : v ∈ u.prime L) (i : Inert D L u) : Inert D L v :=
  mem_prime_trans (psmul hL.conj_mem h) (mem_prime_trans i (mem_prime_symm h))
theorem through_prime (r : C.Reg L χ) (h : v ∈ u.prime L) (t : C.Through L χ u) : C.Through L χ v := by
  obtain ⟨g, hg, rfl⟩ := h; exact t.smul r.reached.le_K r.isChar' hg
theorem through_up (r : C.Reg L χ) (le : L' ≤ L) (h : v ∈ u.prime L) (t : C.Through L χ u) (hI : v.I ≤ L') : C.Through L' χ v :=
  (through_prime r h t).mono r.reached.le_K r.isChar' le hI

theorem mark_smul (l : Line D v) (hg : g ∈ D.K) (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) : g • C.mark L v = C.mark L (g • v) := by
  refine Marked.ext rfl (C.τ_smul l g hg).symm ?_
  simp only [Marked.smul_φ, Ctx.mark, C.φ_smul l g (D.setting_le_conjugationFixedField hg), deg_smul (self_conj hg) n, conj_pow]

theorem over_trans {w'' : ι'' → Place p} {π' : ι'' → ι'} (o : Over L L' w w' π) (o' : Over L' L'' w' w'' π') (le : L' ≤ L) :
    Over L L'' w w'' (π ∘ π') :=
  ⟨o.lower, o'.upper, fun a => mem_prime_trans (mem_prime_of_le le (o'.mem a)) (o.mem _), fun i v h => let ⟨a, h⟩ := o.surj i v h; o'.surj a v h⟩

theorem not_Kω (h : ∃ k, L'.toSubgroup.relIndex L = p ^ k) (e : L = D.K) (e' : L' = D.Kω) : False := by
  subst e e'
  obtain ⟨k, hk⟩ := h
  have : (D.Kω.toSubgroup.subgroupOf D.K).Normal := ⟨fun x hx g => D.conj_mem_Kω (D.K_le_F g.2) hx⟩
  have : D.σ ^ D.Kω.toSubgroup.relIndex D.K ∈ D.Kω := (D.Kω.toSubgroup.subgroupOf D.K).pow_index_mem ⟨D.σ, D.σ_mem_K⟩
  have := (D.mem_Kω.1 this).2
  rw [hk, map_pow, D.ω_σ] at this
  exact absurd (D.p_odd.pow.neg_one_pow.symm.trans this) (by decide)

variable (C) in
theorem exists_lift {y : C.Ω} {n : ℕ} (hn : 0 < n) {a} (h : y ^ n = C.inc a) : ∃ b, C.inc b = y :=
  IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn (h ▸ isIntegral_algebraMap)

theorem exists_root (a : C.O) {n : ℕ} (hn : 0 < n) : ∃ b, b ^ n = a := by
  obtain ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (C.inc a) hn
  obtain ⟨b, rfl⟩ := exists_lift C hn h
  exact ⟨b, C.inc_injective (by rwa [map_pow])⟩

instance (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity C.O n where
  cyc := inferInstance
  prim := by
    obtain ⟨y, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C.Ω n
    obtain ⟨b, rfl⟩ := exists_lift C (NeZero.pos n) (h.pow_eq_one.trans (map_one _).symm)
    exact ⟨b, h.of_map_of_injective C.inc_injective⟩

theorem red_root {z : C.Oˣ} {k : ℕ} (h : z ^ p ^ k = 1) : C.red z = 1 :=
  sub_eq_zero.1 (IsNilpotent.eq_zero ⟨p ^ k, by rw [sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, h]; simp⟩)
theorem red_root' {z : C.Oˣ} (h : z ^ p = 1) : C.red z = 1 := red_root (k := 1) (by simpa)

variable (C) in
theorem ζ_ne : (C.ζ : C.O) - 1 ≠ 0 := sub_ne_zero.2 fun h => C.ζ_prim.ne_one hp.out.one_lt (Units.ext h)
variable (C) in
theorem red_ζ : C.red C.ζ = 1 := red_root' C.ζ_prim.pow_eq_one

theorem ζ_dvd {z : C.Oˣ} (h : z ^ p = 1) : (C.ζ : C.O) - 1 ∣ z - 1 := by
  obtain ⟨i, -, rfl⟩ := C.ζ_prim.eq_pow_of_mem_rootsOfUnity h
  simpa using sub_one_dvd_pow_sub_one (C.ζ : C.O) i

theorem separated (a : C.O) (h : a ≠ 0) : ∃ k, ¬ (p : C.O) ^ k ∣ a := by
  obtain ⟨k, hk⟩ := C.dvd_pow a h
  refine ⟨k + 1, fun d => ?_⟩
  have := (pow_dvd_pow_iff (Nat.cast_ne_zero.2 hp.out.ne_zero) (by simp [C.isUnit_iff])).1 (d.trans hk)
  omega

theorem cyc_triv (hL : IsFld D L) (l : Line D v) (hg : g ∈ v.D) (hK : g ∈ L) : C.cyc g = 1 :=
  (C.cyc_spec hL).2.2.2.2 g (hL.reached.le_K hK) (l.deep.2 ⟨hg, hL.reached.le_K hK⟩)

theorem through_cyc (hL : IsFld D L) (t : C.Through L χ v) : C.Through L (χ * C.cyc) v :=
  (t.mul_iff hL.reached.le_K (C.cyc_spec hL).2.1.1).2 fun _ => cyc_triv hL t.line

theorem reg_cyc (hL : IsFld D L) (r : C.Reg L χ) : C.Reg L (χ * C.cyc) ∧
    ∀ e (J : Set (Place p)), J.Finite → (∀ v ∈ J, C.Through L χ v) → (C.ζ : C.O) - 1 ∣ C.coef L (χ * C.cyc) e J - C.coef L χ e J := by
  obtain ⟨h1, h2⟩ := r.mul (C.cyc_spec hL).1.isChar (I := .span {(C.ζ : C.O) - 1}) (by simp [C.isUnit_iff, red_ζ])
    (fun g _ => Ideal.mem_span_singleton.2 (ζ_dvd congr($C.cyc_pow g))) fun v hv => .inl ((C.cyc_spec hL).2.2.2.1 v fun h => hv (.inl h))
  exact ⟨h1, fun e J f t => Ideal.mem_span_singleton.1 (h2 e J f fun v hv => ⟨t v hv, through_cyc hL (t v hv)⟩)⟩

theorem A_single (e i) : C.A L χ w e {i} = C.coef L χ e {w i} := by simp [Ctx.A]

theorem dvd_of_dominates (d : C.Dominates L W χ χ') (le : L' ≤ L) (hL : IsFld D L') (r : C.Reg L' χ') (hv : v ∈ W) (t : C.Through L' χ' v) (e) :
    C.coef L' (χ * C.cyc) e {v} ∣ C.coef L' (χ' * C.cyc) e {v} := by
  simpa using d.dom Unit (fun _ => L') (fun _ => C.cyc) (fun _ => e) (fun _ => {v})
    (fun _ => ⟨le, (C.cyc_spec hL).2.1, (reg_cyc hL r).1, by simp, by simpa using ⟨hv, through_cyc hL t⟩⟩) (.X ())

theorem coef_inert (hL : IsFld D L) (h : C.IsTwist L χ) (r : C.Reg L χ) (a : C.Anti L χ) (t : C.Through L χ v) (i : Inert D L v) (e) :
    C.coef L χ e {v} = 0 := by
  have := (Ctx.Passes.fe (w := fun _ : Unit => v) (c := id) ⟨h, r, fun _ => t⟩ hL
    ⟨fun _ => t.line, fun _ => t.unram, fun _ _ _ => rfl, fun _ => i⟩ a).2 e {()}
  simpa [A_single, CharZero.eq_neg_self_iff] using this

theorem bdd_empty : Bdd (∅ : Set (Place p)) := by simp [Bdd]
theorem bdd_union (h : Bdd W) (h' : Bdd Z) : Bdd (W ∪ Z) := by rw [Bdd, Set.image_union]; exact Set.Finite.union h h'
theorem bdd_range [Finite ι] (w : ι → Place p) : Bdd (Set.range w) := (Set.finite_range w).image _

variable [Fintype ι] [DecidableEq ι]

theorem passes_of_dominates (d : C.Dominates L (primesOf L (Set.range w)) χ χ') (t : C.IsTwist L χ) (h : C.Passes L χ' w) :
    C.Passes L χ w ∧ Dom (C.A L χ w).uncurry (C.A L χ' w).uncurry :=
  let ⟨a, b, c⟩ := d.simple le_rfl h.reg fun i => ⟨mem_primesOf ((w i).mem_prime_self _), h.through i⟩
  ⟨⟨t, a, b⟩, c⟩

end ArtinSoluble.G.PlaceDescent

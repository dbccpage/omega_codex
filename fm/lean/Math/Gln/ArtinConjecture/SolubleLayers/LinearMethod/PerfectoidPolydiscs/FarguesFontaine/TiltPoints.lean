import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.Untilt
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.StandardCovers
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
open C.Rec
open P.Phase (frobeniusZPow frobenius_frobenius frobeniusIterate_zero frobeniusIterate_natCast frobenius_pow_prime_pow norm_frobeniusIterate pw)
open Tower₄ (TiltCp co)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {Ω : Geo p} {s t : X → TiltCp p}

theorem add_le {V : Type} [NormedRing V] [IsUltrametricDist V] {a b : V} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) (c) (e : c = a + b := by ring) : ‖c‖ ≤ ε :=
  e ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem neg_le {V : Type} [NormedRing V] {a : V} (h : ‖a‖ ≤ ε) : ‖-a‖ ≤ ε := by rwa [norm_neg]

variable (p) in
abbrev PadicComplexField₂ : Geo p := ⟨ℂ_[p]⟩

variable (U Ω) in
def ut : Untilt U Ω := (nonempty_untilt U Ω).some

def CongruentModP₂ (x : (ut U Ω).T) (u : Ω) : Prop := ‖x‖ ≤ 1 ∧ ‖(ut U Ω).sharp x - u‖ ≤ ‖(p : ℂ_[p])‖

namespace CongruentModP₂
variable {x y : (ut U Ω).T} {u v : Ω}

theorem of_eq (h : ‖x‖ ≤ 1) (e : (ut U Ω).sharp x = u) : CongruentModP₂ x u := ⟨h, by simp [e]⟩

theorem add (h : CongruentModP₂ x u) (k : CongruentModP₂ y v) : CongruentModP₂ (x + y) (u + v) := by
  have := ((ut U Ω).sharp_add x y).trans (mul_le_of_le_one_right (norm_nonneg _) (max_le h.1 k.1))
  rw [← map_natCast (algebraMap ℂ_[p] Ω), norm_algebraMap'] at this
  exact ⟨add_le h.1 k.1 _, add_le (add_le h.2 k.2 _ rfl) this _⟩

theorem neg (h : CongruentModP₂ x u) : CongruentModP₂ (-x) (-u) := ⟨neg_le h.1, by simpa [add_comm u] using neg_le (h.add (of_eq (neg_le h.1) rfl)).2⟩

theorem le_iff (h : CongruentModP₂ x u) (l : ‖(p : ℂ_[p])‖ ≤ ε) : ‖x‖ ≤ ε ↔ ‖u‖ ≤ ε := by
  rw [← (ut U Ω).norm_sharp]
  exact ⟨fun k => add_le k (neg_le (h.2.trans l)) _, fun k => add_le k (h.2.trans l) _⟩

theorem mul (h : CongruentModP₂ x u) (k : CongruentModP₂ y v) : CongruentModP₂ (x * y) (u * v) :=
  ⟨(norm_mul_le_of_le h.1 k.1).trans_eq (one_mul _), add_le ((norm_mul_le_of_le (((ut U Ω).norm_sharp y).trans_le k.1) h.2).trans_eq (one_mul _))
    ((norm_mul_le_of_le ((h.le_iff Ser.norm_p_lt.le).1 h.1) k.2).trans_eq (one_mul _)) _ (by rw [map_mul]; ring)⟩

theorem ext {u : ℕ → Ω} (h : ∀ n : ℕ, CongruentModP₂ (frobeniusZPow p (-n) x) (u n)) (k : ∀ n : ℕ, CongruentModP₂ (frobeniusZPow p (-n) y) (u n)) : x = y :=
  eq_of_norm_sub_le_zero <| ge_of_tendsto' (Tower₄.small p) fun n => by
    have := pow_le_pow_left₀ (norm_nonneg _) ((((h n).add (k n).neg).le_iff le_rfl).2 (by simp)) (p ^ n)
    rwa [← sub_eq_add_neg, ← map_sub, ← norm_pow, frobenius_pow_prime_pow, add_neg_cancel, frobeniusIterate_zero] at this

end CongruentModP₂

variable (D) in
def sh (l : ℤ) (t : X → TiltCp p) : Hol D := .mk D fun x => Tower₄.sharp (frobeniusZPow p l (t x))

theorem ev_sh (h : Tower₄.Hol K D t) (l x) : Hol.ev D x (sh D l t) = Tower₄.sharp (frobeniusZPow p l (t x)) := Hol.ev_mk (Disc.mem_hol (h l)) x

theorem sh_pow (h : Tower₄.Hol K D t) (l) (n : ℕ) : sh D l t ^ p ^ n = sh D (n + l) t := Hol.ext fun x => by
  rw [map_pow, ev_sh h, ev_sh h, ← map_pow, frobenius_pow_prime_pow]

theorem sh_co (l i) : sh D l (co D · i) = Hol.coord D i (ppow p l) := by simp only [sh, Hol.coord, Tower₄.T_eq]

variable (U) in
def flat (φ : Hol D →ₐ[ℂ_[p]] Ω) (t : X → TiltCp p) : (ut U Ω).T := Classical.epsilon fun x => ∀ l, (ut U Ω).sharp (frobeniusZPow p l x) = φ (sh D l t)

variable {φ : Hol D →ₐ[ℂ_[p]] Ω}

theorem sharp_fro_flat (h : Tower₄.Hol K D t) : ∀ l, (ut U Ω).sharp (frobeniusZPow p l (flat U φ t)) = φ (sh D l t) := by
  obtain ⟨x, H⟩ := (ut U Ω).roots (fun n => φ (sh D (-n) t)) fun n => by simpa using congrArg φ (sh_pow h (-(n + 1 : ℕ)) 1)
  refine Classical.epsilon_spec (p := fun x => ∀ l, (ut U Ω).sharp (frobeniusZPow p l x) = φ (sh D l t)) ⟨x, fun l => ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, l = a + -b := ⟨l.toNat, (-l).toNat, by omega⟩
  rw [← frobenius_pow_prime_pow, ← sh_pow h, map_pow, map_pow, H b _ (by simp [frobenius_pow_prime_pow])]

theorem sharp_flat (h : Tower₄.Hol K D t) : (ut U Ω).sharp (flat U φ t) = φ (sh D 0 t) := by rw [← sharp_fro_flat (U := U) h, frobeniusIterate_zero]

theorem norm_flat (h : Tower₄.Hol K D t) : ‖flat U φ t‖ = Pt.of φ (sh D 0 t) := by rw [← Untilt.norm_sharp, sharp_flat h]; rfl

theorem flat_le (m : .of φ ∈ ball D ρ) (h : Tower₄.Hol K D t) (b : ∀ x, D.rad x ≤ ρ → ‖t x‖ ≤ ε) : ‖flat U φ t‖ ≤ ε :=
  (norm_flat h).trans_le (m _ _ (by simpa [ev_sh h]))

theorem spec_le (m : .of φ ∈ spec D) {f} (b : ∀ x, ‖Hol.ev D x f‖ ≤ ε) : ‖φ f‖ ≤ ε :=
  let ⟨_, _, m⟩ := Set.mem_iUnion₂.1 m; m f ε fun x _ => b x

theorem flat_lt (m : .of φ ∈ spec D) (h : Tower₄.Hol K D t) (b : ∀ x, ‖t x‖ < 1) : ‖flat U φ t‖ < 1 :=
  let ⟨_, l, m⟩ := Set.mem_iUnion₂.1 m; let ⟨_, _, l, b⟩ := h.bound b l.2; (flat_le m h b).trans_lt l

theorem cg_flat (m : .of φ ∈ spec D) (h : Tower₄.Hol K D t) (l) : CongruentModP₂ (frobeniusZPow p l (flat U φ t)) (φ (sh D l t)) := by
  refine .of_eq ?_ (sharp_fro_flat h l)
  rw [← Untilt.norm_sharp, sharp_fro_flat h]
  exact spec_le m fun x => by simpa [ev_sh h] using Tower₄.norm_frobenius_le_one (h.le x) l

theorem flat_pull [Nonempty Y] {ψ : X → Y} (m : D.IsMor E (CompletedUnramifiedIntegers p K) ψ) {t} (h : Tower₄.Hol K E t) :
    flat U (φ.comp (Hol.pull D E ψ)) t = flat U φ fun x => t (ψ x) := by
  have (l : ℤ) : Hol.pull D E ψ (sh E l t) = sh D l fun x => t (ψ x) := Hol.ext fun x => by
    rw [Hol.ev_pull (m.mono le_top), ev_sh h, ev_sh (h.comp m)]
  simp only [flat, AlgHom.comp_apply, this]

variable (K D) in
def ring : Subring (X → TiltCp p) where
  carrier := {t | Tower₄.Hol K D t}
  zero_mem' := Tower₄.Hol.const (zero_mem _)
  one_mem' := Tower₄.Hol.const (one_mem _)
  add_mem' := Tower₄.Hol.add
  mul_mem' := Tower₄.Hol.mul
  neg_mem' {t} h := zero_sub t ▸ (Tower₄.Hol.const (zero_mem _)).sub h

theorem hol (t : ring K D) : Tower₄.Hol K D t.1 := t.2

variable (U) in
def hom (m : .of φ ∈ spec D) : ring K D →+* (ut U Ω).T := by
  have H (t : ring K D) {x : (ut U Ω).T} (f : ℤ → Hol D) (h : ∀ l, CongruentModP₂ (frobeniusZPow p l x) (φ (f l)))
      (b : ∀ l x, ‖Tower₄.sharp (frobeniusZPow p l (t.1 x)) - Hol.ev D x (f l)‖ ≤ ‖(p : ℂ_[p])‖) : flat U φ t.1 = x :=
    CongruentModP₂.ext (fun _ => cg_flat m (hol t) _) fun n => ⟨(h _).1, add_le (h (-n)).2
      (neg_le (spec_le m (f := sh D (-n) t.1 - f (-n)) fun x => by rw [map_sub, ev_sh (hol t)]; exact b _ x)) _ (by simp)⟩
  refine .mk' ⟨⟨fun t => flat U φ t.1, H 1 1 (by simp [CongruentModP₂]) (by simp)⟩, fun a b => H _ (fun l => sh D l a.1 * sh D l b.1) (fun l => ?_) ?_⟩
    fun a b => H _ (fun l => sh D l a.1 + sh D l b.1) (fun l => ?_) fun l x => ?_
  · simpa using (cg_flat m (hol a) l).mul (cg_flat (U := U) m (hol b) l)
  · simp [ev_sh (hol a), ev_sh (hol b)]
  · simpa using (cg_flat m (hol a) l).add (cg_flat (U := U) m (hol b) l)
  · simpa [ev_sh (hol a), ev_sh (hol b)] using ((Tower₄.CongruentModP.self (Tower₄.norm_frobenius_le_one ((hol a).le x) l)).add (.self (Tower₄.norm_frobenius_le_one ((hol b).le x) l))).2

theorem hom_apply (m : .of φ ∈ spec D) (t) : hom U m t = flat U φ t.1 := rfl

theorem norm_co (i) : ‖flat U φ (co D · i)‖ = Pt.of φ (Hol.coord D i 1) := by
  rw [norm_flat (.coord i), sh_co, show ppow p 0 = 1 from Subtype.ext (zpow_zero _)]

theorem existsUnique_flat (D : Disc p ι X) {x : ι → (ut U Ω).T} (h : ∀ i, ‖x i‖ < 1) :
    ∃! φ : Hol D →ₐ[ℂ_[p]] Ω, .of φ ∈ spec D ∧ ∀ i, flat U φ (co D · i) = x i := by
  let e : PInvertedNaturals p →+* P.Phase.IntAwayPrime p := (PInvertedNaturals p).subtype.codRestrict _ fun ⟨_, n, m, h⟩ => ⟨n, m, h⟩
  have Z (a) (n : a ≠ 0) : pw (0 : (ut U Ω).T) (e a) = 0 := by
    rw [← norm_eq_zero, P.Phase.norm_fracPow, norm_zero, Real.zero_rpow (by simpa [e] using n)]
  let t (x : (ut U Ω).T) : AddChar (PInvertedNaturals p) Ω := ⟨fun a => (ut U Ω).sharp (pw x (e a)), by simp, fun a b => by
    obtain n | rfl := ne_or_eq x 0
    · simp [P.Phase.fracPow_add n]
    obtain rfl | n := eq_or_ne a 0
    · simp
    rw [Z a n, Z (a + b) fun z => n (Subtype.ext ((add_eq_zero_iff_of_nonneg (Rat.cast_nonneg.1 (Ser.exponent_nonneg₂ a))
      (Rat.cast_nonneg.1 (Ser.exponent_nonneg₂ b))).1 (congrArg Subtype.val z)).1)]
    simp⟩
  have T (x l) : t x (ppow p l) = (ut U Ω).sharp (frobeniusZPow p l x) := congrArg _ (P.Phase.fractionalPow_primePow x l)
  refine (existsUnique_congr fun φ => and_congr_right fun m => forall_congr' fun i => ⟨fun H => ?_, fun H a => ?_⟩).1
    (existsUnique_point D (fun i => t (x i)) (by simpa [t, Untilt.norm_sharp]))
  · exact CongruentModP₂.ext (fun _ => cg_flat m (.coord i) _) fun n => .of_eq
      (by rw [norm_frobeniusIterate]; exact Real.rpow_le_one (norm_nonneg _) (h i).le (by positivity)) (by rw [sh_co, H, T])
  obtain ⟨k, n, rfl⟩ := Tower₄.exists_eq_nsmul_ppow_neg a
  rw [AddChar.map_nsmul_eq_pow, T, ← H, sharp_fro_flat (.coord i), sh_co, ← map_pow]
  exact congrArg φ (Hol.ext fun x => by rw [map_pow, Hol.coord, Hol.coord, Hol.ev_mk (Disc.T_mem _ _), Hol.ev_mk (Disc.T_mem _ _), AddChar.map_nsmul_eq_pow])

theorem sh_const {ω} (h : ω ∈ Tower₄.PrimeFieldClosureInTilt p) (l) : sh D l (fun _ => ω) = algebraMap _ _ (Tower₄.sharp (frobeniusZPow p l ω)) :=
  Hol.ext (ev_sh (K := ℚ_[p]) (.const h) l)

theorem eq_of_periodic {T : Type} [NormedField T] [CharP T p] {x y : T} (a : ∀ᶠ n : ℕ in atTop, x ^ p ^ n.factorial = x)
    (b : ∀ᶠ n : ℕ in atTop, y ^ p ^ n.factorial = y) (h : ‖x - y‖ < 1) : x = y := by
  obtain ⟨n, a, b⟩ := (a.and b).exists
  by_contra z
  refine (pow_lt_self_of_lt_one₀ (norm_sub_pos_iff.2 z) h (Nat.one_lt_pow n.factorial_ne_zero hp.out.one_lt)).ne ?_
  rw [← norm_pow, sub_pow_char_pow, a, b]

theorem r_pow (a) : (ut U Ω).r a ^ p ^ U.f = (ut U Ω).r a := by
  obtain ⟨t, ⟨e, l⟩, -⟩ := U.existsUnique_digit (LF.mem_O.1 a.2)
  obtain ⟨t, rfl⟩ : ∃ b : LF.O K, b.1 = t := ⟨⟨t, LF.norm_le_of_near a.2 l⟩, rfl⟩
  have p0 : (p : K) ≠ 0 := by rw [← map_natCast (algebraMap ℚ_[p] K)]; exact (map_ne_zero _).2 (NeZero.ne _)
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 p0) l
  have : (a - t) ^ n = p * (⟨(a.1 - t.1) ^ n / p, LF.mem_O.2 (by simpa using div_le_one_of_le₀ h.le (norm_nonneg _))⟩ : LF.O K) :=
    Subtype.ext (mul_div_cancel₀ _ p0).symm
  have := congrArg (ut U Ω).r this
  rw [map_mul, map_natCast, CharP.cast_eq_zero (ut U Ω).T, zero_mul, map_pow, map_sub] at this
  rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero this), ← map_pow]
  exact congrArg _ (Subtype.ext e)

variable (U D) in
theorem exists_res (a) : ∃ ω ∈ Tower₄.PrimeFieldClosureInTilt p, ∀ (Ω : Geo p) (φ : Hol D →ₐ[ℂ_[p]] Ω), .of φ ∈ spec D → flat U φ (fun _ => ω) = (ut U Ω).r a := by
  let σ : C.Rec.Emb p K := IsAlgClosed.lift
  obtain ⟨ω, b, l⟩ := Tower₄.exists_residue ((LF.norm_emb σ a.1).trans_le a.2)
  have i := Tower₄.frobenius_mem_Fb b (-U.d σ)
  refine ⟨_, i, fun Ω φ m => eq_of_periodic (p := p) (Eventually.mono i fun n e => ((hom U m).map_pow ⟨_, Tower₄.Hol.const i⟩ _).symm.trans
    (congrArg (flat U φ) (funext fun _ => e))) (LF.eventually_pow_eq U.f_pos (r_pow a)) ?_⟩
  have A := cg_flat (U := U) m (.const i) (U.d σ)
  rw [sh_const i, frobenius_frobenius, add_neg_cancel, frobeniusIterate_zero, frobeniusIterate_natCast, φ.commutes] at A
  have B := (((ut U Ω).l_le σ _).trans ((ut U Ω).P.teichmullerResidue _ a)).trans_lt U.lt
  rw [map_sub, Untilt.apply_teichmuller, Untilt.l_const, ← map_pow] at B
  rw [← norm_algebraMap' Ω, map_sub] at l
  have C := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt B l)
  have r1 : ‖(ut U Ω).r a‖ ≤ 1 := not_lt.1 fun h => (lt_self_pow₀ h (Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt)).ne (by rw [← norm_pow, r_pow])
  have := ((CongruentModP₂.of_eq ((norm_pow _ (p ^ U.d σ)).trans_le (pow_le_one₀ (norm_nonneg _) r1)) rfl).add A.neg).le_iff (le_max_left _ _) |>.2 (le_max_right _ _)
  rw [sub_add_sub_cancel] at C
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_pow_char_pow, norm_pow, norm_sub_rev] at this
  exact not_le.1 fun h => (this.trans_lt (max_lt Ser.norm_p_lt C)).not_ge (one_le_pow₀ h)

variable (U D) in
theorem exists_rho : ∃ r : LF.O K →+* ring K D, ∀ (Ω : Geo p) (φ : Hol D →ₐ[ℂ_[p]] Ω) (m : .of φ ∈ spec D) a, hom U m (r a) = (ut U Ω).r a := by
  choose ω i e using exists_res U D
  let c : Tower₄.PrimeFieldClosureInTilt p →+* ring K D := ((Pi.constRingHom X _).comp (Tower₄.PrimeFieldClosureInTilt p).subtype).codRestrict _ fun a => Tower₄.Hol.const a.2
  have m := cpt_mem D D.nonempty.some
  let j := (hom (Ω := PadicComplexField₂ p) U m).comp c
  have I : Function.Injective j := (injective_iff_map_eq_zero j).2 fun a z => Subtype.ext <| by_contra fun n =>
    ((IsUnit.of_mul_eq_one (a := a) ⟨_, Tower₄.inv_mem_algClosurePrimeField a.2⟩ (Subtype.ext (mul_inv_cancel₀ n))).map j).ne_zero z
  let f (a) : Tower₄.PrimeFieldClosureInTilt p := ⟨_, i a⟩
  have J (a) : j (f a) = _ := e a (PadicComplexField₂ p) _ m
  exact ⟨c.comp (.mk' ⟨⟨f, I (by simp [J])⟩, fun _ _ => I (by simp [J])⟩ fun _ _ => I (by simp [J])), fun Ω φ m a => e a Ω φ m⟩

end ArtinSoluble.L.BerkovichSpaces.Far.CoverSections

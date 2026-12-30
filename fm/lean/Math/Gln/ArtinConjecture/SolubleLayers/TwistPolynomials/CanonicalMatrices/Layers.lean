import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Defs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField

noncomputable section

namespace ArtinSoluble.G.Can
open R Charts PlaceDescent Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ χ₀ : C.UnitValuedFunctions} {v : Place p}

variable (D) in
@[ext] structure BundledLayer where
  U : LimitField p
  is : IsLayer D U

namespace BundledLayer
variable (L : BundledLayer D)

theorem le_K : L.U ≤ D.K := L.is.isFld.reached.le_K

theorem gal : IsGaloisExt D.K.toSubgroup L.U := ⟨L.le_K, fun g hg => L.is.conj_mem g (D.setting_le_conjugationFixedField hg)⟩

abbrev sub : Subgroup D.GK := (L.U : Subgroup (𝔾 p)).subgroupOf D.K

instance : L.sub.Normal := ⟨fun x hx g => L.gal.conj_mem g g.2 x hx⟩

def Gal : Type := D.GK ⧸ L.sub

instance : Group L.Gal := inferInstanceAs (Group (D.GK ⧸ L.sub))
instance : Finite L.Gal := inferInstanceAs (Finite (D.GK ⧸ L.sub))
instance : Fintype L.Gal := .ofFinite _
instance : DecidableEq L.Gal := Classical.decEq _

def toGal : D.GK →* L.Gal := QuotientGroup.mk' L.sub

theorem toGal_surjective : Function.Surjective L.toGal := QuotientGroup.mk_surjective

theorem toGal_eq_one {g : D.GK} : L.toGal g = 1 ↔ (g : 𝔾 p) ∈ L.U := QuotientGroup.eq_one_iff g

def lift (g : L.Gal) : D.GK := Function.surjInv L.toGal_surjective g

@[simp] theorem toGal_lift (g : L.Gal) : L.toGal (L.lift g) = g := Function.surjInv_eq _ _

def cGal : L.Gal →* L.Gal :=
  QuotientGroup.map L.sub L.sub D.cK.toMonoidHom fun x hx => L.is.conj_mem _ D.conjugation_mem_conjugationFixedField x hx

@[simp] theorem toGal_conj (g : D.GK) : L.toGal (D.cK g) = L.cGal (L.toGal g) := rfl

variable (Q) in
def pl (z : Q × L.Gal) : Place p := (L.lift z.2 : 𝔾 p) • z.1.1.w

theorem place_mem_primesUnderProbes (z) : L.pl Q z ∈ primesUnderProbes Q := ⟨_, z.1.2, smul_mem_prime (L.lift z.2).2 _⟩

variable (Q) in
structure Splits : Prop where
  distinct : ∀ q ∈ Q, ∀ q' ∈ Q, q'.w ∈ q.w.prime D.K → q = q'
  split : ∀ q ∈ Q, q.w.Split D.K L.U

variable (χ Q) in
abbrev poly : Bool → Finset (Q × L.Gal) → C.Ω := C.P L.U C.inc χ (L.pl Q)

variable (D) in
abbrev K : BundledLayer D := ⟨D.K, .inl rfl⟩

instance : Unique (K D).Gal := ⟨⟨1⟩, (K D).toGal_surjective.forall.2 fun g => (K D).toGal_eq_one.2 g.2⟩

variable {L} {B : BundledLayer D}

def res (h : L.U ≤ B.U) : L.Gal →* B.Gal := QuotientGroup.map L.sub B.sub (.id _) fun _ hx => h hx

@[simp] theorem res_toGal (h : L.U ≤ B.U) (g : D.GK) : res h (L.toGal g) = B.toGal g := rfl

theorem res_surjective (h : L.U ≤ B.U) : Function.Surjective (res h) := .of_comp (g := L.toGal) B.toGal_surjective

theorem card_ker (h : L.U ≤ B.U) : Nat.card (res h).ker = L.U.toSubgroup.relIndex B.U := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := B.Gal)) (Eq.trans (b := Nat.card L.Gal) ?_
    (Subgroup.relIndex_mul_relIndex L.U.toSubgroup B.U D.K h B.le_K).symm)
  rw [← (res h).ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.2 (res_surjective h), Subgroup.card_top]

variable (L) in
theorem finite_ge : {B : BundledLayer D | L.U ≤ B.U}.Finite := by
  have le (A B : {B : BundledLayer D // L.U ≤ B.U}) (e : (res A.2).ker ≤ (res B.2).ker) : A.1.U ≤ B.1.U := fun g hg =>
    B.1.toGal_eq_one.1 (@e (L.toGal ⟨g, A.1.le_K hg⟩) (A.1.toGal_eq_one.2 hg))
  exact Finite.of_injective (fun B : {B : BundledLayer D // L.U ≤ B.U} => (res B.2).ker) fun A B e =>
    Subtype.ext (BundledLayer.ext (le_antisymm (le _ _ e.le) (le _ _ e.ge)))

namespace Splits
variable (h : L.Splits Q)
include h

theorem mono (le : L.U ≤ B.U) : B.Splits Q := ⟨h.distinct, fun q hq _ hg => le (h.split q hq hg)⟩

theorem split' (hv : v ∈ primesUnderProbes Q) : v.Split D.K L.U := let ⟨q, hq, k⟩ := hv; split_prime L.gal k (h.split q hq)

theorem I_le (hv : v ∈ primesUnderProbes Q) : v.I ≤ L.U := let ⟨q, hq, k⟩ := hv
  I_le_prime L.gal k (I_le_of_split (h.split q hq) fun g hg => D.K_fixed g (q.isDeep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hg))

theorem mem_prime (x : D.GK) (q : Q) (z) : (x : 𝔾 p) • q.1.w ∈ (L.pl Q z).prime L.U ↔ z = (q, L.toGal x) := by
  constructor
  · obtain ⟨q', y⟩ := z
    rintro ⟨l, hl, e⟩
    have k : ((x⁻¹ * (⟨l, L.le_K hl⟩ * L.lift y) : D.GK) : 𝔾 p) • q'.1.w = q.1.w := by
      simpa [mul_smul, inv_smul_eq_iff, pl] using e
    obtain rfl : q' = q := Subtype.ext (h.distinct _ q'.2 _ q.2 ⟨_, Subtype.prop _, k⟩)
    have := L.toGal_eq_one.2 (h.split _ q'.2 ⟨k, Subtype.prop _⟩)
    rw [map_mul, map_mul, (L.toGal_eq_one (g := ⟨l, _⟩)).2 hl] at this
    simpa [inv_mul_eq_one, eq_comm (a := y)] using this
  · rintro rfl
    exact ⟨_, (L.toGal_eq_one (g := x * (L.lift (L.toGal x))⁻¹)).1 (by simp), by simp [pl, mul_smul]⟩

theorem smul_mem (x : D.GK) (a z) : (x : 𝔾 p) • L.pl Q a ∈ (L.pl Q z).prime L.U ↔ z = (a.1, L.toGal x * a.2) := by
  simpa [mul_smul, pl] using h.mem_prime (x * L.lift a.2) a.1 z

theorem lines : Lines D L.U (L.pl Q) (Prod.map id L.cGal) where
  line z := line_prime le_rfl (smul_mem_prime (L.lift z.2).2 _) (probe_line_and_inert z.1.1 .K).1
  unram z := h.I_le (L.place_mem_primesUnderProbes z)
  distinct a b k := by simpa using (h.mem_prime _ _ _).1 k
  conj := fun ⟨q, y⟩ => by
    refine mem_prime_trans ?_ ((h.mem_prime (D.cK (L.lift y)) q _).2 (by simp))
    have := psmul (L.gal.conj_mem _ (D.cK (L.lift y)).2) (probe_line_and_inert q.1 L.is.isFld.reached).2
    have e : (D.cK (L.lift y) : 𝔾 p) = D.c * L.lift y * D.c⁻¹ := rfl
    simpa only [e, mul_smul, inv_smul_smul, pl] using this

theorem linesK : Lines D D.K (fun q : Q => q.1.w) id :=
  ⟨fun q => (probe_line_and_inert q.1 .K).1, fun q _ hg => L.le_K (h.I_le ⟨_, q.2, Place.mem_prime_self _ _⟩ hg),
    fun a b k => Subtype.ext (h.distinct _ a.2 _ b.2 k), fun q => (probe_line_and_inert q.1 .K).2⟩

theorem exists_mem_prime_of_mem_primesUnderProbes (hv : v ∈ primesUnderProbes Q) : ∃ z, v ∈ (L.pl Q z).prime L.U := by
  obtain ⟨q, hq, x, hx, rfl⟩ := hv
  exact ⟨_, (h.mem_prime ⟨x, hx⟩ ⟨q, hq⟩ _).2 rfl⟩

theorem above (le : L.U ≤ B.U) : Over B.U L.U (B.pl Q) (L.pl Q) (Prod.map id (res le)) where
  lower := (h.mono le).lines.distinct
  upper := h.lines.distinct
  mem := fun ⟨q, y⟩ => ((h.mono le).mem_prime _ _ _).2 (by rw [← res_toGal le, toGal_lift]; rfl)
  surj z _ hv := h.exists_mem_prime_of_mem_primesUnderProbes ⟨_, z.1.2, mem_prime_trans (mem_prime_of_le B.le_K hv) (smul_mem_prime (B.lift z.2).2 _)⟩

end Splits

variable (L Q) in
theorem card_le : Q.card ≤ Fintype.card {z : Q × L.Gal // Prod.map id L.cGal z = z} :=
  Fintype.card_coe Q ▸ Fintype.card_le_of_injective (fun q => ⟨(q, 1), by simp⟩) fun _ _ e => congrArg (·.1.1) e

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p} {c : ι → ι} {M : BundledLayer D}

omit [Fintype ι] [DecidableEq ι] in
theorem nice_all (h : C.Nice D.K χ w) : C.Nice D.K χ fun q : D.Probe => q.w :=
  ⟨⟨h.twist, h.reg, fun q => h.anti.through h.twist (K D).is.isFld (probe_line_and_inert q .K).1
    (fun g hg => D.K_fixed g (q.isDeep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hg)) (probe_line_and_inert q .K).2⟩, h.good, h.anti⟩

omit [Fintype ι] [DecidableEq ι] in
theorem through_K (h : C.Nice D.K χ w) (hv : v ∈ primesUnderProbes Q) : C.Through D.K χ v :=
  let ⟨q, _, k⟩ := hv; through_prime h.reg k ((nice_all h).through q)

omit [Fintype ι] [DecidableEq ι] in
theorem eventually_dominates (h : C.Nice D.K χ₀ w) (Q : Finset D.Probe) :
    ∀ᶠ χ in big C, C.Nice D.K χ (fun q : D.Probe => q.w) ∧ C.Dominates D.K (primesUnderProbes Q) χ χ₀ :=
  Filter.mem_generate_of_mem ⟨χ₀, Q, nice_all h, rfl⟩

variable (C) in
theorem eventually_full (hw : Lines D D.K w c) (hQ : ∀ i, w i ∈ primesUnderProbes Q) : ∀ᶠ χ in big C,
    Full c (rk D D.K) (C.P D.K C.red χ w).uncurry ∧ Full c (rk D D.K) (C.P D.K C.red (χ * C.om) w).uncurry := by
  have sp (i) : (w i).Split D.K D.Kω := let ⟨q, _, k⟩ := hQ i
    split_prime (gal ⟨_, step_Kω.1⟩) k (q.split_of_isAnticyclotomic Layer.isAnticyclotomic_top)
  obtain ⟨χ₀, n, r, H⟩ := C.base hw Function.injective_id (c' := c) (fun _ => rfl) sp
  have z : SkewPair c (rk D D.K) (0 : Pair ι C.κ) := ⟨fun _ _ _ => by simp, by simp [diff]⟩
  filter_upwards [eventually_dominates n Q] with χ ⟨_, d⟩
  refine ⟨fun P hP => ((d.simple le_rfl n.reg fun i => ⟨hQ i, n.through i⟩).2.2.spec C.red).trans
    ((H P 0 hP z).comp .inl), fun P hP => Spec.trans ?_ ((H 0 P z hP).comp .inr)⟩
  refine (d.dom (Bool × Finset ι) (fun _ => D.K) (fun _ => C.om) (·.1) (w '' ·.2) fun s =>
    ⟨le_rfl, Ctx.isFin_omega, r, Set.toFinite _, ?_⟩).spec C.red
  rintro _ ⟨i, -, rfl⟩
  exact ⟨hQ i, ((n.through i).mul_iff le_rfl Ctx.isFin_omega.1).2 fun g h1 h2 => by
    simp [Ctx.om, (D.mem_Kω.1 (sp i ⟨h1, h2⟩)).2]⟩

variable (M χ) in
structure Up : Prop where
  nice : C.Nice D.K χ fun q : D.Probe => q.w
  om : C.Reg D.K (χ * C.om)
  moves : ∀ v : Place p, ¬ v.Unram D.K M.U → C.Moves D.K χ v

variable (C M) in
theorem exists_up (hw : Lines D D.K w c) (hM : ∀ i, (w i).I ≤ M.U) :
    ∃ χ : C.UnitValuedFunctions, M.Up χ ∧ C.Passes D.K χ w ∧ Full c (rk D D.K) (C.P D.K C.red χ w).uncurry := by
  obtain ⟨χ₀, n, r, H⟩ := C.base hw (f := Empty.elim) (fun a => a.elim) (c' := id) (·.elim) (·.elim)
  obtain ⟨χ, tw, -, d, an, gd, mv, -⟩ := Ctx.exists_dominates (χ := fun _ : Unit => χ₀) (K D).is.isFld hw
    (fun _ => ⟨n.twist, n.reg.nondeg, n.through⟩) (cSet_ram (K D).is.isFld M.is.isFld M.gal).finite
    (fun v hv => ⟨not_inert le_rfl (by by_contra! k; exact hv (M.is.unram v k.1 k.2)),
      fun i k => hv (inf_le_left.trans (I_le_prime M.gal k (hM i)))⟩) bdd_empty
  obtain ⟨ps, dom⟩ := passes_of_dominates (d ()) tw n.toPasses
  exact ⟨χ, ⟨nice_all ⟨ps, gd fun _ => n.good, an fun _ => n.anti⟩, (d ()).reg _ le_rfl _ Ctx.isFin_omega r, mv⟩, ps,
    fun P hP => (dom.spec C.red).trans ((H P 0 hP ⟨fun _ a => a.elim, by simp [diff]⟩).comp .inl)⟩

variable (C) in
theorem eventually_up (h : M.Splits Q) : ∀ᶠ χ in big C, M.Up χ := by
  obtain ⟨χ₀, u, -⟩ := M.exists_up C h.linesK fun q => h.I_le ⟨_, q.2, Place.mem_prime_self _ _⟩
  filter_upwards [eventually_dominates u.nice Q] with χ ⟨n, d⟩
  exact ⟨n, d.reg _ le_rfl _ Ctx.isFin_omega u.om, fun v hv => d.moves v (u.moves v hv)⟩

theorem Up.movesOn (u : M.Up χ) (le : M.U ≤ L.U) (B : BundledLayer D) : C.MovesOn B.U L.U χ := fun v _ =>
  or_iff_not_imp_left.2 fun k => mul_one χ ▸ (u.nice.reg.isChar'.moves_iff B.le_K (Ctx.isFin_one B.le_K)).2
    (u.moves v fun h => k fun _ hg => le (h ⟨hg.1, B.le_K hg.2⟩))

theorem Up.reg (u : M.Up χ) (le : M.U ≤ L.U) : C.Reg L.U χ :=
  u.nice.reg.layer (fun _ => u.om) u.nice.twist.isChar (K D).is L.is L.le_K (u.movesOn le (K D))

theorem Up.through (u : M.Up χ) (h : L.Splits Q) (hv : v ∈ primesUnderProbes Q) : C.Through L.U χ v :=
  (through_K u.nice hv).mono le_rfl u.nice.reg.isChar' L.le_K (h.I_le hv)

theorem Up.dual {σ : Type} [Fintype σ] {η : σ → C.UnitValuedFunctions} (u : M.Up χ) (le : M.U ≤ L.U) (h : L.Splits Q)
    (d : C.Dual B.U L.U η) (s) : C.Reg B.U (χ * η s) ∧ ∀ z, C.Through B.U (χ * η s) (B.pl Q z) :=
  ⟨(d.reg_iff (u.nice.twist.isChar.mono B.le_K) (u.movesOn le B)).1 (u.reg le) s, fun z =>
    ((u.through (h.mono d.le) (B.place_mem_primesUnderProbes z)).mul_iff B.le_K (d.isFin s).1).2 fun g h1 h2 =>
      d.triv s g (h.split' (B.place_mem_primesUnderProbes z) ⟨h1, B.le_K h2⟩)⟩

end BundledLayer
end ArtinSoluble.G.Can

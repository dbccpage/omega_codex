import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.Occurrence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Site
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Cancellation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.DeterminedFactors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.MeasureProduct
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Face
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Modulus
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k k' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] [Field k'] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
open ZetaOperatorFamily

def graph {R : Type} [CommRing R] (s : R →+* k) (s' : R →+* k') : Subring (k × k') where
  carrier := {x | ∃ a b, s' b ≠ 0 ∧ s b * x.1 = s a ∧ s' b * x.2 = s' a}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨a, b, h⟩ => ⟨-a, b, by simpa using h⟩
  add_mem' := fun ⟨a, b, n, e, f⟩ ⟨c, d, m, g, h⟩ => ⟨a * d + c * b, b * d, by simp [n, m], by simp [← e, ← g]; ring, by simp [← f, ← h]; ring⟩
  mul_mem' := fun ⟨a, b, n, e, f⟩ ⟨c, d, m, g, h⟩ => ⟨a * c, b * d, by simp [n, m], by simp [← e, ← g]; ring, by simp [← f, ← h]; ring⟩

theorem graph_zero {R : Type} [CommRing R] {s : R →+* k} {s' : R →+* k'} (le : RingHom.ker s ≤ RingHom.ker s') (y) : (0, y) ∈ graph s s' → y = 0 :=
  fun ⟨_, _, n, e, f⟩ => (mul_eq_zero.1 (f.trans (le (e.symm.trans (mul_zero _))))).resolve_left n

theorem graph_comp {R B : Type} [CommRing R] [CommRing B] {s : R →+* k} {s' : R →+* k'} (f : B →+* R) : graph (s.comp f) (s'.comp f) ≤ graph s s' := fun _ ⟨a, b, h⟩ => ⟨f a, f b, h⟩

variable (𝔱) in
theorem high_ready (y : SimpleAt A 𝔶) : ∀ᶠ S in high A, S.IsDeep ∧ Ready 𝔱 A 𝔶 S := by
  filter_upwards [y.2, high_le y.1.eventually_isUnobstructed, high_le far_isLevel, (mem_inf_of_right (mem_principal_self _) : _ ∈ high A), y.1.unram] with S si U l hS un
  exact ⟨l.2, y.1, l.1, hS, U, (si _ _).isLine, un⟩

theorem val_graph (𝔞 : LevelAlphabet 𝔱 S) (dp : S.IsDeep) (R : Ready 𝔱 A 𝔶 S) {s : _ →+* k} {s' : _ →+* k'} (ge : Cond.locus {} 𝔶 S ≤ RingHom.ker s)
    (N : Nice (RingHom.ker s) (RingHom.ker s') 𝔶) (l) : (𝔞.val 𝔶 s l, 𝔞.val 𝔶 s' l) ∈ graph s s' := by
  have a := R.unob.at_of_std (std_zero ∅)
  have N' : Nice (Cond.locus {} 𝔶 S) _ 𝔶 := { N with ge := ge.trans N.ge }
  obtain ⟨x, y, no, h⟩ := (Frame.IsLine.defAtU (Z := 𝔞.set n) dp (R.unob.nice a).prime (R.unob.nice a).ge R.line (Set.forall_mem_range.2 (𝔞.letter n)) (R.unob.regAt a N')
    (Subring.subset_closure (.inl ⟨l, rfl⟩))).2
  exact ⟨x, y, no, LevelAlphabet.val_spec R N' s ge (fun _ no => Ne.isUnit fun z => no (N.ge z)) h, LevelAlphabet.val_spec R N' s' N'.ge (fun _ => Ne.isUnit) h⟩

theorem nice_summand {I 𝔭} (N : Nice I 𝔭 𝔶) {c m} (l : c + m ≤ n) : Nice (summand I c m) (summand 𝔭 c m) (summand 𝔶 c m) := by
  have v (i : Fin (m + 1)) : (sh c i : Fin (n + 1)).1 = c + i := Nat.mod_eq_of_lt (by omega)
  have δ (v g i) : subMap (OO W) D.K n c m ((uS _ _ m).δ v g i) = (uS _ _ n).δ v g (sh c i) := congrArg (fun P : Sol D.K m (𝒰 (OO W) D.K n) => P.δ v g i) (map_subMap l)
  exact ⟨N.prime.comap _, Ideal.comap_mono N.ge, Ideal.comap_mono N.le, fun w i j ne =>
    (N.avoids w (i := sh c i) (j := sh c j) (by simpa [Fin.ext_iff, v] using ne)).imp fun g h => by simpa only [Ideal.mem_comap, map_sub, map_mul, δ, epow, AlgHom.commutes] using h⟩

theorem locus_le (U : IsUnobstructed₃ 𝔶 S) {𝔠 : Cond D.K} (std : 𝔠.Std n b) {Z} (le : Z ⊆ 𝔠.zero) : Cond.locus { zero := Z } 𝔶 S ≤ 𝔠.locus 𝔶 S :=
  locus_mono (ideal_le le) le_rfl U U (std_zero Z).valid (U.at_of_std std)

variable (A 𝔶) in
def AllSimple : Prop := ∀ c k, c + k ≤ n → SimpleAt A (summand 𝔶 c k)
theorem AllSimple.self (y : AllSimple A 𝔶) : SimpleAt A 𝔶 := by have := y 0 n (by simp); rwa [summand_self] at this
theorem AllSimple.summand (y : AllSimple A 𝔶) {c m} (l : c + m ≤ n) : AllSimple A (summand 𝔶 c m) := fun c' m' l' => by
  rw [summand_summand l l' fun j _ => y.self.1.level.elim fun _ h => h (FlaggedLoci.mem_core (.zero j trivial))]; exact y _ _ (by omega)

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (C)

theorem high_face (y : AllSimple A 𝔶) : ∀ᶠ S in high A, letI 𝔞 := 𝔷.zetaAlphabet false S
    ∀ b e, ∃ (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (M : GeometricPointModule _ 𝔞.L) (f : _) (s : _ →+* M.k), ν.OnFace b 𝔞 C .ord e M f ∧ M.Simple ∧
    RingHom.ker s = Cond.locus { zero := {C.edge} } 𝔶 S ∧ M.g = s.comp (data _ _ n).toRingHom ∧ ν.Splits C f (s.comp (C.data₃ _ _).toRingHom) ∧ ∀ l, M.ρ l = 𝔞.val 𝔶 s l • 1 := by
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  have eq (S : D.K.Lev) : (zer D (C.c + (n + 1)) {C.edge}).locus 𝔶 S = Cond.locus { zero := {C.edge} } 𝔶 S := locus_congr <| le_antisymm
    (Ideal.span_mono fun r h => by
      induction h with
      | wt v _ i _ h => cases (if_neg (by omega)).symm.trans h
      | cut _ _ _ _ h => exact .cut _ _ _ _ h
      | _ => first | contradiction | (constructor <;> assumption)) (ideal_le subset_rfl)
  filter_upwards [EdgeLemmas.nonempty_site 𝔱 𝔷.𝒪 y.self.1, seed_locus y.self.1 (C.c + (n + 1)), forced_edgeDivisor (𝔱 := 𝔱) (C := C) y y.self (.inr n.lt_succ_self),
    ProductFormula₂.forced 𝔱 C y.self.1 (y _ _ l₂) (std_zero _) fun _ _ _ => rfl, high_le (far_summand y.self.1 C (std_zero _) fun _ _ _ => rfl),
    (y _ _ l₁).2, (y _ _ l₂).2, high_ready 𝔱 y.self] with S site sd fo ot su si₁ si₂ ⟨dp, R⟩ b e
  have := Fact.mk dp
  have ν : NumberedSplittingAlgebra (𝔱.fr n S) := Classical.arbitrary _
  replace sd := sd S R.2 R.large le_rfl
  rw [← eq]
  refine ⟨ν, site_face (𝔞 := 𝔷.zetaAlphabet false S) (site ν _ _ sd).some sd R.unob R.line ?_ ⟨?_, ?_, fun k _ s g j a b c d e => (fo k s g j a b c d e).1⟩ b e⟩
  · apply 𝔷.hasKatz <;> first | exact R.large | exact dp | exact ⟨le_rfl, fun _ h k => (k h).elim⟩ | exact fun m => R.large.l2 (Ideal.mem_sup_left m)
  · rw [eq, show Ideal.comap (C.constituentSubMap _ _) _ = _ from su]; exact (si₁ _ _).isLine
  · have := (R.unob.nice (R.unob.at_of_std (std_zero {C.edge}))).prime
    obtain ⟨k, _, s, ke⟩ := Sh.HomotopyMultiplicities.exists_field (Cond.locus { zero := {C.edge} } 𝔶 S)
    rw [eq, ← ke, show (RingHom.ker s).comap (C.other _ _) = _ from (ot k s ke).1]; exact (si₂ _ _).isLine

variable {𝔷} (𝔶) in
abbrev Holds (u : 𝔷.Units n S) (r : Bool) (s : 𝒰 (OO W) D.K n →+* k) : Prop := Times u (s.comp (C.data₃ _ _).toRingHom)
  ((𝔷.zetaAlphabet r S).val (summand 𝔶 C.c C.k) (s.comp (C.constituentSubMap _ _).toRingHom)) ((𝔷.zetaAlphabet r S).val (summand 𝔶 C.c' C.k') (s.comp (C.other _ _).toRingHom)) ((𝔷.zetaAlphabet r S).val 𝔶 s)

theorem high_holds (y : AllSimple A 𝔶) : ∀ᶠ S in high A, ∀ (u : 𝔷.Units n S) b e, HasFace u C b e → ∀ (k : Type) [Field k] (s : _ →+* k),
    Nice (Cond.locus { zero := {C.edge} } 𝔶 S) (RingHom.ker s) 𝔶 → ∀ r, Holds 𝔶 C u r s := by
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  filter_upwards [high_face C 𝔷 y, ProductFormula₂.forced 𝔱 C y.self.1 (y _ _ l₂) (std_zero _) fun _ _ _ => rfl, high_le (far_summand y.self.1 C (std_zero _) fun _ _ _ => rfl),
    y.self.2, (y _ _ l₁).2, (y _ _ l₂).2, high_ready 𝔱 y.self, high_ready 𝔱 (y _ _ l₁), high_ready 𝔱 (y _ _ l₂)] with S oc fo su si si₁ si₂ ⟨dp, R⟩ R₁ R₂ u b e face k _ s' N r
  obtain ⟨ν, M, f, s, oc, sim, ke, eg, sp, eρ⟩ := oc (C.c + b) e
  obtain ⟨k₂, fo⟩ := fo _ s ke
  have k₁ : RingHom.ker (s.comp (C.constituentSubMap _ _).toRingHom) = _ := (congrArg (summand · C.c C.k) ke).trans su
  have ge := (locus_le R.unob (std_zero _) (Set.empty_subset _)).trans ke.ge
  have w : s (uS _ _ n).w = 0 := ge ((R.unob.nice (R.unob.at_of_std (std_zero _))).ge (w_mem _ _))
  have H : Holds 𝔶 C u false s := by
    obtain ⟨g, e₀, pr, sp', ⟨j, o⟩, h⟩ := face false ν .ord M f (.inl rfl) oc sim (by
      rw [eg]; exact sup_le ((si (𝔱.fr n S) 𝔱.𝔫).rel.trans fun _ m => ge m) ((Ideal.span_singleton_le_iff_mem _).2 ((congrArg (fun P : Dat D.K n (𝒰 (OO W) D.K n) => s P.w) (map_data (O := OO W) (F := D.K) (n := n))).trans w)))
    obtain rfl := fo g j pr (e₀.trans eg) (fun v m => by rw [Qat, Qat, Summands₂.Q_map, Summands₂.Q_map]; exact (sp' ⟨⟨v, m⟩, v.2⟩).trans (sp ⟨⟨v, m⟩, v.2⟩).symm) o
    rw [(comps C s).2.2, (comps C s).2.1] at h
    obtain ⟨m, ρ, ρ', i, h, V, π, top, eπ⟩ := h _ (only_val _ (si₂ _ _) k₂)
    have e₁ : ∀ l, ρ l = _ := only_val _ (si₁ _ _) k₁ ⟨M.k, Fin (m + 1) → M.k, _, ρ⟩ (.id _) (RingHom.id_comp _).symm i
    obtain ⟨v, ne⟩ := exists_ne (0 : M.V)
    obtain ⟨L, one⟩ := Module.Projective.exists_dual_eq_one M.k ne
    obtain ⟨x, mx, rfl⟩ := top.ge (Submodule.mem_top (x := v))
    refine (congrArg₂ (Times u _ · _ ·) (funext fun l => ?_) (funext fun l => ?_)).mp (h (L ∘ₗ π ∘ₗ LinearMap.applyₗ x))
    · simp [e₁, one]
    · simp [(eπ l x mx).2, eρ, one]
  rw [← ke] at N
  have ot {k : Type} [Field k] (s : 𝒰 (OO W) D.K n →+* k) (w : s (uS _ _ n).w = 0) : RingHom.ker (s.comp (C.other _ _).toRingHom) = summand (RingHom.ker s) C.c' C.k' :=
    Ideal.ext fun r => (other_eq C s w r).congr_left
  exact times_spec dp H (graph s s') (graph_zero N.ge) (g' := s'.comp (C.data₃ _ _).toRingHom) (fun x => ⟨C.data₃ _ _ x, 1, by simp⟩)
    (fun l => graph_comp (C.constituentSubMap _ _).toRingHom (val_graph (s' := s'.comp (C.constituentSubMap _ _).toRingHom) _ dp R₁.2 k₁.ge (nice_summand N l₁) l))
    (fun l => graph_comp (C.other _ _).toRingHom (val_graph _ dp R₂.2 k₂.ge (by rw [ot s w, ot s' (N.ge w)]; exact nice_summand N l₂) l)) (val_graph _ dp R ge N) r

theorem isOne (dp : S.IsDeep) (R : Ready 𝔱 A 𝔶 S) {s : _ →+* k} (ge : Cond.locus {} 𝔶 S ≤ RingHom.ker s) (z : n = 0) :
    IsOne (s.comp (data _ _ n).toRingHom) ((𝔷.zetaAlphabet false S).val 𝔶 s) := by
  subst z
  have le := (R.unob.nice (R.unob.at_of_std (std_zero ∅))).ge
  refine ⟨rfl, fun _ m => ge (le m), fun val has l => ?_⟩
  obtain ⟨Q, _, q, su, kq⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : 𝕋 (OO W) D.K 0 →+* Q), Function.Surjective q ∧ RingHom.ker q = hecke (Cond.all (OO W) 0 {} S) := by
    generalize hecke (Cond.all (OO W) 0 {} S) = I
    exact ⟨_, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  obtain ⟨v, h, -⟩ := has_one 𝔱 dp R.large kq.ge
  obtain ⟨t, e⟩ := su (v (𝔷.op 0 S l.1))
  have key {B : Type} [CommRing B] {g : _ →+* B} {val} (has : (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val) (ke : hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g) : val (𝔷.op 0 S l.1) = g t := by
    obtain ⟨φ, rfl⟩ := fac su (kq.trans_le ke)
    rw [(has_one 𝔱 dp R.large ke).unique has (h.map φ)]; exact congrArg φ e.symm
  obtain ⟨_, -, o⟩ := R.line.line
  rw [key has fun _ m => ge (le m)]
  simpa using val_th (𝔷.zetaAlphabet false S) ge (l := l) (a := t) (b := 1) (by rw [Frame.Th, RingHom.map_one, one_mul]; exact key o.has fun _ m => ThetaCoefficients.gen_eq_zero.2 (le m)) (by simp)

theorem eventually_live_of_allSimple (y : AllSimple A 𝔶) : ∀ᶠ S in high A, ∀ (k : Type) [Field k] [CharZero k] (s : _ →+* k), Nice (Cond.locus { zero := .univ } 𝔶 S) (RingHom.ker s) 𝔶 →
    n = 0 ∨ IsNonvanishingOnModuli ((𝔷.zetaAlphabet false S).val 𝔶 s) := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases z : n = 0
  · exact .of_forall fun _ _ _ _ _ _ => .inl z
  obtain ⟨C, e⟩ : ∃ C : Cut n, C.k' = 0 := ⟨⟨n - 1, 0, true, by omega⟩, rfl⟩
  obtain ⟨l₁, l₂, -⟩ := cut_le C
  filter_upwards [ih C.k (by have := C.sum; omega) (y.summand l₁), high_holds C 𝔷 y, high_le (y.self.1.summand_locus l₁), high_le (y.self.1.summand_locus l₂),
    high_ready 𝔱 y.self, high_ready 𝔱 (y _ _ l₁), high_ready 𝔱 (y _ _ l₂)] with S ih H su₁ su₂ ⟨dp, R⟩ ⟨_, R₁⟩ ⟨_, R₂⟩ k _ _ s N
  obtain ⟨u, -, face⟩ := ZetaOperatorFamily.exists_face (C := C) (𝔷 := 𝔷) dp R.large 0
  have N₁ := nice_summand N l₁
  have N₂ := nice_summand N l₂
  rw [su₁ _ (R.unob.at_of_std (std_zero .univ)) rfl fun _ _ _ => trivial] at N₁
  rw [su₂ _ (R.unob.at_of_std (std_zero .univ)) rfl fun _ _ _ => trivial] at N₂
  refine .inr (live_of_times R.large (H _ _ _ (face true).2 k s { N with ge := (locus_le R.unob (std_zero .univ) (Set.subset_univ _)).trans N.ge } false) ?_ ?_)
  · rw [(comps C s).2.1]
    exact (ih k (s.comp (C.constituentSubMap _ _).toRingHom) N₁).imp_left (isOne 𝔷 dp R₁ ((locus_le R₁.unob (std_zero .univ) (Set.subset_univ _)).trans N₁.ge))
  · rw [(comps C s).2.2]
    exact isOne 𝔷 dp R₂ (fun r m => (other_eq C s (N.ge ((R.unob.nice (R.unob.at_of_std (std_zero _))).ge (w_mem _ _))) r).trans
      (N₂.ge (locus_le R₂.unob (std_zero .univ) (Set.subset_univ _) m))) e

theorem exists_foot (U : IsUnobstructed₃ 𝔶 S) (b) : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (s : _ →+* k), RingHom.ker s = (zer D b .univ).locus 𝔶 S ∧
    ∀ Z, Nice (Cond.locus { zero := Z } 𝔶 S) (RingHom.ker s) 𝔶 := by
  have a := U.at_of_std (std_zero_condition (b := b) .univ)
  have := (U.nice a).prime
  obtain ⟨k, _, s, e⟩ := Sh.HomotopyMultiplicities.exists_field ((zer D b .univ).locus 𝔶 S)
  exact ⟨k, _, charZero s fun z => (U.p_mem a).1 (e.le z), s, e, fun Z => e ▸ { U.nice a with ge := locus_le U (std_zero_condition _) (Set.subset_univ _) }⟩

theorem high_ne (y : AllSimple A 𝔶) (ne : n ≠ 0) (b) : ∀ᶠ S in high A, ∀ l : (𝔷.zetaAlphabet true S).L, ∃ l' : (𝔷.zetaAlphabet true S).L, l'.1.1 = l.1.1 ∧ l'.1.2.S = l.1.2.S ∧
    (𝔷.zetaAlphabet true S).val 𝔶 (gen ((blk D b).locus 𝔶 S)) l' ≠ 0 := by
  filter_upwards [eventually_live_of_allSimple 𝔷 y, high_ready 𝔱 y.self] with S live ⟨dp, R⟩ l
  obtain ⟨k, _, _, s, ke, ni⟩ := exists_foot R.unob b
  obtain ⟨N, hN, -, reg⟩ := l.2.reg rfl
  have := (R.unob.nice (R.unob.at_of_std (std_blk (b := b)))).prime
  have le : (blk D b).locus 𝔶 S ≤ (zer D b .univ).locus 𝔶 S := locus_mono
    (ClearPoints.ideal_mono (fun _ _ _ => id) (fun _ _ => trivial) le_rfl subset_rfl id) le_rfl R.unob R.unob std_blk.valid (R.unob.at_of_std (std_zero_condition _))
  replace le : RingHom.ker (gen ((blk D b).locus 𝔶 S)) ≤ RingHom.ker s := fun _ m => ke.ge (le (ThetaCoefficients.gen_eq_zero.1 m))
  by_contra! z
  refine (live k s (ni _)).resolve_left ne dp _ _ l.2.le N hN reg fun U g j h => graph_zero le _ ?_
  rw [← z ⟨(cosetLetter dp l.2.le U g j).1, l.2.le, fun _ => ⟨N, hN, h, reg⟩, (cosetLetter dp l.2.le U g j).2.letter⟩ rfl rfl]
  exact val_graph (s := gen ((blk D b).locus 𝔶 S)) (𝔷.zetaAlphabet false S) dp R (fun _ m => ThetaCoefficients.gen_eq_zero.2 (locus_le R.unob std_blk (Set.empty_subset _) m)) { ni ∅ with ge := le } (cosetLetter dp l.2.le U g j)

theorem high_sign (y : AllSimple A 𝔶) : ∀ᶠ S in high A, ∀ {u u' : 𝔷.Units n S} {b b' e e'}, HasFace u C b e → HasFace u' C b' e' → ∀ c : _ → ℤ_[p],
    (∀ κ, (u' κ).1 = algebraMap (OO (𝔱.fr n S).Λ) _ (ultraLimitHom _ fun _ => algebraMap ℤ_[p] _ (c κ)) * (u κ).1) → ∀ κ, c κ = 1 := by
  filter_upwards [eventually_live_of_allSimple 𝔷 y, high_holds C 𝔷 y, high_ready 𝔱 y.self] with S live H ⟨dp, R⟩ u u' b b' e e' h h' c eq κ
  obtain ⟨k, _, _, s, -, N⟩ := exists_foot R.unob 0
  obtain ⟨T, le, reg⟩ := ZetaOperatorFamily.exists_reg (𝔷 := 𝔷) dp R.large (κ := κ) (T := 𝔷.X κ ⊔ S) ⟨le_rfl, by intros; first | contradiction | simp_all⟩
  have := Times.unique dp (times_scale (H _ _ _ h k s (N _) false) eq) (H _ _ _ h' k s (N _) false)
  let j := ((((s.comp (C.data₃ _ _).toRingHom).comp (C.in₀ _ _).toRingHom).comp (𝔱.fr n S).ι).comp ((ultraLimitHom _).comp (Pi.constRingHom StageIndex₂ _))).comp (algebraMap ℤ_[p] _)
  refine (map_eq_one_iff j (StableLevel.padicInt_ringHom_injective₃ j)).1 (by_contra fun no => ?_)
  exact (live k s (N _)).resolve_left (by have := C.sum; omega) dp κ T le.1 ⊥ (by simp) reg fun U g i _ => eq_zero_of_mul_eq_self_left no (congrFun this (cosetLetter dp le.1 U g i))

theorem exists_units (y : AllSimple A 𝔶) (b) : ∀ᶠ S in high A, ∃ u : 𝔷.Units n S, IsUnits u C 𝔶 b := by
  filter_upwards [high_sign C 𝔷 y, high_holds C 𝔷 y, high_ready 𝔱 y.self] with S sign H ⟨dp, R⟩
  obtain ⟨u, e, face⟩ := ZetaOperatorFamily.exists_face (C := C) (𝔷 := 𝔷) dp R.large b
  choose c e using e
  have eq : u true = u false := funext fun κ => Units.ext (by
    rw [e, sign (face _).2 (face _).2 c e, RingHom.map_one, ← Pi.one_def, RingHom.map_one, RingHom.map_one, one_mul])
  refine ⟨u false, (face _).1, Bool.rec (face _).2 (eq ▸ (face true).2), fun r x N => ?_⟩
  have := N.prime
  exact H _ _ _ (face _).2 _ (gen x) (by rwa [show RingHom.ker (gen x) = x from Ideal.ext fun _ => ThetaCoefficients.gen_eq_zero]) r

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂

import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocus
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.CharacterSum
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Edge.Map
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂.CharacterSumInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open scoped An
open Pat (OO)
open Gal (wildLev)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] [IsCNL R] [PComplete p R] {u : D.B.PrimesAboveP D.K.K}
  {dual : Bool} {P : RankInduction₂.Par D.K n R} {k : Fin (n + 1) → ℤ}

variable (u dual P) in
def chr (s : u.K.fixingSubgroup) (i : Fin (n + 1)) : R := P.δ (ParallelLocusPoints.wp u) (ParallelLocusPoints.toDec u (cond dual s⁻¹ s)) i

variable (u dual P k) in
structure HasCyclotomicWeights : Prop where
  ex : ∀ i, ∃ d : (wildLev D.K).H →* Rˣ, (∀ x, residue R (d x) = 1) ∧ ∀ (v : RankInduction₂.WildPrime D.K) (g : Gal.Dec v.1), (d ((wildLev D.K).loc v.1.place g.1)).1 = P.δ v g i
  wt : ∀ i (s : u.K.fixingSubgroup), HasDeg s.1 0 → chr u dual P s i = padicIntHom p R (fixingCyclotomicCharacter s ^ k i).1

variable (u) in
structure HasWt (d : (wildLev D.K).H →* Rˣ) (k : ℤ) : Prop where
  small : ∀ g, (d g).1 - 1 ∈ maximalIdeal R
  wt : ∀ s : u.K.fixingSubgroup, HasDeg s.1 0 → (d ((wildLev D.K).loc (D.B.place u.emb) (D.B.dec u.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ k).1

theorem HasCyclotomicWeights.sub (h : HasCyclotomicWeights u dual P k) (c m) : HasCyclotomicWeights u dual (P.sub c m) fun i => k (RankInduction₂.sh c i) := ⟨fun _ => h.ex _, fun _ => h.wt _⟩

theorem HasCyclotomicWeights.hasWt (h : HasCyclotomicWeights u dual P k) : HasWt u (cond dual (determinantAboveP P)⁻¹ (determinantAboveP P)) (∑ i, k i) := by
  choose d one e using h.ex
  have eq (x) : (cond dual (determinantAboveP P)⁻¹ (determinantAboveP P) x).1 = ∏ i, (d i (cond dual x⁻¹ x)).1 := by
    rw [MainConjecturePropagation.EdgeProductFormula.determinantAboveP_eq (ω := ∏ i, d i) (by simp [e]), ← Units.coe_prod]
    cases dual <;> simp
  refine ⟨fun g => (residue_eq_zero_iff _).1 (by rw [eq, map_sub, map_prod]; simp [one]), fun s z => ?_⟩
  have pw (x : ℤ_[p]ˣ) : x ^ ∑ i, k i = ∏ i, x ^ k i := map_prod (zpowersHom _ x) (fun i => Multiplicative.ofAdd (k i)) .univ
  rw [eq, pw, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h.wt i s z, chr, ← e, ParallelLocusPoints.toDec_val, show (ParallelLocusPoints.wp u).1.place = _ from (D.K.mover_smul _).symm, Fld.Lev.loc_smul _ (D.K.mover_mem _)]
  cases dual
  · rfl
  · congr 2
    simp only [cond_true, Subgroup.coe_inv, map_inv]
    exact (map_inv ((wildLev D.K).locHom (D.B.place u.emb)) ⟨_, An.Find.dec_mem (F := D.K) D.B u.emb s⟩).symm

variable [Fact (7 ≤ p)] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {𝔬 : FieldChoices 𝔨 𝔫} [Algebra (OO W) R] {f : L.Op.Witt p →+* R} [IsLocalHom f]
  {Q : ∀ N, (Fin N → ℤ) → 𝕆 R → Sys D.K R → Prop}

variable (S W u 𝔬 f Q) in
structure Rules : Prop where
  one : ∀ {χ : D.K.G →* Rˣ} {Θ : Sys D.K R} {k : ℤ}, Small (𝔬.X ⊔ S) (.ofChar χ) →
    (∀ (c : ThetaCoefficientIndex D.K) c', 𝔬.X ⊔ S ≤ c.S → c.Terms c' → c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = algebraMap _ R (Pat.ultraLimitHom W fun i => (c' i.2).of (𝔬.one W))) →
    (∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (D.B.loc D.K.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k)) → Q 1 ![k] (determinantAtP u (.ofChar χ)) Θ
  add : ∀ {a b : ℕ} {w w' ω ω' d d' κ} {Θ Θ₁ Θ₂ : Sys D.K R} {c : R}, IsUnit c → Q (a + 1) w ω Θ₁ → Q (b + 1) w' ω' Θ₂ → HasWt u d (∑ i, w i) → HasWt u d' (∑ i, w' i) →
    StrictAnti (Fin.append w w') → κ = 𝔬.unit f a b d d' ∨ κ = 𝔬.unit f b a d' d → (∀ T ≥ 𝔬.X ⊔ S, Θ T = c • (glob (wildLev D.K) T κ * Θ₁ T * Θ₂ T)) →
    Q _ (Fin.append w w') (ω * ω') Θ

theorem Rules.sum (q : Rules S W u 𝔬 f Q) (ne : (tames (𝔬.X ⊔ S)).Nonempty) {Θ} (h : IsSum S W 𝔬 dual f n P Θ) (wt : HasCyclotomicWeights u dual P k) {w} (anti : StrictAnti w)
    (e : k = w ∨ k = w ∘ Fin.rev) : Q _ w (algebraMap R _ (∏ i, chr u dual P (art u.K primeUnit₂) i)) Θ := by
  induction h with
  | @one P Θ χ sm δ eq =>
    have c (s) : (χ (D.B.loc D.K.K u.emb s)).1 = chr u dual P s 0 := by
      rw [isConj_iff_eq.1 (χ.map_isConj (b := (ParallelLocusPoints.toDec u s).1) (isConj_iff.2 ⟨ParallelLocusPoints.mv u, rfl⟩) : IsConj (χ (D.B.loc D.K.K u.emb s)) _), δ, chr]
      cases dual <;> simp
    have hw : w = ![k 0] := funext (Fin.forall_fin_one.2 (by obtain rfl | rfl := e <;> rfl))
    have := q.one (sm _ le_sup_right ne) eq fun s d => (c _).trans (wt.wt 0 _ ((Blk.exists_weil_iff _ 0).1 ⟨s.1, rfl, d⟩))
    simpa [hw, determinantAtP, cpt, c] using this
  | @add n P Θ Θ₁ Θ₂ c _ _ eq ih₁ ih₂ =>
    have s₁ (i : Fin (n + 1)) : (RankInduction₂.sh 0 i : Fin (n + 1 + 1)) = i.castSucc := Fin.ext (by simp [RankInduction₂.sh])
    have s₂ (i : Fin (0 + 1)) : (RankInduction₂.sh (n + 1) i : Fin (n + 1 + 1)) = .last _ := Fin.ext (by simp [RankInduction₂.sh])
    have w₁ := wt.sub 0 n
    have w₂ := wt.sub (n + 1) 0
    simp only [s₁, s₂] at w₁ w₂
    replace ih₂ := ih₂ w₂ (fun i j l => by omega) (.inl rfl)
    have pr (s) : ∏ i, chr u dual P s i = (∏ i, chr u dual (P.sub 0 n) s i) * ∏ i, chr u dual (P.sub (n + 1) 0) s i := by
      rw [Fin.prod_univ_castSucc]; simp [chr, RankInduction₂.Par.sub, s₁, s₂]
    rw [pr, map_mul]
    obtain rfl | rfl := e
    · have ap : Fin.append (fun i => k i.castSucc) (fun _ : Fin (0 + 1) => k (.last _)) = k := (Fin.append_right_eq_snoc _ _).trans (Fin.snoc_init_self k)
      have := q.add (c.isUnit.map f) (ih₁ w₁ (w := fun i => k i.castSucc) (anti.comp_strictMono Fin.strictMono_castSucc) (.inl rfl)) ih₂ w₁.hasWt w₂.hasWt (by rwa [ap])
        (by cases dual; exacts [.inl rfl, .inr rfl]) eq
      rwa [ap] at this
    · simp only [Function.comp_apply, Fin.rev_last, Fin.rev_castSucc] at w₁ w₂ ih₂
      have ap : Fin.append (fun _ : Fin (0 + 1) => w 0) (Fin.tail w) = w ∘ Fin.cast (by omega) := (Fin.append_left_eq_cons _ _).trans (by rw [Fin.cons_self_tail])
      have cast {N ω} (e : N = n + 1 + 1) (h : Q N (w ∘ Fin.cast e) ω Θ) : Q _ w ω Θ := by subst e; exact h
      have := q.add (Θ := Θ) (κ := LocalAtP.TrivialZeros₂.TrivialZeroProductFormula.faceUnit 𝔬 f n 0 P dual) (c.isUnit.map f) ih₂ (ih₁ w₁ (w := Fin.tail w) (anti.comp_strictMono Fin.strictMono_succ) (.inr rfl)) w₂.hasWt
        (by rw [← Equiv.sum_comp Fin.revPerm]; exact w₁.hasWt) (by rw [ap]; exact fun _ _ l => anti l) (by cases dual; exacts [.inr rfl, .inl rfl])
        fun T l => by rw [eq T l, mul_right_comm]
      rw [ap, mul_comm] at this
      exact cast _ this

theorem Rules.gen (q : Rules S W u 𝔬 f Q) [Ints p W] [Fits p W] [Big D W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔓} {z : ParallelLocusPoint 𝔣 𝔫 𝔓} (h : z.IsGen) (hu : D.B.place u.emb ∈ D.V)
    {φ : z.R →+* R} [IsLocalHom φ] {Θ} (sum : IsSum S W 𝔬 dual f _ (z.sol.toPar.map φ) Θ) : Q D.N D.h (𝕆.map φ (determinantAtP u (z.rep dual))) Θ := by
  obtain ⟨σ, hσ, c⟩ : ∃ σ : Equiv.Perm (Fin (2 * D.b + 1)), (D.h ∘ σ = D.h ∨ D.h ∘ σ = D.h ∘ Fin.rev) ∧ ∀ s i, chr u dual (z.sol.toPar.map φ) s i = φ (An.chars 𝔣 z.g u dual (σ i) s) := by
    by_cases c : An.inP u = dual
    exacts [⟨Fin.revPerm, .inr rfl, by simp [z.chars_eq h, c, chr]⟩, ⟨1, .inl rfl, by simp [z.chars_eq h, c, chr]⟩]
  rw [determinantAtP, ← 𝕆.of_C, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C, h.det_eq, ← Equiv.prod_comp σ, map_prod φ]
  simp only [← c]
  refine q.sum (h.good 𝔬 dual).tame sum ⟨fun i => ?_, fun i s d => ?_⟩ ParallelLocusPoints.anti hσ
  · obtain ⟨d, e⟩ : ∃ d : (wildLev D.K).H →* z.Rˣ, ∀ (v : RankInduction₂.WildPrime D.K) (g : Gal.Dec v.1), (d ((wildLev D.K).loc v.1.place g.1)).1 = z.sol.δ v g i := by
      refine ⟨(Units.map (z.g.comp (𝔣.ι.comp ((Pat.ultraLimitHom _).comp (Pi.constRingHom _ _)))).toMonoidHom).comp ((𝔣.y.δ i).comp ((wildLev D.K).mapH S le_rfl).toMonoidHom), fun v g => ?_⟩
      rw [← z.g_δ, ← (RingHom.sub_mem_ker_iff z.g).1 (z.rel h (Ideal.mem_sup_left (𝔣.δ _ _ _))), ← Fld.Lev.levelNormHom_loc (S' := wildLev D.K) (S := S) (hw := v.2) (ha := g.1.2)]
      all_goals rfl
    refine ⟨(Units.map φ.toMonoidHom).comp d, fun x => ?_, fun v g => congrArg φ (e v g)⟩
    rw [← (wildLev D.K).prod_incl_proj x, map_prod, Units.coe_prod, map_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    obtain ⟨g, k⟩ := toCl_surjective _ _ ((wildLev D.K).proj v x)
    rw [← k, ← cl_coe, ← (wildLev D.K).loc_place]
    have one (v g) : residue z.R (z.sol.δ v g i) = 1 := Ideal.Quotient.eq.2 (LocalAtP.Pl.uP_mem z.s (.inl (.loc (.par (.δ v g i)))))
    refine (congrArg (fun y => residue R (φ y)) (e ⟨v, (wildLev D.K).mem_primes.1 v.2⟩ ⟨⟨g, g.2.2⟩, g.2.1⟩)).trans ?_
    simp only [← ResidueField.map_residue, one, map_one]
  · rw [c, (z.hasWeights_at_point h hu dual).eq _ s d, ← padicIntHom_unique (f := φ.comp ((An.scalars z.g).comp (algebraMap ℤ_[p] W)))]; rfl

end ArtinAllFields.EF.Companions₂.CharacterSumInduction

import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CoefficientPairDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.GluingMeasures
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.HeckeCentral
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcGluing
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO)
open MC (𝔸 co)
open LocalAtP (meas)
variable {p : ℕ} [Fact p.Prime] {W B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b m : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S}

namespace FaceGluing
variable {k E : Type} [Field k] [Ring E] [Algebra k E] {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Sh.Num D.K}

open scoped CategoryTheory in
theorem of_has {L : Type} {op : L → 𝔣.Ops 𝔫} (lt : ∀ l, 𝔣.IsLetter (op l)) {τ val} {g : R →+* k} (i : 𝕋 (OO W) D.K n →+* R) (h : 𝔣.Has τ (g.comp i) val)
    {ℓ : E →ₗ[k] k} {ρ} (w : ∀ w, val (FreeMonoid.lift op w) = ℓ (FreeMonoid.lift ρ w)) : Coef g (𝔣.polys (.range op)) op val ℓ ρ := by
  refine ⟨(ThetaCoefficients.valAdd h).map_add, ⟨_, rfl, fun T m => ?_⟩, w⟩
  replace m : T ∈ 𝔣.polys ∅ := Subring.subset_closure (.inr m)
  obtain ⟨t, gr⟩ := ThetaCoefficients.exists_graph m
  refine ⟨i t, fun X Y y => Eq.trans (?_ : _ = val (X * Y * T)) (ThetaCoefficients.val_right h _ gr (X * Y))⟩
  obtain ⟨c, e⟩ := h.2
  obtain ⟨H⟩ : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ (g.comp i) Y ≫ 𝔣.op τ _ T) (𝔣.op τ _ T ≫ 𝔣.op τ _ Y) := Sh.AutomorphicLocus.central (Set.forall_mem_range.2 lt) y m
  rw [mul_assoc, mul_assoc, ← e, ← e, ThetaCoefficients.op_mul X, ThetaCoefficients.op_mul X, ThetaCoefficients.op_mul T, ThetaCoefficients.op_mul Y]
  exact ThetaCoefficients.val_htpy c (H.compRight _)

theorem th_of {J} (h : 𝔣.IsLine 𝔫 J) {g : 𝕋 (OO W) D.K n →+* k} {val} (H : 𝔣.Has (𝔣.ord 𝔫) g val) (e : RingHom.ker g = J) {X a c} (t : 𝔣.Th J X a c) : g c * val X = g a := by
  have ex {R : Type} [CommRing R] {g : R →+* k} {J} (e : RingHom.ker g = J) : ∃ φ : FractionRing (R ⧸ J) →+* k, φ.comp (RankInduction₂.gen J) = g := by
    subst e; have := RingHom.ker_isPrime g
    exact ⟨IsFractionRing.lift g.kerLift_injective, RingHom.ext fun r => IsFractionRing.lift_algebraMap g.kerLift_injective (Ideal.Quotient.mk _ r)⟩
  obtain ⟨φ, rfl⟩ := ex e
  rw [h.unique φ H]; exact (φ.map_mul _ _).symm.trans (congrArg φ t)

theorem lift_map {L L' : Type} {M : Type*} [Monoid M] (f : L → M) (i : L' → L) (w) : FreeMonoid.lift f (FreeMonoid.map i w) = FreeMonoid.lift (f ∘ i) w := by
  induction w using FreeMonoid.inductionOn' <;> simp [*]

variable {𝔞 : LevelAlphabet 𝔱 S} (a : 𝔞.Arc 𝔶 b C 𝔦)

theorem ker_le : RingHom.ker a.g ≤ 𝔦.comap (C.data₃ _ _) := fun r m =>
  Ideal.mem_comap.2 (a.ker_s.le (by rw [RingHom.mem_ker] at m ⊢; rw [← a.ov, m, map_zero]))

theorem ker_other (E : 𝔞.Edge A 𝔶 b C 𝔦) : RingHom.ker (a.g.comp (C.in₂ _ _).toRingHom) = RankInduction₂.hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S) := by
  refine le_antisymm (fun r m => ?_) fun r m => a.prod (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₂ (OO W) D.K) m)))
  rw [← E.other_eq, Ideal.mem_comap, Ideal.mem_comap, ← AlgHom.comp_apply, ← C.data₃_comp.2.2]
  exact ker_le a m
end FaceGluing

theorem exists_glue (E : (𝔷.zetaAlphabet true S).Edge A 𝔶 b C 𝔦) {a : (𝔷.zetaAlphabet true S).Arc 𝔶 b C 𝔦} (rd : ZetaOperatorFamily.Reads u a) {𝔭 : Ideal (C.𝕋₃ (OO W) D.K)} (pr : 𝔭.IsPrime)
    (le : 𝔦.comap (C.data₃ _ _) ≤ 𝔭) {θ} (o : Other (S := S) 𝔷 (RankInduction₂.hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) (𝔭.comap (C.in₂ _ _)) θ) :
    ∃ Γ : Glue a.g 𝔭 (fun X : (𝔱.fr n S).polys ((𝔷.zetaAlphabet true S).set n) => a.val X.1) fun X : (𝔱.fr C.k S).polys ((𝔷.zetaAlphabet true S).set C.k) => a.val₁ X.1,
    ∀ (B R : Type) [CommRing B] [IsCNL B] [CommRing R] (y : C.𝕋₃ (OO W) D.K →+* B) (j : B →+* R) (f' : (𝔱.fr n S).Ops 𝔱.𝔫 → R) (f : (𝔱.fr C.k S).Ops 𝔱.𝔫 → R),
      IsLocalHom y → RingHom.ker a.g ≤ RingHom.ker y → (∀ r ∉ 𝔭, IsUnit (j (y r))) → Γ.Pair (j.comp y) (f' ·.1) (f ·.1) →
      ∀ κ T, 𝔷.X κ ⊔ S ≤ T → 𝔷.Reg S κ T ⊥ → ∀ μ μ' : 𝔸 B T.LevelClassGroup, (∀ c, j (meas μ' c) = f' (coef n S 𝔷 κ T c)) →
        (∃ K, ∀ c, f (coef C.k S 𝔷 κ T c) = K * j (meas μ c)) ∨ (∀ c, meas μ c = y (C.in₂ _ _ (θ (coef C.k' S 𝔷 κ T c)))) → Divides j μ μ' := by
  have dp : S.IsDeep := by let L : A.Level := ⟨S, E.other.level⟩; exact L.isDeep
  obtain ⟨M, ρ₁, val₂, v, f, inj, has, prod, word⟩ := rd
  obtain ⟨Q, _, _, g, _, φ, su, i, eq, -⟩ := CancellationLemmas₂.of_times (prod 0)
  have ker : RingHom.ker g = RingHom.ker a.g := by rw [← RingHom.ker_comp_of_injective g i, eq, RingHom.ker_comp_of_injective _ inj]
  replace le := ker.le.trans ((FaceGluing.ker_le a).trans le)
  obtain ⟨𝔮, _, rfl⟩ : ∃ 𝔮 : Ideal Q, 𝔮.IsPrime ∧ 𝔮.comap g = 𝔭 :=
    ⟨_, Ideal.map_isPrime_of_surjective su le, (Ideal.comap_map_of_surjective' g su _).trans (sup_of_le_left le)⟩
  obtain ⟨_, sm⟩ : ∃ _ : Module Q (Module.End M.k M.V), ∀ (b : Q) (e : Module.End M.k M.V), φ b • e = b • e := ⟨.compHom _ φ, fun _ _ => rfl⟩
  have nt : g (C.in₂ _ _ (θ 1)) ∉ 𝔮 := o.one
  rw [← eq] at prod
  have key {κ : 𝔷.Kind} {T : D.K.Lev} (le : 𝔷.X κ ⊔ S ≤ T) := FaceGluing.exists_mult dp le sm i (fun f => CancellationLemmas₂.timesAt i (prod f) κ T)
    (ne_of_mem_of_not_mem 𝔮.zero_mem nt).symm (fun l => g (C.in₂ _ _ (θ (𝔷.op C.k' S l)))) fun l => by
      rw [← φ.comp_apply, ← φ.comp_apply, eq]
      exact FaceGluing.th_of E.other.line (has.map M.g) ((RingHom.ker_comp_of_injective _ inj).trans (FaceGluing.ker_other a E)) (o.th _ (l.2.letter _))
  replace word (w) := word (FreeMonoid.map FaceGluing.inc w)
  simp only [FaceGluing.lift_map] at word
  have c' := FaceGluing.of_has ((𝔷.zetaAlphabet true S).letter n) (g := M.g.comp a.g) (C.in₀ _ _).toRingHom (a.whole.has.map M.g) (ℓ := f ∘ₗ LinearMap.applyₗ v)
    (ρ := M.ρ ∘ FaceGluing.inc) fun w => (word w).1
  have c := FaceGluing.of_has ((𝔷.zetaAlphabet true S).letter C.k) (g := M.g.comp a.g) (C.in₁ _ _).toRingHom (a.ours.has.map M.g) (ℓ := f ∘ₗ LinearMap.applyₗ v)
    (ρ := ρ₁ ∘ FaceGluing.inc) fun w => (word w).2
  obtain ⟨Γ, kp⟩ := FaceGluing.glue inj pr c' c (by
    rintro ⟨⟨κ, T, U, x, j⟩, ok⟩
    have le : 𝔷.X κ ⊔ S ≤ T := ok.le
    obtain ⟨Θ, e, h⟩ := key le
    rw [← eq]
    exact h.both dp le sm su nt (fun N hN reg => (CancellationLemmas₂.NoDiv.unit (p := p) _ (CancellationLemmas₂.isUnit_unit g)).mul
      (FaceGluing.noDiv_other (g := g.comp (C.in₂ _ _).toRingHom) o le e hN reg)) ok)
  refine ⟨Γ, fun B R _ _ _ y j f' f loc k un pair κ T le reg μ μ' e' e => ?_⟩
  obtain ⟨π, rfl⟩ := FaceGluing.descend su (ker.le.trans k)
  obtain ⟨Θ, hΘ, h⟩ := key le
  rw [← eq] at kp
  exact h.divides dp le sm su reg loc (un _ nt) (f' ∘ 𝔷.op n S) (f ∘ 𝔷.op C.k S) (kp R _ f' f pair) (fun U x k => e' (U, x, k))
    (e.imp (Exists.imp fun _ e U x k => e (U, x, k)) fun e U x k => (e (U, x, k)).trans (congrArg π (hΘ U x k).symm))

end ArtinAllFields.EF.Rat.CompressionFaces

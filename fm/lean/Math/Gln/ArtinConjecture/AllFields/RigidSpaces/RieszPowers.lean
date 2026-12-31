import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.PowerSequence
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.ValuesOfPowers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
noncomputable section
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory IsLocalRing Polynomial ArtinSoluble ArtinSoluble.CA

variable {A B R S : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing S] {x : A →+* B} {y : (ℕ → A) →+* R} {Y : Cx A} {z : End Y}
  {j : ℤ}

def ultra [IsLocalRing B] (x : A →+* B) : (ℕ → A) →+* UltraRing B := UltraRing.mk.comp (x.compLeft ℕ)

abbrev pows (z : End Y) : End (pi fun _ : ℕ => Y) := seq fun n => z ^ n

theorem IsMove.map {P : Ideal A} (h : IsMove P y) (g : R →+* S) : IsMove P (g.comp y) :=
  ⟨fun a k => (h.unit a k).map g, fun a k => by simp [h.zero a k]⟩

section
variable [IsLocalRing B]

variable (x) in
theorem isMove_ultra : IsMove ((maximalIdeal B).comap x) (ultra x) :=
  ⟨fun _ h => UltraRing.isUnit_mk.2 (.of_forall fun n => not_not.1 (h n)), fun _ h => UltraRing.mk_eq_zero.2 fun k =>
    Nat.hyperfilter_le_atTop ((h k).mono fun _ m => Ideal.le_comap_pow x k m)⟩

theorem IsMove.rankAt (m : IsMove ((maximalIdeal B).comap x) y) {n r : ℕ} (h : RankAt ((residue B).comp x) (z ^ n : End Y) j r) :
    RankAt y (pows z) j r ∧ SplitAt y (pows z) j 1 := by
  obtain ⟨c, u, h⟩ := RieszCalculus.rankAt_iff.1 h
  exact RieszCalculus.move m (c := c) (n := n) (fun k => u.ne_zero ((residue_eq_zero_iff _).2 k)) (h.le fun a k => (residue_eq_zero_iff (x a)).1 k)

theorem IsMove.sharp (m : IsMove ((maximalIdeal B).comap x) y) (h : Riesz ((residue B).comp x) z) : Sharp y (pows z) := fun i =>
  let ⟨_, ⟨_, k⟩, _⟩ := h i; (m.rankAt k).2

theorem IsMove.cuts (m : IsMove ((maximalIdeal B).comap x) y) (h : Cuts ((residue B).comp x) z j) : Cuts y (pows z) j :=
  ⟨(m.sharp h.riesz).riesz, fun i hi => let ⟨_, k⟩ := h.above i hi; ⟨1, by rw [pow_one]; exact (m.rankAt k).1⟩,
    let ⟨_, k⟩ := h.one; ⟨1, by rw [pow_one]; exact (m.rankAt k).1⟩⟩

theorem IsMove.val_iff (m : IsMove ((maximalIdeal B).comap x) y) (h : Cuts x z j) (hk : ∀ a, x a = 0 → IsNilpotent (y fun _ => a))
    (f) (r : R) : Val y (pows z) j f r ↔ Val y (seq fun _ => z) j f r := by
  obtain ⟨n, -, Q, u, e⟩ := h.riesz j
  rw [← aeval_X_pow (R := A), ← map_mul] at e
  obtain ⟨k, e⟩ := (RieszCalculus.thick (y := y.comp (Pi.constRingHom ℕ A)) e hk fun a u => m.unit (fun _ => a) fun _ k => k u).exists
  rw [← map_pow, mul_pow, ← pow_mul, zero_mul] at e
  exact RieszCalculus.val_pows m (fun h => h (by simpa only [coeff_zero_eq_eval_zero, eval_pow, map_pow] using u.pow k)) e f

theorem Defines.move [IsNoetherianRing B] {I : Ideal B} {v : End Y → B} (d : Defines x (maximalIdeal B) z j I v) :
    Cuts (ultra x) (pows z) j ∧ ideal (ultra x) (pows z) j = I.map (algebraMap B _) ∧
      ∀ f, Val (ultra x) (pows z) j (seq f) (UltraRing.mk fun n => v (f n)) := by
  have c := (isMove_ultra x).cuts (d _ (residue B) ⟨1, (pow_one _).trans (Ideal.map_quotient_self _)⟩).1
  have key : ∀ k : ℕ, ideal (ultra x) (pows z) j ⊔ maximalIdeal _ ^ k = I.map (algebraMap B _) ⊔ maximalIdeal _ ^ k ∧
      ∀ f r, Val (ultra x) (pows z) j (seq f) r → r - UltraRing.mk (fun n => v (f n)) ∈ ideal (ultra x) (pows z) j ⊔ maximalIdeal _ ^ k := by
    intro k
    obtain rfl | hk := eq_or_ne k 0
    · simp
    let q := Ideal.Quotient.mk (maximalIdeal B ^ k)
    let g := Ideal.Quotient.mk (maximalIdeal (UltraRing B) ^ k)
    have sq : Function.Surjective q := Ideal.Quotient.mk_surjective
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top (Ideal.pow_le_self hk))
    have := IsLocalRing.of_surjective' q sq
    have := IsLocalHom.of_surjective q sq
    obtain ⟨cq, hI, hv⟩ := d _ q ⟨k, by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
    obtain ⟨y, hy⟩ : ∃ y : (ℕ → B ⧸ maximalIdeal B ^ k) →+* _, ∀ a, y (q.compLeft ℕ a) = g (UltraRing.mk a) :=
      ⟨_, RingHom.liftOfSurjective_comp_apply (q.compLeft ℕ) sq.comp_left ⟨g.comp UltraRing.mk, fun a e =>
        Ideal.Quotient.eq_zero_iff_mem.2 (UltraRing.mk_mem_pow.2 (.of_forall fun n => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun e n)))⟩⟩
    have e : y.comp ((q.comp x).compLeft ℕ) = g.comp (ultra x) := RingHom.ext fun a => hy (x.compLeft ℕ a)
    have iff := IsMove.val_iff (y := g.comp (ultra x)) (by rw [← Ideal.comap_comap, maximalIdeal_comap]; exact (isMove_ultra x).map g) cq
      fun a h => ⟨1, by rw [← e, pow_one]; exact (congrArg y (funext fun _ => h)).trans (map_zero y)⟩
    obtain ⟨L, hL⟩ := Lift.exists_const ℕ Y
    obtain ⟨cg, hg, -⟩ := d _ (g.comp (algebraMap B _)) ⟨k, by
      rw [← Ideal.map_map, ← UltraRing.maximalIdeal_eq, ← Ideal.map_pow]; exact Ideal.map_quotient_self _⟩
    have hJ := (Cuts.ideal_lift (x := g.comp (ultra x)) L cg).trans hg
    refine ⟨Ideal.ext fun r => ?_, fun f r h => ?_⟩
    · rw [← Ideal.mem_quotient_iff_mem_sup, ← Ideal.mem_quotient_iff_mem_sup, ← c.ideal_map, Ideal.map_map, ← hJ, hL, mem_ideal, mem_ideal]
      exact iff _ _
    · have s := RieszCalculus.val_seq (y := y) (v := q.compLeft ℕ fun n => v (f n)) cq fun n => hv (f n)
      rw [e, hy, ← iff] at s
      rw [← Ideal.mem_quotient_iff_mem_sup, ← c.ideal_map, map_sub]
      exact (c.val_map g h).iff.1 s
  refine ⟨c, le_antisymm (fun r h => mem_of_mem_sup_pow fun k => (key k).1.le (Ideal.mem_sup_left h))
    fun r h => mem_of_mem_sup_pow fun k => (key k).1.ge (Ideal.mem_sup_left h), fun f => ?_⟩
  obtain ⟨r, h⟩ := c.exists_val (seq f)
  exact h.iff.2 (mem_of_mem_sup_pow fun k => (key k).2 f r h)

end

variable [IsCNL B]

theorem OneModule.move [IsCNL R] (o : OneModule x z j) {g : UltraRing B →+* R} (fl : g.Flat) :
    OneModule (g.comp (ultra x)) (pows z) j := by
  have : IsCNL (UltraRing B) := {}
  have s := (isMove_ultra x).sharp o.cuts.riesz
  obtain ⟨m₀, -⟩ := exists_summand o.cuts.riesz
  obtain ⟨m, ⟨k⟩⟩ := OperatorSummand.exists_move_equiv (a := algebraMap B _) (isMove_ultra x) rfl o.cuts.riesz s m₀
  exact (m.oneModule (((isMove_ultra x).cuts o.cuts).map _) fun i l => OperatorSummand.exactAt_of_equiv k
    (OperatorSummand.exactAt_tens (RingHom.flat_algebraMap_iff.2 inferInstance) (o.exact m₀ i l.ne))).baseChange
      (x' := g.comp (ultra x)) ((OperatorSummand.idCoeff _).lift _) rfl fl (s.riesz.map _)

theorem Summand.move (m : Summand x z) (h : Riesz ((residue B).comp x) z) :
    ∃ (ι : (tens (algebraMap B (UltraRing B))).cx.obj m.P ⟶ (tens (ultra x)).cx.obj (pi fun _ : ℕ => Y)) (π : _ ⟶ _), Htpy (ι ≫ π) (𝟙 _) ∧
      (∀ f, Htpy (ι ≫ (tens (ultra x)).cx.map (seq fun _ => f) ≫ π) ((tens (algebraMap B (UltraRing B))).cx.map (m.act f))) ∧
      (∀ f : End Y, Htpy (f ≫ z) (z ≫ f) →
        Htpy ((tens (ultra x)).cx.map (seq fun _ => f) ≫ π ≫ ι) (π ≫ ι ≫ (tens (ultra x)).cx.map (seq fun _ => f))) ∧
      ∀ Q : ℕ → A[X], (∀ n, IsUnit (x ((Q n).coeff 0))) → ∃ g,
        Htpy (g ≫ (tens (ultra x)).cx.map (seq fun n => aeval z (Q n))) (𝟙 _ - π ≫ ι) ∧
        Htpy ((tens (ultra x)).cx.map (seq fun n => aeval z (Q n)) ≫ g) (𝟙 _ - π ≫ ι) :=
  have : IsCNL (UltraRing B) := {}
  OperatorSummand.move (a := algebraMap B _) (isMove_ultra x) rfl h ((isMove_ultra x).sharp h) m

end ArtinAllFields.OperatorCalculus

import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.TopCohomology
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory IsLocalRing HomologicalComplex ArtinSoluble.CA

variable {A A' R R' : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] [IsCNL R] [IsCNL R'] {x : A →+* R} {Y : Cx A}
  {z w f : End Y} {j : ℤ} {I : Ideal R} {v : End Y → R}

instance hat_complete (i : ℤ) : IsAdicComplete (maximalIdeal R) (((hat x).cx.obj Y).X i) := OperatorSummand.complete x Y i

def Summand.act (m : Summand x z) (f : End Y) : m.P ⟶ m.P := m.ι ≫ (hat x).cx.map f ≫ m.π

theorem exists_summand (h : Riesz ((residue R).comp x) z) : ∃ m : Summand x z, Minimal m.P := OperatorSummand.exists_min h

theorem Summand.rankAt_iff (m : Summand x z) (h : Riesz ((residue R).comp x) z) (min : Minimal m.P) (i : ℤ) (r : ℕ) :
    (∃ n : ℕ, RankAt ((residue R).comp x) (z ^ n : End Y) i r) ↔ Module.finrank R (m.P.X i) ≤ r :=
  let b := Module.finBasis R (m.P.X i)
  ⟨fun k => OperatorSummand.finrank_le min (OperatorSummand.rankAt_id m k),
    fun l => (OperatorSummand.rankAt_of_span m h b fun y => ⟨b.repr y, 0, by simp⟩).imp fun _ k => k.mono l⟩

structure Summand.Top (m : Summand x z) (j : ℤ) (I : Ideal R) (v : End Y → R) (ε : m.P.X j →ₗ[R] R ⧸ I) : Prop where
  above : ∀ i > j, Subsingleton (m.P.X i)
  surj : Function.Surjective ε
  exact : Function.Exact (m.P.d (j - 1) j).hom ε
  val : ∀ f y, ε (((m.act f).f j).hom y) = v f • ε y

theorem Summand.Top.defines {m : Summand x z} {ε} (t : m.Top j I v ε) (h : Riesz ((residue R).comp x) z) :
    Defines x (maximalIdeal R) z j I v := by
  obtain ⟨y₀, e₀⟩ := t.surj 1
  have one (c : R) : c • ε y₀ = Ideal.Quotient.mk I c := by rw [e₀, Algebra.smul_def, mul_one]; rfl
  have c : Cuts ((residue R).comp x) z j := by
    refine ⟨h, fun i l => OperatorSummand.rankAt_of_span m h 0 fun y => ⟨0, 0, (t.above i l).elim _ _⟩, OperatorSummand.rankAt_of_span m h (fun _ => y₀) fun y => ?_⟩
    obtain ⟨c, e⟩ := Ideal.Quotient.mk_surjective (ε y)
    obtain ⟨b, k⟩ := (t.exact (y - c • y₀)).1 (by rw [map_sub, map_smul, one, e, sub_self])
    exact ⟨fun _ => c, b, by rw [k, Fin.sum_univ_one, add_sub_cancel]⟩
  obtain ⟨I', v', d⟩ := exists_defines (J := maximalIdeal R) c
  have k (f : End Y) (c : R) : v' f - c ∈ I' ↔ v f - c ∈ I := by
    rw [← OperatorSummand.act_iff m d (t.above _ (by omega)), ← t.exact.linearMap_ker_eq, show OperatorSummand.act m f = m.act f from rfl, ← Ideal.Quotient.eq_zero_iff_mem]
    simp only [LinearMap.mem_ker, ε.map_sub, ε.map_smul, t.val, ← sub_smul]
    exact ⟨fun k => one _ ▸ k y₀, fun k y => by rw [Algebra.smul_def]; exact mul_eq_zero_of_left k _⟩
  have hv (f : End Y) := (k f (v f)).2 (by simp)
  obtain rfl : I' = I := Ideal.ext fun c => by
    have := k 0 (v 0 - c)
    rwa [sub_sub_cancel, ← sub_add, I'.add_mem_iff_right (hv 0)] at this
  intro S _ g n
  obtain ⟨c, e, p⟩ := d S g n
  exact ⟨c, e, fun f => (p f).iff.2 (by rw [e, ← map_sub]; exact Ideal.mem_map_of_mem g (hv f))⟩

theorem Defines.top (h : Defines x (maximalIdeal R) z j I v) (m : Summand x z) (min : Minimal m.P) : ∃ ε, m.Top j I v ε := by
  have c := (h _ _ OperatorSummand.nilp_residue).1
  have s := OperatorSummand.subsingleton m min c
  have k := OperatorSummand.act_iff m h (s _ (by omega))
  obtain ⟨y₀, gen⟩ := finrank_le_one_iff.1 (OperatorSummand.finrank_le min (OperatorSummand.rankAt_id m c.one))
  generalize hB : LinearMap.range (m.P.d (j - 1) j).hom = B at k
  have hv (f : End Y) := (k f (v f)).2 (by simp)
  let q := B.mkQ ∘ₗ LinearMap.toSpanSingleton R _ y₀
  have ker : I = LinearMap.ker q := Ideal.ext fun c => by
    have := k 0 (v 0 - c)
    rw [sub_sub_cancel] at this
    simp only [← this, sub_smul, ← sub_add, B.add_mem_iff_right (hv 0 _)]
    refine ⟨fun e => (Submodule.Quotient.mk_eq_zero B).2 (e y₀), fun e y => ?_⟩
    obtain ⟨a, rfl⟩ := gen y
    rw [smul_comm]
    exact B.smul_mem a ((Submodule.Quotient.mk_eq_zero B).1 e)
  have e := (Submodule.quotEquivOfEq _ _ ker ≪≫ₗ q.quotKerEquivOfSurjective (B.mkQ_surjective.comp gen)).symm
  have K : LinearMap.ker (e.toLinearMap ∘ₗ B.mkQ) = B := by rw [LinearEquiv.ker_comp, B.ker_mkQ]
  exact ⟨e.toLinearMap ∘ₗ B.mkQ, s, e.surjective.comp B.mkQ_surjective, LinearMap.exact_iff.2 (K.trans hB.symm),
    fun f y => by rw [← map_smul, ← LinearMap.sub_mem_ker_iff, K]; exact hv f y⟩

theorem Summand.oneModule (m : Summand x z) (h : Cuts ((residue R).comp x) z j) (e : ∀ i < j, m.P.ExactAt i) :
    OneModule x z j := by
  have n : Null ((residue R).comp x) (z - z : End Y) := fun _ => OperatorSummand.nullQuotient_eq_iff_rankAt.1 rfl
  refine ⟨h, fun m' i ne => ne.lt_or_gt.elim (fun l => OperatorSummand.exactAt_congr m m' n (e i l)) fun l => ?_⟩
  obtain ⟨m, min⟩ := exists_summand h.riesz
  have := OperatorSummand.subsingleton m min h i l
  exact OperatorSummand.exactAt_congr m m' n (ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton (m.P.X i)))

variable {φ : A →+* A'} {Y' : Cx A'} {x' : A' →+* R'} {g : R →+* R'}

theorem Summand.baseChange (m : Summand x z) (L : Lift φ Y Y') (e : x'.comp φ = g.comp x)
    (h : Riesz ((Ideal.Quotient.mk ((maximalIdeal R').comap g)).comp x) z) (m' : Summand x' (L.map z)) :
    ∃ k : HomotopyEquiv ((tens g).cx.obj m.P) m'.P, ∀ f, Htpy ((tens g).cx.map (m.act f) ≫ k.hom) (k.hom ≫ m'.act (L.map f)) :=
  OperatorSummand.same_baseChange m L e h m'

theorem OneModule.baseChange (o : OneModule x z j) (L : Lift φ Y Y') (e : x'.comp φ = g.comp x) (fl : g.Flat)
    (h : Riesz ((Ideal.Quotient.mk ((maximalIdeal R').comap g)).comp x) z) : OneModule x' (L.map z) j := by
  refine ⟨L.cuts (by rw [RingHom.comp_assoc, e]; exact OperatorSummand.cuts_generization g o.cuts h), fun m' i ne => ?_⟩
  obtain ⟨m, -⟩ := exists_summand o.cuts.riesz
  obtain ⟨k, -⟩ := m.baseChange L e h m'
  exact OperatorSummand.exactAt_of_equiv k (OperatorSummand.exactAt_tens fl (o.exact m i ne))

theorem OneModule.congr (o : OneModule x z j) (d : Defines x (maximalIdeal R) z j I v) (e : Null ((residue R).comp x) (z - w : End Y)) :
    OneModule x w j ∧ ∃ v', Defines x (maximalIdeal R) w j I v' ∧
      ∀ f, Null x (f * z - z * f : End Y) → Null x (f * w - w * f : End Y) → v f - v' f ∈ I := by
  obtain ⟨m, -⟩ := exists_summand o.cuts.riesz
  obtain ⟨I', v', d'⟩ := exists_defines (J := maximalIdeal R) (o.cuts.congr e)
  have e' : Null ((residue R).comp x) (w - z : End Y) := fun i => OperatorSummand.nullQuotient_eq_iff_rankAt.1 (OperatorSummand.nullQuotient_eq_iff_rankAt.2 (e i)).symm
  have n (g : End Y) : Null x (1 * g - g * 1 : End Y) := fun _ => OperatorSummand.nullQuotient_eq_iff_rankAt.1 (by rw [one_mul, mul_one])
  have k (c : R) : v' 1 - c ∈ I' ↔ v 1 - c ∈ I := ⟨OperatorSummand.defines_congr d d' e e' (n z) (n w), OperatorSummand.defines_congr d' d e' e (n w) (n z)⟩
  obtain rfl : I' = I := Ideal.ext fun c => by
    have := k (v 1 - c)
    rwa [sub_sub_cancel, ← sub_add, I'.add_mem_iff_right ((k _).2 (by simp))] at this
  exact ⟨⟨o.cuts.congr e, fun m' i ne => OperatorSummand.exactAt_congr m m' e (o.exact m i ne)⟩, v', d',
    fun f a b => OperatorSummand.defines_congr d d' e e' a b (by simp)⟩

theorem OneModule.sandwich (o : OneModule x z j) (s : Sharp x z) (d : Defines x (maximalIdeal R) z j I v) (u : IsUnit (v f)) :
    Sharp x (z ^ 2 * f * z ^ 2) ∧ OneModule x (z ^ 2 * f * z ^ 2) j ∧ Defines x (maximalIdeal R) (z ^ 2 * f * z ^ 2) j I v := by
  obtain ⟨m, min⟩ := exists_summand o.cuts.riesz
  obtain ⟨ε, t⟩ := d.top m min
  have k := m.serves_sandwich (maximalIdeal.isMaximal R).ne_top (((hat x).lift Y).sharp (x := .id R) s) (f := (hat x).cx.map f)
    (OperatorSummand.act_equiv m d t.above (o.exact m) u)
  simp only [← Functor.map_comp] at k
  rw [show z ≫ z ≫ f ≫ z ≫ z = (z ^ 2 * f * z ^ 2 : End Y) by rw [sq]; rfl] at k
  have e : z ^ 2 * f * z ^ 2 = z ^ 2 * f * z * z := by simp only [sq, mul_assoc]
  generalize z ^ 2 * f * z ^ 2 = w at k e ⊢
  have s' := OperatorSummand.sharp_of_serves s e (hat x) m k
  have d' := Summand.Top.defines (z := w) (m := k.model) (v := v) (ε := ε) ⟨t.above, t.surj, t.exact, t.val⟩ (s'.riesz.map _)
  exact ⟨s', Summand.oneModule k.model (d' _ _ OperatorSummand.nilp_residue).1 fun i l => o.exact m i l.ne, d'⟩

end ArtinAllFields.OperatorCalculus

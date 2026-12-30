import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Purity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.OperatorAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.HeckePolynomials
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.FlatLinePoint
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory RankInduction₂ RankInduction₂.Purity₃ IsLocalRing
variable {p : ℕ} [Fact p.Prime] {W R R' H L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing R'] [CommRing H] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
seal Num.cx Num.op Num.sharp Num.ordWild

theorem simple_prime {M : GeometricPointModule R L} (s : M.Simple) {u v : Module.End M.k M.V} (h : ∀ f, v * ev M.g M.ρ f * u = 0) (ne : v ≠ 0) : u = 0 := by
  have all (e) : v * e * u = 0 := by
    have m : e ∈ (Algebra.adjoin M.k (Set.range M.ρ)).toSubmodule := Eq.ge s trivial
    rw [Algebra.adjoin_eq_span] at m
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.mulLeftRight M.k (v, u)))).2 (fun e m => ?_) m
    obtain ⟨f, rfl⟩ := (Submonoid.closure_le (S := MonoidHom.mrange (ev M.g M.ρ))).2 (Set.range_subset_iff.2 fun l => ⟨_, TowerConstituents.ev_X l⟩) m
    exact h f
  obtain ⟨y, n⟩ := DFunLike.ne_iff.1 ne
  exact LinearMap.ext fun x => (Module.forall_dual_apply_eq_zero_iff M.k _).1 fun ℓ =>
    Or.resolve_right (by simpa using LinearMap.congr_fun (all (ℓ.smulRight y)) x) (show v y ≠ 0 from n)

theorem finite_inf (f : R →+* R') [IsNoetherianRing R] {I J : Ideal R'} (a : ((Ideal.Quotient.mk I).comp f).Finite) (b : ((Ideal.Quotient.mk J).comp f).Finite) :
    ((Ideal.Quotient.mk (I ⊓ J)).comp f).Finite := by
  let := f.toAlgebra
  have e (I : Ideal R') : ((Ideal.Quotient.mk I).comp f).Finite ↔ Module.Finite R (R' ⧸ I) := RingHom.finite_algebraMap (A := R) (B := R' ⧸ I)
  rw [e] at a b ⊢
  refine .of_injective ((Ideal.Quotient.factorₐ R (inf_le_left : I ⊓ J ≤ I)).prod (Ideal.Quotient.factorₐ R inf_le_right)).toLinearMap ?_
  rintro ⟨x⟩ ⟨y⟩ h
  exact Ideal.Quotient.eq.2 ⟨Ideal.Quotient.eq.1 (congrArg Prod.fst h), Ideal.Quotient.eq.1 (congrArg Prod.snd h)⟩

theorem Fam.constituent {E : Type*} [Ring E] (𝓒 : Fam R' E) {x : R' →+* R} (su : Function.Surjective x) (θ : E →+* H) (j : R →+* H) (z : L → E) (s : R' → E)
    (hs : ∀ a, 𝓒.op x (s a) = x a • 𝟙 _) (hθ : ∀ a, θ (s a) = j (x a)) (gen : ∀ G : Subring E, (∀ l, z l ∈ G) → (∀ a, s a ∈ G) → ∀ T, T ∈ G) {u} (pf : Perf u (𝓒.cx x))
    (bd : ∃ b, ∀ i > b, Subsingleton ((𝓒.cx x).X i)) (M : GeometricPointModule R L) (si : M.Simple) (hu : M.g u ≠ 0) {x'} (hx : ∀ a, M.g (x a) = x' a)
    (sub : Purity₃.Sub (𝓒.cx x') (fun l => 𝓒.op x' (z l)) M.ρ) {V a} (na : x' a ≠ 0) (k : ∀ i U, θ U = 0 → Kills (𝓒.op x (s a * V * U)) i)
    (ne : ∀ f ∈ M.ker, ev j (θ ∘ z) f ≠ θ V) : kerOf j (θ ∘ z) ≤ M.ker := by
  obtain ⟨o, ho⟩ := 𝓒.hom x
  obtain ⟨e, he⟩ := 𝓒.to M.g hx
  rw [← ho] at hs k he
  have null := (sub_iff pf bd (o ∘ z) si hu).1 (TowerConstituents.sub_iso e (fun l => he (z l)) sub)
  let Φ := (ev (.id R) (o ∘ z)).prod (ev j (θ ∘ z))
  have X (l) : Φ (TowerConstituents.X R l) = o.prod θ (z l) := Prod.ext (TowerConstituents.ev_X l) (TowerConstituents.ev_X l)
  have C (a) : Φ (algebraMap R _ (x a)) = o.prod θ (s a) := Prod.ext ((TowerConstituents.ev_C _).trans (hs a).symm) ((TowerConstituents.ev_C _).trans (hθ a).symm)
  obtain ⟨v, hv⟩ := gen (Φ.range.comap (o.prod θ)) (fun l => ⟨_, X l⟩) (fun a => ⟨_, C a⟩) V
  refine fun f (m : ev _ _ f = 0) => simple_prime si (fun g => ?_) fun z => ne v z (congrArg Prod.snd hv)
  obtain ⟨U, hU⟩ := TowerConstituents.ind (Φ := (· ∈ (o.prod θ).range.comap Φ)) (su.forall.2 fun a => ⟨_, (C a).symm⟩) (fun l => ⟨_, (X l).symm⟩)
    (fun _ _ => add_mem) (fun _ _ => mul_mem) (g * f)
  have : ev (.id R) (o ∘ z) (algebraMap R _ (x a) * v * (g * f)) = o (s a * V * U) :=
    congrArg Prod.fst (show Φ _ = o.prod θ _ by rw [Φ.map_mul, Φ.map_mul, C, hv, ← hU, RingHom.map_mul, RingHom.map_mul])
  rw [← smul_eq_zero_iff_right na, Algebra.smul_def, ← hx, ← TowerConstituents.ev_C (ρ := M.ρ), mul_assoc, ← mul_assoc]
  simp only [← RingHom.map_mul]
  refine null _ fun i => ⟨0, ?_⟩
  rw [pow_zero, one_smul, this]
  exact (k i U ((congrArg Prod.snd hU).trans ((kerOf j (θ ∘ z)).mul_mem_left g m))).homology

theorem pol_transfer {A L' : Type} [CommRing A] {q : A →+* R} (su : Function.Surjective q) (ι : A →+* R') (t : L' → R') (M : GeometricPointModule R' L) (h : R' →+* H) (θ : L ⊕ L' → H)
    (g : R →+* M.k) (j : R →+* H) (hg : ∀ a, g (q a) = M.g (ι a)) (hj : ∀ a, j (q a) = h (ι a)) {v : H} (ne : ∀ f ∈ M.ker, ev h (fun l => θ (.inl l)) f ≠ v)
    (ht : ∀ a, θ (.inr a) = h (t a)) (gen : ∀ r, ∃ s ∈ Subring.closure (Set.range ι ∪ Set.range t), M.g (r - s) = 0 ∧ h (r - s) = 0)
    (ρ : L ⊕ L' → Module.End M.k M.V) (hρ : ρ = Sum.elim M.ρ fun a => M.g (t a) • 1)
    (k : (∀ f ∈ kerOf g ρ, ev j θ f ≠ v) → kerOf j θ ≤ kerOf g ρ) : kerOf h (fun l => θ (.inl l)) ≤ M.ker := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ →+* Module.End M.k M.V × H, ∀ f, Φ f = (ev g ρ f, ev j θ f) := ⟨.prod (ev g ρ) (ev j θ), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : _ →+* Module.End M.k M.V × H, ∀ f, Ψ f = (ev M.g M.ρ f, ev h (fun l => θ (.inl l)) f) := ⟨.prod (ev M.g M.ρ) (ev h _), fun _ => rfl⟩
  have C (a) : Φ (algebraMap R _ (q a)) = Ψ (algebraMap R' _ (ι a)) := by simp only [hΦ, hΨ, TowerConstituents.ev_C, hg, hj]
  have X (l) : Φ (TowerConstituents.X R (.inl l)) = Ψ (TowerConstituents.X R' l) := by simp only [hΦ, hΨ, TowerConstituents.ev_X, hρ, Sum.elim_inl]
  have T (a) : Φ (TowerConstituents.X R (.inr a)) = Ψ (algebraMap R' _ (t a)) := by simp only [hΦ, hΨ, TowerConstituents.ev_X, TowerConstituents.ev_C, hρ, ht]; rfl
  have up := TowerConstituents.ind (Φ := (· ∈ Ψ.range.comap Φ)) (su.forall.2 fun a => ⟨_, (C a).symm⟩) (Sum.forall.2 ⟨fun l => ⟨_, (X l).symm⟩, fun a => ⟨_, (T a).symm⟩⟩)
    (fun _ _ => Subring.add_mem _) fun _ _ => Subring.mul_mem _
  have down := TowerConstituents.ind (Φ := (· ∈ Φ.range.comap Ψ)) (fun r => by
    obtain ⟨s, m, e⟩ := gen r
    simp only [map_sub, sub_eq_zero] at e
    rw [Subring.mem_comap, show Ψ (algebraMap R' _ r) = Ψ (algebraMap R' _ s) by simp only [hΨ, TowerConstituents.ev_C, e]]
    refine (Subring.closure_le (t := Φ.range.comap (Ψ.comp (algebraMap R' _)))).2 ?_ m
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    exacts [⟨_, C a⟩, ⟨_, T a⟩]) (fun l => ⟨_, X l⟩) (fun _ _ => Subring.add_mem _) fun _ _ => Subring.mul_mem _
  simp only [Subring.mem_comap, RingHom.mem_range, hΦ, hΨ, Prod.mk.injEq] at up down
  intro f z
  obtain ⟨f', e⟩ := down f
  exact e.1.symm.trans (k (fun f m => (up f).elim fun x e => e.2 ▸ ne x (e.1.trans m)) (show f' ∈ _ from e.2.trans z))

theorem sub_fam {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Num D.K} {Z : Set (𝔣.Ops 𝔫)} {V : Type} [AddCommGroup V] [Module R V] {ρ : L → Module.End R V} {g : _ →+* R} (z : L → 𝔣.polys Z)
    {z' : L → 𝔣.Ops 𝔫} (h : Purity₃.Sub (𝔣.cx (𝔣.ord 𝔫) g) (fun l => 𝔣.op _ g (z' l)) ρ) (e : z' = fun l => (z l).1) :
    Purity₃.Sub ((AutomorphicLocus.fam Z).cx (g.comp 𝔣.x)) (fun l => (AutomorphicLocus.fam Z).op (g.comp 𝔣.x) (z l)) ρ := by subst e; exact h

theorem famOf_perf {𝔫 : Num D.K} {A : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, Algebra ℤ_[p] (A j)] {y : Datum (n + 1) (StageRingProduct A) S} (ok : y.Ok) (G : Subring (𝔫.Ops (n + 1) S A))
    {x : StageRingProduct A →+* R} (ae : FactorsThroughGerm x) (bd : ∃ b, ∀ i > b, Subsingleton ((𝔫.borelChartComplex ⊥ x y).X i))
    (𝓒) (e : 𝓒 = famOf ((𝔫.sharp y).obj (𝔫.ordWild y)) G) : Perf (p : R) (Fam.cx 𝓒 x) ∧ ∃ b, ∀ i > b, Subsingleton ((Fam.cx 𝓒 x).X i) := by
  subst e
  exact ⟨(Num.IsFin.ord (D := 𝔫)).perf ok ae (.inl rfl), bd⟩

variable {𝔱 : ComplexChoices W D} {𝔞 : LevelAlphabet 𝔱 S} {J : Ideal (𝕋 (OO W) D.K n)} (K : HeckeValueRing (𝔞.set n) J)

variable (𝔞 n) in
def generatorOperator (l : 𝔞.L ⊕ HIx S) : (𝔱.fr n S).polys (𝔞.set n) := ⟨𝔞.ops n l, Subring.subset_closure (by cases l; exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, _, rfl⟩)])⟩

theorem mem_subring_of_lett_of_scalar (G : Subring ((𝔱.fr n S).polys (𝔞.set n))) (a : ∀ l, generatorOperator n 𝔞 l ∈ G) (b : ∀ a, scalar _ a ∈ G) (T) : T ∈ G := by
  suffices (𝔱.fr n S).polys (𝔞.set n) ≤ G.map (Subring.subtype _) by obtain ⟨U, m, e⟩ := this T.2; exact Subtype.ext e ▸ m
  refine Subring.closure_le.2 ?_
  rintro T (⟨l, rfl⟩ | ⟨v, k, rfl⟩ | ⟨c, rfl⟩)
  · exact ⟨_, a (.inl l), rfl⟩
  · by_cases h : v ∈ S.primes
    · exact ⟨0, G.zero_mem, funext fun i => by rw [Sh.Num.hecke, Sh.Oper.hecke, if_pos ⟨v, h, rfl⟩]; rfl⟩
    · exact ⟨_, a (.inr (⟨⟨v, fun w => h (w.mem S)⟩, h⟩, k)), rfl⟩
  · exact ⟨_, b c, rfl⟩

theorem finite_vars {O σ : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.CA.IsCNL R] [Algebra R (Ser O σ)] {r : ℕ} {ι : Ser O (Fin r) →ₐ[O] Ser O σ} (e : R ≃+* Ser O (Fin r))
    (he : ∀ x, algebraMap R _ x = ι (e x)) {I : Ideal (Ser O σ)} {B : Subalgebra R (_ ⧸ I)} (fg : B.toSubmodule.FG) (m : ∀ i, Ideal.Quotient.mk I (Ser.X O i) ∈ B) :
    ((Ideal.Quotient.mk I).comp (algebraMap R _)).Finite := by
  have := EdgeLemmas.DeterminantCharacter.finite_ser e he (Ideal.Quotient.mk I) (fun _ => rfl) fg fun i k => by rw [map_pow]; exact B.pow_mem (m i) k
  rwa [Ideal.mk_ker] at this

open RankInduction₂.Fr in
theorem finite_occurs (dp : S.IsDeep) {o} {M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L} (oc : 𝔞.Occurs o b M) : ((Ideal.Quotient.mk (Purity₃.centre M.ker)).comp (𝔱.fr n S).ι).Finite := by
  obtain ⟨m⟩ := TowerConstituents.model 𝔱 dp o n b
  let := (𝔱.fr n S).ι.toAlgebra
  obtain ⟨-, B, fg, hB⟩ := TowerConstituents.finite_quot m.perf _ _ M.ker ((m.sub_iff oc.simple).1 oc.sub)
  obtain ⟨e, he⟩ := (𝔱.fr n S).exists_equiv
  have : Nontrivial (_ ⧸ Purity₃.centre M.ker) := Ideal.Quotient.nontrivial_iff.2 (TowerConstituents.centre_ker M ▸ RingHom.ker_ne_top _)
  refine finite_vars e he fg fun i => ?_
  have k {a x} (h : (𝔱.fr n S).ι a - x ∈ rel₀ (OO W) n S) : Ideal.Quotient.mk (Purity₃.centre M.ker) x ∈ B :=
    Ideal.Quotient.eq.2 ((TowerConstituents.centre_ker M).ge (oc.ker (Ideal.mem_sup_left (Ideal.mem_sup_left h)))) ▸ B.algebraMap_mem a
  by_cases q : ∀ v j, i = .a v j → v.1 ∈ S.primes
  · exact ((𝔱.fr n S).exists_var q).elim fun _ => k
  simp only [not_forall] at q
  obtain ⟨v, j, rfl, hv⟩ := q
  refine ThetaCoefficients.a_mem B.toSubring (P := (uT (OO W) D.K n).map (Ideal.Quotient.mk (Purity₃.centre M.ker))) (v := v) (fun i => ?_) j
  rw [← Fr.map_rev (Ideal.Quotient.mk (Purity₃.centre M.ker)) (P := uT (OO W) D.K n) fun _ => rfl]; exact hB (⟨v, hv⟩, _)

def HeckeValueRing.pol : Pol (𝕋 (OO W) D.K n) 𝔞.L →+* K.H := ev K.h fun l => K.θ (generatorOperator n 𝔞 (.inl l))

set_option maxHeartbeats 600000 in
theorem HeckeValueRing.constituent (dp : S.IsDeep) (w : (uT (OO W) D.K n).w ∈ J) (rel : rel₀ _ n S ≤ J) (fin : ((Ideal.Quotient.mk J).comp (𝔱.fr n S).ι).Finite)
    {M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L} (oc : 𝔞.Occurs true b M) {V a} (na : M.g ((𝔱.fr n S).x a) ≠ 0)
    (k : ∀ i U, K.θ U = 0 → Kills ((AutomorphicLocus.fam (𝔞.set n)).op ((toRw (𝔱.fr n S)).comp (Sh.lim _)) (scalar _ a * V * U)) i) (ne : ∀ f ∈ M.ker, K.pol f ≠ K.θ V) :
    RingHom.ker K.pol ≤ M.ker := by
  obtain ⟨j, hj⟩ := exists_rw (𝔱.fr n S) K.h (K.ker.2 w)
  obtain ⟨g, hg⟩ := exists_rw (𝔱.fr n S) M.g (oc.ker (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  unfold HeckeValueRing.pol at ne ⊢
  refine pol_transfer toRw_surj _ (fun a : HIx S => (uT (OO W) D.K n).rev a.1.1 a.2) M K.h (K.θ ∘ generatorOperator n 𝔞) g j hg hj ne (fun a => ?_) (fun t => ?_) (M.full S) rfl ?_
  · refine K.inj ((K.ω_θ _).trans (.trans ?_ (K.ω_h _).symm))
    obtain ⟨_, -, on⟩ := K.line.line
    have := (on.1 a.1.1 a.1.2 a.2 1).1
    rwa [one_mul, show (𝔱.fr n S).theta J (1 : (𝔱.fr n S).Ops 𝔱.𝔫) = 1 from (K.ω_θ 1).symm.trans (K.ω.comp K.θ).map_one, mul_one] at this
  · have fN := finite_occurs dp oc
    have : IsNoetherianRing (OO (𝔱.fr n S).Λ) := inferInstanceAs (IsNoetherianRing (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing (𝔱.fr n S).Λ)))
    obtain ⟨s, m, e⟩ := (𝔱.fr n S).generates (finite_inf _ fN fin) 1 t
    rw [pow_one] at e
    exact ⟨s, Subring.closure_mono (Set.union_subset_union_right _ (by rintro _ ⟨v, h, i, rfl⟩; exact ⟨(⟨v, h⟩, i), rfl⟩)) m, RingHom.mem_ker.1 (sup_le (le_sup_left.trans (le_sup_left.trans oc.ker))
      (inf_le_left.trans (TowerConstituents.centre_ker M).le) e), K.ker.2 (sup_le rel inf_le_right e)⟩
  · obtain ⟨pf, bd⟩ := famOf_perf (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) _ (ae_frame (toRw (𝔱.fr n S))) (MC.LValueAlgebra.above (𝔱.fr n S) 𝔱.𝔫 dp _) (AutomorphicLocus.fam (𝔞.set n)) rfl
    have sc (a) : (AutomorphicLocus.fam (𝔞.set n)).op ((toRw (𝔱.fr n S)).comp (Sh.lim _)) (scalar _ a) = (toRw (𝔱.fr n S)).comp (Sh.lim _) a • 𝟙 _ := op_scalar ..
    have sub := sub_fam (generatorOperator n 𝔞) oc.sub rfl
    generalize AutomorphicLocus.fam (𝔞.set n) = 𝓒 at k pf bd sc sub
    exact 𝓒.constituent (x := (toRw (𝔱.fr n S)).comp (Sh.lim _)) rw_surj K.θ j (generatorOperator n 𝔞) _ sc (fun a => by rw [K.θ_scalar, RingHom.comp_apply, hj]) mem_subring_of_lett_of_scalar pf bd
      ⟨M.k, M.V, g, M.full S⟩ (top_unique ((Eq.ge oc.simple).trans (Algebra.adjoin_mono (Set.range_subset_iff.2 fun l => ⟨.inl l, rfl⟩))))
      (by simpa using NeZero.ne p) (x' := M.g.comp (𝔱.fr n S).x) (fun _ => by rw [RingHom.comp_apply, RingHom.comp_apply, x_apply, ← hg]) sub (a := a) na k

end ArtinAllFields.EF.Sh.AutomorphicLocus

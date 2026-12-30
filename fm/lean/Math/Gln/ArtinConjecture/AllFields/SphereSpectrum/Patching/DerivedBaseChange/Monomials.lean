import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedBaseChange.Ultraproduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function Filter
namespace ArtinAllFields.SphereSpectrum.Pat.Der
open MonoidAlgebra (single)
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {P D A X : Type} [CommRing P] [CommGroup D] [CommRing A]

@[simp] theorem mono_apply (b : D × Pˣ) : mono D P b = single b.1 b.2.val := rfl

theorem mono_inj [Nontrivial P] : Injective (mono D P) := fun a b e => by
  simpa [Finsupp.single_eq_single_iff, Prod.ext_iff, Units.ext_iff] using congrArg MonoidAlgebra.coeff e

theorem spans_units [IsLocalRing P] : Spans (Units.coeHom P) := fun Q _ add of a =>
  (IsLocalRing.isUnit_or_isUnit_one_sub_self a).elim (fun u => of u.unit) fun u => by simpa using add _ _ (of 1) (of (-u.unit))

theorem spans_mono [IsLocalRing P] : Spans (mono D P) := fun Q zero add of a => MonoidAlgebra.induction_linear a zero add fun d =>
  spans_units _ (by simpa) (fun _ _ => by simpa using add _ _) fun u => of (d, u)

variable (p) in
theorem index_le {s : ℕ} {t : Fin s → D} (gen : Subgroup.closure (.range t) = ⊤) : (powMonoidHom (α := D) p).range.index ≤ Nat.card (Fin s → ZMod p) :=
  Nat.card_le_card_of_surjective (fun a : Fin s → ZMod p => ∏ j, QuotientGroup.mk (t j) ^ ((a j).val : ℤ)) <| QuotientGroup.mk_surjective.forall.2 fun x => by
    obtain ⟨a, rfl⟩ := Subgroup.mem_closure_range_iff_of_fintype.1 (gen.ge (Subgroup.mem_top x))
    refine ⟨fun j => a j, ?_⟩
    simp only [QuotientGroup.mk_prod, QuotientGroup.mk_zpow, ZMod.val_intCast]
    exact Finset.prod_congr rfl fun j _ => (zpow_eq_zpow_emod' _ (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨_, rfl⟩)).symm

theorem exists_const [Finite D] {s : ℕ} {t : Fin s → D} (gen : Subgroup.closure (.range t) = ⊤) (u : Fin s → P) (a : MonoidAlgebra P D) :
    ∃ (c : P) (r : Fin s → MonoidAlgebra P D), ∑ j, r j * (single (t j) 1 - single 1 (u j)) = a - single 1 c := by
  simp only [← Ideal.mem_span_range_iff_exists_fun]
  set I : Ideal (MonoidAlgebra P D) := .span _
  let S := (⊥ : Subalgebra P _).comap (Ideal.Quotient.mkₐ P I)
  have e (a) : a ∈ S ↔ ∃ c, a - single 1 c ∈ I := exists_congr fun c => eq_comm.trans Ideal.Quotient.eq
  refine (e a).1 (MonoidAlgebra.induction_on a (fun d => ?_) (fun _ _ => S.add_mem) fun r _ h => S.smul_mem h r)
  exact (Submonoid.closure_le (S := S.toSubmonoid.comap (MonoidAlgebra.of P D))).2
    (Set.range_subset_iff.2 fun j => (e _).2 ⟨u j, Ideal.subset_span ⟨j, rfl⟩⟩) (Subgroup.closure_toSubmonoid_of_finite.le (gen.ge (Subgroup.mem_top d)))

variable [Algebra (ZMod p) P] [PerfectRing P p]

variable (p P D) in
theorem exists_monomial_indexing_of_finite [Finite D] : ∃ h t : Fin (powMonoidHom (α := D) p).range.index → D × Pˣ, RelativelyPerfectCondition p h t (mono D P) := by
  obtain ⟨h, inj, ker⟩ : ∃ h : Fin (powMonoidHom (α := D) p).range.index → D, Injective h ∧ ∀ g, g ^ p = 1 ↔ ∃ j, h j = g :=
    let e := (Finite.equivFinOfCardEq (Subgroup.index_range (f := powMonoidHom (α := D) p)).symm).symm
    ⟨fun j => e j, Subtype.val_injective.comp e.injective, fun g => ⟨fun k => ⟨e.symm ⟨g, k⟩, by simp⟩, fun ⟨j, k⟩ => k ▸ (e j).2⟩⟩
  obtain ⟨t, cov⟩ : ∃ t : Fin (powMonoidHom (α := D) p).range.index → D, ∀ g, ∃! j, ∃ b, t j * b ^ p = g := by
    let e := (Finite.equivFin (D ⧸ (powMonoidHom (α := D) p).range)).symm
    refine ⟨fun j => (e j).out, fun g => (existsUnique_congr fun j => ?_).1 (e.bijective.existsUnique g)⟩
    conv_lhs => rw [← QuotientGroup.out_eq' (e j), QuotientGroup.eq]
    exact exists_congr fun _ => eq_inv_mul_iff_mul_eq
  have c := RelativelyPerfectCondition.units (p := p) (R := P)
  have bij := PerfectRing.bijective_frobenius (R := P) (p := p)
  have add (x y : MonoidAlgebra P D) : (x + y) ^ p = x ^ p + y ^ p := (frob p _).map_add x y
  have ne := hp.out.ne_zero
  refine ⟨(h ·, 1), (t ·, 1), fun _ _ e => inj (congrArg Prod.fst e), by simp [ker, c.ker], fun g => ?_,
    (higman_criterion_group_ring P (powMonoidHom p) inj ker).mono (Set.empty_subset _), fun y => ?_, fun x z j => ?_⟩
  · obtain ⟨j, ⟨b, e⟩, -⟩ := cov g.1
    obtain ⟨-, u, k⟩ := c.cov g.2
    exact ⟨j, (b, u), Prod.ext e k⟩
  · refine MonoidAlgebra.induction_linear y ⟨0, by simp [ne]⟩ ?_ fun d => bij.2.forall.2 fun a => ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by simp [add, mul_add, Finset.sum_add_distrib]⟩
    · obtain ⟨j, ⟨b, rfl⟩, -⟩ := cov d
      exact ⟨Pi.single j (single b a), by simp [Pi.single_apply, ne]⟩
  · ext d
    have key (k) (x : MonoidAlgebra P D) : (single (t k) 1 * x ^ p).coeff (t j * d ^ p) = if k = j then frob p P (∑ l, x.coeff (h l * d)) else 0 := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp [ne]
      | add x y a b => simp only [add, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, a, b, Finset.sum_add_distrib, map_add, ite_add_zero]
      | single b a =>
        obtain ⟨b, rfl⟩ := mul_right_surjective d b
        simp only [MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        obtain rfl | e := eq_or_ne k j
        · obtain ⟨l, rfl⟩ | m := em (∃ l, h l = b)
          · simp [mul_pow, ker, inj.eq_iff, frob_apply]
          · simp [mul_pow, ker, not_exists.1 m, fun l => Ne.symm (not_exists.1 m l)]
        · rw [if_neg e, if_neg fun m => e ((cov _).unique ⟨_, m⟩ ⟨_, rfl⟩)]
    replace z := congrArg (·.coeff (t j * d ^ p)) z
    simp only [mono_apply, Units.val_one, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, key, Fintype.sum_ite_eq'] at z
    simpa [Finset.sum_mul] using (map_eq_zero_iff (frob p P) bij.1).1 z

theorem exists_base_mono [Module (ZModMonoidAlgebra p Pˣ) (X →₀ P)] [Module (ZModMonoidAlgebra p (D × Pˣ)) (X →₀ MonoidAlgebra P D)]
    (sm : ∀ (b : Pˣ) (x : X →₀ P), el p b • x = b.val • x) (sm' : ∀ (b : D × Pˣ) (x : X →₀ MonoidAlgebra P D), el p b • x = mono D P b • x) :
    ∃ f : (X →₀ P) →ₛₗ[mp p (MonoidHom.inr D Pˣ)] X →₀ MonoidAlgebra P D, IsBase f := by
  refine ⟨semi (mp p (MonoidHom.inr D Pˣ)) (Finsupp.mapRange.addMonoidHom (MonoidAlgebra.singleAddHom (1 : D)))
    fun b x => Finsupp.ext fun z => by simp [sm, sm'], fun {W} _ _ g => ?_, fun S h y => ?_⟩
  · obtain ⟨G, e⟩ : ∃ G : (X →₀ MonoidAlgebra P D) →+ W, ∀ z d a, G (.single z (single d a)) = el p (d, (1 : Pˣ)) • g (.single z a) :=
      ⟨Finsupp.liftAddHom fun z => (Finsupp.liftAddHom fun d : D => AddMonoidHom.mk' (fun a => el p (d, (1 : Pˣ)) • g (.single z a)) (by simp)).comp
        (.mk' MonoidAlgebra.coeff fun _ _ => rfl), by simp⟩
    refine ⟨semi (.id (ZModMonoidAlgebra p (D × Pˣ))) G fun b x => ?_, fun x => ?_⟩
    · refine Finsupp.induction_linear x (by simp) (by simp +contextual) fun z y => MonoidAlgebra.induction_linear y (by simp) (by simp +contextual) fun d a => ?_
      have := g.map_smulₛₗ (el p b.2) (.single z a)
      rw [sm, Finsupp.smul_single', al_el_eq_apply] at this
      rw [sm', Finsupp.smul_single', mono_apply, MonoidAlgebra.single_mul_single, e, e, this]
      simp only [smul_smul, MonoidHom.comp_apply, RingHom.id_apply, ← map_mul]
      congr 2; ext <;> simp
    · exact Finsupp.induction_linear x (by simp) (fun _ _ a b => by simp only [map_add, a, b]) (by simp [e, Prod.mk_one_one])
  · refine Finsupp.induction_linear y S.zero_mem (fun _ _ => S.add_mem) fun z y =>
      MonoidAlgebra.induction_linear y (by simp) (fun _ _ => by simpa using S.add_mem) fun d a => ?_
    simpa [sm'] using S.smul_mem (el p (d, 1)) (h (.single z a))

omit [PerfectRing P p] in
variable (p X) in
theorem exists_action {B : Type} [CommMonoid B] [Algebra (ZMod p) A] [AddCommGroup X] [Module P X] (β : B →* P) (γ : B →* A) :
    ∃ _ : Module (ZModMonoidAlgebra p B) X, (∀ (b : B) (x : X), el p b • x = β b • x) ∧ (IndepOn p X β γ ↔ Indep (al p γ) X) :=
  ⟨.compHom X (al p β), fun b x => congrArg (· • x) (al_el_eq_apply p β b), .rfl⟩

theorem indep_of_inj {G : Type} [CommGroup G] [AddCommGroup X] [Module (ZModMonoidAlgebra p G) X] (q : G →* D) (h : Injective q) : Indep (mp p q) X :=
  RelativeHigmanCondition.indep (h := fun _ : Unit => 1) q (fun _ _ _ => rfl) (fun g => by simp [map_eq_one_iff q h, eq_comm (b := g)]) ⟨.id _, by simp⟩

theorem indep_mono [IsLocalRing P] [Algebra (ZMod p) A] [AddCommGroup X] [Module (MonoidAlgebra P D) X] [Module.Projective (MonoidAlgebra P D) X]
    (ψ : MonoidAlgebra P D →+* A) : IndepOn p X (mono D P) (ψ.toMonoidHom.comp (mono D P)) := by
  obtain ⟨i, e⟩ := Module.Projective.out (R := MonoidAlgebra P D) (P := X)
  refine .retract ?_ i _ e
  obtain ⟨_, sm, k⟩ := exists_action p (X →₀ P) (Units.coeHom P) (Units.coeHom P)
  obtain ⟨_, sm', k'⟩ := exists_action p (X →₀ MonoidAlgebra P D) (mono D P) (ψ.toMonoidHom.comp (mono D P))
  have su := spans_units.surj (al p (Units.coeHom P)) fun b => ⟨el p b, al_el_eq_apply p _ b⟩
  have a := k.1 (RelativelyPerfectCondition.units.indep (flat_range_of_surjective su))
  have b := indep_of_inj (p := p) (X := X →₀ P) (MonoidHom.inr D Pˣ) fun _ _ => congrArg Prod.snd
  obtain ⟨f, bf⟩ := exists_base_mono sm sm'
  have c := (spans_units (P := P)).isBase_id (p := p) (X := X →₀ P) (by simp [sm])
  have := (a.comp c (ψ.comp (algebraMap P _))).2 .projective
  have e : (al p (ψ.toMonoidHom.comp (mono D P))).comp (mp p (MonoidHom.inr D Pˣ)) = (ψ.comp (algebraMap P _)).comp (al p (Units.coeHom P)) := ringHom_ext_basisElement (by simp)
  rw [← e, b.comp bf] at this
  exact k'.2 this
end

theorem indep_pi {ι κ : Type} {P D F : ι → Type} [∀ i, CommRing (P i)] [∀ i, Algebra (ZMod p) (P i)] [∀ i, PerfectRing (P i) p] [∀ i, CommGroup (D i)]
    [∀ i, Finite (D i)] [Field κ] [Algebra (ZMod p) κ] [PerfectRing κ p] [∀ i, AddCommGroup (F i)] [∀ i, Module (MonoidAlgebra (P i) (D i)) (F i)]
    [∀ i, Module.Projective (MonoidAlgebra (P i) (D i)) (F i)] {b : ℕ} (bd : ∀ i, (powMonoidHom (α := D i) p).range.index ≤ b)
    {ξ : (∀ i, MonoidAlgebra (P i) (D i)) →+* κ} {U} (ov : Over U ξ) (val : ∀ b : ∀ i, D i × (P i)ˣ, ∃ g, (ξ fun i => mono _ _ (b i)) = Units.coeHom κ g) :
    IndepOn p (∀ i, F i) (pullbackMonoidToRings (fun i => mono (D i) (P i)) (Units.coeHom κ) ξ) ((Units.coeHom κ).comp (pullbackMonoidSnd _ _ ξ)) := by
  choose S _ _ a r e k using fun i => exists_alg p _ (F i) (β := mono (D i) (P i))
  refine .retract (Y := ∀ i, S i) ?_ ⟨⟨fun x i => a i (x i), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun i => (a i).map_smul ..⟩
    ⟨⟨fun x i => r i (x i), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun i => (r i).map_smul ..⟩ fun _ => funext fun i => e i _
  obtain ⟨n, c⟩ : ∃ n : Fin (b + 1), ∀ᶠ i in U, ∃ h t : Fin n → _, RelativelyPerfectCondition p h t (mono (D i) (P i)) :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ⟨⟨_, Nat.lt_succ_of_le (bd i)⟩, exists_monomial_indexing_of_finite p _ _⟩)
  obtain ⟨h, c⟩ := skolem.1 c
  obtain ⟨t, c⟩ := skolem.1 c
  obtain ⟨R, _, ρ, hρ⟩ := exists_ring S U
  obtain ⟨G, _, π, hπ⟩ := exists_group (fun i => D i × (P i)ˣ) U
  let j := ρ.comp (RingHom.pi fun i => (algebraMap _ (S i)).comp (Pi.evalRingHom (fun i => MonoidAlgebra (P i) (D i)) i))
  have := (j.comp (algebraMap (ZMod p) _)).toAlgebra
  obtain ⟨β, eβ⟩ := hπ.hom (j.toMonoidHom.comp (.piMap fun _ => mono _ _)) fun _ _ m =>
    (hρ.eq _ _).2 (m.mono fun i => congrArg fun b => algebraMap _ (S i) (mono (D i) (P i) b))
  obtain ⟨γ, eγ⟩ := hπ.hom (ξ.toMonoidHom.comp (.piMap fun _ => mono _ _)) fun _ _ m => ov _ _ (m.mono fun i => congrArg (mono (D i) (P i)))
  have c := RelativelyPerfectCondition.ultra hπ hρ (β := fun i => (algebraMap _ (S i)).toMonoidHom.comp (mono (D i) (P i))) eβ (h := fun j i => h i j) (t := fun j i => t i j)
    (c.mono fun i => k i _ _ _)
  refine .of_ultra ov val Units.val_injective hπ (f := ρ.toAddMonoidHom) hρ (fun b x => ?_) eγ (c.indep (flat_subring _))
  rw [eβ]
  exact (congrArg ρ (funext fun _ => Algebra.smul_def _ _)).trans (ρ.map_mul _ x)

variable {ι k P D : Type} [Field k] [CommRing P] [CommGroup D] [Finite D] {U : Ultrafilter ι}

theorem pi_eq_sum [Fintype D] (a : ι → MonoidAlgebra k D) : a = ∑ t, fun i => single t ((a i).coeff t) := by ext; simp

variable (k D U) in
theorem exists_germ : ∃ ρ : (ι → MonoidAlgebra k D) →+* MonoidAlgebra (Germ (U : Filter ι) k) D, IsUltraproductMap U ρ ∧
    ∀ t (x : ι → k), ρ (fun i => single t (x i)) = single t (Germ.ofFun x) := by
  have := Fintype.ofFinite D
  obtain ⟨E, e⟩ : ∃ E : MonoidAlgebra (ι → k) D ≃+* (ι → MonoidAlgebra k D), ∀ a i t, (E a i).coeff t = a.coeff t i :=
    ⟨.ofBijective (RingHom.pi fun i => MonoidAlgebra.mapRingHom D (Pi.evalRingHom (fun _ : ι => k) i))
      ⟨fun a b h => by ext t i; simpa using congrArg (fun a => (a i).coeff t) h, fun a => ⟨∑ t, single t fun i => (a i).coeff t, by ext; simp⟩⟩, by simp⟩
  refine ⟨(MonoidAlgebra.mapRingHom D (Germ.coeRingHom _)).comp E.symm.toRingHom, ⟨fun y => ?_, E.surjective.forall₂.2 fun a b => ?_⟩, fun t x => ?_⟩
  · choose x h using fun t => show ∃ x : ι → k, Germ.ofFun x = y.coeff t from Quot.exists_rep _
    exact ⟨E (∑ t, single t (x t)), by ext; simp [h]⟩
  · simp [MonoidAlgebra.ext_iff, Finsupp.ext_iff, e, EventuallyEq]
  · rw [show (fun i => single t (x i)) = E (single t x) by ext; simp [e, Finsupp.single_apply, ite_apply]]; simp

theorem exists_over_const [IsLocalRing P] (ξ : (ι → MonoidAlgebra k D) →+* MonoidAlgebra P D) (φ : (ι → k) →+* P)
    (h : ∀ t (x : ι → k), ξ (fun i => single t (x i)) = single t (φ x)) : ∃ U, Over U ξ := (exists_over φ).imp fun U k => over_of fun s m => by
  rw [MonoidAlgebra.one_def, ← k s m, ← h]
  exact congrArg ξ (funext fun i => by by_cases m : i ∈ s <;> simp [ind, m, MonoidAlgebra.one_def])

theorem IsUltraproductMap.ringHom {A R : Type} [CommRing A] [CommRing R] {ρ : (ι → A) →+* R} {ξ : (ι → A) →+* P} (h : IsUltraproductMap U ρ) (k : Over U ξ) :
    ∃ ψ : R →+* P, ψ.comp ρ = ξ :=
  ⟨_, ρ.liftOfSurjective_comp h.surj ⟨ξ, fun a z => (k a 0 ((h.eq _ _).1 (by simpa))).trans ξ.map_zero⟩⟩

theorem projective_base {ξ : (ι → MonoidAlgebra k D) →+* P} (ov : Over U ξ) (F : ι → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module (MonoidAlgebra k D) (F i)]
    [∀ i, Module.Projective (MonoidAlgebra k D) (F i)] : Module.Projective P (Base (∀ i, F i) ξ) := by
  have := Fintype.ofFinite D
  have b : IsBase (Base.mk (V := ∀ i, F i) ξ) := ⟨Base.exists_lift, fun S h => Base.induct (fun c v => S.smul_mem c (h v)) fun _ _ => S.add_mem⟩
  obtain ⟨ρ, hρ, e⟩ := exists_germ k D U
  obtain ⟨ψ, rfl⟩ := hρ.ringHom ov
  obtain ⟨X, f, hf, bf⟩ := hρ.exists_module F
  obtain ⟨s, lin, hs⟩ := RelativeHigmanCondition.ultra hf (.of_forall fun i => (higman_criterion_group_ring k (1 : D →* D) inv_injective fun g => by simpa using inv_surjective g).projective)
  simp only [e, inv_inv, show Germ.ofFun (l := (U : Filter ι)) (fun _ => (1 : k)) = 1 from rfl] at hs
  replace lin (c : Germ (U : Filter ι) k) := lin (single 1 c) (c.inductionOn fun x => ⟨_, fun _ => ⟨_, rfl⟩, e 1 x⟩)
  have : Module.Projective (MonoidAlgebra (Germ (U : Filter ι) k) D) X := by
    let K := Germ (U : Filter ι) k
    let _ := Module.compHom X (algebraMap K (MonoidAlgebra K D))
    have : IsScalarTower K (MonoidAlgebra K D) X := .of_algebraMap_smul fun _ _ => rfl
    obtain ⟨σ, h⟩ := proj_lift (π' := (Finsupp.linearCombination (MonoidAlgebra K D) (id : X → X)).restrictScalars K)
      (Finsupp.linearCombination_id_surjective _ X) (⟨s.toAddHom, lin⟩ : X →ₗ[K] X)
    refine .of_split (σ.sumOfConjugatesEquivariant D) (Finsupp.linearCombination _ id) (LinearMap.ext fun x => .trans ?_ (hs x))
    rw [LinearMap.comp_apply, LinearMap.sumOfConjugatesEquivariant_apply, map_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [LinearMap.conjugate_apply, map_smul]; exact congrArg _ (h _)
  obtain ⟨f', e⟩ := bf.semi (Base.mk (ψ.comp ρ))
  have : RingHomCompTriple ρ ψ (ψ.comp ρ) := ⟨rfl⟩
  exact IsBase.projective (f := f') ⟨fun g => (b.lift (g.comp f)).imp fun G h => bf.ext (G.comp f') g fun x => (congrArg G (e x)).trans (h x),
    fun S h => b.span S fun x => e x ▸ h _⟩

theorem exists_const_fst (U : Ultrafilter ι) (b : ι → D × kˣ) : ∃ (t : D) (u : (ι → k)ˣ), ∀ᶠ i in U, mono D k (b i) = single t (u.val i) :=
  ((Ultrafilter.eventually_exists_iff (P := fun t i => (b i).1 = t)).1 (.of_forall fun _ => ⟨_, rfl⟩)).imp fun _ h =>
    ⟨MulEquiv.piUnits.symm fun i => (b i).2, h.mono fun _ e => e ▸ rfl⟩

theorem indep_const {G : Type} [CommGroup G] [Algebra (ZMod p) k] [PerfectRing k p] [Algebra (ZMod p) P] [Nontrivial P] {γ : G →* P}
    {ξ : (ι → MonoidAlgebra k D) →+* P} (ov : Over U ξ) (val : ∀ b : ι → D × kˣ, ∃ g, (ξ fun i => mono _ _ (b i)) = γ g) (inj : Injective γ)
    (F : ι → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module (MonoidAlgebra k D) (F i)] [∀ i, Module.Projective (MonoidAlgebra k D) (F i)] :
    IndepOn p (∀ i, F i) (pullbackMonoidToRings (fun _ => mono D k) γ ξ) (γ.comp (pullbackMonoidSnd _ _ ξ)) := by
  obtain ⟨ρ, hρ, e⟩ := exists_germ k D U
  obtain ⟨ψ, rfl⟩ := hρ.ringHom ov
  obtain ⟨X, f, hf, bf⟩ := hρ.exists_module F
  let K := Germ (U : Filter ι) k
  have : Algebra (ZMod p) K := ((Germ.coeRingHom _).comp (algebraMap _ (ι → k))).toAlgebra
  have : PerfectRing K p := ⟨(frob p K).injective, fun c => c.inductionOn <|
    (PerfectRing.bijective_frobenius (R := k) (p := p)).2.comp_left.forall.2 fun x => ⟨.ofFun x, rfl⟩⟩
  have : Module.Projective (MonoidAlgebra K D) X := by
    have := projective_base (fun _ _ => (hρ.eq _ _).2) F
    obtain ⟨a, ha⟩ := bf.lift (Base.mk ρ)
    obtain ⟨b, hb⟩ := Base.exists_lift f
    exact .of_split a b (LinearMap.ext (bf.ext _ _ fun x => (congrArg b (ha x)).trans (hb x)))
  have ex (b : ι → D × kˣ) : ∃ g, mono D K g = ρ fun i => mono D k (b i) :=
    let ⟨t, u, h⟩ := exists_const_fst U b
    ⟨(t, Units.map (Germ.coeMulHom (M := k) (U : Filter ι)) u), (((hρ.eq _ _).2 h).trans (e _ _)).symm⟩
  choose π h using ex
  refine .of_ultra ov val inj (π := .mk' π fun a b => mono_inj (by simp only [Pi.mul_apply, map_mul, h]; exact ρ.map_mul _ _)) ⟨fun g => ?_, fun a b => ?_⟩
    (f := f.toAddMonoidHom) hf (fun b x => (f.map_smulₛₗ ..).trans (congrArg (· • f x) (h b).symm)) (fun b => congrArg ψ (h b)) (indep_mono ψ)
  · obtain ⟨x, k⟩ : ∃ x : ι → k, Germ.ofFun x = g.2.val := Quot.exists_rep _
    obtain ⟨u, hu⟩ := skolem.1 ((Ultrafilter.eventually_not.2 fun z : ∀ᶠ i in U, x i = 0 => g.2.ne_zero (k ▸ Germ.coe_eq.2 z)).mono fun _ => Ne.isUnit)
    refine ⟨fun i => (g.1, u i), mono_inj ((h _).trans ?_)⟩
    rw [mono_apply g, ← k, ← e, hρ.eq]
    exact hu.mono (by simp +contextual)
  · rw [← mono_inj.eq_iff]
    change mono D K (π a) = mono D K (π b) ↔ _
    simp only [h, hρ.eq, mono_inj.eq_iff]

end ArtinAllFields.SphereSpectrum.Pat.Der

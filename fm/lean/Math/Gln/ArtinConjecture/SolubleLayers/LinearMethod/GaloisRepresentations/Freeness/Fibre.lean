import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Nakayama
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LatticeAtGaussPoint
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R ArtinSoluble.R.Divides ArtinSoluble.R.Bundle ArtinSoluble.R.Layers ArtinSoluble.R.Setting.Layer Function Module Charts Matrix
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {A Ab A' Ab' k : Type} [CommRing A] [CommRing Ab] [IsDomain Ab] [CommRing A'] [CommRing Ab'] [IsDomain Ab']
  [Field k] [Algebra A k] {r : Reduction A Ab} {r' : Reduction A' Ab'} {y : PrimeSpectrum Ab} {x : PrimeSpectrum Ab'} {L B : D.Layer} {Q : Finset D.Probe}
  {S : SafeModules D (r.O ⊥)} {s : Site D r} {s' : Site D r'} {Z : D.Probe ⊕ D.Probe → D.GK → Prop}

theorem map_mulVec_comp {n : Type} [Fintype n] (f : A →+* A') (E : Matrix n n A) (v) : E.map f *ᵥ (f ∘ v) = f ∘ (E *ᵥ v) :=
  funext fun _ => (f.map_mulVec ..).symm

theorem mem_iff_fixed (h : Atlas y B Q s S.family Z) (sp : B.Splits Q) (j : Relabel D) {E : Matrix _ _ (Localization.AtPrime y.asIdeal)} (idem : E * E = E)
    (tr : ∀ v, v ∈ (fun v => j.equiv B Q _ (r.red ⊥ ∘ v)) '' S.mod B Q ↔ E.map (Reduction.specBar (bot_le : ⊥ ≤ y)) *ᵥ v = v)
    (f : Localization.AtPrime y.asIdeal →+* k) (hf : ∀ a, f (algebraMap _ _ (r.π a)) = algebraMap A k a) (v) :
    (S.family.bundle r.u).Mem B.sub Q v ↔ ∃ c, E.map f *ᵥ c = c ∧ j.un c = v := by
  let ι (a) := algebraMap _ (Localization.AtPrime y.asIdeal) (r.π a)
  have lat (c) : j.un c ∈ (S.family.bundle r.u).lat Q 1 ↔ E *ᵥ (ι ∘ c) = ι ∘ c := by
    have := tr (Reduction.specBar (bot_le : ⊥ ≤ y) ∘ ι ∘ c)
    erw [map_mulVec_comp (Reduction.specBar (bot_le : ⊥ ≤ y)).toRingHom, (Reduction.specBar_injective _).comp_left.eq_iff] at this
    rw [← this, h.mem_lat_iff le_rfl sp h.safe (j.isFn_inverse c),
      show Reduction.specBar (bot_le : ⊥ ≤ y) ∘ ι ∘ c = (r.red ⊥).comp (algebraMap A _) ∘ c from
        funext fun _ => (AlgHom.commutes _ _).trans (r.red_algebraMap ⊥ _).symm, ← j.equiv_un (_ ∘ c), ← j.push_inverse]
    simp only [pow_one, ← r.red_eq_zero_iff, map_sub, sub_eq_zero, Set.mem_image, EmbeddingLike.apply_eq_iff_eq]
    refine ⟨fun ⟨x, a, b⟩ => ⟨_, a.2.1, funext fun _ => (b _ _).symm⟩, fun ⟨x, a, b⟩ => ⟨B.ofFin Q x, S.push_ofFin_mem (.id _) h.safe sp a, ?_⟩⟩
    rw [← toFin_ofFin x] at b
    exact congrFun₂ ((ofFin_toFin ((j.isFn_inverse c).push (map_zero ((r.red ⊥).comp (algebraMap A _))))).symm.trans
      ((congrArg _ b.symm).trans (ofFin_toFin ((isFn_ofFin x).push (map_zero (r.red ⊥))))))
  have tn (c : B.Places Q ⊕ B.Places Q → A) (a : k) : j.un (a • f ∘ ι ∘ c) = tens (j.un c) a :=
    (congrArg j.un (by ext; simp [ι, hf, Algebra.smul_def, mul_comm])).trans (j.push_inverse (LinearMap.toSpanSingleton A k a) c).symm
  constructor
  · intro hv
    induction hv with
    | zero => exact ⟨0, by simp, (j.jInverseLinear B Q k k).map_zero⟩
    | add _ _ a b =>
      obtain ⟨a, x, rfl⟩ := a
      obtain ⟨b, z, rfl⟩ := b
      exact ⟨a + b, by rw [mulVec_add, x, z], (j.jInverseLinear B Q k k).map_add a b⟩
    | @tens m w a l fn z =>
      obtain rfl | m0 := m.eq_zero_or_pos
      · obtain rfl : a = 0 := by simpa using z
        exact ⟨0, by simp, (j.jInverseLinear B Q k k).map_zero.trans (by ext; simp)⟩
      rw [← j.inverse_fn fn] at l ⊢
      exact ⟨_, by rw [mulVec_smul, map_mulVec_comp, (lat _).1 ((S.family.bundle r.u).anti Q m0 l)], tn _ a⟩
  · rintro ⟨c, e, rfl⟩
    refine (Submodule.span_le (p := ((S.family.bundle r.u).sec k B.sub Q k).comap (j.jInverseLinear B Q k k))).2 ?_ ((range_mulVecLin (E.map f)).le ⟨c, e⟩)
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite y.asIdeal.primeCompl (E.col i)
    choose w hw using fun n => r.surj.exists.1 (ht n)
    obtain ⟨a, ha⟩ := (IsLocalization.map_units (Localization.AtPrime y.asIdeal) t).exists_left_inv
    have e : ι ∘ w = t.1 • E.col i := funext hw
    have := Mem.tens (x := f a) ((lat w).2 (by rw [e, mulVec_smul]; exact congrArg (t.1 • ·.col i) idem)) (j.isFn_inverse w) (by simp [Algebra.smul_def, ← hf])
    rwa [← tn, e, show f a • f ∘ (t.1 • E.col i) = (E.map f).col i by ext; simp [Algebra.smul_def, ← map_mul, ← mul_assoc, ha]] at this

variable (k r y) in
def IsOver : Prop := ∀ a, algebraMap A k a = 0 ↔ r.π a ∈ y.asIdeal

theorem IsOver.exists_hom (o : IsOver k r y) : ∃ φ : r.O y →+* k, ∀ a, φ (algebraMap A _ a) = algebraMap A k a :=
  r.exists_lift y ⊥ _ ((o _).2 (by simp)) fun a h => Ne.isUnit ((o a).not.2 h)

theorem IsOver.pow (o : IsOver k r y) : algebraMap A k r.u ^ 1 = 0 := by simp [o _]

theorem IsOver.exists_alg (o : IsOver k r y) : ∃ (_ : Algebra Ab k) (f : Localization.AtPrime y.asIdeal →ₐ[Ab] k),
    (∀ a, algebraMap Ab k a = 0 → a ∈ y.asIdeal) ∧ ∀ a, f (algebraMap _ _ (r.π a)) = algebraMap A k a := by
  let i := (r.π.liftOfSurjective r.surj ⟨algebraMap A k, fun a (h : _ = _) => (o a).2 (by simp [h])⟩).toAlgebra
  have e (a) : algebraMap Ab k (r.π a) = algebraMap A k a := r.π.liftOfSurjective_comp_apply ..
  have z : ∀ a, algebraMap Ab k a = 0 → a ∈ y.asIdeal := r.surj.forall.2 fun a => e a ▸ (o a).1
  exact ⟨i, IsLocalization.liftAlgHom (M := y.asIdeal.primeCompl) (f := Algebra.ofId _ _) fun t => Ne.isUnit (mt (z t) t.2), z,
    fun a => (AlgHom.commutes ..).trans (e a)⟩

section
variable (h : Atlas y B Q s S.family Z) (sp : B.Splits Q) (sim : ∀ q ∈ Q, s.simple q) (o : IsOver k r y)
include h sp sim o

theorem rank_le_places (pr : ∀ q g, Z (.inl q) g ↔ ¬ Z (.inr q) g) : FiniteDimensional k ((S.family.bundle r.u).sec k B.sub Q k) ∧
    finrank k ((S.family.bundle r.u).sec k B.sub Q k) ≤ Fintype.card (B.Places Q) := by
  classical
  obtain ⟨φ, hφ⟩ := o.exists_hom
  have ch := h.chart subset_rfl sim (Cube.self_mem_layers sp) h.safe
  set f := (r.spec (bot_le : ⊥ ≤ y)).toRingHom
  let c (z : B.Places Q) : B.Places Q ⊕ B.Places Q := if Z (.inr z.1) (B.lift z.2) then .inr z else .inl z
  choose e m he using fun z : B.Places Q => ch.surj _ (isFn_ofFin (L := B) (Q := Q) fun i => if z = i.elim id id then 1 else 0)
  replace he (z w) : B.toFin Q (e z) (c w) = if z = w then 1 else 0 := by
    refine ((he z _ _ ?_).trans (congrFun (toFin_ofFin _) (c w))).trans ?_ <;> by_cases x : Z (.inr w.1) (B.lift w.2) <;> simp [c, x, coordOf, pr]
  have inj (w) (hw : w ∈ S.family.intg f B Q) (z : ∀ z, B.toFin Q w (c z) = 0) : w = 0 := by
    have fn := Family.isFn_of_mem_intg (r.spec_injective _) hw
    refine funext₂ fun i g => (map_eq_zero_iff f (r.spec_injective _)).1 (congrFun₂ (ch.inj _ hw fun i g x => ?_) i g)
    refine (congrArg f ?_).trans f.map_zero
    by_cases hi : i ∈ Q.disjSum Q
    swap; exact fn.supp i hi g
    have eq := (B.toGal_lift (B.toGal g)).symm
    rw [← h.shape.mul_iff i g (b := g⁻¹ * B.lift (B.toGal g)) (B.toGal_eq.1 eq), mul_inv_cancel_left] at x
    rw [fn.congr_gal i eq]
    obtain ⟨q | q, rfl⟩ := mem_iff_val.1 hi <;> simp only [Sum.map_inl, Sum.map_inr, pr] at x <;> simpa [c, x] using z (q, B.toGal g)
  have le : (S.family.bundle r.u).sec k B.sub Q k ≤ .span k (.range fun z => push φ (e z)) := by
    rw [h.sec_eq sim (Cube.self_mem_layers sp) h.safe φ hφ o.pow, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have := sub_eq_zero.1 (inj (∑ z, B.toFin Q w (c z) • e z - w) (sub_mem (sum_mem fun z _ => Submodule.smul_mem _ _ (m z)) hw) fun z => by
      simp only [toFin] at he; simp [toFin, he])
    exact (Submodule.mem_span_range_iff_exists_fun k).2 ⟨fun z => φ (B.toFin Q w (c z)), funext₂ fun i g => by simpa using congr(φ ($this i g))⟩
  have := Module.Finite.span_of_finite k (Set.finite_range fun z => push φ (e z))
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans (finrank_range_le_card _)⟩

theorem form_sec (iso : ∀ v ∈ S.mod B Q, ∀ w ∈ S.mod B Q, form id v w = 0) {v w} (a : v ∈ (S.family.bundle r.u).sec k B.sub Q k)
    (b : w ∈ (S.family.bundle r.u).sec k B.sub Q k) : form id (B.toFin Q v) (B.toFin Q w) = 0 := by
  obtain ⟨φ, hφ⟩ := o.exists_hom
  rw [h.sec_eq sim (Cube.self_mem_layers sp) h.safe φ hφ o.pow] at a b
  have lin {T} {v : D.Probe ⊕ D.Probe → D.GK → k} {c} (a : v ∈ Submodule.span k T) (z : ∀ v ∈ T, form id (B.toFin Q v) c = 0) : form id (B.toFin Q v) c = 0 :=
    (Submodule.span_le (p := LinearMap.ker (⟨⟨fun v => form id (B.toFin Q v) c, fun _ _ => by simp [form, toFin, add_mul, Finset.sum_add_distrib]; ring⟩,
      fun _ _ => by simp [form, toFin, Finset.mul_sum, mul_add, mul_assoc]⟩ : _ →ₗ[k] k))).2 z a
  refine lin a fun v a => (form_comm _ _).trans (lin b ?_)
  obtain ⟨v, a, rfl⟩ := a
  rintro _ ⟨w, b, rfl⟩
  refine (form_map φ (B.toFin Q w) (B.toFin Q v)).trans ((congrArg φ ?_).trans φ.map_zero)
  exact (map_eq_zero_iff (r.spec (bot_le : ⊥ ≤ y)).toRingHom (r.spec_injective _)).1 ((form_map ..).symm.trans (iso _ b.2.1 _ a.2.1))
end

variable [Algebra A A'] [Algebra A' k] [IsScalarTower A A' k] {S' : SafeModules D (r'.O ⊥)} (τ : r.O ⊥ →+* r'.O ⊥)
  (hτ : ∀ a, τ (algebraMap A _ a) = algebraMap A' _ (algebraMap A A' a)) (hu : algebraMap A A' r.u = r'.u)
include hτ hu

theorem push_mem_lat (le : ∀ L : D.Layer, L.Safe → L.Splits Q → ∀ v ∈ S.mod L Q, τ ∘ v ∈ S'.mod L Q) (m) :
    ∀ w ∈ (S.family.bundle r.u).lat Q m, push (algebraMap A A') w ∈ (S'.family.bundle r'.u).lat Q m := by
  rintro w ⟨z, hz, d⟩
  refine ⟨push τ z, ?_, fun i g => by simpa only [map_pow, map_sub, hτ, hu, push_apply] using map_dvd τ (d i g)⟩
  have zero : push τ (0 : D.Probe ⊕ D.Probe → D.GK → _) = 0 := funext₂ fun _ _ => τ.map_zero
  refine Submodule.iSup_induction _ (motive := fun z => push τ z ∈ ⨆ L, S'.family.mod L Q) hz (fun L v hv => ?_) (zero ▸ zero_mem _)
    fun a b x y => by rw [Family.push_add]; exact add_mem x y
  by_cases c : L.Safe ∧ L.Splits Q
  · exact Submodule.mem_iSup_of_mem L ⟨hv.1.push τ.map_zero, le L c.1 c.2 _ hv.2.1, absurd c⟩
  · rw [hv.2.2 c, zero]; exact zero_mem _

theorem sec_le_sup {S' : Bool → SafeModules D (r'.O ⊥)} (h : Atlas y B Q s S.family Z) (h' : ∀ t, ∃ Z, Atlas x B Q s' (S' t).family Z) (sp : B.Splits Q)
    (sim : ∀ q ∈ Q, s.simple q) (sim' : ∀ q ∈ Q, s'.simple q) (o : IsOver k r y) (o' : IsOver k r' x)
    (sup : ∀ v : _ → r'.O x, r'.spec bot_le ∘ v ∈ Submodule.span (r'.O ⊥) ((τ ∘ ·) '' S.mod B Q) →
      ∃ a : Bool → _, v = a true + a false ∧ ∀ t, r'.spec (bot_le (a := x)) ∘ a t ∈ (S' t).mod B Q) :
    (S.family.bundle r.u).sec k B.sub Q k ≤ ((S' true).family.bundle r'.u).sec k B.sub Q k ⊔ ((S' false).family.bundle r'.u).sec k B.sub Q k := by
  obtain ⟨φ, hφ⟩ := o'.exists_hom
  obtain ⟨ψ, hψ⟩ := r.exists_map y r' x (algebraMap A A') hu.symm.dvd fun a => by rw [← o', ← o, ← IsScalarTower.algebraMap_apply]; exact id
  have e : τ.comp (r.spec (bot_le : ⊥ ≤ y)).toRingHom = (r'.spec (bot_le : ⊥ ≤ x)).toRingHom.comp ψ :=
    r.hom_ext y (.span {r'.uO ⊥}) (by simp [hτ, hu, Ideal.mem_span_singleton]) fun a => by simp [hτ, hψ]
  rw [h.sec_eq sim (Cube.self_mem_layers sp) h.safe (φ.comp ψ) (fun a => by rw [φ.comp_apply, hψ, hφ, ← IsScalarTower.algebraMap_apply]) o.pow, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, eq, m⟩ := sup (B.toFin Q (push ψ w)) (Submodule.subset_span ⟨_, hw.2.1, funext fun i => congr($e (B.toFin Q w i))⟩)
  have this (t) := ((h' t).choose_spec.sec_eq sim' (Cube.self_mem_layers sp) h.safe φ hφ o'.pow).ge
    (Submodule.subset_span ⟨B.ofFin Q (a t), (S' t).push_ofFin_mem _ h.safe sp (m t), rfl⟩)
  change push φ (push ψ w) ∈ _
  convert Submodule.add_mem_sup (this true) (this false)
  rw [← Family.push_add, ← ofFin_toFin ((Family.isFn_of_mem_intg (r.spec_injective _) hw).push ψ.map_zero), eq,
    ← ofFin_toFin ((isFn_ofFin (a true)).add (isFn_ofFin (a false))),
    show B.toFin Q (B.ofFin Q (a true) + B.ofFin Q (a false)) = a true + a false from congrArg₂ (· + ·) (toFin_ofFin (a true)) (toFin_ofFin (a false))]
  try rfl

theorem annihilates_map (h : Atlas ⊥ ⊤ Q s S.family Z) (sim : ∀ q ∈ Q, s.simple q) (al : ∀ {M : D.Layer}, M.Splits Q → M ∈ Cube.layers ⊤ Q s.Al)
    (le : ∀ L : D.Layer, L.Safe → L.Splits Q → S'.mod L Q ≤ .span _ ((τ ∘ ·) '' S.mod L Q)) (sp : L.Splits Q) [Fintype (D.GK ⧸ L.sub)] {m z}
    (hz : Annihilates (S.family.bundle r.u) L.sub Q m z) : Annihilates (S'.family.bundle r'.u) L.sub Q m fun i g => algebraMap A A' (z i g) := by
  rintro w ⟨v, hv, d⟩ fn
  obtain ⟨C, _, _, π, hπ⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (π : r'.O ⊥ →ₐ[A] C), ∀ a, π a = 0 ↔ r'.uO ⊥ ^ m ∣ a :=
    ⟨_, _, _, Ideal.Quotient.mkₐ A (.span {r'.uO ⊥ ^ m}), Ideal.Quotient.eq_zero_iff_dvd _⟩
  have c (a) : π (τ (algebraMap A _ a)) = algebraMap A C a := by rw [hτ, ← IsScalarTower.algebraMap_apply, π.commutes]
  have um : algebraMap A C r.u ^ m = 0 := by rw [← c, hτ, hu, ← map_pow, hπ]
  have lv : Lives r.u m ((⊥ : PrimeSpectrum Ab).asIdeal.comap r.π).primeCompl C :=
    .of_algebra C (by rwa [map_pow]) fun t ht => c t ▸ ((r.isUnit_algebraMap ⊥ ht).map τ).map π
  let V (M : D.Layer) := ((S.family.bundle r.u).sec C M.sub Q C).comap
    (⟨⟨push π, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ : (D.Probe ⊕ D.Probe → D.GK → r'.O ⊥) →ₛₗ[π.toRingHom] _)
  have anti : Antitone V := fun _ _ l _ x => Mem.mono x le_rfl fun _ y => l y
  obtain ⟨M, sM, hM⟩ : ∃ M : D.Layer, M.Splits Q ∧ v ∈ V M := by
    refine Submodule.iSup_induction _ (motive := fun v => ∃ M : D.Layer, M.Splits Q ∧ v ∈ V M) hv (fun M v hv => ?_) ⟨L, sp, zero_mem _⟩
      fun _ _ ⟨M, a, b⟩ ⟨N, c, d⟩ => ⟨_, a.inf c, add_mem (anti inf_le_left b) (anti inf_le_right d)⟩
    by_cases x : M.Safe ∧ M.Splits Q
    swap; exact ⟨L, sp, hv.2.2 x ▸ zero_mem _⟩
    obtain ⟨w, a, e⟩ := (Submodule.span_le (p := (V M ⊓ Bundle.fn _ M.sub (Q.disjSum Q) _).map
      (⟨⟨M.toFin Q, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[r'.O ⊥] _))).2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨push τ (M.ofFin Q a), ⟨(h.sec_eq sim (al x.2) x.1 (π.toRingHom.comp τ) c um).ge (Submodule.subset_span
          ⟨M.ofFin Q a, S.push_ofFin_mem _ x.1 x.2 (by simpa [comp_def] using ha), rfl⟩), (isFn_ofFin a).push τ.map_zero⟩,
          congrArg (τ ∘ ·) (toFin_ofFin a)⟩) (le M x.1 x.2 hv.2.1)
    obtain rfl : w = v := (ofFin_toFin a.2).symm.trans ((congrArg _ e).trans (ofFin_toFin hv.1))
    exact ⟨M, x.2, a.1⟩
  have mem : (S.family.bundle r.u).Mem (M ⊓ L).sub Q (push π v) := anti inf_le_left hM
  rw [← show push (fun a => π (algebraMap A' _ a)) w = push π v from funext₂ fun i g => sub_eq_zero.1 ((map_sub π ..).symm.trans ((hπ _).2 (d i g)))] at mem
  have := pair_mem (h.splitOn sim (al sp)) lv hz ((h.splitOn sim (al (sM.inf sp))).mem_of_isFn lv (fun _ x => x.2) (fun _ x => L.le_Kω x) mem (fn.push (by simp)))
  rw [← r'.pow_dvd_algebraMap_iff' ⊥, ← hπ]
  simpa only [pair_apply, map_sum, map_mul, ← hτ, c, Algebra.smul_def, push_apply] using this

end ArtinSoluble.L.Rep.Free

import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer

variable {F F' : Type} [Field F] [Algebra Qbar F] [Field F'] [Algebra Qbar F']

theorem exists_algHom_of_ne_top {B : Type*} [CommRing B] [Algebra Qbar B] [Algebra.FiniteType Qbar B]
    {I : Ideal B} (hI : I ≠ ⊤) : ∃ φ : B →ₐ[Qbar] Qbar, ∀ b ∈ I, φ b = 0 := by
  obtain ⟨M, hM, le⟩ := I.exists_le_maximal hI
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing Qbar (B ⧸ M)
  refine ⟨(IsAlgClosed.lift : B ⧸ M →ₐ[Qbar] Qbar).comp (Ideal.Quotient.mkₐ Qbar M), fun b hb => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.2 (le hb)]

omit [Algebra Qbar F] in
private theorem mul_mem_nonunits {V : ValuationSubring F} {f g : F} (hf : f ∈ V) (hg : g ∈ V.nonunits) :
    f * g ∈ V.nonunits := by
  rw [V.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff f).2 hf)).trans_lt hg

omit [Algebra Qbar F] in
private theorem mem_of_sub_mem_nonunits {V : ValuationSubring F} {f g : F} (hg : g ∈ V)
    (h : f - g ∈ V.nonunits) : f ∈ V := by
  simpa using add_mem (show f - g ∈ V from V.nonunits_subset h) hg

namespace Point
variable (z : Point F) {f g : F}

theorem sub_value_mem (hf : f ∈ z.ring) : f - algebraMap Qbar F (z f) ∈ z.ring.nonunits := by
  rw [Point.value, dite_eq_left hf]
  exact (z.exists_value f hf).choose_spec

theorem value_eq_iff (hf : f ∈ z.ring) {c : Qbar} :
    z f = c ↔ f - algebraMap Qbar F c ∈ z.ring.nonunits := by
  refine ⟨fun h => h ▸ z.sub_value_mem hf, fun h => ?_⟩
  have := sub_mem h (z.sub_value_mem hf)
  rw [sub_sub_sub_cancel_left, ← map_sub, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀] at this
  exact sub_eq_zero.1 ((map_eq_zero _).1 (this.resolve_right (not_not.2 (z.algebraMap_mem _))))

theorem value_of_notMem (hf : f ∉ z.ring) : z f = 0 :=
  dite_eq_right hf

theorem mem_of_value_ne_zero (hf : z f ≠ 0) : f ∈ z.ring :=
  of_not_not (mt z.value_of_notMem hf)

theorem value_eq_zero_iff (hf : f ∈ z.ring) : z f = 0 ↔ f ∈ z.ring.nonunits := by
  simp [z.value_eq_iff hf]

@[simp] theorem value_algebraMap (c : Qbar) : z (algebraMap Qbar F c) = c := by
  simp [z.value_eq_iff (z.algebraMap_mem c)]

@[simp] theorem value_zero : z 0 = 0 := by simpa only [map_zero] using z.value_algebraMap 0

@[simp] theorem value_one : z 1 = 1 := by simpa only [map_one] using z.value_algebraMap 1

theorem value_add (hf : f ∈ z.ring) (hg : g ∈ z.ring) : z (f + g) = z f + z g := by
  rw [z.value_eq_iff (add_mem hf hg), map_add, add_sub_add_comm]
  exact add_mem (z.sub_value_mem hf) (z.sub_value_mem hg)

theorem value_mul (hf : f ∈ z.ring) (hg : g ∈ z.ring) : z (f * g) = z f * z g := by
  rw [z.value_eq_iff (mul_mem hf hg), map_mul]
  convert add_mem (mul_mem_nonunits hf (z.sub_value_mem hg))
    (mul_mem_nonunits (z.algebraMap_mem (z g)) (z.sub_value_mem hf)) using 1
  ring

def subalgebra : Subalgebra Qbar F :=
  { z.ring.toSubring.toSubsemiring with algebraMap_mem' := z.algebraMap_mem }

@[simp] theorem mem_subalgebra : f ∈ z.subalgebra ↔ f ∈ z.ring := Iff.rfl

def eval (A : Subalgebra Qbar F) (h : A ≤ z.subalgebra) : A →ₐ[Qbar] Qbar where
  toFun f := z f
  map_one' := z.value_one
  map_mul' f g := z.value_mul (h f.2) (h g.2)
  map_zero' := z.value_zero
  map_add' f g := z.value_add (h f.2) (h g.2)
  commutes' := z.value_algebraMap

@[simp] theorem eval_apply (A : Subalgebra Qbar F) (h : A ≤ z.subalgebra) (f : A) :
    z.eval A h f = z f := rfl

theorem smul_mem (c : Qbar) (hf : f ∈ z.ring) : c • f ∈ z.ring := z.subalgebra.smul_mem hf c

@[simp] theorem value_smul (c : Qbar) (f : F) : z (c • f) = c * z f := by
  by_cases hf : f ∈ z.ring
  · rw [Algebra.smul_def, z.value_mul (z.algebraMap_mem c) hf, value_algebraMap]
  obtain rfl | hc := eq_or_ne c 0
  · simp
  rw [z.value_of_notMem hf, mul_zero]
  exact z.value_of_notMem fun h => hf (by simpa [hc] using z.smul_mem c⁻¹ h)

@[simp] theorem value_neg (f : F) : z (-f) = -z f := by simpa only [neg_smul, one_smul, neg_mul, one_mul] using z.value_smul (-1) f

theorem value_sub (hf : f ∈ z.ring) (hg : g ∈ z.ring) : z (f - g) = z f - z g :=
  map_sub (z.eval _ le_rfl) ⟨f, hf⟩ ⟨g, hg⟩

theorem value_sum {ι : Type*} (s : Finset ι) {f : ι → F} (hf : ∀ i ∈ s, f i ∈ z.ring) :
    z (∑ i ∈ s, f i) = ∑ i ∈ s, z (f i) := by
  have := map_sum (z.eval _ le_rfl) (fun i : s => ⟨f i, hf i i.2⟩) s.attach
  simpa only [eval_apply, AddSubmonoidClass.coe_finsetSum, s.sum_attach f, s.sum_attach fun i => z (f i)]
    using this

theorem value_prod {ι : Type*} (s : Finset ι) {f : ι → F} (hf : ∀ i ∈ s, f i ∈ z.ring) :
    z (∏ i ∈ s, f i) = ∏ i ∈ s, z (f i) := by
  have := map_prod (z.eval _ le_rfl) (fun i : s => ⟨f i, hf i i.2⟩) s.attach
  simpa only [eval_apply, SubmonoidClass.coe_finsetProd, s.prod_attach f, s.prod_attach fun i => z (f i)]
    using this

theorem aeval_mem {ι : Type*} {x : ι → F} (hx : ∀ i, x i ∈ z.ring) (P : MvPolynomial ι Qbar) :
    MvPolynomial.aeval x P ∈ z.ring :=
  MvPolynomial.eval₂_mem (fun _ _ => z.algebraMap_mem _) hx

theorem value_aeval {ι : Type*} {x : ι → F} (hx : ∀ i, x i ∈ z.ring) (P : MvPolynomial ι Qbar) :
    z (MvPolynomial.aeval x P) = MvPolynomial.eval (fun i => z (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [z.value_add, z.aeval_mem hx, hP, hQ]
  | mul_X P i hP => simp [z.value_mul, z.aeval_mem hx, hx, hP]

theorem value_ne_zero_iff : z f ≠ 0 ↔ f ≠ 0 ∧ f ∈ z.ring ∧ f⁻¹ ∈ z.ring := by
  by_cases hf : f ∈ z.ring
  · simp [z.value_eq_zero_iff hf, ValuationSubring.mem_nonunits_iff_or, hf]
  · simp [z.value_of_notMem hf, hf]

theorem ne_zero_of_value_ne_zero (hf : z f ≠ 0) : f ≠ 0 := (z.value_ne_zero_iff.1 hf).1

theorem inv_mem (hf : z f ≠ 0) : f⁻¹ ∈ z.ring := (z.value_ne_zero_iff.1 hf).2.2

theorem div_mem (hf : f ∈ z.ring) (hg : z g ≠ 0) : f / g ∈ z.ring :=
  div_eq_mul_inv f g ▸ mul_mem hf (z.inv_mem hg)

@[simp] theorem value_inv (f : F) : z f⁻¹ = (z f)⁻¹ := by
  by_cases h : z f = 0
  · rw [h, inv_zero]
    contrapose h
    obtain ⟨h₀, h₁, h₂⟩ := z.value_ne_zero_iff.1 h
    exact z.value_ne_zero_iff.2 ⟨by simpa using h₀, by simpa using h₂, h₁⟩
  · obtain ⟨h₀, h₁, h₂⟩ := z.value_ne_zero_iff.1 h
    exact eq_inv_of_mul_eq_one_left (by rw [← z.value_mul h₂ h₁, inv_mul_cancel₀ h₀, value_one])

@[simp] theorem value_pow (f : F) (n : ℕ) : z (f ^ n) = z f ^ n := by
  have key (f) (hf : f ∈ z.ring) : z (f ^ n) = z f ^ n := map_pow (z.eval _ le_rfl) ⟨f, hf⟩ n
  obtain h | h := z.ring.mem_or_inv_mem f
  · exact key f h
  · simpa using key _ h

theorem value_div (hf : f ∈ z.ring) (hg : z g ≠ 0) : z (f / g) = z f / z g := by
  rw [div_eq_mul_inv, z.value_mul hf (z.inv_mem hg), value_inv, div_eq_mul_inv]

theorem mem_of_isIntegral {A : Subalgebra Qbar F} (h : A ≤ z.subalgebra) (hf : IsIntegral A f) :
    f ∈ z.ring :=
  LocalSubring.mem_of_isMax_of_isIntegral z.ring.isMax_toLocalSubring
    (hf.map_of_comp_eq (Subring.inclusion (show A.toSubring ≤ z.ring.toSubring from h)) (RingHom.id F) rfl)

private theorem exists_graph (V : ValuationSubring F) (hV : ∀ c, algebraMap Qbar F c ∈ V) {S : Set F}
    (hS : S.Finite) (h : S ⊆ V) : ∃ G : Subalgebra Qbar (F × Qbar), (0, 1) ∉ G ∧
      (∀ a c, a - algebraMap Qbar F c ∈ V.nonunits → (a, c) ∈ G) ∧ ∀ a ∈ S, ∃ c, (a, c) ∈ G := by
  have := Algebra.FiniteType.adjoin_of_finite (R := Qbar) hS
  have hB (b : Algebra.adjoin Qbar S) : b.1 ∈ V :=
    Algebra.adjoin_le (S := { V.toSubring.toSubsemiring with algebraMap_mem' := hV }) h b.2
  let I : Ideal (Algebra.adjoin Qbar S) :=
    { carrier := {b | b.1 ∈ V.nonunits}
      add_mem' := V.nonunits.add_mem
      zero_mem' := V.nonunits.zero_mem
      smul_mem' := fun a _ hb => mul_mem_nonunits (hB a) hb }
  obtain ⟨φ, hφ⟩ := exists_algHom_of_ne_top (I := I) (I.ne_top_iff_one.2 fun h =>
    absurd (V.mem_nonunits_iff.1 h) (by simp))
  refine ⟨{ carrier := {x | ∃ b : Algebra.adjoin Qbar S, x.1 - b ∈ V.nonunits ∧ φ b = x.2}
            mul_mem' := ?_, add_mem' := ?_
            algebraMap_mem' := fun c => ⟨algebraMap _ _ c, by simp, by simp⟩ }, ?_,
    fun a c hc => ⟨algebraMap _ _ c, hc, by simp⟩,
    fun a ha => ⟨_, ⟨a, Algebra.subset_adjoin ha⟩, by simp, rfl⟩⟩
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    refine ⟨a * b, ?_, by simp [ea, eb]⟩
    convert add_mem (mul_mem_nonunits (mem_of_sub_mem_nonunits (hB a) ha) hb)
      (mul_mem_nonunits (hB b) ha) using 1
    simp only [Prod.fst_mul, Subalgebra.coe_mul]; ring
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, by simpa [add_sub_add_comm] using add_mem ha hb, by simp [ea, eb]⟩
  · rintro ⟨b, hb, e⟩
    exact zero_ne_one ((hφ b (show b.1 ∈ V.nonunits by simpa using hb)).symm.trans e)

private theorem exists_of_graph (G : Subalgebra Qbar (F × Qbar)) (hG : (0, 1) ∉ G) :
    ∃ z : Point F, ∀ x ∈ G, x.1 ∈ z.ring ∧ z x.1 = x.2 := by
  obtain ⟨M, le, hM⟩ := zorn_le_nonempty₀ {G : Subalgebra Qbar (F × Qbar) | (0, 1) ∉ G}
    (fun c hc chain y hy => ⟨⨆ i : c, i.1, fun h => by
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed chain.directedOn.directed_val] at h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      exact hc i.2 hi, fun i hi => le_iSup (fun i : c => i.1) ⟨i, hi⟩⟩) G hG
  let A := M.map (AlgHom.fst Qbar F Qbar)
  let I : Ideal A.toSubring :=
    { carrier := {a | (a.1, 0) ∈ M}
      add_mem' := fun ha hb => by simpa using M.add_mem ha hb
      zero_mem' := M.zero_mem
      smul_mem' := by
        rintro ⟨_, ⟨a, c⟩, ha, rfl⟩ b hb
        simpa using M.mul_mem ha hb }
  obtain ⟨V, hA, hI⟩ := I.image_subset_nonunits_valuationSubring (I.ne_top_iff_one.2 fun h =>
    hM.1 (by simpa [Prod.one_eq_mk] using M.sub_mem M.one_mem h))
  have hV (c) : algebraMap Qbar F c ∈ V := hA (A.algebraMap_mem c)
  have key (x) (hx : x ∈ M) : x.1 - algebraMap Qbar F x.2 ∈ V.nonunits := by
    have : (x.1 - algebraMap Qbar F x.2, 0) ∈ M := by
      convert M.sub_mem hx (M.algebraMap_mem x.2) using 1
      ext <;> simp
    exact hI ⟨⟨_, _, this, rfl⟩, this, rfl⟩
  refine ⟨⟨V, hV, fun f hf => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨G', h₁, h₂, h₃⟩ := exists_graph V hV (Set.finite_singleton f) (by simpa)
    obtain ⟨c, hc⟩ := h₃ f rfl
    exact ⟨c, key _ (hM.2 h₁ (fun x hx => h₂ _ _ (key x hx)) hc)⟩
  · have := mem_of_sub_mem_nonunits (hV _) (key x (le hx))
    exact ⟨this, (value_eq_iff _ this).2 (key x (le hx))⟩

theorem exists_of_ker_le {B : Type*} [CommRing B] [Algebra Qbar B] (j : B →ₐ[Qbar] F) (φ : B →ₐ[Qbar] Qbar)
    (h : ∀ b, j b = 0 → φ b = 0) : ∃ z : Point F, ∀ b, j b ∈ z.ring ∧ z (j b) = φ b := by
  obtain ⟨z, hz⟩ := exists_of_graph (j.prod φ).range fun ⟨b, hb⟩ =>
    zero_ne_one ((h b congr($hb.1)).symm.trans congr($hb.2))
  exact ⟨z, fun b => hz _ ⟨b, rfl⟩⟩

theorem exists_of_algHom (A : Subalgebra Qbar F) (φ : A →ₐ[Qbar] Qbar) :
    ∃ z : Point F, A ≤ z.subalgebra ∧ ∀ f : A, z f = φ f := by
  obtain ⟨z, hz⟩ := exists_of_ker_le A.val φ fun b hb => by rw [show b = 0 from Subtype.ext hb, map_zero]
  exact ⟨z, fun f hf => (hz ⟨f, hf⟩).1, fun f => (hz f).2⟩

theorem exists_ring_le (V : ValuationSubring F) (hV : ∀ c, algebraMap Qbar F c ∈ V) {S : Set F}
    (hS : S.Finite) (h : S ⊆ V) : ∃ z : Point F, z.ring ≤ V ∧ S ⊆ z.ring := by
  obtain ⟨G, h₁, h₂, h₃⟩ := exists_graph V hV hS h
  obtain ⟨z, hz⟩ := exists_of_graph G h₁
  refine ⟨z, ValuationSubring.nonunits_le_nonunits.1 fun f hf => ?_, fun f hf => (hz _ (h₃ f hf).choose_spec).1⟩
  have := hz _ (h₂ f 0 (by simpa))
  exact (z.value_eq_zero_iff this.1).1 this.2

theorem exists_general {S : Set F} (hS : S.Finite) :
    ∃ z : Point F, ∀ f ∈ S, f ∈ z.ring ∧ (f ≠ 0 → z f ≠ 0) := by
  obtain ⟨z, -, hz⟩ := exists_ring_le ⊤ (fun _ => trivial) (hS.union (hS.image (·⁻¹))) fun _ _ => trivial
  exact ⟨z, fun f hf => ⟨hz (.inl hf), fun h => z.value_ne_zero_iff.2 ⟨h, hz (.inl hf), hz (.inr ⟨f, hf, rfl⟩)⟩⟩⟩

instance instNonempty : Nonempty (Point F) := (exists_general Set.finite_empty).nonempty

theorem isIntegral_iff {S : Set F} (hS : S.Finite) :
    IsIntegral (Algebra.adjoin Qbar S) f ↔ ∀ z : Point F, S ⊆ z.ring → f ∈ z.ring := by
  refine ⟨fun h z hz => z.mem_of_isIntegral (Algebra.adjoin_le hz) h, fun h => of_not_not fun hf => ?_⟩
  let B := integralClosure (Algebra.adjoin Qbar S) F
  have : IsIntegrallyClosedIn B.toSubring F := inferInstanceAs (IsIntegrallyClosedIn B F)
  obtain ⟨V, le, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := B.toSubring) hf
  obtain ⟨z, hz, hS⟩ := exists_ring_le V (fun c => le ((B.restrictScalars Qbar).algebraMap_mem c)) hS
    fun a ha => le (B.algebraMap_mem ⟨a, Algebra.subset_adjoin ha⟩)
  exact hV (hz (h z hS))

theorem exists_finite_cover {ι : Type*} {S : Set F} (hS : S.Finite) {u : ι → Set F}
    (hu : ∀ i, (u i).Finite) (h : ∀ z : Point F, S ⊆ z.ring → ∃ i, u i ⊆ z.ring) :
    ∃ I : Finset ι, ∀ V : ValuationSubring F, (∀ c, algebraMap Qbar F c ∈ V) → S ⊆ V →
      ∃ i ∈ I, u i ⊆ V := by
  classical
  by_contra! H
  choose V h₁ h₂ h₃ using H
  let 𝒰 := Ultrafilter.of (Filter.atTop : Filter (Finset ι))
  let L : ValuationSubring F :=
    { carrier := {f | ∀ᶠ I in 𝒰, f ∈ V I}
      mul_mem' := fun ha hb => (Filter.Eventually.and ha hb).mono fun _ h => mul_mem h.1 h.2
      one_mem' := Filter.Eventually.of_forall fun _ => one_mem _
      add_mem' := fun ha hb => (Filter.Eventually.and ha hb).mono fun _ h => add_mem h.1 h.2
      zero_mem' := Filter.Eventually.of_forall fun _ => zero_mem _
      neg_mem' := fun ha => Filter.Eventually.mono ha fun _ h => neg_mem h
      mem_or_inv_mem' := fun f => Ultrafilter.eventually_or.1 (.of_forall fun I => (V I).mem_or_inv_mem f) }
  obtain ⟨z, le, hz⟩ := exists_ring_le L (fun c => Filter.Eventually.of_forall (h₁ · c)) hS
    fun f hf => Filter.Eventually.of_forall (h₂ · hf)
  obtain ⟨i, hi⟩ := h z hz
  have e₁ : ∀ᶠ I in 𝒰, ∀ f ∈ u i, f ∈ V I := (hu i).eventually_all.2 fun f hf => le (hi hf)
  obtain ⟨I, a, b⟩ := (e₁.and ((Filter.eventually_ge_atTop {i}).filter_mono (Ultrafilter.of_le _))).exists
  exact h₃ I i (by simpa using b) a

omit [Algebra Qbar F] [Algebra Qbar F'] in
private theorem mem_nonunits_comap {V : ValuationSubring F} {j : F' →+* F} {f : F'} :
    f ∈ (V.comap j).nonunits ↔ j f ∈ V.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem eq_of_le {z z' : Point F} (h : z.ring ≤ z'.ring) : z = z' :=
  Point.ext (h.antisymm fun _ hf => mem_of_sub_mem_nonunits (z.algebraMap_mem _)
    (ValuationSubring.nonunits_le_nonunits.2 h (z'.sub_value_mem hf)))

def comap (j : F' →ₐ[Qbar] F) : Point F' where
  ring := z.ring.comap j.toRingHom
  algebraMap_mem c := by simpa using z.algebraMap_mem c
  exists_value f hf := ⟨z (j f), mem_nonunits_comap.2 (by simpa using z.sub_value_mem hf)⟩

@[simp] theorem mem_comap (j : F' →ₐ[Qbar] F) {f : F'} : f ∈ (z.comap j).ring ↔ j f ∈ z.ring := Iff.rfl

@[simp] theorem value_comap (j : F' →ₐ[Qbar] F) (f : F') : z.comap j f = z (j f) := by
  by_cases hf : j f ∈ z.ring
  · exact ((z.comap j).value_eq_iff hf).2 (mem_nonunits_comap.2 (by simpa using z.sub_value_mem hf))
  · rw [z.value_of_notMem hf, (z.comap j).value_of_notMem hf]

theorem comap_surjective (j : F' →ₐ[Qbar] F) : Function.Surjective fun z : Point F => z.comap j := by
  intro x
  obtain ⟨z, hz⟩ := exists_of_ker_le (j.comp x.subalgebra.val) (x.eval _ le_rfl) fun b hb => by
    rw [show b = 0 by simpa using hb, map_zero]
  exact ⟨z, (eq_of_le fun f hf => (hz ⟨f, hf⟩).1).symm⟩

end Point

theorem exists_constants (σ : F ≃+* F) :
    ∃ τ : Qbar ≃ₐ[ℚ] Qbar, ∀ c, σ (algebraMap Qbar F c) = algebraMap Qbar F (τ c) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  have : Normal ℚ Qbar := IsAlgClosure.normal ℚ Qbar
  exact ⟨σ.toRatAlgEquiv.restrictNormal Qbar, fun c => (σ.toRatAlgEquiv.restrictNormal_commutes Qbar c).symm⟩

def constants : (F ≃+* F) →* Qbar ≃ₐ[ℚ] Qbar :=
  MonoidHom.mk' (fun σ => (exists_constants σ).choose) fun σ σ' => AlgEquiv.ext fun c =>
    (algebraMap Qbar F).injective (by
      rw [AlgEquiv.mul_apply, ← (exists_constants _).choose_spec, ← (exists_constants _).choose_spec,
        ← (exists_constants _).choose_spec]
      rfl)

theorem apply_algebraMap (σ : F ≃+* F) (c : Qbar) :
    σ (algebraMap Qbar F c) = algebraMap Qbar F (constants σ c) := (exists_constants σ).choose_spec c

theorem constants_eq_iff {σ : F ≃+* F} {τ : Qbar ≃ₐ[ℚ] Qbar} :
    constants σ = τ ↔ ∀ c, σ (algebraMap Qbar F c) = algebraMap Qbar F (τ c) := by
  simp only [apply_algebraMap, (algebraMap Qbar F).injective.eq_iff, AlgEquiv.ext_iff]

@[simp] theorem constants_algEquiv {X : IntermediateField Qbar F} (σ : F ≃ₐ[X] F) :
    constants σ.toRingEquiv = 1 :=
  constants_eq_iff.2 (σ.restrictScalars Qbar).commutes

namespace Point
variable (z : Point F)

def map (σ : F ≃+* F) : Point F where
  ring := z.ring.comap σ.symm.toRingHom
  algebraMap_mem c := by simpa [apply_algebraMap] using z.algebraMap_mem _
  exists_value f hf := ⟨constants σ (z (σ.symm f)),
    mem_nonunits_comap.2 (by simpa [← apply_algebraMap] using z.sub_value_mem hf)⟩

@[simp] theorem mem_map (σ : F ≃+* F) {f : F} : f ∈ (z.map σ).ring ↔ σ.symm f ∈ z.ring := Iff.rfl

theorem value_map (σ : F ≃+* F) (f : F) : z.map σ f = constants σ (z (σ.symm f)) := by
  by_cases hf : σ.symm f ∈ z.ring
  · exact ((z.map σ).value_eq_iff hf).2
      (mem_nonunits_comap.2 (by simpa [← apply_algebraMap] using z.sub_value_mem hf))
  · rw [z.value_of_notMem hf, (z.map σ).value_of_notMem hf, map_zero]

@[simp] theorem value_map_apply (σ : F ≃+* F) (f : F) : z.map σ (σ f) = constants σ (z f) := by
  rw [value_map, σ.symm_apply_apply]

@[simp] theorem map_one : z.map 1 = z := rfl

theorem map_map (σ σ' : F ≃+* F) : (z.map σ).map σ' = z.map (σ' * σ) := rfl

end Point
end MainClauses.AnabelianReciprocity.Forms.Transfer

import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.CohenMacaulayFlatness
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.DirectFactor
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Depth
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open Ideal IsLocalRing ArtinSoluble ArtinAllFields.CyclicPatchedModules.OneModule₂
variable {A B ι : Type} [CommRing A] [CommRing B] {b 𝔰 : Ideal A} {x y x' y' π : A} {p q : ℕ}

theorem sup_span_insert {s : Set A} : b ⊔ span (insert x s) = b ⊔ span {x} ⊔ span s := by rw [span_insert, sup_assoc]
theorem sup_le' (h : b ≤ 𝔰) (m : x ∈ 𝔰) : b ⊔ span {x} ≤ 𝔰 := sup_le h ((span_singleton_le_iff_mem _).2 m)

theorem sup_congr (h : x - y ∈ b) : b ⊔ span {x} = b ⊔ span {y} :=
  le_antisymm (sup_le' le_sup_left (OneModule₂.mem_sup.2 ⟨1, by by_mem h⟩)) (sup_le' le_sup_left (OneModule₂.mem_sup.2 ⟨1, by by_mem neg_mem h⟩))

theorem sup_unit {c : A} (u : IsUnit c) (h : x - y * c ∈ b) : b ⊔ span {x} = b ⊔ span {y} := by
  rw [sup_congr h, span_singleton_mul_right_unit u]

theorem mul_mem_of_sup (h : y ∈ b ⊔ span {x}) {z : A} (k : x * z ∈ b) : y * z ∈ b := by
  obtain ⟨w, h⟩ := OneModule₂.mem_sup.1 h
  by_mem add_mem (b.mul_mem_left z h) (b.mul_mem_left w k)

theorem ann_congr (h : Ann b x y) (e : b ⊔ span {x'} = b ⊔ span {x}) (e' : b ⊔ span {y'} = b ⊔ span {y}) : Ann b x' y' := fun z => by
  rw [e', ← h]
  exact ⟨mul_mem_of_sup (e.ge self_mem), mul_mem_of_sup (e.le self_mem)⟩

theorem pair_congr (h : Ann b x y ∧ Ann b y x) (e : b ⊔ span {x'} = b ⊔ span {x}) (e' : b ⊔ span {y'} = b ⊔ span {y}) :
    Ann b x' y' ∧ Ann b y' x' := ⟨ann_congr h.1 e e', ann_congr h.2 e' e⟩

theorem reg_col (h : Col b y 𝔰) (reg : Reg b π) : Reg 𝔰 π := fun z hz => (h z).1 (reg _ (by by_mem (h _).2 hz))

theorem reg_pow (h : Reg b x) : ∀ n : ℕ, Reg b (x ^ n)
  | 0 => fun _ k => by by_mem k
  | n + 1 => fun _ k => h _ (reg_pow h n _ (by by_mem k))

theorem ann_mod (h : Ann b x y) (reg : Reg (b ⊔ span {x}) π) : Ann (b ⊔ span {π}) x y := ann_mk (mem_sup_left (ann_mul h)) fun z hz => by
  obtain ⟨w, hw⟩ := OneModule₂.mem_sup.1 hz
  obtain ⟨v, hv⟩ := OneModule₂.mem_sup.1 (reg w (OneModule₂.mem_sup.2 ⟨z, by by_mem neg_mem hw⟩))
  obtain ⟨t, ht⟩ := ann_ex h (z := z - π * v) (by by_mem add_mem hw (b.mul_mem_left π hv))
  exact ⟨t, OneModule₂.mem_sup.2 ⟨v, by by_mem ht⟩⟩

theorem exists_law {u dL : ι → A} {a} (gen : ∀ i, u i ∈ b ⊔ span {u a}) (law : ∀ i γ, u i - u a * γ ∈ b → dL i - dL a * γ ∈ 𝔰) :
    ∃ V : Submodule A (A × A), (∀ i, (u i, dL i) ∈ V) ∧ (∀ s ∈ 𝔰, (0, s) ∈ V) ∧ ∀ v ∈ V, ∀ w ∈ V, ∀ γ, v.1 - w.1 * γ ∈ b → v.2 - w.2 * γ ∈ 𝔰 := by
  refine ⟨Submodule.prod b 𝔰 ⊔ A ∙ (u a, dL a), fun i => ?_, fun s h => Submodule.mem_sup_left ⟨b.zero_mem, h⟩, fun v hv w hw γ h => ?_⟩
  · obtain ⟨γ, h⟩ := OneModule₂.mem_sup.1 (gen i)
    exact Submodule.mem_sup.2 ⟨(_, _), ⟨h, law i γ h⟩, _, Submodule.mem_span_singleton.2 ⟨γ, rfl⟩, by simp [mul_comm]⟩
  obtain ⟨z, hz, _, k, e⟩ := Submodule.mem_sup.1 (sub_mem hv (Submodule.smul_mem _ γ hw))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 k
  simp [Prod.ext_iff, mul_comm γ] at e
  rw [← e.1] at h
  rw [← e.2]
  by_mem 𝔰.add_mem hz.2 (law a (1 - c) (by by_mem b.sub_mem h hz.1))

abbrev nu (q : ℕ) (x : A) : A := ∑ i ∈ Finset.range q, (1 + x) ^ i

variable [IsLocalRing A]

theorem nu_sub (hr : IsRoot p q x) (hp : (p : A) ∈ b) : nu q x - x ^ (q - 1) ∈ b := by
  have := Fact.mk hr.prime
  obtain ⟨e, rfl⟩ := hr.pow
  rw [← Ideal.Quotient.eq]
  simpa using geom_eq (p := p) (Quotient.eq_zero_iff_mem.2 hp) (1 + Ideal.Quotient.mk b x) (e + 1)

variable [IsNoetherianRing A]

theorem reg_swap (hπ : π ∈ maximalIdeal A) (reg : Reg b π) (h : Reg (b ⊔ span {π}) x) : Reg b x ∧ Reg (b ⊔ span {x}) π :=
  (OneModule₂.swap hπ reg (by simp) (ann_zero.2 h)).imp_left ann_zero.1

theorem nu_pair (hr : IsRoot p q x) (reg : Reg b (p : A)) (h : Ann (b ⊔ span {(p : A)}) x (x ^ (q - 1))) : Ann b x (nu q x) ∧ Ann b (nu q x) x := by
  have k := pair_congr ⟨h, ann_symm h⟩ rfl (sup_congr (nu_sub hr self_mem))
  have z : nu q x * x = 0 := by simpa [hr.order] using geom_sum_mul (1 + x) q
  exact ⟨(OneModule₂.swap hr.p_mem reg (by rw [mul_comm, z]; simp) k.1).1, (OneModule₂.swap hr.p_mem reg (by rw [z]; simp) k.2).1⟩

theorem pair_mul {t γ : A} (h : Ann b x y ∧ Ann b y x) (k : Ann (b ⊔ span {x}) t γ ∧ Ann (b ⊔ span {x}) γ t) (e : x - t * γ ∈ b) :
    Ann b t (γ * y) ∧ Ann b (γ * y) t := by
  have m : x ∈ b ⊔ span {t} := OneModule₂.mem_sup.2 ⟨γ, e⟩
  have m' : x ∈ b ⊔ span {γ} := OneModule₂.mem_sup.2 ⟨t, by by_mem e⟩
  have H : Ann b (γ * y) t := fun z => by rw [mul_comm γ, mul_assoc, h.2, k.2, sup_right_comm, sup_of_mem m]
  refine ⟨ann_mk (by by_mem ann_mul H) fun z hz => ?_, H⟩
  obtain ⟨w, hw⟩ := ann_ex h.1 (mul_mem_of_sup m hz)
  have : y * (t * w) ∈ b := by by_mem sub_mem hz (b.mul_mem_left t hw)
  rw [h.2, k.1, sup_right_comm, sup_of_mem m'] at this
  obtain ⟨v, hv⟩ := OneModule₂.mem_sup.1 this
  exact ⟨v, by by_mem add_mem hw (b.mul_mem_left y hv)⟩

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem dim_sup : ringKrullDim (A ⧸ b ⊔ span {x}) = ringKrullDim ((A ⧸ b) ⧸ span {Ideal.Quotient.mk b x}) := by
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup b _), map_span, Set.image_singleton]

theorem cm_half (h : Ann b x y ∧ Ann b y x) (cm : IsCM (A ⧸ b)) :
    IsCM (A ⧸ b ⊔ span {x}) ∧ (b ⊔ span {x} ≠ ⊤ → ringKrullDim (A ⧸ b) = ringKrullDim (A ⧸ b ⊔ span {x})) := by
  by_cases ne : b ⊔ span {x} = ⊤
  · exact ⟨by rw [ne]; infer_instance, (absurd ne ·)⟩
  have := loc_quot (ne_top_of_le_ne_top ne le_sup_left)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk b) Ideal.Quotient.mk_surjective
  have := loc_quot (span_singleton_ne_top (map_nonunit (Ideal.Quotient.mk b) x (le_maximalIdeal ne self_mem)))
  have k {x y} (h : Ann b x y) : Ann ⊥ (Ideal.Quotient.mk b x) (Ideal.Quotient.mk b y) := by
    rwa [← Ideal.map_bot (f := Ideal.Quotient.mk b), ann_sup, sup_bot_eq]
  have := CommonCurve.cm_pair (k h.1) (k h.2)
  refine ⟨OneModule₂.cm_quot.2 this.1, fun _ => ?_⟩
  rw [dim_sup]
  refine le_antisymm ?_ (ringKrullDim_quotient_le _)
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.2 this.2

variable [IsLocalRing B] {f : A →+* B} [l : IsLocalHom f]

omit l [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] in
theorem map_sup' : b.map f ⊔ span {f x} = (b ⊔ span {x}).map f := by rw [Ideal.map_sup, map_span, Set.image_singleton]

variable (fl : f.Flat)
include fl

omit l [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] in
theorem colon_map (h : ∀ z, x * z ∈ b → z ∈ 𝔰) {z} (k : f x * z ∈ b.map f) : z ∈ 𝔰.map f := by
  algebraize [f]
  exact FlatColon.mem h k

theorem mem_map_iff_of_faithfullyFlat : f x ∈ b.map f ↔ x ∈ b := by
  refine ⟨fun h => by_contra fun n => ?_, mem_map_of_mem f⟩
  exact map_maximalIdeal_le f (colon_map fl (x := x) (𝔰 := maximalIdeal A) (z := 1) (fun z h u => n ((b.mul_unit_mem_iff_mem u).1 h)) (by simpa)) isUnit_one

theorem map_eq_map_iff_of_faithfullyFlat : b.map f = 𝔰.map f ↔ b = 𝔰 := ⟨fun h => Ideal.ext fun x => by rw [← mem_map_iff_of_faithfullyFlat fl, h, mem_map_iff_of_faithfullyFlat fl], congrArg _⟩

theorem ann_map_iff : Ann (b.map f) (f x) (f y) ↔ Ann b x y := by
  refine ⟨fun h z => ?_, fun h => ann_mk (f.map_mul x y ▸ mem_map_of_mem f (ann_mul h)) fun z k => OneModule₂.mem_sup.1 ?_⟩
  · rw [← mem_map_iff_of_faithfullyFlat fl, f.map_mul, h, map_sup', mem_map_iff_of_faithfullyFlat fl]
  · rw [map_sup']; exact colon_map fl (fun z => (h z).1) k

theorem reg_map_iff : Reg (b.map f) (f x) ↔ Reg b x := by rw [← ann_zero, ← f.map_zero, ann_map_iff fl, ann_zero]

theorem exists_solution_of_sub_mul_mem_map {γ} (h : f x - f y * γ ∈ b.map f) :
    ∃ c, x - y * c ∈ b ∧ ∀ J : Ideal A, (∀ z, y * z ∈ b → z ∈ J) → γ - f c ∈ J.map f := by
  obtain ⟨c, k⟩ := OneModule₂.mem_sup.1 ((mem_map_iff_of_faithfullyFlat fl).1 (map_sup'.le (OneModule₂.mem_sup.2 ⟨γ, h⟩)))
  exact ⟨c, k, fun J hJ => colon_map fl hJ (mem_eq (sub_mem (mem_map_of_mem f k) h) (by simp; ring))⟩

theorem isCohenMacaulay_quotient_map_iff_of_faithfullyFlat [IsNoetherianRing B] [IsCM B] : IsCM (B ⧸ b.map f) ↔ IsCM (A ⧸ b) := by
  by_cases n : b = ⊤
  · rw [n, Ideal.map_top]; exact iff_of_true inferInstance inferInstance
  have ne : b.map f ≠ ⊤ := by rwa [← Ideal.map_top f, Ne, map_eq_map_iff_of_faithfullyFlat fl]
  have := loc_quot n
  have := loc_quot ne
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (b.map f)) Ideal.Quotient.mk_surjective
  exact ⟨fun h => ((cm_iff (Stalk.flat_quotient fl b) ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => (l.1 x (this.1 _ u)).map _⟩).1 h).1,
    fun h => cm_map fl h ne⟩

open TensorProduct in
omit fl l [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] in
theorem flat_descent [Algebra A B] [Module.FaithfullyFlat A B] {Λ : Type} [CommRing Λ] {g : Λ →+* A} (k : ((algebraMap A B).comp g).Flat) : g.Flat := by
  algebraize [g, (algebraMap A B).comp g]
  refine Module.Flat.iff_lTensor_injective'.2 fun I => ?_
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective A B (AlgebraTensorModule.lTensor A A I.subtype)).1 ?_
  have i := (Module.Flat.lTensor_preserves_injective_linearMap (M := B) I.subtype I.injective_subtype).comp
    (AlgebraTensorModule.cancelBaseChange Λ A A B I).injective
  exact .of_comp (f := AlgebraTensorModule.cancelBaseChange Λ A A B Λ)
    (congr(Function.Injective ⇑$(AlgebraTensorModule.lTensor_comp_cancelBaseChange Λ A A (M := B) I.subtype)).mp i)

theorem flat_quotientMap_comp_iff {Λ : Type} [CommRing Λ] (g : Λ →+* A ⧸ b) : ((quotientMap (b.map f) f le_comap_map).comp g).Flat ↔ g.Flat := by
  refine ⟨fun h => ?_, fun h => h.comp (Stalk.flat_quotient fl b)⟩
  algebraize [f]
  have : IsLocalHom (algebraMap A B) := l
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  have : Module.FaithfullyFlat (A ⧸ b) (B ⧸ b.map (algebraMap A B)) :=
    .of_linearEquiv _ _ (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B b).toLinearEquiv
  exact flat_descent (B := B ⧸ b.map (algebraMap A B)) h

end ArtinAllFields.CyclicPatchedModules.LocalRingTheory

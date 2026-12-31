import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical TensorProduct DirectSum
open Function
namespace ArtinAllFields.Ch
variable {R Γ Γ' Δ I J A B C M N P : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
open ArtinSoluble.Z.K hiding ExactAt cob

theorem LinOn.of_comb {S : Submodule R A} {f : A → M} (h : ∀ r : R, ∀ a ∈ S, ∀ b ∈ S, f (r • a + b) = r • f a + f b) : LinOn S f :=
  have z : f 0 = 0 := by simpa using h 1 0 (zero_mem _) 0 (zero_mem _)
  ⟨by simpa using h 1, fun r a m => by simpa [z] using h r a m 0 (zero_mem _)⟩

theorem LinOn.comb {S : Submodule R A} {f : A → M} (h : LinOn S f) (r : R) {a b} (ha : a ∈ S) (hb : b ∈ S) : f (r • a + b) = r • f a + f b := by
  rw [h.add _ (S.smul_mem r ha) _ hb, h.smul r a ha]

namespace Sys
variable {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {π π' : I → J} {g : ℕ} {c c' : List I → A → B}

section
variable {η θ : List I → A → M}
omit [Group Γ]

theorem IsCo.post (h : Φ.IsCo η) (f : M →ₗ[R] N) : Φ.IsCo fun s a => f (η s a) :=
  ⟨by simp [h.nil], fun s => .of_comb fun r a x b y => by simp [(h.lin s).comb r x y], fun s a x y => by simp [h.null s a x y],
    fun γ s a x y => by rw [h.inv γ s a x y]⟩

theorem IsCo.add (h : Φ.IsCo η) (k : Φ.IsCo θ) : Φ.IsCo fun s a => η s a + θ s a :=
  ⟨by simp [h.nil, k.nil], fun s => .of_comb fun r a x b y => by rw [(h.lin s).comb r x y, (k.lin s).comb r x y]; module,
    fun s a x y => by simp [h.null s a x y, k.null s a x y], fun γ s a x y => by rw [h.inv γ s a x y, k.inv γ s a x y]⟩

theorem IsCo.zero : Φ.IsCo fun _ _ => (0 : M) := Φ.isCo_of.post 0
theorem IsCo.neg (h : Φ.IsCo η) : Φ.IsCo fun s a => -η s a := h.post (-.id)
theorem IsCo.smul (h : Φ.IsCo η) (r : R) : Φ.IsCo fun s a => r • η s a := h.post (r • .id)
theorem IsCo.zsmul (h : Φ.IsCo η) (n : ℤ) : Φ.IsCo fun s a => n • η s a := h.post (n • .id)
theorem IsCo.sub (h : Φ.IsCo η) (k : Φ.IsCo θ) : Φ.IsCo fun s a => η s a - θ s a := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem IsCo.sum {ι : Type*} {T : Finset ι} {η : ι → List I → A → M} (h : ∀ i ∈ T, Φ.IsCo (η i)) : Φ.IsCo fun s a => ∑ i ∈ T, η i s a := by
  simpa only [Finset.sum_fn] using Finset.sum_induction η Φ.IsCo (fun _ _ => IsCo.add) .zero h

theorem IsCo.byLength {η : ℕ → List I → A → M} (h : ∀ n, Φ.IsCo (η n)) : Φ.IsCo fun s => η s.length s :=
  ⟨(h _).nil, fun s => (h _).lin s, fun s => (h _).null s, fun γ s => by simpa only [List.length_map] using (h s.length).inv γ s⟩

theorem IsCo.comp_desc (h : Φ.IsCo η) (f : M →ₗ[R] N) : f ∘ₗ Φ.desc η = Φ.desc fun s a => f (η s a) :=
  hom_ext fun s _ a m => by simp [h.desc_of m, (h.post f).desc_of m]

@[elab_as_elim] theorem Ch.ind' {p : Φ.Ch → Prop} (zero : p 0) (of : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, p (Φ.of s a))
    (add : ∀ x y, p x → p y → p (x + y)) (x : Φ.Ch) : p x :=
  Ch.ind (fun s a m => if e : s = [] then by simpa [e] else of s e a m) add x

theorem htpy_of_gen [DifferentialGrading M] {e : ℤ} {f f' : Φ.Ch →ₗ[R] M} (H : Φ.Ch →ₗ[R] M) (deg : ∀ s, ∀ a ∈ Φ.sub s, H (Φ.of s a) ∈ DifferentialGrading.X (s.length + e))
    (h : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f (Φ.of s a) - f' (Φ.of s a) = d (H (Φ.of s a)) + H (d (Φ.of s a))) : Htpy R e f f' :=
  ⟨H, fun n _ => mem_of_deg H fun s a m l => by convert deg s a m using 2; omega,
    Ch.ind' (by simp) h fun x y a b => by simp only [map_add]; rw [add_sub_add_comm, a, b]; abel⟩

end

theorem Valid.list_one (v : Φ.Valid) (s : List I) : s.map (Φ.act 1) = s := List.map_id'' v.act_one s

theorem Valid.list_mul (v : Φ.Valid) (γ δ) (s : List I) : (s.map (Φ.act δ)).map (Φ.act γ) = s.map (Φ.act (γ * δ)) := by simp [v.act_mul]

theorem Valid.list_inv (v : Φ.Valid) (γ) (s : List I) : (s.map (Φ.act γ)).map (Φ.act γ⁻¹) = s := by rw [v.list_mul, inv_mul_cancel, v.list_one]

theorem Valid.list_free (v : Φ.Valid) {γ δ} {s : List I} (ne : s ≠ []) (h : s.map (Φ.act γ) = s.map (Φ.act δ)) : γ = δ := by
  obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil s ne
  exact inv_mul_eq_one.1 (v.free _ i (by rw [v.act_mul, ← List.map_inj_left.1 h i m, ← v.act_mul, inv_mul_cancel, v.act_one]))

structure Comb (Φ : Sys R Γ I A) (s : List I) (γ : Γ) (r : R) (a b x : A) : Prop where
  left : a ∈ Φ.sub s
  right : b ∈ Φ.sub s
  eq : ∃ z ∈ Φ.sub s, z ∈ Φ.null s ∧ x = Φ.ρ γ (r • a + b + z)

omit [Group Γ] in
theorem Comb.of_le {s t γ r a b x} (h : Φ.Comb s γ r a b x) (k : Φ.sub s ≤ Φ.sub t ∧ Φ.null s ≤ Φ.null t) : Φ.Comb t γ r a b x :=
  ⟨k.1 h.1, k.1 h.2, h.3.imp fun _ u => ⟨k.1 u.1, k.2 u.2.1, u.2.2⟩⟩

theorem Comb.mono {s t γ r a b x} (h : Φ.Comb s γ r a b x) (v : Φ.Valid) (ne : t ≠ []) (k : t ⊆ s) : Φ.Comb t γ r a b x :=
  h.of_le ⟨v.sub_anti ne k, v.null_anti ne k⟩

theorem Comb.mem {s γ r a b x} (h : Φ.Comb s γ r a b x) (v : Φ.Valid) : x ∈ Φ.sub (s.map (Φ.act γ)) := by
  obtain ⟨ha, hb, z, m, -, rfl⟩ := h
  exact v.sub_act _ _ _ (add_mem (add_mem (Submodule.smul_mem _ _ ha) hb) m)

theorem IsCo.comb {η : List I → A → M} (k : Φ.IsCo η) (v : Φ.Valid) {s t γ r a b x} (h : Φ.Comb s γ r a b x) (le : t ⊆ s) :
    η (t.map (Φ.act γ)) x = r • η t a + η t b := by
  by_cases e : t = []; simp [e, k.nil]
  obtain ⟨ha, hb, z, m, n, rfl⟩ := h.mono v e le
  have u := add_mem (Submodule.smul_mem _ r ha) hb
  rw [k.inv _ _ _ (add_mem u m) (v.sub_act _ _ _ (add_mem u m)), (k.lin t).add _ u _ m, k.null t z m n, add_zero, (k.lin t).comb r ha hb]

theorem IsCo.of_comb (v : Φ.Valid) {η : List I → A → M} (nil : ∀ a, η [] a = 0)
    (h : ∀ s, s ≠ [] → ∀ γ r a b x, Φ.Comb s γ r a b x → η (s.map (Φ.act γ)) x = r • η s a + η s b) : Φ.IsCo η := by
  have k (s γ) (r : R) {a b z} (ha : a ∈ Φ.sub s) (hb : b ∈ Φ.sub s) (m : z ∈ Φ.sub s) (n : z ∈ Φ.null s) :
      η (s.map (Φ.act γ)) (Φ.ρ γ (r • a + b + z)) = r • η s a + η s b := by
    by_cases e : s = []; simp [e, nil]; exact h s e _ _ _ _ _ ⟨ha, hb, z, m, n, rfl⟩
  refine ⟨nil, fun s => .of_comb fun r a ha b hb => ?_, fun s a m n => ?_, fun γ s a m _ => ?_⟩
  · simpa [v.list_one, v.ρ_one] using k s 1 r ha hb (zero_mem _) (zero_mem _)
  · simpa [v.list_one, v.ρ_one] using k s 1 (-1) m m m n
  · simpa using k s γ 0 m m (zero_mem _) (zero_mem _)

theorem Valid.exists_frame (v : Φ.Valid) : ∃ fr : List I → Γ, ∀ γ s, s ≠ [] → fr (s.map (Φ.act γ)) = fr s * γ⁻¹ := by
  choose fr h using fun s : List I => Classical.epsilon_spec (p := fun t => ∃ γ, s.map (Φ.act γ) = t) ⟨_, 1, rfl⟩
  refine ⟨fr, fun γ s e => eq_mul_inv_of_mul_eq (v.list_free e ?_)⟩
  rw [← v.list_mul, h, h]
  congr 1; ext t
  simp only [v.list_mul]
  exact ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨δ, k⟩ => ⟨δ * γ⁻¹, by simpa using k⟩⟩

theorem Valid.exists_coord (v : Φ.Valid) : ∃ fr : I → Γ, ∀ γ i, fr (Φ.act γ i) = γ * fr i :=
  let ⟨fr, h⟩ := v.exists_frame; ⟨fun i => (fr [i])⁻¹, fun γ i => by simp [show fr [Φ.act γ i] = _ from h γ [i] (by simp)]⟩

theorem Valid.exists_coef (v : Φ.Valid) {u : List I} (ne : u ≠ []) : ∃ k : Φ.Ch →ₗ[R] A ⧸ Φ.null u,
    (∀ a ∈ Φ.sub u, k (Φ.of u a) = (Φ.null u).mkQ a) ∧ ∀ s a, (∀ γ, s.map (Φ.act γ) ≠ u) → k (Φ.of s a) = 0 := by
  let η (s : List I) (a : A) := if h : ∃ γ, s.map (Φ.act γ) = u then (Φ.null u).mkQ (Φ.ρ h.choose a) else 0
  have off {s} (h : ∀ γ, s.map (Φ.act γ) ≠ u) (a) : η s a = 0 := dif_neg (not_exists.2 h)
  have at' {s γ} (h : s.map (Φ.act γ) = u) (a) : η s a = (Φ.null u).mkQ (Φ.ρ γ a) := by
    have ex : ∃ γ, s.map (Φ.act γ) = u := ⟨γ, h⟩
    rw [← v.list_free (by rintro rfl; exact ne h.symm) (ex.choose_spec.trans h.symm)]; exact dif_pos ex
  have co : Φ.IsCo η := .of_comb v (off fun _ => ne.symm) fun s _ γ r a b x ⟨_, _, z, _, n, e⟩ => by
    by_cases! h : ∃ δ, s.map (Φ.act δ) = u
    · obtain ⟨δ, h⟩ := h
      rw [at' h, at' h, at' (γ := δ * γ⁻¹) (by rwa [← v.list_mul, v.list_inv]), e, ← v.ρ_mul]
      simpa [(v.lin _).1, (v.lin _).2, h] using v.null_act δ _ _ n
    · rw [off h, off h, off fun δ => by rw [v.list_mul]; apply h]; simp
  refine ⟨Φ.desc η, fun a m => by rw [co.desc_of m, at' (v.list_one u), v.ρ_one], fun s a h => ?_⟩
  by_cases m : a ∈ Φ.sub s
  · rw [co.desc_of m, off h]
  · rw [of_eq_zero (.inr (.inl m)), map_zero]

theorem Valid.null_of_sum (v : Φ.Valid) {ι : Type*} {T : Finset ι} {s : ι → List I} {a : ι → A} (h : ∑ j ∈ T, Φ.of (s j) (a j) = 0) {i} (mi : i ∈ T)
    (ne : s i ≠ []) (m : a i ∈ Φ.sub (s i)) (sep : ∀ j ∈ T, ∀ γ, (s j).map (Φ.act γ) = s i → j = i) : a i ∈ Φ.null (s i) := by
  obtain ⟨k, x, y⟩ := v.exists_coef ne
  have := congrArg k h
  rw [map_sum, Finset.sum_eq_single_of_mem i mi fun j mj n => y _ _ fun γ e => n (sep j mj γ e), x _ m] at this
  simpa using this

theorem Valid.null_of_eq_zero (v : Φ.Valid) {s a} (ne : s ≠ []) (m : a ∈ Φ.sub s) (h : Φ.of s a = 0) : a ∈ Φ.null s :=
  let ⟨k, x, _⟩ := v.exists_coef ne; by simpa [h] using (x a m).symm

theorem Valid.of_act (v : Φ.Valid) (γ) {s a} (m : a ∈ Φ.sub s) : Φ.of (s.map (Φ.act γ)) (Φ.ρ γ a) = Φ.of s a :=
  Φ.isCo_of.inv γ s a m (v.sub_act γ s a m)

theorem Valid.exists_reps (v : Φ.Valid) : ∃ T : Set (List I), [] ∉ T ∧ ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T :=
  let ⟨fr, h⟩ := v.exists_frame; ⟨{s | s ≠ [] ∧ fr s = 1}, by simp, fun s e => by simp [h _ s e, e, mul_inv_eq_one]⟩

private theorem sep (v : Φ.Valid) {T : Set (List I)} (ne : [] ∉ T) (h : ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) {s t : T} (γ)
    (e : s.1.map (Φ.act γ) = t) : s = t := by
  obtain rfl : γ = 1 := (h s (ne_of_mem_of_not_mem s.2 ne)).unique (by simp [e]) (by simp [v.list_one])
  exact Subtype.ext (by rwa [v.list_one] at e)

private theorem expand {T : Set (List I)} (E : (⨁ s : T, Φ.Stalk s) →ₗ[R] Φ.Ch)
    (h : ∀ (s : T) (a : Φ.sub s), E (.of _ s (Submodule.Quotient.mk a)) = Φ.of s a) (z) :
    ∃ a : ∀ s : T, Φ.sub s, E z = ∑ s ∈ z.support, Φ.of s.1 (a s) ∧ ∀ s, Submodule.Quotient.mk (a s) = z s := by
  choose a k using fun s => Submodule.Quotient.mk_surjective _ (z s)
  exact ⟨a, by simp only [← h, k, ← map_sum, DirectSum.sum_support_of], k⟩

theorem Valid.exists_equiv (v : Φ.Valid) (T : Set (List I)) (ne : [] ∉ T) (h : ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) :
    ∃ E : (⨁ s : T, Φ.Stalk s) ≃ₗ[R] Φ.Ch, ∀ (s : T) (a : Φ.sub s), E (.of _ s (Submodule.Quotient.mk a)) = Φ.of s a := by
  let E : (⨁ s : T, Φ.Stalk s) →ₗ[R] Φ.Ch := DirectSum.toModule R _ _ fun s => Submodule.liftQ _ (Φ.isCo_of.lin s).lm fun _ m => of_null m
  have k (s : T) (a : Φ.sub s) : E (.of _ s (Submodule.Quotient.mk a)) = Φ.of s a := by
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl
  refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero E).2 fun z e => DFinsupp.ext fun s => not_not.1 fun n => n ?_, fun x => ?_⟩, k⟩
  · obtain ⟨a, x, y⟩ := expand E k z
    exact (y s).symm.trans <| (Submodule.Quotient.mk_eq_zero _).2 <|
      v.null_of_sum (x.symm.trans e) (DFinsupp.mem_support_iff.2 n) (ne_of_mem_of_not_mem s.2 ne) (a s).2 fun _ _ => sep v ne h
  · refine Ch.ind' (p := (· ∈ LinearMap.range E)) (zero_mem _) (fun s e a m => ?_) (fun _ _ => add_mem) x
    obtain ⟨γ, t, -⟩ := h s e
    exact ⟨_, (k ⟨_, t⟩ ⟨_, v.sub_act γ s a m⟩).trans (v.of_act γ m)⟩

theorem Valid.projective (v : Φ.Valid) (h : ∀ s, s ≠ [] → Module.Projective R (Φ.Stalk s)) : Module.Projective R Φ.Ch := by
  obtain ⟨T, ne, k⟩ := v.exists_reps
  obtain ⟨E, -⟩ := v.exists_equiv T ne k
  have (s : T) := h s (ne_of_mem_of_not_mem s.2 ne)
  exact .of_equiv E

theorem IsMap.ker {Ψ : Sys R Γ I B} {f : A → B} (h : Φ.IsMap Ψ id id f) (v : Φ.Valid) (w : Ψ.Valid) :
    LinearMap.ker (Φ.map Ψ id f) = .span R {x | ∃ s, ∃ a ∈ Φ.sub s, f a ∈ Ψ.null s ∧ Φ.of s a = x} := by
  refine le_antisymm (fun x e => ?_) (Submodule.span_le.2 fun _ ⟨s, a, m, n, e⟩ => by simp [← e, h.map_of m, of_null n])
  obtain ⟨T, ne, k⟩ := v.exists_reps
  obtain ⟨E, u⟩ := v.exists_equiv T ne k
  obtain ⟨z, rfl⟩ := E.surjective x
  obtain ⟨a, x : E z = _, -⟩ := expand E.toLinearMap u z
  rw [show Φ.act = Ψ.act from funext₂ h.act] at k
  simp only [x, LinearMap.mem_ker, map_sum, fun s => h.map_of (a s).2, List.map_id] at e ⊢
  refine sum_mem fun s m => Submodule.subset_span ⟨s, _, (a s).2, ?_, rfl⟩
  have n := ne_of_mem_of_not_mem s.2 ne
  exact w.null_of_sum e m n (by simpa using h.sub _ n _ (a s).2) fun _ _ => sep w ne k

theorem Valid.isMap_deck (v : Φ.Valid) (ι : Δ →* Γ) (n : ι.range.Normal) (γ : Γ) : ∃ q, (Φ.res ι).IsMap (Φ.res ι) q (Φ.act γ) (Φ.ρ γ) := by
  choose q h using fun δ => MonoidHom.mem_range.1 (n.conj_mem (ι δ) ⟨δ, rfl⟩ γ)
  exact ⟨q, by simp [h, ← v.act_mul], fun _ _ => ⟨fun a _ b _ => (v.lin γ).1 a b, fun r a _ => (v.lin γ).2 r a⟩, by simp [h, ← v.ρ_mul],
    fun s _ => v.sub_act γ s, fun s _ a _ => v.null_act γ s a⟩

theorem Valid.deck_of (v : Φ.Valid) (ι : Δ →* Γ) (n : ι.range.Normal) (γ s a) :
    Φ.deck ι γ ((Φ.res ι).of s a) = (Φ.res ι).of (s.map (Φ.act γ)) (Φ.ρ γ a) := by
  by_cases m : a ∈ (Φ.res ι).sub s
  · exact (v.isMap_deck ι n γ).choose_spec.map_of m
  · rw [of_eq_zero (.inr (.inl m)), map_zero, of_eq_zero (.inr (.inl fun k => m ?_))]
    have := v.sub_act γ⁻¹ _ _ k
    rwa [v.list_inv, ← v.ρ_mul, inv_mul_cancel, v.ρ_one] at this

theorem Valid.exists_deck (v : Φ.Valid) (ι : Δ →* Γ) (q : Γ →* Γ') (inj : Injective ι) (ex : ι.range = q.ker) (su : Surjective q) :
    ∃ τ : Representation R Γ' (Φ.res ι).Ch, ∀ γ, τ (q γ) = Φ.deck ι γ ∧ IsHom 0 (τ (q γ)) ∧
      ∀ s a, τ (q γ) ((Φ.res ι).of s a) = (Φ.res ι).of (s.map (Φ.act γ)) (Φ.ρ γ a) := by
  have n : ι.range.Normal := ex ▸ inferInstance
  have k := v.deck_of ι n
  have w := v.res ι inj
  let σ : Representation R Γ (Φ.res ι).Ch := ⟨⟨Φ.deck ι, hom_ext fun s _ a _ => by rw [k, v.list_one, v.ρ_one]; rfl⟩,
    fun γ δ => hom_ext fun s _ a _ => by simp only [Module.End.mul_apply, k, v.list_mul, v.ρ_mul]⟩
  obtain ⟨τ, h⟩ : ∃ τ : Representation R Γ' (Φ.res ι).Ch, ∀ γ, τ (q γ) = σ γ := by
    refine ⟨(Units.coeHom _).comp (q.liftOfSurjective su ⟨σ.toHomUnits, ?_⟩), by simp⟩
    rw [← ex]; rintro _ ⟨δ, rfl⟩
    exact Units.ext (hom_ext fun s _ a m => (k _ s a).trans (w.of_act δ m))
  exact ⟨τ, fun γ => by rw [h]; exact ⟨rfl, (v.isMap_deck ι n γ).choose_spec.isHom w w, k γ⟩⟩

theorem Valid.exists_eqv (v : Φ.Valid) (τ : Representation R Γ M) (p : List I → A → M → Prop)
    (inv : ∀ γ s, ∀ a ∈ Φ.sub s, ∀ m, p s a m → p (s.map (Φ.act γ)) (Φ.ρ γ a) (τ γ m))
    (h : ∀ s, s ≠ [] → ∃ f, LinOn (Φ.sub s) f ∧ ∀ a ∈ Φ.sub s, p s a (f a)) :
    ∃ F : List I → A → M, (∀ a, F [] a = 0) ∧ (∀ s, LinOn (Φ.sub s) (F s)) ∧ (∀ γ s a, F (s.map (Φ.act γ)) (Φ.ρ γ a) = τ γ (F s a)) ∧
      ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, p s a (F s a) := by
  obtain ⟨fr, k⟩ := v.exists_frame
  choose! f lin h using h
  refine ⟨fun s a => if s = [] then 0 else τ (fr s)⁻¹ (f (s.map (Φ.act (fr s))) (Φ.ρ (fr s) a)), by simp,
    fun s => .of_comb fun r a ha b hb => ?_, fun γ s a => ?_, fun s e a m => ?_⟩
  · by_cases e : s = []; simp [e]
    simp [e, (v.lin _).1, (v.lin _).2, (lin (s.map (Φ.act (fr s))) (by simpa)).comb r (v.sub_act _ _ _ ha) (v.sub_act _ _ _ hb)]
  · by_cases e : s = []; simp [e]
    simp only [v.list_mul, ← v.ρ_mul]; simp [e, k _ s e]
  · have m := v.sub_act (fr s) s a m
    simpa only [v.list_inv, ← v.ρ_mul, inv_mul_cancel, v.ρ_one, if_neg e] using inv (fr s)⁻¹ _ _ m _ (h _ (by simpa) _ m)

theorem _root_.ArtinAllFields.Ch.LinOn.exists_of_rel {S Z : Submodule R A} (pr : Module.Projective R (S ⧸ Z.comap S.subtype)) (p : A → M → Prop)
    (lin : ∀ r : R, ∀ a ∈ S, ∀ b ∈ S, ∀ x y, p a x → p b y → p (r • a + b) (r • x + y)) (null : ∀ a ∈ S, a ∈ Z → p a 0)
    (ex : ∀ a ∈ S, ∃ x, p a x) : ∃ f, LinOn S f ∧ ∀ a ∈ S, p a (f a) ∧ (a ∈ Z → f a = 0) := by
  have z := null 0 (zero_mem _) (zero_mem _)
  let W : Submodule R (S × M) := ⟨⟨⟨{x | p x.1 x.2}, fun {x y} a b => by simpa using lin 1 _ x.1.2 _ y.1.2 _ _ a b⟩, z⟩,
    fun r x a => show p _ _ by simpa using lin r _ x.1.2 _ (zero_mem _) _ _ a z⟩
  obtain ⟨l, h⟩ := Module.projective_lifting_property ((Z.comap S.subtype).mkQ ∘ₗ .fst R S M ∘ₗ W.subtype) .id
    ((Submodule.mkQ_surjective _).forall.2 fun a => (ex _ a.2).elim fun x k => ⟨⟨(a, x), k⟩, rfl⟩)
  let f : S →ₗ[R] M := .snd R S M ∘ₗ W.subtype ∘ₗ l ∘ₗ Submodule.mkQ _
  refine ⟨fun a => if m : a ∈ S then f ⟨a, m⟩ else 0, .of_comb fun r a ha b hb => ?_, fun a m => ?_⟩
  · rw [dif_pos ha, dif_pos hb, dif_pos (add_mem (S.smul_mem r ha) hb), ← map_smul, ← map_add]; rfl
  simp only [dif_pos m]
  refine ⟨?_, fun n => by simp [f, (Submodule.Quotient.mk_eq_zero (Z.comap S.subtype) (x := ⟨a, m⟩)).2 n]⟩
  let x := l (Submodule.Quotient.mk ⟨a, m⟩)
  have k := (Submodule.Quotient.eq _).1 (LinearMap.congr_fun h (Submodule.Quotient.mk ⟨a, m⟩)).symm
  have u := sub_mem m x.1.1.2
  have := lin 1 _ u _ x.1.1.2 _ _ (null _ u k) x.2
  rwa [one_smul, one_smul, sub_add_cancel, zero_add] at this

end ArtinAllFields.Ch.Sys

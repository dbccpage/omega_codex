import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.CharacterProjector
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.Matching

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module Arithmetic
open GaussianFoundations.Ideles (Place)
open KatoIdentity (step localRep)
open scoped AdeleRing Pointwise InnerProductSpace CompactlySupported
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {E F H J : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra E F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v u : Place E} {w u' : Place F} {χ η : ι → ℂˣ}
  {c : Convenient v w} {θ : Gal(F/E)} {m : ℕ} {S : Splitting G θ m} {L : Subgroup (G.points 𝔸[E])} {L' : Subgroup (G.points 𝔸[F])} {b : below (algebraMap E F) u' = u}

set_option maxHeartbeats 800000 in
theorem exists_span (h : Lifts G c S L L') {Rel : _ → _ → Prop} (rel : ∀ μ (z : ι → (w.adicCompletion F)ˣ), Contracts C μ →
      (∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) → (∀ i, Valued.v (z i).1 = WithZero.exp (-μ i)) → Rel (G.place v (toral G (c.norm ∘ z))) (G.place w (toral G z)))
    {Λ} (le : Λ ≤ contracting C) (generic : ∀ μ ∈ Λ, ∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) {P} (mem : P ∈ polys Λ)
    {V : J → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)] (π' : _ →* H ≃ₗᵢ[ℂ] H) (π : ∀ i, _ →* V i ≃ₗᵢ[ℂ] V i) :
    ∃ Z, IsCompact Z ∧ ∀ N : ℕ, (proj π' h.ascent.S'.K * evalAt (shift G (.whole w) (π'.comp (G.place w))) (P ^ N * P) * proj π' h.ascent.S'.K,
        fun i => proj (π i) h.ascent.S.K * evalAt (shift G c.tame ((π i).comp (G.place v))) (P ^ N * P) * proj (π i) h.ascent.S.K) ∈
      Submodule.span ℂ {p | ∃ a ∈ (Z : Set _) ^ (N + 1), ∃ a', Rel a a' ∧
        p = (coset π' h.ascent.S'.K a', fun i => coset (π i) h.ascent.S.K a)} := by
  obtain ⟨Q, _, s, r, unit, average⟩ := exists_average G w
  obtain ⟨t, sub, f, e⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 mem
  let a (μ : ι → ℤ) := G.place v (toral G (c.tame.ϖ ^ μ ·))
  have first : P ∈ polys (Λ ∩ a ⁻¹' (a '' t)) := e ▸ sum_mem fun μ _ => Submodule.smul_mem _ _ (mono_mem ⟨sub μ.2, μ, μ.2, rfl⟩)
  have pow (N : ℕ) : P ^ N * P ∈ polys (Λ ∩ a ⁻¹' ((a '' t) ^ (N + 1))) := by
    induction N with
    | zero => rwa [pow_zero, one_mul, zero_add, pow_one]
    | succ N ih =>
      rw [pow_succ P]
      refine SetLike.le_def.1 (polys_mono ?_) (mul_mem_polys ih first)
      exact Set.add_subset_iff.2 fun μ p ν q => ⟨Λ.add_mem p.1 q.1, _, p.2, _, q.2, by simp [a, ← map_mul, Pi.mul_def, _root_.zpow_add]⟩
  refine ⟨insert 1 (Set.range fun q => G.place v (toral G (c.norm ∘ s q))) * a '' t, (((Set.finite_range _).insert 1).mul (t.finite_toSet.image a)).isCompact, fun N => ?_⟩
  specialize pow N
  generalize P ^ N * P = P' at pow
  induction pow using Submodule.span_induction with
  | zero => simp only [map_zero, mul_zero, zero_mul]; exact zero_mem _
  | add _ _ _ _ p q => simp only [map_add, mul_add, add_mul]; exact add_mem p q
  | smul c _ _ p => simp only [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c p
  | mem _ k =>
    obtain ⟨μ, ⟨p, q⟩, rfl⟩ := k
    simp only [evalAt_mono, average (.whole w) (.id _) (Subgroup.map_id _).symm (fun _ => id) h.tamed', average c.tame c.norm rfl (fun _ => c.norm_sub_one) h.tamed, c.absNorm_pow]
    suffices all : ∀ q, (coset π' h.ascent.S'.K (G.place w (toral G (s q * ((disc w).τ ^ μ ·)))),
        fun i => coset (π i) h.ascent.S.K (G.place v (toral G (c.norm ∘ s q * (c.tame.ϖ ^ μ ·))))) ∈ Submodule.span ℂ _ by
      refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (((w.asIdeal.absNorm : ℂ) ^ (Tame.whole w).d) ^ ∑ i, μ i)
        (Submodule.smul_mem _ r (Submodule.sum_mem _ (t := .univ) fun q _ => all q)))
      rw [← prod_mk_sum, Finset.sum_fn]; rfl
    intro k
    have := rel μ (s k * ((disc w).τ ^ μ ·)) (le p) (generic μ p) (by simp [unit, disc_τ, ← WithZero.exp_zsmul])
    refine Submodule.subset_span ⟨_, ?_, _, this, ?_⟩
    all_goals rw [show c.norm ∘ (s k * ((disc w).τ ^ μ ·)) = c.norm ∘ s k * (c.tame.ϖ ^ μ ·) from funext (by simp [Convenient.tame])]
    rw [pow_succ'] at q ⊢
    rw [map_mul, map_mul, mul_assoc]
    exact Set.mul_mem_mul (.inr ⟨k, rfl⟩) (Set.mul_subset_mul_left (Set.pow_subset_pow_left (Set.subset_mul_right _ (.inl rfl))) q)

variable (h : Lifts₂ G c S b L L')

def Lifts₂.Rel (a : G.points 𝔸[E]) (a' : G.points 𝔸[F]) : Prop :=
  ∀ y, Matched h.toLifts.ascent (spin G θ) (SameFlat G <| extend G E F ·) (a * G.place u y) (a' * G.place u' (G.mapPoints (localMap _ b) y))

def Lifts₂.pairs (Z : Set (G.points 𝔸[E])) : Submodule ℂ (Operator (G.measure F) × (Unit → Operator (G.measure E))) :=
  .span ℂ {p | ∃ a ∈ Z, ∃ a', h.Rel a a' ∧ p = (coset (automorphic G F) h.toLifts.ascent.S'.K a', fun _ => coset (automorphic G E) h.toLifts.ascent.S.K a)}

theorem Lifts₂.tamed : Tamed G u h.toLifts.ascent.S := ⟨real_place G, h.second.component, h.second.place⟩

theorem Lifts₂.tamed' : Tamed G u' h.toLifts.ascent.S' := ⟨fun x => S.toMulEquiv.map_eq_one_iff.2 (real_place G x), h.second'.component, h.second'.place⟩

theorem exists_word_length {A B Γ : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Ring B] [Algebra ℂ B] (V : Set A → Submodule ℂ B) (mono : Monotone V)
    (f : FreeAlgebra ℂ Γ →ₐ[ℂ] B) (h : ∀ y, ∃ Z, IsCompact Z ∧ ∀ Y, ∀ p ∈ V Y, p * f (.ι ℂ y) ∈ V (Y * Z)) (t) : ∃ Z, IsCompact Z ∧ ∀ Y, ∀ p ∈ V Y, p * f t ∈ V (Y * Z) := by
  induction t with
  | grade0 r => exact ⟨1, isCompact_singleton, fun Y p m => by simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r m⟩
  | grade1 y => exact h y
  | mul s t a b => obtain ⟨⟨Z, k, a⟩, W, l, b⟩ := And.intro a b; exact ⟨_, k.mul l, fun Y p m => by simpa [mul_assoc] using b _ _ (a Y p m)⟩
  | add s t a b =>
    obtain ⟨⟨Z, k, a⟩, W, l, b⟩ := And.intro a b
    exact ⟨_, k.union l, fun Y p m => by rw [map_add, mul_add, Set.mul_union]; exact add_mem (mono le_sup_left (a Y p m)) (mono le_sup_right (b Y p m))⟩

theorem exists_length {A A' B B' Γ : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group A'] [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B'] [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {I : Subgroup Γ} [KatoIdentity.Finitary (Γ ⧸ I) I] (k : IsCompact (I : Set Γ)) {j : Γ → A} (cont : Continuous j) (j' : Γ → A')
    (f : A → B) (f' : A' → B') (c : Γ → B) (c' : Γ → B') (e : ∀ a y, f a * c y = KatoIdentity.mean I (y : Γ ⧸ I) fun p => f (a * j p.out))
    (e' : ∀ a y, f' a * c' y = KatoIdentity.mean I (y : Γ ⧸ I) fun p => f' (a * j' p.out)) (Rel : A → A' → Prop) (rel : ∀ a a' y, Rel a a' → Rel (a * j y) (a' * j' y))
    (V : Set A → Submodule ℂ (B' × (Unit → B))) (eq : ∀ Y, V Y = .span ℂ {p | ∃ a ∈ Y, ∃ a', Rel a a' ∧ p = (f' a', fun _ => f a)}) (t) :
    ∃ Z, IsCompact Z ∧ ∀ Y, ∀ p ∈ V Y, ∀ k : ℕ, p * (FreeAlgebra.lift ℂ c' t, fun _ => FreeAlgebra.lift ℂ c t) ^ k ∈ V (Y * Z ^ k) := by
  refine (exists_word_length V (fun _ _ le => by rw [eq, eq]; exact Submodule.span_mono fun _ ⟨a, m, k⟩ => ⟨a, le m, k⟩)
    ((FreeAlgebra.lift ℂ c').prod ((Pi.constAlgHom ℂ Unit _).comp (FreeAlgebra.lift ℂ c))) (fun y => ?_) t).imp fun Z k => ⟨k.1, fun Y p m =>
    Nat.rec (by simpa) fun j ih => by rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]; exact k.2 _ _ ih⟩
  refine ⟨_, ((k.mul (isCompact_singleton (x := y))).mul k).image cont, fun Y => (eq Y).trans_le ((Submodule.span_le (p := (V _).comap (LinearMap.mulRight ℂ _))).2 ?_)⟩
  rintro _ ⟨a, m, a', h, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine Set.mem_of_eq_of_mem (s := SetLike.coe (V _)) ?_ (KatoIdentity.mean_mem (L := I) (p := (y : Γ ⧸ I)) (F := fun p => (f' (a' * j' p.out), fun _ => f (a * j p.out))) (V _) fun l r => ?_)
  · ext <;> simp [e, e', KatoIdentity.mean_apply, Prod.fst_sum, Prod.snd_sum]
  obtain ⟨i, o⟩ := QuotientGroup.mk_out_eq_mul I (l * y)
  exact (eq _).ge (Submodule.subset_span ⟨_, Set.mul_mem_mul m ⟨_, ⟨_, Set.mul_mem_mul r rfl, _, i.2, o.symm⟩, rfl⟩, _, rel _ _ _ h, rfl⟩)

variable (b) in
theorem exists_tame : ∃ ℓ : Tame u', ℓ.S = ⊥ ∧ ∀ μ, G.mapPoints (localMap _ b) (step G (bare u) μ) = step G ℓ μ := by
  have lt := Valued.toNormedField.norm_lt_one_iff.1 ((localMap_lt_one b).2 (Valued.toNormedField.norm_lt_one_iff.2 ((disc_τ u).trans_lt (by decide))))
  have e := (WithZero.exp_log (x := Valued.v (localMap _ b (disc u).τ)) (by simp)).symm
  rw [e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at lt
  obtain ⟨d, f⟩ := Int.exists_eq_neg_ofNat lt.le
  exact ⟨⟨⊥, by simp, Units.map (localMap _ b).toMonoidHom (disc u).τ, d, by omega, e.trans (congrArg _ f)⟩, rfl,
    fun μ => (Cusp.map_toral ..).trans (congrArg (toral G) (funext fun _ => map_zpow ..))⟩

theorem Lifts₂.exists_focus (η) : ∃ (ℓ : Tame u') (η' : ι → ℂˣ) (T : Operator (G.measure E)) (T' : Operator (G.measure F)), Focus G (bare u) (localRep G u) η T ∧
    Focus G ℓ (localRep G u') η' T' ∧ ∃ Z : Set (G.points 𝔸[E]), IsCompact Z ∧ ∀ Y, ∀ p ∈ h.pairs Y, ∀ k : ℕ, p * (T', fun _ : Unit => T) ^ k ∈ h.pairs (Y * Z ^ k) := by
  obtain ⟨ℓ, bot, same⟩ := exists_tame (G := G) b
  obtain ⟨t, focus⟩ := Steinberg.exists_focus G (step G (bare u)) ((modulus (bare u))⁻¹ * η)
  have p := focus (bare u) (localRep G u) (.id _) fun _ => rfl
  rw [mul_inv_cancel_left] at p
  refine ⟨ℓ, _, _, _, p, focus ℓ (localRep G u') (G.mapPoints (localMap _ b)) same, ?_⟩
  exact exists_length (KatoIdentity.isCompact_iwahori G (bare u)) (G.continuous_place u) (fun y => G.place u' (G.mapPoints (localMap _ b) y)) (coset (automorphic G E) h.toLifts.ascent.S.K)
    (coset (automorphic G F) h.toLifts.ascent.S'.K) _ _ (coset_mul_coset h.tamed (ℓ := bare u) rfl (automorphic G E) (β := .id _) Function.surjective_id _ fun _ => .rfl)
    (coset_mul_coset h.tamed' bot (automorphic G F) h.onto (iwahori G (bare u)) fun g => by rw [iwahori_eq G bot, iwahori_eq G rfl, Norms.map_mem_radical]) h.Rel
    (fun _ _ y r z => by simpa only [map_mul, mul_assoc] using r (y * z)) h.pairs (fun _ => rfl) t

end ArthurParameters.Change.Steinberg

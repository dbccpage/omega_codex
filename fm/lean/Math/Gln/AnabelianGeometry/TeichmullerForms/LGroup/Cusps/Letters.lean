import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Heisenberg

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

namespace Cusps
variable {Γ ι : Type} [Group Γ] {g n : ℕ}

def LiftsFreely (s : ι → Γ) (S : Set ι) : Prop :=
  ∀ (Q G : Type) [Group Q] [Finite Q] [Group G] (π : Q →* G) (q : Γ →* G) (w : ι → Q),
    (∀ i, π (w i) = q (s i)) → ∃ (R : Type) (_ : Group R) (_ : Finite R) (e : Q →* R) (f : Γ →* R),
      (∀ i ∈ S, f (s i) = e (w i)) ∧
      ∀ γ, ∃ δ, π δ = q γ ∧ ∀ x y, SemiconjBy (f γ) (e x) (e y) → SemiconjBy δ x y

variable (g n) in
abbrev letter : Fin g ⊕ Fin g ⊕ Fin n → SurfaceGroup g n := Sum.elim a (Sum.elim b c)

theorem liftsFreely_off_cusp (k : Fin n) : LiftsFreely (letter g n) {i | i ≠ .inr (.inr k)} := by
  intro Q G _ _ _ π q w hw
  obtain ⟨A, B, h⟩ : ∃ A B, ∀ z, AnabelianReciprocityLaw.surfaceWord (w <| .inl ·) (w <| .inr <| .inl ·)
      (update (w <| .inr <| .inr ·) k z) = A * z * B := by
    have (t : Fin n → Q) z : List.ofFn (update t k z) = (List.ofFn t).set k z :=
      List.ext_getElem (by simp) fun i _ _ => by simp [List.getElem_set, update_apply, Fin.ext_iff, eq_comm (a := i)]
    simp only [AnabelianReciprocityLaw.surfaceWord, this, List.prod_set, List.length_ofFn, k.2, ite_true, ← mul_assoc]
    exact ⟨_, _, fun _ => rfl⟩
  have hk : π A * q (c k) * π B = 1 := by
    have := congr(π $(h (w (.inr (.inr k)))))
    rw [update_eq_self k (w <| .inr <| .inr ·), map_surfaceWord] at this
    simpa [hw, ← map_surfaceWord q, relation] using this.symm
  let f := lift _ _ _ ((h (A⁻¹ * B⁻¹)).trans (by simp))
  have hf : π.comp f = q := by
    refine hom_ext (by simp [f, hw]) (by simp [f, hw]) fun i => ?_
    by_cases hi : i = k
    · simp [f, hi, ← eq_inv_of_mul_eq_one_left hk]
    · simp [f, hi, hw]
  exact ⟨Q, _, ‹_›, .id Q, f, by simp +contextual [f], fun γ => ⟨f γ, congr($hf γ), fun _ _ => id⟩⟩

theorem surfaceWord_head (u v : Fin (g + 1) → Γ) (w : Fin n → Γ) : AnabelianReciprocityLaw.surfaceWord u v w =
    u 0 * v 0 * (u 0)⁻¹ * (v 0)⁻¹ * AnabelianReciprocityLaw.surfaceWord (fun i : Fin g => u i.succ) (fun i => v i.succ) w := by
  simp [AnabelianReciprocityLaw.surfaceWord, mul_assoc]

theorem liftsFreely_off_handle : LiftsFreely (letter (g + 1) n) {i | i ≠ .inl 0 ∧ i ≠ .inr (.inl 0)} := by
  intro Q G _ _ _ π q w hw
  obtain ⟨C, _, _, z, v, hv, (h : _ = _)⟩ := Heisenberg.exists_heisenbergRelation π (w (.inl 0)) (w (.inr (.inl 0)))
    (AnabelianReciprocityLaw.surfaceWord (fun i : Fin g => w (.inl i.succ)) (fun i => w (.inr (.inl i.succ))) (w <| .inr <| .inr ·))⁻¹
    (by
      rw [map_inv, inv_eq_iff_mul_eq_one, mul_eq_one_comm]
      simpa [surfaceWord_head, map_surfaceWord, hw] using congrArg q relation)
  let f : SurfaceGroup (g + 1) n →* Q ≀ᵣ C :=
    lift (Fin.cons ⟨fun _ => w (.inl 0), z⟩ fun i => Push.constant (w (.inl i.succ)))
      (Fin.cons ⟨v, 1⟩ fun i => Push.constant (w (.inr (.inl i.succ)))) (Push.constant <| w <| .inr <| .inr ·)
      (by simp [surfaceWord_head, h, map_surfaceWord])
  have hf : ∀ γ s, π ((f γ).left s) = q γ := by
    refine mem_of_generators ((Push.liesOver π).comap (f.prod q)) (Fin.cases (fun s => ?_) fun i s => ?_)
      (Fin.cases (fun s => ?_) fun i s => ?_) fun i s => ?_
    all_goals simp [f, hv, hw]
  exact ⟨Q ≀ᵣ C, inferInstance, inferInstance, Push.constant, f, by simp [f, Fin.forall_fin_succ],
    fun γ => ⟨_, hf γ 1, fun _ _ e => Heisenberg.semiconjBy_constant.1 e 1⟩⟩

theorem exists_liftsFreely (hyp : 2 < 2 * g + n) (i j : Fin n) :
    ∃ S, LiftsFreely (letter g n) S ∧ .inr (.inr i) ∈ S ∧ .inr (.inr j) ∈ S := by
  obtain _ | g := g
  · obtain ⟨k, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
    exact ⟨_, liftsFreely_off_cusp k, by simp [hi.symm, hj.symm]⟩
  · exact ⟨_, liftsFreely_off_handle, by simp⟩

theorem exists_liftsFreely_pair (hyp : 2 < 2 * g + n) : ∃ S, LiftsFreely (letter g n) S ∧ S.Nontrivial := by
  match g, n, hyp with
  | g, n + 2, hyp =>
    obtain ⟨S, h, h₀, h₁⟩ := exists_liftsFreely hyp 0 1
    exact ⟨S, h, _, h₀, _, h₁, by simp⟩
  | g + 1, 1, _ => exact ⟨_, liftsFreely_off_cusp 0, .inl 0, by simp, .inr (.inl 0), by simp⟩
  | g + 2, 0, _ => exact ⟨_, liftsFreely_off_handle, .inl 1, by simp, .inr (.inl 1), by simp⟩

namespace LiftsFreely
variable {s : ι → Γ} {S : Set ι} (h : LiftsFreely s S) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
include h hi hj

theorem word_injective (hij : i ≠ j) : Injective (word (η (s i)) (η (s j))) := by
  classical
  refine fun x y hxy => eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_
  obtain ⟨R, _, _, e, f, hf, he⟩ := h Q Unit 1 1 (fun l => q (η (c (if l = j then 1 else 0)))) fun _ => rfl
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let e' : Q →ₜ* R := ⟨e, continuous_of_discreteTopology⟩
  have key z : Completion.lift f (word (η (s i)) (η (s j)) z) = e' (q z) := by
    conv_rhs => rw [← word_self z]
    simp only [map_word, Completion.lift_η, hf i hi, hf j hj, hij, ite_true, ite_false]
    rfl
  have : e (q x) = e (q y) := (key x).symm.trans (hxy ▸ key y)
  obtain ⟨δ, -, hδ⟩ := he 1
  simpa [SemiconjBy, mul_inv_eq_one] using hδ (q x * (q y)⁻¹) 1 (by simp [this])

omit hj in
theorem power_injective : Injective (power (η (s i))) := by
  refine (injective_iff_map_eq_one _).2 fun m hm => eq_of_finite_quotients fun Q _ _ _ _ q _ => ?_
  obtain ⟨R, _, _, e, f, hf, he⟩ := h Q Unit 1 1 (fun _ => q (η (.ofAdd 1))) fun _ => rfl
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have key : ∀ m, e (q m) = Completion.lift f (power (η (s i)) m) := by
    refine Completion.ext (fun k => ?_) ((continuous_of_discreteTopology (f := e)).comp q.continuous)
    rw [map_power, Completion.lift_η, hf i hi, power_η]
    exact MonoidHom.apply_mint _ (e.comp (q.1.comp η)) k
  obtain ⟨δ, -, hδ⟩ := he 1
  simpa [SemiconjBy] using hδ (q m) 1 (by simp [key, hm])

theorem malnormal_finite {G : Type} [Group G] [Finite G] (q : Γ →* G) :
    ∃ (R : Type) (_ : Group R) (_ : Finite R) (f : Γ →* R), ∀ γ (k l : ℕ), q (s i) ^ k ≠ 1 →
      SemiconjBy (f γ) (f (s i) ^ k) (f (s j) ^ l) → i = j ∧ q γ ∈ Subgroup.zpowers (q (s i)) := by
  classical
  let d : Multiplicative (ZMod (Nat.card G * Nat.card G)) := .ofAdd 1
  let w l (k : ℕ) : Multiplicative (ZMod (Nat.card G * Nat.card G)) ≀ᵣ G :=
    ⟨fun t => if i = l ∧ t ∈ Subgroup.zpowers (q (s l)) then d ^ k else 1, q (s l) ^ k⟩
  have hw l (k : ℕ) : w l 1 ^ k = w l k := by
    induction k with
    | zero => refine RegularWreathProduct.ext (funext fun t => ?_) ?_ <;> simp [w]
    | succ k ih =>
      rw [pow_succ, ih]
      refine RegularWreathProduct.ext (funext fun t => ?_) ?_ <;>
        simp +contextual [w, pow_succ, mul_mem_cancel_left]
  obtain ⟨R, _, _, e, f, hf, he⟩ := h _ G RegularWreathProduct.rightHom q (w · 1) (by simp [w])
  refine ⟨R, _, ‹_›, f, fun γ k l hk hγ => ?_⟩
  obtain ⟨δ, hq, hδ⟩ := he γ
  have := (hδ (w i 1 ^ k) (w j 1 ^ l) (by simpa [hf i hi, hf j hj] using hγ)).pow_right (Nat.card G)
  rw [← pow_mul, ← pow_mul, hw, hw] at this
  by_contra hn
  have hn : ¬ (i = j ∧ δ.right ∈ Subgroup.zpowers (q (s j))) := fun h => hn ⟨h.1, hq ▸ h.1 ▸ h.2⟩
  have : d ^ (k * Nat.card G) = 1 := by
    simpa [w, hn, pow_mul (q _)] using congr(($this.eq).left δ.right)
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at this
  exact hk (orderOf_dvd_iff_pow_eq_one.1
    ((orderOf_dvd_natCard _).trans (Nat.dvd_of_mul_dvd_mul_right Nat.card_pos this)))

theorem malnormal {x γ : Completion Γ} (hx : x ≠ 1) (hxi : x ∈ (Subgroup.zpowers (η (s i))).topologicalClosure)
    (hxj : γ * x * γ⁻¹ ∈ (Subgroup.zpowers (η (s j))).topologicalClosure) :
    i = j ∧ γ ∈ (Subgroup.zpowers (η (s i))).topologicalClosure := by
  have key {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      (q : Completion Γ →ₜ* G) (hq : q x ≠ 1) : i = j ∧ q γ ∈ Subgroup.zpowers (q (η (s i))) := by
    obtain ⟨R, _, _, f, hf⟩ := h.malnormal_finite hi hj (q.1.comp η)
    let _ : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    let r := q.prod (Completion.lift f)
    have hr y : r y = (q y, Completion.lift f y) := rfl
    have pow {u y} (hy : y ∈ (Subgroup.zpowers u).topologicalClosure) : ∃ k : ℕ, r u ^ k = r y :=
      mem_powers_iff_mem_zpowers.2 <| Subgroup.topologicalClosure_minimal _
        (t := (Subgroup.zpowers (r u)).comap r.1) (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers (r u)))
        ((isClosed_discrete (Subgroup.zpowers (r u) : Set (G × R))).preimage r.continuous) hy
    obtain ⟨k, hk⟩ := pow hxi
    obtain ⟨l, hl⟩ := pow hxj
    obtain ⟨δ, hδ : r (η δ) = r γ⟩ := denseRange_η.exists_mem_open
      ((isOpen_discrete {r γ}).preimage (map_continuous r)) ⟨γ, rfl⟩
    simp only [hr, Prod.pow_mk, Prod.mk.injEq, Completion.lift_η] at hk hl hδ
    rw [← hδ.1]
    exact hf δ k l (hk.1.trans_ne hq) (by simp [SemiconjBy, hk.2, hl.2, hδ.2])
  by_contra hn
  refine hx (eq_of_finite_quotients fun G _ _ _ _ q _ => ?_)
  rw [map_one]
  by_contra hq
  refine hn ⟨(key q hq).1, mem_of_finite_quotients (Subgroup.isClosed_topologicalClosure _)
    fun G' _ _ _ _ q' _ => ?_⟩
  obtain ⟨k, hk⟩ := (key (q.prod q') fun e => hq congr(($e).1)).2
  exact ⟨η (s i) ^ k, subset_closure ⟨k, rfl⟩, (map_zpow ..).trans congr(($hk).2)⟩

end LiftsFreely
end Cusps

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup

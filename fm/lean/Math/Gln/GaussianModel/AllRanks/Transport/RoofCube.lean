import Gln.GaussianModel.AllRanks.Transport.Roof

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Filter Function
open Variety (Consts)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

attribute [local irreducible] spread

variable {K F Γ ι 𝔟 : Type} [OpField K] [OpField F] [Consts K F] [AddCommMonoid Γ] [Finite ι] {L : Lin} [Tensor L] [Complete L] [Products L] {s : ℕ}

structure Near (Z : L.Sub Bool) (M : L.Sub ι) (ε : ℝ) : Prop where
  rank : rk Z ≤ 1 + ε
  onto : Carries (fun _ : Unit => Z) ⊤ ε
  carries : Carries (fun _ => Z) M ε

structure Cube {𝒢 : Space K F L s} (ℓ : Labels Γ 𝒢) (B : 𝔟 → Set Γ) (M : 𝔟 → L.Sub ι) (η : ℕ → ℝ) (𝒯 : Bool → Finset (Set Γ))
    (𝒟 : Finset (Finset (Term F (Γ × (Fin s → ℕ))) × ℕ)) (i n : ℕ) where
  Λ : Fin s → Bool → Op L
  T : Fin s → Bool → Finset ℕ
  ρ : Fin s → ℕ
  I : Submonoid (Op L)
  𝒳 : Fin s → (Fin s → Bool) → Set Γ → L.Sub Bool
  card : (I : Set (Op L)).encard ≤ n
  lies : I ≤ (lying (Op L) (Set.range odd \ 𝒢.S)).toSubmonoid
  comm : ∀ a ∈ I, ∀ b ∈ I, Commute a b
  mem : ∀ j b, IsUnit (Λ j b) ∧ Λ j b ∈ AddSubgroup.closure I
  later : ∀ j : Fin s, i ≤ j → Λ j = 1
  roots : ∀ j : Fin s, j < i → ρ j ≤ n ∧ Disjoint (T j true) (T j false) ∧ ∀ b, T j b ⊆ .Icc 1 n ∧ (∏ t ∈ T j b, (.X - t) : Polynomial ℤ).aeval (Λ j b) = 0
  subset : ∀ j : Fin s, j < i → ∀ k < j, ∀ b, T k b ⊆ .Icc 1 (ρ j)
  congr : ∀ j : Fin s, j < i → ∀ κ κ', (∀ k < j, κ k = κ' k) → 𝒳 j κ = 𝒳 j κ'
  stable : ∀ j : Fin s, j < i → ∀ k ≠ j, ∀ κ b a, ∀ B ∈ 𝒯 a, ∀ x ∈ 𝒳 j κ B, (fun c => Λ k b (x c)) ∈ 𝒳 j κ B
  near : ∀ j : Fin s, j < i → ∀ κ d, Near (𝒳 j κ (B d)) (M d) (η (ρ j))
  carries : ∀ j : Fin s, j < i → ∀ k < j, ∀ κ d, Carries (fun b => 𝒳 j (update κ k b) (B d)) (𝒳 k κ (B d)) (η (ρ j))
  smooth : ∀ j : Fin s, j < i → ∀ κ a, ∀ x ∈ 𝒟, ℓ.Smooth (fun b k => Λ k (update κ j b k)) (𝒳 j κ) (𝒯 a) x

namespace Cube
variable {𝒢 : Space K F L s} {ℓ : Labels Γ 𝒢} {B : 𝔟 → Set Γ} {M : 𝔟 → L.Sub ι} {η : ℕ → ℝ} {𝒯 : Bool → Finset (Set Γ)}
  {𝒟 𝒟' : Finset (Finset (Term F (Γ × (Fin s → ℕ))) × ℕ)} {i n R : ℕ} {A : Set Site} (C : Cube ℓ B M η 𝒯 𝒟' i n) {q : Op L}

def Θ (κ : Fin s → Bool) (j : Fin s) : Op L := C.Λ j (κ j)

theorem commute_Λ (h : ∀ r ∈ C.I, Commute q r) (j b) : Commute q (C.Λ j b) :=
  (AddSubgroup.closure_le (Subring.centralizer {q}).toAddSubgroup).2 (fun r m _ e => e ▸ h r m) (C.mem j b).2 q rfl

theorem lies_Λ (j b) : Lies (Set.range odd \ 𝒢.S) (C.Λ j b) := (AddSubgroup.closure_le (lying (Op L) _).toAddSubgroup).2 C.lies (C.mem j b).2

theorem commute (j b k c) : Commute (C.Λ j b) (C.Λ k c) := C.commute_Λ (fun r m => (C.commute_Λ (C.comm r m) ..).symm) ..

theorem mean (κ) : 𝒢.Mean (C.Θ κ) := ⟨fun _ => (C.mem ..).1, fun _ => C.lies_Λ .., fun _ _ => C.commute ..⟩

theorem succ {i : Fin s} (C : Cube ℓ B M η 𝒯 𝒟' i n) (sub : 𝒟 ⊆ 𝒟') (w : Twist L R) (off : w.I ≤ (lying (Op L) (Set.range odd \ A)).toSubmonoid) (hS : 𝒢.S ⊆ A)
    (hI : ∀ r ∈ C.I, Lies A r) (h𝒳 : ∀ j κ a, ∀ B ∈ 𝒯 a, On A (C.𝒳 j κ B)) (𝒴 : (Fin s → Op L) → Set Γ → L.Sub Bool)
    (near : ∀ κ d, Near (𝒴 (C.Θ κ) (B d)) (M d) (η n)) (car : ∀ k < i, ∀ κ d, Carries (fun b => 𝒴 (C.Θ (update κ k b)) (B d)) (C.𝒳 k κ (B d)) (η n))
    (stable : ∀ κ, ∀ r ∈ C.I, ∀ B, ∀ x ∈ 𝒴 (C.Θ κ) B, (fun b => r (x b)) ∈ 𝒴 (C.Θ κ) B)
    (smooth : ∀ κ a, ∀ x ∈ 𝒟, ℓ.Smooth (fun b => update (C.Θ κ) i (w.Λ b)) (𝒴 (C.Θ κ)) (𝒯 a) x) :
    Nonempty (Cube ℓ B M η 𝒯 𝒟 (i + 1) (n * (2 ^ R * 2 ^ R) + n + R)) := by
  have com a (m : a ∈ C.I) b (k : b ∈ w.I) : Commute a b := Space.commute_of_lies (hI a m) (off k)
  have cases {P : Fin s → Prop} (a : P i) (b : ∀ j < i, P j) (j : Fin s) (l : j < i.1 + 1) : P j := (Fin.le_def.2 (Nat.le_of_lt_succ l)).eq_or_lt.elim (· ▸ a) (b j)
  have eq (κ : Fin s → Bool) : (fun k => update C.Λ i w.Λ k (κ k)) = update (C.Θ κ) i (w.Λ (κ i)) := funext (apply_update (fun k (f : Bool → _) => f (κ k)) C.Λ i w.Λ)
  refine ⟨{
    Λ := update C.Λ i w.Λ, T := update C.T i w.T, ρ := update C.ρ i n, I := C.I ⊔ w.I, 𝒳 := update C.𝒳 i (𝒴 ∘ C.Θ)
    card := (encard_sup_le com C.card w.card_I).trans (Nat.cast_le.2 (by omega))
    lies := sup_le C.lies fun _ m => Lies.mono (off m) (Set.sdiff_subset_sdiff_right hS)
    comm := commute_sup com C.comm w.comm
    mem := fun j b => ?_
    later := fun j l => (update_of_ne (by rintro rfl; omega) ..).trans (C.later j (by omega))
    roots := cases ?_ fun j l => ?_
    subset := cases (fun k l b => by simpa [l.ne] using ((C.roots k l).2.2 b).1) fun j l k m => by simpa only [update_of_ne l.ne, update_of_ne (m.trans l).ne] using C.subset j l k m
    congr := cases (fun κ κ' e => ?_) fun j l => by simpa [l.ne] using C.congr j l
    stable := cases (fun k ne κ b a B _ => ?_) fun j l k ne κ b a B m => ?_
    near := cases (by simpa) fun j l => by simpa [l.ne] using C.near j l
    carries := cases (fun k l => by simpa [l.ne] using car k l) fun j l k m => by simpa [l.ne, (m.trans l).ne] using C.carries j l k m
    smooth := cases (fun κ => ?_) fun j l κ a x m => (C.smooth j l κ a x (sub m)).mono fun g h B p B' p' => ?_ }⟩
  · obtain rfl | ne := eq_or_ne j i
    · rw [update_self]; exact ⟨w.isUnit b, AddSubgroup.closure_mono (le_sup_right (a := C.I) (b := w.I)) (w.mem b)⟩
    · rw [update_of_ne ne]; exact (C.mem j b).imp_right (AddSubgroup.closure_mono (le_sup_left (a := C.I) (b := w.I)) ·)
  · simp only [update_self]; exact ⟨by omega, w.disjoint, fun b => ⟨(w.subset b).trans (Finset.Icc_subset_Icc_right (by omega)), w.root b⟩⟩
  · have ⟨a, b, c⟩ := C.roots j l
    simp only [update_of_ne l.ne]; exact ⟨by omega, b, fun b => (c b).imp_left (·.trans (Finset.Icc_subset_Icc_right (by omega)))⟩
  · rw [update_self]
    exact congrArg 𝒴 (funext fun k => (lt_or_ge k i).elim (fun l => congrArg (C.Λ k) (e k l)) fun l => by simp [Θ, C.later k l])
  · rw [update_self, update_of_ne ne]
    exact fun x m => (AddSubgroup.closure_le ((𝒴 (C.Θ κ) B).group.comap (.mk' (fun (r : Op L) c => r (x c)) fun _ _ => rfl))).2 (fun r k => stable κ r k B x m) (C.mem k b).2
  · rw [update_of_ne l.ne]
    obtain rfl | ne' := eq_or_ne k i
    · rw [update_self]; exact fun x => Op.apply_mem (On.indep (h𝒳 j κ a B m) (Op.lies_iff.1 (w.mem_of_le off b)) Set.disjoint_sdiff_right)
    · rw [update_of_ne ne']; exact C.stable j l k ne κ b a B m
  · rw [update_self, show (fun b k => update C.Λ i w.Λ k (update κ i b k)) = fun b => update (C.Θ κ) i (w.Λ b) from
      funext₂ fun b k => by by_cases e : k = i <;> simp [e, Θ]]
    exact smooth κ
  · simp only [eq, update_of_ne l.ne, update_of_ne l.ne']
    refine le_trans (excess_mono₃ (spread_le_iff.2 fun t m y k => ?_) le_rfl) (h B p B' p')
    convert mem_spread (ρ := fun t b => ℓ.act (C.Θ (update κ j b)) (g • t)) m (Op.apply_mem (On.indep (h𝒳 j κ a B p)
      (Op.lies_iff.1 (pow_mem (w.mem_of_le off (κ i)) (t.l.2 i))) Set.disjoint_sdiff_right) k) using 2
    · rfl
    rw [Labels.act, Space.op, power_update (Θ := C.Θ _) (x := w.Λ (κ i)) (congrFun (C.later i le_rfl) _) fun _ =>
      (C.commute_Λ (fun r m => (Space.commute_of_lies (hI r m) (w.mem_of_le off _)).symm) ..).symm]
    rfl

end Cube

theorem exists_range_eq {α : Type} {I : Set α} {n : ℕ} (h : I.encard ≤ n) (ne : I.Nonempty) : ∃ q : Fin n → α, Set.range q = I := by
  obtain ⟨f, l⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 h
  have := f.to_subtype; have := ne.to_subtype
  exact ⟨Subtype.val ∘ invFun (Fin.castLE l ∘ Finite.equivFin I),
    ((invFun_surjective ((Fin.castLE_injective l).comp (Equiv.injective _))).range_comp _).trans Subtype.range_val⟩

theorem Space.rim_gr_eq_zero_of_commute (𝒢 : Space K F L s) {Θ q V d} (h : ∀ t, Commute q (𝒢.op Θ t)) : 𝒢.enlargement₂ V d (fun _ => Θ) (gr q) = 0 :=
  excess_eq_zero₂.2 (spread_le_iff.2 fun t _ x m => mem_gr.2 (mem_gr.1 m ▸ congr($((h t).eq) (x true))))

theorem Labels.Smooth.eventually_enlargement_le {𝒢 : Space K F L s} {ℓ : Labels Γ 𝒢} {V : Set F} {fV : V.Finite} {Θ 𝒳 𝒯 d m B} (h : ℓ.Smooth Θ 𝒳 𝒯 (narrow Γ s fV d, m)) (mem : B ∈ 𝒯) :
    ∀ᶠ g in away V, 𝒢.enlargement₂ (g • V) d Θ (𝒳 B) ≤ 4 * 𝒯.card / (m + 1) := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g off => le_trans (excess_mono₃ (spread_le_iff.2 ?_) le_rfl) (h g (fun t m => Term.lies_iff.2 (off _ ((mem_narrow (f := fV)).1 m).2.1)) _ mem _ mem)⟩
  rintro ⟨_, w⟩ ⟨⟨f, m, rfl⟩, deg⟩ x p
  simpa [Labels.act] using mem_spread (ρ := fun t b => ℓ.act (Θ b) (g • t)) (f := ⟨f, 0, w⟩)
    (S := {t | t ∈ narrow Γ s fV d ∧ ∀ l ∈ B, t.l.1 + l ∈ B}) ⟨mem_narrow.2 ⟨rfl, m, deg⟩, by simp⟩ p

variable {E : Type} [AddCommGroup E] [Module ℚ E] {dim : ℕ} (X : Variety K E dim) {D : Val E → ℝ}

theorem exists_cube [Finite 𝔟] {k : ℝ} (hard : RamanujanBound.HardWith L k) {𝒢 : Space K X.F L s} (gen : 𝒢.Generated (X.sections 0)) (pos : 0 ≤ D) (ℓ : Labels Γ 𝒢)
    {Box : Set Γ} (zero : 0 ∈ Box) (fin : (ℓ.γ '' Box).Finite) {B : 𝔟 → Set Γ} (hB : ∀ d, 0 ∈ B d ∧ B d ⊆ Box) {M : 𝔟 → L.Sub ι} (oM : ∀ d, On 𝒢.S (M d))
    (fol : ∀ b, ∀ δ > 0, ∀ᶠ V in X.sections 0, ∀ d, exc (spread (fun t _ => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (pol V s d) (M b)) (M b) ≤ δ)
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) {𝒯₀ : Finset (Set Γ)} (box : ∀ d, B d ∈ 𝒯₀) (i : ℕ) (l : i ≤ s) :
    ∃ n, ∀ᶠ N in X.sections D, ∀ 𝒯 𝒟 d, (∀ x ∈ 𝒟, 1 ∈ Prod.fst x) → Within Box (cost 𝒟) N d → Nonempty (Cube ℓ B M η (cond · 𝒯 𝒯₀) 𝒟 i n) := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ _ _ _ _ _ => ⟨1, fun _ _ => ∅, 0, ⊥, ⊥, by simp, bot_le, by simp, fun _ _ => ⟨isUnit_one, AddSubgroup.subset_closure rfl⟩,
      fun _ _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩⟩
  | succ i ih =>
  classical
  obtain ⟨n, ih⟩ := ih (by omega)
  lift i to Fin s using l
  have := fin.fintype
  obtain ⟨ε, hε, e⟩ : ∃ ε > (0 : ℝ), (1 + 2 * Fintype.card (ℓ.γ '' Box × Fin n)) * ε = η n := ⟨_, div_pos (hη n) (by positivity), mul_div_cancel₀ _ (by positivity)⟩
  have le : ε ≤ η n := e ▸ le_mul_of_one_le_left hε.le (le_add_of_nonneg_right (by positivity))
  let J := (Fin s → Bool) × (𝔟 ⊕ ({k // k < i} × 𝔟 ⊕ ℓ.γ '' Box × Fin n))
  have : ∀ j : J, Finite (j.2.elim (fun _ => ι) fun _ => Bool) := by rintro ⟨_, _ | _⟩; exacts [‹Finite ι›, Finite.of_fintype Bool]
  obtain ⟨δ, hδ, step⟩ := exists_steps X hard gen i (fun j : J => j.2.elim (fun _ => ι) fun _ => Bool) pos hε
  obtain ⟨m, hm⟩ := exists_nat_ge (4 * 𝒯₀.card / δ)
  obtain ⟨𝒩, h𝒩, 𝒮, h𝒮, widen⟩ := exists_narrow (Box := Box) (s := s) X ih (m + 1)
  obtain ⟨R, step⟩ := step _ (inter_mem h𝒩 (eventually_part X (eventually_all.2 fun b => fol b δ hδ)))
  use n * (2 ^ R * 2 ^ R) + n + R
  filter_upwards [step, h𝒮, eventually_finite X] with N ⟨V, ⟨hV, fol⟩, oV, fV, step⟩ hN fN 𝒯 𝒟 d one wide
  obtain ⟨N', ih, d', U, big, wide'⟩ := widen V hV N hN fV d d _ wide
  have o : 1 ∈ narrow Γ s fV d := mem_narrow.2 ⟨rfl, oV, by simp⟩
  obtain ⟨C⟩ := ih 𝒯 (insert (narrow Γ s fV d, m) 𝒟) d' (Finset.forall_mem_insert .. |>.2 ⟨o, one⟩) ⟨U, le_trans (by
    by_cases h : (narrow Γ s fV d, m) ∈ 𝒟
    · rw [Finset.insert_eq_of_mem h]; exact le_mul_of_one_le_left' (one_le_pow_of_one_le' (one_le_shape o) _)
    · exact (Finset.prod_insert h).le) big, wide'⟩
  obtain ⟨q, range⟩ := exists_range_eq C.card ⟨1, C.I.one_mem⟩
  have mem k : q k ∈ C.I := range.subset ⟨k, rfl⟩
  obtain ⟨A, cA, hS, hI, h𝒳⟩ : ∃ A : Set Site, A.Countable ∧ 𝒢.S ⊆ A ∧ (∀ r ∈ (C.I : Set (Op L)), Lies A r) ∧ ∀ j κ a, ∀ B ∈ cond a 𝒯 𝒯₀, On A (C.𝒳 j κ B) :=
    Site.exists_large <| (Site.eventually_subset 𝒢.ambient.countable).and <| by
      simp only [← range, Set.forall_mem_range, Op.lies_iff, eventually_and, eventually_all, eventually_all_finset, eventually_on, implies_true, and_self]
  obtain ⟨w, Y, off, car, near⟩ := step d (fun | (κ, .inr (.inl p)) => fun b => C.Θ (update κ p.1 b) | (κ, .inl _) | (κ, .inr (.inr _)) => fun _ => C.Θ κ)
    (fun | (_, .inl d) => M d | (κ, .inr (.inl p)) => C.𝒳 p.1 κ (B p.2) | (_, .inr (.inr p)) => gr (p.1 * q p.2)) A cA
    (by rintro ⟨_, _ | _ | _⟩ _ <;> exact C.mean _) <| by
      rintro ⟨κ, b | ⟨k, b⟩ | ⟨⟨_, l, _, rfl⟩, k⟩⟩
      · refine .of_forall fun g => le_of_eq_of_le (congrArg (exc · (M b)) ?_) (fol g _ le_rfl b d)
        exact Space.spread_units (ι := ι) (A := Set.range odd \ 𝒢.S) (v := fun t => power (C.Θ κ) t.l) (On.mono (oM b) fun _ m n => n.2 m)
          (fun _ => power_mem (IsUnit.submonoid _) (C.mean κ).isUnit) (fun _ => power_mem (lying (Op L) _).toSubmonoid (C.mean κ).lies) fun _ _ => (mul_assoc ..).symm
      · exact ((C.smooth k k.2 κ false _ (Finset.mem_insert_self ..)).eventually_enlargement_le (box b)).mono fun _ h => h.trans ((div_le_comm₀ hδ (by positivity)).1 (hm.trans (by simp)))
      · exact .of_forall fun _ => (𝒢.rim_gr_eq_zero_of_commute fun t => (ℓ.commute_op (C.mean κ) l t).mul_left
          (𝒢.commute_op (C.lies (mem k)) (fun _ => C.commute_Λ (C.comm _ (mem k)) ..) t)).trans_le hδ.le
  have (Θ : Fin s → Op L) : ∃ 𝒴 : Set Γ → L.Sub Bool, ∀ κ, C.Θ κ = Θ → (∀ B, 0 ∈ B → Y Θ ≤ 𝒴 B) ∧ (∀ B ⊆ Box, rk (𝒴 B) ≤ 1 + η n) ∧
      (∀ r ∈ C.I, ∀ B, ∀ x ∈ 𝒴 B, (fun b => r (x b)) ∈ 𝒴 B) ∧ ∀ a, ∀ x ∈ 𝒟, ℓ.Smooth (fun b => update Θ i (w.Λ b)) 𝒴 (cond a 𝒯 𝒯₀) x := by
    obtain ⟨κ, rfl⟩ | no := em (∃ κ, C.Θ κ = Θ)
    swap; exact ⟨⊥, fun κ e => (no ⟨κ, e⟩).elim⟩
    have all {P : Op L → Prop} {b} (p : P (w.Λ b)) (q : ∀ j, P (C.Θ κ j)) : ∀ j, P (update (C.Θ κ) i (w.Λ b) j) :=
      (forall_update_iff _ fun _ => P).2 ⟨p, fun j _ => q j⟩
    have com r (m : r ∈ C.I) b := Space.commute_of_lies (hI r m) (w.mem_of_le off b)
    have com' b j : Commute (w.Λ b) (C.Θ κ j) := C.commute_Λ (fun r m => (com r m b).symm) ..
    rw [← e]
    refine (ℓ.exists_invariant_roof (q := fun p : ℓ.γ '' Box × Fin n => p.1 * q p.2) (Y := Y (C.Θ κ)) (fun b => ⟨all (w.isUnit b) (C.mean κ).isUnit,
      all (Lies.mono (w.mem_of_le off b) (Set.sdiff_subset_sdiff_right hS)) (C.mean κ).lies,
      all (P := fun x => ∀ j, Commute x (update (C.Θ κ) i (w.Λ b) j)) (all (.refl _) (com' b)) fun j => all (com' b j).symm ((C.mean κ).comm j)⟩) (cond · 𝒯 𝒯₀) one wide fN zero C.lies
      (fun r m b => all (com r m b) fun _ => C.commute_Λ (C.comm r m) ..) (fun l m r k => (range.superset k).elim fun k e => ⟨(⟨_, l, m, rfl⟩, k), by rw [← e]⟩)
      (fun p => car (κ, .inr (.inr p))) ?_).imp fun _ h _ _ => h
    simp only [Space.op, power_update (show C.Θ κ i = 1 by simp [Cube.Θ, C.later i le_rfl]) fun j => (com' _ j).symm, ← mul_assoc] at near ⊢
    exact near (κ, .inr (.inr (⟨_, 0, zero, rfl⟩, (range.superset C.I.one_mem).choose))) true
  choose 𝒴 h using this
  replace h κ := h _ κ rfl
  have sub κ d := (h κ).1 _ (hB d).1
  exact C.succ (Finset.subset_insert ..) w off hS hI h𝒳 𝒴 (fun κ d => ⟨(h κ).2.1 _ (hB d).2,
      map_gr (L := L) _ ▸ ((car (κ, .inr (.inr (⟨_, 0, zero, rfl⟩, (range.superset C.I.one_mem).choose)))).map fun _ : Unit => true).mono (fun _ => sub κ d) le,
      (car (κ, .inl d)).mono (fun _ => sub κ d) le⟩)
    (fun k l κ d => (car (κ, .inr (.inl (⟨k, l⟩, d)))).mono (fun _ => sub _ d) le) (fun κ => (h κ).2.2.1) fun κ => (h κ).2.2.2

end Grand.Transport

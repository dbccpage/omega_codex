import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SatakeFamilyIdentities
variable {F : Type} [Field F] [NumberField F]

theorem inf_places : Infinite (Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)

theorem card_pairs (op : ℂ → ℂ → ℂ) (a b : Multiset ℂ) :
    Multiset.card (pairs op a b) = Multiset.card a * Multiset.card b := by
  induction a using Multiset.induction_on with
  | empty => simp [pairs]
  | cons x s ih =>
    have : pairs op (x ::ₘ s) b = b.map (op x) + pairs op s b := by simp [pairs]
    rw [this, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]
    ring

theorem mem_pairs {op : ℂ → ℂ → ℂ} {a b : Multiset ℂ} {z : ℂ} (h : z ∈ pairs op a b) :
    ∃ x ∈ a, ∃ y ∈ b, op x y = z := by
  simpa [pairs] using h

theorem pairs_mul_comm (a b : Multiset ℂ) : pairs (· * ·) a b = pairs (· * ·) b a := by
  unfold pairs
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem pairs_add_left (op : ℂ → ℂ → ℂ) (a a' b : Multiset ℂ) :
    pairs op (a + a') b = pairs op a b + pairs op a' b := by
  simp [pairs]

theorem pairs_add_right (op : ℂ → ℂ → ℂ) (a b b' : Multiset ℂ) :
    pairs op a (b + b') = pairs op a b + pairs op a b' := by
  simp [pairs, Multiset.bind_add]

theorem pairs_map_mul (x : ℂ) (b c : Multiset ℂ) :
    pairs (· * ·) (b.map (x * ·)) c = (pairs (· * ·) b c).map (x * ·) := by
  simp only [pairs, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_assoc]

theorem pairs_mul_assoc (a b c : Multiset ℂ) :
    pairs (· * ·) (pairs (· * ·) a b) c = pairs (· * ·) a (pairs (· * ·) b c) := by
  induction a using Multiset.induction_on with
  | empty => simp [pairs]
  | cons x s ih =>
    have h1 : ∀ t : Multiset ℂ, pairs (· * ·) (x ::ₘ s) t = t.map (x * ·) + pairs (· * ·) s t := by
      intro t; simp [pairs]
    rw [h1, h1, pairs_add_left, ih, pairs_map_mul]

theorem pairs_div_inv (a : Multiset ℂ) : (pairs (· / ·) a a).map (·⁻¹) = pairs (· / ·) a a := by
  unfold pairs
  rw [Multiset.map_bind, Multiset.bind_map_comm]
  simp only [Multiset.map_map, Function.comp_def, inv_div]

end TransferCuspidality.SatakeFamilyIdentities
namespace TransferCuspidality
open TransferCuspidality.SatakeFamilyIdentities

theorem all_elementary_family_identities : All SatakeFamilyIdentities₂ := by
  intro F _ _
  have hinf := inf_places (F := F)
  refine
  { refl := fun a => Eventually.of_forall fun _ => rfl
    symm := fun a b h => h.mono fun _ e => e.symm
    trans := fun a b c h k => (h.and k).mono fun _ e => e.1.trans e.2
    addI := fun a a' b b' h k => (h.and k).mono fun v e => by simp [e.1, e.2]
    tensorIso₂ := fun a a' b b' h k => (h.and k).mono fun v e => by simp [tensorSatake, e.1, e.2]
    homI := fun a a' b b' h k => (h.and k).mono fun v e => by simp [hom, e.1, e.2]
    dualI := fun a a' h => h.mono fun v e => by simp [dual, e]
    adI := fun a a' h => h.mono fun v e => by simp [ad, hom, e]
    twI := fun c a a' h => h.mono fun v e => by simp [tw, e]
    cancel := fun a b c h => h.mono fun v e => by simpa using e
    comm := fun a b => funext fun v => pairs_mul_comm _ _
    assoc := fun a b c => funext fun v => pairs_mul_assoc _ _ _
    addL := fun a a' b => funext fun v => pairs_add_left _ _ _ _
    addR := fun a b b' => funext fun v => pairs_add_right _ _ _ _
    zeroL := fun a => funext fun v => by simp [tensorSatake, pairs]
    oneL := fun a => funext fun v => by simp [tensorSatake, pairs, triv]
    homE := fun a b => funext fun v => by
      simp [hom, tensorSatake, dual, pairs, Multiset.map_map, div_eq_mul_inv]
    dualT := fun a b => funext fun v => by
      simp [tensorSatake, dual, pairs, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, mul_comm]
    dualD := fun a => funext fun v => by simp [dual, Multiset.map_map]
    dualA := fun a b => funext fun v => by simp [dual]
    dual0 := funext fun v => by simp [dual]
    dual1 := funext fun v => by simp [dual, triv]
    dualS := fun c => funext fun v => by simp [dual, sing]
    twE := fun c a => funext fun v => by simp [tw, tensorSatake, sing, pairs]
    singM := fun c c' => funext fun v => by simp [tensorSatake, sing, pairs]
    sing1 := rfl
    rankAdd := fun a b n m h k => (h.and k).mono fun v e => by simp [e.1, e.2]
    rank_tensorSatake := fun a b n m h k => (h.and k).mono fun v e => by simp [tensorSatake, card_pairs, e.1, e.2]
    rankDual := fun a n h => h.mono fun v e => by simp [dual, e]
    rankI := fun a b n h k => (h.and k).mono fun v e => by rw [← e.1, e.2]
    rankS := fun c => Eventually.of_forall fun v => by simp [sing]
    tempered_add_iff := fun a b => by
      unfold IsTemperedFamily₂
      rw [← eventually_and]
      refine eventually_congr (Eventually.of_forall fun v => ?_)
      simp only [Pi.add_apply, Multiset.mem_add]
      exact ⟨fun h => ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr hz)⟩,
        fun h z hz => hz.elim (h.1 z) (h.2 z)⟩
    tempered_tensor := fun a b h k => (h.and k).mono fun v e z hz => by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_pairs hz
      simp [e.1 x hx, e.2 y hy]
    tempered_dual := fun a h => h.mono fun v e z hz => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
      simp [e x hx]
    tempered_of_iso₃ := fun a b h k => (h.and k).mono fun v e => by rw [← e.1]; exact e.2
    adE := fun a n hr hn h0 => ⟨(hr.and h0).mono fun v e => ?_, Eventually.of_forall fun v => ?_⟩
    inf := fun h => by simpa using h.exists }
  · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (e.1.symm ▸ hn)
    have hx0 : x ≠ 0 := fun h => e.2 (h ▸ hx)
    have h1 : (1 : ℂ) ∈ hom a a v := by
      simp only [hom, pairs, Multiset.mem_bind, Multiset.mem_map]
      exact ⟨x, hx, x, hx, div_self hx0⟩
    simp [ad, triv, Multiset.cons_erase h1]
  · have h := Multiset.map_erase (fun x : ℂ => x⁻¹) inv_injective 1 (hom a a v)
    simp only [dual, ad]
    rw [h]
    simp only [inv_one, hom, pairs_div_inv]
end TransferCuspidality

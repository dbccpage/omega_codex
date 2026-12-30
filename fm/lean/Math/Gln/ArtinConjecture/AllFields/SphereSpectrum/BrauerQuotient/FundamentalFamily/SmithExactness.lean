import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.SmithSubgroup
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L G : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Group G] [MulSemiringAction G L]
  {i : K →+* L} {σ : G}

section
open MulAction SemidirectProduct SmithCochainDuality
variable {C P : Type} [Group C] [MulSemiringAction C L] [MulAction (GaloisSemidirectGL N L C) P]

theorem SmithCochainDuality.del_smul (w : GaloisSemidirectGL N L C) (z : List (SubspaceFlagVertex L N) → ZMod p) (t) : Fn.del (tits L N) (fun u => z (w • u)) t = Fn.del (tits L N) z (w • t) := by
  have b : (tits L N).bd (w • t) ↔ (tits L N).bd t := ⟨fun h => by simpa only [inv_smul_smul] using bd_smul w⁻¹ h, bd_smul w⟩
  have e : w • t = [] ↔ t = [] := List.map_eq_nil_iff
  have : bdry (fun u => z (w • u)) t = bdry z (w • t) := by
    rw [Fn.bdry_def, Fn.bdry_def]
    exact finsum_eq_of_bijective _ (MulAction.bijective w) fun u => congrArg (· • _) (Fn.inc_map (MulAction.injective w)).symm
  unfold Fn.del; rw [this]; split_ifs <;> first | rfl | tauto

variable (N) in
theorem SmithCochainDuality.main (fx : IsFixed i C) (card : Nat.card C = p) : ∃ b, ∀ n ≥ b, ∀ (P : Type) [MulAction (GaloisSemidirectGL N L C) P] (x : P → List (SubspaceFlagVertex L N) → ZMod p),
    let Ok (n : ℕ) (a : P) (z : List (SubspaceFlagVertex L N) → ZMod p) := (∀ t, z t ≠ 0 → t.length = n ∧ ¬ (tits L N).bd t ∧ ∀ w : GaloisSemidirectGL N L C, w • a = a → w • t = t → w = 1) ∧
      ∃ T : Finset _, ∀ t, z t ≠ 0 → ∃ w : GaloisSemidirectGL N L C, w • a = a ∧ w • t ∈ T
    (∀ a, Ok n a (x a)) → (∀ (w : GaloisSemidirectGL N L C) a t, x (w • a) (w • t) = x a t) → (∀ a, x a ≠ 0 → IsNeat ((stabilizer (GaloisSemidirectGL N L C) a).comap inl)) →
    (∀ a t, Fn.del (tits L N) (x a) t = 0) → ∃ y : P → List (SubspaceFlagVertex L N) → ZMod p,
      (∀ a, Ok (n + 1) a (y a) ∧ (x a = 0 → y a = 0) ∧ ∀ t, Fn.del (tits L N) (y a) t = x a t) ∧ ∀ (w : GaloisSemidirectGL N L C) a, y (w • a) = fun t => y a (w⁻¹ • t) := by
  classical
  have := fx.finite
  have : Countable L := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (GeneralLinearOver L N) := Function.Injective.countable (β := Fin N → Fin N → L) (Units.val_injective (α := Matrix (Fin N) (Fin N) L))
  have : Countable (GaloisSemidirectGL N L C) := equivProd.injective.countable
  obtain ⟨b, dim⟩ := exists_dim N L C
  refine ⟨N + p + b + 6, fun n hn P _ x => ?_⟩
  intro Ok ok inv nt cy
  refine Fn.eqv_choice (G := GaloisSemidirectGL N L C) (· • ·) (fun w z t => z (w⁻¹ • t)) (one_smul _) mul_smul (by simp [mul_smul])
    (fun a z => Ok (n + 1) a z ∧ (x a = 0 → z = 0) ∧ ∀ t, Fn.del (tits L N) z t = x a t) ?_ fun a => ?_
  · rintro w a z ⟨⟨s, T, f⟩, z0, d⟩
    refine ⟨⟨fun t ne => ?_, T.image (w • ·), fun t ne => ?_⟩, fun e => ?_, fun t => by rw [SmithCochainDuality.del_smul, d, ← inv w, smul_inv_smul]⟩
    · obtain ⟨l, b, f⟩ := s _ ne
      exact ⟨(List.length_map _).symm.trans l, mt (bd_smul _) b, fun u e e' => conj_eq_one_iff.1 (f (w⁻¹ * u * w⁻¹⁻¹) (by simp [mul_smul, e]) (by simp [mul_smul, e']))⟩
    · obtain ⟨u, e, m⟩ := f _ ne
      exact ⟨w * u * w⁻¹, by simp [mul_smul, e], by simpa [mul_smul]⟩
    · rw [z0 (funext fun t => by rw [← inv w, e]; rfl)]; rfl
  by_cases z : x a = 0
  · exact ⟨0, ⟨by simp [Ok], fun _ => rfl, fun t => Fn.del_zero.trans (congrFun z t).symm⟩, fun _ _ => rfl⟩
  obtain ⟨s, T, f⟩ := ok a
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨y, m, ⟨T', f'⟩, d⟩ := (setup (nt a z) fx card).dual (cochains (n := n) (nt a z) fx card (dim _ (nt a z)) (by omega)) (x := x a)
    ⟨fun γ t => (congrArg (x · _) γ.2.symm).trans (inv γ a t), fun t b => by_contra fun ne =>
      let ⟨l, u, v⟩ := s t ne; b.elim (List.ne_nil_of_length_eq_add_one l) (·.elim u fun ⟨γ, n, e⟩ => n (Subtype.ext (v γ γ.2 e)))⟩ T
    (fun t ne => let ⟨w, e, m⟩ := f t ne; ⟨(s t ne).1, ⟨w, e⟩, m⟩) (cy a)
  exact ⟨y, ⟨⟨fun t ne => ⟨(f' t ne).1, fun b => ne (m.2 t (.inr (.inl b))), fun w e e' => by_contra fun k =>
    ne (m.2 t (.inr (.inr ⟨⟨w, e⟩, fun q => k (congrArg Subtype.val q), e'⟩)))⟩, T', fun t ne => let ⟨γ, m⟩ := (f' t ne).2; ⟨γ, γ.2, m⟩⟩, (z · |>.elim), d⟩,
    fun w e => funext (m.1 ⟨w, e⟩⁻¹)⟩
end

open MulAction SemidirectProduct SmithCochainDuality in
theorem smith (fx : IsFixed i (Subgroup.zpowers σ)) (o : orderOf σ = p) : Smith p N (gal L σ) := by
  classical
  have card := (Nat.card_zpowers σ).trans o
  obtain ⟨b, h⟩ := SmithCochainDuality.main N fx card
  refine ⟨b + 1, fun n hn P _ s sm sp x nx cy => ?_⟩
  let C := Subgroup.zpowers σ
  let τ : C := ⟨σ, Subgroup.mem_zpowers σ⟩
  have : Finite C := fx.finite
  have := Fintype.ofFinite C
  have oτ : orderOf τ = p := (Subgroup.orderOf_mk ..).trans o
  have ne : τ ≠ 1 := fun e => (Fact.out : p.Prime).ne_one (by rw [← oτ, e, orderOf_one])
  obtain ⟨ρ, r1, rm, rfl⟩ : ∃ ρ : C → P → P, (∀ a, ρ 1 a = a) ∧ (∀ c d a, ρ (c * d) a = ρ c (ρ d a)) ∧ ρ τ = s := by
    let u := Units.ofPowEqOne (M := Function.End P) s p sp (NeZero.ne p)
    obtain ⟨f, e⟩ : ∃ f : C →* _, f τ = u := ⟨_, monoidHomOfForallMemZpowers_apply_gen (fun _ => mem_zpowers_of_prime_card card ne)
      (by rw [oτ]; exact orderOf_dvd_of_pow_eq_one (Units.pow_ofPowEqOne ..))⟩
    exact ⟨fun c => (f c).val, fun a => by simp only [map_one]; rfl, fun c d a => by simp only [map_mul]; rfl, congrArg Units.val e⟩
  have gen (c : C) : (∀ (γ : GeneralLinearOver L N) a, ρ c (γ • a) = aut N L C c γ • ρ c a) ∧ ∀ a t, x (ρ c a) (List.map (vertexEmbeddingMap (gal L c)) t) = x a t := by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff ..).1 (mem_powers_of_prime_card card (g' := c) ne)
    induction k with
    | zero => simp [r1, List.map_id'']
    | succ k ih =>
      refine ⟨fun γ a => by rw [pow_succ, rm, rm, sm, ih.1, map_mul]; rfl, fun a t => ?_⟩
      rw [← nx.inv a, ← ih.2 (ρ τ a), pow_succ, rm, gal_mul, List.map_map, funext (vertexEmbeddingMap_comp _ _)]; rfl
  let _ : MulAction (GaloisSemidirectGL N L C) P := action ρ r1 rm fun c => (gen c).1
  have eP (w : GaloisSemidirectGL N L C) (a : P) : w • a = w.1 • ρ w.2 a := rfl
  have eT (w : GaloisSemidirectGL N L C) (t : List (SubspaceFlagVertex L N)) : w • t = (t.map (vertexEmbeddingMap (gal L w.2))).map (w.1 • ·) := by rw [List.map_map]; rfl
  have lP (γ) (a : P) : (inl γ : GaloisSemidirectGL N L C) • a = γ • a := by simp [eP, r1]
  have lT (γ) (t : List (SubspaceFlagVertex L N)) : (inl γ : GaloisSemidirectGL N L C) • t = t.map (γ • ·) := by simp [eT]
  have rP (a : P) : (inr τ : GaloisSemidirectGL N L C) • a = ρ τ a := one_smul (GeneralLinearOver L N) _
  have rT (t : List (SubspaceFlagVertex L N)) : (inr τ : GaloisSemidirectGL N L C) • t = t.map (vertexEmbeddingMap (gal L σ)) := List.map_congr_left fun _ _ => one_smul (GeneralLinearOver L N) _
  have inv (w : GaloisSemidirectGL N L C) (a t) : x (w • a) (w • t) = x a t := by rw [eP, eT, nx.eqv, (gen _).2]
  have free (a t) (z : x a t ≠ 0) (w : GaloisSemidirectGL N L C) (e : w • a = a) (e' : w • t = t) : w = 1 := by
    obtain ⟨v, m⟩ := List.exists_mem_of_length_pos (l := t) (by have := ((nx.sup a).supp t z).1; omega)
    obtain ⟨u, g⟩ : ∃ u : GaloisSemidirectGL N L C, (u • v).g = 1 := ⟨inl v.g⁻¹, by rw [smul_g, right_inl, gal_one]; exact inv_mul_cancel v.g⟩
    have st : u * w * u⁻¹ ∈ stabilizer _ (u • a) ⊓ stabilizer _ (u • t) := by simp [mul_smul, e, e']
    rw [← conj_eq_one_iff (a := u)]
    generalize u * w * u⁻¹ = w at st
    have l := congrArg Vx.g (smul_eq.1 st.2 (u • v) (List.mem_map_of_mem m))
    rw [smul_g w, g, map_one, mul_one] at l
    refine SemidirectProduct.ext l (by_contra fun k => z ?_)
    obtain ⟨j, q : w.2 ^ j = τ⟩ := mem_zpowers_of_prime_card card (g' := τ) k
    have := zpow_mem st j
    rw [show w = inr w.2 from SemidirectProduct.ext l rfl, ← map_zpow, q] at this
    rw [← inv u, nx.free _ _ ((rP _).symm.trans this.1) ((rT _).symm.trans this.2)]
  obtain ⟨y, hy, eq⟩ := h n (by omega) P x (fun a => ⟨fun t z => let k := (nx.sup a).supp t z; ⟨k.1, k.2.2, free a t z⟩,
    (nx.sup a).fin.imp fun T f t z => let ⟨γ, e, m⟩ := f t z; ⟨inl γ, (lP γ a).trans e, by rwa [lT]⟩⟩) inv
    (fun a z => by convert nx.neat a z; ext γ; exact (lP γ a).congr_left) cy
  replace eq (w : GaloisSemidirectGL N L C) (a t) : y (w • a) (w • t) = y a t := by rw [eq]; exact congrArg _ (inv_smul_smul w t)
  refine ⟨y, ⟨fun a => ⟨fun t z => let k := (hy a).1.1 t z; ⟨k.1, trivial, k.2.1⟩, ?_⟩, fun γ a t => by rw [← lP, ← lT, eq], fun a t => by rw [← rP, ← rT, eq],
    fun a t e e' => by_contra fun z => ne (congrArg right (((hy a).1.1 t z).2.2 (inr τ) ((rP a).trans e) ((rT t).trans e'))), fun a z => nx.neat a (mt (hy a).2.1 z)⟩, fun a => (hy a).2.2⟩
  obtain ⟨T, f⟩ := (hy a).1.2
  choose! u ua ur using fun (c : C) (h : ∃ w : GaloisSemidirectGL N L C, w • a = a ∧ w.2 = c) => h
  refine ⟨Finset.image₂ (fun c t => (u c)⁻¹ • t) .univ T, fun t z => ?_⟩
  obtain ⟨w, e, m⟩ := f t z
  obtain ⟨γ, q⟩ := range_inl_eq_ker_rightHom.ge (x := (u w.2)⁻¹ * w) (inv_mul_eq_one.2 (ur _ ⟨w, e, rfl⟩))
  exact ⟨γ, by rw [mem_stabilizer_iff, ← lP, q, mul_smul, e, inv_smul_eq_iff, ua _ ⟨w, e, rfl⟩],
    Finset.mem_image₂.2 ⟨w.2, Finset.mem_univ _, _, m, by rw [← mul_smul, ← q, lT]; rfl⟩⟩

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F

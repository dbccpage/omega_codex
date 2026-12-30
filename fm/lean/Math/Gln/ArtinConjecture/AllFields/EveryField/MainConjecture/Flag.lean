import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Flag.Lemmas
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [IsCNL A] [IsDomain A] [CharZero A] [Algebra ℤ_[p] A] [Finite (ResidueField A)]

theorem flag_lemma {l : ℕ} (𝔮 : Fin (l + 1) → Ideal A) (hq : ∀ i, (𝔮 i).IsPrime) (mono : Monotone 𝔮) (hp : (p : A) ∈ 𝔮 0)
    (X : Fin l → A) (hX : ∀ i, X i ∈ 𝔮 i.succ ∧ X i ∉ 𝔮 i.castSucc) {a : A} (ha : a ≠ 0) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsCNL O) (_ : CharZero O) (_ : Algebra ℤ_[p] O)
      (_ : Module.Finite ℤ_[p] O) (z : A →ₐ[ℤ_[p]] O), IsLocalHom z ∧ z a ≠ 0 ∧ (∃ e : ℕ, ∀ i, (1 + z (X i)) ^ p ^ e = 1) ∧
      ∀ i, ∃ d : A →ₐ[ℤ_[p]] DualNumber O, (∀ b, (d b).fst = z b) ∧ ∀ k, (d (X k)).snd = 0 ↔ k ≠ i := by
  obtain ⟨O, _, _, _, z, fin, ne, root, tan⟩ := Flag.exists_classical 𝔮 hq mono hp X hX (mul_ne_zero (NeZero.ne _) ha)
  obtain ⟨_, loc, _⟩ := Flag.of_finite fin
  rw [map_mul, map_natCast, mul_ne_zero_iff] at ne
  have nu : (p : O) ∈ maximalIdeal O := map_natCast z p ▸ mt (loc.1 p) (Flag.not_unit hp)
  let _ := (z.comp (algebraMap ℤ_[p] A)).toAlgebra
  have M : (maximalIdeal ℤ_[p]).map (algebraMap _ O) = .span {(p : O)} := by simp [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]
  have F : Module.Finite ℤ_[p] O := by
    have : IsHausdorff (maximalIdeal ℤ_[p]) O := .of_map (M.le.trans ((Ideal.span_singleton_le_iff_mem _).2 nu))
    have : Finite (O ⧸ Ideal.span {(p : O)}) := finite_quotient_iff.2
      ((exists_maximalIdeal_pow_eq_of_principal O inferInstance _ (Ideal.span_singleton_eq_bot.not.2 ne.1)).imp fun _ => Eq.ge)
    choose s h using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : O)})
    have fg := Submodule.fg_span (R := ℤ_[p]) (Set.finite_range s)
    refine ⟨eq_top_of_complete (maximalIdeal ℤ_[p]) fg (top_unique fun x _ => ?_) ▸ fg⟩
    rw [← add_sub_cancel (s x) x, Ideal.smul_top_eq_map]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (M.ge (Ideal.Quotient.eq.1 (h _).symm))
  choose j root using root
  refine ⟨O, _, ‹_›, ‹_›, ‹_›, Flag.charZero ne.1 nu, _, F, ⟨z, fun _ => rfl⟩, ⟨loc.1⟩, ne.2, ⟨Finset.univ.sup j, fun i =>
    sub_eq_zero.1 (zero_dvd_iff.1 (root i ▸ Flag.om_dvd_om_of_le (p := p) (z (X i)) (Finset.le_sup (Finset.mem_univ i))))⟩, fun i => ?_⟩
  obtain ⟨d, der, c, c0, e⟩ := tan (Pi.single i 1)
  have N (n : ℕ) : d n = 0 := by rw [← nsmul_one, map_nsmul, der.one, smul_zero]
  have Z (x : ℤ_[p]) : d (algebraMap _ A x) = 0 := (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le <| Ideal.mem_iInf.2 fun n => by
    obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (x.appr_spec n)
    rw [sub_eq_iff_eq_add.1 e, ← Nat.cast_pow]
    simp only [map_add, map_mul, map_natCast, der _ _, N, mul_zero, add_zero]
    rw [Nat.cast_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow nu n)
  obtain ⟨f, f1, f2⟩ : ∃ f : A → DualNumber O, (∀ b, (f b).fst = z b) ∧ ∀ b, (f b).snd = d b := ⟨fun b => (z b, d b), fun _ => rfl, fun _ => rfl⟩
  exact ⟨⟨.mk' ⟨⟨f, by ext <;> simp [f1, f2, der.one]⟩, fun a b => by ext <;> simp [f1, f2, der a b, mul_comm]⟩ fun a b => by ext <;> simp [f1, f2],
    fun x => TrivSqZeroExt.ext (f1 _) ((f2 _).trans (Z x))⟩, f1, fun k => show (f _).snd = 0 ↔ _ by simp [f2, e, c0, Pi.single_apply]⟩

theorem exists_flag {R : Type} [CommRing R] [IsNoetherianRing R] {𝔭 : Ideal R} [𝔭.IsPrime] {l k : ℕ} (X : Fin l → R) (Y : Fin k → R)
    (min : 𝔭 ∈ (Ideal.span (Set.range X ∪ Set.range Y)).minimalPrimes) (ht : ↑(l + k) ≤ 𝔭.height) :
    ∃ 𝔮 : Fin (l + 1) → Ideal R, Monotone 𝔮 ∧ (∀ i, (𝔮 i).IsPrime ∧ 𝔮 i ≤ 𝔭) ∧ ∀ i, X i ∈ 𝔮 i.succ ∧ X i ∉ 𝔮 i.castSucc := by
  obtain ⟨s, e, len⟩ := Order.exists_series_of_le_height _ (ht.trans_eq (PrimeSpectrum.height_eq_orderHeight ⟨𝔭, ‹_›⟩))
  have L {I : Ideal R} : Ideal.span (Set.range X ∪ Set.range Y) ≤ I ↔ (∀ i, X i ∈ I) ∧ ∀ i, Y i ∈ I := by simp [Ideal.span_le, Set.range_subset_iff]
  obtain ⟨q, -, le, h⟩ := Flag.HasPrimeChain.flag ⟨s, rfl, e, len.trans (add_comm ..)⟩ X Y (L.1 min.1.2).1 (L.1 min.1.2).2
    fun P _ a b l => l.not_ge (min.2 ⟨P.2, L.2 ⟨a, b⟩⟩ l.le)
  exact ⟨fun i => (q i).1, Fin.monotone_iff_le_succ.2 fun i => (h i).2, fun i => ⟨(q i).2, le i⟩, fun i => (h i).1⟩

end ArtinAllFields.EF.MC

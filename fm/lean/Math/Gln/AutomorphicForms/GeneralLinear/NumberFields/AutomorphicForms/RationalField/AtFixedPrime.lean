import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Theorem

open NumberField IsDedekindDomain RamanujanSelberg SteinbergForms.Hasse

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.JacquetLanglandsSteinberg GeneralLinearForms.Main.Top
namespace JacquetLanglandsAt
variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ}

theorem down {w : Pl F} (h : (ℓ : 𝓞 F) ∈ w.asIdeal) : (ℓ : 𝓞 ℚ) ∈ (w.under (𝓞 ℚ)).asIdeal := by
  change algebraMap (𝓞 ℚ) (𝓞 F) (ℓ : 𝓞 ℚ) ∈ w.asIdeal
  rwa [map_natCast]

theorem noInertia [IsGalois ℚ F] (hℓ : ℓ ≠ 0) (sp : ∀ v : Pl ℚ, (ℓ : 𝓞 ℚ) ∈ v.asIdeal → Splits F v) : NoInertia F ℓ := fun P m hP g hg => by
  let w : Pl F := ⟨P, m.isPrime, fun e => hℓ (by simpa [e] using hP)⟩
  have e : P.ramificationIdx (𝓞 ℚ) = 1 := (sp _ (down (w := w) hP) w rfl).1
  have hi : P.inertia Gal(F/ℚ) = ⊥ := by
    rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(F/ℚ)) (P.under (𝓞 ℚ)) P,
      Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 ℚ)) P Gal(F/ℚ), e]
  exact Subgroup.mem_bot.1 (hi ▸ hg)

theorem norm_eq (hℓ : ℓ.Prime) (sp : ∀ v : Pl ℚ, (ℓ : 𝓞 ℚ) ∈ v.asIdeal → Splits F v) {w : Pl F} (h : (ℓ : 𝓞 F) ∈ w.asIdeal) :
    Ideal.absNorm w.asIdeal = ℓ := by
  obtain ⟨p, rfl⟩ : ∃ p : Nat.Primes, (p : ℕ) = ℓ := ⟨⟨ℓ, hℓ⟩, rfl⟩
  obtain ⟨e, he⟩ := rational_places_aux_one
  have := ((numberFieldPlaces_aux_holds ℚ F).2.2 w).2
  rw [(sp _ (down h) w rfl).2, ((Descent.degs F).mem p _ (((he p).2 p).1.2 dvd_rfl) w).1 h, q, q, (he _).1, pow_one] at this
  exact_mod_cast this

theorem inert [IsAbelianGalois ℚ F] {n : ℕ} (pl : ℓ.Prime) (pr : Prim n ℓ) (sp : ∀ v : Pl ℚ, (ℓ : 𝓞 ℚ) ∈ v.asIdeal → Splits F v) :
    Nonempty (InertField F ℓ n) := by
  obtain ⟨r, g, hr, er, gl, hg⟩ := pr
  have := Fact.mk hr
  have := Fact.mk pl
  obtain ⟨E, _, _, _, ζ, _, hζ, hN⟩ := exists_cyclotomic F r
  have co : ℓ.Coprime r := (ZMod.isUnit_iff_coprime ℓ r).1 (gl ▸ g.isUnit)
  obtain ⟨v, hv⟩ := exists_over F ℓ
  obtain ⟨τ, hτ⟩ := (hN ℓ co (noInertia pl.ne_zero sp)).exists_isFrobenius (v := v) (norm_eq pl sp hv)
  have t : hζ.autToPow F τ = g := autToPow_eq hζ (a := ℓ) (by simpa using gl) (by simpa using hτ.root co hζ.pow_eq_one)
  have og : n ∣ orderOf g := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]; exact (Nat.modEq_iff_dvd' hr.pos).1 er.symm
  obtain ⟨I, -⟩ := exists_inertField (n := n) ((powMonoidHom (orderOf g / n)).comp (hζ.autToPow F)) hτ
    (by simpa [t] using orderOf_pow_orderOf_div (orderOf_pos g).ne' og) fun h => by
      obtain ⟨j, hj⟩ := hg (hζ.autToPow F h)
      exact ⟨j, by simp only [MonoidHom.comp_apply, t, ← hj, map_zpow]⟩
  exact ⟨I⟩

end JacquetLanglandsAt
open JacquetLanglandsAt

theorem s_jacquetLanglandsAt : JacquetLanglandsAtOfDual := by
  intro du k _ _ hk n hn p hp p2 pr sp α hα
  have ad := s_Ra_adelesLocallyCompact k
  have iw := iwahori_eisenstein_cosets k
  have nu' := s_nu k iw
  have ab := (s_primes k hk).1
  obtain ⟨I⟩ := inert hp pr sp
  obtain ⟨deg, x, -, d, -, hd, -, hx, -⟩ := hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : IsTotallyComplex k := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
    simpa [← map_pow, hx, hd] using sq_nonneg (InfinitePlace.embedding_of_isReal r x)⟩
  have := Fact.mk hp
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k p (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨D, _, a, c, e, P, ⟨X⟩⟩ := @cyc_model @s_away @s_top @eisenstein_conjugacy_classes (I.base (by omega) ⟨x, d, hd, hx⟩ (exists_over k p).choose_spec) ad iw nu' S hS
  have adm : @SteinbergForms.Statement.Admissible (m + 1) k _ _ D _ a := ⟨hn, c, e, inferInstance, ab, ⟨x, d, hd, hx⟩, deg, p, P⟩
  refine SteinbergForms.Final.trueCovers k _ (core (s_abs (s_spec cyclic_subspace_projection) s_geo) iw nu' (s_match k iw nu') (s_test k iw nu') (s_like k) (s_cls k)
    (s_sign k iw Arcs.s_haar Arcs.s_class) (s_form k nu' (s_like k)) (Arcs.s_local Arcs.s_haar Arcs.s_class) X adm hS
    ((exists_over k p).imp fun v => (hS v).2) (fun v hv => ⟨?_, du k v (sp _ (down ((hS v).1 hv)))⟩) hα)
  exact_mod_cast notMem_of_coprime (p := p) (q := 2) ((Nat.coprime_primes hp Nat.prime_two).2 p2) ((hS v).1 hv)

end GeneralLinearForms.NoTransfers

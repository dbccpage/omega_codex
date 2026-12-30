import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.Assembly.GenericInitialPoint
noncomputable section
namespace ArtinAllFields.Top
open ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ}

variable (O) in
structure Rooted (n : ℕ) (b : Frame F) (S : F.Lev) : Type 1 where
  Z : Type
  [ringZ : CommRing Z]
  [isCompleteNoetherianLocal_Z : CA.IsCNL Z]
  π : Y n b S →+* Z
  [isLocal : IsLocalHom π]
  δ : Pt O (S.Tor (n + 1)) Z
  [δ_local : IsLocalHom δ]
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, δ.chr (S.emb i (S.loc v.place g)) = π ((upt n b S).δ v i g)
  chart : ∀ w ∈ S.primes, ¬ Wild w → ∀ i, δ.chr (S.emb i (S.loc w.place (tau w))) =
    1 + ∑ j, π ((upt n b S).η w j) * ((δ.chr (S.emb i (S.loc w.place (frob w))) : Z) - 1) ^ (j : ℕ)

attribute [instance] Rooted.ringZ Rooted.isCompleteNoetherianLocal_Z Rooted.isLocal Rooted.δ_local

structure Generic (Th : Theory E O) (n : ℕ) (b : Frame F) (S : F.Lev) : Type 1 extends Rooted O n b S where
  R : Type
  [ringR : CommRing R]
  [isCompleteNoetherianLocal_R : CA.IsCNL R]
  [domain : IsDomain R]
  [charZero : CharZero R]
  φ : Z →+* R
  injective : Function.Injective (φ ∘ π)
  x : Pt O (S.Tor (n + 1)) R
  eq : x = δ.map φ
  on : Th.IsPointOfSheet x
  chain : S.IsChain (S.ratios x.centre)
  interior : S.IsInterior x.chr
  distinct : ∀ w ∈ S.primes, ¬ Wild w → Function.Injective fun i => x.chr (S.emb i (S.loc w.place (frob w)))
  hecke : Th.Matches x ((upt n b S).map (φ ∘ π))

attribute [instance] Generic.ringR Generic.isCompleteNoetherianLocal_R Generic.domain Generic.charZero

theorem exists_generic {Th : Theory E O} (h1 : Th.ComplexesTheorems) (h3 : Th.EisensteinDivisorTheorem) {A : Set (Place p)} (hn : 0 < n) (hF : F.IsBase (n + 1) A)
    {S₀ : F.Lev} (deep : S₀.IsDeep) : ∃ S : F.Lev, S₀ ≤ S ∧ S.IsDeep ∧ S.Large ∧ Nonempty (Generic Th n (.std F A) S) := by
  classical
  obtain ⟨S, le, sd, hS⟩ := Gen.exists_level (b := .std F A) hF deep
  refine ⟨S, le, sd.deep, hS, ?_⟩
  have deg := Frame.deg_std (F := F) A
  generalize Frame.std F A = b at sd deg
  have := sd.isPrime_I0
  have := sd.isDomain
  have : Finite (ResidueField (Y n b S)) := by have := ResFin.finite p (Y n b S); rwa [ringJacobson_eq_maximalIdeal] at this
  have ht : ((n + 1 : ℕ) : ℕ∞) ≤ (I0 n b S).height := by
    have H (c : Finset (Option (Fin n))) : c.card ≤ (face p (upt n b S).t c).height := by
      induction c using Finset.induction with
      | empty => simp
      | insert a c m ih =>
        have := sd.isPrime
        rw [Finset.card_insert_of_notMem m, Nat.cast_succ]
        exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge (Ideal.span_mono (Set.image_mono (by simp)))
          fun h => sd.nice.notMem c m (Ideal.mem_sup_right (h (Ideal.subset_span ⟨a, by simp, rfl⟩)))))
    simpa using H .univ
  obtain ⟨B, R, _, _, _, _, _, φ, ι, f, _, _, fl, e⟩ := Gen.exists_stalk O (I0 n b S) p_mem_I0
    (Finset.univ.image fun a : Option (Fin n) => a.elim (p : Y n b S) (upt n b S).t) (by rw [Finset.coe_image]; exact face_univ)
    (le_trans (Nat.cast_le.2 (Finset.card_image_le.trans (by simp))) ht)
  have hz := sd.seed ⟨((residue R).comp f).comp φ⟩ (by rw [← e]; exact Ideal.ext fun _ => residue_eq_zero_iff _)
  have ok := sd.toOk
  have pt := isLocPt_universalPoint n b S
  obtain ⟨x, ⟨hx, ho⟩, -⟩ := (pt.map φ).existsUnique_inOrder ok.deep ι f (maximalIdeal R) (Gen.t_mem hz) (Gen.sep hz ok)
  have inj : Function.Injective (f.comp φ) := by
    obtain ⟨Q, hQ⟩ := Gen.exists_below fl (maximalIdeal R) ⊥ bot_le
    exact (RingHom.injective_iff_ker_eq_bot _).2 (bot_unique ((Ideal.ker_le_comap _).trans hQ.le))
  have : CharZero R := by
    refine charZero_of_inj_zero fun m h => by_contra fun ne => sd.nice.notMem ∅ (a := none) (by simp) (Ideal.mem_sup_left ?_)
    have k : algebraMap ℤ_[p] (Y n b S) m = 0 := inj (by simpa using h)
    rw [PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne), map_mul, ((Units.isUnit _).map _).mul_right_eq_zero, map_pow, map_natCast] at k
    exact eq_zero_of_pow_eq_zero k
  obtain ⟨Z, _, _, j, g, δ, fin, eg, ch, sm, ex⟩ := id hx
  have lj := Gen.local_of_finite fin
  obtain ⟨lδ, cδ⟩ := Gen.local_ofChr ((pt.map φ).map j).p_mem (j.comp ι) sm
  have on : _ ∧ Th.Matches x ((upt n b S).map (f.comp φ)) := Gen.on_seed hz ok hx ho h1 hS (h3 hF.f1 ok.deep hS n).fills
  rw [← eg] at on inj
  exact ⟨{
    Z, R, x, π := j.comp φ, φ := g, injective := inj, δ := _, δ_local := lδ
    wild := by rw [cδ]; exact fun v w a m i => (ch.wild v w a m i).trans (by rw [GPt.δ_map, GPt.δ_map]; rfl)
    chart := fun w m t i => by rw [cδ, ch.chart w m (Gen.deep_of ok.deep m t), deg, pow_one]; rfl
    eq := ex, on := on.1, hecke := on.2, chain := Gen.chain hz ok hx ho, interior := Gen.interior hz ok hx ho hS sd.toClean fl
    distinct := fun w m t i l h => by_contra fun ne => by
      have d := Gen.deep_of ok.deep m t
      have k := sub_mem (ho w m d l) (ho w m d i)
      beta_reduce at h
      rw [h, sub_sub_sub_cancel_left] at k
      exact k (Gen.sep hz ok w m d ne) }⟩
end ArtinAllFields.Top

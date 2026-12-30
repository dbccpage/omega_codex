import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RaisingLemmas
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} {z : Sd F O n}

theorem IsChainPt.exists_sheet (P : Th.ComplexesTheorems) (h : IsChainPt 𝔰) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (x : Pt O (S.Tor (n + 1)) X), IsSheet Th x ∧ x.centre = 𝔰 ∧
      (∀ b (k : ℕ), ∃ c ∉ 𝔰, ∃ a, x c * b - x a ∈ (S.eis O _).map x ^ k) ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor (n + 1)) R), Th.IsPointOfSheet y → y.centre ≤ 𝔰 →
        ∃ g : X →+* R, y = x.map g ∧ (IsSheet Th y → ∀ k : ℕ, ((S.eis O _).map y ^ k).comap g = (S.eis O _).map x ^ k) := by
  obtain ⟨B, _, _, x, ch, hc, -, dense, lift⟩ := h.seed.exists_chart
  have := ch.noetherian
  have := h.seed.prime
  obtain ⟨X, _, _, _, q, _, su, ker⟩ := AdicCompletionLimits.exists_quot (le_maximalIdeal (P.sheet_ne_top h.large ch.near))
  have cpl : AdicCompletionLimits.IsLocalisedAdicCompletion (S.eis O _) 𝔰.primeCompl x := ⟨⟨ch.near.complete, (ch.near.over hc.le).isUnit⟩, ch.noetherian, ch.flat, dense,
    fun o => (lift _ _ ⟨o.1, o.2⟩).exists⟩
  have back {B X : Type} [CommRing B] [CommRing X] (x : Pt O (S.Tor (n + 1)) B) {q : B →+* X} (su : Function.Surjective q) (k : ℕ) (b) :
      q b ∈ (S.eis O _).map (x.map q) ^ k ↔ b ∈ RingHom.ker q ⊔ (S.eis O _).map x ^ k := by
    rw [sup_comm, ← Ideal.comap_map_of_surjective' q su, Ideal.map_pow, Ideal.map_map]; rfl
  refine ⟨X, inferInstance, inferInstance, x.map q, ⟨B, _, _, x, q, ch, su, ker, rfl⟩, (x.centre_map q).trans hc, fun b k => ?_, fun R _ _ y on le => ?_⟩
  · obtain ⟨b, rfl⟩ := su b
    obtain ⟨c, hc, a, m⟩ := dense b k
    have := AdicCompletionLimits.map_mem_pow q m
    rw [map_sub, map_mul] at this
    exact ⟨c, hc, a, this⟩
  obtain ⟨g, rfl, uniq⟩ := lift R y (on.near.over le)
  obtain ⟨g, rfl⟩ := AdicCompletionLimits.exists_factor su (ker.le.trans ((P.on_map_iff h.large ch.near on.near).1 on))
  refine ⟨g, (x.map_map q g).symm, ?_⟩
  rintro ⟨B', _, _, y, π, ch', su', ker', e⟩ k
  refine le_antisymm (fun b m => ?_) (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_map, ← x.map_map q g]; exact le_rfl)
  have := IsLocalHom.of_surjective π su'
  rw [e, Pt.centre_map] at le
  obtain ⟨f, rfl, -⟩ := lift B' y (ch'.near.over le)
  obtain ⟨b, rfl⟩ := su b
  have := ch'.noetherian
  have := ch'.near.complete
  rw [back x su, ker]
  refine Desc.mem_of_flat P h.large ch (cpl.flat_of_comp (g := f) (IsAdicComplete.le_jacobson_bot ((S.eis O _).map (x.map f))) ch'.flat) ch'.near ?_
  rw [← ker', ← back _ su', ← e, ← RingHom.comp_apply, uniq (π.comp f) (e.trans (x.map_map f π))]; exact m

theorem IsSheet.spec (P : Th.ComplexesTheorems) (hS : S.Large) (h : IsSheet Th x) :
    Th.IsPointOfSheet x ∧ IsNoetherianRing R ∧ IsDomain R ∧ Prime (p : R) ∧
      ∀ j : Fin n, (S.famIdeal O fun _ => Finset.Ici j.succ).map x ≠ ⊥ := by
  obtain ⟨B, _, _, x, q, ch, su, ker, rfl⟩ := h
  have := ch.noetherian
  obtain ⟨a, b, c⟩ := P.isPrime hS ch
  rw [← ker] at a b c
  refine ⟨(P.on_map_iff hS ch.near (ch.near.map_finite (.of_surjective q su))).2 ker.ge, isNoetherianRing_of_surjective B R q su,
    (RingHom.quotientKerEquivOfSurjective su).symm.toMulEquiv.isDomain, ?_, fun j e => Desc.not_le P hS ch j ?_⟩
  · have := Ideal.map_isPrime_of_surjective su (le_sup_left (b := Ideal.span {(p : B)}))
    rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker q).2 le_rfl, bot_sup_eq, Ideal.map_span, Set.image_singleton, map_natCast] at this
    exact (Ideal.span_singleton_prime (by simpa using b)).1 this
  · rwa [← ker, ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_map]

theorem exists_raise (P : Th.ComplexesTheorems) (L : Th.Levels) (le : S ≤ T) (hS : z.IsAt S) (hT : z.IsAt T) (hx : Th.IsPointOfSheet x)
    (hc : x.centre = z.pt S) : ∃ x' : Pt O (T.Tor (n + 1)) R, Th.IsPointOfSheet x' ∧ x'.centre = z.pt T ∧ T.Unr S x' ∧
      x = x'.pull (S.toTor T _ le_rfl) ∧ Th.Lowers x' x := by
  have e : z.pt T = BaseChange₃.upSeed le x.centre := hc ▸ Desc.pt_comap hS.has le_rfl le _ fun _ => (P.hypU hS.large).artin_section _
  obtain ⟨x', a, b, c, d, f⟩ := BaseChange₃.exists_raise P hS.large hT.large le hx (e ▸ hT.seed)
  exact ⟨x', a, d.trans e.symm, b, c.symm, f⟩

theorem Sd.pt_res {S' : F'.Lev} (h : ∀ i, S.Has (z.χ i)) (le : F' ≤ F) (e : S.set = S'.set) :
    (z.res le).pt S' = (z.pt S).comap (push O (S'.toTor S _ le)) := Desc.pt_comap h le e.le _ (art_mapH_eq_map_art S' S le e)

end ArtinAllFields.EisensteinLadder

import Gln.ArtinConjecture.AllFields.PatchedComplexes.Admissibility.RationalSubstitution
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
namespace ArtinAllFields.CyclicPatchedModules.AdicRationalitySubstitution
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O B R : Type} [CommRing O] [IsCoef p O] [CommRing B] [CommRing R]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} (a : At Pa σ 𝔤 c) (s : σ.Seed)

theorem map_locPoly (x : Pt O (S.Tor N) B) (f : B →+* R) (w g i) : f ((S.locPoly x w g).coeff i) = (S.locPoly (x.map f) w g).coeff i := by
  rw [← Polynomial.coeff_map]
  simp only [locPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl

theorem locPoly_perm (x : Pt O (S.Tor N) R) (v τ w g) : S.locPoly (x.pull (S.perm v τ)) w g = S.locPoly x w g := by
  classical
  suffices ∃ τ' : Equiv.Perm (Fin N), ∀ k, S.perm v τ (S.emb k (S.loc w g)) = S.emb (τ' k) (S.loc w g) from
    this.elim fun τ e => Fintype.prod_equiv τ _ _ fun k => by rw [← e]; simp
  have em (k i : Fin N) (h) : S.emb k h i = if i = k then h else 1 := Pi.mulSingle_apply ..
  refine ⟨if v.1 = F.prime w then τ else 1, fun k => funext fun i => funext fun u => ?_⟩
  change S.proj u (S.part _ (S.emb k _ i) * S.part _ (S.emb k _ (τ.symm i))) = S.proj u (S.emb _ _ i)
  simp only [map_mul, proj_part, em, apply_ite (S.proj u), map_one]
  by_cases e : u.1 = F.prime w
  · simp only [← e, Subtype.coe_inj, eq_comm (a := v)]
    by_cases l : u = v <;> simp [l, τ.symm_apply_eq]
  · simp [show S.proj u (S.loc w g) = 1 from S.proj_incl_of_ne e _]

theorem primary (P : Th.ComplexesTheorems) {m : ℕ} {x y} : y ∉ s.𝔪 → y * x ∈ s.𝔪 ^ m → x ∈ s.𝔪 ^ m := by
  choose a _ ha using s.sheet.on.near.seed.exists_isT σ.large
  obtain ⟨-, ker, c⟩ := Sh.seed_frame P s (ha _) (Fintype.equivFin _).symm (fun _ => ha _) rfl
  have := ArtinAllFields.EisensteinContinuation₃.RegAux.primary c.isFrame (x := x) (y := y) (n := m)
  rw [ideal, Set.Sum.elim_range, Ideal.span_union, Matrix.range_cons_empty] at this
  rw [Spot.Seed.𝔪, ← map_natCast s.ρ, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective' _ s.onto, ker]
  exact this

theorem hecke_mod (P : Th.ComplexesTheorems) {w} (hw : w ∉ S) (i) : ∃ b, (Th.hecke (σ.δ.map s.φ) (F.prime w) - (1 - Polynomial.X) ^ (n + 2)).coeff i - s.φ b ∈ s.𝔪 := by
  have := isSheet_noetherian P σ.large s.sheet
  have L := P.atLevel σ.large
  have nr := s.sheet.on.near.map_finite (.of_surjective _ s.onto)
  have o : Th.IsPointOfSheet ((σ.δ.map s.φ).map s.ρ) := ⟨nr, by rw [(L _).sheet_map _ _ s.sheet.on.near nr, s.sheet.on.eq_bot, Ideal.map_bot]⟩
  obtain ⟨g, hg⟩ := w.exists_isFrob F.K
  have key (k) (lo : j.1 ≤ k) : k ≤ n + 1 → ∀ x, x = (σ.δ.map (s.ρ.comp s.φ)).pull (head S (k + 1) _) → Th.IsPointOfSheet x → Th.hecke x (F.prime w) ∈ Polynomial.liftsRing (s.ρ.comp s.φ) := by
    induction k, lo using Nat.le_induction with
    | base => rintro - _ rfl o; exact ⟨_, ((L _).hecke_map _ (s.ρ.comp s.φ) (Sh.spot_near σ) o w hw).symm⟩
    | succ k lo ih =>
      rintro hi _ rfl o
      obtain ⟨o', e⟩ := (L k).eis _ o (by
        rw [← Ideal.map_eq_bot_iff_le_ker, Sh.map_IU_pull_eq_castLE _ (Nat.succ_le_succ hi)]
        change Ideal.map ((s.ρ.comp s.φ).comp σ.δ) _ = _
        rw [← Ideal.map_map, ← Ideal.map_map, Ideal.map_eq_bot_iff_le_ker, s.ker]
        refine Ideal.map_mono ?_
        obtain e | l := (show j.succ ≤ (Fin.last (k + 1)).castLE (Nat.succ_le_succ hi) from Nat.succ_le_succ lo).eq_or_lt
        · rw [← e]; exact le_sup_left
        · exact le_sup_of_le_right (Ideal.map_mono (le_biSup (S.GlobalCharacterIdeal O) l)))
      rw [e w hw ⟨g, hg.1⟩ hg]
      exact mul_mem (ih (by omega) _ (Sh.head_trunc _) o') (sub_mem (one_mem _) (mul_mem ⟨.C (σ.δ _), Polynomial.map_C _⟩ ⟨.X, Polynomial.map_X _⟩))
  obtain ⟨Q, e⟩ := key (n + 1) j.2.le le_rfl ((σ.δ.map s.φ).map s.ρ) (Sh.head_self _).symm o
  rw [(L _).hecke_map _ _ s.sheet.on.near o w hw] at e
  refine ⟨(Q - (1 - Polynomial.X) ^ (n + 2)).coeff i, Ideal.ker_le_comap s.ρ ((RingHom.sub_mem_ker_iff _).2 ?_)⟩
  simp only [← Polynomial.coeff_map, Polynomial.map_map]
  congr 1; simp [← e]

theorem isUnit_iff {d} : d ∉ 𝔤.comap σ.π ↔ IsUnit (a.f d) := by rw [← a.centre]; exact not_not

theorem continues_base (b) : a.Continues s (s.φ b) (a.f b) := fun _ => ⟨1, (isUnit_iff a).2 (by simp), b, by simp, by simp⟩

variable {a s}

theorem continues_op {x y r t} (h : a.Continues s x r) (k : a.Continues s y t) : a.Continues s (x + y) (r + t) ∧ a.Continues s (x * y) (r * t) := forall_and.1 fun m => by
  obtain ⟨d, u, b, h₁, h₂⟩ := h m
  obtain ⟨d', u', b', k₁, k₂⟩ := k m
  have un : d * d' ∉ 𝔤.comap σ.π := by rw [isUnit_iff a] at u u' ⊢; exact map_mul a.f d d' ▸ u.mul u'
  have key {Y : Type} [CommRing Y] {g : σ.B →+* Y} {I : Ideal Y} {x y} (h : g d * x - g b ∈ I) (k : g d' * y - g b' ∈ I) :
      g (d * d') * (x + y) - g (d' * b + d * b') ∈ I ∧ g (d * d') * (x * y) - g (b * b') ∈ I := by
    simp only [← Ideal.Quotient.eq, map_mul, map_add] at h k ⊢
    rw [← h, ← k]; constructor <;> ring
  exact ⟨⟨_, un, _, (key h₁ k₁).1, (key h₂ k₂).1⟩, _, un, _, (key h₁ k₁).2, (key h₂ k₂).2⟩

theorem continues_sub {x y r} {z : ℤ} (h : a.Continues s x r) (e : y = x - z) : a.Continues s y (r - z) := by
  simpa [e, sub_eq_add_neg] using (continues_op h (continues_base a s (-z))).1

theorem subst (H : IsReal Pa Th) (sm : a.Smooth s) (iff : ∀ (m : ℕ) b, s.φ b ∈ s.𝔪 ^ m ↔ a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m) {m : ℕ} {w : Fin m → Place p} {i φ}
    (h : Th.IsSubst (σ.δ.map s.φ) w i φ) (r : Fin m → a.R) (c : ∀ k, a.Continues s (φ (.X k)) (r k)) :
    ∃ U : P p m →+* a.R, (∀ k, U (.X k) = r k) ∧ (∀ x, a.Continues s (φ x) (U x)) ∧ (p : a.R) ∈ maximalIdeal a.R := by
  have := isSheet_noetherian H.partI σ.large s.sheet
  have := sm.eis_regular
  replace iff := iff 1
  simp only [pow_one] at iff
  have ne : a.X (n + 2) ⊔ a.𝔧 ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have le : s.𝔪 ≤ maximalIdeal _ := le_maximalIdeal fun e => (Ideal.ne_top_iff_one _).1 ne (by simpa [e] using iff 1)
  have p₁ : (p : s.X) ∈ s.𝔪 := by simp [Spot.Seed.𝔪, Ideal.mem_span_singleton]
  have p₂ : (p : a.R) ∈ a.X (n + 2) ⊔ a.𝔧 := by simpa [p₁] using iff p
  have eis : (S.eis O _).map (σ.δ.map s.φ) ≤ maximalIdeal _ := by
    rw [Fld.Lev.eis, Ideal.map_sup, Ideal.map_iSup, Ideal.map_span, Set.image_singleton, map_natCast]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 (le p₁)) (iSup_le s.sheet.on.near.map_globalCharacterIdeal_le_of_near)
  choose b hb using fun k => hecke_mod s H.partI (h.notMem k) (i k)
  simp only [← h.var] at hb
  obtain ⟨u, e, hu⟩ := exists_lift s.φ Ideal.IsPrime.ne_top' (le p₁) φ (fun x => (h.eis x).elim fun y m => ⟨σ.δ y, eis m⟩) b fun k => le (hb k)
  replace hu := congr_mod (I := s.𝔪) (le p₁) φ (s.φ.comp u) (by simpa only [RingHom.comp_apply, e] using hb) hu
  choose d un t c₁ c₂ using c
  have K (k l) : s.φ (d k (l + 1) * u (.X k) - t k (l + 1)) ∈ s.𝔪 := by
    simpa [mul_sub] using sub_mem (Ideal.pow_le_self l.succ_ne_zero (c₁ k (l + 1))) (s.𝔪.mul_mem_left (s.φ (d k (l + 1))) (hu (.X k)))
  have hr (k) : r k - a.f (u (.X k)) ∈ a.X (n + 2) ⊔ a.𝔧 := (Ideal.unit_mul_mem_iff_mem _ ((isUnit_iff a).1 (un k 1))).1 (by
    have := c₂ k 1
    rw [pow_one] at this
    simpa [mul_sub] using sub_mem this ((iff _).1 (K k 0)))
  obtain ⟨U, v, hU⟩ := exists_lift (.id a.R) ne p₂ (a.f.comp u) (fun x => ⟨a.f (u x), by simp⟩) r fun k => sub_mem_comm_iff.1 (hr k)
  refine ⟨U, v, fun x l => ?_, le_maximalIdeal ne p₂⟩
  obtain ⟨d', un', b', F⟩ := exists_frac ((IsUnit.submonoid a.R).comap a.f) (K := s.𝔪.comap s.φ) (by simpa using p₁) u (fun k => ⟨d k (l + 1), (isUnit_iff a).1 (un k _)⟩)
    (t · (l + 1)) (K · l) l x
  refine ⟨d', (isUnit_iff a).2 un', b', Ideal.pow_le_pow_right l.le_succ ?_, sup_le_sup_left (Ideal.pow_le_pow_right (I := a.𝔧) l.le_succ) (a.X (n + 2)) ?_⟩
  · exact F s.φ φ s.𝔪 _ le_rfl le_rfl (fun d u y => primary s H.partI fun m => ne (Ideal.eq_top_of_isUnit_mem _ ((iff d).1 m) u)) hu (c₁ · _)
  refine F a.f U (a.X (n + 2) ⊔ a.𝔧) _ (fun b => (iff b).1) ?_ (fun d u y => (Ideal.unit_mul_mem_iff_mem _ u).1) (fun x => sub_mem_comm_iff.1 (hU x)) fun k => by rw [v]; exact c₂ k _
  simpa only [← Ideal.map_pow, Ideal.comap_map_quotientMk] using Ideal.le_comap_pow (Ideal.Quotient.mk (a.X (n + 2))) (K := a.𝔧.map (Ideal.Quotient.mk (a.X (n + 2)))) (l + 1)

end ArtinAllFields.CyclicPatchedModules.AdicRationalitySubstitution

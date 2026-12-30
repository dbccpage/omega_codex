import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.LowerCocycleExtension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

include p in
theorem surj_of_res {σ Q : Type} [CommRing Q] [Algebra O Q] [IsCNL Q] (ρ : Ser O σ →ₐ[O] Q) [IsLocalHom ρ]
    (h : ∀ q, ∃ a : O, q - algebraMap O Q a ∈ (maximalIdeal (Ser O σ)).map ρ) : Function.Surjective ρ := by
  have fg : (Submodule.span Q (ρ '' (maximalIdeal (Ser O σ) : Set _))).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  choose u hu eu using fun x : s => hs x.2
  have := Rep.isCompleteNoetherianLocal_series_of_finite (p := p) (O := O) (σ := s)
  obtain ⟨G, hG⟩ := AnalyticLocalRing.ex (O := O) u hu
  suffices Function.Surjective (ρ.comp G).toRingHom from Function.Surjective.of_comp (g := G) this
  let J := (maximalIdeal _).map (ρ.comp G).toRingHom
  have le : J ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 fun x m u => m ((u.of_map ρ (G x)).of_map G x)
  have ge : (maximalIdeal (Ser O σ)).map ρ ≤ J := e.le.trans (Submodule.span_le.2 fun x hx => by
    have := Ideal.mem_map_of_mem (ρ.comp G).toRingHom (Ser.X_mem (O := O) (⟨x, hx⟩ : s))
    have e : (ρ.comp G).toRingHom (Ser.X O ⟨x, hx⟩) = x := by simp [hG, eu]
    rwa [e] at this)
  have : IsHausdorff J Q := ⟨fun x k => IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal Q) Q) x fun n =>
    (k n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono le n))⟩
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ (Ideal.Quotient.mk_surjective.forall.2 fun y => ?_)
  obtain ⟨c, a⟩ := h y
  exact ⟨algebraMap O _ c, (Ideal.Quotient.eq.2 (by rw [show (ρ.comp G).toRingHom (algebraMap O _ c) = algebraMap O Q c from (ρ.comp G).commutes c]; exact ge a)).symm⟩

theorem fn_zero {R B : Type} [CommRing R] [CommRing B] {φ : R →+* B} {I : Ideal R} {Λ : R → B} (h : Smo.Fn φ I Λ) : Λ 0 = 0 := by
  simpa using h.mul 0 0 I.zero_mem

theorem fn_cont {R B T : Type} [CommRing R] [CommRing B] [TopologicalSpace T] [IsLocalRing B] {IA I : Ideal R} [IsCNL (R ⧸ IA)] (l : IA ≤ I)
    (φ : R ⧸ IA →+* B) [IsLocalHom φ] {Λ : R → B} (h : Smo.Fn (φ.comp (Ideal.Quotient.mk IA)) I Λ) (z : ∀ x ∈ IA, Λ x = 0)
    {x : T → R} (m : ∀ t, x t ∈ I) (c : IsCont (R ⧸ IA) fun t => Ideal.Quotient.mk IA (x t)) : IsCont B fun t => Λ (x t) := by
  let _ := φ.toAlgebra
  let J : Submodule (R ⧸ IA) (R ⧸ IA) := I.map (Ideal.Quotient.mk IA)
  have ex (y : J) : ∃ r ∈ I, Ideal.Quotient.mk IA r = y := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 y.2
  choose r hr er using ex
  have key {a b} (ha : a ∈ I) (hb : b ∈ I) (e : Ideal.Quotient.mk IA a = Ideal.Quotient.mk IA b) : Λ a = Λ b := by
    have k := Ideal.Quotient.eq.1 e
    have := h.add b hb _ (l k)
    rwa [add_sub_cancel, z _ k, add_zero] at this
  let L : J →ₗ[R ⧸ IA] B :=
    { toFun := fun y => Λ (r y)
      map_add' := fun a b => by rw [← h.add _ (hr a) _ (hr b)]; exact key (hr _) (add_mem (hr a) (hr b)) (by simp [er])
      map_smul' := fun a b => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact (key (hr _) (I.mul_mem_left a (hr b)) (by simp [er])).trans (h.mul a _ (hr b)) }
  have c' : IsCont (R ⧸ IA) fun t => (⟨Ideal.Quotient.mk IA (x t), Ideal.mem_map_of_mem _ (m t)⟩ : J) :=
    .of_injective J.subtype J.injective_subtype c
  exact ((c'.map L).extend (IsCont.jacobson_le φ)).congr fun t => key (hr _) (m t) (er _)

theorem add_tors {E : ImagQuad p} {F : Fld E} {v : F.Prime} {B : Type} [CommRing B] [IsCNL B] [IsDomain B] [Algebra O B] (hp : (p : B) ∈ maximalIdeal B)
    (p0 : (p : B) ≠ 0) {ψ : Dec v → B} (add : ∀ g h, ψ (g * h) = ψ g + ψ h) (c : IsCont B ψ) {g : Dec v} (h : ↑g ∈ Tors v) : ψ g = 0 := by
  let i : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  obtain ⟨x, rfl⟩ : ∃ x, i x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  have k : toCl v.D Set.univ (x ^ m) = 1 := by rw [map_pow, ← cl_coe]; exact e
  let Ψ : Dec v →* Multiplicative B := .mk' (fun g => .ofAdd (ψ g)) fun a b => congrArg _ (add a b)
  have z : ψ (i (x ^ m)) = 0 := Rep.krull fun a => by
    let K := maximalIdeal B ^ (a + 1)
    have : Fact (K ≠ ⊤) := Rep.pow_ne a
    have := Rep.localQuot (K := K)
    have := Rep.localMk (K := K)
    let _ : TopologicalSpace (Multiplicative (B ⧸ K)) := ⊥
    have : DiscreteTopology (Multiplicative (B ⧸ K)) := ⟨rfl⟩
    have lc := Rep.smooth (Rep.nil_quot (K := K) le_rfl) (c.localHom (Ideal.Quotient.mk K))
    let f : Dec v →ₜ* Multiplicative (B ⧸ K) :=
      ⟨.mk' (fun g => .ofAdd (Ideal.Quotient.mk K (ψ g))) fun a b => by rw [add, map_add]; rfl, (lc.comp Multiplicative.ofAdd).continuous⟩
    have := clKer_le_comap_open (S := Set.univ) (f.comp i) ⟨⊥, isOpen_discrete _⟩
      ⟨a + 1, fun b => show b ^ p ^ (a + 1) = 1 by
        apply Multiplicative.toAdd.injective
        have : ((p ^ (a + 1) : ℕ) : B ⧸ K) = 0 := by
          rw [← map_natCast (Ideal.Quotient.mk K), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]; exact Ideal.pow_mem_pow hp _
        rw [toAdd_pow, nsmul_eq_mul, this, zero_mul]; rfl⟩ (by simp) ((QuotientGroup.eq_one_iff _).1 k)
    rw [map_zero]
    exact this
  have w : ψ (i (x ^ m)) = m * ψ (i x) := by
    have := congrArg Multiplicative.toAdd (map_pow Ψ (i x) m)
    rw [map_pow i]
    simpa [Ψ] using this
  have m1 : (m : B) ≠ 0 := by
    obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' p (Fact.out : p.Prime).ne_one
    have u : IsUnit (b : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb))
    have := u.map ((algebraMap O B).comp (padicIntHom p O))
    rw [map_natCast] at this
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ p0) this.ne_zero
  exact (mul_eq_zero.1 (w.symm.trans z)).resolve_left m1

theorem exists_eps_ne (D : Setting p) (v : WildPrime D.K) {B : Type} [CommRing B] [IsDomain B] (ψ : ℤ_[p] →+* B) (p0 : (p : B) ≠ 0) :
    ∃ g : Dec v.1, ψ (D.K.ε g.1) ≠ 1 := by
  obtain ⟨x, m, e⟩ := D.exists_witness (w := v.1.place) v.2
  refine ⟨⟨x, m⟩, fun k => pow_ne_zero D.a p0 ?_⟩
  have e : (D.K.ε x : ℤ_[p]) = 1 + p ^ D.a := e
  simpa [e] using k

end ArtinAllFieldsProofs.TwoFlagLocus.L

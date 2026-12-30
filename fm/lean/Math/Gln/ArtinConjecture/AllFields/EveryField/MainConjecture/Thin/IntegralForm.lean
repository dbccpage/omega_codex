import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Form
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing Function
open scoped Classical
variable {p n : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] [IsCNL B] {D : Setting p} {S : D.K.Lev} {P : Pl D Empty n B}

theorem wp_eq {u v : WildPrime D.K} {g} (m : g ∈ D.K.G) (e : g • v.1.place = u.1.place) : u = v := Subtype.ext (by simpa using D.K.prime_eq_iff.2 ⟨g, m, e⟩)

variable (D) in
theorem exists_wp {w} (h : w ∈ pPlaces p) : ∃ v : WildPrime D.K, ∃ g ∈ D.K.G, g • v.1.place = w :=
  ⟨⟨D.K.prime w, by rw [Wild, ← D.K.mover_smul]; exact ((wildLev D.K).smul_mem_iff (D.K.mover_mem w)).2 h⟩, _, inv_mem (D.K.mover_mem w), inv_smul_eq_iff.2 (D.K.mover_smul w).symm⟩

theorem exists_conj {v : D.K.Prime} {γ g} (m : γ ∈ D.K.G) (h : g ∈ (γ • v.place).D ⊓ D.K.G) : ∃ d : Dec v, γ * d.1.1 * γ⁻¹ = g :=
  ⟨⟨⟨γ⁻¹ * g * γ, mul_mem (mul_mem (inv_mem m) h.2) m⟩, Place.mem_D_smul.1 h.1⟩, by simp [mul_assoc]⟩

omit [IsCNL B] in
theorem near_iff {𝔞 : Ideal B} {y : Mat n B} : (∀ i k, (y - 1) i k ∈ 𝔞) ↔ y.map (Ideal.Quotient.mk 𝔞) = 1 := by
  rw [← Matrix.map_one (Ideal.Quotient.mk 𝔞) (map_zero _) (map_one _), ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq.symm

theorem Good.exists_rep (h : Good S P) : ∃ Z : MC.Rep p n B, MC.IsRep D.E D.K.G S.set Z ∧ Z.t = P.t ∧ Z.x = P.r ∧
    ∀ v : WildPrime D.K, Z.j v.1.place = (P.j v).y ∧ ∀ g : Dec v.1, Z.δ v.1.place g.1 = P.δ v g := by
  have (w) (m : w ∈ pPlaces p) : ∃ (j : Mat n B) (δ : 𝔾 p → Fin (n + 1) → B) (v : WildPrime D.K), ∃ γ ∈ D.K.G, γ • v.1.place = w ∧ (v.1.place = w → γ = 1) ∧
      j = triangularAlgebraMul P.t (P.r γ) (P.j v).y ∧ ∀ d : Dec v.1, δ (γ * d.1.1 * γ⁻¹) = P.δ v d := by
    obtain ⟨v, γ, m, e, o⟩ : ∃ v : WildPrime D.K, ∃ γ ∈ D.K.G, γ • v.1.place = w ∧ (v.1.place = w → γ = 1) := by
      obtain ⟨v, γ, m, e⟩ := exists_wp D m
      by_cases q : v.1.place = w
      exacts [⟨v, 1, one_mem _, by simpa, fun _ => rfl⟩, ⟨v, γ, m, e, (q · |>.elim)⟩]
    have : Injective fun d : Dec v.1 => γ * d.1.1 * γ⁻¹ := fun a b e => by simpa using e
    exact ⟨_, _, v, γ, m, e, o, rfl, this.extend_apply (P.δ v) 1⟩
  choose! j δ H using this
  have mul {a b} (x : a ∈ D.K.G) (y : b ∈ D.K.G) : P.r (a * b) = triangularAlgebraMul P.t (P.r a) (P.r b) := by
    simpa [Pl.mul, dmul_zero_exp_eq_omul] using h.pl.mul_K D.K_le_F ⟨a, x⟩ ⟨b, y⟩
  have sm (g i k) : (P.r g - 1) i k ∈ maximalIdeal B := h.small (.inr (.inr (g, i, k)))
  refine ⟨⟨P.t, P.r, j, δ⟩, ⟨fun j => h.small (.inl (.loc (.t j))), fun g _ => sm g, fun w m => near_iff.2 ?_, fun _ a _ b => mul a b, h.pl.cont_K D.K_le_F,
    fun w n g m => h.pl.unr ⟨g, m.2⟩ ⟨w, n, m.1⟩, fun w m g hg => ?_, fun w m g hg t i => ?_⟩, rfl, rfl, fun u => ?_⟩ <;> dsimp only
  · obtain ⟨v, γ, -, -, -, e, -⟩ := H w m
    rw [e, map_orderMul, near_iff.1 (sm γ), one_orderMul]
    exact near_iff.1 fun i k => h.small (.inl (.j v (.y i k)))
  · obtain ⟨u, γ', m', e', -, j', δ'⟩ := H (g • w) (((wildLev D.K).smul_mem_iff hg).2 m)
    obtain ⟨v, γ, m, e, j₀, same⟩ : ∃ v : WildPrime D.K, ∃ γ ∈ D.K.G, γ • v.1.place = w ∧ j w = triangularAlgebraMul P.t (P.r γ) (P.j v).y ∧ (g ∈ w.D → γ = γ') := by
      by_cases q : g • w = w
      · exact ⟨u, γ', m', e'.trans q, q ▸ j', fun _ => rfl⟩
      · obtain ⟨v, γ, m, e, -, j, -⟩ := H w m
        exact ⟨v, γ, m, e, j, (q · |>.elim)⟩
    have mem := mul_mem (inv_mem m') (mul_mem hg m)
    have fix : (γ'⁻¹ * (g * γ)) • v.1.place = u.1.place := by rw [mul_smul, mul_smul, e, ← e', inv_smul_smul]
    obtain rfl := wp_eq mem fix
    obtain ⟨d, hd⟩ : ∃ d : Dec u.1, g * γ = γ' * d.1.1 := ⟨⟨⟨_, mem⟩, fix⟩, by simp⟩
    have fr := h.pl.frame u d
    rw [Pl.mul, dmul_zero_exp_eq_omul] at fr
    refine ⟨(P.c u d).y, ?_, by rw [j₀, j', ← orderMul_assoc, ← mul hg m, hd, mul m' d.1.2, orderMul_assoc, fr, orderMul_assoc], fun q i => ?_⟩
    · convert h.tri u d using 2
      rw [up, decide_eq_decide, ← e]
      have st := (D.E.isPrimeSet_P le_rfl).stable
      exact ⟨fun a => by simpa using st γ⁻¹ (D.K.le (inv_mem m)) _ a, st γ (D.K.le m) _⟩
    · rw [h.chr, ← δ', ← hd, same q, mul_inv_cancel_right, Place.mem_D.1 q]
  · obtain ⟨v, γ, mγ, rfl, -, -, e⟩ := H w m
    have k : ∀ x ∈ (γ • v.1.place).D ⊓ D.K.G, γ⁻¹ * x * γ⁻¹⁻¹ ∈ v.1.D := fun x hx => by
      obtain ⟨d, rfl⟩ := exists_conj mγ hx
      exact Set.mem_of_eq_of_mem (by group) (show d.1.1 ∈ (v.1.D : Set (𝔾 p)) from ⟨d.2, d.1.2⟩)
    have : IsOfFinOrder (Cl.conj (S := .univ) (T := .univ) _ k (fun _ _ => Set.mem_univ _) _) := MonoidHom.isOfFinOrder _ t
    rw [Cl.conj_cl _ _ hg] at this
    obtain ⟨d, rfl⟩ := exists_conj mγ hg
    rw [e]
    exact h.pl.δ_tors v d i ⟨d.2, by convert this using 2; group⟩
  · obtain ⟨v, γ, m, e, o, j, δ⟩ := H _ u.2
    obtain rfl := wp_eq m e
    obtain rfl := o rfl
    exact ⟨by rw [j, h.pl.junk 1 (by simp), one_orderMul], fun g => by simpa using δ g⟩

theorem zForm {𝔓} (h : 𝔓 ∈ (conditionSolutionIdeal O (0 : Exp Empty n) D.F {} S).minimalPrimes) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (_ : Algebra ℤ_[p] R) (P : Pl D Empty n R) (Z : _), IsZForm S 𝔓 P Z := by
  obtain ⟨A, _, _, _, f₀, U₀⟩ := exists_univ n ℤ_[p] S
  obtain ⟨B, _, _, _, f, U⟩ := exists_univ n O S
  obtain ⟨φ, x, H⟩ := U₀.components U
  obtain ⟨π, (hπ : ∀ x, π (f x) = _)⟩ := exists_factor (π := f.toRingHom) U.onto (Ideal.Quotient.mk 𝔓) (U.ker.le.trans (h.1.2.trans Ideal.mk_ker.ge))
  have k : (RingHom.ker π).comap f.toRingHom = 𝔓 := by ext; simp [hπ, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨min, dim⟩ := H (RingHom.ker π) ((min_comap (π := f.toRingHom) U.onto).1 (by rw [k]; rwa [← U.ker] at h))
  have := min.1.1
  obtain ⟨R, _, dom, _, q, s, kq⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℤ_[p] R) (q : A →ₐ[ℤ_[p]] R), Surjective q ∧
      RingHom.ker q.toRingHom = (RingHom.ker π).comap φ :=
    ⟨A ⧸ (RingHom.ker π).comap φ, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ _ _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have cnl := isCNL_of_surjective_of_nontrivial q.toRingHom s
  have su : Surjective (q.comp f₀) := s.comp U₀.onto
  have := local_onto su
  have := local_alg (q.comp f₀)
  have G := (good_iff (S := S) (q.comp f₀)).1 fun r m => (congrArg q (U₀.ker.ge m)).trans (map_zero q)
  have e : q.comp f₀ = ((uP _ D Empty n).map (q.comp f₀)).hom ℤ_[p] := Ser.hom_ext _ _ fun c => by rw [Pl.hom, Ser.ev_X G.small, co_uP]
  obtain ⟨Z, rep, t, r, j⟩ := G.exists_rep
  obtain ⟨ψ, (hψ : ∀ x, ψ (q x) = _)⟩ := exists_factor (π := q.toRingHom) s (π.comp φ) kq.le
  rw [← kq] at min dim
  refine ⟨R, _, cnl, dom, ‹_›, _, Z, G.small, by rwa [← e], ⟨ψ, (injective_iff_map_eq_zero _).2 (s.forall.2 fun a z => kq.ge ((hψ a).symm.trans z)),
    Pl.co_inj.2 fun c => ?_⟩, ?_, ?_, rep, t, r, j⟩
  · rw [Pl.co_map, co_uP, Pl.co_map, uP, Pl.co_of, ← hπ, ← x]; exact hψ _
  · rw [← e, ← U₀.ker]; exact (min_comap (π := f₀.toRingHom) U₀.onto).2 min
  · rwa [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := q.toRingHom) s),
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := π) (Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨_, hπ x⟩))] at dim

end ArtinAllFields.EF.MC.ThinLocus

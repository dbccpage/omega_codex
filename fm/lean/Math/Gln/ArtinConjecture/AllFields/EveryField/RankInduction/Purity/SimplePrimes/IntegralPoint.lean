import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.SimplePrimes.IntegralClosure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.Factorisation
noncomputable section
open scoped ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
open IsLocalRing Polynomial Function
open ArtinSoluble.CA (IsCNL)
open Pat (OO)
variable {p n a c : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {k O R ρ : Type} [Field k] [CommRing O] [IsCNL O] [CommRing R] {M : Subring k}

theorem poly_in {x : Fin (n + 1) → k} (h : ∀ i, x i ∈ M) : HasCoeffsIn₄ M (poly x) := fun l => by
  rw [poly, finsetSum_coeff]
  exact sum_mem fun i _ => by rw [coeff_C_mul_X_pow]; split_ifs; exacts [h i, zero_mem _]
theorem Q_in {g : 𝕋 O F n →+* k} (h : ∀ z, g z ∈ M) (v) : HasCoeffsIn₄ M (((uT O F n).map g).Q v) := fun l => by
  rw [Dat.Q, coeff_add, coeff_X_pow]
  exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (poly_in (fun _ => h _) l)

theorem map_roots {R' : Type} [CommRing R'] (φ : R →+* R') (x : Fin n → R) : (∏ i, (X - C (x i - 1))).map φ = ∏ i, (X - C (φ (x i) - 1)) := by simp [Polynomial.map_prod]

structure Side (g₀ : 𝕋 O F n →+* k) (c : ℕ) (g : 𝕋 O F a →+* k) : Prop where
  w : ∃ z, g₀ z = g (uT O F a).w
  δ : ∀ v x i, g₀ ((uT O F n).δ v x (sh c i)) = g ((uT O F a).δ v x i)
  η : ∀ v (i : Fin _), (poly (((uT O F n).map g₀).η v) %ₘ ((uT O F a).map g).Q v).coeff i = g (Ser.X O (.η v i))

theorem Q_coeff (g : 𝕋 O F n →+* R) (v) (i : Fin _) : (((uT O F n).map g).Q v).coeff i = g (Ser.X O (.a v i)) := by
  rw [Dat.Q, coeff_add, coeff_X_pow, if_neg i.2.ne, zero_add, Summands₂.coeff_poly]; rfl

theorem Side.mem {g₀ : 𝕋 O F n →+* k} {g : 𝕋 O F a →+* k} (s : Side g₀ c g) (h₀ : ∀ z, g₀ z ∈ M) (x : TCo F a)
    (h : ∀ v i, x = .a v i ∨ x = .η v i → HasCoeffsIn₄ M (((uT O F a).map g).Q v)) : g (Ser.X O x) ∈ M := by
  rcases x with (_ | ⟨v, x, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · exact s.w.elim fun z e => show g (uT O F a).w ∈ M from e ▸ h₀ z
  · rw [← add_mem_cancel_left M.one_mem, ← g.map_one, ← g.map_add]; exact show g ((uT O F a).δ v x i) ∈ M from s.δ v x i ▸ h₀ _
  · rw [← s.η]; exact ((h v i (.inr rfl)).div (Summands₂.mon_Q ..).monic (poly_in fun _ => h₀ _)).2 _
  · rw [← Q_coeff]; exact h v i (.inl rfl) _

variable {C : Cut n} {g : C.𝕋₃ O F →+* k} (pr : C.prod ⊥ (.span {(uT O F _).w}) ≤ RingHom.ker g)
include pr

theorem sides : Side (g.comp (C.in₀ O F).toRingHom) C.c (g.comp (C.in₁ O F).toRingHom) ∧ Side (g.comp (C.in₀ O F).toRingHom) C.c' (g.comp (C.in₂ O F).toRingHom) ∧
    ∀ v, ((uT O F _).map (g.comp (C.in₀ O F).toRingHom)).Q v = ((uT O F _).map (g.comp (C.in₁ O F).toRingHom)).Q v * ((uT O F _).map (g.comp (C.in₂ O F).toRingHom)).Q v := by
  have z {r} (h : C.Eqn (((uT O F _).map (C.in₀ O F)).map g) (((uT O F _).map (C.in₁ O F)).map g) (((uT O F _).map (C.in₂ O F)).map g) r) : r = 0 := by
    obtain ⟨r, e, rfl⟩ := Summands₂.eqn_lift C g h
    exact pr (Ideal.mem_sup_right (Ideal.subset_span e))
  have w : g (C.in₂ O F (uT O F _).w) = 0 := pr (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))))
  exact ⟨⟨⟨(uT O F n).w, sub_eq_zero.1 (z .w)⟩, fun v x i => sub_eq_zero.1 (z (.δ v x i)), fun v i => sub_eq_zero.1 (z (.η v i))⟩,
    ⟨⟨0, (RingHom.map_zero _).trans w.symm⟩, fun v x i => sub_eq_zero.1 (z (.δ' v x i)), fun v i => sub_eq_zero.1 (z (.η' v i))⟩,
    fun v => sub_eq_zero.1 (ext fun i => z (.Q v i))⟩

theorem X_mem (h₀ : ∀ z, g.comp (C.in₀ O F).toRingHom z ∈ M) (h : ∀ v, HasCoeffsIn₄ M (((uT O F _).map (g.comp (C.in₂ O F).toRingHom)).Q v)) : ∀ x, g (Ser.X O x) ∈ M := by
  obtain ⟨s₁, s₂, m⟩ := sides pr
  have ev {σ : Type} (j : σ → TCo F n ⊕ TCo F C.k ⊕ TCo F C.k') (i) (h : g (Ser.ev O (fun i => Ser.X O (j i)) (Ser.X O i)) ∈ M) : g (Ser.X O (j i)) ∈ M := by
    rwa [Ser.ev_X fun i => Ser.X_mem (j i)] at h
  rintro (x | x | x)
  exacts [ev .inl x (h₀ _), ev (.inr ∘ .inl) x (s₁.mem h₀ x fun v _ _ => (h v).cancel (Summands₂.mon_Q ..).monic (Q_in h₀ v) ((m v).trans (mul_comm ..))),
    ev (.inr ∘ .inr) x (s₂.mem h₀ x fun v _ _ => h v)]

theorem integral (z) : (g.comp (C.in₀ O F).toRingHom).IsIntegralElem (g z) := by
  obtain ⟨M, e, h₀, h⟩ := exists_subring_integralElem (g.comp (C.in₀ O F).toRingHom)
  have := X_mem pr h₀ fun v => h _ _ (Summands₂.mon_Q (uT O F n) v).monic (Summands₂.mon_Q ..).monic (by rw [← Summands₂.Q_map, (sides pr).2.2]; exact dvd_mul_left ..)
  exact (e _).1 (mem_of_vars g (C.in₀ O F) (.id O _) M h₀ this (fun i => (e _).1 (this i)) z)

theorem vars_mem (h₀ : ∀ z, g.comp (C.in₀ O F).toRingHom z ∈ M) (Ψ : Ser O ρ →ₐ[O] C.𝕋₃ O F) (h : ∀ i, g (Ψ (Ser.X O i)) ∈ M) (z) : g (Ψ z) ∈ M :=
  mem_of_vars g (C.in₀ O F) Ψ M h₀ h (fun _ => integral pr _) z

theorem level_mem (h₀ : ∀ z, g.comp (C.in₀ O F).toRingHom z ∈ M) (rel : rel₀ O n S ≤ RingHom.ker (g.comp (C.in₀ O F).toRingHom))
    (h : ∀ v : TamePrime F, v.1 ∈ S.primes → HasCoeffsIn₄ M (((uT O F _).map (g.comp (C.in₁ O F).toRingHom)).Q v)) {x : TCo F C.k'} (hx : ∀ v i, x = .a v i → v.1 ∈ S.primes) :
    g (C.in₂ O F (Ser.X O x)) ∈ M := by
  by_cases! k : ∀ v i, x = .η v i → v.1 ∈ S.primes
  · exact (sides pr).2.1.mem h₀ x fun v i e => (h v (e.elim (hx v i) (k v i))).cancel (Summands₂.mon_Q ..).monic (Q_in h₀ v) ((sides pr).2.2 v)
  obtain ⟨v, i, rfl, m⟩ := k
  have : g (C.in₂ O F (Ser.X O (.η v i))) = 0 := (HeckePoints₂.rel₀_parts pr rel).2 <| by
    simp only [rel₀, Ser.cut, Submodule.mem_iInf]; exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
  exact this ▸ zero_mem _

theorem descend [IsCNL R] [CharZero (ResidueField R)] {φ : R →+* k} (inj : Injective φ) {G : 𝕋 O F n →+* R} (s : C.𝕋₃ O F →+* ResidueField R) (ι : Ser O ρ →ₐ[O] 𝕋 O F C.k')
    (e₀ : g.comp (C.in₀ O F).toRingHom = φ.comp G) (res : ∀ z, residue R (G z) = s (C.in₀ O F z)) (rel : rel₀ O n S ≤ RingHom.ker (g.comp (C.in₀ O F).toRingHom))
    (var : ∀ j, ∃ x, ι (Ser.X O j) = Ser.X O x ∧ ∀ v i, x = .a v i → v.1 ∈ S.primes) {J} (hJ : RingHom.ker (s.comp (C.in₂ O F).toRingHom) = J)
    (fin : ((Ideal.Quotient.mk J).comp ι.toRingHom).Finite)
    (sp : ∀ v : TamePrime F, v.1 ∈ S.primes → ∃ Q : R[X], ((uT O F _).Q v).map (g.comp (C.in₁ O F).toRingHom) = Q.map φ ∧ ((uT O F _).Q v).map (s.comp (C.in₁ O F).toRingHom) = Q.map (residue R))
    (H : ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (ψ : ResidueField R →+* κ) (g' : C.𝕋₃ O F →+* κ), RingHom.ker g ≤ RingHom.ker g' → (∀ z, g' (C.in₀ O F z) = ψ (s (C.in₀ O F z))) →
      (∀ v i, v.1 ∈ S.primes → g' (C.in₁ O F ((uT O F _).a v i)) = ψ (s (C.in₁ O F ((uT O F _).a v i)))) → g' = ψ.comp s ∧ J ≤ RingHom.ker (g.comp (C.in₂ O F).toRingHom)) :
    ∃ g₃ : C.𝕋₃ O F →+* R, φ.comp g₃ = g ∧ (∀ z, residue R (g₃ z) = s z) ∧ J ≤ RingHom.ker (g.comp (C.in₂ O F).toRingHom) := by
  obtain ⟨κ, _, _, _, ψ, g', sp', hen⟩ := exists_special φ g fun z => (e₀ ▸ integral pr z).of_comp
  obtain ⟨rfl, le⟩ := H κ ψ g' (fun z h => by simpa using sp' z 0 (by rwa [map_zero])) (fun z => by rw [sp' (C.in₀ O F z) (G z) (RingHom.congr_fun e₀ z), res]) fun v i m => by
    obtain ⟨Q, a, b⟩ := sp v m
    replace a := congrArg (coeff · i) a
    replace b := congrArg (coeff · i) b
    simp only [← Summands₂.Q_map, Q_coeff] at a b
    rw [coeff_map] at a b
    exact (sp' _ _ a).trans (congrArg ψ b.symm)
  have h₀ (z) : g.comp (C.in₀ O F).toRingHom z ∈ φ.range := ⟨_, (RingHom.congr_fun e₀ z).symm⟩
  have fr := vars_mem pr h₀ ((C.in₂ O F).comp ι) fun j => by
    obtain ⟨x, e, hx⟩ := var j
    rw [AlgHom.comp_apply, e]
    exact level_mem pr h₀ rel (fun v m l => (sp v m).elim fun Q h => by rw [Summands₂.Q_map, h.1, coeff_map]; exact ⟨_, rfl⟩) hx
  have h₂ (t) : g.comp (C.in₂ O F).toRingHom t ∈ φ.range := hen (C.in₂ O F).toRingHom ι.toRingHom J fin le (fun t h => hJ.le ((map_eq_zero ψ).1 h)) fr t ⟨_, rfl⟩
  obtain ⟨g₃, e⟩ := exists_fac inj (g := g) (vars_mem pr h₀ (.id O _) (X_mem pr h₀ (Q_in h₂)))
  exact ⟨g₃, e, fun z => ψ.injective (sp' z _ (RingHom.congr_fun e z).symm).symm, le⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes

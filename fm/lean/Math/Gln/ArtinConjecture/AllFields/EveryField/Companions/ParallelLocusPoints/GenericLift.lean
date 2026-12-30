import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.InnerPoint
namespace ArtinAllFields.EF.Companions₂.ParallelLocusPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function LocalAtP LocalAtP.JetLifting
open RingHom (ker)
variable {p n : ℕ} [Fact p.Prime] {O Z Z' : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev}
  [CommRing Z] [Algebra O Z] [IsCNL Z] [CommRing Z'] [Algebra O Z'] [IsCNL Z'] {𝔮 : Ideal (𝒰 O D.K n)}

theorem gen_lift [IsDomain Z] [IsDomain Z'] (h : Based S) (f : PlainUniversalRing O D Empty n →ₐ[O] Z) (_ : IsLocalHom f) (g : JetLifting.Good S (ker f)) (π : Z →ₐ[O] Z') [IsLocalHom π]
    {Y} (cnl : IsCNL (𝒰 O D.K n ⧸ (Y : Ideal _))) (lY : Y ≤ 𝔮) (ne : 𝔮 ≠ ⊤) (ge : Cond.all O n {} S ≤ 𝔮) (le : ker (π.comp f) ≤ 𝔮.comap (plainToLadder O D n)) :
    ∃ (C B : Type) (_ : CommRing C) (_ : Algebra O C) (_ : IsDomain C) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (i : Z →ₐ[O] C) (q : C →ₐ[O] B)
      (r : B →ₐ[O] Z') (s : _), Injective i ∧ IsLocalHom i ∧ IsLocalHom q ∧ IsLocalHom r ∧ (∀ a, r (q (i a)) = π a) ∧
      (∀ a, π a = 0 → q (i a) = 0) ∧ IsLift S s (i.comp f) ∧ ker (q.comp s) ≤ 𝔮 := by
  obtain ⟨m, b, h⟩ := h
  have up {R R' : Type} [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R'] {f : PlainUniversalRing O D Empty n →ₐ[O] R} (g : JetLifting.Good S (ker f)) (φ : R →ₐ[O] R') : JetLifting.Good S (ker (φ.comp f)) :=
    g.mono fun _ e => (congrArg φ e).trans (map_zero φ)
  obtain ⟨B₀, _, _, _, π₀, j, _, _, inj, hj, k₀, univ⟩ := Rat.Mn.image (p := p) (std_zero_G.isCNL_quotient_plainSolutionIdeal₂ (S := S)) (π.comp f) ((up g π).elim fun _ h => le_sup_left.trans (h.2.2.1.trans h.1))
  obtain ⟨C₀, B, _, _, _, _, _, _, _, i₀, i', J, r, X, _, _, lr, iJ, ri, sq, mX, ev⟩ := Rat.Mn.discs ((Fin m ⊕ WildPrime D.K) × Fin n) j inj
  have : IsLocalHom (AlgHom.id O Z) := ⟨fun _ => id⟩
  obtain ⟨C, C', _, _, _, _, _, _, _, i, i₁, J', r', X', li, _, _, iJ', ri', sq', mX', ev'⟩ := Rat.Mn.discs ((Fin m ⊕ WildPrime D.K) × Fin n) (.id O Z) injective_id
  have : IsLocalHom (i'.comp π) := ⟨fun a u => .of_map π a (ri (π a) ▸ u.map r)⟩
  obtain ⟨q, lq, e, eX⟩ := ev' (i'.comp π) (J ∘ X) fun a u => mX a (.of_map J _ u)
  replace e (a) : q (i a) = i' (π a) := AlgHom.congr_fun e a
  obtain ⟨s, l, c⟩ := h.exists_lift (i.comp f) (up g i) X' mX'
  obtain ⟨s₀, l₀, c₀⟩ := h.exists_lift (i₀.comp π₀) (up (k₀ ▸ up g π) i₀) X mX
  have same : q.comp s = J.comp s₀ := h.lift_ext (l.map q) (by convert l₀.map J using 1; exact AlgHom.ext fun a => by simp [e, sq, hj]) fun a => by simp [c, c₀, eX]
  obtain ⟨Q, _, _, _, y, ly, rfl, -⟩ := exists_quot cnl lY ne
  obtain ⟨φ, _, eφ⟩ := univ (y.comp (plainToLadder O D n)) le
  obtain ⟨σ, _, rfl, eσ⟩ := ev φ (fun a => y (cen O b a)) (by rintro ⟨_ | _, _⟩ u <;> exact Ser.X_mem _ (ly.1 _ u))
  have : σ.comp s₀ = y := h.lift_ext (l₀.map σ) ⟨ly, ge, eφ.symm⟩ fun a => by simp [c₀, eσ]
  refine ⟨C, B, _, _, iJ'.isDomain J', _, _, ‹_›, ‹_›, i, q, r, s, fun a c e => ri'.injective ((sq' a).symm.trans ((congrArg J' e).trans (sq' c))), li, lq, lr,
    fun a => by rw [e, ri], fun a z => by rw [e, z, map_zero], l, ?_⟩
  rw [same, ← this]
  exact fun a z => (congrArg σ ((map_eq_zero_iff J iJ).1 z)).trans (map_zero σ)

theorem res_up {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (_ : IsAlgClosed (ResidueField R)) (f : R →+* R') (l : IsLocalHom f) (fin : f.Finite) :
    IsAlgClosed (ResidueField R') := by
  algebraize [f]
  have : IsLocalHom (algebraMap R R') := l
  exact .of_ringEquiv _ _ (.ofBijective (algebraMap (ResidueField R) (ResidueField R')) IsAlgClosed.algebraMap_bijective_of_isIntegral)

theorem res_down {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (_ : IsAlgClosed (ResidueField R')) (f : R →+* R') (su : Surjective f) :
    IsAlgClosed (ResidueField R) :=
  have := su.isLocalHom
  .of_ringEquiv _ _ (RingEquiv.ofBijective (ResidueField.map f) ⟨RingHom.injective _, .of_comp (g := residue R) (residue_surjective.comp su)⟩).symm

theorem zero_le {𝔠 𝔠' : Cond D.K} {R : Type} [CommRing R] [Algebra O R] {P : Loc D.K n R} (z : 𝔠.zero ⊆ 𝔠'.zero) (w : ∀ v i h, 𝔠.wt v i = some h → 𝔠'.wt v i = some h)
    (e : 𝔠 = { wt := 𝔠.wt, zero := 𝔠.zero } := by rfl) : 𝔠.ideal O P ≤ 𝔠'.ideal O P := Ideal.span_mono fun r k => by
  rw [e] at k
  cases k with
  | w => exact .w
  | tri v g i k o => exact .tri v g i k o
  | chr => exact .chr ..
  | tors v g j t => exact .tors v g j t
  | wt v g i h a m => exact .wt v g i h (w _ _ _ a) m
  | cut v g i k a => obtain ⟨_, f, -⟩ := a; exact False.elim f
  | zero j f => exact .zero j (z f)
  | half _ _ _ _ f | tie _ _ _ _ f | modp _ f => exact False.elim f

end ArtinAllFields.EF.Companions₂.ParallelLocusPoints
